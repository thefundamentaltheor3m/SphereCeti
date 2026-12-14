"""Disabled-by-policy serialized controller: the auto-approval decision plus a formal approval.

The executor is the approved workflow's own job token (option A): no bot or machine-user account.

Adapted from TauCetiReview@afb424eda89e8ac96d9eb69f6a88972055a4cd1b
.github/workflows/{merge-only,merge-sweep}.yml; Apache-2.0, TauCetiReview contributors.
"""
from contextlib import contextmanager
from copy import copy
import fcntl
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import time

from .auto_approval import auto_approval
from . import controller_halt
from .carry_over import ApiSource, carry
from .merge_activation import Activation, pages
from .merge_checks import MERGE_MISSING, MERGE_STALE, TOOLING_ATTESTATION
from .merge_observation import (ABSENT, NO_RESPONSE, READ_ATTEMPTS, READ_BACKOFF, SECONDARY_LIMIT, SECONDARY_WAIT,
                                Changed, Unreadable, decision_facts, describe, differences, digest, newest_statuses)
from .merge_observation import Reader, pull
from .review_records import RecordError
from .worker_checks import SCOPE_FAILURE, STALE_TOOLING


# Personal (classic and fine-grained), OAuth, user-to-server and refresh tokens. They are never
# installation tokens, so they are refused before any request is made with them.
USER_TOKEN_PREFIXES = ('ghp_', 'github_pat_', 'gho_', 'ghu_', 'ghr_')
INSTALLATION_PROBE = 'installation/repositories?per_page=100'


def token_shape(token):
    """Non-secret diagnostics: the first 4 characters, the length and the character classes present."""
    if not isinstance(token, str): return {'prefix': None, 'length': 0, 'classes': []}
    classes = {'lowercase': str.islower, 'uppercase': str.isupper, 'digit': str.isdigit,
               'underscore': lambda c: c == '_', 'hyphen': lambda c: c == '-', 'period': lambda c: c == '.',
               'whitespace': str.isspace, 'non-ascii': lambda c: not c.isascii()}
    present = {name for c in token for name, test in classes.items() if test(c)}
    if any(c.isascii() and not (c.isalnum() or c.isspace() or c in '_-.') for c in token): present.add('other-ascii')
    return {'prefix': token[:4], 'length': len(token), 'classes': sorted(present)}


class Rejected(RecordError):
    """GitHub answered a write with an HTTP 4xx: a definite refusal, never retried in the run."""
    def __init__(self, status, message):
        self.status, self.message = status, message
        super().__init__(f'GitHub refused the request (HTTP {status}): {message}')


# GitHub's refusal of a head-pinned merge whose head no longer contains the base tip (strict),
# or whose base moved during the merge, or that misses a required check on that head. These are
# the stale-combination refusals; the exact live wording is confirmed by the live procedure.
STALE_REFUSAL = re.compile(r'not up to date|base branch was modified|required status check', re.I)


class Writer:
    """The job token, excluded from inherited reader/Git environments; one narrow PUT.

    It reads the installation probe and ruleset bypass status and may dispatch the approved
    trusted workflow on main for one PR and head. An installation token has no user.
    """
    def __init__(self, repository, token):
        self.repository, self._token, self.view, self.identity = repository, token, None, None
        self.sleep, self.log = time.sleep, []  # the backend supplies its own sleep and read log

    def installation(self):
        """Identify the token by behaviour, never by format alone; cached for this run.

        GitHub does not document a stable character set or length for installation tokens, so the
        only static rule refuses known non-installation prefixes and malformed values, without any
        request. Any other token makes one GET to api.github.com: `installation/repositories`. Only an
        installation token can call it. It must list exactly this repository, as the job token does.
        """
        if self.identity is not None: return self.identity
        token, reason, listed = self._token, None, None
        if not isinstance(token, str) or not token:
            reason = 'no token reached the controller (SPHERECETI_MERGE_TOKEN is unset or empty)'
        elif token.startswith(USER_TOKEN_PREFIXES):
            reason = 'it has a personal, OAuth or user-token prefix; no request was made with it'
        elif len(token) > 4096 or not token.isascii() or any(c.isspace() or not c.isprintable() for c in token):
            reason = 'it is malformed (whitespace, control or non-ASCII characters, or over 4096 characters)'
        else:
            try: value = self.read(INSTALLATION_PROBE)
            except RecordError: value = None
            repos = value.get('repositories') if isinstance(value, dict) else None
            if not isinstance(repos, list):
                reason = 'GitHub refused GET /installation/repositories for it, so it is not an installation token'
            else:
                listed = [r.get('full_name') if isinstance(r, dict) else None for r in repos]
                if value.get('total_count') != 1 or listed != [self.repository]:
                    reason = (f"its installation lists {value.get('total_count')!r} repositories, "
                              f'not exactly {self.repository}')
        self.identity = {'installation': reason is None, 'reason': reason, 'shape': token_shape(token),
                         'repositories': len(listed) if listed is not None else None}
        return self.identity

    def run(self, command, payload, env):
        return subprocess.run(command,input=json.dumps(payload) if payload is not None else None,
                              text=True,capture_output=True,timeout=45,env=env)

    def call(self, endpoint, payload=None):
        if not self._token: raise RecordError('the job token is unavailable to the controller')
        merge=re.fullmatch(re.escape(f'repos/{self.repository}/pulls/')+r'[1-9][0-9]*/merge',endpoint)
        ruleset=re.fullmatch(re.escape(f'repos/{self.repository}/rulesets/')+r'[1-9][0-9]*',endpoint)
        dispatch=re.fullmatch(re.escape(f'repos/{self.repository}/actions/workflows/')+r'[1-9][0-9]*/dispatches',endpoint)
        halt=endpoint==f'repos/{self.repository}/issues'
        read=ruleset or endpoint==INSTALLATION_PROBE
        if not ((merge or dispatch or halt) and payload is not None) and not (read and payload is None):
            raise RecordError('unsupported merge-token operation')
        if halt and (set(payload)!={'title','body'} or payload['title']!=controller_halt.TITLE or
                not isinstance(payload['body'],str) or not payload['body'].startswith(controller_halt.MARKER)):
            raise RecordError('only the controller halt issue may be created')
        if merge and (set(payload)!={'sha','merge_method'} or not isinstance(payload['sha'],str) or
                not re.fullmatch(r'[0-9a-f]{40}',payload['sha']) or payload['merge_method']!='squash'):
            raise RecordError('invalid expected-head merge request')
        if dispatch and (set(payload)!={'ref','inputs'} or payload['ref']!='main' or not isinstance(payload['inputs'],dict) or
                set(payload['inputs'])!={'pr','head'} or not re.fullmatch(r'[1-9][0-9]{0,8}',str(payload['inputs']['pr'])) or
                not isinstance(payload['inputs']['head'],str) or not re.fullmatch(r'[0-9a-f]{40}',payload['inputs']['head'])):
            raise RecordError('invalid trusted-refresh dispatch')
        command=['gh','api','--hostname','github.com',endpoint]
        if payload is not None: command += ['--method','PUT' if merge else 'POST','--input','-']
        env={'PATH':os.environ.get('PATH',os.defpath),'GH_TOKEN':self._token,'GH_HOST':'github.com',
             'GH_PROMPT_DISABLED':'1'}
        try:
            response=self.run(command,payload,env)
        except (OSError,subprocess.SubprocessError) as error:
            raise RecordError('merge-token request failed; result is unconfirmed') from error
        if response.returncode:
            status=re.search(r'HTTP (4[0-9]{2})\b',response.stderr or '')
            # gh prints `gh: <GitHub message> (HTTP <code>)`; never the token. Keep one bounded line.
            message=re.sub(r'^gh: |\s*\(HTTP [0-9]{3}\)\s*$','',(response.stderr or '').strip().splitlines()[0]
                           if (response.stderr or '').strip() else '')[:200]
            if status: raise Rejected(status.group(1),message)
            failure=RecordError('merge-token request failed; result is unconfirmed')
            failure.detail=' '.join((response.stderr or '').split())[:200]  # for a GET's retry decision only
            raise failure
        if dispatch and not response.stdout.strip(): return {}  # GitHub answers a dispatch with 204.
        try:
            return json.loads(response.stdout)
        except ValueError as error:
            raise RecordError('merge-token request failed; result is unconfirmed') from error

    def read(self, endpoint):
        """A job-token GET, tried at most READ_ATTEMPTS times like the reader's reads: after a timeout, a
        lost connection, a server error or a secondary rate limit. A write is never retried."""
        attempts=[]
        for attempt in range(1,READ_ATTEMPTS+1):
            try: return self.call(endpoint)
            except Rejected as refusal:
                failure=refusal
                retry=failure.status=='429' or (failure.status=='403' and SECONDARY_LIMIT.search(failure.message) is not None)
                wait,status,kind=SECONDARY_WAIT,int(failure.status),'secondary rate limit' if retry else f'HTTP {failure.status}'
            except RecordError as error:
                failure,detail=error,getattr(error,'detail','')
                server=re.search(r'HTTP (5[0-9]{2})\b',detail)
                retry=(server is not None or NO_RESPONSE.search(detail) is not None or
                       isinstance(failure.__cause__,(OSError,subprocess.SubprocessError,ValueError)))
                wait,status=READ_BACKOFF[min(attempt,len(READ_BACKOFF))-1],int(server.group(1)) if server else None
                kind=f'server error {status}' if server else 'connection'
            entry={'read':f'GET {endpoint} (job token)','attempt':attempt,'error':str(failure),'status':status,'kind':kind}
            if retry and attempt<READ_ATTEMPTS: entry['retry_in']=wait
            self.log.append(entry);attempts.append(entry)
            if not retry: raise failure
            if attempt==READ_ATTEMPTS: raise Unreadable(endpoint,attempts) from failure
            self.sleep(wait)

    def ruleset(self, rid):
        if type(rid) is not int or rid<=0: raise RecordError('invalid ruleset ID')
        self.view=(rid,self.read(f'repos/{self.repository}/rulesets/{rid}'))
        return self.view[1]

    def refresh(self):
        """The job token's installation and ruleset view, read again: Changed names what differs."""
        if (self.identity or {}).get('installation'):
            repos = self.read(INSTALLATION_PROBE).get('repositories')
            listed = [r.get('full_name') for r in repos] if isinstance(repos, list) else repos
            if listed != [self.repository]:
                raise Changed([('job-token installation', [self.repository], listed)])
        if self.view is not None:
            endpoint = f'repos/{self.repository}/rulesets/{self.view[0]}'
            facts = lambda value: (decision_facts(self.repository, endpoint, None, value)
                                   if isinstance(value, dict) else {'ruleset': value})
            moved = differences(facts(self.view[1]), facts(self.read(endpoint)))
            if moved:
                raise Changed([(f'job-token {name}', old, new) for name, old, new in moved])

    def merge(self, number, head):
        if type(number) is not int or number<=0: raise RecordError('invalid PR number')
        return self.call(f'repos/{self.repository}/pulls/{number}/merge',{'sha':head,'merge_method':'squash'})

    def halt(self, run, number, head, refusal):
        """Open the controller halt issue (controller_halt.issue builds every byte of it)."""
        return self.call(f'repos/{self.repository}/issues',controller_halt.issue(run,number,head,refusal))

    def dispatch_refresh(self, workflow_id, number, head):
        """One workflow_dispatch of the approved trusted workflow on main, for one PR and exact head."""
        if type(number) is not int or number<=0 or type(workflow_id) is not int or workflow_id<=0:
            raise RecordError('invalid trusted-refresh dispatch')
        return self.call(f'repos/{self.repository}/actions/workflows/{workflow_id}/dispatches',
                         {'ref':'main','inputs':{'pr':str(number),'head':head}})


@contextmanager
def local_lock(cache):
    """Avoid overlapping local preparations; cross-run serialization belongs to the exact workflow."""
    cache=cache.expanduser().absolute(); cache.mkdir(parents=True,exist_ok=True)
    if any(p.is_symlink() for p in (cache,*cache.parents)): raise RecordError('symlinked controller cache')
    fd=os.open(cache/'controller.lock',os.O_RDWR|os.O_CREAT|os.O_NOFOLLOW,0o600)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode): raise RecordError('controller lock must be a regular file')
        try: fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError as error: raise RecordError('another local controller is already running') from error
        yield
    finally: os.close(fd)


MAINTAINERS = ('OWNER', 'MEMBER', 'COLLABORATOR')


def formal_approval(reviews, author, head, approvers, carried=None):
    """A qualifying formal GitHub approval: an opted-in maintainer's current APPROVE on the exact head.

    `approvers` is the approved automation policy's approving_reviewers (a subset of authorized_reviewers).

    Each reviewer's latest APPROVED, CHANGES_REQUESTED or DISMISSED review is their current state, as
    on GitHub; comments do not change it. An all-green review record without this review does not
    qualify, and any outstanding change request blocks. An APPROVE on an older commit qualifies only
    when `carried(commit)` shows that commit carries over to the head through update-branch merges
    (carry_over: identical change, no review input changed); the approver is never the author.
    """
    if not isinstance(reviews,list) or any(
            not isinstance(r,dict) or type(r.get('id')) is not int or not isinstance(r.get('user'),dict) or
            type(r['user'].get('id')) is not int or not isinstance(r.get('state'),str) for r in reviews):
        raise RecordError('invalid review inventory')
    if len({r['id'] for r in reviews}) != len(reviews): raise RecordError('duplicate review inventory')
    latest={}
    for review in sorted(reviews,key=lambda r:r['id']):
        if review['state'] in ('APPROVED','CHANGES_REQUESTED','DISMISSED'): latest[review['user']['id']]=review
    reasons,qualifying,rejected=[],[],[]
    changes=[f'user:{u}' for u,r in sorted(latest.items()) if r['state']=='CHANGES_REQUESTED']
    if changes: reasons.append('changes requested by '+', '.join(changes))
    for user,review in sorted(latest.items()):
        who=f'user:{user}'
        if review['state']!='APPROVED': continue
        if who not in approvers: rejected.append(f'{who} is not in approving_reviewers')
        elif who==author: rejected.append(f'{who} is the PR author')
        elif review['user'].get('type')!='User' or review.get('author_association') not in MAINTAINERS:
            rejected.append(f'{who} is not a maintainer account')
        elif review.get('commit_id')==head: qualifying.append({'identity':who,'review_id':review['id'],'commit_id':head})
        else:
            older=review.get('commit_id')
            moved=carried(older) if carried and isinstance(older,str) else None
            if moved and moved.get('carried') is True:
                qualifying.append({'identity':who,'review_id':review['id'],'commit_id':head,'carried_from':older,
                                   'carried_via':[m['merge'] for m in moved['via']]})
            else:
                rejected.append(f"{who} approved {str(older)[:12]}, not the head"+
                                (f" ({moved['reason']})" if moved else ''))
    if not qualifying:
        reasons.append('no qualifying approval: an opted-in maintainer (policy/automation.toml approving_reviewers) '
                       'other than the PR author must APPROVE the exact head'+(f" ({'; '.join(rejected)})" if rejected else ''))
    return {'qualifying':qualifying,'reasons':reasons}


# Failures that only a trusted run on current main resolves, when nothing else is wrong with the
# PR: older tooling, a missing or older attestation, or an older attested or associated base.
BUILD_STALE = {STALE_TOOLING, 'trusted-build does not attest its tooling commit; refresh the trusted run',
               'trusted-build attests another PR or base', 'trusted run lacks the exact PR head/base association',
               'trusted run PR association disagrees with the attested PR binding', MERGE_MISSING, MERGE_STALE}
ENFORCEMENT = ('GitHub does not enforce that the tested merge tree is the tree that lands: the merge API pins '
               'only the head, so the ruleset must require up-to-date branches (strict) and the head must '
               'contain current main')


def classify(decision, approval):
    """One action per candidate: merge, refresh_build, needs_update, needs_review or blocked.

    Option 2 (merge-controller.md): a review stays valid across main moves when the reviewed change
    is provably the same and no review input changed on main since the review (the decision's
    review_inputs requirement, which also measures which input changed). The trusted build and
    audit cover the head merged into current main. GitHub's base.sha snapshot is never compared
    with main. Only the same head is considered: carrying a review over to a new head, such as an
    update-branch merge commit, is not built.
    """
    req={r['id']:r for r in decision['requirements']}
    passed=lambda name:req[name]['status']=='pass'
    # Not on the automatic route at all (paths, policy, a hypothesis): neither stale nor refreshable.
    if decision['hypothetical'] or not passed('paths') or not passed('policy'):
        return 'blocked',decision['reasons'] or ['not an automatic-merge candidate']
    review=[]
    if not passed('official_review') or not passed('independent_reviewer'):
        review.append('no accepted official review for the current head')
    inputs=req.get('review_inputs') or {'status':None,'evidence':{}}
    if inputs['status']=='fail':
        review+=inputs['evidence'].get('reasons') or []
        if inputs['evidence'].get('library_root_only'):
            review.append('measurement: only SphereCeti.lean changed on main since the review; '
                          'it still forces re-review for now')
    elif inputs['status']!='pass' and not review:
        review.append('the review inputs could not be compared with current main')
    if review:
        return 'needs_review',review
    merge=decision.get('merge') or {}
    if merge.get('tree') is None:
        return 'blocked',['the head does not merge cleanly with current main']
    if merge.get('head_contains_main') is not True:
        # GitHub's merge API pins only the head; a head behind main would land a tree nobody tested.
        return 'needs_update',[f"the head does not contain current main {merge.get('main','')[:12]}: update the "
                               'branch so the tested merge is the tree that lands (the review then needs a re-run '
                               'for the new head; carrying it over is not built)']
    pr_reasons=req['pull_request']['evidence'].get('reasons') or []
    checks=set(req['trusted_checks']['evidence'].get('reasons') or [])|set(req['compiled_audit']['evidence'].get('reasons') or [])
    if checks:
        stale=checks&BUILD_STALE
        if 'trusted-build attests another PR or base' in checks:
            build=(req['trusted_checks']['evidence'].get('statuses') or {}).get('trusted-build') or {}
            attested=TOOLING_ATTESTATION.fullmatch(build.get('description') or '')
            if not attested or not attested.group(2) or int(attested.group(2))!=decision['pr']:
                stale=set()  # Another PR's binding is a misbinding, never staleness.
        if not stale or not checks<=BUILD_STALE|{SCOPE_FAILURE}:
            return 'blocked',decision['reasons']
        if pr_reasons or approval['reasons']:
            return 'blocked',pr_reasons+approval['reasons']+['the trusted build is also stale']
        return 'refresh_build',sorted(checks)
    if pr_reasons or approval['reasons'] or decision['would_approve'] is not True:
        return 'blocked',decision['reasons']+approval['reasons']
    return 'merge',[]


def gate_reasons(gates, head):
    """GitHub's own review gates, which the ruleset enforces at merge time (merge_observation.review_gates).

    Before a PUT, a merge candidate needs GitHub's review decision APPROVED and no unresolved review
    thread, judged at the exact head: GitHub would refuse anything else, and an unexpected refusal halts
    the controller (controller_halt). The formal approval (formal_approval) is still required as well.
    """
    reasons=[]
    if gates['head']!=head:
        reasons.append(f"GitHub's review gates describe head {str(gates['head'])[:12]}, not {head[:12]}")
    if gates['unresolved_threads'] is None:
        reasons.append('more than 100 review threads: their resolution cannot be read in one page')
    elif gates['unresolved_threads']:
        count=gates['unresolved_threads']
        reasons.append(f"{count} unresolved review thread{'s' if count!=1 else ''}: the ruleset requires "
                       'every thread resolved before merging')
    if gates['review_decision']!='APPROVED':
        reasons.append(f"GitHub's review decision is {gates['review_decision']!r}, not 'APPROVED'")
    return reasons


# Halt #301 (2026-12-13, run 49067183737): GitHub refused #126 at 00f0f3b with HTTP 405 `Repository
# rule violations found`. Ruleset 21449770 requires `build`, and no ci.yml run had ever been created for
# that head: GitHub dropped the pull_request event while the PR's old base branch was being deleted.
# The trusted checks were green and the PR was approved, so nothing in the decision noticed.
RULE_VIOLATIONS = re.compile(r'repository rule violations found', re.I)


def required_states(found, head):
    """Each check that main's rules require, as the exact head reports it (Reader.required_checks):
    [{'context', 'integration_id', 'state', 'observed', 'check_run', 'status'}].

    Both the newest check run of that name on the head (highest ID, from the required integration when
    the rule names one) and the newest commit status of that context count. GitHub's REST API does not
    name a status's App, so a status counts whoever posted it. `state` is `missing` when neither
    exists; `failed` when either concluded anything but success (a failure, cancellation, timeout,
    skip, neutral result or error); `pending` when either is still queued, in progress or pending;
    otherwise `success`. `observed` is that report's conclusion or status.
    """
    newest=newest_statuses(found['statuses'],{c['context'] for c in found['required']})
    states=[]
    for check in found['required']:
        name,app=check['context'],check['integration_id']
        runs=[r for r in found['check_runs'].get(name,[]) if r.get('name')==name and r.get('head_sha')==head and
              (app is None or (isinstance(r.get('app'),dict) and r['app'].get('id')==app))]
        run=max(runs,key=lambda r:r['id']) if runs else None
        status=newest.get(name)
        reports=[]
        if run is not None:
            reports.append(('pending',str(run.get('status'))) if run.get('status')!='completed' else
                           ('success' if run.get('conclusion')=='success' else 'failed',str(run.get('conclusion'))))
        if status is not None:
            state=status.get('state')
            reports.append(('success' if state=='success' else 'pending' if state=='pending' else 'failed',str(state)))
        verdict=next((r for kind in ('failed','pending','success') for r in reports if r[0]==kind),('missing',None))
        states.append({'context':name,'integration_id':app,'state':verdict[0],'observed':verdict[1],
                       'check_run':run['id'] if run else None,'status':status['id'] if status else None})
    return states


def required_reasons(states, head):
    """(waiting, failed): the reasons for each required check that is missing or pending on the head,
    and for each one that concluded anything but success."""
    sha=head[:7]
    waiting=[f'required check "{s["context"]}" has no run on {sha}; push a commit or close and reopen the PR to start it'
             if s['state']=='missing' else f'required check "{s["context"]}" is {s["observed"]} on {sha}'
             for s in states if s['state'] in ('missing','pending')]
    failed=[f'required check "{s["context"]}" concluded {s["observed"]} on {sha}' for s in states if s['state']=='failed']
    return waiting,failed


def recheck(backend, head):
    """After a ruleset's generic HTTP 405, the required checks read again (halt #301): entry fields.

    When one is missing, pending or failing on the head at that moment, the refusal is that check's:
    `rejected_waiting` or `rejected_blocked`. Nothing landed, the next run decides again, and there is
    no halt. When every required check succeeds, or the re-read fails, the refusal stays unexpected
    and halts as before: nothing is assumed.
    """
    try: states=required_states(backend.required_checks(head),head)
    except (RecordError,ValueError,KeyError,TypeError,AttributeError) as error:
        return {'required_checks_error':str(error) or type(error).__name__}
    waiting,failed=required_reasons(states,head)
    if not waiting and not failed: return {'required_checks':states}
    return {'state':'rejected_blocked' if failed else 'rejected_waiting','required_checks':states,'reasons':failed+waiting,
            'reason':'GitHub refused while a required check is not green ('+'; '.join(failed+waiting)+'); nothing '
                     'landed, nothing is retried, and the next run re-evaluates'}


def changes(old, new):
    """[(fact, old, new)] between two observations or two setups: each decision fact, then any other
    field of the result. Equal facts give an equal decision, so another differing field fails closed."""
    found=differences(old.get('facts') or {},new.get('facts') or {})
    return found+[(key,old.get(key,ABSENT),new.get(key,ABSENT)) for key in sorted(set(old)|set(new))
                  if key not in ('facts','fact_digest') and old.get(key,ABSENT)!=new.get(key,ABSENT)]


def pending(number, error):
    """A PR whose required fact stayed unreadable after its retries: neither a run failure nor a halt."""
    return {'pr':number,'state':'pending','reason':str(error),'read':error.record()}


def changed(number, moved):
    """A PR whose decision facts changed: no merge in this run; a fresh decision is required."""
    return {'pr':number,'state':'changed','reason':describe(moved),
            'changes':[{'fact':name,'old':old,'new':new} for name,old,new in moved]}


class Backend:
    def __init__(self,args,project,writer):
        self.args,self.project,self.writer=args,project,writer
        self.read_failures=[]  # every failed read attempt of this run, retried or final
        if writer is not None:writer.sleep,writer.log=(lambda seconds:self.sleep(seconds)),self.read_failures
        self.activation=Activation(args,project,writer,reader=self.reader)
        self.observer=None

    def reader(self):
        """A decision-fact reader that waits with this backend's sleep and clock (tests replace both)."""
        return Reader(self.project.repository,decision=True,sleep=lambda seconds:self.sleep(seconds),
                      clock=lambda:self.wall(),log=self.read_failures)

    def setup(self, applying, *, verify_executor=False):
        return self.activation.inspect(applying=applying,verify_executor=verify_executor)

    def state(self, number): return pull(self.reader(),self.project,number)

    def observation(self, number):
        """The auto-approval decision under approved policy (never hypothetical) and a formal approval.

        A PR that would merge also needs every status check main's rules require to have succeeded on
        its exact head (halt #301): a missing or pending one makes it `waiting`, a failed one
        `blocked`. Then GitHub's review gates apply (gate_reasons).

        `facts` are the decision facts of every read (merge_observation.decision_facts); reconcile
        compares them, never whole responses, between this observation and the next."""
        args=copy(self.args);args.pr=number;args.assume_proof_paths=None
        if self.activation.policy is None: raise RecordError('no activation snapshot')
        client=self.observer=self.reader()
        decision=auto_approval(args,self.project,client=client)
        reviews=pages(client.call(f'repos/{self.project.repository}/pulls/{number}/reviews?per_page=100',paginate=True),'review')
        evidence=next((r['evidence'] for r in decision['requirements'] if r['id']=='review_inputs'),{})
        source=ApiSource(client,self.project.repository)  # GET-only, revalidated with the observation.
        carried=lambda older:carry(source,older,decision['head'],decision['tooling'],evidence.get('reviewed_at_main') or [])
        approval=formal_approval(reviews,decision['author']['identity'],decision['head'],
                                 self.activation.policy.approving_reviewers,carried)
        action,reasons=classify(decision,approval)
        checks=None
        if action=='merge':
            # Never a PUT while a ruleset-required check is missing, pending or failing on the head.
            try: checks=required_states(client.required_checks(decision['head'],self.project.default_branch),decision['head'])
            except Unreadable: raise
            except RecordError as error: action,reasons='blocked',[f"main's required status checks are unreadable: {error}"]
            else:
                waiting,failed=required_reasons(checks,decision['head'])
                if failed: action,reasons='blocked',failed+waiting
                elif waiting: action,reasons='waiting',waiting
        if action=='merge':
            try: blocked=gate_reasons(client.gates(number),decision['head'])
            except Unreadable: raise
            except RecordError as error: blocked=[f"GitHub's review gates are unreadable: {error}"]
            if blocked: action,reasons='blocked',blocked
        inputs=next((r['evidence'] for r in decision['requirements'] if r['id']=='review_inputs'),{})
        merge=decision.get('merge') or {}
        facts=client.facts()
        return {'eligibility':'eligible' if action=='merge' else 'blocked','action':action,'head':decision['head'],
                'base':decision['base'],'diff_base':decision.get('diff_base'),'tooling':decision['tooling'],
                'reasons':reasons,'approval':approval['qualifying'],'decision_digest':decision['evidence_digest'],
                # Measurement: which review input changed on main since the review, per PR.
                'review_inputs':{k:inputs.get(k) for k in ('reviewed_at_main','changed_inputs','library_root_only',
                                                         'change_identical','unrelated_changes')},
                'tested_tree':merge.get('tree'),'head_tree':merge.get('head_tree'),'required_checks':checks,
                'facts':facts,'fact_digest':digest(facts)}

    def refresh(self):
        self.observer.revalidate()
        self.activation.refresh()

    def merge(self, number, head): return self.writer.merge(number,head)

    def record_halt(self, number, head, refusal):
        run=os.environ.get('GITHUB_RUN_ID','')
        created=self.writer.halt(int(run) if re.fullmatch(r'[1-9][0-9]*',run) else 0,number,head,refusal)
        return created.get('number') if isinstance(created,dict) else None

    # The race probe's hold: bounded, polling GitHub's main through a GET-only reader. `wall` is the
    # reader's clock for a rate-limit reset when GitHub's Date header is missing.
    PROBE_WAIT, PROBE_POLL = 20*60, 15
    clock, sleep, wall = staticmethod(time.monotonic), staticmethod(time.sleep), staticmethod(time.time)

    def hold(self, main):
        """Wait until `commits/main` differs from `main`; the new main, or None after PROBE_WAIT seconds."""
        deadline=self.clock()+self.PROBE_WAIT
        while self.clock()<deadline:
            current=self.main()
            if current!=main: return current
            self.sleep(self.PROBE_POLL)
        return None

    def main(self):
        return self.reader().call(f'repos/{self.project.repository}/commits/{self.project.default_branch}')['sha']

    def required_checks(self, head):
        """The checks main's rules require and what `head` reports for them, read afresh with retries."""
        return self.reader().required_checks(head,self.project.default_branch)

    def dispatch_refresh(self, number, head):
        return self.writer.dispatch_refresh(self.activation.checks['workflow_id'],number,head)

    def queue(self):
        client=self.reader()
        pages=client.call(f'repos/{self.project.repository}/pulls?state=open&base=main&per_page=100',paginate=True)
        if not isinstance(pages,list) or not pages or any(not isinstance(p,list) for p in pages):
            raise RecordError('incomplete sweep inventory')
        rows=[p for page in pages for p in page]
        if any(not isinstance(p,dict) or type(p.get('number')) is not int or p['number']<=0 for p in rows):
            raise RecordError('invalid sweep PR identity')
        numbers=[p['number'] for p in rows]
        if len(numbers)!=len(set(numbers)) or len(numbers)>1000: raise RecordError('duplicate or excessive sweep inventory')
        client.revalidate()
        return sorted(numbers)


def say(line):
    print(line,file=sys.stderr,flush=True)  # Live progress in the run log; the JSON result is on stdout.


def reconcile(backend, numbers, *, applying=False, probe=None):
    """Per-PR actions; at most one merge and at most one trusted refresh per PR per run.

    Applying needs ready setup, the `merging` switch and the verified executor before any work is
    listed. A preview lists and classifies read-only even while switches are off, and only reports.
    """
    setup=backend.setup(applying)
    result={'schema_version':1,'mode':'apply' if applying else 'preview','setup':setup,'results':[],
            'merge_attempted':False,'refreshes_dispatched':[]}
    enabled=(setup.get('ready') is True and setup.get('merging_requested') is True and
             (not applying or setup.get('executor_verified') is True))
    if applying and not enabled:
        result['state']='disabled';return result
    if probe is not None:
        # The live race probe (decision 4 on #100): one PR, applying, merging on, and a run the API
        # confirms was dispatched by hand. A scheduled run can never hold or probe.
        event=((setup.get('executor') or {}).get('run') or {}).get('event')
        why=('only `--probe race` exists' if probe!='race' else
             'the race probe needs --apply' if not applying else
             'the race probe needs merging = true' if setup.get('merging_requested') is not True else
             f'the race probe runs only in a workflow_dispatch run (this run is {event!r})'
             if event!='workflow_dispatch' else None)
        result['probe']={'mode':probe,'proof':False}
        if why:
            result['probe']['refused']=why;result['state']='refused';return result
    dispatched=set()
    for number in numbers():
        # A read that stays unreadable after its retries leaves this PR pending (merge_observation.Unreadable);
        # facts that change during its observation leave it changed. Neither stops the other PRs.
        try:
            pr=backend.state(number)
            if pr['merged'] is True or pr['state']=='closed':
                result['results'].append({'pr':number,'state':'already_merged' if pr['merged'] else 'closed'});continue
            if pr['draft'] is not False or pr.get('auto_merge') is not None:
                result['results'].append({'pr':number,'state':'human_managed'});continue
            first=backend.observation(number)
        except Unreadable as error:
            result['results'].append(pending(number,error));continue
        except Changed as error:
            result['results'].append(changed(number,error.changes));continue
        action=first.get('action')
        if action=='refresh_build':
            entry={'pr':number,'action':action,'head':first['head'],'reasons':first['reasons']}
            if not applying or number in dispatched:
                entry.update(state='would_dispatch_refresh',note=f'would dispatch refresh for #{number}')
            else:
                # The refresh is a write; confirm the same decision facts once more, then dispatch exactly once.
                try: moved=changes(first,backend.observation(number))
                except Unreadable as error: entry.update(pending(number,error));moved=None
                except Changed as error: moved=error.changes
                if moved:
                    entry.update(changed(number,moved),note='PR evidence changed before the refresh dispatch')
                elif moved is not None:
                    dispatched.add(number)
                    try:
                        backend.dispatch_refresh(number,first['head'])
                        entry.update(state='refresh_dispatched',note=f'dispatched refresh for #{number}; '
                                     'the next scheduled run re-evaluates')
                        result['refreshes_dispatched'].append(number)
                    except RecordError:
                        entry.update(state='refresh_unconfirmed',note='the dispatch was not confirmed; not retried in this run')
            result['results'].append(entry);continue
        if action!='merge':
            entry={'pr':number,'state':action,'action':action,'reasons':first['reasons']}
            if first.get('review_inputs'): entry['review_inputs']=first['review_inputs']  # Measurement.
            if first.get('required_checks'): entry['required_checks']=first['required_checks']
            result['results'].append(entry);continue
        if not applying:
            result['results'].append({'pr':number,'state':'would_merge','action':action,'head':first['head']});continue
        try:
            fresh_setup=backend.setup(True)
            moved=changes(setup,fresh_setup)+changes(first,backend.observation(number))
        except Unreadable as error:
            result['results'].append(pending(number,error));continue
        except Changed as error:
            moved=error.changes
        if (moved or fresh_setup.get('ready') is not True or fresh_setup.get('merging_requested') is not True or
                fresh_setup.get('executor_verified') is not True):
            # Policy, protection, identity or PR evidence changed: a fresh decision is required, in a new run.
            result['results'].append(changed(number,moved) if moved else
                                     {'pr':number,'state':'changed','reason':'policy, protection, identity or PR evidence changed'})
            result['state']='revalidation_required';return result
        # The executor lands only a tree it can prove was tested: GitHub must enforce up-to-date heads, and
        # this head must be exactly the tested merge (it contains current main). Otherwise it refuses.
        if ((setup.get('protection') or {}).get('tested_tree_enforced') is not True or
                not first.get('tested_tree') or first.get('tested_tree')!=first.get('head_tree')):
            result['results'].append({'pr':number,'state':'refused','reason':ENFORCEMENT})
            result['state']='refused';return result
        try: backend.refresh()  # Last live read of head/base, review revocations, checks, stop switch and protections.
        except Unreadable as error:
            result['results'].append(pending(number,error));continue
        except Changed as error:
            result['results'].append(changed(number,error.changes))
            result['state']='revalidation_required';return result
        # The digests of the decision facts that the final check confirmed, in the run's evidence.
        result['final_check']={'pr':number,'head':first['head'],'fact_digest':first.get('fact_digest'),
                               'setup_digest':setup.get('evidence_digest')}
        if probe=='race':
            # The final eligibility check has passed. Only now may main move; then the same PUT follows.
            final={'action':'merge','main':first['tooling'],'tested_tree':first.get('tested_tree'),'head':first['head']}
            result['probe']['final_check']=final
            say(f"probe race: final check passed: merge #{number} head {first['head']}; main {first['tooling']}; "
                f"tested tree {first.get('tested_tree')}")
            say(f'probe race: waiting up to {backend.PROBE_WAIT//60} minutes for main to move')
            moved=backend.hold(first['tooling'])
            result['probe']['main_moved_to']=moved
            if moved is None:
                say('probe race: main did not move; no merge was attempted')
                result['results'].append({'pr':number,'state':'probe_timeout','head':first['head']})
                result['state']='probe_timeout';return result
            say(f'probe race: main moved to {moved}; sending the head-pinned squash PUT')
        result['merge_attempted']=True
        receipt=rejected=None
        try: receipt=backend.merge(number,first['head'])
        except Rejected as error: rejected=error  # e.g. strict: the head is no longer up to date.
        except RecordError: pass  # Never retry an ambiguous PUT; reconcile current GitHub state below.
        try: after=backend.state(number)
        except (RecordError,ValueError,KeyError,TypeError): after={}
        merged = (after.get('merged') is True and (after.get('head') or {}).get('sha')==first['head'] and
                  isinstance(after.get('merge_commit_sha'),str) and re.fullmatch(r'[0-9a-f]{40}',after['merge_commit_sha']))
        confirmed = merged and isinstance(receipt,dict) and receipt.get('merged') is True and receipt.get('sha')==after['merge_commit_sha']
        # A refusal counts only when the reread confirms nothing landed; otherwise it stays unconfirmed.
        refused = rejected is not None and not merged and after.get('state')=='open' and after.get('merged') is False
        entry={'pr':number,'head':first['head'],'state':'merged' if confirmed else 'merged_observed' if merged else 'unconfirmed',
               'merge_commit':after.get('merge_commit_sha') if merged else None}
        if refused:
            stale = rejected.status=='405' and STALE_REFUSAL.search(rejected.message) is not None
            try: main_after=backend.main()
            except (RecordError,ValueError,KeyError,TypeError): main_after=None
            entry.update(state='rejected_stale' if stale else 'rejected_unexpected', main_after=main_after,
                         refusal={'status':rejected.status,'message':rejected.message},
                         reason='GitHub refused the stale combination; nothing landed; the next run re-evaluates'
                         if stale else 'GitHub refused for another reason; the controller stops and reports, and '
                         'nothing is retried')
        if (entry['state']=='rejected_unexpected' and rejected.status=='405' and
                RULE_VIOLATIONS.search(rejected.message) is not None):
            # A ruleset names no rule in its 405; a required check that is not green at this moment is
            # this refusal's cause, not a halt (#301).
            entry.update(recheck(backend,first['head']))
        if entry['state']=='rejected_unexpected':
            # Decision 3: halt every later run until a maintainer acknowledges (controller_halt).
            try: entry['halt_issue']=backend.record_halt(number,first['head'],entry['refusal'])
            except RecordError as error: entry.update(halt_issue=None,halt_error=str(error))
        result['results'].append(entry)
        result['state']=('completed' if merged else 'unconfirmed' if not refused else
                         'stopped' if entry['state']=='rejected_unexpected' else 'rejected')
        if probe=='race':
            result['probe'].update(outcome=entry['state'],proof=entry['state']=='rejected_stale',
                                   refusal=entry.get('refusal'))
            say('probe race: ' + ('PROOF: GitHub refused the stale combination ' if result['probe']['proof'] else
                                  'NOT a proof: outcome ') + json.dumps(entry.get('refusal') or entry['state']))
        return result  # Base changed or outcome ambiguous: no next merge using the old snapshot.
    result['state']='completed' if enabled else 'disabled'
    if not enabled: result['note']='switches are off or setup is not ready: actions are reported only'
    return result


def render(report):
    """Text for merge-doctor / merge-control; the JSON carries the same facts."""
    setup=report.get('setup',report)
    lines=[f"setup: {'ready' if setup.get('ready') else 'not ready'}"]
    lines+=['  - '+r for r in setup.get('reasons') or []]
    if 'mode' in report:
        lines.insert(0,f"merge-control ({report['mode']}): {report.get('state')}")
        if report.get('note'): lines.append(report['note'])
    for item in report.get('results') or ([report['candidate']] if report.get('candidate') else []):
        text=f"#{item['pr']}: {item.get('state')}"
        if item.get('note'): text+=f" ({item['note']})"
        lines.append(text)
        lines+=['    - '+r for r in item.get('reasons') or []]
    return '\n'.join(lines)


def run(args,project):
    # Remove the writer credential before any reader/Git/observer subprocess is created.
    writer=Writer(project.repository,os.environ.pop('SPHERECETI_MERGE_TOKEN',None))
    backend=Backend(args,project,writer)
    with local_lock(args.cache_dir):
        if args.command=='merge-doctor':
            report=backend.setup(False,verify_executor=args.executor)
            if args.pr is not None:
                # Read-only per-PR action for diagnosis; nothing is dispatched or merged.
                if args.pr<=0: raise RecordError('PR number must be positive')
                found=backend.observation(args.pr)
                report['candidate']={'pr':args.pr,'state':found['action'],**{k:found[k] for k in ('action','head','base','reasons')}}
                if found['action']=='refresh_build': report['candidate']['note']=f'would dispatch refresh for #{args.pr}'
            return logged(report,backend)
        if args.pr is not None and args.pr<=0: raise RecordError('PR number must be positive')
        probe=getattr(args,'probe',None)
        if probe is not None and (args.pr is None or not args.apply):
            raise RecordError('--probe race needs --pr N and --apply')
        return logged(reconcile(backend,(lambda:[args.pr]) if args.pr is not None else backend.queue,
                                applying=args.apply,probe=probe),backend)


def logged(report, backend):
    """Every failed read attempt of the run (endpoint, attempt, status, error), retried or final."""
    if getattr(backend,'read_failures',None): report['read_failures']=list(backend.read_failures)
    return report


def add_parser(commands):
    for name in ('merge-doctor','merge-control'):
        p=commands.add_parser(name,help='diagnose activation' if name=='merge-doctor' else 'preview or run the disabled-by-policy controller')
        p.add_argument('--json',action='store_true')
        p.add_argument('--source-repo',type=Path)
        p.add_argument('--dependencies-dir',type=Path)
        p.add_argument('--cache-dir',type=Path,default=Path('~/.cache/sphereceti/merge-controller'))
        p.add_argument('--operator-config',type=Path,help='preferences only; cannot enable merging')
        if name=='merge-doctor':
            p.add_argument('--executor',action='store_true',
                           help='also verify this GitHub Actions run and its job token (the approved workflow passes it)')
            p.add_argument('--pr',type=int,help='also report the read-only action for one PR')
        if name=='merge-control':
            group=p.add_mutually_exclusive_group(required=True)
            group.add_argument('--pr',type=int)
            group.add_argument('--sweep',action='store_true')
            p.add_argument('--apply',action='store_true',help='requires approved policy, verified server setup and serialized executor')
            p.add_argument('--probe',choices=('race',),
                           help='live race probe: hold after the final check until main moves, then merge (dispatch only)')
