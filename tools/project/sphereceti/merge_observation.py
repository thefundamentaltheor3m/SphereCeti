"""Shared observation decision; no merge, enqueue, post, provider, or workflow dispatch.

Adapted from TauCetiReview@afb424eda89e8ac96d9eb69f6a88972055a4cd1b
runner/merge_from_scoreboard.py (Apache-2.0, TauCetiReview contributors).
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from types import SimpleNamespace
from urllib.parse import quote

from .config import parse_policy, parse_project
from .gate import blob, evaluate, tree
from .local_review import has_commit, prepare, pull_source
from .merge_checks import assess_checks, latest_statuses, parse_checks, run_reference
from .review_post import GitHub
from .carry_over import (GitSource, carry, changed_since, currency, merged_test, merged_tree, relaxed_policy, rows,
                         switched_on)
from .review_records import RecordError, assess_records, collect_records


class Reader(GitHub):
    """Only fixed-repository GETs. Retain every response for an end-of-observation refresh."""
    def __init__(self, repository):
        self.repository = repository
        self.reads = []

    def call(self, endpoint, *, payload=None, paginate=False):
        if payload is not None or (endpoint != f'repos/{self.repository}' and
                                   not endpoint.startswith(f'repos/{self.repository}/')):
            raise RecordError('merge observation permits only project API reads')
        try:
            value = super().call(endpoint, paginate=paginate)
        except RecordError as error:
            raise RecordError('GitHub read failed; observation is incomplete') from error
        self.reads.append((endpoint, paginate, deepcopy(value)))
        return value

    def revalidate(self):
        for endpoint, paginate, value in self.reads:
            try:
                fresh = super().call(endpoint, paginate=paginate)
            except RecordError as error:
                raise RecordError('GitHub refresh failed; observation is incomplete') from error
            if fresh != value:
                raise RecordError('GitHub evidence changed during observation; run it again')

    def statuses(self, head):
        pages = self.call(f'repos/{self.repository}/commits/{head}/statuses?per_page=100', paginate=True)
        if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
            raise RecordError('incomplete status pages')
        result = [s for p in pages for s in p]
        latest_statuses(result)
        return result

    def jobs(self, rid, attempt):
        pages = self.call(f'repos/{self.repository}/actions/runs/{rid}/attempts/{attempt}/jobs?per_page=100', paginate=True)
        if not isinstance(pages, list) or not pages or any(not isinstance(p, dict) or
                not isinstance(p.get('jobs'), list) or type(p.get('total_count')) is not int for p in pages):
            raise RecordError('incomplete job pages')
        jobs = [j for p in pages for j in p['jobs']]
        if (any(p['total_count'] != len(jobs) for p in pages) or
                any(not isinstance(j, dict) or type(j.get('id')) is not int for j in jobs) or
                len({j['id'] for j in jobs}) != len(jobs)):
            raise RecordError('truncated or duplicate job inventory')
        return jobs


def decide(context, scope, review, checks, pr, policy, *, current_main):
    """One deterministic conjunction for trusted callers; inputs are not signed receipts.

    Eligibility describes this observation only. A future controller must collect fresh
    evidence and verify server protections; this function cannot authorize an action.
    """
    reasons = []
    human = scope.get('scope') != 'mathematical' or not policy.mathematical_paths
    if human: reasons.append('protected or unapproved paths require human review')
    if scope.get('config_attested') is not True: reasons.append('candidate configuration is not approved')
    for key in ('repository', 'head', 'base', 'diff_base', 'dependency_digest', 'tooling'):
        if scope.get(key) != context.get(key): reasons.append(f'scope has a mismatched {key}')
    if review.get('review_safe') is not True: reasons += review.get('reasons') or ['authorized review is not safe']
    elif (review.get('currency') or {}).get('satisfied') is False:
        reasons += review['currency']['reasons']  # A relaxed carry-over still needs its reuse re-review.
    for key in ('repository', 'pr', 'head'):
        if review.get(key) != context.get(key): reasons.append(f'review has a mismatched {key}')
    if checks.get('passed') is not True: reasons += checks.get('reasons') or ['trusted build/scope checks did not pass']
    for key in ('repository','head','base','tooling'):
        if checks.get(key) != context.get(key): reasons.append(f'checks have a mismatched {key}')
    if (context.get('tooling_approved') is not True or context.get('installed_tooling_matches_T') is not True or
            context.get('missing_context') or context.get('config_differences')):
        reasons.append('current approved review/tooling evidence is incomplete')
    if pr['state'] != 'open' or pr['merged'] is not False: reasons.append('PR is not open and unmerged')
    if pr['draft'] is not False: reasons.append('draft PR requires human action')
    if pr.get('auto_merge') is not None: reasons.append('existing auto-merge remains human-managed')
    if pr['base']['ref'] != 'main' or context['base'] != current_main:
        reasons.append('PR does not target the current approved main')
    if context['tooling'] != current_main: reasons.append('tooling is not current approved main')
    if context['diff_base'] != context['base']: reasons.append('candidate must be updated to the integration base')
    if pr['mergeable'] is not True or pr['mergeable_state'] != 'clean':
        reasons.append('GitHub mergeability is blocked or indeterminate')
    if (pr['number'] != context['pr'] or pr['head']['sha'] != context['head'] or
            pr['base']['sha'] != context['base'] or pr['base']['repo']['full_name'] != context['repository']):
        reasons.append('PR identity or revisions differ from the observed evidence')
    return {'schema_version':1, 'mode':'observation', 'repository':context['repository'], 'pr':context['pr'],
            'head':context['head'], 'base':context['base'], 'tooling':context['tooling'],
            'eligibility':'human_review' if human else 'blocked' if reasons else 'eligible',
            'reasons':list(dict.fromkeys(reasons)), 'review_safe':review.get('review_safe') is True,
            'checks_passed':checks.get('passed') is True, 'merge_eligible':False, 'merge_allowed':False,
            'automation_requested':policy.merging, 'activation_verified':False,
            'note':'Point-in-time observation, not merge authorization; controller and server protections are separate.'}


def pull(client, project, number):
    pr = client.call(f'repos/{project.repository}/pulls/{number}')
    # Missing/unknown fields fail, including GitHub's explicit null mergeability state.
    for key in ('number','state','merged','draft','mergeable','mergeable_state','head','base','user','title','body'):
        if key not in pr: raise RecordError('incomplete PR response')
    if (type(pr['number']) is not int or pr['number'] != number or
            pr['base']['repo']['full_name'] != project.repository or type(pr['user']['id']) is not int):
        raise RecordError('PR identity differs from the requested repository')
    return pr


def mathematical_scope(scope, evidence):
    return scope['scope'] == 'mathematical'


def collect(args, project, client, *, assess_review=mathematical_scope, evidence=None):
    """Gather every observation input; `evidence` keeps partial results if a later read fails.

    `assess_review(scope, evidence)` chooses whether to materialize review context. Review,
    scope, and check verdicts come only from the shared assessors; callers add predicates.
    """
    if args.pr <= 0: raise RecordError('PR number must be positive')
    ev = {} if evidence is None else evidence
    pr = ev['pr'] = pull(client, project, args.pr)
    current = ev['current'] = client.call(f'repos/{project.repository}/commits/{quote(project.default_branch, safe="")}')['sha']
    refs = ev['refs'] = {'tooling':current, 'head':pr['head']['sha'], 'base':pr['base']['sha'],
            'tooling_approved':True, 'source_mode':'github', 'description':pr['title']+'\n\n'+(pr['body'] or '')}
    cache = args.cache_dir.expanduser().absolute()
    cache.mkdir(parents=True, exist_ok=True)
    if shutil.disk_usage(cache).free < 2 * 1024**3: raise RecordError('observation needs 2 GiB free reserve')
    # A fork's head is only under refs/pull/N/head; if the store lacks it, the cache fetches it there.
    repo = ev['repo'] = pull_source(args.source_repo, cache / 'SphereCeti.git', f'https://github.com/{project.repository}',
                                    args.pr, refs)
    approved = tree(repo, current)
    required = ('sphereceti.toml','policy/automation.toml','policy/merge-checks.toml')
    ev['missing'] = [p for p in required if p not in approved]
    if ev['missing']: return ev
    selected = parse_project(blob(repo, approved['sphereceti.toml']).decode())
    if selected.repository != project.repository or selected.implementation_repository != project.implementation_repository:
        raise RecordError('approved project identity differs from installed project')
    policy = ev['policy'] = parse_policy(blob(repo, approved['policy/automation.toml']).decode())
    settings = ev['settings'] = parse_checks(blob(repo, approved['policy/merge-checks.toml']).decode())
    ev['check_policy_digest'] = hashlib.sha256(blob(repo, approved['policy/merge-checks.toml'])).hexdigest()
    scope = ev['scope'] = evaluate(repo, current, refs['base'], refs['head'])
    # Protected and scaffold PRs need no dependency download or review engine workspace.
    context = {**scope, 'pr':args.pr, 'tooling_approved':True, 'installed_tooling_matches_T':False,
               'missing_context':['review evidence not prepared for human-only scope']}
    review = {'review_safe':False, 'reasons':['review assessment not needed for human-only scope'],
              'repository':project.repository,'pr':args.pr,'head':refs['head']}
    if assess_review(scope, ev):
        # Pinned dependencies still come from an explicit store's packages when the cache serves the PR.
        dependencies = args.dependencies_dir or (args.source_repo / '.lake' / 'packages' if args.source_repo else None)
        with tempfile.TemporaryDirectory(prefix='merge-evidence-', dir=cache) as scratch:
            root = Path(scratch); (root / 'workspace').mkdir()
            prepared = SimpleNamespace(pr=args.pr, source_repo=repo, dependencies_dir=dependencies,
                                       local_sources=False)
            context = prepare(prepared, selected, refs, cache, root / 'workspace', root / 'engine')
        comments = ev['comments'] = client.comments(project.repository, args.pr)
        approve = lambda rev:client.approved_revision(project.repository, rev, current)
        review = assess_records(comments, context, policy, approve, pr['user']['id'])
        # The relaxed rule's view of this head (scoped re-reviews counted). With the switch off it
        # only feeds `relaxed_carry_over_prediction`, never the decision.
        predicted = review
        if not switched_on(policy):
            try:
                predicted = assess_records(comments, context, relaxed_policy(policy), approve, pr['user']['id'])
            except (RecordError, ValueError, KeyError, TypeError):
                predicted = {}  # No prediction; the decision never depends on it.
        ev['predicted_review'] = predicted
        if review.get('review_safe') is not True:
            def replay(head, base):
                # The older head's context at current main, exactly as a review of it would bind now.
                with tempfile.TemporaryDirectory(prefix='merge-carry-', dir=cache) as scratch:
                    root = Path(scratch); (root / 'workspace').mkdir()
                    prepared = SimpleNamespace(pr=args.pr, source_repo=repo, dependencies_dir=dependencies,
                                               local_sources=False)
                    return prepare(prepared, selected, {**refs, 'head': head, 'base': base}, cache,
                                   root / 'workspace', root / 'engine')
            carried, ev['carry_attempts'] = carry_review(repo, comments, context, policy, current, approve,
                                                         pr['user']['id'], replay, current_review=review,
                                                         predicted=predicted)
            if carried is not None:
                review = carried
    ev.update(context=context, review=review)
    statuses = ev['statuses'] = client.statuses(refs['head'])
    runs = {run_reference(s.get('target_url'), project.repository) for s in latest_statuses(statuses).values()}
    run, jobs = None, None
    if len(runs) == 1 and None not in runs:
        rid, attempt = next(iter(runs))
        run = client.call(f'repos/{project.repository}/actions/runs/{rid}')
        jobs = client.jobs(rid, attempt)
    bound = {**context, 'head_repository': ((pr['head'] or {}).get('repo') or {}).get('full_name')}
    ev.update(run=run, jobs=jobs, checks=assess_checks(statuses, run, jobs, bound, settings))
    return ev


NOT_APPROVING = 'review requests changes or lacks an approval'


def carry_review(repo, comments, context, policy, current, approve, author, replay, current_review=None,
                 predicted=None):
    """A review on an older head that carries over to this head through update-branch merges only.

    Candidates are authorized, complete, non-advisory records on other heads, newest first. Each
    must pass carry_over's rule; its record is then assessed unchanged against the older head's
    context replayed at current main, so its own bindings, contests and verdicts still apply.
    With the policy switch `relaxed_carry_over` on, a review also carries under the relaxed rule
    (carry_over rule `reuse-only`), with `currency` saying which verdicts stand and whether a
    current reuse re-review on this head approves, and a record on this head that does not
    approve (`current_review`) blocks every carry-over. With the switch off the result is today's;
    an attempt the relaxed rule would carry gets a `prediction` only (`predicted` is the relaxed
    rule's assessment of this head). Returns (review or None, attempts with precise reasons).
    """
    heads = {}
    for _, (_, record) in sorted(collect_records(comments, context, policy).items(), reverse=True):
        if (record['head'] != context['head'] and not record['advisory'] and record['completion'] == 'complete'
                and record['execution_mode'] in ('commit', 'manual')):
            heads.setdefault(record['head'], []).append(record)
    attempts, source, on = [], GitSource(repo), switched_on(policy)
    seen = predicted or current_review or {}
    refusing = sorted(r.split(': ', 1)[0] for r in seen.get('reasons') or [] if r.endswith(': ' + NOT_APPROVING))
    refused = 'a later record on the current head does not approve: ' + ', '.join(refusing)
    with merged_tree(repo, current, context['head']) as merged:
        library = merged_test(merged)
        for older, records in heads.items():
            if has_commit(repo, older):
                result = carry(source, older, context['head'], current, [r['tooling_revision'] for r in records],
                               bases=[r['base'] for r in records], library=library, relax=True)
            else:
                # Only the current head's history is fetched (for a fork, through refs/pull/N/head). A head
                # outside it, such as one force-pushed away, is no update-branch ancestor, so nothing carries.
                result = {'carried': False, 'from': older, 'to': context['head'], 'via': [], 'changed_inputs': {},
                          'library_root_only': False, 'unrelated_changes': [], 'same_change': False, 'rule': None,
                          'library': None,
                          'reason': f"the reviewed head {older[:12]} is not reachable from the current head "
                                    f"{context['head'][:12]} (refs/pull/{context['pr']}/head no longer contains it, "
                                    'e.g. after a force-push); its review cannot carry over'}
            attempts.append(result)
            if not result['carried'] and result['rule'] != 'reuse-only':
                continue
            if not on and not result['carried']:
                # Today's rule does not carry this review; report what the relaxed rule would do. A
                # failure here leaves only the prediction out, never the decision.
                try:
                    for base in dict.fromkeys(r['base'] for r in records):
                        older_review = assess_records(comments, replay(older, base), relaxed_policy(policy), approve,
                                                      author)
                        if older_review.get('review_safe') is True:
                            result['prediction'] = relaxed(comments, context, policy, older_review, seen, source,
                                                           current, author, result, library)
                            if refusing:
                                result['prediction'].update(satisfied=False, ran_again=[],
                                                            reasons=[refused] + result['prediction']['reasons'])
                            break
                except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
                    result['prediction_error'] = str(error)
                continue
            if on and refusing:
                result.update(carried=False, rule=None, reason=refused)
                continue
            denied = []
            for base in dict.fromkeys(r['base'] for r in records):
                review = assess_records(comments, replay(older, base), policy, approve, author)
                if review.get('review_safe') is True:
                    review.update(head=context['head'], carried_from=older, carry=result)
                    if not result['carried']:
                        review.update(rescoped=seen.get('rescoped') or {},
                                      currency=relaxed(comments, context, policy, review, seen, source, current,
                                                       author, result, library))
                    return review, attempts
                denied += review.get('reasons') or []
            result.update(carried=False, rule=None,
                          reason=f'the review of {older[:12]} is not accepted: ' + '; '.join(denied[:3]))
    return None, attempts


def relaxed(comments, context, policy, review, now, source, current, author, result, library):
    """carry_over.currency for a review carried under the relaxed rule: the carried complete records,
    and the scoped re-reviews on the current head that the record reader accepted there."""
    records = collect_records(comments, context, policy)
    full = [records[c][1] for c in sorted(review['selected_comments'].values()) if c in records]
    denied = {r.split(': ', 1)[0] for r in now.get('reasons') or [] if ': ' in r}
    rescoped = [(actor, cid, records[cid][1]) for actor, cid in sorted((now.get('rescoped') or {}).items())
                if cid in records and actor not in denied]
    own = [r[0] for r in rows(source, source.merge_base(current, context['head']), context['head'])]
    return currency(full, rescoped, author=f'user:{author}', identical=(result['same_change'], result['reason']),
                    changed=lambda revisions: changed_since(source, revisions, current),
                    library=lambda paths: library(own, paths))


def observe(args, project, *, client=None):
    client = client or Reader(project.repository)
    ev = collect(args, project, client)
    refs, current = ev['refs'], ev['current']
    if ev['missing']:
        client.revalidate()
        return {'schema_version':1, 'mode':'observation', 'repository':project.repository, 'pr':args.pr,
                'head':refs['head'], 'base':refs['base'], 'tooling':current,
                'eligibility':'human_review', 'reasons':['approved main lacks '+p for p in ev['missing']],
                'merge_eligible':False, 'merge_allowed':False, 'activation_verified':False}
    result = decide(ev['context'], ev['scope'], ev['review'], ev['checks'], ev['pr'], ev['policy'], current_main=current)
    result.update(scope=ev['scope'], review=ev['review'], checks=ev['checks'],
                  check_policy_digest=ev['check_policy_digest'])
    client.revalidate()
    result['evidence_digest'] = hashlib.sha256(json.dumps(result,sort_keys=True).encode()).hexdigest()
    return result


def add_parser(commands):
    p = commands.add_parser('merge-observe', help='read-only shared merge eligibility observation')
    p.add_argument('pr', type=int)
    p.add_argument('--json', action='store_true')
    p.add_argument('--source-repo', type=Path, help='fully materialized local Git objects; authority still comes from remote main')
    p.add_argument('--dependencies-dir', type=Path, help='optional existing pinned dependency Git stores')
    p.add_argument('--cache-dir', type=Path, default=Path('~/.cache/sphereceti/merge-observation'), help='source-only evidence cache')
    p.add_argument('--operator-config', type=Path, help='preferences only; cannot change eligibility policy')
