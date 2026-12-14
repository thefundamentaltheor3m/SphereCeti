"""Shared observation decision; no merge, enqueue, post, provider, or workflow dispatch.

Adapted from TauCetiReview@afb424eda89e8ac96d9eb69f6a88972055a4cd1b
runner/merge_from_scoreboard.py (Apache-2.0, TauCetiReview contributors).
"""
from copy import deepcopy
from email.utils import parsedate_to_datetime
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile
import time
from types import SimpleNamespace
from urllib.parse import quote, unquote

from . import controller_halt
from .config import parse_policy, parse_project
from .gate import blob, evaluate, tree
from .local_review import has_commit, prepare, pull_source
from .merge_checks import CONTEXTS, MERGE_CONTEXT, assess_checks, latest_statuses, parse_checks, run_reference
from .review_post import GitHub, ReadFailure
from .carry_over import GitSource, carry
from .review_records import CONTEST, MARKER, RecordError, assess_records, collect_records


# Reads before any merge request. Runs 48644672514 and 48646342637 refused an eligible PR (#199)
# because one re-read failed or differed byte for byte; neither said which read or what changed.
READ_ATTEMPTS = 3        # each read is tried at most three times
READ_BACKOFF = (5, 15)   # seconds before the second and third attempts when GitHub names no delay
SECONDARY_WAIT = 60      # GitHub: after a secondary limit without retry-after, wait at least a minute
LONGEST_WAIT = 120       # a longer delay (a far primary-limit reset) is reported, never waited out
NO_RESPONSE = re.compile(r'timeout|timed out|connection|reset by peer|EOF|TLS|dial tcp|no such host|'
                         r'unreachable|temporar|broken pipe|stream error', re.I)
SECONDARY_LIMIT = re.compile(r'secondary rate limit|abuse detection', re.I)
# GitHub's own review gates for one PR, which the ruleset also enforces at merge time: one fixed,
# read-only GraphQL query (no mutation is ever sent through the reader).
GATES = ('query($owner: String!, $name: String!, $number: Int!) { repository(owner: $owner, name: $name) { '
         'pullRequest(number: $number) { number headRefOid reviewDecision '
         'reviewThreads(first: 100) { pageInfo { hasNextPage } nodes { isResolved } } } } }')


class Unreadable(RecordError):
    """A read that still failed after its attempts: the facts it carries are unknown, so the PR waits."""

    def __init__(self, endpoint, attempts):
        self.endpoint, self.attempts = endpoint, attempts
        last = attempts[-1]
        status = (f" (HTTP {last['status']})" if last.get('status') is not None and
                  f"HTTP {last['status']}" not in last['error'] else '')
        why = (f"; {last['note']}" if last.get('note') else '')
        super().__init__(f"GitHub read failed; observation is incomplete: {last['read']}: {last['error']}{status}"
                         f"{why}; {len(attempts)} attempt{'s' if len(attempts) != 1 else ''}")

    def record(self):
        last = self.attempts[-1]
        return {'read': last['read'], 'error': last['error'], 'status': last.get('status'),
                'kind': last.get('kind'), 'attempts': len(self.attempts)}


ABSENT = '(absent)'


def shown(value):
    """A short rendering for `changed: <fact>: <old> → <new>`; the full values stay in `changes`."""
    if isinstance(value, str) and re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', value):
        return value[:12]
    text = value if isinstance(value, str) else json.dumps(value, sort_keys=True, separators=(',', ':'))
    return text if len(text) <= 100 else text[:97] + '...'


def narrowed(name, old, new):
    """The innermost differing field of two dicts, so a line names `state`, not a whole status."""
    while isinstance(old, dict) and isinstance(new, dict):
        keys = sorted(k for k in old.keys() | new.keys() if old.get(k, ABSENT) != new.get(k, ABSENT))
        if len(keys) != 1:
            break
        name, old, new = f'{name}: {keys[0]}', old.get(keys[0], ABSENT), new.get(keys[0], ABSENT)
    return name, old, new


def describe(changes):
    lines = [f"changed: {name}: {shown(old)} → {shown(new)}" for name, old, new in
             (narrowed(*c) for c in changes[:3])]
    return '; '.join(lines) + (f'; and {len(changes) - 3} more' if len(changes) > 3 else '')


class Changed(RecordError):
    """Decision facts differ between two reads of the same evidence; a fresh decision is required."""

    def __init__(self, changes):
        self.changes = changes  # [(fact, old, new)]
        self.reason = describe(changes)
        super().__init__(f'GitHub evidence changed during observation ({self.reason}); run it again')

    def record(self):
        return [{'fact': name, 'old': old, 'new': new} for name, old, new in self.changes]


def differences(old, new):
    """[(fact, old, new)] between two fact sets; a fact missing on one side is ABSENT. Facts read on
    both sides come first: a fact that is no longer read at all is a consequence, not the cause."""
    names = sorted(old.keys() | new.keys(), key=lambda name: (name not in old or name not in new, name))
    return [(name, old.get(name, ABSENT), new.get(name, ABSENT))
            for name in names if old.get(name, ABSENT) != new.get(name, ABSENT)]


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def retry_delay(failure, now):
    """(kind, retryable, delay GitHub names or None) for one failed read attempt.

    GitHub's documented order: an exhausted primary limit (x-ratelimit-remaining 0) waits until
    x-ratelimit-reset; otherwise retry-after names the delay; a secondary limit without it waits a
    minute. Server errors, timeouts, lost connections and unparseable responses are retried after
    READ_BACKOFF. Any other HTTP status is GitHub's definite answer and is not retried.
    """
    status, headers, text = failure.status, failure.headers, str(failure)
    after = headers.get('retry-after')
    try:
        if after is not None and not after.strip().isdigit():
            after = parsedate_to_datetime(after).timestamp() - server_now(headers, now)
        after = None if after is None else max(0, int(float(after) + 0.999))
    except (TypeError, ValueError, OverflowError):
        after = None
    if status in (200, 403, 429) and headers.get('x-ratelimit-remaining') == '0':  # 200: a GraphQL answer
        reset = headers.get('x-ratelimit-reset', '')
        if not reset.isdigit():
            return 'primary rate limit without a reset time', False, None
        return 'primary rate limit', True, max(1, int(int(reset) - server_now(headers, now)) + 1)
    if status in (403, 429) and (after is not None or status == 429 or SECONDARY_LIMIT.search(text)):
        return 'secondary rate limit', True, after if after is not None else SECONDARY_WAIT
    if status == 200 and SECONDARY_LIMIT.search(text):  # a GraphQL answer refused by a secondary limit
        return 'secondary rate limit', True, after if after is not None else SECONDARY_WAIT
    if status is not None and status >= 500:
        return f'server error {status}', True, after
    if failure.kind in ('timeout', 'invalid'):
        return failure.kind, True, after
    if status is None:
        # No response: a lost connection is retried; anything else (gh unconfigured) is definite.
        return 'connection', bool(NO_RESPONSE.search(text) or text in ('no response',) or
                                  text.startswith('the request could not be made')), None
    return f'HTTP {status}', False, None


def server_now(headers, fallback):
    """GitHub's own clock (the Date header) for its reset times; the local clock only without it."""
    try:
        return parsedate_to_datetime(headers['date']).timestamp()
    except (KeyError, TypeError, ValueError, IndexError, OverflowError):
        return fallback()


class Reader(GitHub):
    """Only fixed-repository GETs (and the fixed GATES query), each tried at most READ_ATTEMPTS times.

    Every response is retained for the end-of-observation revalidation. A `decision` reader compares
    only the decision facts each response carries (decision_facts); any other reader compares whole
    responses, as every reader did before. `sleep` and `clock` (wall time, for a reset without a Date
    header) are injectable; `log` collects every failed attempt, retried or final.
    """
    read_headers = True

    def __init__(self, repository, *, decision=False, sleep=None, clock=None, log=None):
        self.repository, self.decision = repository, decision
        self.sleep, self.clock = sleep or time.sleep, clock or time.time
        self.reads, self.failures = [], [] if log is None else log
        # The status contexts main's rules require, once required_checks has read them: the statuses
        # read then also carries a `required status <context>` fact for each (decision_facts).
        self.required = ()

    def call(self, endpoint, *, payload=None, paginate=False):
        if payload is not None or (endpoint != f'repos/{self.repository}' and
                                   not endpoint.startswith(f'repos/{self.repository}/')):
            raise RecordError('merge observation permits only project API reads')
        value = self.read(endpoint, paginate)
        self.reads.append((endpoint, paginate, None, deepcopy(value)))
        return value

    def gates(self, number):
        """GitHub's review decision and review threads for the PR (review_gates), read once."""
        if type(number) is not int or number <= 0:
            raise RecordError('invalid PR number')
        owner, name = self.repository.split('/')
        payload = {'query': GATES, 'variables': {'owner': owner, 'name': name, 'number': number}}
        value = self.read('graphql', False, payload)
        self.reads.append(('graphql', False, payload, deepcopy(value)))
        return review_gates(value, number)

    def read(self, endpoint, paginate, payload=None):
        """One read with its retries; Unreadable when it still fails (every attempt is in `failures`)."""
        label = (f"GraphQL review gates of #{payload['variables']['number']}" if payload is not None
                 else f'GET {endpoint}')
        attempts = []
        for attempt in range(1, READ_ATTEMPTS + 1):
            try:
                return (super().call(endpoint, paginate=paginate) if payload is None else
                        super().call(endpoint, payload=payload))
            except ReadFailure as failure:
                kind, retryable, named = retry_delay(failure, self.clock)
                error, status = str(failure), failure.status
            except RecordError as failure:  # an unclassified failure is a definite one
                kind, retryable, named = 'error', False, None
                error, status = str(failure), getattr(failure, 'status', None)
            wait = (named if named is not None else READ_BACKOFF[min(attempt, len(READ_BACKOFF)) - 1]) if retryable else None
            entry = {'read': label, 'attempt': attempt, 'error': error, 'status': status, 'kind': kind}
            final = wait is None or attempt == READ_ATTEMPTS or wait > LONGEST_WAIT
            if wait is not None and wait > LONGEST_WAIT:
                entry['note'] = f'GitHub asks to wait {wait} s, beyond the {LONGEST_WAIT} s bound; not retried'
            elif not final:
                entry['retry_in'] = wait
            self.failures.append(entry)
            attempts.append(entry)
            if final:
                raise Unreadable(endpoint, attempts)
            self.sleep(wait)

    def label(self, endpoint, payload):
        if payload is not None:
            return f"review gates of #{payload['variables']['number']}"
        return endpoint.removeprefix(f'repos/{self.repository}').lstrip('/') or 'repository'

    def extract(self, endpoint, payload, value):
        """The facts one response carries: decision_facts, or the whole response for other readers."""
        if self.decision:
            try:
                return decision_facts(self.repository, endpoint, payload, value, required=self.required)
            except (RecordError, ValueError, KeyError, TypeError, AttributeError):
                pass  # The decision rejected this shape as well; compare the whole response.
        return {f'response {self.label(endpoint, payload)}': value}

    def facts(self):
        """Every retained read's facts by name; a name read twice keeps its first value."""
        found = {}
        for endpoint, _, payload, value in self.reads:
            for name, fact in self.extract(endpoint, payload, value).items():
                found.setdefault(name, fact)
        return found

    def fact_digest(self):
        return digest(self.facts())

    def revalidate(self):
        """Read every retained response again and compare its facts (never the whole bytes for a
        decision reader). Changed names each differing fact; Unreadable names the failing read."""
        changes = []
        for endpoint, paginate, payload, value in self.reads:
            fresh = self.read(endpoint, paginate, payload)
            old = self.extract(endpoint, payload, value)
            if self.decision:
                try:
                    new = decision_facts(self.repository, endpoint, payload, fresh, required=self.required)
                except (RecordError, ValueError, KeyError, TypeError, AttributeError) as error:
                    if not any(name.startswith('response ') for name in old):
                        changes.append((self.label(endpoint, payload), 'readable', f'unreadable ({error})'))
                        continue
                    new = self.extract(endpoint, payload, fresh)
            else:
                new = self.extract(endpoint, payload, fresh)
            changes += [c for c in differences(old, new) if c not in changes]
        if changes:
            raise Changed(changes)

    def statuses(self, head):
        pages = self.call(f'repos/{self.repository}/commits/{head}/statuses?per_page=100', paginate=True)
        result = status_inventory(pages)
        latest_statuses(result)
        return result

    def jobs(self, rid, attempt):
        pages = self.call(f'repos/{self.repository}/actions/runs/{rid}/attempts/{attempt}/jobs?per_page=100', paginate=True)
        return job_inventory(pages)

    def required_checks(self, head, branch='main'):
        """The status checks that the effective rules on `branch` require, and what `head` reports
        for them: {'required': required_contexts, 'check_runs': {context: check runs of that name},
        'statuses': the head's commit statuses}.

        Halt #301: GitHub refused #126 because the required `build` had never run on its head. Each
        read is retained like any other, so it is retried and revalidated, and its facts are compared:
        the rules, one check-run listing per required name, and the statuses of required contexts.
        """
        from .merge_activation import pages  # merge_activation imports this module
        rules = pages(self.call(f'repos/{self.repository}/rules/branches/{quote(branch, safe="")}?per_page=100',
                                paginate=True), 'branch-rules')
        required = required_contexts(rules)
        names = tuple(dict.fromkeys(c['context'] for c in required))
        self.required = tuple(dict.fromkeys((*self.required, *names)))
        runs = {name: check_run_inventory(self.call(check_runs_endpoint(self.repository, head, name), paginate=True))
                for name in names}
        return {'required': required, 'check_runs': runs, 'statuses': self.statuses(head) if names else []}


def status_inventory(pages):
    if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
        raise RecordError('incomplete status pages')
    return [s for p in pages for s in p]


def job_inventory(pages):
    if not isinstance(pages, list) or not pages or any(not isinstance(p, dict) or
            not isinstance(p.get('jobs'), list) or type(p.get('total_count')) is not int for p in pages):
        raise RecordError('incomplete job pages')
    jobs = [j for p in pages for j in p['jobs']]
    if (any(p['total_count'] != len(jobs) for p in pages) or
            any(not isinstance(j, dict) or type(j.get('id')) is not int for j in jobs) or
            len({j['id'] for j in jobs}) != len(jobs)):
        raise RecordError('truncated or duplicate job inventory')
    return jobs


def required_contexts(rules):
    """[{'context', 'integration_id' or None}] of every required_status_checks rule among the effective
    rules for a branch (each row as GitHub lists it); a malformed rule or entry raises."""
    found = []
    for rule in rules:
        if not isinstance(rule, dict):
            raise RecordError('invalid branch-rules inventory')
        if rule.get('type') != 'required_status_checks':
            continue
        entries = (rule.get('parameters') or {}).get('required_status_checks')
        if not isinstance(entries, list) or any(
                not isinstance(e, dict) or not isinstance(e.get('context'), str) or not e['context'] or
                not (e.get('integration_id') is None or type(e['integration_id']) is int) for e in entries):
            raise RecordError('invalid required status checks')
        found += [{'context': e['context'], 'integration_id': e.get('integration_id')} for e in entries]
    return [dict(c) for c in dict.fromkeys(tuple(sorted(c.items())) for c in found)]


def check_runs_endpoint(repository, head, name):
    """The check runs of one name on one head, every attempt (`filter=all`): one listing per required
    check, so its facts are exactly that check's runs and an unrelated job's progress is no fact."""
    return f"repos/{repository}/commits/{head}/check-runs?check_name={quote(name, safe='')}&filter=all&per_page=100"


def check_run_inventory(pages):
    if not isinstance(pages, list) or not pages or any(not isinstance(p, dict) or
            not isinstance(p.get('check_runs'), list) or type(p.get('total_count')) is not int for p in pages):
        raise RecordError('incomplete check-run pages')
    runs = [r for p in pages for r in p['check_runs']]
    if (any(p['total_count'] != len(runs) for p in pages) or
            any(not isinstance(r, dict) or type(r.get('id')) is not int for r in runs) or
            len({r['id'] for r in runs}) != len(runs)):
        raise RecordError('truncated or duplicate check-run inventory')
    return runs


def newest_statuses(statuses, contexts):
    """{context: its newest commit status (highest ID)} for these contexts, validated as latest_statuses."""
    latest_statuses(statuses)
    newest = {}
    for status in statuses:
        if status['context'] in contexts and status['id'] > newest.get(status['context'], {}).get('id', 0):
            newest[status['context']] = status
    return newest


def review_gates(value, number):
    """A GATES answer: the head GitHub judged, its review decision, and unresolved review threads
    (None when more than one page of threads exists). A malformed answer raises."""
    data = value.get('data') if isinstance(value, dict) and not value.get('errors') else None
    pr = (data.get('repository') or {}).get('pullRequest') if isinstance(data, dict) else None
    threads = pr.get('reviewThreads') if isinstance(pr, dict) else None
    if (not isinstance(pr, dict) or pr.get('number') != number or not isinstance(threads, dict) or
            not isinstance(threads.get('nodes'), list) or not isinstance(threads.get('pageInfo'), dict)):
        raise RecordError('incomplete review gate read')
    unresolved = sum(1 for t in threads['nodes'] if not (isinstance(t, dict) and t.get('isResolved') is True))
    return {'head': pr.get('headRefOid'), 'review_decision': pr.get('reviewDecision'),
            'unresolved_threads': unresolved if threads['pageInfo'].get('hasNextPage') is False else None}


# Decision facts: for each response the decision reads, exactly the fields it consumes, extracted by
# the same parsing (pull, latest_statuses, the comment, job, review and halt inventories). A field the
# decision never reads (labels, updated_at, counters, URLs, another PR) is not a fact, so its change
# never forces a fresh decision. An endpoint without an extractor is compared as a whole response.
def relevant_comment(body):
    """A comment the review and halt readers parse: a record, a contest, or a `/sphereceti` or
    `@sphereceti` directive line (any indentation; a superset of what the parsers accept)."""
    return isinstance(body, str) and (MARKER in body or CONTEST in body or any(
        line.lstrip().lower().startswith(('/sphereceti', '@sphereceti')) for line in body.splitlines()))


def comment_facts(number, pages):
    if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
        raise RecordError('incomplete comments response')
    comments = [c for p in pages for c in p]
    if any(not isinstance(c, dict) or type(c.get('id')) is not int for c in comments) or (
            len({c['id'] for c in comments}) != len(comments)):
        raise RecordError('invalid comment response')
    return {f'sphereceti comments on #{number}': [
        {'id': c['id'], 'body': digest(c['body']), 'issue_url': c.get('issue_url'),
         'user': {k: (c.get('user') or {}).get(k) for k in ('id', 'type')},
         'app': (c.get('performed_via_github_app') or {}).get('id'),
         'author_association': c.get('author_association'),
         'created_at': c.get('created_at'), 'updated_at': c.get('updated_at')}
        for c in sorted(comments, key=lambda c: c['id']) if relevant_comment(c.get('body'))]}


def pull_facts(repository, number, pr):
    check_pull(pr, repository, number)
    return {'state': pr['state'], 'merged': pr['merged'], 'draft': pr['draft'],
            'mergeable': {'mergeable': pr['mergeable'], 'mergeable_state': pr['mergeable_state']},
            'auto-merge': pr.get('auto_merge'), 'head': pr['head']['sha'],
            'head repository': ((pr['head'] or {}).get('repo') or {}).get('full_name'),
            'base': pr['base']['sha'], 'base ref': pr['base']['ref'],
            'author': {'id': pr['user']['id'], 'login': pr['user'].get('login')},
            'description': digest(pr['title'] + '\n\n' + (pr['body'] or '')),
            'changed files count': pr.get('changed_files')}


def status_facts(pages):
    latest = latest_statuses(status_inventory(pages))
    keep = ('id', 'state', 'description', 'url', 'target_url', 'created_at')
    return {f'trusted status {name}': None if name not in latest else
            {**{k: latest[name].get(k) for k in keep},
             'creator': {k: (latest[name].get('creator') or {}).get(k) for k in ('id', 'type')}}
            for name in (*CONTEXTS, MERGE_CONTEXT)}


def required_status_facts(pages, required):
    """The newest status of each ruleset-required context that is not a trusted one (those are facts
    already): what the required-check gate reads from the statuses (merge_controller.required_states)."""
    newest = newest_statuses(status_inventory(pages), required)
    return {f'required status {name}': None if name not in newest else
            {**{k: newest[name].get(k) for k in ('id', 'state', 'created_at')},
             'creator': {k: (newest[name].get('creator') or {}).get(k) for k in ('id', 'type')}}
            for name in required if name not in (*CONTEXTS, MERGE_CONTEXT)}


def check_run_facts(pages):
    """Each check run of the listed name: what the required-check gate reads (merge_controller.required_states)."""
    return [{**{k: r.get(k) for k in ('id', 'name', 'head_sha', 'status', 'conclusion')},
             'app': (r.get('app') or {}).get('id') if isinstance(r.get('app'), dict) else r.get('app')}
            for r in sorted(check_run_inventory(pages), key=lambda r: r['id'])]


RUN_FIELDS = ('id', 'run_attempt', 'workflow_id', 'path', 'event', 'status', 'conclusion', 'head_sha',
              'head_branch', 'display_title', 'created_at')


def run_facts(rid, run):
    if not isinstance(run, dict):
        return {f'run {rid}': run}
    prs = run.get('pull_requests')
    return {f'run {rid}': {**{k: run.get(k) for k in RUN_FIELDS},
                           'repository': (run.get('repository') or {}).get('full_name'),
                           'head_repository': (run.get('head_repository') or {}).get('full_name'),
                           'pull_requests': [{'number': p.get('number'), 'head': (p.get('head') or {}).get('sha'),
                                              'base': (p.get('base') or {}).get('sha')}
                                             if isinstance(p, dict) else p for p in prs]
                           if isinstance(prs, list) else prs}}


def file_facts(pages):
    if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
        raise RecordError('incomplete PR file pages')
    files = [f for p in pages for f in p]
    if any(not isinstance(f, dict) or not isinstance(f.get('filename'), str) for f in files):
        raise RecordError('invalid PR file entry')
    return {'file list': [[f['filename'], f.get('status'), f.get('previous_filename')] for f in files]}


def review_facts(pages_value):
    from .merge_activation import pages  # merge_activation imports this module
    reviews = pages(pages_value, 'review')
    if any(type(r.get('id')) is not int or not isinstance(r.get('user'), dict) or
           type(r['user'].get('id')) is not int or not isinstance(r.get('state'), str) for r in reviews):
        raise RecordError('invalid review inventory')
    # formal_approval reads only these states; a COMMENTED review cannot change its answer.
    return {'formal reviews': [
        {'id': r['id'], 'user': r['user']['id'], 'type': r['user'].get('type'), 'state': r['state'],
         'commit_id': r.get('commit_id'), 'author_association': r.get('author_association')}
        for r in sorted(reviews, key=lambda r: r['id']) if r['state'] in ('APPROVED', 'CHANGES_REQUESTED', 'DISMISSED')]}


def halt_facts(pages):
    if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
        raise RecordError('incomplete halt inventory')
    issues = [i for p in pages for i in p]
    return {'halt issues': [{'number': i.get('number'), 'created_at': i.get('created_at'),
                             'marker': controller_halt.marker(i)}
                            for i in sorted(issues, key=lambda i: i.get('number', 0) if isinstance(i, dict) else 0)
                            if controller_halt.marker(i) is not None]}


def rows(value, name):
    if not isinstance(value, list) or not value or any(not isinstance(p, list) for p in value):
        raise RecordError(f'incomplete {name} inventory')
    found = [r for p in value for r in p]
    if any(not isinstance(r, dict) for r in found):
        raise RecordError(f'invalid {name} inventory')
    return found


def activity_facts(page):
    valid = (isinstance(page, list) and len(page) == 1 and isinstance(page[0], dict) and
             isinstance(page[0].get('after'), str) and isinstance(page[0].get('timestamp'), str))
    return {'main activity': {k: page[0].get(k) for k in ('after', 'timestamp', 'activity_type')} if valid else None}


def gate_facts(number, value):
    gates = review_gates(value, number)
    return {'review gates head': gates['head'], 'review decision': gates['review_decision'],
            'unresolved review threads': gates['unresolved_threads']}


SHORT = lambda sha: sha[:12]
STATUSES = r'/commits/[0-9a-f]{40}/statuses\?per_page=100'
EXTRACTORS = (
    (r'', lambda r, m, v: {'repository settings': {'full_name': v.get('full_name'),
                                                  'squash_visible': 'allow_squash_merge' in v,
                                                  'allow_squash_merge': v.get('allow_squash_merge')}}),
    (r'/pulls/(?P<n>[1-9][0-9]*)', lambda r, m, v: pull_facts(r, int(m['n']), v)),
    (r'/pulls/[1-9][0-9]*/files\?per_page=100', lambda r, m, v: file_facts(v)),
    (r'/pulls/[1-9][0-9]*/reviews\?per_page=100', lambda r, m, v: review_facts(v)),
    (r'/pulls\?state=open&base=main&per_page=100',
     lambda r, m, v: {'open PRs': sorted(p['number'] for p in rows(v, 'sweep'))}),
    (r'/commits/(?P<ref>[^/?]+)', lambda r, m, v: {unquote(m['ref']): v['sha']}),
    (STATUSES, lambda r, m, v: status_facts(v)),
    (r'/commits/[0-9a-f]{40}/check-runs\?check_name=(?P<name>[^&]+)&filter=all&per_page=100',
     lambda r, m, v: {f"required check runs {unquote(m['name'])}": check_run_facts(v)}),
    (r'/actions/runs/(?P<id>[1-9][0-9]*)', lambda r, m, v: run_facts(m['id'], v)),
    (r'/actions/runs/(?P<id>[1-9][0-9]*)/attempts/(?P<a>[1-9][0-9]*)/jobs\?per_page=100',
     lambda r, m, v: {f"run {m['id']} attempt {m['a']} jobs": [
         {k: j.get(k) for k in ('id', 'name', 'run_id', 'run_attempt', 'status', 'conclusion', 'started_at',
                                'completed_at')} for j in job_inventory(v)]}),
    (r'/issues/(?P<n>[1-9][0-9]*)/comments\?per_page=100', lambda r, m, v: comment_facts(m['n'], v)),
    (r'/issues\?creator=github-actions%5Bbot%5D&state=all&per_page=100', lambda r, m, v: halt_facts(v)),
    (r'/compare/(?P<a>[^./?]+)\.\.\.(?P<b>[^./?]+)',
     lambda r, m, v: {f"compare {SHORT(m['a'])}...{SHORT(m['b'])}": {
         'status': v.get('status'), 'merge_base': (v.get('merge_base_commit') or {}).get('sha')}}),
    (r'/git/commits/(?P<sha>[0-9a-f]{40})',
     lambda r, m, v: {f"commit {SHORT(m['sha'])}": {
         'sha': v.get('sha'), 'tree': (v.get('tree') or {}).get('sha'),
         'parents': [p.get('sha') if isinstance(p, dict) else p for p in v.get('parents')]
         if isinstance(v.get('parents'), list) else v.get('parents')}}),
    (r'/git/trees/(?P<sha>[0-9a-f]{40})\?recursive=1',
     lambda r, m, v: {f"tree {SHORT(m['sha'])}": {'truncated': v.get('truncated'), 'entries': digest(
         [[e.get('path'), e.get('mode'), e.get('sha'), e.get('type')] if isinstance(e, dict) else e
          for e in v.get('tree') or []])}}),
    (r'/activity\?ref=refs%2Fheads%2F(?P<b>[^&]+)&direction=desc&per_page=1', lambda r, m, v: activity_facts(v)),
    (r'/branches/(?P<b>[^/?]+)', lambda r, m, v: {f"branch {m['b']}": {
        k: v.get(k) for k in ('name', 'protected', 'protection')}}),
    (r'/rules/branches/(?P<b>[^/?]+)\?per_page=100', lambda r, m, v: {f"rules on {m['b']}": rows(v, 'branch-rules')}),
    (r'/rulesets\?includes_parents=true&per_page=100', lambda r, m, v: {'rulesets': [
        {k: x.get(k) for k in ('id', 'enforcement', 'source_type', 'source', 'target')} for x in rows(v, 'ruleset')]}),
    (r'/rulesets/(?P<id>[1-9][0-9]*)', lambda r, m, v: {f"ruleset {m['id']}": {
        **{k: v.get(k) for k in ('id', 'enforcement', 'target', 'rules', 'bypass_actors', 'current_user_can_bypass')},
        'bypass_visible': 'bypass_actors' in v, 'view_visible': 'current_user_can_bypass' in v}}),
)


def decision_facts(repository, endpoint, payload, value, *, required=()):
    """{fact name: value} for one response; see EXTRACTORS. Malformed responses raise, as they do
    for the decision; a response without an extractor is one fact holding the whole response.
    `required` names the status contexts main's rules require (Reader.required_checks): a statuses
    read then also carries `required status <context>` for each one that is not a trusted context."""
    if endpoint == 'graphql' and payload is not None and payload.get('query') == GATES:
        return gate_facts(payload['variables']['number'], value)
    prefix = f'repos/{repository}'
    if endpoint == prefix or endpoint.startswith(prefix + '/'):
        rest = endpoint[len(prefix):]
        for pattern, extract in EXTRACTORS:
            match = re.fullmatch(pattern, rest)
            if match:
                facts = extract(repository, match, value)
                if required and pattern == STATUSES:
                    facts.update(required_status_facts(value, required))
                return facts
    return {f"response {endpoint.removeprefix(prefix).lstrip('/') or 'repository'}": value}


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
    return check_pull(client.call(f'repos/{project.repository}/pulls/{number}'), project.repository, number)


def check_pull(pr, repository, number):
    # Missing/unknown fields fail, including GitHub's explicit null mergeability state.
    for key in ('number','state','merged','draft','mergeable','mergeable_state','head','base','user','title','body'):
        if key not in pr: raise RecordError('incomplete PR response')
    if (type(pr['number']) is not int or pr['number'] != number or
            pr['base']['repo']['full_name'] != repository or type(pr['user']['id']) is not int):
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
                                                         pr['user']['id'], replay, current_review=review)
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


def not_approving(review):
    """Reviewers whose latest official record in this assessment does not approve."""
    return sorted(r.split(': ', 1)[0] for r in review.get('reasons') or [] if r.endswith(': ' + NOT_APPROVING))


def carry_review(repo, comments, context, policy, current, approve, author, replay, *, current_review):
    """A review on an older head that carries over to this head through update-branch merges only.

    Candidates are authorized, complete, non-advisory records on other heads, newest first. Each
    must pass carry_over's rule; its record is then assessed unchanged against the older head's
    context replayed at current main, so its own bindings, contests and verdicts still apply.
    Every authorized reviewer's latest official record on this head must still approve: one that
    does not (`current_review`, this head's own assessment) blocks every carry-over. Only the
    newest reviewed head on the update-branch chain can carry over: an older head is refused when
    a head between it and this one has official records, and if those do not approve, nothing
    older carries. Returns (review or None, attempts with precise reasons).
    """
    heads = {}
    for _, (_, record) in sorted(collect_records(comments, context, policy).items(), reverse=True):
        if (record['head'] != context['head'] and not record['advisory'] and record['completion'] == 'complete'
                and record['execution_mode'] in ('commit', 'manual')):
            heads.setdefault(record['head'], []).append(record)
    refusing = not_approving(current_review)
    refused = 'a later record on the current head does not approve: ' + ', '.join(refusing)
    attempts, source = [], GitSource(repo)
    for older, records in heads.items():
        if has_commit(repo, older):
            result = carry(source, older, context['head'], current, [r['tooling_revision'] for r in records])
        else:
            # Only the current head's history is fetched (for a fork, through refs/pull/N/head). A head
            # outside it, such as one force-pushed away, is no update-branch ancestor, so nothing carries.
            result = {'carried': False, 'from': older, 'to': context['head'], 'via': [], 'changed_inputs': {},
                      'library_root_only': False, 'unrelated_changes': [],
                      'reason': f"the reviewed head {older[:12]} is not reachable from the current head "
                                f"{context['head'][:12]} (refs/pull/{context['pr']}/head no longer contains it, "
                                'e.g. after a force-push); its review cannot carry over'}
        attempts.append(result)
        if not result['carried']:
            continue
        if refusing:
            result.update(carried=False, reason=refused)
            continue
        # `via` runs from this head back towards `older`; any head after the first lies in between.
        newer = next((m['merge'] for m in result['via'][1:] if m['merge'] in heads), None)
        if newer:
            # Only the verdicts of its reviewers' latest records are read here; its own attempt
            # assesses it in full.
            against = not_approving(assess_records(comments, {**context, 'head': newer}, policy, lambda _: True,
                                                   author))
            result.update(carried=False, reason=(
                f'a later record on {newer[:12]} does not approve: ' + ', '.join(against) if against else
                f'{newer[:12]} is a newer reviewed head; only the newest reviewed head can carry over'))
            continue
        denied = []
        for base in dict.fromkeys(r['base'] for r in records):
            review = assess_records(comments, replay(older, base), policy, approve, author)
            if review.get('review_safe') is True:
                review.update(head=context['head'], carried_from=older, carry=result)
                return review, attempts
            denied += review.get('reasons') or []
        result.update(carried=False, reason=f'the review of {older[:12]} is not accepted: ' + '; '.join(denied[:3]))
    return None, attempts


def observe(args, project, *, client=None):
    client = client or Reader(project.repository, decision=True)
    ev = collect(args, project, client)
    refs, current = ev['refs'], ev['current']
    if ev['missing']:
        client.revalidate()
        return failures(evidenced({'schema_version':1, 'mode':'observation', 'repository':project.repository,
                                   'pr':args.pr, 'head':refs['head'], 'base':refs['base'], 'tooling':current,
                                   'eligibility':'human_review',
                                   'reasons':['approved main lacks '+p for p in ev['missing']],
                                   'merge_eligible':False, 'merge_allowed':False, 'activation_verified':False},
                                  client), client)
    result = decide(ev['context'], ev['scope'], ev['review'], ev['checks'], ev['pr'], ev['policy'], current_main=current)
    result.update(scope=ev['scope'], review=ev['review'], checks=ev['checks'],
                  check_policy_digest=ev['check_policy_digest'])
    client.revalidate()
    evidenced(result, client)
    result['evidence_digest'] = hashlib.sha256(json.dumps(result,sort_keys=True).encode()).hexdigest()
    return failures(result, client)


def evidenced(result, client):
    """The digest of the reader's facts (decision facts for a decision reader) joins the evidence."""
    if hasattr(client, 'fact_digest'):
        result['fact_digest'] = client.fact_digest()
    return result


def failures(result, client):
    """Every failed read attempt, retried or final. Kept outside the evidence digest: a retried read
    changes no fact, so two observations of the same facts keep the same digest."""
    if getattr(client, 'failures', None):
        result['read_failures'] = list(client.failures)
    return result


def add_parser(commands):
    p = commands.add_parser('merge-observe', help='read-only shared merge eligibility observation')
    p.add_argument('pr', type=int)
    p.add_argument('--json', action='store_true')
    p.add_argument('--source-repo', type=Path, help='fully materialized local Git objects; authority still comes from remote main')
    p.add_argument('--dependencies-dir', type=Path, help='optional existing pinned dependency Git stores')
    p.add_argument('--cache-dir', type=Path, default=Path('~/.cache/sphereceti/merge-observation'), help='source-only evidence cache')
    p.add_argument('--operator-config', type=Path, help='preferences only; cannot change eligibility policy')
