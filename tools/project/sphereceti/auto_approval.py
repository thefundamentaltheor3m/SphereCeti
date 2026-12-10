"""Read-only decision: would SphereCeti automatically approve this proof PR, and why?

Nothing here reviews, approves, posts, merges, or calls a model provider. The decision reuses merge
observation's GET-only reader and evidence collection (`merge_observation.collect`), the trusted
run assessor (`merge_checks.assess_checks`), the scope gate (`gate.evaluate`), and the official
record reader (`review_records.assess_records`). It adds only the proof-topic path rule, reviewer
independence, and pull-request predicates that do not depend on an existing GitHub approval, so it
can run before GitHub considers the PR mergeable. Proof PRs never edit the library root
`SphereCeti.lean`: the `SphereCeti.*` Lake glob builds every topic module, and the compiled audit
enumerates every source, so a root edit is an ordinary human-review change.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
from urllib.parse import quote

from .config import ConfigError, local_path
from .gate import CONFIG, GateError, blob, git, path_class, tree
from .local_review import DOCUMENTS, RUBRICS
from .carry_over import (NOT_REVIEW_INPUTS, ROOT_MODULE, SPEC_DOCUMENTS, GitSource, currency, digest,
                         input_category, merged_test, merged_tree, rows, switched_on)
from .merge_checks import TOOLING_ATTESTATION, assess_merge, latest_statuses, timestamp
from .merge_observation import Reader, collect
from .review_records import RecordError, collect_records
from .worker_checks import HUMAN_SCOPE, STALE_BASE

FILE_LIMIT = 3000  # GitHub lists at most 3000 files for a pull request.
SCOPE_FAILURE = 'trusted-scope is not successful'
AUDIT_BINDING = ('trusted candidate: the approved pull_request_target workflow run attempt named by '
                 'trusted-build, whose candidate job ran the approved tooling\'s scripts/check_audits.py '
                 '(via scripts/sandbox-build.sh) on the exact head; run head_sha is the PR head, and the '
                 'trusted-build status attests the run\'s github.workflow_sha, which assess_checks requires '
                 'to equal the current approved main (#48)')
HUMAN_ROUTES = (
    ('roadmap specification', lambda p: p.startswith('SphereCetiRoadmap/') or p in SPEC_DOCUMENTS),
    ('library root', lambda p: p == ROOT_MODULE),
    ('dependencies', lambda p: p in CONFIG or p in ('uv.lock', 'pyproject.toml')),
    ('CI', lambda p: p.startswith('.github/')),
    ('review policy', lambda p: p.startswith(('policy/', 'tools/review/'))),
    ('merge machinery', lambda p: p.startswith(('tools/project/sphereceti/', 'scripts/'))),
    ('infrastructure', lambda p: p.startswith(('tests/', 'tools/', 'docs/'))),
    ('protected library module', lambda p: p.startswith('SphereCeti/') and path_class(p) == 'protected'),
)


def change(repo, base, head):
    """The PR's own change from `base` to `head`, as carry_over compares it (modes and blob IDs)."""
    return digest(rows(GitSource(repo), base, head))


def merge_base(repo, main, head):
    bases = git(repo, 'merge-base', '--all', main, head).decode().split()
    if len(bases) != 1:
        raise RecordError('the head and current main need one unambiguous merge base')
    return bases[0]


def merge_tree(repo, main, head):
    """Tree of `head` merged into `main`, as Git computes it; None on conflict. No object is written
    into `repo`: new objects go to a temporary directory with `repo`'s objects as an alternate."""
    with merged_tree(repo, main, head) as merged:
        return merged.tree if merged else None


def changed_categories(repo, revisions, current):
    """Every path changed between any of `revisions` and `current`, by input category (None: not an input)."""
    changed = {}
    for revision in sorted(set(revisions)):
        for path in git(repo, 'diff', '--name-only', '--no-renames', '-z', revision, current).decode().split('\0'):
            if path:
                changed.setdefault(input_category(path) or 'not a review input', set()).add(path)
    return changed


def review_inputs(repo, current, head, diff_base, review, comments, context, policy, *, author=None, library=None,
                  predicted=None):
    """Measure, per accepted review, what changed on main since it ran, whether the PR's own change
    is still the reviewed one, and (carry_over.currency) which verdicts stand and which must run again.
    None when no review was accepted for this head. `library(own, changed)` runs the relaxed rule's
    library test in current main merged with the head. With the policy switch `relaxed_carry_over`
    on, that evaluation is `carry_over` and decides; off, it is `relaxed_carry_over_prediction` and
    decides nothing (`predicted` is the relaxed rule's assessment of this head's records)."""
    selected = set((review.get('selected_comments') or {}).values())
    if review.get('review_safe') is not True or not selected:
        return None
    records = collect_records(comments, context, policy)
    full = [records[c][1] for c in sorted(selected) if c in records]
    revisions = sorted({r['tooling_revision'] for r in full})
    changed = changed_categories(repo, revisions, current)
    inputs = {k: sorted(v) for k, v in sorted(changed.items()) if k != 'not a review input'}
    main_base = merge_base(repo, current, head)
    carried = review.get('carry') if review.get('carried_from') else None
    # A review carried over from an update-branch ancestor already proved its change identical.
    identical = (carried['same_change'] is True if carried else
                 bool(revisions) and change(repo, diff_base, head) == change(repo, main_base, head))
    on = switched_on(policy)
    evaluation = review.get('currency')
    if evaluation is None:
        def since(revs):
            found = changed_categories(repo, revs, current)
            return {k: sorted(v) for k, v in sorted(found.items()) if k != 'not a review input'}
        seen = review if on else predicted or {}
        denied = {r.split(': ', 1)[0] for r in seen.get('reasons') or [] if ': ' in r}
        rescoped = [(actor, cid, records[cid][1]) for actor, cid in sorted((seen.get('rescoped') or {}).items())
                    if cid in records and actor not in denied]
        try:
            own = [r[0] for r in rows(GitSource(repo), main_base, head)]
            evaluation = currency(full, rescoped, author=author, identical=(identical, None), changed=since,
                                  library=lambda paths: (library or merged_test(None))(own, paths))
        except (RecordError, GateError, ValueError, KeyError, TypeError) as error:
            if on:
                raise
            evaluation = {'rule': None, 'satisfied': False, 'reasons': [f'no prediction ({error})']}
        if not on and denied & {actor for actor, _ in (seen.get('rescoped') or {}).items()}:
            evaluation = {**evaluation, 'satisfied': False, 'ran_again': [],
                          'reasons': [r for r in seen['reasons'] if r.split(': ', 1)[0] in denied] + evaluation['reasons']}
    out = {'reviewed_at_main': revisions, 'main': current, 'changed_inputs': inputs,
           'unrelated_changes': sorted(changed.get('not a review input', ())),
           'library_root_only': set(inputs) == {'library root'},
           'reviewed_diff_base': diff_base, 'main_diff_base': main_base, 'change_identical': bool(revisions) and identical,
           'carried_from': review.get('carried_from'),
           'carried_via': [m['merge'] for m in carried['via']] if carried else []}
    out['carry_over' if on else 'relaxed_carry_over_prediction'] = evaluation
    return out


def human_route(path):
    for name, matches in HUMAN_ROUTES:
        if matches(path):
            return f'{name} requires human approval'
    return 'outside the proof-topic allowlist'


def glob(pattern):
    """`*` and `?` stay within one path segment; `**` is a whole segment matching any depth."""
    if any(c in pattern for c in '[]{}!'):
        raise ConfigError('assumed proof paths support only *, ? and whole-segment **')
    out, parts = [], pattern.split('/')
    for i, part in enumerate(parts):
        last = i == len(parts) - 1
        if part == '**':
            out.append('.*' if last else '(?:[^/]+/)*')
            continue
        if '**' in part:
            raise ConfigError('** must be a whole path segment')
        out.append(''.join('[^/]*' if c == '*' else '[^/]' if c == '?' else re.escape(c) for c in part)
                   + ('' if last else '/'))
    return re.compile(''.join(out) + r'\Z')


def proof_paths(policy, assumed):
    """Effective allowlist: the approved policy's prefixes, or an explicitly hypothetical glob list."""
    if assumed:
        patterns = []
        for pattern in assumed:
            local_path(pattern, 'assumed proof path')
            if not pattern.startswith('SphereCeti/'):
                raise ConfigError('assumed proof paths must lie in the proof library SphereCeti/')
            patterns.append(pattern)
        regexes = [glob(p) for p in patterns]
        return {'source': 'assumed', 'hypothetical': True, 'patterns': patterns,
                'match': lambda path: any(r.fullmatch(path) for r in regexes)}
    prefixes = list(policy.mathematical_paths) if policy else []
    # The same prefix semantics as gate.evaluate's permitted().
    return {'source': 'policy', 'hypothetical': False, 'patterns': prefixes,
            'match': lambda path: any(path == p or path.startswith(p.rstrip('/') + '/') for p in prefixes)}


def pull_files(client, repository, pr):
    """The PR's complete changed-file list; pagination gaps or GitHub's file cap are errors."""
    pages = client.call(f'repos/{repository}/pulls/{pr["number"]}/files?per_page=100', paginate=True)
    if not isinstance(pages, list) or not pages or any(not isinstance(p, list) for p in pages):
        raise RecordError('incomplete PR file pages')
    files = [f for page in pages for f in page]
    expected = pr.get('changed_files')
    if type(expected) is not int or expected < 1 or expected >= FILE_LIMIT:
        raise RecordError('PR changed-file count is missing or at GitHub\'s listing limit; inventory may be truncated')
    if len(files) != expected:
        raise RecordError(f'PR file inventory is truncated or inconsistent ({len(files)} listed, {expected} changed)')
    names = set()
    for f in files:
        if (not isinstance(f, dict) or not isinstance(f.get('filename'), str) or not f['filename'] or
                not isinstance(f.get('status'), str) or f['filename'] in names or
                ('previous_filename' in f and f['previous_filename'] is not None and
                 not isinstance(f['previous_filename'], str))):
            raise RecordError('invalid or duplicate PR file entry')
        names.add(f['filename'])
    return files


def assess_paths(repo, files, scope, proof):
    """Requirement 1 from the API file list, cross-checked against the exact Git trees."""
    head_tree, base_tree = tree(repo, scope['head']), tree(repo, scope['diff_base'])
    allowed = lambda p: path_class(p) == 'library' and proof['match'](p)
    listed = {f['filename'] for f in files} | {f['previous_filename'] for f in files if f.get('previous_filename')}
    exact = {c['path'] for c in scope['changes']}
    eligible, ineligible, problems = [], [], []
    if not proof['patterns']:
        problems.append('no proof-topic paths are approved (policy mathematical_paths is empty); '
                        'a hypothetical allowlist must be assumed explicitly')
    if listed != exact:
        problems.append('the GitHub file list differs from the exact Git diff: ' +
                        ', '.join(sorted(listed ^ exact)))
    # Only the PR's own change counts here; such a change is also an ineligible dependencies path. A
    # behind head whose configuration differs only because main changed it is judged by review_inputs
    # (a dependencies change on main) and by the trusted build of the head merged into current main.
    if scope.get('config_attested') is not True and any(c['path'] in CONFIG for c in scope['changes']):
        problems.append('candidate dependency configuration differs from approved main')
    for f in sorted(files, key=lambda f: f['filename']):
        path, status = f['filename'], f['status']
        if status not in ('added', 'modified'):
            reason = (f"renamed from {f.get('previous_filename')}; renames are not eligible" if status == 'renamed'
                      else f'{status} files are not eligible')
        elif not allowed(path):
            reason = human_route(path)
        elif path not in head_tree or head_tree[path].mode != '100644' or (
                path in base_tree and base_tree[path].mode != '100644') or (status == 'added') != (path not in base_tree):
            reason = 'not a regular non-executable file at both revisions, or its status disagrees with Git'
        else:
            reason = None
        (ineligible.append({'path': path, 'status': status, 'reason': reason}) if reason else eligible.append(path))
    return {'passed': not ineligible and not problems and bool(files), 'eligible': eligible,
            'ineligible': ineligible, 'problems': problems}


def main_update(client, repository, branch):
    """Diagnostic only: the latest push or merge that moved the default branch, or None."""
    ref = quote(f'refs/heads/{branch}', safe='')
    try:
        page = client.call(f'repos/{repository}/activity?ref={ref}&direction=desc&per_page=1')
    except RecordError:
        return None
    if (not isinstance(page, list) or len(page) != 1 or not isinstance(page[0], dict) or
            not isinstance(page[0].get('after'), str) or not isinstance(page[0].get('timestamp'), str)):
        return None
    return {k: page[0].get(k) for k in ('after', 'timestamp', 'activity_type')}


def run_after_main(run, update, current):
    """Diagnostic only: was the run created after main last moved to the current tooling?

    Timestamps never decide. The authority is the trusted-build attestation of github.workflow_sha,
    checked by assess_checks; this only helps explain a stale or missing attestation.
    """
    if not isinstance(run, dict) or not update:
        return None
    try:
        return update['after'] == current and timestamp(run.get('created_at')) > timestamp(update['timestamp'])
    except (ValueError, TypeError, RecordError):
        return None


def requirement(name, passed, summary, **evidence):
    status = 'not_assessed' if passed is None else 'pass' if passed else 'fail'
    return {'id': name, 'status': status, 'summary': summary, 'evidence': evidence}


def pull_request_state(pr, context, current):
    reasons = []
    if pr['state'] != 'open' or pr['merged'] is not False: reasons.append('PR is not open and unmerged')
    if pr['draft'] is not False: reasons.append('PR is a draft')
    if pr['base']['ref'] != 'main' or pr['base']['repo']['full_name'] != context['repository']:
        reasons.append('PR does not target main of this repository')
    # GitHub's base.sha is a snapshot that does not follow main, so it is never compared with main.
    # Currency comes from current main itself: the review's inputs and change (review_inputs), and
    # the trusted build of the head merged into current main (trusted_checks). A head behind main is
    # approvable; landing it needs an up-to-date head (merge-controller.md).
    if pr['head']['sha'] != context['head']: reasons.append('PR head moved during the decision')
    # Mergeability here is conflict state only. `blocked` (an approval or check still required)
    # and `unstable` are acceptable: the approval is what a bot would issue after this decision.
    if pr['mergeable'] is False or pr['mergeable_state'] == 'dirty': reasons.append('PR conflicts with main')
    elif pr['mergeable'] is not True or pr['mergeable_state'] in ('unknown', 'draft'):
        reasons.append(f"GitHub mergeability is indeterminate ({pr['mergeable_state']}); retry")
    return reasons


def decide_approval(ev, paths, proof, *, comments):
    """One deterministic conjunction over collected evidence. It cannot authorize any action."""
    pr, current, policy = ev['pr'], ev['current'], ev['policy']
    scope, context, review, checks = ev['scope'], ev['context'], ev['review'], ev['checks']
    author = pr['user']['id']
    author_identity = f'user:{author}'
    requirements = []

    requirements.append(requirement(
        'paths', paths['passed'], 'every changed path is an eligible proof path',
        allowlist=proof['patterns'], allowlist_source=proof['source'], eligible=paths['eligible'],
        ineligible=paths['ineligible'], problems=paths['problems'],
        root_rule=f'proof PRs never edit {ROOT_MODULE}; the SphereCeti.* Lake glob builds every topic module'))

    latest = latest_statuses(ev['statuses'])
    scope_status = latest.get('trusted-scope') or {}
    # STALE_BASE compares GitHub's base.sha snapshot with main; the tested merge with current main
    # replaces it. The merge proof is part of the build: the run built and audited that merge.
    build_reasons = ([r for r in checks['reasons'] if r not in (SCOPE_FAILURE, STALE_BASE)] +
                     assess_merge(ev['statuses'], {'repository': context['repository'], 'head': ev['refs']['head'],
                                                   'tooling': current}, (ev.get('merge') or {}).get('tree'),
                                  ev['settings']))
    attestation = TOOLING_ATTESTATION.fullmatch((latest.get('trusted-build') or {}).get('description') or '')
    bound = [k for k in ('repository', 'head', 'base', 'tooling') if checks.get(k) != context.get(k)]
    bound += [f'scope {k}' for k in ('repository', 'head', 'base', 'diff_base', 'dependency_digest', 'tooling')
              if scope.get(k) != context.get(k)]
    accepted_scope = None
    if SCOPE_FAILURE in checks['reasons']:
        # The trusted gate applies the approved allowlist (empty today). Under an explicitly assumed
        # allowlist only, its human_review verdict is replaced by this decision's stricter path rule
        # over the same exact trees. With an approved allowlist, a module-only PR (no root edit)
        # already receives trusted-scope success from the gate itself.
        if (scope_status.get('state') == 'failure' and scope_status.get('description') == HUMAN_SCOPE and
                scope.get('scope') == 'human_review' and paths['passed'] and proof['hypothetical']):
            accepted_scope = 'human_review status replaced by the path requirement under the hypothetical allowlist'
    trusted = not build_reasons and not bound and (SCOPE_FAILURE not in checks['reasons'] or accepted_scope is not None)
    statuses = {name: {k: s.get(k) for k in ('id', 'state', 'description', 'target_url')} for name, s in latest.items()}
    requirements.append(requirement(
        'trusted_checks', trusted, 'trusted-build succeeded and trusted-scope is present, both from the approved '
        'producer and one exact run attempt bound to this head and the current base',
        reasons=build_reasons + [f'mismatched {k}' for k in bound] +
        ([SCOPE_FAILURE] if SCOPE_FAILURE in checks['reasons'] and accepted_scope is None else []),
        statuses=statuses, trusted_scope=('success' if scope_status.get('state') == 'success' else accepted_scope or
                                          scope_status.get('state') or 'missing'), run=checks.get('run')))

    jobs = ev.get('jobs') or []
    candidate = [j for j in jobs if isinstance(j, dict) and j.get('name') == 'candidate']
    run = ev.get('run') or {}
    association = [p for p in run.get('pull_requests') or [] if isinstance(p, dict) and p.get('number') == pr['number']]
    requirements.append(requirement(
        'compiled_audit', not build_reasons and not bound,
        'the compiled audit (scripts/check_audits.py from approved tooling) passed on the exact head',
        binding=AUDIT_BINDING, reasons=build_reasons, run=checks.get('run'), workflow=run.get('path'),
        event=run.get('event'), run_head_sha=run.get('head_sha'),
        association_base_sha=((association[0].get('base') or {}).get('sha') if association else None),
        attested_tooling=attestation.group(1) if attestation else None, approved_tooling=current,
        diagnostic={'run_created_at': run.get('created_at'), 'main_update': ev.get('main_update'),
                    'run_created_after_main_moved': run_after_main(ev.get('run'), ev.get('main_update'), current),
                    'note': 'timestamps are diagnostic only; the attested tooling is the binding'},
        candidate_job={k: candidate[0].get(k) for k in ('id', 'conclusion', 'run_attempt')} if len(candidate) == 1 else None))

    assessed = 'selected_comments' in review
    by_id = {c.get('id'): c for c in comments}
    publishers = []
    for actor, cid in (review.get('selected_comments') or {}).items():
        user_id = ((by_id.get(cid) or {}).get('user') or {}).get('id')
        publishers.append({'identity': actor, 'comment_id': cid, 'user_id': user_id,
                           'is_author': actor == author_identity or user_id == author})
    head_records = sorted({cid for cid, (_, r) in collect_records(comments, context, policy).items()
                           if r['head'] == context['head'] and not r['advisory'] and r['completion'] == 'complete'})
    review_ok = (review.get('review_safe') is True and assessed and
                 all(review.get(k) == context.get(k) for k in ('repository', 'pr', 'head')))
    requirements.append(requirement(
        'official_review', review_ok if assessed else None,
        f'the official reader accepts a complete, non-advisory review of all {len(RUBRICS)} rubrics '
        'for this exact head and base from an authorized reviewer',
        reasons=review.get('reasons') or [], rubrics=list(RUBRICS), publishers=publishers,
        complete_authorized_records_for_head=head_records,
        carried_from=review.get('carried_from'), carry_attempts=ev.get('carry_attempts') or [],
        **({} if assessed else {'skipped': 'review context is materialized only for path-eligible PRs'})))

    independent = [p for p in publishers if not p['is_author']]
    requirements.append(requirement(
        'independent_reviewer', (review_ok and bool(independent)) if assessed else None,
        'an accepted official review was published by someone other than the PR author',
        author=author_identity, publishers=publishers,
        reasons=[] if review_ok and independent else
        ['the PR author is the sole official reviewer'] if review_ok else ['no accepted official review']))

    pr_reasons = pull_request_state(pr, context, current)
    requirements.append(requirement(
        'pull_request', not pr_reasons, 'open, not draft, targets main, not conflicting',
        reasons=pr_reasons, state=pr['state'], draft=pr['draft'], base_ref=pr['base']['ref'],
        mergeable=pr['mergeable'], mergeable_state=pr['mergeable_state'], github_approval_required=False,
        head_contains_main=(ev.get('merge') or {}).get('head_contains_main')))

    requirements.append(requirement(
        'policy', bool(proof['patterns']), 'proof-topic allowlist from the approved policy or an explicit hypothesis',
        merging=policy.merging, relaxed_carry_over=switched_on(policy), mathematical_paths=list(policy.mathematical_paths),
        authorized_reviewers=list(policy.authorized_reviewers), hypothetical=proof['hypothetical'],
        assumed_proof_paths=proof['patterns'] if proof['hypothetical'] else None))

    inputs = ev.get('review_inputs')
    if inputs is not None and 'carry_over' in inputs:
        # The relaxed carry-over rule is switched on: its evaluation decides.
        evaluation = inputs['carry_over']
        input_reasons = ([] if evaluation.get('satisfied') is True else
                         evaluation.get('reasons') or ['the review inputs could not be compared'])
        summary = ('the reviewed change is provably the same and no review input changed on main since the review, '
                   'or only library files outside the PR\'s import closure and directories changed and a current '
                   'reuse re-review approves (the relaxed carry-over rule)')
    else:
        # Today's rule; with the switch off a relaxed evaluation is only reported as a prediction.
        input_reasons = [] if inputs is None else (
            [f"{name} changed on main since the review: {', '.join(paths[:5])}" + (' ...' if len(paths) > 5 else '')
             for name, paths in inputs['changed_inputs'].items()] +
            ([] if inputs['change_identical'] else ['the PR change differs from the reviewed change']))
        summary = 'the reviewed change is provably the same and no review input changed on main since the review'
    requirements.append(requirement(
        'review_inputs', None if inputs is None else not input_reasons, summary,
        reasons=input_reasons, **(inputs or {'skipped': 'no accepted official review for this head'})))
    return finish(ev, requirements, proof, author_identity, pr, publishers)


def finish(ev, requirements, proof, author_identity, pr, publishers):
    reasons = []
    for item in requirements:
        if item['status'] == 'fail':
            detail = item['evidence'].get('reasons') or item['evidence'].get('problems') or []
            detail = detail + [f"{p['path']}: {p['reason']}" for p in item['evidence'].get('ineligible', [])]
            reasons += [f"{item['id']}: {d}" for d in detail] or [f"{item['id']}: {item['summary']}"]
    scope = ev.get('scope') or {}
    note = 'Read-only decision; nothing was reviewed, approved, posted, or merged.'
    if proof['hypothetical']:
        note = ('HYPOTHETICAL: assumes proof paths ' + ', '.join(proof['patterns']) +
                '; the approved policy is unchanged. ' + note)
    return {'schema_version': 1, 'mode': 'auto_approval_decision', 'read_only': True,
            'repository': pr['base']['repo']['full_name'], 'pr': pr['number'],
            'would_approve': all(r['status'] == 'pass' for r in requirements),
            'hypothetical': proof['hypothetical'], 'assumed_proof_paths': proof['patterns'] if proof['hypothetical'] else None,
            'head': ev['refs']['head'], 'base': ev['refs']['base'], 'diff_base': scope.get('diff_base'),
            'tooling': ev['current'], 'author': {'identity': author_identity, 'login': pr['user'].get('login')},
            'review_publishers': publishers, 'audit_binding': AUDIT_BINDING, 'github_approval_required': False,
            'reasons': list(dict.fromkeys(reasons)), 'requirements': requirements, 'note': note}


def stopped(ev, proof, name, reason, **evidence):
    """A decidable 'no' before full evidence exists (missing approved policy, non-ordinary file)."""
    pr = ev['pr']
    requirements = [requirement(name, False, reason, reasons=[reason], **evidence)]
    requirements += [requirement(n, None, 'not assessed') for n in
                     ('paths', 'trusted_checks', 'compiled_audit', 'official_review', 'independent_reviewer',
                      'pull_request', 'policy', 'review_inputs') if n != name]
    return finish(ev, requirements, proof, f"user:{pr['user']['id']}", pr, [])


def auto_approval(args, project, *, client=None):
    assumed = list(args.assume_proof_paths or [])
    if assumed:
        proof_paths(None, assumed)  # Reject a malformed hypothesis before any read.
    client = client or Reader(project.repository)
    ev = {}

    def review_needed(scope, ev):
        ev['proof'] = proof_paths(ev['policy'], assumed)
        ev['files'] = pull_files(client, project.repository, ev['pr'])
        ev['paths'] = assess_paths(ev['repo'], ev['files'], scope, ev['proof'])
        return ev['paths']['passed']

    try:
        collect(args, project, client, assess_review=review_needed, evidence=ev)
    except GateError as error:
        # gate.tree rejects symlinks and submodules; that is an ineligible path, not an error.
        if 'non-ordinary source' not in str(error) or 'policy' not in ev:
            raise
        proof = proof_paths(ev['policy'], assumed)
        result = stopped(ev, proof, 'paths', str(error))
        client.revalidate()
        return digested(result)
    if ev['missing']:
        proof = proof_paths(None, assumed)
        result = stopped(ev, proof, 'policy', 'approved main lacks ' + ', '.join(ev['missing']))
        client.revalidate()
        return digested(result)
    comments = ev['comments'] if 'comments' in ev else client.comments(project.repository, args.pr)
    if isinstance(ev.get('run'), dict):
        ev['main_update'] = main_update(client, project.repository, project.default_branch)
    repo, current, head = ev['repo'], ev['current'], ev['refs']['head']
    head_tree = git(repo, 'rev-parse', f'{head}^{{tree}}').decode().strip()
    with merged_tree(repo, current, head) as merged:
        ev['merge'] = {'main': current, 'tree': merged.tree if merged else None, 'head_tree': head_tree,
                       'head_contains_main': merge_base(repo, current, head) == current}
        ev['review_inputs'] = review_inputs(repo, current, head, ev['scope']['diff_base'], ev['review'], comments,
                                            ev['context'], ev['policy'], author=f"user:{ev['pr']['user']['id']}",
                                            library=merged_test(merged), predicted=ev.get('predicted_review'))
    result = decide_approval(ev, ev['paths'], ev['proof'], comments=comments)
    result['check_policy_digest'] = ev['check_policy_digest']
    result['merge'] = ev['merge']
    client.revalidate()
    return digested(result)


def digested(result):
    result['evidence_digest'] = hashlib.sha256(json.dumps(result, sort_keys=True).encode()).hexdigest()
    return result


def render(report):
    head = f"PR #{report['pr']}: would_approve = {str(report['would_approve']).lower()}"
    if report['hypothetical']:
        head += ' [HYPOTHETICAL: assumes proof paths ' + ', '.join(report['assumed_proof_paths']) + ']'
    lines = [head, f"head {report['head']}  base {report['base']}  tooling {report['tooling']}",
             f"author {report['author']['identity']}; official review publishers: " +
             (', '.join(p['identity'] + (' (author)' if p['is_author'] else '') for p in report['review_publishers'])
              or 'none')]
    for item in report['requirements']:
        lines.append(f"[{item['status']}] {item['id']}: {item['summary']}")
    lines += ['  - ' + r for r in report['reasons']]
    lines.append(report['note'])
    return '\n'.join(lines)


def add_parser(commands):
    p = commands.add_parser('auto-approve-check',
                            help='read-only: would SphereCeti automatically approve this proof PR, and why')
    p.add_argument('pr', type=int)
    p.add_argument('--assume-proof-paths', action='append', metavar='GLOB',
                   help='HYPOTHETICAL proof-topic allowlist for this report only (e.g. "SphereCeti/E8/**"); '
                        'never changes policy, and the output is marked hypothetical')
    p.add_argument('--json', action='store_true')
    p.add_argument('--source-repo', type=Path, help='fully materialized local Git objects; authority still comes from remote main')
    p.add_argument('--dependencies-dir', type=Path, help='optional existing pinned dependency Git stores')
    p.add_argument('--cache-dir', type=Path, default=Path('~/.cache/sphereceti/merge-observation'), help='source-only evidence cache')
    p.add_argument('--operator-config', type=Path, help='preferences only; cannot change approval policy')
