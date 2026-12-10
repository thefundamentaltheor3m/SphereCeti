"""Carry a review, or a formal approval, on head H1 over to an "Update branch" head H2.

Decision 2 on #100, approved by the maintainer. GitHub's "Update branch" makes a merge commit of
main into the PR, so the head changes while the PR's own change does not. A review record or APPROVE
on H1 stays current for H2 only when ALL of these hold, and any doubt means no carry-over:

1. H2 descends from H1 only through update-branch merges: every commit from H2 back to H1 has
   exactly two parents, the previous head first and a commit on current main's first-parent
   history second. No other commit may appear, and the chain is bounded.
2. The PR's own change is identical: merge-base(M, H1)..H1 and merge-base(main, H2)..H2 agree path
   by path in mode and blob ID, where M is the newest merged main commit. A conflict resolution, a
   main change to a file the PR changes, or any extra change in a merge commit makes them differ.
3. No review input changed on main between the review's tooling_revision and current main (which
   contains M), by option 2's classification; a SphereCeti.lean-only change is measured and still
   blocks.

The rule is evaluated from Git objects (the decision) or from GET-only GitHub API reads (selection,
the queue, record inspection, the controller's approval check). Both answer with the same result.

The relaxed rule (the maintainers' decision after the carry-over experiment, #293) extends condition
3 for a review's verdicts, never for a formal approval. When every changed review input is a library
file (`SphereCeti/`, `SphereCeti.lean`) and every library file changed on main since the record's
base and tooling revision lies (a) outside the PR's transitive import closure, computed in current
main merged with the head, and (b) outside the immediate parent directory of every file the PR
changes, then nine verdicts carry over and only `reuse` must run again: an official scoped reuse
record that approves on the current head is required in addition (`currency`). Any other changed
input, a changed own change, or any doubt (an unparseable import, a missing file, a conflicting
merge) means the full review, as before. The rule is experimental: it decides only when the approved
policy switches `relaxed_carry_over` on (`switched_on`). Off, the default, every decision is today's
and the evaluation is reported only as `relaxed_carry_over_prediction`.
"""
from __future__ import annotations

import base64
from contextlib import contextmanager
import dataclasses
import hashlib
import json
import re
import subprocess
import tempfile
from types import SimpleNamespace

from .gate import CONFIG, GateError, git, git_environment, tree as git_tree
from .import_closure import import_closure
from .local_review import DOCUMENTS, RUBRICS
from .review_records import MARKER, RecordError, collect_records, identity, intact, parse_record, scope_of

ROOT_MODULE = 'SphereCeti.lean'
SPEC_DOCUMENTS = {'README.md', 'CONVENTIONS.md', 'MIGRATION.md', 'PROVENANCE.md', 'UPSTREAM.md',
                  'VALIDATION.md', 'AGENTS.md', 'CONTRIBUTING.md', 'INFRASTRUCTURE-PLAN.md',
                  'SphereCetiRoadmap.lean', 'sphereceti.toml'}
# Option 2: paths outside these prefixes are review inputs. The merged-tree trusted build at current
# main covers build and CI tooling, and reviewers are not shown tests or infrastructure docs.
NOT_REVIEW_INPUTS = ('tests/', 'docs/infrastructure/', 'scripts/', '.github/')
MAX_MERGES = 20          # update-branch merges between a reviewed head and the current head
MAIN_HISTORY = 500       # first-parent commits of main searched for each merged main commit
LIBRARY = ('library', 'library root')  # input_category's library categories
# The maintainers' decision: when only library files outside the PR's import closure and directories
# changed, these rubrics run again and every other verdict carries over.
RERUN = ('reuse',)
SHOWN = 5                # paths named per reason


def input_category(path):
    """Which review input a path changed on main belongs to, or None when it is not an input."""
    if path == ROOT_MODULE:
        return 'library root'  # Measured separately: independent proofs each add an import here.
    if path.startswith('SphereCeti/'):
        return 'library'  # Imports are not traced; any library change on main forces re-review.
    if path.startswith('policy/') or path == 'sphereceti.toml':
        return 'policy'
    if path.startswith('SphereCetiRoadmap/') or path in SPEC_DOCUMENTS or path in DOCUMENTS:
        return 'specification'
    if path in CONFIG or path in ('uv.lock', 'pyproject.toml'):
        return 'dependencies'
    if path.startswith('tools/'):
        return 'review tooling'
    if path.startswith(NOT_REVIEW_INPUTS):
        return None
    return 'other'


def rows(source, base, head):
    """The change from `base` to `head`: each differing path with both modes and object IDs."""
    before, after = source.tree(base), source.tree(head)
    return [[p, *before.get(p, ('', '')), *after.get(p, ('', ''))]
            for p in sorted(before.keys() | after.keys()) if before.get(p) != after.get(p)]


def digest(change_rows):
    return hashlib.sha256(json.dumps(change_rows).encode()).hexdigest()


def changed_inputs(source, revision, main):
    """Paths changed on main since `revision`, by review-input category; unrelated paths separately."""
    changed = {}
    for row in rows(source, revision, main):
        changed.setdefault(input_category(row[0]) or 'not a review input', set()).add(row[0])
    inputs = {k: sorted(v) for k, v in sorted(changed.items()) if k != 'not a review input'}
    return inputs, sorted(changed.get('not a review input', ()))


def switched_on(policy):
    """Whether the approved policy turns the experimental relaxed carry-over rule on (off by default)."""
    return getattr(policy, 'relaxed_carry_over', False) is True


def relaxed_policy(policy):
    """`policy` with the relaxed rule on: only for computing a prediction, never a decision."""
    if dataclasses.is_dataclass(policy):
        return dataclasses.replace(policy, relaxed_carry_over=True)
    return SimpleNamespace(**{**vars(policy), 'relaxed_carry_over': True})


def directory(path):
    """A path's immediate parent directory ('' at the repository root)."""
    return path.rsplit('/', 1)[0] if '/' in path else ''


def shown(paths):
    paths = sorted(paths)
    return ', '.join(paths[:SHOWN]) + (f' (and {len(paths) - SHOWN} more)' if len(paths) > SHOWN else '')


def library_changes(changed, revisions):
    """Library paths changed on main since any of `revisions` (`changed(revisions)` gives categories)."""
    return sorted({p for name, paths in changed(revisions).items() if name in LIBRARY for p in paths})


def overlay(entries, change):
    """Current main with the PR's own change (`rows` from merge-base(main, head) to head) applied: the
    tree Git's merge produces whenever no file changed on both sides, as for an update-branch head."""
    merged = dict(entries)
    for path, _, _, mode, oid in change:
        if oid:
            merged[path] = (mode, oid)
        else:
            merged.pop(path, None)
    return merged


def library_test(entries, read, own, changed):
    """The relaxed rule's tests for the library files `changed` on main since a review.

    (a) None is in the PR's transitive import closure: the Lean modules its changed files (`own`)
    import, transitively, in `entries`, the tree of current main merged with the head (path -> (mode,
    oid); None when the head does not merge cleanly). `read(oid)` reads one of its blobs.
    (b) None is in the immediate parent directory of a file the PR changes.
    Any doubt (an unparseable header, a missing or unreadable file, no clean merge) fails the test.
    """
    seeds = sorted(p for p in own if p.endswith('.lean'))
    if entries is None:
        closure = {'files': {}, 'external': [], 'problems': ['the head does not merge cleanly with current main']}
    else:
        closure = import_closure(entries, seeds, read)
    directories = sorted({directory(p) for p in own})
    inside = sorted(p for p in changed if p in closure['files'])
    nearby = sorted(p for p in changed if directory(p) in directories)
    reasons = []
    if closure['problems']:
        reasons.append('the import closure could not be computed: ' + '; '.join(closure['problems'][:SHOWN]))
    if inside:
        reasons.append(f"library changed on main inside the PR's import closure: {shown(inside)}")
    if nearby:
        reasons.append(f'library changed on main in a directory the PR changes: {shown(nearby)}')
    return {'changed_library': sorted(changed), 'seeds': seeds, 'closure': sorted(closure['files']),
            'external': closure['external'], 'problems': closure['problems'], 'directories': directories,
            'in_closure': inside, 'same_directory': nearby, 'holds': not reasons, 'reasons': reasons}


def input_reasons(inputs):
    """Today's reasons, one per changed review-input category (the controller's wording)."""
    return [f"{name} changed on main since the review: {', '.join(paths[:5])}" + (' ...' if len(paths) > 5 else '')
            for name, paths in inputs.items()]


def currency(full, rescoped, *, author, identical, changed, library):
    """Which verdicts of a review stand at current main, which must run again, and why.

    `full` are the complete records supplying the verdicts: on the current head, or carried from an
    update-branch ancestor. `rescoped` are (identity, comment id, record) for the scoped re-review
    records on the current head that the record reader accepted. `identical` is (bool, reason):
    whether the PR's own change is still the reviewed one. `changed(revisions)` gives every review
    input changed on main since any of `revisions`, by category; `library(paths)` runs library_test.

    Rules: `unchanged` (today's rule holds: every verdict stands), `reuse-only` (only library files
    outside the closure and the PR's directories changed: every verdict but RERUN stands, and RERUN
    needs a current scoped record by someone other than the PR author), or `full`. Never raises for
    an ordinary "no"; `satisfied` says whether the verdicts on record cover the current head.
    """
    revisions = sorted({r['tooling_revision'] for r in full})
    out = {'rule': 'full', 'satisfied': False, 'carried': [], 'rerun': list(RUBRICS), 'ran_again': [],
           'reviewed_at_main': revisions, 'changed_inputs': {}, 'library': None, 'reuse_records': [],
           'reasons': []}
    same, why = identical
    if not revisions:
        out['reasons'] = ['the review revision is unknown']
        return out
    out['changed_inputs'] = inputs = changed(revisions)
    if not same:
        out['reasons'] = input_reasons(inputs) + [why or 'the PR change differs from the reviewed change']
        return out
    if not inputs:
        out.update(rule='unchanged', satisfied=True, carried=list(RUBRICS), rerun=[])
        return out
    if set(inputs) - set(LIBRARY):
        out['reasons'] = input_reasons(inputs)
        return out
    # Only library files changed: test every one changed since the records' bases as well.
    try:
        paths = library_changes(changed, sorted(set(revisions) | {r['base'] for r in full}))
        test = library(paths)
    except (RecordError, GateError, ValueError, KeyError, TypeError, AttributeError) as error:
        paths, test = [], {'holds': False, 'reasons': [f'the library test could not run ({error})'],
                           'changed_library': [], 'problems': [str(error)]}
    out['library'] = test
    if not test['holds']:
        out['reasons'] = input_reasons(inputs) + test['reasons']
        return out
    out.update(rule='reuse-only', carried=[r for r in RUBRICS if r not in RERUN], rerun=list(RERUN))
    for identity, comment, record in rescoped:
        if not set(RERUN) <= set(scope_of(record)):
            continue
        stale = []
        if identity == author:
            stale.append('published by the PR author')
        if any(record['verdicts'].get(r) != 'approve' for r in RERUN):
            stale.append('does not approve')
        try:
            since = changed([record['tooling_revision']])
        except (RecordError, GateError, ValueError, KeyError, TypeError, AttributeError) as error:
            since = {'unknown': [f'the changes since it ran could not be read ({error})']}
        if since:
            stale += [f'{reason} (since it ran)' for reason in input_reasons(since)]
        out['reuse_records'].append({'comment': comment, 'identity': identity, 'head': record['head'],
                                     'tooling_revision': record['tooling_revision'], 'current': not stale,
                                     'reasons': stale})
    if any(item['current'] for item in out['reuse_records']):
        out.update(satisfied=True, ran_again=list(RERUN))
        return out
    out['reasons'] = [f"reuse-only re-review needed: library changed on main since the review only outside "
                      f"the PR's import closure and its directories ({shown(paths)}); "
                      f"{len(out['carried'])} verdicts carry over and {', '.join(RERUN)} must run again on the "
                      'current head'] + [f"scoped re-review {item['comment']} does not count: "
                                         + '; '.join(item['reasons']) for item in out['reuse_records']]
    return out


class MergedTree:
    """Git's merge of a head into main, read from the temporary object directory that holds it."""

    def __init__(self, repo, env, tree):
        self.repo, self.env, self.tree, self._entries = repo, env, tree, None

    def _git(self, *args):
        done = subprocess.run(['git', '-C', str(self.repo), *args], capture_output=True, env=self.env)
        if done.returncode:
            raise GateError(f"git {args[0]} failed: {done.stderr.decode(errors='replace').strip()}")
        return done.stdout

    def entries(self):
        if self._entries is None:
            entries = {}
            for record in self._git('ls-tree', '-rz', '--full-tree', self.tree).split(b'\0'):
                if record:
                    meta, path = record.split(b'\t', 1)
                    mode, kind, oid = meta.decode('ascii').split()
                    if kind in ('blob', 'commit'):
                        entries[path.decode('utf-8')] = (mode, oid)
            self._entries = entries
        return self._entries

    def read(self, oid):
        return self._git('cat-file', 'blob', oid)

    def test(self, own, changed):
        return library_test(self.entries(), self.read, own, changed)


@contextmanager
def merged_tree(repo, main, head):
    """Git's merge of `head` into `main` (None on a conflict), readable inside the context. No object
    is written into `repo`: new objects go to a temporary directory with `repo`'s objects as an
    alternate, removed when the context ends."""
    objects = git(repo, 'rev-parse', '--path-format=absolute', '--git-path', 'objects').decode().strip()
    with tempfile.TemporaryDirectory(prefix='merge-tree-') as scratch:
        env = {**git_environment(), 'GIT_OBJECT_DIRECTORY': scratch, 'GIT_ALTERNATE_OBJECT_DIRECTORIES': objects}
        done = subprocess.run(['git', '-C', str(repo), 'merge-tree', '--write-tree', main, head],
                              capture_output=True, env=env)
        if done.returncode == 1:
            yield None
            return
        lines = done.stdout.decode().split()
        if done.returncode or not lines or not re.fullmatch(r'[0-9a-f]{40}', lines[0]):
            raise RecordError('could not compute the merge of the head into current main')
        yield MergedTree(repo, env, lines[0])


def merged_test(merged):
    """library(own, changed) over Git's merge (`merged_tree`), failing closed on a conflict."""
    return (lambda own, changed: merged.test(own, changed)) if merged else \
        (lambda own, changed: library_test(None, None, own, changed))


class GitSource:
    """Exact Git objects already fetched for the decision."""

    def __init__(self, repo):
        self.repo, self._trees = repo, {}

    def tree(self, revision):
        if revision not in self._trees:
            self._trees[revision] = {p: (e.mode, e.oid) for p, e in git_tree(self.repo, revision).items()}
        return self._trees[revision]

    def parents(self, revision):
        return git(self.repo, 'rev-list', '--parents', '-n', '1', revision).decode().split()[1:]

    def blob(self, oid):
        return git(self.repo, 'cat-file', 'blob', oid)

    def merge_base(self, a, b):
        bases = git(self.repo, 'merge-base', '--all', a, b).decode().split()
        if len(bases) != 1:
            raise RecordError('no unambiguous merge base')
        return bases[0]

    def first_parent(self, main, limit=MAIN_HISTORY):
        return git(self.repo, 'rev-list', '--first-parent', f'--max-count={limit}', main).decode().split()


class ApiSource:
    """The same reads through GET-only GitHub API calls (trees, commits, compare); never a write."""

    def __init__(self, client, repository):
        self.client, self.repository, self._trees, self._parents = client, repository, {}, {}

    def _commit(self, revision):
        value = self.client.call(f'repos/{self.repository}/git/commits/{revision}')
        if not isinstance(value, dict) or value.get('sha') != revision or not isinstance(value.get('parents'), list):
            raise RecordError('incomplete commit response')
        self._parents[revision] = [p.get('sha') for p in value['parents']]
        return value

    def tree(self, revision):
        if revision not in self._trees:
            root = ((self._commit(revision).get('tree') or {}).get('sha'))
            value = self.client.call(f'repos/{self.repository}/git/trees/{root}?recursive=1')
            if not isinstance(value, dict) or value.get('truncated') is not False or not isinstance(value.get('tree'), list):
                raise RecordError('the tree listing is incomplete; carry-over cannot be decided')
            self._trees[revision] = {e['path']: (e['mode'], e['sha']) for e in value['tree']
                                     if isinstance(e, dict) and e.get('type') in ('blob', 'commit')}
        return self._trees[revision]

    def parents(self, revision):
        if revision not in self._parents:
            self._commit(revision)
        return self._parents[revision]

    def blob(self, oid):
        value = self.client.call(f'repos/{self.repository}/git/blobs/{oid}')
        if (not isinstance(value, dict) or value.get('sha') != oid or value.get('encoding') != 'base64'
                or not isinstance(value.get('content'), str)):
            raise RecordError('incomplete blob response')
        return base64.b64decode(value['content'])

    def merge_base(self, a, b):
        value = self.client.call(f'repos/{self.repository}/compare/{a}...{b}')
        base = (value.get('merge_base_commit') or {}).get('sha') if isinstance(value, dict) else None
        if not isinstance(base, str):
            raise RecordError('no merge base reported')
        return base

    def first_parent(self, main, limit=MAIN_HISTORY):
        chain, current = [], main
        while current and len(chain) < limit:
            chain.append(current)
            parents = self.parents(current)
            current = parents[0] if parents else None
        return chain


def carry(source, h1, h2, main, tooling_revisions, *, bases=(), library=None, relax=False):
    """Can a review (or approval) of H1, made at `tooling_revisions`, stand for the current head H2?

    Returns the decision with precise reasons; never raises for an ordinary "no". `carried` is today's
    rule, unchanged. With `relax`, when conditions 1 and 2 hold (`same_change`), `rule` also says what
    the relaxed rule allows: `unchanged`, `reuse-only` (only library files outside the PR's import
    closure and directories changed since the `tooling_revisions` and `bases`; `library` holds the
    test) or `full`; it is None when not evaluated. `library(own, changed)` runs library_test in
    current main merged with H2; by default it reads current main with the PR's own change applied,
    through `source`. `relax` never changes `carried`.
    """
    result = {'carried': False, 'from': h1, 'to': h2, 'via': [], 'reason': None,
              'changed_inputs': {}, 'library_root_only': False, 'unrelated_changes': [],
              'same_change': False, 'rule': None, 'library': None}
    if h1 == h2:
        result['reason'] = 'the record is for the current head; nothing to carry over'
        return result
    try:
        mainline = set(source.first_parent(main))
        current = h2
        while current != h1:
            if len(result['via']) >= MAX_MERGES:
                result['reason'] = f'more than {MAX_MERGES} commits separate {h1[:12]} from {h2[:12]}'
                return result
            parents = source.parents(current)
            if len(parents) != 2:
                result['reason'] = (f'{current[:12]} is not an update-branch merge ({len(parents)} parent'
                                    f"{'' if len(parents) == 1 else 's'}); only update merges may follow the reviewed head")
                return result
            if parents[1] not in mainline:
                result['reason'] = (f'{current[:12]} merges {parents[1][:12]}, which is not on main\'s '
                                    'first-parent history')
                return result
            result['via'].append({'merge': current, 'main': parents[1]})
            current = parents[0]
        newest = result['via'][0]['main']
        reviewed = rows(source, source.merge_base(newest, h1), h1)
        now = rows(source, source.merge_base(main, h2), h2)
        if reviewed != now:
            before, after = {r[0]: r for r in reviewed}, {r[0]: r for r in now}
            differing = sorted(p for p in before.keys() | after.keys() if before.get(p) != after.get(p))
            result['reason'] = ('the PR\'s own change differs after the update (a conflict resolution, a main change '
                                'to a file the PR changes, or an extra change): ' + ', '.join(differing[:5]))
            return result
        result['same_change'] = True
        inputs, unrelated = {}, set()
        for revision in sorted(set(tooling_revisions)):
            found, other = changed_inputs(source, revision, main)
            for name, paths in found.items():
                inputs[name] = sorted(set(inputs.get(name, [])) | set(paths))
            unrelated |= set(other)
        result.update(changed_inputs=inputs, library_root_only=set(inputs) == {'library root'},
                      unrelated_changes=sorted(unrelated))
        if not tooling_revisions:
            result['reason'] = 'the review revision is unknown'
        elif inputs:
            result['reason'] = 'review inputs changed on main since the review: ' + '; '.join(
                f"{name}: {', '.join(paths[:3])}" for name, paths in inputs.items()) + (
                ' (measurement: only SphereCeti.lean changed)' if result['library_root_only'] else '')
            result['rule'] = 'full' if relax else None
            if relax and set(inputs) <= set(LIBRARY):
                result['library'] = relaxed_test(source, main, now, sorted(set(tooling_revisions) | set(bases)),
                                                 library)
                result['rule'] = 'reuse-only' if result['library']['holds'] else 'full'
        else:
            result.update(carried=True, rule='unchanged')
        return result
    except (RecordError, GateError, ValueError, KeyError, TypeError, AttributeError) as error:
        result.update(reason=f'carry-over could not be decided ({error})', rule=None)
        return result


def relaxed_test(source, main, now, revisions, library=None):
    """library_test for the library files changed on main since `revisions`, isolated so that a
    failure (an unreadable tree or blob) fails only the relaxed rule, never today's decision."""
    try:
        paths = library_changes(lambda revs: changed_since(source, revs, main), revisions)
        own = [r[0] for r in now]
        if library is None:
            return library_test(overlay(source.tree(main), now), source.blob, own, paths)
        return library(own, paths)
    except (RecordError, GateError, ValueError, KeyError, TypeError, AttributeError) as error:
        return {'changed_library': [], 'seeds': [], 'closure': [], 'external': [], 'problems': [str(error)],
                'directories': [], 'in_closure': [], 'same_directory': [], 'holds': False,
                'reasons': [f'the library test could not run ({error})']}


def changed_since(source, revisions, main):
    """Review inputs changed between any of `revisions` and `main`, by category, through `source`."""
    inputs = {}
    for revision in sorted(set(revisions)):
        for name, paths in changed_inputs(source, revision, main)[0].items():
            inputs[name] = sorted(set(inputs.get(name, [])) | set(paths))
    return dict(sorted(inputs.items()))


def describe(result):
    """One line for selection, the queue and record inspection."""
    if result.get('carried'):
        merges = len(result['via'])
        return (f"current (carried over from {result['from'][:7]} via update-branch"
                + (f", {merges} merges" if merges > 1 else '') + ')')
    if result.get('rule') == 'reuse-only':
        return (f"reuse-only re-review needed (the other verdicts carry over from {result['from'][:7]}: library "
                f"changed on main only outside the PR's import closure and its directories: "
                f"{shown(result['library']['changed_library'])})")
    return f"not carried over from {result['from'][:7]}: {result['reason']}"


def older_records(comments, repository, number, head):
    """Complete, non-advisory commit/manual records on other heads of this PR, by head, newest first."""
    found = {}
    for c in sorted(comments, key=lambda c: c.get('id', 0), reverse=True):
        body = c.get('body')
        if not isinstance(body, str) or MARKER not in body or not intact(c, repository, number):
            continue
        try:
            r = parse_record(body)
        except (ValueError, TypeError):
            continue
        if (r['repository'] == repository and r['pr'] == number and r['head'] != head and not r['advisory']
                and r['completion'] == 'complete' and r['execution_mode'] in ('commit', 'manual')):
            found.setdefault(r['head'], []).append((c, r))
    return found


def carried_records(client, comments, repository, number, head, main=None, *, relax=False):
    """(records, result) for the newest older head whose records carry over to `head`, read through the
    GET-only API; otherwise (None, result) where result is the newest attempt whose verdicts carry over
    except for a reuse re-review (rule `reuse-only`, its records under `records`), else the last
    attempt, or None. Record acceptance itself stays with the caller. Main is read only when an older
    record exists."""
    source, last, relaxed = ApiSource(client, repository), None, None
    older = older_records(comments, repository, number, head)
    if older and main is None:
        try:
            main = client.call(f'repos/{repository}/commits/main').get('sha')
        except (RecordError, AttributeError):
            return None, None  # Unknown main: no carry-over, so a fresh review is asked for.
    for older_head, items in older.items():
        last = carry(source, older_head, head, main, [r['tooling_revision'] for _, r in items],
                     bases=[r['base'] for _, r in items], relax=relax)
        if last['carried']:
            return items, last
        if last['rule'] == 'reuse-only' and relaxed is None:
            relaxed = {**last, 'records': items}
    return None, relaxed or last


def rescoped_records(comments, repository, number, head):
    """Intact, non-advisory scoped re-review records on `head` (review_records.scope_of), newest first:
    [(comment, record)]. Display only: authorization and bindings stay with the caller."""
    found = []
    for c in sorted(comments, key=lambda c: c.get('id', 0), reverse=True):
        body = c.get('body')
        if not isinstance(body, str) or MARKER not in body or not intact(c, repository, number):
            continue
        try:
            r = parse_record(body)
        except (ValueError, TypeError):
            continue
        if (r['repository'] == repository and r['pr'] == number and r['head'] == head and not r['advisory']
                and r['completion'] == 'partial' and r.get('rubrics') and r['execution_mode'] in ('commit', 'manual')):
            found.append((c, r))
    return found


def reuse_current(client, repository, records, main, is_author=lambda comment: False, authorized=None):
    """Display only, through GET-only reads: the scoped reuse records among `records` that would count
    (approving, not by the PR author, no review input changed on main since they ran)."""
    source, current = ApiSource(client, repository), []
    for c, r in records:
        who = identity(c)
        if (not set(RERUN) <= set(scope_of(r)) or any(r['verdicts'].get(k) != 'approve' for k in RERUN)
                or who is None or is_author(c) or (authorized is not None and who not in authorized)):
            continue
        try:
            if not changed_since(source, [r['tooling_revision']], main):
                current.append((c, r))
        except (RecordError, GateError, ValueError, KeyError, TypeError, AttributeError):
            continue
    return current


def review_scope(client, comments, repository, number, head, main, policy, is_author):
    """For display and for `sphereceti review N`'s default, through GET-only reads: the relaxed rule's
    result when this PR's current head needs only a reuse re-review and no current one exists yet,
    else None. The complete records are the newest authorized ones on the head, else those on the
    newest update-branch ancestor (carried_records). Main merged with the head is read as current
    main with the PR's own change applied. The controller decides from Git objects; this authorizes
    nothing and fails closed to None (a full review). None whenever the policy switch
    `relaxed_carry_over` is off: a reuse re-review alone then never suffices."""
    if getattr(policy, 'relaxed_carry_over', False) is not True:
        return None
    source = ApiSource(client, repository)
    try:
        newest = {}
        for c, r in sorted(collect_records(comments, {'repository': repository, 'pr': number}, policy).values(),
                           key=lambda item: item[0]['id']):
            if (r['head'] == head and not r['advisory'] and r['completion'] == 'complete'
                    and r['execution_mode'] in ('commit', 'manual')):
                newest[identity(c)] = r
        if newest:
            full = list(newest.values())
            now = rows(source, source.merge_base(main, head), head)
            same = all(rows(source, r['diff_base'], head) == now for r in full)
            entries = overlay(source.tree(main), now)
            result = currency(full, [], author=None, identical=(same, None),
                              changed=lambda revisions: changed_since(source, revisions, main),
                              library=lambda paths: library_test(entries, source.blob, [x[0] for x in now], paths))
            result['from'] = head
        else:
            items, result = carried_records(client, comments, repository, number, head, main, relax=True)
            if items or not result:
                return None
    except (RecordError, GateError, ValueError, KeyError, TypeError, AttributeError):
        return None
    if result.get('rule') != 'reuse-only':
        return None
    scoped = rescoped_records(comments, repository, number, head)
    if reuse_current(client, repository, scoped, main, is_author, set(policy.authorized_reviewers)):
        return None
    return result


def reuse_reason(result):
    """One line naming what changed and what carries, for the queue and `sphereceti review N`."""
    library = result.get('library') or {}
    carried = len(RUBRICS) - len(RERUN)
    origin = f" from {result['from'][:7]}" if result.get('from') else ''
    return (f"reuse-only re-review: library changed on main only outside the PR's import closure and its "
            f"directories ({shown(library.get('changed_library') or [])}); the other {carried} verdicts carry "
            f"over{origin}")
