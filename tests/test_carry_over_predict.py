# SPDX-License-Identifier: Apache-2.0
"""The read-only per-rubric carry-over predictor (docs/infrastructure/carry-over-experiment.md).

A real Git repository supplies main, a PR head H1 with an official record, and later main commits
and PR heads. The predictor reads the Lean `import` lines at both revisions; Lean is never run.
"""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import carry_over_predict as cop  # noqa: E402
from sphereceti.carry_over import GitSource  # noqa: E402
from sphereceti.local_review import RUBRICS  # noqa: E402
from sphereceti.review_records import BINDINGS, make_record, parse_record  # noqa: E402
from review_fixture import commit, git, init  # noqa: E402

REPO = 'owner/SphereCeti'
DESCRIPTION = 'Add B\n\nRoadmap: a target.'
WIDER = {r for r, k in cop.CLASSES.items() if k == cop.WIDER}
CLOSURE = {r for r, k in cop.CLASSES.items() if k == cop.CLOSURE}
BASE = {
    'README.md': 'spec\n',
    'SphereCeti.lean': 'module\n\npublic import SphereCeti.Basic\n',
    'SphereCeti/Basic.lean': 'module\n\npublic import Mathlib.Data.Real.Basic\n',
    'SphereCeti/Z.lean': 'module\n\npublic import Mathlib.Data.Real.Basic\n-- z\n',
    'SphereCeti/A.lean': ('/-\nCopyright. /- nested -/ still a comment\n-/\nmodule\n\n'
                          'public import SphereCeti.Z  -- the base\nimport TauCeti.Foo\n\n/-! # A -/\n-- a\n'),
    'SphereCeti/C.lean': 'module\n\npublic import Mathlib.Data.Real.Basic\n-- c\n',
    'tools/review/rubrics/correctness.md': 'correctness rubric\n',
    'tools/review/rubrics/reuse.md': 'reuse rubric\n',
    'tools/review/project/reuse.md': 'reuse overlay\n',
    'policy/automation.toml': '# policy\n',
    'docs/infrastructure/notes.md': 'notes\n',
}
B = 'module\n\npublic import SphereCeti.A\n\ntheorem b : 1 = 1 := rfl\n'


class Repo:
    """main M0; PR H1 off M0 adds SphereCeti/B.lean, whose closure is B -> A -> Z (C is outside)."""

    def __init__(self, root, pr_files=None):
        self.path = root / 'repo'
        init(self.path)
        for name, text in BASE.items():
            self.write(name, text)
        git(self.path, 'branch', '-M', 'main')
        self.m0 = commit(self.path)
        git(self.path, 'checkout', '-qb', 'pr')
        for name, text in (pr_files or {'SphereCeti/B.lean': B}).items():
            self.write(name, text)
        self.h1 = commit(self.path)
        self.rubrics = cop.effective_rubrics_digest(self.path, GitSource(self.path).tree(self.m0), {})

    def write(self, name, text):
        path = self.path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text if isinstance(text, bytes) else text.encode())

    def main_commit(self, files):
        git(self.path, 'checkout', '-q', 'main')
        for name, text in files.items():
            self.write(name, text)
        sha = commit(self.path)
        git(self.path, 'checkout', '-q', 'pr')
        return sha

    def pr_commit(self, files):
        for name, text in files.items():
            self.write(name, text)
        return commit(self.path)

    def update(self, head, main_commit, *, extra=None):
        """GitHub's "Update branch": a merge commit with parents (head, main_commit)."""
        tree = git(self.path, 'merge-tree', '--write-tree', main_commit, head).split()[0]
        if extra:
            git(self.path, 'checkout', '-q', '--detach', head)
            git(self.path, 'read-tree', tree)
            for name, text in extra.items():
                self.write(name, text)
                git(self.path, 'update-index', '--add', name)
            tree = git(self.path, 'write-tree')
            git(self.path, 'checkout', '-qf', 'pr')
        return git(self.path, 'commit-tree', tree, '-p', head, '-p', main_commit, '-m', 'Merge main into pr')

    def record(self, verdicts=None):
        return {'repository': REPO, 'pr': 5, 'record_id': 'e' * 64, 'head': self.h1, 'base': self.m0,
                'diff_base': self.m0, 'tooling_revision': self.m0, 'effective_rubrics_digest': self.rubrics,
                'description_digest': cop.sha256(DESCRIPTION),
                'verdicts': {r: 'approve' for r in RUBRICS} | (verdicts or {})}

    def predict(self, main, head, *, record=None, description=DESCRIPTION, classified=None):
        return cop.predict(self.path, record or self.record(), main=main, head=head, description=description,
                           classified=classified or self.rubrics)


class PredictorTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.r = Repo(Path(self.tmp.name))

    def assertEverythingReruns(self, result, phrase):
        self.assertEqual(result['rerun'], list(RUBRICS))
        self.assertEqual(result['carry'], [])
        self.assertTrue(any(phrase in reason for reason in result['everything_reruns']), result['everything_reruns'])
        for item in result['rubrics'].values():
            self.assertTrue(any(phrase in reason for reason in item['reasons']), item['reasons'])

    def test_outside_library_change_carries_closure_only_and_reruns_wider(self):
        m1 = self.r.main_commit({'SphereCeti/C.lean': BASE['SphereCeti/C.lean'] + '-- changed on main\n'})
        for head in (self.r.update(self.r.h1, m1), self.r.h1):  # updated to main, and not updated
            with self.subTest(updated=head != self.r.h1):
                result = self.r.predict(m1, head)
                self.assertEqual(set(result['carry']), CLOSURE)
                self.assertEqual(set(result['rerun']), WIDER)
                self.assertEqual(result['everything_reruns'], [])
                self.assertEqual(result['closure']['files'],
                                 ['SphereCeti/A.lean', 'SphereCeti/B.lean', 'SphereCeti/Z.lean'])
                self.assertEqual(result['closure']['external'], ['Mathlib.Data.Real.Basic', 'TauCeti.Foo'])
                self.assertEqual(result['main_changes']['library_outside_closure'], ['SphereCeti/C.lean'])
                for rubric in WIDER:
                    self.assertEqual(result['rubrics'][rubric]['reasons'],
                                     ['library changed on main outside the import closure: SphereCeti/C.lean'])
                for rubric in CLOSURE:
                    self.assertIn('outside the closure: SphereCeti/C.lean', result['rubrics'][rubric]['reasons'][0])
                # Today's rule re-reviews all of it, for the reason the controller gives.
                self.assertEqual(result['today'], {'requires': 'everything',
                                                   'reasons': ['library changed on main since the review: '
                                                               'SphereCeti/C.lean']})

    def test_unrelated_change_carries_everything_as_today(self):
        m1 = self.r.main_commit({'docs/infrastructure/notes.md': 'notes, revised\n'})
        result = self.r.predict(m1, self.r.update(self.r.h1, m1))
        self.assertEqual(result['carry'], list(RUBRICS))
        self.assertEqual(result['main_changes']['not_review_inputs'], ['docs/infrastructure/notes.md'])
        self.assertEqual(result['today'], {'requires': 'nothing', 'reasons': []})

    def test_change_inside_the_closure_reruns_everything(self):
        cases = {'transitive import': {'SphereCeti/Z.lean': BASE['SphereCeti/Z.lean'] + '-- changed\n'},
                 'direct import': {'SphereCeti/A.lean': BASE['SphereCeti/A.lean'] + '-- changed\n'},
                 'new import': {'SphereCeti/A.lean': BASE['SphereCeti/A.lean'].replace(
                     'import TauCeti.Foo', 'import TauCeti.Foo\nimport SphereCeti.C')}}
        for name, files in cases.items():
            with self.subTest(name):
                m1 = self.r.main_commit(files)
                result = self.r.predict(m1, self.r.update(self.r.h1, m1))
                self.assertEqual(result['rerun'], list(RUBRICS))
                for item in result['rubrics'].values():
                    self.assertIn("the PR's import closure changed: SphereCeti/", item['reasons'][0])
                self.assertEqual(result['main_changes']['library_in_closure'], ['SphereCeti/A.lean'] if
                                 'SphereCeti/A.lean' in files else ['SphereCeti/Z.lean'])
                git(self.r.path, 'checkout', '-q', 'main')
                git(self.r.path, 'reset', '-q', '--hard', self.r.m0)
                git(self.r.path, 'checkout', '-q', 'pr')

    def test_rubric_overlay_or_tooling_change_reruns_everything(self):
        for path in ('tools/review/rubrics/correctness.md', 'tools/review/project/reuse.md'):
            with self.subTest(path):
                m1 = self.r.main_commit({path: 'revised\n'})
                result = self.r.predict(m1, self.r.update(self.r.h1, m1))
                self.assertEverythingReruns(result, 'the effective rubrics changed since the review')
                self.assertEverythingReruns(result, f'review tooling changed on main since the review: {path}')
        with self.subTest('other tooling'):
            m2 = self.r.main_commit({'tools/project/sphereceti/x.py': '# tooling\n'})
            record = self.r.record() | {'effective_rubrics_digest': cop.effective_rubrics_digest(
                self.r.path, GitSource(self.r.path).tree(m2), {})}
            result = self.r.predict(m2, self.r.h1, record=record, classified=record['effective_rubrics_digest'])
            self.assertEverythingReruns(result, 'review tooling changed on main since the review: '
                                                'tools/project/sphereceti/x.py')

    def test_classification_read_from_other_rubric_text_reruns_everything(self):
        m1 = self.r.main_commit({'docs/infrastructure/notes.md': 'notes, revised\n'})
        result = self.r.predict(m1, self.r.h1, classified='0' * 64)
        self.assertEverythingReruns(result, 'the rubric classification was read from other rubric text')

    def test_policy_specification_and_description_changes_rerun_everything(self):
        for path, phrase in (('policy/automation.toml', 'policy changed'), ('README.md', 'specification changed')):
            with self.subTest(path):
                m1 = self.r.main_commit({path: 'revised\n'})
                self.assertEverythingReruns(self.r.predict(m1, self.r.h1), phrase)
        with self.subTest('description'):
            self.assertEverythingReruns(self.r.predict(self.r.m0, self.r.h1, description='Edited'),
                                        'the PR description changed since the review')
            self.assertEverythingReruns(self.r.predict(self.r.m0, self.r.h1, description=None),
                                        'the PR description could not be compared')

    def test_own_diff_changed_reruns_everything(self):
        m1 = self.r.main_commit({'SphereCeti/C.lean': BASE['SphereCeti/C.lean'] + '-- changed\n'})
        fixed = self.r.pr_commit({'SphereCeti/B.lean': B + 'theorem b2 : 2 = 2 := rfl\n'})
        result = self.r.predict(m1, fixed)
        self.assertEverythingReruns(result, "the PR's own diff changed")
        self.assertIn('is not an update-branch merge', result['own_change']['reason'])
        self.assertIsNone(result['closure'])
        self.assertEqual(result['today']['requires'], 'everything')
        with self.subTest('a fix merged with main'):
            self.assertEverythingReruns(self.r.predict(m1, self.r.update(fixed, m1)), "the PR's own diff changed")
        with self.subTest('an extra change inside the update merge'):
            sneaky = self.r.update(self.r.h1, m1, extra={'SphereCeti/B.lean': B + '-- resolved\n'})
            self.assertEverythingReruns(self.r.predict(m1, sneaky), "the PR's own diff changed")
        with self.subTest('a reviewed head that is gone'):
            record = self.r.record() | {'head': 'f' * 40}
            self.assertEverythingReruns(self.r.predict(m1, fixed, record=record), 'is not in the fetched history')

    def test_main_change_to_a_file_the_pr_changes_reruns_everything(self):
        r = Repo(Path(self.tmp.name) / 'second', pr_files={'SphereCeti/C.lean': BASE['SphereCeti/C.lean'] + '-- pr\n'})
        m1 = r.main_commit({'SphereCeti/C.lean': 'module\n-- main rewrote it\n'})
        self.assertEverythingReruns(r.predict(m1, r.h1), 'main changed a file the PR also changes: SphereCeti/C.lean')

    def test_unreadable_or_unparseable_import_reruns_everything(self):
        cases = {'missing module': (B.replace('SphereCeti.A', 'SphereCeti.Missing'),
                                    'imports SphereCeti.Missing, but SphereCeti/Missing.lean is not in the tree'),
                 'unterminated comment': ('/- never closed\nmodule\n', 'unterminated block comment'),
                 'partial name': ('module\n\nimport SphereCeti.\n', 'a partial module name'),
                 'import without a name': ('module\n\nimport\n', 'an import without a module name'),
                 'not UTF-8': (b'module\n\nimport SphereCeti.A\n-- \xff\n', 'decode')}
        for name, (text, phrase) in cases.items():
            with self.subTest(name):
                r = Repo(Path(self.tmp.name) / name.replace(' ', '-'), pr_files={'SphereCeti/B.lean': text})
                m1 = r.main_commit({'SphereCeti/C.lean': BASE['SphereCeti/C.lean'] + '-- changed\n'})
                result = r.predict(m1, r.update(r.h1, m1))
                self.assertEverythingReruns(result, 'the import closure could not be computed')
                self.assertTrue(any(phrase in p for p in result['closure']['problems']), result['closure']['problems'])

    def test_record_without_a_verdict_reruns_that_rubric(self):
        m1 = self.r.main_commit({'docs/infrastructure/notes.md': 'notes, revised\n'})
        result = self.r.predict(m1, self.r.h1, record=self.r.record({'naming': 'error'}))
        self.assertEqual(result['rerun'], ['naming'])
        self.assertIn('the record has no verdict to carry (error)', result['rubrics']['naming']['reasons'])


class HeaderTests(unittest.TestCase):
    def test_header_forms(self):
        text = ('/-\nCopyright\n-/\nmodule\n\nprelude\npublic import Mathlib.A -- why\n'
                'public meta import Lean.Elab\nmeta import all SphereCeti.«Odd Name».X\n'
                '/- between -/ import SphereCeti.B\n\npublic section\n-- import Not.A.Header\n')
        self.assertEqual(cop.header_imports(text),
                         ['Mathlib.A', 'Lean.Elab', 'SphereCeti.«Odd Name».X', 'SphereCeti.B'])
        self.assertEqual(cop.module_path('SphereCeti.«Odd Name».X'), 'SphereCeti/Odd Name/X.lean')

    def test_header_ends_at_doc_comment_or_command(self):
        self.assertEqual(cop.header_imports('module\nimport A\n/-! An import of B. -/\n'), ['A'])
        self.assertEqual(cop.header_imports('import A\n/-- doc -/\ntheorem t : True := trivial\n'), ['A'])
        self.assertEqual(cop.header_imports('-- import A\nimport B\n'), ['B'])
        self.assertEqual(cop.header_imports(''), [])

    def test_an_import_after_the_header_or_a_byte_order_mark_is_not_trusted(self):
        # Lean rejects the first; for both, a reader that stopped early must not report a short closure.
        for text in ('module\nimport A\n/-! doc -/\nimport C\n', 'public section\npublic import A\n',
                     '\ufeffmodule\nimport A\n'):
            with self.subTest(text=text):
                with self.assertRaises(cop.HeaderError):
                    cop.header_imports(text)


class ClassificationTests(unittest.TestCase):
    def test_every_rubric_is_classified_once(self):
        self.assertEqual(set(cop.CLASSES), set(RUBRICS))
        self.assertLessEqual(set(cop.CLASSES.values()), {cop.WIDER, cop.CLOSURE})
        # The maintainers' starting point: reuse and placement read the wider library for certain.
        self.assertEqual(cop.CLASSES['reuse'], cop.WIDER)
        self.assertEqual(cop.CLASSES['placement'], cop.WIDER)

    def test_doc_table_matches_the_classification(self):
        doc = (ROOT / 'docs/infrastructure/carry-over-experiment.md').read_text()
        for rubric, kind in cop.CLASSES.items():
            self.assertRegex(doc, rf'\| `{rubric}` \| {kind} \|')
        self.assertIn(cop.CLASSIFIED_RUBRICS_DIGEST, doc)


def record_comment(cid, head, base, *, verdicts=None, reviews=None):
    result = {k: 'a' * 64 for k in BINDINGS}
    result.update(repository=REPO, pr=5, tooling=base, head=head, base=base, diff_base=base,
                  completion='complete', execution_mode='commit', tooling_approved=True,
                  installed_tooling_matches_T=True, missing_context=[], config_differences=[],
                  verdicts={r: 'approve' for r in RUBRICS} | (verdicts or {}), reviews=reviews or {})
    _, body = make_record(result)
    return {'id': cid, 'body': body}, parse_record(body)


def finding(issue):
    return {'file': 'SphereCeti/B.lean', 'line': 3, 'issue': issue, 'fix': 'fix it', 'evidence': 'grep'}


class ComparisonTests(unittest.TestCase):
    def prediction(self, head, main, carry):
        return {'id': 'p1', 'repository': REPO, 'pr': 5, 'current': {'head': head, 'main': main},
                'rubrics': {r: {'prediction': 'carry' if r in carry else 'rerun', 'class': cop.CLASSES[r],
                                'verdict': 'approve'} for r in RUBRICS}}

    def test_missed_findings_and_savings(self):
        old, _ = record_comment(10, '1' * 40, '2' * 40)
        new, record = record_comment(
            20, '3' * 40, '4' * 40, verdicts={'correctness': 'request_changes'},
            reviews={'correctness': {'summary': 'Wrong.', 'findings': [finding('The statement is vacuous.')]},
                     'naming': {'summary': 'Fine.', 'findings': [finding('A note that keeps approve.')]},
                     'reuse': {'summary': 'Dup.', 'findings': [finding('Duplicates X.')]}})
        costs = {r: {'cost_usd': 0.1, 'duration_s': 10.0} for r in RUBRICS}
        result = cop.compare(self.prediction('3' * 40, '4' * 40, CLOSURE), old['body'], record, new['body'], costs)
        self.assertTrue(result['comparable'])
        self.assertEqual(result['missed'], ['correctness', 'naming'])
        self.assertEqual(result['rubrics']['correctness']['outcome'], 'missed')
        self.assertEqual(result['rubrics']['naming']['new_findings'], ['A note that keeps approve.'])
        self.assertEqual(result['rubrics']['documentation']['outcome'], 'confirmed')
        self.assertEqual(result['rubrics']['reuse']['outcome'], 'rerun_changed')
        self.assertEqual(result['rubrics']['scope']['outcome'], 'rerun_unchanged')
        self.assertEqual(result['saved'], {'rubrics': [r for r in RUBRICS if r in CLOSURE], 'runs': 5,
                                           'cost_usd': 0.5, 'duration_s': 50.0})

    def test_other_head_or_main_is_not_directly_comparable_and_unknown_costs_stay_unknown(self):
        old, _ = record_comment(10, '1' * 40, '2' * 40)
        new, record = record_comment(20, '5' * 40, '6' * 40)
        result = cop.compare(self.prediction('3' * 40, '4' * 40, CLOSURE), old['body'], record, new['body'],
                             {'correctness': {'cost_usd': 0.1, 'duration_s': 10.0}})
        self.assertFalse(result['comparable'])
        self.assertEqual(len(result['notes']), 2)
        self.assertEqual(result['missed'], [])
        self.assertIsNone(result['saved']['cost_usd'])


class CommandTests(unittest.TestCase):
    """The command line with GitHub replaced by a fixed context: nothing is written without --append."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = Path(self.tmp.name)
        self.r = Repo(root)
        self.m1 = self.r.main_commit({'SphereCeti/C.lean': BASE['SphereCeti/C.lean'] + '-- changed\n'})
        self.head = self.r.update(self.r.h1, self.m1)
        record = self.r.record()
        self.old = {'id': 10, 'body': 'old'}
        self.records = [(self.old, record)]
        storage = root / 'state'
        run = storage / REPO.replace('/', '__') / 'runs' / 'run1'
        (run / 'engine-archive/records/runs/5').mkdir(parents=True)
        (run / 'record.json').write_text(json.dumps({'record_id': record['record_id']}))
        for i, rubric in enumerate(RUBRICS):
            (run / f'engine-archive/records/runs/5/r-{i}.json').write_text(json.dumps(
                {'rubric': rubric, 'head_sha': self.r.h1, 'cost_usd': 0.1, 'duration_s': 20.0}))
        test = self

        class Context:
            def __init__(self, args):
                self.repo, self.main, self.head, self.description = test.r.path, test.m1, test.head, DESCRIPTION
                self.repository, self.storage = REPO, str(storage)

            def records(self):
                return test.records
        patcher = mock.patch.object(cop, 'Context', Context)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.log = root / 'log' / 'log.jsonl'
        # The classification is pinned to the real rubrics; the fixture's own text stands in for them.
        digest = mock.patch.object(cop, 'CLASSIFIED_RUBRICS_DIGEST', self.r.rubrics)
        digest.start()
        self.addCleanup(digest.stop)

    def run_cli(self, *argv):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cop.main(list(argv) + ['--log', str(self.log)]), 0)
        return out.getvalue()

    def test_predict_then_compare(self):
        text = self.run_cli('predict', '--pr', '5')
        self.assertIn('Prediction: rerun 5 of 10', text)
        self.assertIn("Today's rule: rerun everything", text)
        self.assertIn('Carrying would save 5 rubric runs, about $0.50 and 100 s', text)
        self.assertFalse(self.log.exists())  # read-only without --append
        self.run_cli('predict', '--pr', '5', '--append')
        [entry] = cop.read_log(self.log)
        self.assertEqual(entry['kind'], 'prediction')
        self.assertEqual(entry['record_comment'], 10)
        self.assertEqual(entry['estimate']['source'], 'record')
        self.assertEqual(entry['id'], cop.entry_id(entry))
        self.assertNotIn(self.tmp.name, self.log.read_text())  # no local paths in the shared log

        new, record = record_comment(20, self.head, self.m1)
        old, _ = record_comment(10, self.r.h1, self.r.m0)
        self.old['body'] = old['body']
        self.records.append((new, record))
        result = json.loads(self.run_cli('compare', '--pr', '5', '--json', '--append'))
        self.assertEqual(result['prediction'], entry['id'])
        self.assertTrue(result['comparable'])
        self.assertEqual(result['missed'], [])
        self.assertEqual(result['saved']['runs'], 5)
        self.assertEqual(result['saved']['cost_source'], "the prediction's estimate")
        self.assertEqual([e['kind'] for e in cop.read_log(self.log)], ['prediction', 'comparison'])


if __name__ == '__main__':
    unittest.main()
