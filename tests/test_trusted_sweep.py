# SPDX-License-Identifier: Apache-2.0
"""The trusted sweep dispatches exactly the refreshes that pull_request_target no longer starts,
and keeps every open PR's area labels and `stacked` current."""
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import trusted_sweep as sweep

A, B, C, D = 'a' * 40, 'b' * 40, 'c' * 40, 'd' * 40


def pr(number, head, base='main', draft=False):
    return {'number': number, 'state': 'open', 'draft': draft, 'base': {'ref': base}, 'head': {'sha': head}}


def refresh(number, head):
    return {'event': 'workflow_dispatch', 'display_title': f'refresh #{number} at {head}',
            'status': 'completed', 'conclusion': 'failure', 'head_sha': 'f' * 40}


def target(head, status='completed', conclusion='startup_failure'):
    return {'event': 'pull_request_target', 'head_sha': head, 'status': status, 'conclusion': conclusion}


class TrustedSweepTests(unittest.TestCase):
    def test_only_open_non_draft_prs_against_main_are_candidates(self):
        pulls = [pr(5, A), pr(3, B, base='proof/parent'), pr(4, C, draft=True), pr(2, D),
                 {**pr(6, 'not-a-sha')}]
        self.assertEqual(sweep.candidates(pulls), [(2, D), (5, A)])

    def test_heads_without_a_trusted_build_or_run_are_refreshed_once(self):
        pulls = [pr(1, A), pr(2, B), pr(3, C), pr(4, D)]
        runs = [refresh(2, B),                          # already dispatched for this head: never again
                target(C, status='in_progress', conclusion=None),  # a run is under way
                target(A)]                              # blocked at startup: does not count
        has_build = lambda head: head == D             # a status already exists
        self.assertEqual(sweep.plan(pulls, runs, has_build), [(1, A)])

    def test_a_new_head_is_refreshed_even_after_its_predecessor_was(self):
        self.assertEqual(sweep.plan([pr(1, B)], [refresh(1, A)], lambda head: False), [(1, B)])

    def test_a_successful_pull_request_target_run_covers_the_head(self):
        self.assertEqual(sweep.plan([pr(1, A)], [target(A, conclusion='success')], lambda head: False), [])

    def test_dispatches_are_bounded_per_sweep(self):
        pulls = [pr(n, f'{n:040x}') for n in range(1, 30)]
        todo = sweep.plan(pulls, [], lambda head: False, limit=10)
        self.assertEqual([n for n, _ in todo], list(range(1, 11)))

    def test_workflow_runs_only_on_main_with_minimal_permissions_and_pinned_actions(self):
        text = (ROOT / '.github/workflows/trusted-sweep.yml').read_text()
        triggers = text.split('\non:\n', 1)[1].split('\npermissions:', 1)[0]
        self.assertEqual(re.findall(r'^  (\w+):', triggers, re.M), ['workflow_run', 'schedule', 'workflow_dispatch'])
        self.assertIn('workflows: [CI]', triggers)  # never pull_request or pull_request_target
        self.assertIn('permissions: {}', text)
        self.assertNotIn('ref: ${{', text)  # never checks out a PR
        for uses in re.findall(r'^\s*(?:- )?uses:\s*(\S+)', text, re.M):
            with self.subTest(uses=uses):
                self.assertRegex(uses, r'@[0-9a-f]{40}$')
        # The labels job runs the script on every open PR; actions/labeler and area-labels.yml are gone.
        self.assertIn('run: python3 scripts/trusted_sweep.py labels\n', text)
        self.assertIn('            scripts/trusted_sweep.py\n            .github/labeler.yml\n', text)
        self.assertNotRegex(text, r'uses:\s*actions/labeler')
        self.assertFalse((ROOT / '.github/workflows/area-labels.yml').exists())


LABELER_TEXT = (ROOT / '.github/labeler.yml').read_text()
RULES = sweep.area_rules(LABELER_TEXT)


def area(files, rules=RULES):
    return {label for label, groups in rules.items() if sweep.rule_matches(groups, files)}


def rebased(previous, current='main'):
    return {'__typename': 'BaseRefChangedEvent', 'previousRefName': previous, 'currentRefName': current}


def labeled(name='stacked'):
    return {'__typename': 'LabeledEvent', 'label': {'name': name}}


def open_pr(number, base='main', labels=(), files=('SphereCeti/E8/Lattice.lean',)):
    return {'number': number, 'base': base, 'labels': set(labels), 'files': list(files)}


class LabelerConfigTests(unittest.TestCase):
    """.github/labeler.yml read and evaluated as actions/labeler v7 does, for the subset it uses."""

    def test_the_subset_parser_reads_labeler_yml_as_yaml_does(self):
        tree = sweep.yaml_subset(LABELER_TEXT)
        self.assertEqual(sorted(tree), ['area:infrastructure', 'area:proof-library', 'area:roadmap'])
        self.assertEqual(tree['area:proof-library'],
                         [{'changed-files': [{'all-globs-to-any-file': ['SphereCeti/**/*.lean', '!SphereCeti/Basic.lean']}]}])
        fixture = ("a:b:\n- all:\n  - changed-files:\n    - any-glob-to-any-file:\n      - 'x/**'  # it's\n"
                   "      - y.md\n    - all-globs-to-all-files: '!z/*'\n# comment\nc:\n  - changed-files:\n"
                   "      - any-glob-to-any-file: 'it''s'\n")
        expected = {'a:b': [{'all': [{'changed-files': [{'any-glob-to-any-file': ['x/**', 'y.md']},
                                                        {'all-globs-to-all-files': '!z/*'}]}]}],
                    'c': [{'changed-files': [{'any-glob-to-any-file': "it's"}]}]}
        self.assertEqual(sweep.yaml_subset(fixture), expected)
        try:
            import yaml
        except ImportError:
            return
        for text in (LABELER_TEXT, fixture):
            self.assertEqual(sweep.yaml_subset(text), yaml.safe_load(text))

    def test_yaml_outside_the_subset_is_refused(self):
        for text in ("a: [x]\n", 'a:\n- "x"\n', "a: &x y\n", "a:\n\t- x\n", "a: |\n  x\n", "a:\n- x\n  b: y\n",
                     "a:\n- x\na:\n- y\n", "a:\n- yes\n", "a:\n- 1.5\n", "a:\n  - x\n - y\n", "a: 'x\n"):
            with self.subTest(text=text), self.assertRaises(sweep.ConfigError):
                sweep.yaml_subset(text)

    def test_rules_outside_the_supported_subset_are_refused(self):
        for text in ("- x\n",
                     "stacked:\n- changed-files:\n  - any-glob-to-any-file: x\n",
                     "s:\n- base-branch: 'x'\n",
                     "s:\n- head-branch: 'x'\n",
                     "max-files-changed: 5\n",
                     "s:\n- changed-files:\n    any-glob-to-any-file: x\n",
                     "s:\n- changed-files:\n  - any-file: x\n",
                     "s:\n- any: x\n",
                     "s:\n- changed-files:\n  - any-glob-to-any-file: 'x/{a,b}'\n",
                     "s:\n- changed-files:\n  - any-glob-to-any-file: 'x/a**'\n",
                     "s:\n- changed-files:\n  - any-glob-to-any-file: '!!x'\n",
                     "s:\n- changed-files:\n  - any-glob-to-any-file: 'x/?'\n"):
            with self.subTest(text=text), self.assertRaises(sweep.ConfigError):
                sweep.area_rules(text)

    def test_area_labels_match_labeler_yml_on_fixtures(self):
        cases = {
            ('SphereCeti/E8/Lattice.lean', 'MIGRATION.md'): {'area:proof-library'},  # a proof PR, not roadmap
            ('SphereCeti/a/b/c.lean',): {'area:proof-library'},                       # ** spans directories
            ('SphereCeti/Foo.lean',): {'area:proof-library'},                         # ** spans none
            ('SphereCetiRoadmap/Targets.lean', 'UPSTREAM.md'): {'area:roadmap'},
            ('SphereCetiRoadmap.lean',): {'area:roadmap'},
            ('CONVENTIONS.md', 'SphereCeti/Basic.lean'): set(),  # Basic is a library file but excluded
            ('SphereCeti/Basic.lean',): set(),
            ('SphereCeti/notes.md',): set(),
            ('.github/workflows/ci.yml',): {'area:infrastructure'},                   # dot: true
            ('docs/infrastructure/x.md', 'README.md'): {'area:infrastructure'},
            ('lakefile.toml',): {'area:infrastructure'},
            ('sub/lakefile.toml', 'docs/other.md'): set(),                           # anchored at the root
            ('scripts/x.py', 'SphereCeti/Foo/Bar.lean', 'PROVENANCE.md'): {'area:infrastructure', 'area:proof-library'},
            (): set(),
        }
        for files, expected in cases.items():
            with self.subTest(files=files):
                self.assertEqual(area(list(files)), expected)

    def test_labeler_option_and_group_semantics(self):
        rules = sweep.area_rules(
            "any-any:\n- changed-files:\n  - any-glob-to-any-file:\n    - 'a/*'\n    - 'b/*'\n"
            "any-all:\n- changed-files:\n  - any-glob-to-all-files:\n    - 'a/*'\n    - 'b/*'\n"
            "all-any:\n- changed-files:\n  - all-globs-to-any-file:\n    - '*/x'\n    - 'a/*'\n"
            "all-all:\n- changed-files:\n  - all-globs-to-all-files:\n    - '**'\n    - '!b/**'\n"
            "both:\n- all:\n  - changed-files:\n    - any-glob-to-any-file: 'a/*'\n    - any-glob-to-any-file: 'b/*'\n"
            "either:\n- changed-files:\n  - any-glob-to-any-file: 'a/*'\n- changed-files:\n  - any-glob-to-any-file: 'b/*'\n")
        self.assertEqual(area(['a/x', 'b/y'], rules), {'any-any', 'all-any', 'both', 'either'})
        self.assertEqual(area(['a/x', 'a/y'], rules), {'any-any', 'any-all', 'all-any', 'all-all', 'either'})
        self.assertEqual(area(['c/x'], rules), {'all-all'})
        # labeler: an `all` group fails without changed files; any-glob-to-all-files and
        # all-globs-to-all-files hold vacuously in an `any` group.
        self.assertEqual(area([], rules), {'any-all', 'all-all'})

    def test_labeler_yml_has_no_branch_rule(self):
        # `stacked` comes from the API's base branch; a branch rule could not see it in the sweep.
        self.assertEqual(sorted(RULES), ['area:infrastructure', 'area:proof-library', 'area:roadmap'])
        rules = ''.join(line for line in LABELER_TEXT.splitlines(True) if not line.lstrip().startswith('#'))
        self.assertNotIn('branch', rules)


class StackedLabelTests(unittest.TestCase):
    def plan(self, pulls, events=None):
        calls = []
        def read(number):
            calls.append(number)
            return (events or {}).get(number, [])
        return sweep.label_plan(pulls, RULES, read), calls

    def test_stacked_is_added_when_the_base_is_not_main(self):
        plan, calls = self.plan([open_pr(1, base='proof/parent', labels={'area:proof-library'}),
                                 open_pr(2, base='stack/x-base', labels={'area:proof-library', 'stacked'})])
        self.assertEqual(plan, [(1, ['stacked'], [])])
        self.assertEqual(calls, [])  # no history is read to add the label

    def test_a_label_added_while_the_pr_was_against_main_is_never_removed(self):
        # #288's stack check, or a maintainer, labelled a bundle against main: the label stays.
        cases = {'never retargeted': [labeled()],
                 'labelled after the retarget to main': [labeled(), rebased('proof/parent'), labeled()],
                 'no label event in the window': [rebased('proof/parent')],
                 'inconsistent history': [labeled(), rebased('proof/parent', current='proof/other')],
                 'unknown previous base': [labeled(), rebased(None)]}
        for name, events in cases.items():
            with self.subTest(name):
                plan, calls = self.plan([open_pr(5, labels={'area:proof-library', 'stacked'})], {5: events})
                self.assertEqual(plan, [])
                self.assertEqual(calls, [5])

    def test_a_label_added_while_stacked_is_removed_after_the_retarget_to_main(self):
        for events in ([labeled(), rebased('proof/parent')],
                       [rebased('proof/a', current='proof/b'), labeled(), rebased('proof/b', current='proof/c'),
                        labeled('area:proof-library'), rebased('proof/c')]):
            with self.subTest(events=events):
                plan, _ = self.plan([open_pr(5, labels={'area:proof-library', 'stacked'})], {5: events})
                self.assertEqual(plan, [(5, [], ['stacked'])])
        # A label added on main, then the PR was stacked and retargeted back: that was while stacked.
        self.assertTrue(sweep.added_while_stacked('main', [rebased('main', 'proof/x'), labeled(), rebased('proof/x')]))

    def test_area_labels_are_synced_and_other_labels_kept(self):
        pulls = [open_pr(1, labels={'area:roadmap', 'needs-review'}),                 # wrong area label
                 open_pr(2, files=['scripts/x.py'], labels={'area:infrastructure'}),  # already right
                 open_pr(3, base='proof/p', files=['tests/t.py'], labels=())]
        plan, _ = self.plan(pulls)
        self.assertEqual(plan, [(1, ['area:proof-library'], ['area:roadmap']),
                                (3, ['area:infrastructure', 'stacked'], [])])


class FakeGitHub(sweep.GitHub):
    def __init__(self, pages, rest_files=None, fail_delete=None):
        super().__init__('o/r', 'token')
        self.pages_, self.rest_files, self.fail_delete, self.calls = pages, rest_files or {}, fail_delete, []

    def request(self, method, path, payload=None):
        self.calls.append((method, path, payload))
        if path.endswith('/graphql'):
            if 'timelineItems' in payload['query']:
                return {'data': {'repository': {'pullRequest': {'timelineItems': {'nodes': [labeled(), rebased('p')]}}}}}, None
            return {'data': {'repository': {'pullRequests': self.pages_[payload['variables']['after']]}}}, None
        if method == 'GET':
            return [{'filename': f} for f in self.rest_files[path]], None
        if method == 'DELETE' and self.fail_delete:
            raise sweep.urllib.error.HTTPError(path, self.fail_delete, 'gone', {}, None)
        return [], None


def node(number, base='main', labels=(), files=(), more=False):
    return {'number': number, 'baseRefName': base, 'labels': {'nodes': [{'name': n} for n in labels]},
            'files': {'pageInfo': {'hasNextPage': more}, 'nodes': [{'path': f} for f in files]}}


class LabelSweepTests(unittest.TestCase):
    def test_every_open_pr_is_listed_across_pages_with_all_its_files(self):
        big = [f'docs/f{i}.md' for i in range(150)] + ['scripts/late.py']
        pages = {None: {'pageInfo': {'hasNextPage': True, 'endCursor': 'c1'},
                        'nodes': [node(n, files=['SphereCeti/A.lean']) for n in range(1, 51)]},
                 'c1': {'pageInfo': {'hasNextPage': False, 'endCursor': None},
                        'nodes': [node(51, base='proof/p', files=big[:100], more=True), node(52, files=[])]}}
        api = FakeGitHub(pages, rest_files={'/pulls/51/files?per_page=100': big})
        pulls = api.open_pulls_with_files()
        self.assertEqual([p['number'] for p in pulls], list(range(1, 53)))  # no update-time window
        self.assertEqual(pulls[50]['files'], big)  # completed from REST beyond the first 100
        plan = sweep.label_plan(pulls, RULES, api.label_events)
        # Every PR that needs a change, however long ago it was updated; #52 changes no file.
        self.assertEqual([n for n, *_ in plan], list(range(1, 52)))
        self.assertEqual(plan[50], (51, ['area:infrastructure', 'stacked'], []))

    def test_writes_are_bounded_and_the_rest_waits_for_the_next_sweep(self):
        api = FakeGitHub({})
        plan = [(n, ['area:proof-library'], ['area:roadmap']) for n in range(1, 40)]
        with patch('builtins.print'):
            left = sweep.apply_labels(api, plan, limit=10)
        self.assertEqual([n for n, *_ in left], list(range(6, 40)))
        self.assertEqual(api.calls[:2], [('POST', '/issues/1/labels', {'labels': ['area:proof-library']}),
                                         ('DELETE', '/issues/1/labels/area%3Aroadmap', None)])
        self.assertEqual(len(api.calls), 10)

    def test_a_label_already_gone_is_not_an_error_but_other_failures_are(self):
        with patch('builtins.print'):
            self.assertEqual(sweep.apply_labels(FakeGitHub({}, fail_delete=404), [(1, [], ['stacked'])]), [])
            with self.assertRaises(sweep.urllib.error.HTTPError):
                sweep.apply_labels(FakeGitHub({}, fail_delete=403), [(1, [], ['stacked'])])

    def test_command_line(self):
        for argv in (['x'], ['x', 'recent', '90'], ['x', 'refresh', '--dry-run'], ['x', 'labels', '--apply']):
            with self.subTest(argv=argv), patch('sys.stderr'):
                self.assertEqual(sweep.main(argv), 2)


if __name__ == '__main__': unittest.main()
