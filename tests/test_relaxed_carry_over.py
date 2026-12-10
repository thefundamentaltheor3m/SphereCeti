# SPDX-License-Identifier: Apache-2.0
"""The relaxed carry-over rule, end to end through the real decision and controller.

The maintainers' decision after the carry-over experiment (#293): when every review input changed
on main since a 10/10 is a library file outside the PR's transitive import closure (computed in
current main merged with the head) and outside every directory holding a file the PR changes, the
other nine verdicts carry over and only `reuse` runs again, as an official scoped record that
approves on the current head. Anything else, or any doubt, is the full review, as before.

The rule is experimental: the policy switch `relaxed_carry_over` is off by default, and off the
controller decides exactly by today's rule, reporting the relaxed rule only as
`relaxed_carry_over_prediction`. Both switch states are covered.

The fixtures are test_auto_approval's Harness (real Git, GitHub-shaped GET responses) and
test_carry_over's update-branch controller harness; the PR adds SphereCeti/E8/Lattice.lean, which
imports SphereCeti.Basic, so its closure is {E8/Lattice, Basic} and its directory is SphereCeti/E8.
"""
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools/project'))
from sphereceti.auto_approval import auto_approval
from sphereceti.local_review import RUBRICS
from sphereceti.merge_observation import Reader
from sphereceti.review_post import GitHub
from review_fixture import commit, git
from test_auto_approval import OTHER, REVIEWER, Harness
import test_carry_over  # not its TestCase names: unittest would collect them here again
from test_review_records import comment

REPO = test_carry_over.REPO
CARRY = test_carry_over.DecisionCarryTests

LATTICE = 'module\n\npublic import SphereCeti.Basic\n\ntheorem e8 : True := trivial\n'
OUTSIDE = {'SphereCeti/Leech/Other.lean': 'module\n\n-- another proof landed on main\n'}
NINE = [r for r in RUBRICS if r != 'reuse']


def proof(repo):
    (repo / 'SphereCeti/E8/Lattice.lean').write_text(LATTICE)


class Fixture:
    update, github, prepared, run_controller = CARRY.update, CARRY.github, CARRY.prepared, CARRY.run_controller
    SWITCH = 'relaxed_carry_over = true\n'

    def setUp(self, change=proof):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.h = Harness(Path(self.tmp.name), change, policy_paths=('SphereCeti/E8',), merging=True,
                         approving_reviewers=(f'user:{REVIEWER}',), policy_extra=self.SWITCH)
        self.h1 = self.h.head  # the 10/10 (comment 10, by REVIEWER) is on this head
        self.reviews = [self.approval(self.h1)]

    def approval(self, head, user=REVIEWER):
        return {'id': 1, 'user': {'id': user, 'type': 'User'}, 'state': 'APPROVED', 'commit_id': head,
                'author_association': 'COLLABORATOR'}

    def move_main(self, files):
        h = self.h
        git(h.repo, 'checkout', '-q', '--detach', h.current)
        for name, text in files.items():
            (h.repo / name).parent.mkdir(parents=True, exist_ok=True)
            (h.repo / name).write_text(text)
        main = commit(h.repo)
        git(h.repo, 'checkout', '-q', 'proof/e8')
        return main

    def update_branch(self, main, *, extra=None):
        """GitHub's "Update branch" of the reviewed head with `main`; `extra` adds a change to the merge."""
        h = self.h
        tree = git(h.repo, 'merge-tree', '--write-tree', main, self.h1).split()[0]
        if extra:
            git(h.repo, 'checkout', '-q', '--detach', self.h1)
            git(h.repo, 'read-tree', tree)
            for name, text in extra.items():
                (h.repo / name).write_text(text)
                git(h.repo, 'update-index', '--add', name)
            tree = git(h.repo, 'write-tree')
            git(h.repo, 'checkout', '-qf', 'proof/e8')
        head = git(h.repo, 'commit-tree', tree, '-p', self.h1, '-p', main, '-m', 'Merge main into proof/e8')
        self.update(main, head)
        return head

    def reuse(self, verdict='approve', actor=OTHER, number=20):
        """An official scoped reuse re-review of the current head at current main."""
        h = self.h
        context = self.prepared(None, None, {'head': h.head, 'base': h.base, 'tooling': h.current})
        result = {**context, 'completion': 'partial', 'execution_mode': 'manual', 'scope': ['reuse'],
                  'verdicts': {r: 'approve' for r in RUBRICS} | {'reuse': verdict}}
        h.comments.append(comment(result, number=number, actor=actor)[0])

    def decide(self):
        args = SimpleNamespace(pr=1, assume_proof_paths=None, cache_dir=Path(self.tmp.name) / 'decision',
                               source_repo=self.h.repo, dependencies_dir=None)
        with patch.object(GitHub, 'call', side_effect=self.github), \
                patch('sphereceti.merge_observation.prepare', side_effect=self.prepared):
            return auto_approval(args, self.h.project, client=Reader(REPO))

    def controller(self):
        result, writer, _ = self.run_controller()
        return result['results'][0], writer


class RelaxedCarryTests(Fixture, unittest.TestCase):
    """The switch on: the rule as decided."""

    def test_an_outside_change_and_a_fresh_reuse_approval_carry_the_ten_of_ten(self):
        self.update_branch(self.move_main(OUTSIDE))
        self.reuse()
        self.reviews = [self.approval(self.h.head)]  # the maintainer approves the updated head
        item, writer = self.controller()
        self.assertEqual(item['state'], 'merged', item)
        self.assertEqual(writer.requests, [(f'repos/{REPO}/pulls/1/merge', {'sha': self.h.head, 'merge_method': 'squash'})])
        receipt = item['carry_over']
        self.assertEqual((receipt['rule'], receipt['satisfied'], receipt['carried_from']), ('reuse-only', True, self.h1))
        self.assertEqual((receipt['carried'], receipt['ran_again'], receipt['must_run_again']), (NINE, ['reuse'], []))
        self.assertEqual(receipt['changed_library'], ['SphereCeti/Leech/Other.lean'])
        self.assertEqual(receipt['closure']['local_modules'], ['SphereCeti/Basic.lean', 'SphereCeti/E8/Lattice.lean'])
        self.assertEqual((receipt['directories'], receipt['in_closure'], receipt['same_directory']),
                         (['SphereCeti/E8'], [], []))
        self.assertEqual([(r['comment'], r['identity'], r['current']) for r in receipt['reuse_records']],
                         [(20, f'user:{OTHER}', True)])

    def test_without_the_fresh_reuse_record_it_needs_a_reuse_only_review(self):
        self.update_branch(self.move_main(OUTSIDE))
        item, writer = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertTrue(item['reasons'][0].startswith('reuse-only re-review needed: library changed on main since '
                                                      "the review only outside the PR's import closure"), item['reasons'])
        self.assertIn(f"reuse-only re-review: run `sphereceti review 1 --rubrics reuse` on head {self.h.head[:12]}",
                      item['reasons'])
        self.assertEqual((item['carry_over']['must_run_again'], item['carry_over']['carried']), (['reuse'], NINE))
        self.assertEqual(writer.requests, [])
        # A reuse record that ran before main moved again does not count: inputs changed since it ran.
        self.reuse()
        self.update_branch(self.move_main({'SphereCeti/Leech/More.lean': 'module\n'}))
        decision = self.decide()
        inputs = next(r for r in decision['requirements'] if r['id'] == 'review_inputs')
        self.assertEqual(inputs['status'], 'fail')

    def test_the_formal_approval_of_the_older_head_does_not_carry_under_the_relaxed_rule(self):
        self.update_branch(self.move_main(OUTSIDE))
        self.reuse()
        item, writer = self.controller()
        self.assertEqual(item['state'], 'blocked', item)
        self.assertTrue(any('no qualifying approval' in r for r in item['reasons']), item['reasons'])
        self.assertEqual(writer.requests, [])

    def test_a_change_inside_the_import_closure_needs_the_full_review(self):
        self.update_branch(self.move_main({'SphereCeti/Basic.lean': (self.h.repo / 'SphereCeti/Basic.lean').read_text()
                                           + '\n-- main changed an imported module\n'}))
        self.reuse()
        item, writer = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertIn("library changed on main inside the PR's import closure: SphereCeti/Basic.lean",
                      ' '.join(item['reasons']))
        self.assertEqual((item['carry_over']['rule'], item['carry_over']['in_closure']),
                         ('full', ['SphereCeti/Basic.lean']))
        self.assertEqual(item['carry_over']['must_run_again'], list(RUBRICS))
        self.assertEqual(writer.requests, [])

    def test_a_change_in_a_directory_the_pr_changes_needs_the_full_review(self):
        self.update_branch(self.move_main({'SphereCeti/E8/Basic.lean': 'module\n-- a sibling changed on main\n'}))
        self.reuse()
        item, _ = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertIn('library changed on main in a directory the PR changes: SphereCeti/E8/Basic.lean',
                      ' '.join(item['reasons']))
        self.assertEqual((item['carry_over']['rule'], item['carry_over']['same_directory']),
                         ('full', ['SphereCeti/E8/Basic.lean']))

    def test_a_fresh_reuse_request_for_changes_blocks(self):
        self.update_branch(self.move_main(OUTSIDE))
        self.reuse('request_changes')
        self.reviews = [self.approval(self.h.head)]
        item, writer = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        decision = self.decide()
        self.assertFalse(decision['would_approve'])
        self.assertIn(f'official_review: user:{OTHER}: review requests changes or lacks an approval', decision['reasons'])
        attempt = next(r for r in decision['requirements'] if r['id'] == 'official_review')['evidence']['carry_attempts'][0]
        self.assertIn('a later record on the current head does not approve', attempt['reason'])
        self.assertEqual(writer.requests, [])

    def test_a_tooling_or_rubric_change_needs_the_full_review(self):
        for files in ({'tools/review/rubric.md': 'a stricter rubric\n'},
                      {'tools/project/sphereceti/gate.py': '# tooling\n'}):
            with self.subTest(files=list(files)):
                self.setUp()
                self.update_branch(self.move_main({**OUTSIDE, **files}))
                self.reuse()
                item, _ = self.controller()
                self.assertEqual(item['state'], 'needs_review', item)
                self.assertNotIn('carry_over', item)  # the relaxed rule never applied: today's full review
                decision = self.decide()
                attempt = next(r for r in decision['requirements']
                               if r['id'] == 'official_review')['evidence']['carry_attempts'][0]
                self.assertEqual((attempt['rule'], attempt['changed_inputs']['review tooling']),
                                 ('full', sorted(files)))

    def test_an_unparseable_import_needs_the_full_review(self):
        def broken(repo):
            (repo / 'SphereCeti/E8/Lattice.lean').write_text('module\n\npublic import SphereCeti.\n')
        self.setUp(broken)
        self.update_branch(self.move_main(OUTSIDE))
        self.reuse()
        item, _ = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertEqual(item['carry_over']['rule'], 'full')
        self.assertTrue(any('a partial module name SphereCeti.' in p for p in item['carry_over']['closure']['problems']))

    def test_the_prs_own_change_differing_needs_the_full_review(self):
        self.update_branch(self.move_main(OUTSIDE), extra={'SphereCeti/E8/Lattice.lean': LATTICE + '-- resolved\n'})
        self.reuse()
        item, writer = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        decision = self.decide()
        attempt = next(r for r in decision['requirements'] if r['id'] == 'official_review')['evidence']['carry_attempts'][0]
        self.assertFalse(attempt['same_change'])
        self.assertIn("the PR's own change differs after the update", attempt['reason'])
        self.assertEqual(writer.requests, [])

    # The same head, behind main.

    def test_the_same_head_behind_main_needs_reuse_then_an_update(self):
        main = self.move_main(OUTSIDE)
        h = self.h
        h.current = main
        h.activity[0]['after'] = main
        item, _ = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertIn('the head is behind main', item['reasons'][1])
        self.assertEqual(item['carry_over']['rule'], 'reuse-only')
        self.reuse()  # on the same head, at the new main
        decision = self.decide()
        inputs = next(r for r in decision['requirements'] if r['id'] == 'review_inputs')
        self.assertEqual(inputs['status'], 'pass', inputs['evidence'].get('reasons'))
        self.assertEqual(inputs['evidence']['carry_over']['ran_again'], ['reuse'])
        self.assertEqual(self.controller()[0]['state'], 'needs_update')


class SwitchedOffTests(Fixture, unittest.TestCase):
    """The switch off (the default): today's decisions, and the relaxed rule only as a prediction."""
    SWITCH = ''

    def test_199s_shape_needs_todays_full_review_and_predicts_reuse_only(self):
        # #199: a 10/10 on an update-branch ancestor; main then changed only a module elsewhere.
        self.update_branch(self.move_main(OUTSIDE))
        item, writer = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertEqual(item['reasons'], ['no accepted official review for the current head'])  # today's
        self.assertNotIn('carry_over', item)
        prediction = item['relaxed_carry_over_prediction']
        self.assertEqual((prediction['rule'], prediction['satisfied'], prediction['carried_from']),
                         ('reuse-only', False, self.h1))
        self.assertEqual((prediction['carried'], prediction['must_run_again']), (NINE, ['reuse']))
        self.assertTrue(prediction['reasons'][0].startswith('reuse-only re-review needed'), prediction['reasons'])
        self.assertEqual(writer.requests, [])

    def test_a_fresh_reuse_approval_changes_nothing_but_the_prediction(self):
        self.update_branch(self.move_main(OUTSIDE))
        self.reuse()
        self.reviews = [self.approval(self.h.head)]
        item, writer = self.controller()
        self.assertEqual((item['state'], item['reasons']),
                         ('needs_review', ['no accepted official review for the current head']))
        prediction = item['relaxed_carry_over_prediction']
        self.assertEqual((prediction['rule'], prediction['satisfied'], prediction['ran_again']),
                         ('reuse-only', True, ['reuse']))
        self.assertEqual(writer.requests, [])
        decision = self.decide()
        self.assertFalse(decision['would_approve'])
        self.assertFalse(next(r for r in decision['requirements'] if r['id'] == 'policy')['evidence']['relaxed_carry_over'])

    def test_the_same_head_behind_main_keeps_todays_reasons(self):
        main = self.move_main(OUTSIDE)
        self.h.current = main
        self.h.activity[0]['after'] = main
        self.reuse()  # ignored: the switch is off
        item, _ = self.controller()
        self.assertEqual(item['state'], 'needs_review', item)
        self.assertEqual(item['reasons'], ['library changed on main since the review: SphereCeti/Leech/Other.lean'])
        self.assertEqual(item['review_inputs']['changed_inputs'], {'library': ['SphereCeti/Leech/Other.lean']})
        prediction = item['relaxed_carry_over_prediction']
        self.assertEqual((prediction['rule'], prediction['satisfied']), ('reuse-only', True))

    def test_an_unrelated_main_change_merges_as_today_with_no_prediction(self):
        self.update_branch(self.move_main({'docs/infrastructure/notes.md': 'unrelated\n'}))
        self.reuse('request_changes')  # a scoped record is skipped like any partial record
        item, writer = self.controller()
        self.assertEqual(item['state'], 'merged', item)
        self.assertNotIn('relaxed_carry_over_prediction', item)
        self.assertEqual(len(writer.requests), 1)

    def test_a_full_review_prediction_names_the_failing_test(self):
        self.update_branch(self.move_main({'SphereCeti/E8/Basic.lean': 'module\n-- a sibling changed on main\n'}))
        item, _ = self.controller()
        self.assertEqual((item['state'], item['reasons']),
                         ('needs_review', ['no accepted official review for the current head']))
        prediction = item['relaxed_carry_over_prediction']
        self.assertEqual((prediction['rule'], prediction['same_directory']), ('full', ['SphereCeti/E8/Basic.lean']))


if __name__ == '__main__':
    unittest.main()
