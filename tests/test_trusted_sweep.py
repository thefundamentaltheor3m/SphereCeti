# SPDX-License-Identifier: Apache-2.0
"""The trusted sweep dispatches exactly the refreshes that pull_request_target no longer starts."""
from datetime import datetime, timezone
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import trusted_sweep as sweep

A, B, C, D = 'a' * 40, 'b' * 40, 'c' * 40, 'd' * 40


def pr(number, head, base='main', draft=False, updated='2026-12-05T18:00:00Z'):
    return {'number': number, 'state': 'open', 'draft': draft, 'base': {'ref': base},
            'head': {'sha': head}, 'updated_at': updated}


def refresh(number, head, status='completed', conclusion='failure'):
    return {'event': 'workflow_dispatch', 'display_title': f'refresh #{number} at {head}',
            'status': status, 'conclusion': conclusion, 'head_sha': 'f' * 40}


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
        # The predecessor's refresh was superseded by the new head (a notice, success): same answer.
        self.assertEqual(sweep.plan([pr(1, B)], [refresh(1, A, conclusion='success')], lambda head: False),
                         [(1, B)])

    def test_a_refresh_that_main_superseded_is_dispatched_again(self):
        # pr-build.yml ends a refresh that main overtook successfully, with a notice and no statuses
        # (run 48986223564, refresh #207). Its success is not coverage: the same head goes again.
        superseded = refresh(207, A, conclusion='success')
        self.assertEqual(sweep.plan([pr(207, A)], [superseded], lambda head: False), [(207, A)])
        # A refresh that succeeded and published is covered by its trusted-build status instead.
        self.assertEqual(sweep.plan([pr(207, A)], [superseded], lambda head: head == A), [])
        # The repeat refresh, once dispatched, covers the head while it is queued or running.
        for status in ('queued', 'in_progress', 'waiting'):
            with self.subTest(status=status):
                again = refresh(207, A, status=status, conclusion=None)
                self.assertEqual(sweep.plan([pr(207, A)], [again, superseded], lambda head: False), [])

    def test_a_refresh_that_ended_without_success_keeps_covering_its_head(self):
        # One automatic attempt per head: a failed or cancelled refresh (a refusal, a build failure,
        # or a superseded run whose candidate job failed) is not dispatched again.
        for conclusion in ('failure', 'cancelled', 'timed_out', 'startup_failure'):
            with self.subTest(conclusion=conclusion):
                self.assertEqual(sweep.plan([pr(1, A)], [refresh(1, A, conclusion=conclusion)], lambda head: False), [])
                self.assertEqual(sweep.plan([pr(1, A)], [refresh(1, A, conclusion=conclusion),
                                                         refresh(1, A, conclusion='success')], lambda head: False), [])

    def test_a_successful_pull_request_target_run_covers_the_head(self):
        self.assertEqual(sweep.plan([pr(1, A)], [target(A, conclusion='success')], lambda head: False), [])

    def test_dispatches_are_bounded_per_sweep(self):
        pulls = [pr(n, f'{n:040x}') for n in range(1, 30)]
        todo = sweep.plan(pulls, [], lambda head: False, limit=10)
        self.assertEqual([n for n, _ in todo], list(range(1, 11)))

    def test_recent_lists_open_prs_updated_within_the_window_including_stacked(self):
        now = datetime(2026, 12, 5, 18, 30, tzinfo=timezone.utc)
        pulls = [pr(1, A, updated='2026-12-05T18:10:00Z'), pr(2, B, base='proof/x', updated='2026-12-05T17:05:00Z'),
                 pr(3, C, updated='2026-12-05T16:00:00Z')]
        self.assertEqual(sweep.recent(pulls, now, 90), [1, 2])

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
        labeler = (ROOT / '.github/workflows/area-labels.yml').read_text()
        self.assertEqual(re.findall(r'actions/labeler@\S+', text), re.findall(r'actions/labeler@\S+', labeler))


if __name__ == '__main__': unittest.main()
