# SPDX-License-Identifier: Apache-2.0
"""The progress dashboard counts layers, review states and the E8 track from plain data."""
import base64
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import progress_dashboard as dash

H, OLD = 'a' * 40, 'b' * 40
SUGGESTED = """/-! ## Layer 0: imports -/
#check foo
/-! ## Layer 6: E8 and Leech lattice data -/
theorem a : True := sorry
theorem b : True := sorry
/-! ## Layer 9: magic -/
theorem c : True := sorry
"""


def marker(head, approve=10, advisory=False, completion='complete'):
    verdicts = {f'r{i}': ('approve' if i < approve else 'request_changes') for i in range(10)}
    data = {'head': head, 'advisory': advisory, 'completion': completion, 'verdicts': verdicts}
    return f'<!--sphereceti-review:v1 {base64.b64encode(json.dumps(data).encode()).decode()}-->'


def pr(number, title, paths, *, comments=(), base='main', head=H, draft=False, mergeable='MERGEABLE', author='chris'):
    return {'number': number, 'title': title, 'isDraft': draft, 'baseRefName': base, 'headRefOid': head,
            'mergeable': mergeable, 'author': {'login': author}, 'files': {'nodes': [{'path': p} for p in paths]},
            'comments': {'nodes': [{'body': b, 'author': {'login': who, 'databaseId': uid}} for b, who, uid in comments]}}


REVIEWER = ('cameron', 7)


class DashboardTests(unittest.TestCase):
    def test_targets_are_counted_per_layer_section(self):
        self.assertEqual(dash.targets_per_layer(SUGGESTED), {0: 0, 6: 2, 9: 1})

    def test_layer_comes_from_the_title(self):
        self.assertEqual(dash.layer_of('Prove the E8 root count (Layer 6, G2)'), 6)
        self.assertEqual(dash.layer_of('Prove exact double zeros (Layers 7 and 8)'), 7)
        self.assertIsNone(dash.layer_of('Fix a typo'))
        self.assertIsNone(dash.layer_of('Layer 42 nonsense'))

    def test_review_states(self):
        auth = {'7'}
        ok = (marker(H),) + REVIEWER
        cases = [
            (pr(1, 't', ['SphereCeti/A.lean'], comments=[ok]), '10/10, merging'),
            (pr(2, 't', ['SphereCeti/A.lean'], comments=[(marker(OLD),) + REVIEWER]), 'revised, awaiting re-review'),
            (pr(3, 't', ['SphereCeti/A.lean'], comments=[(marker(H, 8),) + REVIEWER]), 'changes requested'),
            (pr(4, 't', ['SphereCeti/A.lean']), 'awaiting first review'),
            (pr(5, 't', ['SphereCeti/A.lean'], comments=[ok], base='proof/parent'), 'stacked, 10/10'),
            (pr(6, 't', ['SphereCeti/A.lean'], comments=[(marker(OLD),) + REVIEWER], base='proof/p'), 'stacked, revised'),
            (pr(7, 't', ['SphereCeti/A.lean'], base='proof/p'), 'stacked, unreviewed'),
            (pr(8, 't', ['SphereCeti/A.lean'], mergeable='CONFLICTING', comments=[ok]), 'conflicting'),
            (pr(9, 't', ['SphereCeti/A.lean'], draft=True), 'draft'),
            # Records that do not count: advisory, partial, unauthorized, or by the PR's author.
            (pr(10, 't', ['SphereCeti/A.lean'], comments=[(marker(H, advisory=True),) + REVIEWER]), 'awaiting first review'),
            (pr(11, 't', ['SphereCeti/A.lean'], comments=[(marker(H, completion='partial'),) + REVIEWER]), 'awaiting first review'),
            (pr(12, 't', ['SphereCeti/A.lean'], comments=[(marker(H), 'mallory', 99)]), 'awaiting first review'),
            (pr(13, 't', ['SphereCeti/A.lean'], comments=[(marker(H), 'chris', 7)]), 'awaiting first review'),
        ]
        for p, expected in cases:
            with self.subTest(pr=p['number']):
                self.assertEqual(dash.review_state(p, auth), expected)

    def test_render_counts_content_prs_layers_and_the_e8_track(self):
        now = datetime(2026, 12, 8, 12, tzinfo=timezone.utc)
        merged = [{'number': 1, 'title': 'E8 roots (Layer 6, G2)', 'mergedAt': '2026-12-05T00:00:00Z',
                   'files': [{'path': 'SphereCeti/E8/Roots.lean'}]},
                  {'number': 2, 'title': 'Magic (Layer 9)', 'mergedAt': '2026-11-01T00:00:00Z',
                   'files': [{'path': 'SphereCeti/Magic.lean'}]},
                  {'number': 3, 'title': 'Infra', 'mergedAt': '2026-12-06T00:00:00Z', 'files': [{'path': 'scripts/x.py'}]}]
        open_prs = [pr(10, 'E8 kernels (Layer 9)', ['SphereCeti/E8/K.lean'], comments=[(marker(H),) + REVIEWER]),
                    pr(11, 'Contours (Layer 9)', ['SphereCeti/C.lean']),
                    pr(12, 'Docs', ['README.md'])]
        text = dash.render(SUGGESTED, merged, open_prs, {'7'}, now)
        self.assertIn('**2 content PRs merged** (1 in the last 7 days)', text)
        self.assertIn('**2 open:** 1 10/10, merging, 1 awaiting first review.', text)
        self.assertIn('| 6 · E8 and Leech lattices | 2 | 1 | — |', text)
        self.assertIn('| 9 · magic functions | 1 | 1 | 1 10/10, merging, 1 awaiting first review |', text)
        self.assertIn('1 E8 PRs merged; 1 open.', text)
        self.assertIn('- **10/10, merging:** #10', text)
        self.assertRegex(text, r'### Merged in the last 7 days\n\n#1\n')

    def test_workflow_runs_from_main_with_minimal_permissions_and_pinned_actions(self):
        text = (ROOT / '.github/workflows/progress-dashboard.yml').read_text()
        triggers = text.split('\non:\n', 1)[1].split('\npermissions:', 1)[0]
        self.assertEqual(re.findall(r'^  (\w+):', triggers, re.M), ['push', 'schedule', 'workflow_dispatch'])
        self.assertIn('permissions: {}', text)
        self.assertIn('issues: write', text)
        for uses in re.findall(r'^\s*(?:- )?uses:\s*(\S+)', text, re.M):
            with self.subTest(uses=uses):
                self.assertRegex(uses, r'@[0-9a-f]{40}$')


if __name__ == '__main__': unittest.main()
