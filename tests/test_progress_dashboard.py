# SPDX-License-Identifier: Apache-2.0
"""The progress dashboard: who can move each PR, from the CLI's own queue logic, and the layer counts."""
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
sys.path.insert(0, str(ROOT / 'tools' / 'project'))
import progress_dashboard as dash
from sphereceti.board import board, lists, review_of, stacked_on
from sphereceti.config import parse_policy
from sphereceti.local_review import RUBRICS
from sphereceti.ready_to_merge import Cached
from sphereceti.review_records import RecordError, make_record
from review_fixture import automation_policy
from test_fast_queue import Hub, RestClient, SurveyReader
from test_review_queue import BASE, HEAD, OLD, PROJECT, REPO, comment, pr

CAROL, BOB = 2009342, 11
POLICY = parse_policy(automation_policy(authorized_reviewers=[f'user:{CAROL}', f'user:{BOB}']))
DIGESTS = ('dependency_digest', 'engine_digest', 'effective_rubrics_digest', 'installed_tooling_digest',
           'policy_digest', 'review_context_digest', 'description_digest')
SUGGESTED = """/-! ## Layer 0: imports -/
#check foo
/-! ## Layer 6: E8 and Leech lattice data -/
theorem a : True := sorry
theorem b : True := sorry
/-! ## Layer 9: magic -/
theorem c : True := sorry
"""
ROADMAP = '''namespace SphereCeti.Suggested
noncomputable section
/-! ## Layer 0: imports -/
/-! ## Layer 2: lattice bridge
A namespace word inside a comment is not a namespace. -/
namespace EuclideanLattice
/-- The carrier equivalence. -/
noncomputable def IntegralPresentation.carrierEquiv : Nat := by
  sorry
theorem shortName_ok : True := sorry
theorem already_proved : True := trivial
end EuclideanLattice
/-! ## Layer 6: E8 and Leech -/
namespace E8
theorem rootCard : True := sorry
theorem isOptimal : True := sorry -- a comment: sorry
end E8
namespace Leech
theorem isOptimal : True := sorry
instance instShells : Inhabited Nat := sorry
instance : Inhabited Bool := sorry
end Leech
/-! ## Layer 11: the main theorems -/
theorem main_thm : True := by
  exact E8.isOptimal
end
end SphereCeti.Suggested
'''
GREEN = [{'__typename': 'CheckRun', 'status': 'COMPLETED', 'conclusion': 'SUCCESS'}]
TRUSTED_OK = GREEN + [{'__typename': 'StatusContext', 'context': c, 'state': 'SUCCESS', 'targetUrl': 'u'}
                      for c in ('trusted-build', 'trusted-scope', 'trusted-merge')]
PENDING = [{'__typename': 'CheckRun', 'status': 'IN_PROGRESS', 'conclusion': None}]


def rec(cid, number, head=HEAD, verdicts=None, completion='complete', login='carol', user_id=CAROL):
    """A review record as `sphereceti review` posts it; partial records are advisory, as make_record says."""
    result = {'repository': REPO, 'pr': number, 'head': head, 'base': BASE, 'diff_base': BASE, 'tooling': 'd' * 40,
              'completion': completion, 'execution_mode': 'commit', 'tooling_approved': True,
              'installed_tooling_matches_T': True, 'missing_context': [], 'config_differences': [],
              'verdicts': {r: 'approve' for r in RUBRICS} | (verdicts or {}), 'reviews': {},
              **{k: 'e' * 64 for k in DIGESTS}}
    c = comment(cid, number, make_record(result)[1], login, user_id=user_id)
    c['html_url'] = f'https://github.com/{REPO}/pull/{number}#issuecomment-{cid}'
    return c


class Client(RestClient):
    """The REST reads the board makes beyond the queue's: main, a base branch's commits, PR commits."""

    def __init__(self, hub, branches=None, commits=None):
        super().__init__(hub)
        self.branches, self.commits = branches or {}, commits or {}

    def call(self, endpoint, **kwargs):
        path = endpoint.removeprefix(f'repos/{REPO}/')
        if path == 'commits/main':
            return {'sha': BASE}
        if path.startswith('compare/main...'):
            branch = path.removeprefix('compare/main...')
            commits = self.branches.get(branch)
            if commits is None:
                raise RecordError('GitHub operation failed')
            return {'ahead_by': len(commits), 'total_commits': len(commits), 'commits': [{'sha': s} for s in commits]}
        if path.startswith('pulls/') and path.endswith('/commits?per_page=100'):
            number = int(path.split('/')[1])
            pr = next(p for p in self.hub.prs if p['number'] == number)
            return [self.commits.get(number, [{'sha': pr['headRefOid'], 'parents': [{'sha': BASE}]}])]
        if path.startswith('git/commits/'):
            raise RecordError('GitHub operation failed')  # carry-over then says no, as for a missing commit
        if path.startswith('pulls?state=closed&head='):
            return [[]]  # no merged PR headed a stack/*-base branch
        return super().call(endpoint, **kwargs)


def sha(tag):
    import hashlib
    return hashlib.sha1(tag.encode()).hexdigest()


def world():
    """#1 new; #2 changes requested with child #3 (on its branch) and #7 (on a base branch, built from
    #2's earlier head); #4 waits for CI; #5 and #6 are 10/10; #8 is a partial review that stopped on
    a block; #9 was revised; #10 has its author's own 10/10 only; #11 answered its findings; #12
    bundles #2's earlier work by a merge (not a parent of the base); #13 sits on a base branch no
    open PR built."""
    heads = {n: sha(f'head {n}') for n in range(1, 14)}
    prs = [pr(1, head=heads[1], title='Prove the E8 root count (Layer 6)'),
           pr(2, head=heads[2], title='Leech shells (Layer 6)', headRefName='leech-shells'),
           pr(3, head=heads[3], title='Leech minimal vectors (Layer 6)', baseRefName='leech-shells'),
           pr(4, head=heads[4], title='Magic contour (Layer 9)', statusCheckRollup=PENDING),
           pr(5, head=heads[5], title='Ready one (Layer 9)'),
           pr(6, head=heads[6], title='Behind one (Layer 9)'),
           pr(7, head=heads[7], title='Leech kernels (Layer 9)', baseRefName='stack/leech-base'),
           pr(8, head=heads[8], title='Partial one (Layer 9)'),
           pr(9, head=heads[9], title='Revised one (Layer 9)'),
           pr(10, head=heads[10], title='Self-reviewed (Layer 9)'),
           pr(11, head=heads[11], title='Replied (Layer 9)'),
           pr(12, head=heads[12], title='Bundled Leech work (Layer 9)'),
           pr(13, head=heads[13], title='Orphan (Layer 9)', baseRefName='stack/gone-base')]
    for p in prs:
        if p['statusCheckRollup'] == GREEN:
            p['statusCheckRollup'] = deepcopy(TRUSTED_OK)
    comments = {
        2: [rec(20, 2, heads[2], {'generality': 'request_changes'})],
        5: [rec(50, 5, heads[5])],
        6: [rec(60, 6, heads[6])],
        8: [rec(80, 8, heads[8], {'scope': 'block'}, completion='partial')],
        9: [rec(90, 9, OLD, {'naming': 'request_changes'})],
        10: [rec(100, 10, heads[10], login='bob', user_id=BOB)],
        11: [rec(110, 11, heads[11], {'naming': 'request_changes'}), comment(111, 11, 'Renamed; see the diff.', 'bob')],
    }
    old2 = sha('earlier head 2')
    commits = {2: [{'sha': old2, 'parents': [{'sha': BASE}]}, {'sha': heads[2], 'parents': [{'sha': old2}]}],
               12: [{'sha': sha('own 12'), 'parents': [{'sha': BASE}]},
                    {'sha': heads[12], 'parents': [{'sha': sha('own 12')}, {'sha': old2}]}]}
    branches = {'stack/leech-base': [old2, heads[8], sha('base merge')], 'stack/gone-base': [sha('merged work')]}
    return Hub(prs, comments), heads, commits, branches


def controller_of(results):
    def controller(number):
        value = results[number]
        if isinstance(value, Exception):
            raise value
        return value
    return controller


class BoardTest(unittest.TestCase):
    def build(self, results=None):
        hub, heads, commits, branches = world()
        client = Client(hub, branches, commits)
        results = results or {5: {'state': 'would_merge', 'reasons': []},
                              6: {'state': 'needs_update', 'reasons': ['the head does not contain current main']}}
        data = board(PROJECT, POLICY, api=SurveyReader(hub, bulk=True), client=client,
                     controller=controller_of(results))
        return data, {p['number']: p for p in data['prs']}

    def test_review_states_come_from_official_records_about_the_current_head(self):
        _, by = self.build()
        states = {n: p['review']['state'] for n, p in by.items()}
        self.assertEqual(states, {1: 'new', 2: 'changes', 3: 'new', 4: 'new', 5: 'approved', 6: 'approved',
                                  7: 'new', 8: 'blocked', 9: 'revised', 10: 'new', 11: 'author_replied',
                                  12: 'new', 13: 'new'})
        self.assertEqual(by[2]['review']['rubrics'], ['generality'])
        self.assertTrue(by[8]['review']['partial'])  # a partial review that stopped on a block is not "unreviewed"
        self.assertEqual(by[8]['review']['rubrics'], ['scope'])

    def test_a_base_built_from_a_parents_earlier_head_still_names_it(self):
        data, _ = self.build()
        # #2 was revised after stack/leech-base was built from its earlier head; #12 merged that
        # earlier work into its own branch, so it reaches the base only through #2's commits.
        self.assertEqual(data['bases'], [
            {'branch': 'stack/gone-base', 'children': [13], 'parents': [], 'revised': [], 'note': None},
            {'branch': 'stack/leech-base', 'children': [7], 'parents': [2, 8], 'revised': [2], 'note': None}])

    def test_the_three_lists(self):
        data, by = self.build()
        found = lists(data)
        self.assertEqual([p['number'] for p in found['ready']], [1, 9, 10, 11, 12])
        self.assertEqual([p['number'] for p in found['ci']], [4])
        self.assertEqual([(e['pr']['number'], [c['pr'] for c in e['children']]) for e in found['unblock']],
                         [(2, [3, 7]), (8, [7])])
        self.assertEqual([b['branch'] for b in found['stale_bases']], ['stack/gone-base'])
        self.assertEqual(by[3]['waiting_on'], 'waiting on parent #2 (9/10 on its head)')
        lines = dash.who_can_move(data)
        text = '\n'.join(lines)
        self.assertEqual(lines[0], '## Who can move what?')
        self.assertIn('Account-independent', lines[2])
        self.assertIn('`sphereceti reviews` answers what you should review', lines[2])
        self.assertIn('**Ready for an eligible reviewer (5)**', text)
        self.assertIn('- #9 Revised one (Layer 9) — revised since its last review', text)
        self.assertIn('- #11 Replied (Layer 9) — author replied', text)
        self.assertIn('**Waiting for CI (1)**', text)
        self.assertIn('- #4 Magic contour (Layer 9) — CI (pending)', text)
        review = f'https://github.com/{REPO}/pull/2#issuecomment-20'
        self.assertIn(f'- #2 — address generality ([review]({review})) (`stack/leech-base` was built from an '
                      'earlier head of it: refresh it); unblocks 2:\n  - #3\n  - #7 — also waiting on #8\n', text)
        self.assertIn(f'- #8 — blocked on scope (partial review) ([review](https://github.com/{REPO}/pull/8'
                      '#issuecomment-80)); unblocks 1:\n  - #7 — also waiting on #2', text)
        self.assertIn('**Stacks needing a refresh or retarget**', text)
        self.assertIn("- `stack/gone-base` — #13 waits on it: refresh it from its parents' merged work, or retarget",
                      text)

    def test_a_fresh_push_waits_for_the_trusted_checks_on_its_new_head(self):
        old, new = sha('reviewed head'), sha('fresh push')
        hub = Hub([pr(20, head=old, title='Transition (Layer 9)', statusCheckRollup=deepcopy(TRUSTED_OK))], {})
        data = board(PROJECT, POLICY, api=SurveyReader(hub, bulk=True), client=Client(hub))
        self.assertEqual([p['number'] for p in lists(data)['ready']], [20])
        # The same PR right after a push: CI is green, but the trusted run has posted nothing yet.
        hub.prs[0].update(headRefOid=new, statusCheckRollup=deepcopy(GREEN))
        data = board(PROJECT, POLICY, api=SurveyReader(hub, bulk=True), client=Client(hub))
        found = lists(data)
        self.assertEqual(found['ready'], [])
        [waiting] = found['ci']
        self.assertEqual(waiting['readiness_reason'], f'awaits the trusted build on {new[:7]} (trusted-build, '
                                                      'trusted-scope, trusted-merge not posted yet)')
        self.assertEqual(dash.state(waiting), 'waiting for CI')

    def test_ten_of_ten_is_ready_to_merge_only_when_the_controller_says_so(self):
        data, by = self.build()
        self.assertEqual(dash.state(by[5]), 'ready to merge')
        self.assertEqual(dash.state(by[6]), '10/10 on current head')
        text = dash.render(SUGGESTED, [], {n: ['SphereCeti/A.lean'] for n in by}, data,
                           datetime(2026, 12, 8, 12, tzinfo=timezone.utc))
        self.assertIn('- #6 — 10/10 on current head; controller: needs_update (the head does not contain current '
                      'main)', text)
        self.assertNotIn('- #5 —', text)
        _, by = self.build({5: RuntimeError('gh: Resource not accessible by integration'),
                            6: {'state': 'would_merge', 'reasons': []}})
        self.assertEqual(dash.state(by[5]), '10/10 on current head')
        self.assertEqual(by[5]['controller']['reasons'],
                         ['controller not consulted: gh: Resource not accessible by integration'])

    def test_the_controllers_reason_is_carried_verbatim_and_clipped(self):
        reason = ('review inputs changed on main since the review: library: SphereCeti/E8/Theta.lean, '
                  'SphereCeti/E8/Lattice.lean')
        long = reason + ''.join(f', SphereCeti/E8/Part{i}.lean' for i in range(20))
        data, by = self.build({5: {'state': 'needs_review', 'reasons': [reason]},
                               6: {'state': 'needs_review', 'reasons': [long]}})
        text = dash.render(SUGGESTED, [], {n: ['SphereCeti/A.lean'] for n in by}, data,
                           datetime(2026, 12, 8, 12, tzinfo=timezone.utc))
        self.assertIn(f'- #5 — 10/10 on current head; controller: needs_review ({reason})', text)
        [line] = [l for l in text.splitlines() if l.startswith('- #6 — ')]
        self.assertTrue(line.startswith(f'- #6 — 10/10 on current head; controller: needs_review ({reason}, '
                                        'SphereCeti/E8/Part0.lean'))
        self.assertTrue(line.endswith('…)'))
        self.assertLessEqual(len(line), len('- #6 — 10/10 on current head; controller: needs_review ()') + 240)

    def test_render_layout_and_counts(self):
        data, by = self.build()
        now = datetime(2026, 12, 8, 12, tzinfo=timezone.utc)
        merged = [{'number': 31, 'title': 'E8 roots (Layer 6, G2)', 'mergedAt': '2026-12-05T00:00:00Z',
                   'files': [{'path': 'SphereCeti/E8/Roots.lean'}]},
                  {'number': 32, 'title': 'Leech magic (Layer 9)', 'mergedAt': '2026-11-01T00:00:00Z',
                   'files': [{'path': 'SphereCeti/E8/Bundled.lean'}, {'path': 'SphereCeti/Leech/Magic.lean'}]},
                  {'number': 33, 'title': 'Infra', 'mergedAt': '2026-12-06T00:00:00Z', 'files': [{'path': 'scripts/x.py'}]}]
        files = {n: ['SphereCeti/A.lean'] for n in by}
        files[14] = ['README.md']
        text = dash.render(SUGGESTED, merged, files, data, now)
        sections = [line for line in text.splitlines() if line.startswith('## ')]
        # Most important first: the headline, the E8 milestones, progress by layer, who can move what,
        # the pipeline, then recent merges, the collapsed raw counts and the notes.
        self.assertEqual(sections, ['## E8 optimality', '## Progress by layer', '## Who can move what?', '## Pipeline',
                                    '## Merged in the last 7 days'])
        lines = text.splitlines()
        self.assertRegex(lines[2], r'^\*\*\d+ admitted roadmap targets\*\* · ')
        self.assertEqual(lines[4], '2 content PRs merged, 1 this week')
        self.assertEqual(lines[5:7], ['', '## E8 optimality'])  # right after the headline
        self.assertNotIn('E8 track', text)  # the milestones replace it
        self.assertLess(text.index('## Merged in the last 7 days'), text.index('<details><summary>Raw'))
        self.assertLess(text.index('<details><summary>Raw'), text.index('<sub>Review states'))
        self.assertIn('**2 content PRs merged** (1 in the last 7 days) · **13 open:** 1 ready to merge, '
                      '1 10/10 on current head, 1 changes requested, 1 blocked, 1 author replied, 1 revised, '
                      '3 awaiting first review, 1 waiting for CI, 3 waiting on a parent.', text)
        self.assertNotIn('\n\n\n', text)
        self.assertIn('| 6 · E8 and Leech lattices | 1 | 1 changes requested, 1 awaiting first review, '
                      '1 waiting on a parent |', text)
        # The raw admitted-target counts are collapsed in Progress by layer, with the caveat.
        details = text.split('<details><summary>Raw admitted-target counts', 1)[1].split('</details>', 1)[0]
        self.assertIn('| 6 · E8 and Leech lattices | 2 |', details)
        self.assertIn('Layer 11 does', details)
        self.assertNotIn('`sorry` count |', text.split('<details><summary>Raw', 1)[0])

    MERGED = {10: 'Proves `IntegralPresentation.carrierEquiv` (Layer 2)', 11: 'isOptimal everywhere',
              12: 'Uses SphereCeti.Suggested.E8.isOptimal'}
    OPEN = {20: 'Works on E8.rootCard and carrierEquiv', 21: 'Mentions Leech.E8.rootCard and rootCards only'}
    # Three small milestones over ROADMAP: one named in merged PRs (and one target connected), one with
    # a target named only in an open PR, and one with targets no PR names (and one renamed away).
    MILESTONES = ({'name': 'Lattice', 'why': 'The lattice side.',
                   'targets': ('EuclideanLattice.IntegralPresentation.carrierEquiv', 'E8.isOptimal',
                               'EuclideanLattice.already_proved')},
                  {'name': 'Bound', 'why': 'The bound.', 'targets': ('E8.rootCard', 'EuclideanLattice.shortName_ok')},
                  {'name': 'Analysis', 'why': 'The analysis.',
                   'targets': ('Leech.isOptimal', 'Leech.instShells', 'Gone.renamedTarget')})

    def milestones(self, milestones=None, actions=None):
        classified = dash.classify(ROADMAP, self.MERGED, self.OPEN)
        declared = {d['name'] for d in dash.declarations(ROADMAP)}
        return dash.e8_optimality(classified, declared, actions, milestones or self.MILESTONES)

    def test_every_e8_milestone_target_is_declared_in_the_roadmap(self):
        """A renamed target fails here instead of silently leaving its milestone. A target connected to
        its proof stays declared (no longer admitted), so connecting one does not; the dashboard lists it
        apart."""
        declared = {d['name'] for d in dash.declarations((ROOT / 'SphereCetiRoadmap/Suggested.lean').read_text())}
        self.assertEqual([m['name'] for m in dash.E8_MILESTONES],
                         ['E8 packing density', 'Unrestricted Cohn–Elkies bound',
                          'Auxiliary function and its Fourier transform', 'Signs and normalization'])
        names = [name for m in dash.E8_MILESTONES for name in m['targets']]
        self.assertEqual(len(names), len(set(names)))  # each target counts toward one milestone only
        self.assertIn('E8.isOptimal', dash.E8_MILESTONES[-1]['targets'])
        for m in dash.E8_MILESTONES:
            self.assertTrue(m['why'])
            for name in m['targets']:
                with self.subTest(milestone=m['name'], target=name):
                    self.assertIn(name, declared)
                    self.assertFalse(name.startswith('Leech.'))

    def test_e8_milestone_rows_counts_and_lists(self):
        lines = self.milestones(actions={20: ['address generality'], 8: ['resolve conflicts']})
        text = '\n'.join(lines)
        self.assertEqual(lines[0], '## E8 optimality')
        self.assertIn("Layer 11's `spherePackingConstant_eight` is `rw [E8.isOptimal, E8.packing_density]`", text)
        # The same caveat as Progress by layer: named is not proved.
        self.assertIn("Name matching only: a target's name in a PR description means that PR was about the "
                      'target, not necessarily that it proved it.', text)
        self.assertEqual([line for line in lines if line.startswith('| ')], [
            '| Milestone | Progress | Named in merged PRs | Named only in open PRs | No linked PR | Targets | Status |',
            '| 1 · Lattice | `' + '█' * 20 + '` | 2 | 0 | 0 | 2 | named in merged PRs |',
            '| 2 · Bound | `' + '▒' * 10 + '░' * 10 + '` | 0 | 1 | 1 | 2 | in open PRs: #20 — #20: address generality |',
            '| 3 · Analysis | `' + '░' * 20 + '` | 0 | 0 | 2 | 2 | missing: `Leech.isOptimal` and `Leech.instShells` |',
            '| **E8 theorem (Layer 11)** | `' + '█' * 7 + '▒' * 3 + '░' * 10 + '` | **2** | **1** | **3** | **6** | '
            'waits on milestones 2 and 3 |'])
        bars = re.findall(r'`([█▒░]*)`', text)
        self.assertEqual(len(bars), 4)
        self.assertEqual({len(b) for b in bars}, {dash.BAR})  # the same width as the layer bars
        # One collapsed list per milestone, with its rationale, unlinked targets first.
        bound = text.split('<details><summary>2 · Bound — 2 targets (1 with no linked PR)</summary>', 1)[1]
        bound = bound.split('</details>', 1)[0]
        self.assertIn('The bound.', bound)
        self.assertLess(bound.index('**No linked PR found (1)**'), bound.index('**Named only in open PRs (1)**'))
        self.assertIn('- `E8.rootCard` — #20', bound)
        # A mapped target no longer admitted is listed apart: connected, or not found when renamed.
        self.assertIn('**Connected: no `sorry` left in `Suggested.lean` (1)**\n- `EuclideanLattice.already_proved`',
                      text.split('<summary>1 · Lattice', 1)[1].split('</details>', 1)[0])
        self.assertIn('**Not found in `Suggested.lean` (1)**\n- `Gone.renamedTarget`',
                      text.split('<summary>3 · Analysis', 1)[1].split('</details>', 1)[0])
        self.assertNotRegex(text, r'\b(done|proved)\b(?! it)')
        self.assertNotIn('\n\n\n', text)

    def test_e8_milestone_status_phrases(self):
        target = lambda name, label, prs=(): {'name': name, 'label': label, 'prs': list(prs)}
        status = dash.milestone_status
        self.assertEqual(status([target('a', 'merged', [1]), target('b', 'merged', [2])]), 'named in merged PRs')
        # Some named only in open PRs: those PRs, with any author action from "Who can move what?".
        mixed = [target('a', 'merged', [1]), target('b', 'open', [20, 30]), target('c', 'open', [21]),
                 target('d', 'none')]
        self.assertEqual(status(mixed), 'in open PRs: #20, #21, #30')
        actions = {20: ['address generality'], 30: ['blocked on scope (partial review)', 'resolve conflicts'],
                   99: ['fix CI']}
        self.assertEqual(status(mixed, actions), 'in open PRs: #20, #21, #30 — #20: address generality · '
                                                 '#30: blocked on scope (partial review); resolve conflicts')
        # Otherwise a few of the targets with no linked PR.
        self.assertEqual(status([target('a', 'merged', [1]), target('b', 'none')]), 'missing: `b`')
        self.assertEqual(status([target(n, 'none') for n in 'abc']), 'missing: `a`, `b` and `c`')
        self.assertEqual(status([target(n, 'none') for n in 'abcde']), 'missing: `a`, `b`, `c` and 2 more')
        self.assertEqual(status([]), 'no admitted targets left')

    def test_the_e8_theorem_row_waits_for_every_milestone(self):
        final = lambda lines: next(line for line in lines if line.startswith('| **E8 theorem (Layer 11)** |'))
        lattice, bound, _ = self.MILESTONES
        self.assertTrue(final(self.milestones((lattice, bound))).endswith('| waits on milestone 2 |'))
        # Complete only when every milestone is named in merged PRs or has no admitted target left.
        connected = {'name': 'Connected', 'why': 'All connected.', 'targets': ('EuclideanLattice.already_proved',)}
        lines = self.milestones((lattice, connected))
        self.assertIn('| 2 · Connected | | — | — | — | — | no admitted targets left |', lines)
        self.assertEqual(final(lines), '| **E8 theorem (Layer 11)** | `' + '█' * 20 + '` | **2** | **0** | **0** | '
                                       '**2** | named in merged PRs |')
        self.assertEqual(final(self.milestones((connected,))),
                         '| **E8 theorem (Layer 11)** | | — | — | — | — | no admitted targets left |')

    def test_e8_optimality_follows_the_headline_and_shows_author_actions(self):
        data, by = self.build()
        files = {n: ['SphereCeti/A.lean'] for n in by}
        # #2 has changes requested and unblocks others, so "Who can move what?" lists its action.
        text = dash.render(ROADMAP, [], files, data, datetime(2026, 12, 8, 12, tzinfo=timezone.utc),
                           descriptions={2: 'Prepares SphereCeti.Suggested.E8.isOptimal'})
        self.assertIn('- #2 — address generality', text)
        self.assertEqual(text.splitlines()[6], '## E8 optimality')
        self.assertLess(text.index('## E8 optimality'), text.index('## Progress by layer'))
        self.assertIn('| 4 · Signs and normalization | `' + '▒' * 20 + '` | 0 | 1 | 0 | 1 | '
                      'in open PRs: #2 — #2: address generality |', text)
        self.assertIn('| 1 · E8 packing density | | — | — | — | — | no admitted targets left |', text)

    def test_progress_by_layer_table_and_lists(self):
        targets = dash.admitted_targets(ROADMAP)
        self.assertEqual([(t['layer'], t['name']) for t in targets], [
            (2, 'EuclideanLattice.IntegralPresentation.carrierEquiv'), (2, 'EuclideanLattice.shortName_ok'),
            (6, 'E8.rootCard'), (6, 'E8.isOptimal'), (6, 'Leech.isOptimal'), (6, 'Leech.instShells')])
        classified = dash.classify(ROADMAP, self.MERGED, self.OPEN)
        self.assertEqual({t['name']: (t['label'], t['prs']) for t in classified}, {
            'EuclideanLattice.IntegralPresentation.carrierEquiv': ('merged', [10]),  # also open #20: counted once
            'EuclideanLattice.shortName_ok': ('none', []), 'E8.rootCard': ('open', [20]),
            'E8.isOptimal': ('merged', [12]),  # the SphereCeti.Suggested-qualified name
            'Leech.isOptimal': ('none', []),  # the bare `isOptimal` is ambiguous
            'Leech.instShells': ('none', [])})
        lines = dash.progress_by_layer(classified)
        text = '\n'.join(lines)
        self.assertEqual(lines[0], '## Progress by layer')
        self.assertIn("Name matching only: a target's name in a PR description means that PR was about the "
                      'target, not necessarily that it proved it.', text)
        self.assertIn('| Layer | Progress | Named in merged PRs | Named only in open PRs | No linked PR | Targets |', text)
        self.assertIn('| 2 · lattice bridge | `' + '█' * 10 + '░' * 10 + '` | 1 | 0 | 1 | 2 |', text)
        self.assertIn('| 6 · E8 and Leech lattices | `' + '█' * 5 + '▒' * 5 + '░' * 10 + '` | 1 | 1 | 2 | 4 |', text)
        # An empty row says why it is empty: dependency checks, proved upstream, or assembled.
        self.assertIn('| 0 · toolchain migration | _only `#check` lines for the dependencies', text)
        self.assertIn('| 11 · main theorems | _assembled: the main theorems rewrite with', text)
        self.assertIn('complete once those targets are_ | — | — | — | — |', text)
        self.assertIn('| **Total** | `' + '█' * 7 + '▒' * 3 + '░' * 10 + '` | **2** | **1** | **3** | **6** |', text)
        self.assertIn('run `sphereceti intend <declaration>` to see whether anyone has already claimed one', text)
        self.assertNotRegex(text, r'\b(done|proved)\b(?! it)')
        self.assertNotIn('\n\n\n', text)
        # One collapsed list per layer with targets: unlinked first, then open only, then merged.
        self.assertIn('<details><summary>Layer 6 · E8 and Leech lattices — 4 targets (2 with no linked PR)</summary>', text)
        self.assertNotIn('Layer 0 · toolchain migration —', text)
        layer6 = text.split('<summary>Layer 6', 1)[1].split('</details>', 1)[0]
        self.assertLess(layer6.index('**No linked PR found (2)**'), layer6.index('**Named only in open PRs (1)**'))
        self.assertLess(layer6.index('**Named only in open PRs (1)**'), layer6.index('**Named in merged PRs (1)**'))
        self.assertIn('- `E8.rootCard` — #20', layer6)
        self.assertIn('- `Leech.isOptimal`\n', layer6)

    def test_every_bar_has_the_same_width(self):
        widths = {len(dash.bar(m, o, t)) for t in range(0, 40) for m in range(t + 1) for o in range(t - m + 1)}
        self.assertEqual(widths, {20})
        self.assertEqual(dash.bar(18, 2, 21), '█' * 17 + '▒' * 2 + '░')
        self.assertEqual(dash.bar(0, 0, 0), '░' * 20)
        self.assertEqual(dash.bar(5, 0, 5), '█' * 20)

    def test_headline(self):
        classified = dash.classify(ROADMAP, self.MERGED, self.OPEN)
        lines = dash.headline(classified, 57, 5, 'abcdef1234')
        self.assertEqual(lines, ['**6 admitted roadmap targets** · 2 named in merged PRs (33%) · 1 named only in open '
                                 'PRs · 3 with no linked PR found', '',
                                 '57 content PRs merged, 5 this week · counts from main at abcdef1'])
        numbers = [int(n) for n in re.findall(r'(\d+) (?:named|with)', lines[0])]
        self.assertEqual(sum(numbers), 6)  # the three labels add up to the targets
        self.assertEqual(dash.headline([], 0, 0)[0], '**0 admitted roadmap targets** · 0 named in merged PRs · '
                                                    '0 named only in open PRs · 0 with no linked PR found')

    def test_children_beyond_six_are_counted(self):
        children = [{'pr': n, 'also_waiting': [], 'also': []} for n in range(100, 109)]
        lines = dash.child_lines(children)
        self.assertEqual(lines[:6], [f'  - #{n}' for n in range(100, 106)])
        self.assertEqual(lines[6:], ['  - +3 more: #106, #107, #108'])
        self.assertEqual(len(dash.child_lines(children[:6])), 6)

    def test_names_match_qualified_unique_bare_and_never_ambiguously(self):
        targets = dash.admitted_targets(ROADMAP)
        forms = dash.aliases(targets)
        self.assertEqual(forms['IntegralPresentation.carrierEquiv'], 'EuclideanLattice.IntegralPresentation.carrierEquiv')
        self.assertEqual(forms['carrierEquiv'], 'EuclideanLattice.IntegralPresentation.carrierEquiv')
        self.assertEqual(forms['rootCard'], 'E8.rootCard')  # unique and 8 characters
        self.assertEqual(forms['SphereCeti.Suggested.Leech.isOptimal'], 'Leech.isOptimal')
        self.assertNotIn('isOptimal', forms)  # two targets share it
        self.assertEqual(forms['instShells'], 'Leech.instShells')  # unique, 10 characters
        found = dash.named_by({1: 'E8.rootCard_le and E8.rootCards', 2: 'see `E8.rootCard`.',
                               3: 'Leech.E8.rootCard', 4: 'proof of shortName_ok'}, targets)
        self.assertEqual(found.get('E8.rootCard'), [2])
        self.assertEqual(found.get('EuclideanLattice.shortName_ok'), [4])

    def test_one_state_per_pr(self):
        base = {'draft': False, 'mergeable': 'MERGEABLE', 'waiting_on': None, 'readiness': None,
                'review': {'state': 'new'}}
        cases = [({}, 'awaiting first review'), ({'readiness': 'awaiting_ci'}, 'waiting for CI'),
                 ({'readiness': 'not_ready'}, 'failing CI'), ({'waiting_on': 'waiting on parent #2'}, 'waiting on a parent'),
                 ({'review': {'state': 'changes'}, 'readiness': 'not_ready'}, 'changes requested'),
                 ({'review': {'state': 'blocked'}}, 'blocked'), ({'review': {'state': 'partial'}}, 'partial review'),
                 ({'review': {'state': 'approved'}, 'controller': {'state': 'needs_review'}}, '10/10 on current head'),
                 ({'review': {'state': 'approved'}, 'controller': {'state': 'would_merge'}}, 'ready to merge'),
                 ({'mergeable': 'CONFLICTING', 'review': {'state': 'approved'}}, 'conflicting'),
                 ({'draft': True, 'mergeable': 'CONFLICTING'}, 'draft')]
        for updates, expected in cases:
            with self.subTest(expected=expected):
                self.assertEqual(dash.state({**base, **updates}), expected)

    def test_stacked_on_reads_the_title_convention(self):
        self.assertEqual(stacked_on('Leech kernels (Layer 9, L4, stacked on #225, #213, #212)'), [225, 213, 212])
        self.assertEqual(stacked_on('E8 (Layer 9, K2, stacked on #229 and #212)'), [229, 212])
        self.assertEqual(stacked_on('No stack here'), [])

    def test_targets_and_layers(self):
        self.assertEqual(dash.targets_per_layer(SUGGESTED), {0: 0, 6: 2, 9: 1})
        self.assertEqual(dash.layer_of('Prove the E8 root count (Layer 6, G2)'), 6)
        self.assertEqual(dash.layer_of('Prove exact double zeros (Layers 7 and 8)'), 7)
        self.assertIsNone(dash.layer_of('Fix a typo'))
        self.assertIsNone(dash.layer_of('Layer 42 nonsense'))

    def test_workflow_runs_from_main_with_minimal_permissions_and_pinned_actions(self):
        text = (ROOT / '.github/workflows/progress-dashboard.yml').read_text()
        triggers = text.split('\non:\n', 1)[1].split('\npermissions:', 1)[0]
        self.assertEqual(re.findall(r'^  (\w+):', triggers, re.M), ['push', 'schedule', 'workflow_dispatch'])
        self.assertIn('permissions: {}', text)
        self.assertIn('issues: write', text)
        self.assertNotIn('pull_request', text)  # never checks out or runs pull-request code
        for uses in re.findall(r'^\s*(?:- )?uses:\s*(\S+)', text, re.M):
            with self.subTest(uses=uses):
                self.assertRegex(uses, r'@[0-9a-f]{40}$')
        # The sparse checkout has what the sphereceti package needs to run from source.
        for path in ('scripts/progress_dashboard.py', 'tools/project/', 'tools/review/', 'policy/', 'sphereceti.toml'):
            with self.subTest(path=path):
                self.assertIn(path, text)


if __name__ == '__main__': unittest.main()
