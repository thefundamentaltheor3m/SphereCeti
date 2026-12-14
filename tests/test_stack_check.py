# SPDX-License-Identifier: Apache-2.0
"""The stack check: which open PRs appear to carry other open PRs' commits, and its one comment each."""
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
import urllib.error

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import stack_check as sc

REPO = 'thefundamentaltheor3m/SphereCeti'
BOT = {'login': 'github-actions[bot]', 'type': 'Bot'}


def sha(name):
    """A stable fake commit id for a short name."""
    return (name.encode().hex() + '0' * 40)[:40]


def graph(*edges):
    """A beyond-main commit graph from (commit, parents...) tuples, listed children first."""
    return {sha(c): [sha(p) for p in parents] for c, *parents in edges}


def pr(number, head, base='main', head_ref=None, author='alice', repo=REPO, labels=(), comments=(), fresh=True):
    return {'number': number, 'head': sha(head), 'base': base, 'head_ref': head_ref or f'branch-{number}',
            'head_repo': repo, 'author': author, 'draft': False, 'labels': list(labels),
            'comments': list(comments), 'fresh': fresh}


def comment(cid, body, user=BOT):
    return {'id': cid, 'user': dict(user), 'body': body}


class AnalysisTests(unittest.TestCase):
    def test_a_bundle_into_main_is_detected_and_commented_on(self):
        g = graph(('p1', 'q2'), ('q2', 'q1'), ('q1',))
        pulls = [pr(10, 'q2', head_ref='proof/parent'), pr(11, 'p1')]
        findings = sc.analyze(pulls, {}, {}, g, REPO)
        self.assertEqual(set(findings), {11})  # the parent carries nothing of its child
        bundle = findings[11]
        self.assertEqual(bundle['kind'], 'bundle')
        [parent] = bundle['parents']
        self.assertEqual((parent['number'], parent['commits'], parent['evidence']),
                         (10, [sha('q2'), sha('q1')], 'head'))
        actions = sc.plan(pulls, findings, REPO)
        self.assertEqual([(a['op'], a['pr']) for a in actions], [('create', 11)])
        body = actions[0]['body']
        self.assertRegex(body.split('\n')[0], r'^<!-- sphereceti-stack-check:v1 evidence=[0-9a-f]{16} -->$')
        for text in ("this PR's diff appears to include #10's work.",
                     'Review and land #10 first, then merge `main` into this PR; its diff will then show only its own',
                     "Or target #10's branch (`proof/parent`) and name #10 in the description.",
                     '#10 (`proof/parent`', 'all 2 of its commits', f"`{sha('q2')[:7]}`",
                     'cannot always tell which PR depends on which', 'never closes anything'):
            with self.subTest(text=text):
                self.assertIn(text, body)

    def test_the_comment_is_neutral_and_gives_the_landing_order(self):
        g = graph(('p1', 'q1', 'r1'), ('q1',), ('r1',))
        pulls = [pr(10, 'q1', author='alice'), pr(12, 'r1', author='carol', repo='carol/SphereCeti'), pr(11, 'p1')]
        body = sc.render(sc.analyze(pulls, {}, {}, g, REPO)[11], REPO)
        for banned in ('not allowed', 'violat', 'must ', 'will be closed', '@'):
            with self.subTest(banned=banned):
                self.assertNotIn(banned, body)
        self.assertIn("appears to include #10's work and #12's work. Review and land these first, in this order: "
                      "#10 and #12; then merge `main`", body)
        self.assertNotIn('Or target', body)  # one of several parents: no single branch to target
        self.assertIn('#12 (`carol:branch-12`)', body)
        self.assertIn('#10 (`branch-10`, same author)', body)  # a hint, never a reason

    def test_a_fork_parent_is_waited_for_not_targeted(self):
        g = graph(('p1', 'q1'), ('q1',))
        pulls = [pr(10, 'q1', author='bob', repo='bob/SphereCeti'), pr(11, 'p1', author='bob', repo='bob/SphereCeti')]
        body = sc.render(sc.analyze(pulls, {}, {}, g, REPO)[11], REPO)
        self.assertIn('Review and land #10 first', body)
        self.assertNotIn('Or target', body)  # a branch in a fork cannot be a base here
        self.assertIn('same author and fork', body)

    def test_a_big_bundle_lists_what_it_carries_in_a_collapsible_block(self):
        names = ['a', 'b', 'c', 'd', 'e', 'f']
        g = graph(('x1', 'f1'), *[(f'{n}1', f'{m}1') for n, m in zip(names[:0:-1], names[-2::-1])], ('a1',))
        pulls = [pr(50 + i, f'{n}1', head_ref=n) for i, n in enumerate(names)] + [pr(60, 'x1')]
        finding = sc.analyze(pulls, {}, {}, g, REPO)[60]
        self.assertEqual(finding['order'], [50, 51, 52, 53, 54, 55])
        body = sc.render(finding, REPO)
        self.assertIn("appears to include the work of 6 other open PRs. It carries these directly:", body)
        self.assertIn('<details><summary>Through #55, it also carries commits from 5 more: #50, #51, #52, #53 and '
                      '#54</summary>', body)
        self.assertIn('Suggested next step: wait for #55 to land, then merge `main`', body)

    def test_a_single_parent_child_is_quiet_even_when_its_parent_has_ancestors(self):
        # #20 <- #21 <- #22, each targeting its parent's branch; #21 has moved on since #22 branched.
        g = graph(('c1', 'q1'), ('q2', 'q1'), ('q1', 'r1'), ('r1',))
        pulls = [pr(20, 'r1', head_ref='proof/root'),
                 pr(21, 'q2', base='proof/root', head_ref='proof/middle', labels=['stacked']),
                 pr(22, 'c1', base='proof/middle', head_ref='proof/leaf')]
        bases = {'proof/root': sha('r1'), 'proof/middle': sha('q2')}
        findings = sc.analyze(pulls, {}, bases, g, REPO)
        self.assertEqual({n: (f['kind'], f['parent']) for n, f in findings.items()},
                         {21: ('single', 20), 22: ('single', 21)})
        actions = sc.plan(pulls, findings, REPO)
        self.assertEqual(actions, [{'op': 'label', 'pr': 22}])  # no comments; the label only where missing

    def test_a_stack_base_combining_several_open_parents_gets_only_the_label(self):
        g = graph(('p1', 'm'), ('m', 'a1', 'b1'), ('a1',), ('b1',))
        pulls = [pr(30, 'a1'), pr(31, 'b1'), pr(32, 'p1', base='stack/x-base')]
        findings = sc.analyze(pulls, {}, {'stack/x-base': sha('m')}, g, REPO)
        multi = findings[32]
        self.assertEqual(multi['kind'], 'multi')
        self.assertEqual([e['number'] for e in multi['parents'] if e['direct']], [30, 31])
        self.assertEqual(multi['own'], [sha('p1')])  # the base's own merge belongs to the base, not the child
        self.assertEqual(sc.plan(pulls, findings, REPO), [{'op': 'label', 'pr': 32}])
        pulls[2]['labels'] = ['stacked']
        self.assertEqual(sc.plan(pulls, findings, REPO), [])

    def test_a_stack_base_whose_parents_form_a_chain_is_single(self):
        g = graph(('p1', 'b1'), ('b1', 'a1'), ('a1',))
        pulls = [pr(30, 'a1'), pr(31, 'b1'), pr(32, 'p1', base='stack/x-base')]
        findings = sc.analyze(pulls, {}, {'stack/x-base': sha('b1')}, g, REPO)
        self.assertEqual(findings[32]['kind'], 'single')
        self.assertEqual(findings[31]['kind'], 'bundle')  # #31 itself carries #30 into main

    def test_a_stacked_child_that_also_carries_another_pr_is_reported(self):
        g = graph(('c1', 'q1', 's1'), ('q1',), ('s1',))
        pulls = [pr(40, 'q1', head_ref='proof/parent'), pr(41, 's1', head_ref='proof/other'),
                 pr(42, 'c1', base='proof/parent', labels=['stacked'])]
        findings = sc.analyze(pulls, {}, {'proof/parent': sha('q1')}, g, REPO)
        extra = findings[42]
        self.assertEqual((extra['kind'], [e['number'] for e in extra['parents']]), ('extra', [41]))
        body = sc.render(extra, REPO)
        self.assertIn("this PR's diff beyond `proof/parent` appears to include #41's work", body)
        self.assertIn('otherwise drop those commits from this PR', body)

    def test_shared_main_history_is_ignored(self):
        # Both branches merged main (M is on main, so it is not in the beyond-main graph).
        main = sha('M')
        g = {sha('p2'): [sha('p1'), main], sha('p1'): [], sha('q2'): [sha('q1'), main], sha('q1'): []}
        pulls = [pr(10, 'q2'), pr(11, 'p2')]
        self.assertEqual(sc.analyze(pulls, {}, {}, g, REPO), {})

    def test_commits_of_a_closed_pr_are_not_attributed_to_an_open_one(self):
        # #5 was squash-merged; #10 and #11 both still carry its original commit z1.
        g = graph(('p1', 'z1'), ('q1', 'z1'), ('z1',))
        pulls = [pr(10, 'q1'), pr(11, 'p1')]
        findings = sc.analyze(pulls, {5: sha('z1')}, {}, g, REPO)
        self.assertEqual(findings, {})
        found = sc.analyze(pulls, {}, {}, g, REPO)
        self.assertEqual(set(found), {11})  # without #5, z1 is #10's (the older PR)

    def test_a_parent_that_moved_on_is_matched_to_the_older_pr(self):
        g = graph(('q3', 'q2'), ('p1', 'q2'), ('q2', 'q1'), ('q1',))
        pulls = [pr(40, 'q3'), pr(41, 'p1')]
        findings = sc.analyze(pulls, {}, {}, g, REPO)
        self.assertEqual(set(findings), {41})
        [parent] = findings[41]['parents']
        self.assertEqual((parent['evidence'], len(parent['commits']), parent['total']), ('partial', 2, 3))
        body = sc.render(findings[41], REPO)
        self.assertIn('2 of its 3 commits', body)
        self.assertIn('attributed to the older PR', body)

    def test_a_parent_whose_change_landed_in_content_does_not_count(self):
        g = graph(('p1', 'q1'), ('q1',))
        pulls = [pr(10, 'q1'), pr(11, 'p1')]
        landed = lambda head, commits: commits == [sha('q1')]
        self.assertEqual(sc.analyze(pulls, {}, {}, g, REPO, landed=landed), {})

    def test_parents_are_ordered_for_landing(self):
        g = graph(('x1', 'b1'), ('b1', 'a1'), ('a1',))
        pulls = [pr(50, 'a1', head_ref='a'), pr(51, 'b1', head_ref='b'), pr(52, 'x1')]
        finding = sc.analyze(pulls, {}, {}, g, REPO)[52]
        self.assertEqual([(e['number'], e['direct']) for e in finding['parents']], [(50, False), (51, True)])
        self.assertEqual(finding['order'], [50, 51])
        self.assertIn('Review and land these first, in this order: #50 and #51; then merge `main`',
                      sc.render(finding, REPO))
        self.assertEqual(sc.landing_order([7, 3, 5], {3: {5: []}}), [5, 3, 7])  # #3 carries #5, so #5 first


class CommentLifecycleTests(unittest.TestCase):
    def setUp(self):
        g = graph(('p1', 'q1'), ('q1',))
        self.pulls = [pr(10, 'q1'), pr(11, 'p1')]
        self.findings = sc.analyze(self.pulls, {}, {}, g, REPO)
        self.body = sc.render(self.findings[11], REPO)
        self.evidence = sc.digest(self.findings[11])

    def plan(self, comments, findings=None, noted=False):
        self.pulls[1]['comments'] = comments
        self.pulls[1]['noted'] = noted
        return sc.plan(self.pulls, self.findings if findings is None else findings, REPO)

    def test_unchanged_evidence_writes_nothing_even_if_the_wording_changed(self):
        self.assertEqual(self.plan([comment(7, self.body)]), [])
        reworded = f'{sc.MARKER} evidence={self.evidence} -->\nan older wording of the same finding'
        self.assertEqual(self.plan([comment(7, reworded)]), [])

    def test_a_sweep_after_applying_its_own_writes_writes_nothing(self):
        state = {11: []}
        for _ in range(2):
            actions = self.plan(state[11])
            for action in actions:
                if action['op'] == 'create':
                    state[11].append(comment(100 + len(state[11]), action['body']))
                elif action['op'] == 'update':
                    state[11] = [dict(c, body=action['body']) if c['id'] == action['id'] else c for c in state[11]]
        self.assertEqual(len(state[11]), 1)
        self.assertEqual(self.plan(state[11]), [])
        self.assertEqual(self.plan(state[11], findings={}), [{'op': 'update', 'pr': 11, 'id': 100,
                                                              'body': sc.RESOLVED}])
        self.assertEqual(self.plan([comment(100, sc.RESOLVED)], findings={}), [])

    def test_changed_evidence_updates_the_comment_in_place(self):
        for old in (f'{sc.MARKER} evidence=0123456789abcdef -->\nold', f'{sc.MARKER} -->\nno digest at all'):
            with self.subTest(old=old):
                self.assertEqual(self.plan([comment(7, old)]), [{'op': 'update', 'pr': 11, 'id': 7, 'body': self.body}])

    def test_the_comment_resolves_when_the_overlap_goes_away_and_comes_back(self):
        self.assertEqual(self.plan([comment(7, self.body)], findings={}),
                         [{'op': 'update', 'pr': 11, 'id': 7, 'body': sc.RESOLVED}])
        self.assertEqual(self.plan([comment(7, sc.RESOLVED)]), [{'op': 'update', 'pr': 11, 'id': 7, 'body': self.body}])

    def test_no_new_comment_where_a_maintainer_already_raised_stacking(self):
        self.assertEqual(self.plan([], noted=True), [])
        stale = f'{sc.MARKER} evidence=0123456789abcdef -->\nold'
        self.assertEqual(self.plan([comment(7, stale)], noted=True),  # an existing comment is still kept current
                         [{'op': 'update', 'pr': 11, 'id': 7, 'body': self.body}])
        self.pulls[1]['comments'] = []
        self.assertIn('#11 (main): #10 [quiet: a maintainer already raised stacking]',
                      sc.report(self.pulls, self.findings, [], 'f' * 40))

    def test_duplicates_are_deleted_and_markers_by_others_ignored(self):
        human = comment(5, self.body, user={'login': 'mallory', 'type': 'User'})
        self.assertEqual(self.plan([human]), [{'op': 'create', 'pr': 11, 'body': self.body}])
        self.assertEqual(self.plan([comment(9, self.body), comment(8, self.body), human]),
                         [{'op': 'delete', 'pr': 11, 'id': 9}])

    def test_a_pull_ref_behind_the_api_head_is_left_alone(self):
        self.pulls[1]['fresh'] = False
        self.assertEqual(self.plan([]), [])

    def test_writes_are_bounded_and_failures_reported(self):
        class API:
            def __init__(self):
                self.calls = []

            def write(self, method, path, payload=None):
                self.calls.append((method, path))
                if path.endswith('/labels'):
                    raise urllib.error.HTTPError(path, 403, 'forbidden', {}, io.BytesIO())
        api = API()
        actions = [{'op': 'create', 'pr': 1, 'body': 'x'}, {'op': 'label', 'pr': 2},
                   {'op': 'update', 'pr': 3, 'id': 4, 'body': 'y'}, {'op': 'delete', 'pr': 5, 'id': 6}]
        done, failed, deferred = sc.execute(api, actions, limit=3)
        self.assertEqual(api.calls, [('POST', '/issues/1/comments'), ('POST', '/issues/2/labels'),
                                     ('PATCH', '/issues/comments/4')])
        self.assertEqual((len(done), [(a['pr'], code) for a, code in failed], deferred), (2, [(2, 403)], actions[3:]))


class ReadTests(unittest.TestCase):
    def node(self, number, comments, total=None):
        return {'number': number, 'isDraft': False, 'baseRefName': 'main', 'headRefName': 'b', 'headRefOid': sha('h'),
                'headRepository': {'nameWithOwner': REPO}, 'author': {'__typename': 'User', 'login': 'alice'},
                'labels': {'nodes': [{'name': 'stacked'}]},
                'comments': {'totalCount': len(comments) if total is None else total, 'nodes': comments}}

    def test_open_prs_are_read_in_pages_with_only_marker_comments_kept(self):
        bot = {'fullDatabaseId': '7566201704', 'authorAssociation': 'NONE',
               'author': {'__typename': 'Bot', 'login': 'github-actions'}, 'body': sc.MARKER + ' -->\nx'}
        other = {'fullDatabaseId': '1', 'authorAssociation': 'NONE', 'author': {'__typename': 'User', 'login': 'bob'},
                 'body': 'hello'}
        pages = [{'data': {'repository': {'pullRequests': {'pageInfo': {'hasNextPage': True, 'endCursor': 'c1'},
                                                           'nodes': [self.node(1, [bot, other])]}}}},
                 {'data': {'repository': {'pullRequests': {'pageInfo': {'hasNextPage': False, 'endCursor': None},
                                                           'nodes': [self.node(2, [], total=150)]}}}}]
        rest = [[{'id': n, 'user': {'login': 'github-actions[bot]', 'type': 'Bot'}, 'author_association': 'NONE',
                  'body': sc.MARKER if n == 3 else 'no'} for n in range(99)]
                + [{'id': 99, 'user': {'login': 'maint', 'type': 'User'}, 'author_association': 'MEMBER',
                    'body': 'This stacks on #1; please retarget.'}], []]
        calls = []

        def call(method, url, payload=None):
            calls.append((method, url, (payload or {}).get('variables', {}).get('after')))
            return pages.pop(0) if url.endswith('/graphql') else rest.pop(0)
        api = sc.GitHub(REPO, 'token')
        api.call = call
        pulls = api.open_pulls()
        self.assertEqual(pulls[0]['comments'], [{'id': 7566201704, 'user': BOT, 'body': sc.MARKER + ' -->\nx'}])
        self.assertEqual((pulls[0]['labels'], pulls[0]['noted']), (['stacked'], False))
        self.assertEqual([c['id'] for c in pulls[1]['comments']], [3])  # a long thread is read over REST
        self.assertTrue(pulls[1]['noted'])
        self.assertEqual([c[2] for c in calls if c[1].endswith('/graphql')], [None, 'c1'])
        self.assertEqual(api.reads, 4)
        api.max_reads = 4
        with self.assertRaises(sc.Budget):
            api.read('GET', 'x')

    def test_only_a_maintainers_own_stacking_note_counts(self):
        def note(login='maint', association='COLLABORATOR', kind='User', body='This PR is stacked on #188.'):
            return {'user': {'login': login, 'type': kind}, 'association': association, 'body': body}
        self.assertTrue(sc.noted(note(), 'alice'))
        for other in (note(login='alice'), note(association='CONTRIBUTOR'), note(kind='Bot'),
                      note(body='Thanks, the proof looks right.'),
                      note(body='<!--sphereceti-review:v1 x--> scope: stacked PRs are out of scope here')):
            with self.subTest(other=other):
                self.assertFalse(sc.noted(other, 'alice'))


class Origin:
    """A local repository standing in for GitHub: branches plus refs/pull/N/head."""
    ENV = {**os.environ, 'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_CONFIG_NOSYSTEM': '1',
           'GIT_AUTHOR_NAME': 'T', 'GIT_AUTHOR_EMAIL': 't@example.com', 'GIT_COMMITTER_NAME': 'T',
           'GIT_COMMITTER_EMAIL': 't@example.com'}

    def __init__(self, path):
        self.path, self.tick = path, 0
        self.git('init', '-q', '-b', 'main')
        self.git('config', 'uploadpack.allowFilter', 'true')
        (path / 'README.md').write_text('roadmap\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'start')

    def git(self, *args):
        date = f'{1700000000 + self.tick} +0000'  # distinct, increasing commit dates
        return subprocess.run(['git', '-C', str(self.path), *args], check=True, capture_output=True, text=True,
                              env={**self.ENV, 'GIT_AUTHOR_DATE': date, 'GIT_COMMITTER_DATE': date}).stdout.strip()

    def commit(self, branch, files, message, start=None):
        self.tick += 60
        if start is not None:
            self.git('checkout', '-q', '-B', branch, start)
        else:
            self.git('checkout', '-q', branch)
        for name, text in files.items():
            if text is None:
                (self.path / name).unlink()
            else:
                (self.path / name).write_text(text)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', message)
        return self.git('rev-parse', 'HEAD')

    def merge(self, branch, other, *options):
        self.tick += 60
        self.git('checkout', '-q', branch)
        self.git('merge', '-q', '--no-ff', *options, '-m', f'Merge {other} into {branch}', other)
        return self.git('rev-parse', 'HEAD')

    def squash(self, branch):
        """Squash-merge `branch` into main as GitHub does: one new commit, the branch history left behind."""
        self.tick += 60
        self.git('checkout', '-q', 'main')
        self.git('merge', '-q', '--squash', branch)
        self.git('commit', '-q', '-m', f'{branch} (#squash)')
        return self.git('rev-parse', 'HEAD')

    def pull(self, number, branch):
        self.git('update-ref', f'refs/pull/{number}/head', self.git('rev-parse', branch))

    def pr(self, number, branch, base='main', **kw):
        self.pull(number, branch)
        return {**pr(number, 'x', base=base, head_ref=branch, **kw), 'head': self.git('rev-parse', branch)}


@unittest.skipUnless(subprocess.run(['git', '--version'], capture_output=True).returncode == 0, 'needs git')
class GitTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / 'origin').mkdir()
        self.origin = Origin(self.root / 'origin')
        o = self.origin
        o.commit('proof/parent', {'Parent.lean': 'theorem p : True := trivial\n'}, 'parent 1', start='main')
        o.commit('proof/parent', {'Parent.lean': 'theorem p : True := by trivial\n'}, 'parent 2')
        o.commit('proof/bundle', {'Bundle.lean': 'theorem b : True := trivial\n'}, 'bundle', start='proof/parent')
        o.commit('proof/child', {'Child.lean': 'theorem c : True := trivial\n'}, 'child', start='proof/parent')
        o.commit('main', {'Main.lean': 'theorem m : True := trivial\n'}, 'main moves on')
        o.commit('proof/other', {'Other.lean': 'theorem o : True := trivial\n'}, 'other', start='main~1')
        o.merge('proof/other', 'main')
        o.merge('proof/bundle', 'main')  # both now share main's new commit, which must not link them

    def tearDown(self):
        self.tmp.cleanup()

    def inspect(self, pulls):
        store = sc.Store(str(self.root / f'store-{len(list(self.root.iterdir()))}.git'))
        store.fetch((self.root / 'origin').as_uri())
        return sc.inspect(pulls, store, REPO)

    def pulls(self, parent_open=True):
        o = self.origin
        pulls = [o.pr(2, 'proof/bundle'), o.pr(3, 'proof/child', base='proof/parent', labels=['stacked']),
                 o.pr(4, 'proof/other')]
        if parent_open:
            pulls.insert(0, o.pr(1, 'proof/parent'))
        else:
            o.pull(1, 'proof/parent')  # GitHub keeps a closed PR's pull ref
        return pulls

    def test_bundle_flagged_child_quiet_and_shared_main_history_ignored(self):
        main, analysed, findings = self.inspect(self.pulls())
        self.assertEqual({n: f['kind'] for n, f in findings.items()}, {2: 'bundle', 3: 'single'})
        self.assertEqual([e['number'] for e in findings[2]['parents']], [1])
        self.assertEqual(findings[2]['files'], {'total': 2, 'own': 1, 'carried': 1, 'same': 0, 'other': {},
                                                'own_files': ['Bundle.lean']})
        body = sc.render(findings[2], REPO)
        self.assertIn("this PR's diff appears to include #1's work (`Parent.lean`). Review and land #1 first", body)
        self.assertIn('Against `main`, this PR changes 2 files:\n- 1 touched by its own commits;\n- 1 touched only '
                      'by the commits it appears to carry from #1.', body)
        self.assertEqual([a['op'] for a in sc.plan(analysed, findings, REPO)], ['create'])

    def test_every_file_of_the_diff_is_accounted_for(self):
        o = self.origin
        o.commit('proof/old', {'Old.lean': 'theorem o1 : True := trivial\n'}, 'old 1', start='main')
        o.merge('proof/bundle', 'proof/old')
        o.squash('proof/old')  # #5 lands, and main then changes its file again
        o.commit('main', {'Old.lean': 'theorem o2 : True := trivial\n'}, 'later edit')
        o.pull(5, 'proof/old')
        _, _, findings = self.inspect(self.pulls())
        files = findings[2]['files']
        self.assertEqual(files['other'], {'closed #5': ['Old.lean']})
        self.assertEqual(files['own'] + files['carried'] + files['same'] + sum(map(len, files['other'].values())),
                         files['total'])
        self.assertIn('- 1 from commits of closed #5 rather than an open PR, in a version that differs from `main`\'s: '
                      '`Old.lean`.', sc.render(findings[2], REPO))

    def test_a_squash_merged_parent_clears_the_warning(self):
        pulls = self.pulls()
        _, analysed, findings = self.inspect(pulls)
        body = sc.render(findings[2], REPO)
        self.origin.squash('proof/parent')
        pulls = [{**p, 'comments': [comment(70, body)] if p['number'] == 2 else []}
                 for p in self.pulls(parent_open=False)]
        _, analysed, findings = self.inspect(pulls)
        self.assertNotIn(2, findings)  # the parent's original commits are still in #2's history
        self.assertEqual(sc.plan(analysed, findings, REPO), [{'op': 'update', 'pr': 2, 'id': 70, 'body': sc.RESOLVED}])

    def test_a_parent_whose_change_is_on_main_clears_even_while_its_pr_is_open(self):
        self.origin.squash('proof/parent')
        _, _, findings = self.inspect(self.pulls())
        self.assertNotIn(2, findings)
        # Still so after main changes the parent's file again: the squash commit is in main's history.
        self.origin.commit('main', {'Parent.lean': 'theorem p : True := by exact trivial\n'}, 'later edit')
        _, _, findings = self.inspect(self.pulls())
        self.assertNotIn(2, findings)

    def test_a_merged_main_hides_a_parent_whose_early_version_was_superseded(self):
        o = self.origin
        o.commit('proof/parent', {'Parent.lean': 'theorem p : True := by simp\n'}, 'parent 3')
        o.squash('proof/parent')  # main has the parent's final version, not the one #2 carries
        _, _, findings = self.inspect(self.pulls())
        self.assertIn(2, findings)  # #2's diff against main still contains the old version
        o.merge('proof/bundle', 'main', '-X', 'theirs')  # the conflict resolved to main's version
        _, _, findings = self.inspect(self.pulls())
        self.assertNotIn(2, findings)  # once main is merged in, its diff holds only its own work

    def test_different_content_on_main_does_not_clear(self):
        self.origin.commit('main', {'Parent.lean': 'theorem p : 1 = 1 := rfl\n'}, 'unrelated version')
        _, _, findings = self.inspect(self.pulls())
        self.assertEqual(findings[2]['kind'], 'bundle')


class WorkflowTests(unittest.TestCase):
    def test_workflow_runs_from_main_with_minimal_permissions_and_pinned_actions(self):
        text = (ROOT / '.github/workflows/stack-check.yml').read_text()
        code = '\n'.join(line for line in text.splitlines() if not line.lstrip().startswith('#'))
        triggers = code.split('\non:\n', 1)[1].split('\npermissions:', 1)[0]
        self.assertEqual(re.findall(r'^  (\w+):', triggers, re.M), ['workflow_run', 'schedule', 'workflow_dispatch'])
        self.assertIn('workflows: [CI]', triggers)
        self.assertNotIn('pull_request', code)  # neither pull_request nor pull_request_target
        self.assertIn('\npermissions: {}\n', code)
        self.assertEqual(code.count('permissions:'), 2)
        job = re.search(r'\n    permissions:\n((?:      .*\n)+)', code)[1]
        self.assertEqual(sorted(re.sub(r'\s+#.*', '', line).strip() for line in job.splitlines()),
                         ['contents: read', 'pull-requests: write'])
        for forbidden in ('ref: ${{', 'secrets.', 'github.event.'):
            with self.subTest(forbidden=forbidden):
                self.assertNotIn(forbidden, code)
        for required in ('persist-credentials: false', 'sparse-checkout: scripts/stack_check.py',
                         'GITHUB_TOKEN: ${{ github.token }}', 'run: python3 -I scripts/stack_check.py --apply',
                         'group: stack-check', 'cancel-in-progress: false'):
            with self.subTest(required=required):
                self.assertIn(required, code)
        uses = re.findall(r'^\s*(?:- )?uses:\s*(\S+)', code, re.M)
        for action in uses:
            with self.subTest(uses=action):
                self.assertRegex(action, r'@[0-9a-f]{40}$')
        sweep = (ROOT / '.github/workflows/trusted-sweep.yml').read_text()
        self.assertEqual(set(re.findall(r'actions/checkout@\S+', code)),
                         set(re.findall(r'actions/checkout@\S+', sweep)))


if __name__ == '__main__':
    unittest.main()
