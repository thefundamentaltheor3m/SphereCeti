# SPDX-License-Identifier: Apache-2.0
"""Fork PRs: the base repository holds the head only under refs/pull/N/head.

The merge controller's checkout of main (actions/checkout with fetch-depth 0) fetches branches,
never refs/pull/*, and passes itself as the explicit source store, which is only read. Every fork
PR was therefore refused with `git rev-parse failed: fatal: Needed a single revision` (run
48321442427 for #193 from bkhtmm/SphereCeti; run 46571696870 for #117 from codrut3/SphereCeti).

Here a local bare repository stands in for GitHub's base repository: main is its only branch and
the fork's head is only its refs/pull/1/head. The source cache reaches it through
`url.<path>.insteadOf`, so the production URL and fetch run unchanged.
"""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools/project'))
from sphereceti.auto_approval import auto_approval
from sphereceti.config import parse_policy
from sphereceti.gate import GateError
from sphereceti.local_review import ReviewError, pull_source
from sphereceti.merge_controller import Backend, reconcile
from sphereceti.merge_observation import Reader
from sphereceti.review_post import GitHub
from review_fixture import commit, git, init
from test_auto_approval import REVIEWER, Harness
from test_merge_controller import FakeWriter, reviews_for
from test_review_records import REPO, comment

FORK = 'contributor/SphereCeti'
URL = f'https://github.com/{REPO}'
MERGE = '3' * 40


class ForkPR:
    """Approved main T and a fork head H that GitHub's base repository has only as refs/pull/1/head."""

    def __init__(self, root, *, older=False):
        h = self.h = Harness(root, policy_paths=('SphereCeti/E8',), merging=True,
                             approving_reviewers=(f'user:{REVIEWER}',))
        self.older = None
        if older:
            # A first version of the proof, reviewed and then force-pushed away on the fork.
            git(h.repo, 'checkout', '-q', '--detach', h.tooling)
            (h.repo / 'SphereCeti/E8/Lattice.lean').write_text('module\n\n-- first attempt\n')
            self.older = commit(h.repo)
            git(h.repo, 'checkout', '-q', 'proof/e8')
        self.github = root / 'github.git'
        git(root, 'init', '-q', '--bare', str(self.github))
        git(h.repo, 'push', '-q', str(self.github), f'{h.tooling}:refs/heads/main', f'{h.head}:refs/pull/1/head')
        # The controller's checkout: every branch of the base repository, no refs/pull/*.
        self.checkout = root / 'checkout'
        init(self.checkout)
        git(self.checkout, 'fetch', '-q', '--no-tags', str(self.github), '+refs/heads/*:refs/remotes/origin/*')
        git(self.checkout, 'checkout', '-q', '--detach', h.tooling)
        self.checkout_refs = self.refs(self.checkout)
        self.cache = root / 'cache'
        self.store = self.cache / 'SphereCeti.git'
        git(root, 'init', '-q', '--bare', str(self.store))
        git(self.store, 'config', f'url.{self.github}.insteadOf', URL)
        # GitHub's fork shapes: the head repository is the fork, a fork's pull_request_target run has
        # no PR association, and the trusted build attests the event's PR and base (#84).
        h.pr['head']['repo'] = {'full_name': FORK}
        h.run['head_repository'] = {'full_name': FORK}
        h.run['pull_requests'] = []
        build = next(s for s in h.statuses if s['context'] == 'trusted-build')
        build['description'] += f'; pr 1; base {h.tooling}'
        self.reviews = reviews_for(h.head, (REVIEWER, 'APPROVED', None, 'User', 'COLLABORATOR'))
        self.prepared_with = []

    @staticmethod
    def refs(repo):
        return git(repo, 'for-each-ref', '--format=%(objectname) %(refname)')

    @staticmethod
    def has(repo, sha):
        try:
            git(repo, 'cat-file', '-e', f'{sha}^{{commit}}')
        except subprocess.CalledProcessError:
            return False
        return True

    def respond(self, endpoint, **kwargs):
        if endpoint == f'repos/{REPO}/pulls/1/reviews?per_page=100':
            return [deepcopy(self.reviews)]
        return self.h.respond(endpoint, **kwargs)

    def prepared(self, args, *rest):
        self.prepared_with.append(args)
        return self.h.prepared(args, *rest)

    def args(self):
        return SimpleNamespace(pr=1, assume_proof_paths=None, cache_dir=self.cache, source_repo=self.checkout,
                               dependencies_dir=None)

    def decide(self):
        with patch.object(GitHub, 'call', side_effect=self.respond), \
                patch('sphereceti.merge_observation.prepare', side_effect=self.prepared):
            return auto_approval(self.args(), self.h.project, client=Reader(REPO))

    def control(self):
        h = self.h
        def merged(payload):
            h.pr.update(merged=True, state='closed', merge_commit_sha=MERGE)
            return {'merged': True, 'sha': MERGE}
        writer = FakeWriter(on_put=merged)
        backend = Backend(self.args(), h.project, writer)
        policy = parse_policy(git(h.repo, 'show', f'{h.tooling}:policy/automation.toml') + '\n')
        ready = {'ready': True, 'merging_requested': True, 'executor_verified': True, 'tooling': h.tooling,
                 'protection': {'tested_tree_enforced': True}}
        backend.activation = SimpleNamespace(policy=policy, inspect=lambda **kw: dict(ready), refresh=lambda: None)
        with patch.object(GitHub, 'call', side_effect=self.respond), \
                patch('sphereceti.merge_observation.prepare', side_effect=self.prepared):
            return reconcile(backend, lambda: [1], applying=True), writer


class ForkHeadTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def fork(self, **kwargs):
        return ForkPR(Path(self.tmp.name), **kwargs)

    def test_the_controller_merges_a_fork_pr_through_its_pull_ref(self):
        f = self.fork()
        self.assertFalse(f.has(f.checkout, f.h.head))
        result, writer = f.control()
        self.assertEqual(result['results'][0], {'pr': 1, 'head': f.h.head, 'state': 'merged', 'merge_commit': MERGE})
        self.assertEqual(writer.requests, [(f'repos/{REPO}/pulls/1/merge', {'sha': f.h.head, 'merge_method': 'squash'})])
        # The cache fetched the head through refs/pull/1/head; the explicit checkout was only read.
        self.assertEqual(git(f.store, 'rev-parse', 'refs/pull/1/head'), f.h.head)
        self.assertEqual(f.refs(f.checkout), f.checkout_refs)
        self.assertFalse(f.has(f.checkout, f.h.head))
        # The cache served the review context; pinned dependencies still come from the checkout's packages.
        self.assertEqual({(a.source_repo, a.dependencies_dir) for a in f.prepared_with},
                         {(f.store, f.checkout / '.lake' / 'packages')})

    def test_an_older_head_outside_the_pull_ref_fails_closed_with_its_reason(self):
        f = self.fork(older=True)
        h = f.h
        # The only complete authorized record is for the force-pushed first version.
        h.comments = [comment({**h.context, 'head': f.older}, actor=REVIEWER)[0]]
        report = f.decide()
        self.assertFalse(report['would_approve'])
        review = next(r for r in report['requirements'] if r['id'] == 'official_review')
        self.assertEqual(review['status'], 'fail')
        [attempt] = review['evidence']['carry_attempts']
        self.assertEqual((attempt['carried'], attempt['from'], attempt['to']), (False, f.older, h.head))
        self.assertEqual(attempt['reason'], f'the reviewed head {f.older[:12]} is not reachable from the current head '
                                            f'{h.head[:12]} (refs/pull/1/head no longer contains it, e.g. after a '
                                            'force-push); its review cannot carry over')
        self.assertIsNone(review['evidence']['carried_from'])
        self.assertFalse(f.has(f.store, f.older))
        result, writer = f.control()
        self.assertEqual(result['results'][0]['state'], 'needs_review')
        self.assertEqual(writer.requests, [])

    def test_a_pull_ref_that_names_another_commit_is_refused(self):
        f = self.fork(older=True)
        h = f.h
        git(h.repo, 'push', '-qf', str(f.github), f'{f.older}:refs/pull/1/head')
        refs = {'tooling': h.tooling, 'head': h.head, 'base': h.tooling}
        with self.assertRaisesRegex(ReviewError, f'refs/pull/1/head is {f.older[:12]}, not the PR head '
                                                 f'{h.head[:12]} that GitHub reported'):
            pull_source(f.checkout, f.store, URL, 1, refs)
        git(f.github, 'update-ref', '-d', 'refs/pull/1/head')
        with self.assertRaisesRegex(ReviewError, 'could not fetch refs/pull/1/head'):
            pull_source(f.checkout, f.store, URL, 1, refs)
        self.assertFalse(f.has(f.store, h.head))
        # A store that has the head is used as it is, and one missing approved main is still an error.
        self.assertEqual(pull_source(h.repo, f.store, URL, 1, refs), h.repo)
        with self.assertRaises(GateError):
            pull_source(f.checkout, f.store, URL, 1, {**refs, 'tooling': f.older})


if __name__ == '__main__':
    unittest.main()
