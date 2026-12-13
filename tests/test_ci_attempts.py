# SPDX-License-Identifier: Apache-2.0
"""Only the newest run of each (workflow, job) on a head decides its CI, as `gh pr checks` shows it."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools' / 'project'))
from sphereceti.worker_cli import ci_summary, newest_attempts


def run(name, conclusion, job, *, workflow='CI', status='COMPLETED', started='2026-12-05T19:39:15Z'):
    return {'__typename': 'CheckRun', 'workflowName': workflow, 'name': name, 'status': status,
            'conclusion': conclusion, 'startedAt': started,
            'detailsUrl': f'https://github.com/o/r/actions/runs/{job // 1000}/job/{job}'}


# #209 at e55512b (2026-12-08): CI ran twice on the head; the first run was cancelled.
FIRST = [run('build', 'CANCELLED', 145801439958), run('python-package', 'CANCELLED', 145801439718),
         run('progress-sources', 'CANCELLED', 145801441025, workflow='Progress sources')]
RERUN = [run('build', 'SUCCESS', 147547729507, started='2026-12-08T14:51:12Z'),
         run('python-package', 'SUCCESS', 147547728951, started='2026-12-08T14:51:11Z'),
         run('progress-sources', 'SUCCESS', 147547725860, workflow='Progress sources', started='2026-12-08T14:51:11Z')]
SKIPPED = [run('deploy-pages', 'SKIPPED', 145804370164, workflow='Documentation and cache'),
           run('publish-cache', 'SKIPPED', 145804371130, workflow='Documentation and cache')]


class NewestAttemptTest(unittest.TestCase):
    def test_a_cancelled_run_superseded_by_a_successful_rerun_passes(self):
        self.assertEqual(ci_summary(FIRST + SKIPPED), 'failed')  # what #209 read before
        self.assertEqual(ci_summary(FIRST + RERUN + SKIPPED), 'passed')
        self.assertEqual(ci_summary(RERUN + FIRST + SKIPPED), 'passed')  # rollup order does not matter

    def test_a_newer_run_in_progress_is_pending(self):
        queued = run('build', None, 147547729507, status='QUEUED', started=None)
        self.assertEqual(ci_summary(FIRST[:1] + [queued]), 'pending')
        in_progress = run('build', None, 147547729507, status='IN_PROGRESS', started='2026-12-08T14:51:12Z')
        self.assertEqual(ci_summary(FIRST[:1] + [in_progress]), 'pending')
        # Without job IDs, an unstarted run still counts as the newer one.
        bare = [{**FIRST[0], 'detailsUrl': ''}, {**queued, 'detailsUrl': '', 'startedAt': '0001-01-01T00:00:00Z'}]
        self.assertEqual(ci_summary(bare), 'pending')

    def test_an_older_run_finishing_after_its_replacement_started_stays_pending(self):
        # The first run's job (older job ID, earlier start) completes at 15:10, after the
        # replacement started at 14:51 and while it still runs: the replacement decides, so the
        # head waits for CI. Completion time never chooses the newest attempt.
        older = {**run('build', 'SUCCESS', 145801439958, started='2026-12-08T14:50:00Z'),
                 'completedAt': '2026-12-08T15:10:00Z'}
        newer = {**run('build', None, 147547729507, status='IN_PROGRESS', started='2026-12-08T14:51:12Z'),
                 'completedAt': None}
        self.assertEqual(ci_summary([older, newer]), 'pending')
        self.assertEqual(ci_summary([newer, older]), 'pending')
        self.assertEqual(newest_attempts([older, newer]), [newer])
        # Without job IDs, the start time decides, still never the completion time.
        bare = [{**older, 'detailsUrl': ''}, {**newer, 'detailsUrl': ''}]
        self.assertEqual(ci_summary(bare), 'pending')
        # Once the replacement finishes, its result is the head's.
        done = {**newer, 'status': 'COMPLETED', 'conclusion': 'FAILURE', 'completedAt': '2026-12-08T15:20:00Z'}
        self.assertEqual(ci_summary([older, done]), 'failed')

    def test_a_newer_failure_stays_failed_and_a_lone_cancellation_too(self):
        failing = run('build', 'FAILURE', 147547729507, started='2026-12-08T14:51:12Z')
        self.assertEqual(ci_summary(FIRST[:1] + [failing]), 'failed')
        self.assertEqual(ci_summary([run('build', 'SUCCESS', 1), failing]), 'failed')  # an older success does not help
        self.assertEqual(ci_summary(FIRST[:1]), 'failed')
        # A cancellation newer than a success is the newest attempt: failed, as today.
        self.assertEqual(ci_summary([run('build', 'SUCCESS', 1), run('build', 'CANCELLED', 2)]), 'failed')

    def test_different_jobs_are_never_merged(self):
        checks = [run('build', 'CANCELLED', 1), run('python-package', 'SUCCESS', 2),
                  run('build', 'CANCELLED', 3, workflow='Other workflow')]
        self.assertEqual(len(newest_attempts(checks)), 3)
        self.assertEqual(ci_summary(checks), 'failed')
        unnamed = [{'__typename': 'CheckRun', 'status': 'COMPLETED', 'conclusion': 'CANCELLED'},
                   {'__typename': 'CheckRun', 'status': 'COMPLETED', 'conclusion': 'SUCCESS'}]
        self.assertEqual(newest_attempts(unnamed), unnamed)  # no name: never treated as one job
        self.assertEqual(ci_summary(unnamed), 'failed')
        status = {'__typename': 'StatusContext', 'context': 'trusted-build', 'state': 'SUCCESS'}
        self.assertIn(status, newest_attempts([status] + FIRST))

    def test_jobs_are_grouped_by_workflow_and_job_never_by_display_name_alone(self):
        # Two workflows publish a job named `build` on the same head: the newer green one from one
        # workflow must leave the other workflow's failure visible.
        other_failure = run('build', 'FAILURE', 100, workflow='Lean')
        newer_green = run('build', 'SUCCESS', 200, workflow='CI', started='2026-12-08T14:51:12Z')
        self.assertEqual(ci_summary([other_failure, newer_green]), 'failed')
        self.assertEqual(len(newest_attempts([other_failure, newer_green])), 2)

    def test_status_contexts_are_never_superseded(self):
        # Only Actions check runs are superseded. The trusted statuses keep their own producer,
        # run-attempt and binding checks (merge_checks, review readiness); a second status with the
        # same context never clears a failure here.
        failed = {'__typename': 'StatusContext', 'context': 'trusted-build', 'state': 'FAILURE', 'targetUrl': 'a'}
        later = {'__typename': 'StatusContext', 'context': 'trusted-build', 'state': 'SUCCESS', 'targetUrl': 'b'}
        self.assertEqual(newest_attempts([failed, later]), [failed, later])
        self.assertEqual(ci_summary([failed, later] + RERUN), 'failed')

    def test_a_capped_page_never_reads_green(self):
        many = [run(f'job-{i}', 'SUCCESS', i) for i in range(50)] * 2  # 100 entries, 50 jobs twice
        self.assertEqual(ci_summary(many), 'unknown')


if __name__ == '__main__':
    unittest.main()
