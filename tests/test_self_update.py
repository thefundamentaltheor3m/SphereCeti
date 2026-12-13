# SPDX-License-Identifier: Apache-2.0
"""A stale install never silently runs a review that cannot count: `sphereceti review` asks to
update (a single review on a terminal), updates with --update / SPHERECETI_AUTO_UPDATE /
auto_update, or refuses, all before any queue read, claim or model call. `sphereceti update` makes
the same check and the same update without a review. uv, `sphereceti --version`, the terminal and
os.execvp are fakes; nothing is installed or executed."""
from contextlib import ExitStack, redirect_stderr
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools' / 'project'))
from sphereceti import cli, provenance
from sphereceti.config import ConfigError, OperatorPreferences, parse_operator
from sphereceti.operator_setup import render
from sphereceti.review_records import RecordError
from sphereceti.review_resources import tooling_files

INSTALLED = '90b086054294b549076792b59cf2e851c00ea511'
MAIN = 'abc1234' + '0' * 33
NEXT = 'def5678' + '0' * 33  # main after it moved during an update
UPDATE = 'uv tool install --force --refresh git+https://github.com/thefundamentaltheor3m/SphereCeti@main'
HINT = f'sphereceti update (or, on an install too old to have it: {UPDATE})'
REFUSAL = f'Update with:\n  sphereceti update\nor, on an install too old to have it:\n  {UPDATE}\n'
CURRENT = {p: provenance.blob_id(b) for p, b in tooling_files().items()}
STALE = {**CURRENT, 'tools/project/sphereceti/cli.py': '0' * 40}


def github(tree, calls, *, fail=False, mains=(MAIN,)):
    """GitHub's REST reads of approved main: the commit (successive reads return `mains`, the last
    one repeated), its tree and the compare count."""
    mains = list(mains)

    def call(endpoint, **_):
        calls.append(endpoint)
        if fail:
            raise RecordError('GitHub operation failed')
        if endpoint.endswith('/commits/main'):
            return {'sha': mains.pop(0) if len(mains) > 1 else mains[0]}
        if '/git/trees/' in endpoint:
            return {'truncated': False, 'tree': [{'path': p, 'type': 'blob', 'sha': s} for p, s in tree.items()]}
        if '/compare/' in endpoint:
            base, head = endpoint.rsplit('/', 1)[1].split('...')
            if base == head:
                return {'ahead_by': 0, 'behind_by': 0, 'status': 'identical'}
            return {'ahead_by': 3, 'behind_by': 0, 'status': 'ahead'}
        raise AssertionError(endpoint)
    return call


class Reached(BaseException):
    """The review went on to its queue read, claim and model call (never caught by the CLI)."""


class Exec(BaseException):
    """os.execvp was called."""


class Terminal:
    """A terminal holding pasted, still-unread input, and what the user types after the question."""

    def __init__(self, pending=(), typed=()):
        self.pending, self.typed, self.events = list(pending), list(typed), []

    def isatty(self):
        return True

    def discard(self):  # what tcflush(TCIFLUSH) does to the terminal's input queue
        self.events.append('flush')
        self.pending.clear()

    def readline(self):
        self.events.append('read')
        return (self.pending or self.typed or ['']).pop(0)


class Screen(io.StringIO):
    def isatty(self):
        return True


class Run:
    """subprocess.run: uv installs, and `sphereceti --version` then reports `version`."""

    def __init__(self, version=f'0.1.0 (main@{MAIN[:7]})', uv=0):
        self.version, self.uv, self.commands = version, uv, []

    def __call__(self, command, **kwargs):
        self.commands.append(command)
        if command[0] == '/bin/uv':
            return subprocess.CompletedProcess(command, self.uv)
        if command[1:] == ['--version']:
            return subprocess.CompletedProcess(command, 0, self.version + '\n', '')
        return subprocess.CompletedProcess(command, 1, '', '')  # git rev-parse and the like


class StaleInstallCliTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix='sphereceti-self-update-')
        self.addCleanup(temp.cleanup)
        self.operator = Path(temp.name) / 'operator.toml'
        self.operator.write_text(f'provider = "codex"\nbudget_usd = 5\nstorage = "{temp.name}"\n')
        self.calls = []

    def cli(self, *argv, tree=STALE, terminal=None, env=None, run=None, uv='/bin/uv', fail=False):
        """(outcome, stderr, execvp calls, uv/--version commands); outcome is an exit code, 'reached' or 'exec'."""
        run = run or Run()
        execs = []

        def execvp(file, args):
            execs.append((file, args))
            raise Exec()
        which = {'uv': uv, 'sphereceti': '/home/me/.local/bin/sphereceti'}
        environment = {'SPHERECETI_UPDATED': '', 'SPHERECETI_AUTO_UPDATE': '', **(env or {})}
        stdin = terminal or io.StringIO('')
        with ExitStack() as stack:
            stack.enter_context(patch.dict(os.environ, environment))
            stack.enter_context(patch('sphereceti.review_post.GitHub.call', side_effect=github(tree, self.calls,
                                                                                               fail=fail)))
            stack.enter_context(patch.object(provenance, 'installed', return_value={
                'kind': 'vcs', 'commit': INSTALLED, 'requested_revision': 'main', 'label': 'main@90b0860'}))
            stack.enter_context(patch('sys.stdin', stdin))
            stack.enter_context(patch('sys.stdout', Screen() if terminal else io.StringIO()))
            stack.enter_context(patch('termios.tcflush', side_effect=lambda stream, how: stream.discard()))
            stack.enter_context(patch('shutil.which', side_effect=lambda name: which.get(name)))
            stack.enter_context(patch('subprocess.run', side_effect=run))
            stack.enter_context(patch('os.execvp', side_effect=execvp))
            for target in ('sphereceti.review_claims.run_claimed', 'sphereceti.review_queue.run_batch',
                           'sphereceti.review_select.run_bare'):
                stack.enter_context(patch(target, side_effect=Reached()))
            stderr = stack.enter_context(redirect_stderr(io.StringIO()))
            try:
                outcome = cli.main([*argv, '--operator-config', str(self.operator)])
            except SystemExit as exit:
                outcome = exit.code
            except Reached:
                outcome = 'reached'
            except Exec:
                outcome = 'exec'
            updated = os.environ.get('SPHERECETI_UPDATED')
        return outcome, stderr.getvalue(), execs, run.commands, updated

    def assert_reexecuted(self, argv, execs, commands, updated):
        self.assertEqual(commands[0], ['/bin/uv', *UPDATE.split()[1:]])
        self.assertEqual(commands[1], ['/home/me/.local/bin/sphereceti', '--version'])
        self.assertEqual(execs, [('/home/me/.local/bin/sphereceti',
                                  ['sphereceti', *argv, '--operator-config', str(self.operator)])])
        self.assertEqual(updated, MAIN)  # the loop guard's marker for the rerun

    # A single review on a terminal.

    def test_terminal_yes_updates_and_reexecutes_the_same_command(self):
        terminal = Terminal(typed=['\n'])  # Enter: the default is yes
        outcome, stderr, execs, commands, updated = self.cli('review', '54', terminal=terminal)
        self.assertEqual(outcome, 'exec')
        self.assertIn('Your sphereceti (main@90b0860) is 3 commits behind approved main (90b0860 → abc1234), and '
                      'the review tooling has changed: a review with it can only be advisory, with no official '
                      'record and no merge signal.', stderr)
        self.assertIn('Update sphereceti from main now and rerun? [Y/n] ', stderr)
        self.assertIn(f'Updating sphereceti: {UPDATE}', stderr)
        self.assertIn('Updated to 0.1.0 (main@abc1234); rerunning sphereceti review 54', stderr)
        self.assert_reexecuted(['review', '54'], execs, commands, updated)

    def test_terminal_no_refuses_without_an_advisory_fallback(self):
        outcome, stderr, execs, commands, _ = self.cli('review', '54', terminal=Terminal(typed=['n\n']))
        self.assertEqual(outcome, 2)
        self.assertIn('sphereceti review: not run; nothing was claimed, run or posted. Update with: '
                      f'{HINT}, or pass --allow-advisory to review anyway, as advisory\n', stderr)
        self.assertEqual((execs, commands), ([], []))

    def test_pending_input_is_discarded_before_the_question(self):
        # A maintainer pasted two `sphereceti review N` lines: the second is already waiting on stdin.
        terminal = Terminal(pending=['sphereceti review 55\n'], typed=['\n'])
        outcome, stderr, execs, _, _ = self.cli('review', '54', terminal=terminal)
        self.assertEqual(terminal.events, ['flush', 'read'])  # discarded before the answer was read
        self.assertEqual(outcome, 'exec')  # the user's own Enter answered, not the pasted line
        self.assertEqual(len(execs), 1)
        # Without the flush, the pasted line would have been the answer, and it is not a yes.
        with patch('sphereceti.self_update.discard_pending_input'):
            unflushed = self.cli('review', '54', terminal=Terminal(pending=['sphereceti review 55\n'], typed=['\n']))
        self.assertEqual(unflushed[0], 2)

    def test_bare_review_on_a_terminal_asks_too(self):
        outcome, stderr, execs, commands, updated = self.cli('review', terminal=Terminal(typed=['y\n']))
        self.assertEqual(outcome, 'exec')
        self.assert_reexecuted(['review'], execs, commands, updated)

    # Batches and runs off a terminal.

    def test_off_a_terminal_a_stale_review_is_refused(self):
        for argv in (('review', '54'), ('review',), ('review', '54', '--json'), ('review', '54', '--no-post')):
            with self.subTest(argv=argv):
                outcome, stderr, execs, commands, _ = self.cli(*argv)
                self.assertEqual(outcome, 2)
                self.assertIn('sphereceti review: not run: Your sphereceti (main@90b0860) is 3 commits behind '
                              'approved main (90b0860 → abc1234)', stderr)
                self.assertIn(f'Nothing was claimed, run or posted. {REFUSAL}', stderr)
                self.assertIn('rerun with --update (or SPHERECETI_AUTO_UPDATE=1)', stderr)
                self.assertEqual((execs, commands), ([], []))

    def test_a_batch_refuses_before_its_queue_read_or_any_claim(self):
        for argv in (('review', '--new', '--limit', '3'), ('review', '--revised'), ('review', '--all')):
            with self.subTest(argv=argv):
                # Even on a terminal: a batch never asks.
                outcome, stderr, execs, _, _ = self.cli(*argv, terminal=Terminal(typed=['y\n']))
                self.assertEqual(outcome, 2)  # not 'reached': run_batch (queue, claim, model) never started
                self.assertIn('Nothing was claimed, run or posted', stderr)
                self.assertNotIn('[Y/n]', stderr)
                self.assertEqual(execs, [])

    def test_update_flag_env_or_preference_update_and_reexecute_without_asking(self):
        outcome, stderr, execs, commands, updated = self.cli('review', '--new', '--update')
        self.assertEqual(outcome, 'exec')
        self.assertNotIn('[Y/n]', stderr)
        self.assert_reexecuted(['review', '--new', '--update'], execs, commands, updated)
        outcome, stderr, execs, commands, updated = self.cli('review', '54', env={'SPHERECETI_AUTO_UPDATE': '1'})
        self.assertEqual(outcome, 'exec')
        self.assert_reexecuted(['review', '54'], execs, commands, updated)
        self.operator.write_text(self.operator.read_text() + 'auto_update = true\n')
        outcome, stderr, execs, commands, updated = self.cli('review', '54', terminal=Terminal())
        self.assertEqual(outcome, 'exec')  # the preference answers: no question, even on a terminal
        self.assertNotIn('[Y/n]', stderr)
        self.assert_reexecuted(['review', '54'], execs, commands, updated)

    def test_allow_advisory_keeps_the_advisory_review(self):
        for argv in (('review', '54', '--allow-advisory'), ('review', '--new', '--allow-advisory')):
            with self.subTest(argv=argv):
                outcome, stderr, execs, commands, _ = self.cli(*argv, terminal=Terminal())
                self.assertEqual(outcome, 'reached')  # the review goes on; its guard prints the notice
                self.assertEqual((stderr, execs, commands, self.calls), ('', [], [], []))
        outcome, stderr, _, _, _ = self.cli('review', '54', '--allow-advisory', '--update')
        self.assertEqual(outcome, 2)
        self.assertIn('not allowed with argument', stderr)

    def test_runs_that_are_advisory_anyway_are_never_stopped(self):
        for argv in (('review', '54', '--dry-run'), ('review', '54', '--read-records'),
                     ('review', '54', '--shadow', 'arm'), ('review', '54', '--local-sources')):
            with self.subTest(argv=argv):
                outcome, stderr, execs, commands, _ = self.cli(*argv)
                self.assertEqual((outcome, execs, commands), ('reached', [], []))
        self.assertEqual(self.calls, [])  # not even GitHub: --local-sources stays offline

    # The loop guard, uv missing, a failed update, and a current install.

    def test_still_stale_after_one_update_refuses_instead_of_looping(self):
        for terminal, env in ((None, {}), (Terminal(typed=['\n']), {}), (None, {'SPHERECETI_AUTO_UPDATE': '1'})):
            with self.subTest(terminal=terminal, env=env):
                outcome, stderr, execs, commands, _ = self.cli(
                    'review', '54', terminal=terminal, env={'SPHERECETI_UPDATED': MAIN, **env})
                self.assertEqual(outcome, 2)
                self.assertIn('sphereceti review: still not current approved main after updating to abc1234 '
                              '(running main@90b0860, approved main abc1234); not updating again, and nothing was '
                              'claimed, run or posted.', stderr)
                self.assertIn('`command -v sphereceti`', stderr)
                self.assertNotIn('[Y/n]', stderr)
                self.assertEqual((execs, commands), ([], []))

    def test_an_update_that_did_not_take_is_not_rerun(self):
        run = Run(version='0.1.0 (local build, checkout 1111111)')
        outcome, stderr, execs, commands, updated = self.cli('review', '54', '--update', run=run)
        self.assertEqual(outcome, 2)
        self.assertIn('updated, but `sphereceti` on PATH (/home/me/.local/bin/sphereceti) reports 0.1.0 (local '
                      'build, checkout 1111111), not approved main abc1234; nothing was claimed, run or posted.',
                      stderr)
        self.assertEqual(execs, [])
        self.assertFalse(updated)
        outcome, stderr, execs, _, _ = self.cli('review', '54', '--update', run=Run(uv=2))
        self.assertEqual(outcome, 2)
        self.assertIn(f'the update failed (uv exited 2); nothing was claimed, run or posted. Update with: {UPDATE}',
                      stderr)
        self.assertEqual(execs, [])

    def test_uv_missing_prints_the_command_and_exits_nonzero(self):
        for argv, terminal in ((('review', '54', '--update'), None), (('review', '54'), Terminal(typed=['\n']))):
            with self.subTest(argv=argv):
                outcome, stderr, execs, commands, _ = self.cli(*argv, terminal=terminal, uv=None)
                self.assertEqual(outcome, 2)
                self.assertIn('sphereceti review: uv is not on PATH, so sphereceti cannot update itself; nothing '
                              f'was claimed, run or posted. Update with: {UPDATE}\n', stderr)
                self.assertEqual((execs, commands), ([], []))

    def test_an_up_to_date_install_sees_no_prompt_and_no_change(self):
        for argv, terminal in ((('review', '54'), Terminal(pending=['x\n'])), (('review', '54', '--update'), None),
                               (('review', '--new'), None), (('review',), Terminal())):
            with self.subTest(argv=argv):
                outcome, stderr, execs, commands, updated = self.cli(*argv, tree=CURRENT, terminal=terminal)
                self.assertEqual((outcome, stderr, execs, commands, updated), ('reached', '', [], [], ''))
                if terminal:
                    self.assertEqual(terminal.events, [])  # stdin untouched
        # Behind main but with unchanged tooling is current for reviews: no prompt either.
        self.assertTrue(any('/compare/' in call for call in self.calls))

    def test_unreadable_approved_main_warns_and_leaves_the_decision_to_the_evidence(self):
        outcome, stderr, execs, commands, _ = self.cli('review', '54', terminal=Terminal(), fail=True)
        self.assertEqual((outcome, execs, commands), ('reached', [], []))
        self.assertEqual(stderr, 'sphereceti: could not check the install against approved main (RecordError); '
                                 'the review checks its evidence again before any claim or model call\n')


class UpdateCommandTest(unittest.TestCase):
    """`sphereceti update [--check] [--json]`: the review's staleness check, then the review's own update."""

    def update(self, *argv, tree=STALE, installed=INSTALLED, run=None, uv='/bin/uv', on_path=None,
               fail=False, mains=(MAIN,)):
        """(exit code, stdout, stderr, uv/--version commands, GitHub reads); os.execvp must never run."""
        run, calls = run or Run(), []
        which = {'uv': uv, 'sphereceti': on_path or '/home/me/.local/bin/sphereceti'}
        out, err = io.StringIO(), io.StringIO()
        with patch.dict(os.environ, {'SPHERECETI_UPDATED': '', 'SPHERECETI_AUTO_UPDATE': ''}), \
                patch('sphereceti.review_post.GitHub.call', side_effect=github(tree, calls, fail=fail, mains=mains)), \
                patch.object(provenance, 'installed', return_value={
                    'kind': 'vcs', 'commit': installed, 'requested_revision': 'main',
                    'label': f'main@{installed[:7]}'}), \
                patch('shutil.which', side_effect=lambda name: which.get(name)), \
                patch('subprocess.run', side_effect=run), \
                patch('os.execvp', side_effect=AssertionError('sphereceti update never re-executes')), \
                patch('sys.stdout', out), redirect_stderr(err):
            try:
                code = cli.main(['update', *argv])
            except SystemExit as exit:
                code = exit.code
        return code, out.getvalue(), err.getvalue(), run.commands, calls

    def test_current_says_so_and_installs_nothing(self):
        code, out, err, commands, calls = self.update(tree=CURRENT, installed=MAIN)
        self.assertEqual((code, out, err, commands), (0, 'sphereceti is current (main@abc1234)\n', '', []))
        self.assertIn('repos/thefundamentaltheor3m/SphereCeti/commits/main', calls)
        # Behind main with unchanged review tooling is current, as it is for a review: still no install.
        code, out, err, commands, _ = self.update(tree=CURRENT)
        self.assertEqual((code, out, commands), (0, 'sphereceti is current (main@90b0860; 3 commits behind '
                                                    'main@abc1234, with unchanged review tooling)\n', []))

    def test_stale_updates_with_uv_and_confirms_the_install_on_path(self):
        code, out, err, commands, _ = self.update()
        self.assertEqual(code, 0)
        self.assertEqual(out, 'sphereceti (main@90b0860) is 3 commits behind approved main (90b0860 → abc1234), '
                              'and the review tooling has changed.\nupdated main@90b0860 → main@abc1234\n')
        self.assertEqual(err, f'Updating sphereceti: {UPDATE}\n')
        self.assertEqual(commands, [['/bin/uv', *UPDATE.split()[1:]], ['/home/me/.local/bin/sphereceti', '--version']])

    def test_a_failed_update_exits_2_with_the_uv_command(self):
        code, out, err, commands, _ = self.update(run=Run(uv=2))
        self.assertEqual(code, 2)
        self.assertNotIn('updated', out)
        self.assertTrue(err.endswith(f'sphereceti update: the update failed (uv exited 2). Update with: {UPDATE}\n'))
        self.assertEqual(len(commands), 1)  # uv only: nothing to confirm
        code, out, err, commands, _ = self.update(uv=None)
        self.assertEqual((code, commands), (2, []))
        self.assertEqual(err, f'sphereceti update: uv is not on PATH, so sphereceti cannot update itself. Update '
                              f'with: {UPDATE}\n')

    def test_a_different_sphereceti_earlier_on_path_is_not_counted_as_updated(self):
        code, out, err, commands, calls = self.update(
            run=Run(version='0.1.0 (local build, checkout 1111111)'), on_path='/home/me/SphereCeti/.venv/bin/sphereceti')
        self.assertEqual(code, 2)
        self.assertNotIn('updated main', out)
        self.assertIn('sphereceti update: updated, but `sphereceti` on PATH (/home/me/SphereCeti/.venv/bin/sphereceti) '
                      'reports 0.1.0 (local build, checkout 1111111), not approved main abc1234. Check `command -v '
                      f'sphereceti`, or update by hand: {UPDATE}\n', err)
        self.assertEqual(sum(c.endswith('/commits/main') for c in calls), 1)  # no version to re-read main for

    def test_main_that_moved_during_the_update_is_read_once_more(self):
        # The check read abc1234; by the install main was def5678, which uv installed.
        code, out, err, commands, calls = self.update(run=Run(version=f'0.1.0 (main@{NEXT[:7]})'), mains=(MAIN, NEXT))
        self.assertEqual(code, 0, err)
        self.assertTrue(out.endswith('updated main@90b0860 → main@def5678\n'))
        self.assertEqual(sum(c.endswith('/commits/main') for c in calls), 2)
        code, out, _, _, _ = self.update('--json', run=Run(version=f'0.1.0 (main@{NEXT[:7]})'), mains=(MAIN, NEXT))
        self.assertEqual(json.loads(out), {'current': True, 'installed': NEXT, 'approved_main': NEXT,
                                           'behind_by': 3, 'updated': True})
        # Main moved again after the install: refused, and approved main is not read a third time.
        code, out, err, commands, calls = self.update(run=Run(version=f'0.1.0 (main@{NEXT[:7]})'),
                                                      mains=(MAIN, '1234567' + '0' * 33))
        self.assertEqual(code, 2)
        self.assertIn('reports 0.1.0 (main@def5678), not approved main 1234567', err)
        self.assertEqual(sum(c.endswith('/commits/main') for c in calls), 2)

    def test_check_only_reports(self):
        code, out, err, commands, _ = self.update('--check', tree=CURRENT, installed=MAIN)
        self.assertEqual((code, out, err, commands), (0, 'sphereceti is current (main@abc1234)\n', '', []))
        code, out, err, commands, _ = self.update('--check')
        self.assertEqual((code, err, commands), (1, '', []))
        self.assertEqual(out, 'sphereceti (main@90b0860) is 3 commits behind approved main (90b0860 → abc1234), '
                              'and the review tooling has changed. Update with: sphereceti update\n')
        code, out, err, commands, _ = self.update('--check', fail=True)
        self.assertEqual((code, out, commands), (2, '', []))
        self.assertEqual(err, 'sphereceti update: could not read approved main (RecordError); nothing was installed. '
                              f'Check GitHub access (`gh auth status`) and retry, or update by hand: {UPDATE}\n')

    def test_json_is_one_small_stable_object(self):
        keys = ['current', 'installed', 'approved_main', 'behind_by', 'updated']
        code, out, _, commands, _ = self.update('--json', tree=CURRENT, installed=MAIN)
        self.assertEqual((code, commands), (0, []))
        self.assertEqual(json.loads(out), {'current': True, 'installed': MAIN, 'approved_main': MAIN,
                                           'behind_by': 0, 'updated': False})
        code, out, _, _, _ = self.update('--check', '--json')
        self.assertEqual((code, json.loads(out)), (1, {'current': False, 'installed': INSTALLED,
                                                       'approved_main': MAIN, 'behind_by': 3, 'updated': False}))
        code, out, err, _, _ = self.update('--json')
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out), {'current': True, 'installed': MAIN, 'approved_main': MAIN,
                                           'behind_by': 3, 'updated': True})
        self.assertEqual(list(json.loads(out)), keys)
        self.assertEqual(err, f'Updating sphereceti: {UPDATE}\n')  # stdout is the JSON alone
        code, out, err, _, _ = self.update('--json', run=Run(uv=2))
        failed = json.loads(out)
        self.assertEqual(code, 2)
        self.assertEqual(list(failed), [*keys, 'error'])
        self.assertEqual((failed['current'], failed['updated'], failed['installed']), (False, False, INSTALLED))
        self.assertEqual(failed['error'], f'the update failed (uv exited 2). Update with: {UPDATE}')

    def test_review_and_update_share_one_install(self):
        from sphereceti import self_update
        installs = []

        def install(project, *, approved=None, call=None):
            installs.append(approved)
            raise self_update.UpdateFailed('the update failed (uv exited 1)', 'Update with: uv …')
        with patch.object(self_update, 'install_main', side_effect=install):
            code, _, err, _, _ = self.update()
            self.assertEqual((code, err), (2, 'sphereceti update: the update failed (uv exited 1). Update with: uv …\n'))
            temp = tempfile.TemporaryDirectory(prefix='sphereceti-update-shared-')
            self.addCleanup(temp.cleanup)
            operator = Path(temp.name) / 'operator.toml'
            operator.write_text(f'provider = "codex"\nbudget_usd = 5\nstorage = "{temp.name}"\n')
            with patch.dict(os.environ, {'SPHERECETI_UPDATED': '', 'SPHERECETI_AUTO_UPDATE': ''}), \
                    patch('sphereceti.review_post.GitHub.call', side_effect=github(STALE, [])), \
                    patch.object(provenance, 'installed', return_value={'kind': 'vcs', 'commit': INSTALLED,
                                                                         'label': 'main@90b0860'}), \
                    patch('sys.stdout', io.StringIO()), redirect_stderr(io.StringIO()) as stderr, \
                    self.assertRaises(SystemExit) as review:
                cli.main(['review', '54', '--update', '--operator-config', str(operator)])
        self.assertEqual(review.exception.code, 2)
        self.assertIn('sphereceti review: the update failed (uv exited 1); nothing was claimed, run or posted. '
                      'Update with: uv …\n', stderr.getvalue())
        self.assertEqual(installs, [MAIN, MAIN])


class QueueWarningTest(unittest.TestCase):
    def reviews(self, tree, *, json=False):
        temp = tempfile.TemporaryDirectory(prefix='sphereceti-queue-warning-')
        self.addCleanup(temp.cleanup)
        operator = Path(temp.name) / 'operator.toml'
        operator.write_text(f'provider = "codex"\nbudget_usd = 5\nstorage = "{temp.name}"\n')
        report = {'schema': 'sphereceti.review-queue/v1', 'sections': {}}
        out = io.StringIO()
        with patch('sphereceti.review_post.GitHub.call', side_effect=github(tree, [])), \
                patch.object(provenance, 'installed', return_value={'kind': 'vcs', 'commit': INSTALLED,
                                                                     'label': 'main@90b0860'}), \
                patch('sphereceti.review_queue.queue', return_value=report), \
                patch('sphereceti.review_queue.render_concise', return_value='Queue: 0 ready to merge'), \
                patch('sys.stdout', out), redirect_stderr(io.StringIO()):
            self.assertEqual(cli.main(['reviews', '--quiet', '--operator-config', str(operator),
                                       *(['--json'] if json else [])]), 0)
        return out.getvalue()

    def test_reviews_puts_a_one_line_stale_warning_first(self):
        text = self.reviews(STALE)
        self.assertEqual(text, 'Your sphereceti (main@90b0860) is 3 commits behind approved main (90b0860 → '
                               'abc1234), and the review tooling has changed: reviews from it are advisory. Update '
                               f'with: {HINT}\nQueue: 0 ready to merge\n')
        self.assertEqual(self.reviews(CURRENT), 'Queue: 0 ready to merge\n')
        import json
        installed = json.loads(self.reviews(STALE, json=True))['installed']
        self.assertEqual((installed['state'], installed['up_to_date'], installed['behind_by']), ('checked', False, 3))


class MergeReadyWarningTest(unittest.TestCase):
    """merge-ready is not stopped by a stale install, but says so first, as `reviews` does."""

    def merge_ready(self, tree, *, json=False, fail=False):
        temp = tempfile.TemporaryDirectory(prefix='sphereceti-merge-ready-warning-')
        self.addCleanup(temp.cleanup)
        operator = Path(temp.name) / 'operator.toml'
        operator.write_text(f'provider = "codex"\nbudget_usd = 5\nstorage = "{temp.name}"\n')
        out, swept = io.StringIO(), []

        class Sweep:
            def __init__(self, *args, **kwargs):
                pass

            def run(self):
                swept.append(out.getvalue())  # what was printed before the sweep's first read or write
                return {'schema': 'sphereceti.merge-ready/v1', 'apply': False, 'limit': 5, 'items': [],
                        'stopped': None}
        with patch('sphereceti.review_post.GitHub.call', side_effect=github(tree, [], fail=fail)), \
                patch.object(provenance, 'installed', return_value={'kind': 'vcs', 'commit': INSTALLED,
                                                                     'label': 'main@90b0860'}), \
                patch('sphereceti.merge_ready.Sweep', Sweep), \
                patch('sphereceti.merge_ready.render', return_value=['Merge-ready sweep (dry run)']), \
                patch('sys.stdout', out), redirect_stderr(io.StringIO()):
            self.assertEqual(cli.main(['merge-ready', '--quiet', '--operator-config', str(operator),
                                       *(['--json'] if json else [])]), 0)
        return out.getvalue(), swept

    def test_merge_ready_starts_with_the_stale_warning_and_still_sweeps(self):
        warning = ('Your sphereceti (main@90b0860) is 3 commits behind approved main (90b0860 → abc1234), and the '
                   f'review tooling has changed: reviews from it are advisory. Update with: {HINT}\n')
        text, swept = self.merge_ready(STALE)
        self.assertEqual(text, warning + 'Merge-ready sweep (dry run)\n')
        self.assertEqual(swept, [warning])  # printed before the sweep started, and the sweep ran
        for tree, fail in ((CURRENT, False), (STALE, True)):  # current, or approved main unreadable
            self.assertEqual(self.merge_ready(tree, fail=fail), ('Merge-ready sweep (dry run)\n', ['']))
        import json
        text, swept = self.merge_ready(STALE, json=True)
        self.assertEqual(swept, [''])  # --json stdout stays one JSON document
        installed = json.loads(text)['installed']
        self.assertEqual((installed['state'], installed['up_to_date'], installed['behind_by']), ('checked', False, 3))
        self.assertEqual(installed['update'], UPDATE)


class AutoUpdatePreferenceTest(unittest.TestCase):
    def test_auto_update_is_a_boolean_preference_that_setup_keeps(self):
        self.assertFalse(parse_operator('provider = "codex"\n').auto_update)
        prefs = parse_operator('provider = "codex"\nbudget_usd = 5\nauto_update = true\n')
        self.assertTrue(prefs.auto_update)
        self.assertEqual(parse_operator(render(prefs)), prefs)
        self.assertNotIn('auto_update', render(OperatorPreferences(provider='codex', budget_usd=5)))
        with self.assertRaisesRegex(ConfigError, 'auto_update: expected true or false'):
            parse_operator('auto_update = "yes"\n')


if __name__ == '__main__':
    unittest.main()
