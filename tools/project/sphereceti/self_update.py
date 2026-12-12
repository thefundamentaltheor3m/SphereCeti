# SPDX-License-Identifier: Apache-2.0
"""An out-of-date install never silently runs a review that cannot count.

When the installed sphereceti's tooling is not approved main's (the review path's
`installed_tooling_matches_T`), a review can only be advisory: no official record and no merge
signal. Such a review stops before any claim or model call:

- a single review on a terminal discards pending input, so that a pasted next command is not
  taken as the answer, and asks `Update sphereceti from main now and rerun? [Y/n]`. Yes updates
  with uv and re-executes the same command; no refuses;
- batches, `--json` runs and runs off a terminal refuse, printing the update command;
- `--update`, `SPHERECETI_AUTO_UPDATE=1` or `auto_update = true` in operator.toml update and
  re-execute without asking;
- `--allow-advisory` keeps the advisory review.

`preflight` checks once before anything else, through the API (`provenance.compare`). The review
guard (`review_summary.announcing`) checks the prepared evidence again before the claim, so a main
that moves in between is still caught. The re-executed command carries
`SPHERECETI_UPDATED=<approved main>`; if it is still not current it refuses rather than update
again. When approved main cannot be read, the first check only warns and the evidence check
decides. Runs that are advisory whatever is installed (dry runs, local sources, prospective
`--tooling`, shadow and local reply inputs) are never stopped, and local-source reviews never read
GitHub for this check.
"""
from __future__ import annotations

import os
import re
import shlex
import shutil
import subprocess
import sys
from urllib.parse import quote

from . import provenance
from .local_review import ReviewError
from .provenance import UPDATE, stale_notice

UPDATED = "SPHERECETI_UPDATED"  # on the re-executed command: the approved main it updated to
AUTO_UPDATE = "SPHERECETI_AUTO_UPDATE"
QUESTION = "Update sphereceti from main now and rerun? [Y/n] "
NOTHING = "nothing was claimed, run or posted"
UNREADABLE = (OSError, ValueError, KeyError, TypeError)  # RecordError is a ValueError


class StaleInstall(ReviewError):
    """Stopped before any claim or model call. With `update`, the CLI updates and re-executes."""

    def __init__(self, message, *, update=False, approved=None):
        super().__init__(message)
        self.update, self.approved = update, approved


def say(line: str) -> None:
    """Messages and the question go to stderr, so `--json` output stays clean."""
    sys.stderr.write(line + "\n")
    sys.stderr.flush()


def advisory_anyway(args, report=None) -> bool:
    """Runs that are advisory whatever is installed, so a stale install changes nothing for them."""
    if (getattr(args, "dry_run", False) or getattr(args, "read_records", False)
            or getattr(args, "local_sources", False) or getattr(args, "shadow", None)
            or getattr(args, "mode", None) == "reply" or getattr(args, "reply_file", None)
            # A live review replaces --replies-json with authenticated contests only when it posts.
            or (getattr(args, "replies_json", None) and not getattr(args, "post", False))):
        return True
    return report is not None and not (report.get("tooling_approved")
                                       and report.get("source_mode", "github") == "github")


def auto_update(args, prefs) -> bool:
    return bool(getattr(args, "update", False) or getattr(prefs, "auto_update", False)
                or os.environ.get(AUTO_UPDATE, "").strip().lower() in ("1", "true", "yes", "on"))


def interactive(args) -> bool:
    """A single review with stdin and stdout on a terminal; batches and --json never ask."""
    if getattr(args, "json", False) or any(getattr(args, name, False) for name in ("new", "revised", "all")):
        return False
    try:
        return sys.stdin.isatty() and sys.stdout.isatty()
    except (AttributeError, ValueError):
        return False


def discard_pending_input(stream=None) -> None:
    """Drop typed-ahead or pasted input, so a pasted next command cannot answer the question."""
    try:
        import termios
    except ImportError:  # not a POSIX terminal: nothing to discard
        return
    try:
        termios.tcflush(stream or sys.stdin, termios.TCIFLUSH)
    except (termios.error, OSError, ValueError, TypeError, AttributeError):
        pass


def ask(question: str = QUESTION) -> bool:
    """Yes on an empty answer, y or yes; anything else, or end of input, is no."""
    discard_pending_input()
    sys.stderr.write(question)
    sys.stderr.flush()
    line = sys.stdin.readline()
    return bool(line) and line.strip().lower() in ("", "y", "yes")


def resolve(args, prefs, result) -> None:
    """The install is stale and this run could otherwise count: always raises StaleInstall."""
    update, approved = result["update"], result.get("approved_main")
    previous = os.environ.get(UPDATED)
    if previous:  # the loop guard: one update per command
        raise StaleInstall(
            f"still not current approved main after updating to {previous[:7]} (running "
            f"{result.get('installed_label') or 'local build'}, approved main {(approved or 'unknown')[:7]}); not "
            f"updating again, and {NOTHING}. Check that `sphereceti` on PATH is the uv tool install "
            f"(`command -v sphereceti`), then update with: {update}")
    notice = stale_notice(result)
    if auto_update(args, prefs):
        say(notice)
        raise StaleInstall(notice, update=True, approved=approved)
    if interactive(args):
        say(notice)
        if ask():
            raise StaleInstall(notice, update=True, approved=approved)
        raise StaleInstall(f"not run; {NOTHING}. Update with: {update} "
                           "(or pass --allow-advisory to review anyway, as advisory)")
    raise StaleInstall(f"not run: {notice} {NOTHING[0].upper() + NOTHING[1:]}. Update with:\n  {update}\n"
                       "or rerun with --update (or SPHERECETI_AUTO_UPDATE=1) to update and rerun automatically, "
                       "or with --allow-advisory to review anyway, as advisory")


def preflight(args, project, prefs, *, call=None) -> None:
    """Before any queue read, claim or model call; returns when the review may go on."""
    if getattr(args, "allow_advisory", False) or advisory_anyway(args):
        return  # the review guard still prints the advisory notice once
    if call is None:
        from .review_post import GitHub
        call = GitHub().call
    try:
        result = provenance.compare(project, call)
    except UNREADABLE as error:  # informational, as before: the evidence check still decides
        say(f"sphereceti: could not check the install against approved main ({type(error).__name__}); "
            "the review checks its evidence again before any claim or model call")
        return
    if result["up_to_date"]:
        return
    if getattr(args, "tooling", None) and args.tooling != result["approved_main"]:
        return  # a prospective --tooling review is advisory whatever is installed
    resolve(args, prefs, result)


def check_evidence(args, prefs, report, client=None) -> None:
    """The review guard's check of the prepared evidence, before the claim: the same decision."""
    if (report.get("installed_tooling_matches_T") is not False or getattr(args, "allow_advisory", False)
            or advisory_anyway(args, report)):
        return
    info = provenance.installed()
    behind, status = (provenance.relation(report["repository"], client.call, info.get("commit"), report["tooling"])
                      if client is not None else (None, None))
    resolve(args, prefs, {"installed_commit": info.get("commit"), "installed_label": info["label"],
                          "approved_main": report["tooling"], "behind_by": behind, "relation": status,
                          "up_to_date": False, "update": UPDATE.format(repository=report["repository"])})


def update_and_rerun(project, argv, *, approved=None, call=None) -> None:
    """uv tool install from main, confirm `sphereceti` now runs approved main, then exec the same command.

    Raises StaleInstall when it cannot; on success it does not return."""
    update = UPDATE.format(repository=project.repository)
    uv = shutil.which("uv")
    if uv is None:
        raise StaleInstall(f"uv is not on PATH, so sphereceti cannot update itself; {NOTHING}. Update with: {update}")
    say(f"Updating sphereceti: {update}")
    try:  # uv's output goes to stderr with ours
        done = subprocess.run([uv, *shlex.split(update)[1:]], stdout=2, check=False, timeout=900)
    except (OSError, subprocess.SubprocessError) as error:
        raise StaleInstall(f"the update could not run ({type(error).__name__}); {NOTHING}. "
                           f"Update with: {update}") from error
    if done.returncode:
        raise StaleInstall(f"the update failed (uv exited {done.returncode}); {NOTHING}. Update with: {update}")
    executable = shutil.which("sphereceti")
    if executable is None:
        raise StaleInstall(f"updated, but no `sphereceti` is on PATH; {NOTHING}. Add uv's tool directory to PATH "
                           "(`uv tool update-shell`), then rerun")
    try:
        version = subprocess.run([executable, "--version"], capture_output=True, text=True, timeout=60,
                                 check=False).stdout.strip()
    except (OSError, subprocess.SubprocessError, AttributeError):
        version = ""
    try:  # main may have moved during the update; the new install is then newer main
        if call is None:
            from .review_post import GitHub
            call = GitHub().call
        approved = call(f"repos/{project.repository}/commits/{quote(project.default_branch, safe='')}")["sha"]
    except UNREADABLE:
        pass
    found = re.search(r"@([0-9a-f]{7})\)$", version)
    if not (approved and found and approved.startswith(found.group(1))):
        raise StaleInstall(f"updated, but `sphereceti` on PATH ({executable}) reports {version or 'no version'}, "
                           f"not approved main {(approved or 'unknown')[:7]}; {NOTHING}. Check `command -v "
                           f"sphereceti`, or update by hand: {update}")
    say(f"Updated to {version}; rerunning sphereceti {shlex.join(argv)}")
    sys.stdout.flush()
    os.environ[UPDATED] = approved
    try:
        os.execvp(executable, ["sphereceti", *argv])
    except OSError as error:
        raise StaleInstall(f"updated to {version}, but could not rerun ({error}); {NOTHING}. "
                           "Run the command again") from error
