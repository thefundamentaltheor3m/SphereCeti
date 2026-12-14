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

`sphereceti update` makes the same check and, when the install is stale, the same update without a
review (`run_update`); `--check` only reports. Both paths install through `install_main`.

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

import json
import os
import re
import shlex
import shutil
import subprocess
import sys

from . import provenance
from .local_review import ReviewError
from .provenance import UPDATE, stale_notice, update_hint, where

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


class UpdateFailed(Exception):
    """The update did not leave approved main on PATH: what went wrong, and what to do instead."""

    def __init__(self, reason, advice):
        super().__init__(f"{reason}. {advice}")
        self.reason, self.advice = reason, advice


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
        raise StaleInstall(f"not run; {NOTHING}. Update with: {update_hint(update)}, "
                           "or pass --allow-advisory to review anyway, as advisory")
    raise StaleInstall(f"not run: {notice} {NOTHING[0].upper() + NOTHING[1:]}. Update with:\n  sphereceti update\n"
                       f"or, on an install too old to have it:\n  {update}\n"
                       "Or rerun with --update (or SPHERECETI_AUTO_UPDATE=1) to update and rerun automatically, "
                       "or with --allow-advisory to review anyway, as advisory")


def preflight(args, project, prefs, *, call=None) -> None:
    """Before any queue read, claim or model call; returns when the review may go on."""
    if getattr(args, "allow_advisory", False) or advisory_anyway(args):
        return  # the review guard still prints the advisory notice once
    try:
        result = provenance.compare(project, call or github_call())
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


def github_call():
    from .review_post import GitHub
    return GitHub().call


def install_main(project, *, approved=None, call=None) -> dict:
    """uv tool install from main, then confirm that `sphereceti` on PATH reports approved main.

    `approved` is approved main as read before the install. If main moved in between, uv installed
    newer main: approved main is then read once more, and the install counts if it matches that.
    Returns {'executable', 'version', 'label', 'approved_main'}; raises UpdateFailed. Used by both
    `update_and_rerun` (a stale review) and `run_update` (`sphereceti update`)."""
    update = UPDATE.format(repository=project.repository)
    uv = shutil.which("uv")
    if uv is None:
        raise UpdateFailed("uv is not on PATH, so sphereceti cannot update itself", f"Update with: {update}")
    say(f"Updating sphereceti: {update}")
    try:  # uv's output goes to stderr with ours
        done = subprocess.run([uv, *shlex.split(update)[1:]], stdout=2, check=False, timeout=900)
    except (OSError, subprocess.SubprocessError) as error:
        raise UpdateFailed(f"the update could not run ({type(error).__name__})", f"Update with: {update}") from error
    if done.returncode:
        raise UpdateFailed(f"the update failed (uv exited {done.returncode})", f"Update with: {update}")
    executable = shutil.which("sphereceti")
    if executable is None:
        raise UpdateFailed("updated, but no `sphereceti` is on PATH",
                           "Add uv's tool directory to PATH (`uv tool update-shell`), then rerun")
    try:
        version = subprocess.run([executable, "--version"], capture_output=True, text=True, timeout=60,
                                 check=False).stdout.strip()
    except (OSError, subprocess.SubprocessError, AttributeError):
        version = ""
    found = re.search(r"\(([^()]*@([0-9a-f]{7}))\)$", version)

    def confirmed() -> bool:
        return bool(approved and found and approved.startswith(found.group(2)))
    if found and not confirmed():  # main may have moved during the update: read it once more, never again
        try:
            approved = provenance.approved_main(project, call or github_call())
        except UNREADABLE:
            pass
    if not confirmed():
        raise UpdateFailed(f"updated, but `sphereceti` on PATH ({executable}) reports {version or 'no version'}, "
                           f"not approved main {(approved or 'unknown')[:7]}",
                           f"Check `command -v sphereceti`, or update by hand: {update}")
    return {"executable": executable, "version": version, "label": found.group(1), "approved_main": approved}


def update_and_rerun(project, argv, *, approved=None, call=None) -> None:
    """Update (install_main), then exec the same command with the new install.

    Raises StaleInstall when it cannot; on success it does not return."""
    try:
        done = install_main(project, approved=approved, call=call)
    except UpdateFailed as failed:
        raise StaleInstall(f"{failed.reason}; {NOTHING}. {failed.advice}") from failed
    executable, version = done["executable"], done["version"]
    say(f"Updated to {version}; rerunning sphereceti {shlex.join(argv)}")
    sys.stdout.flush()
    os.environ[UPDATED] = done["approved_main"]
    try:
        os.execvp(executable, ["sphereceti", *argv])
    except OSError as error:
        raise StaleInstall(f"updated to {version}, but could not rerun ({error}); {NOTHING}. "
                           "Run the command again") from error


def add_parser(commands) -> None:
    p = commands.add_parser("update", help="update sphereceti from approved main with uv when it is not current",
                            description="Compare the installed sphereceti with approved main, as a review does, "
                                        "and update it with uv when it is not current.")
    p.add_argument("--check", action="store_true",
                   help="only report: exit 0 when current, 1 when not, 2 on error; never installs")
    p.add_argument("--json", action="store_true",
                   help="print one JSON object: current, installed, approved_main, behind_by, updated")


def run_update(args, project, *, call=None) -> int:
    """`sphereceti update [--check] [--json]`: the review's own staleness check, then install_main.

    Exit 0 when current (or updated and confirmed), 1 when `--check` finds it stale, 2 on error.
    `--json` prints {current, installed, approved_main, behind_by, updated}, plus `error` on exit 2:
    `current`, `installed` and `approved_main` as the command ends, `behind_by` as first checked."""
    info = provenance.installed()
    report = {"current": None, "installed": info.get("commit"), "approved_main": None, "behind_by": None,
              "updated": False}

    def show(line):
        if not args.json:
            print(line, flush=True)

    def finish(code, error=None):
        if error is not None:
            report["error"] = error
            say(f"sphereceti update: {error}")
        if args.json:
            print(json.dumps(report, indent=2))
        return code
    call = call or github_call()
    update = UPDATE.format(repository=project.repository)
    try:
        result = provenance.compare(project, call, info=info)
    except UNREADABLE as error:
        return finish(2, f"could not read approved main ({type(error).__name__}); nothing was installed. "
                         f"Check GitHub access (`gh auth status`) and retry, or update by hand: {update}")
    report.update(current=bool(result["up_to_date"]), approved_main=result["approved_main"],
                  behind_by=result.get("behind_by"))
    label = result.get("installed_label") or "local build"
    if result["up_to_date"]:
        behind = result.get("behind_by")
        show(f"sphereceti is current ({label})" if not behind else
             f"sphereceti is current ({label}; {behind} commits behind main@{result['approved_main'][:7]}, "
             "with unchanged review tooling)")
        return finish(0)
    stale = f"sphereceti ({label}) is {where(result)}, and the review tooling has changed"
    if args.check:
        show(f"{stale}. Update with: sphereceti update")
        return finish(1)
    show(f"{stale}.")
    try:
        done = install_main(project, approved=result["approved_main"], call=call)
    except UpdateFailed as failed:
        return finish(2, str(failed))
    report.update(current=True, installed=done["approved_main"], approved_main=done["approved_main"], updated=True)
    show(f"updated {label} → {done['label']}")
    return finish(0)
