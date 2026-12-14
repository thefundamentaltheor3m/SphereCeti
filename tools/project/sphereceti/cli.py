"""Project diagnostics, review, Worker operations and local reporting."""

from __future__ import annotations

import argparse
from dataclasses import asdict
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time
import tomllib

from . import __version__
from .config import (ConfigError, parse_operator, parse_policy, parse_project,
                     parse_source_lock, resource_text)


class QueueError(RuntimeError):
    """Unknown GitHub state must not be reported as no work."""


def pull_requests(repository: str) -> list[dict]:
    try:
        result = subprocess.run(
            ["gh", "api", "--paginate", "--slurp",
             f"repos/{repository}/pulls?state=open&per_page=100"],
            capture_output=True, text=True, timeout=45, check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        raise QueueError(f"GitHub query unavailable: {error}") from error
    if result.returncode:
        raise QueueError(f"GitHub query failed: {result.stderr.strip() or 'no diagnostic'}")
    try:
        pages = json.loads(result.stdout)
        if not isinstance(pages, list) or not pages:
            raise ValueError("expected at least one page")
        prs = []
        for page in pages:
            if not isinstance(page, list):
                raise ValueError("expected paginated arrays")
            for pr in page:
                if not isinstance(pr, dict) or type(pr.get("number")) is not int or not isinstance(pr.get("title"), str):
                    raise ValueError("incomplete pull request")
                prs.append({"number": pr["number"], "title": pr["title"]})
        return prs
    except (ValueError, TypeError) as error:
        raise QueueError(f"GitHub returned invalid queue data: {error}") from error


class VersionAction(argparse.Action):
    """`--version`: the package version and which build is running, computed only when asked."""

    def __init__(self, option_strings, dest=argparse.SUPPRESS, default=argparse.SUPPRESS, help=None):
        super().__init__(option_strings, dest=dest, default=default, nargs=0,
                         help=help or "show the version and the installed commit, then exit")

    def __call__(self, parser, namespace, values, option_string=None):
        from .provenance import version_string
        print(version_string(), flush=True)  # stdout, as argparse's own version action does
        parser.exit()


def installed_report(project, offline: bool) -> dict:
    """doctor's installed-build check: never fails doctor; GitHub only when online."""
    from .provenance import compare, installed
    info = installed()
    if offline:
        return {"installed_commit": info.get("commit"), "installed_label": info["label"], "approved_main": None,
                "behind_by": None, "up_to_date": None, "state": "not_checked"}
    from .review_post import GitHub
    from .review_records import RecordError
    try:
        return {**compare(project, GitHub().call, info=info), "state": "checked"}
    except (RecordError, OSError, ValueError, KeyError, TypeError) as error:
        return {"installed_commit": info.get("commit"), "installed_label": info["label"], "approved_main": None,
                "behind_by": None, "up_to_date": None, "state": "error",
                "reason": f"approved main unavailable ({type(error).__name__})"}


def stale_line(installed: dict) -> str | None:
    """The one-line warning for `reviews` and `merge-ready` when the install is not approved main;
    None when it is current or could not be checked (the check never fails either command)."""
    if installed.get("state") == "checked" and installed.get("up_to_date") is False:
        from .provenance import stale_warning
        return stale_warning(installed)
    return None


def stale_install(parser, error, project, argv):
    """A review stopped because the install is not approved main: update and rerun, or exit 2."""
    from .self_update import StaleInstall, update_and_rerun
    if error.update:
        try:
            update_and_rerun(project, argv, approved=error.approved)
        except StaleInstall as failed:
            error = failed
        else:
            return 0  # only reached when exec is replaced (tests); a real exec never returns
    parser.exit(2, f"sphereceti review: {error}\n")


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv:
        argv = ["worker", "plan"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", action=VersionAction)
    commands = parser.add_subparsers(dest="command", required=True)
    from .local_review import add_parser, posting_note, resolve_posting, ReviewError
    from .gate import GateError
    from .review_records import RecordError
    add_parser(commands)
    from .intentions import add_parser as add_intentions_parser
    add_intentions_parser(commands)
    from .review_publish import add_parser as add_publish_parser
    add_publish_parser(commands)
    from .review_queue import add_parser as add_queue_parser
    add_queue_parser(commands)
    from .merge_ready import add_parser as add_merge_ready_parser
    add_merge_ready_parser(commands)
    from .operator_setup import (SetupError, add_parser as add_setup_parser, first_run,
                                 needs_first_run, run_setup)
    add_setup_parser(commands)
    from .review_sandbox import add_parser as add_sandbox_parser, check_sandbox
    add_sandbox_parser(commands)
    from .archive_cli import add_parser as add_archive_parser, run_archive
    add_archive_parser(commands)
    from .worker_cli import add_parser as add_worker_parser, render, run_worker
    from .worker import WorkerError
    add_worker_parser(commands)
    from .evaluation_cli import add_parser as add_evaluation_parser, run_evaluation, render as render_evaluation
    add_evaluation_parser(commands)
    from .progress import add_parser as add_progress_parser, run as run_progress
    from .progress_evidence import ProgressError
    add_progress_parser(commands)
    from .merge_observation import add_parser as add_observer, observe
    add_observer(commands)
    from .auto_approval import add_parser as add_auto_approval, auto_approval, render as render_auto_approval
    add_auto_approval(commands)
    from .merge_controller import add_parser as add_controller, render as render_controller, run as run_controller
    add_controller(commands)
    from .lifecycle_api import add_parser as add_maintenance, run as run_maintenance
    add_maintenance(commands)
    from .verify import add_parser as add_verify, run as run_verify
    add_verify(commands)
    from .self_update import add_parser as add_update
    add_update(commands)
    for command in ('profile-plan', 'profile-run'):
        sub = commands.add_parser(command, help='local advisory exact-revision profiling')
        sub.add_argument('--repo', type=Path, required=True)
        for name in ('tooling', 'base', 'head'):
            sub.add_argument('--' + name, required=True)
        if command == 'profile-run':
            for name in ('workspace', 'toolchain', 'dependencies'):
                sub.add_argument('--' + name, type=Path, required=True)
    for command in ("doctor", "status"):
        sub = commands.add_parser(command)
        sub.add_argument("--json", action="store_true")
        sub.add_argument("--offline", action="store_true", help="do not query GitHub; queue remains unknown")
        sub.add_argument("--operator-config", type=Path, help="preferences only; cannot override repository policy")
    args = parser.parse_args(argv)
    # Progress lines on stderr through each long phase of `review` and `reviews`, unless --quiet;
    # stdout (and --json) stays the result alone.
    from .feedback import Progress, install
    install(Progress(enabled=args.command in ("review", "reviews", "merge-ready") and not getattr(args, "quiet", False),
                     # `reviews` says one updating line unless --verbose; reviews themselves say each phase.
                     verbose=args.command != "reviews" or getattr(args, "verbose", False)))
    if args.command == "setup":
        try:
            print(run_setup(args))
        except (SetupError, ConfigError, OSError) as error:
            parser.exit(2, f"sphereceti setup: {error}\n")
        return 0
    if args.command == "verify":
        # Local checks of the caller's checkout; no repository policy or GitHub access needed.
        return run_verify(args)
    if args.command == "review":
        resolve_posting(args)
    if args.command in ('profile-plan', 'profile-run'):
        from .profiling import plan
        from .profile_runner import run
        from .sandbox import SandboxError
        try:
            if args.command == 'profile-plan':
                result = plan(args.repo, args.tooling, args.base, args.head)
            else:
                result = run(args.repo, args.tooling, args.base, args.head, args.workspace,
                             args.toolchain, args.dependencies)
            print(json.dumps(result, indent=2))
            return int(result.get('state') == 'error')
        except (ValueError, OSError, KeyError, SandboxError, subprocess.SubprocessError) as error:
            # JSON escaping keeps Git paths/diagnostics from becoming workflow commands.
            print(json.dumps({'state': 'error', 'reason': str(error)}))
            return 1
    try:
        project = parse_project(resource_text("sphereceti.toml"))
        policy = parse_policy(resource_text("automation.toml"))
        sources = parse_source_lock(resource_text("upstream-lock.toml"))
        operator_path = getattr(args, "operator_config", None)
        if operator_path is None and (args.command in ("review-publish", "reviews", "merge-ready") or (
                args.command == "review" and args.auth == "subscription" and not args.shadow)):
            default_path = Path.home() / ".config/sphereceti/operator.toml"
            if default_path.is_file():
                operator_path = default_path
        preferences = parse_operator(operator_path.read_text() if operator_path else "")
        setup_needed = needs_first_run(args, operator_path)
    except (ConfigError, OSError, tomllib.TOMLDecodeError) as error:
        parser.exit(2, f"sphereceti: configuration error: {error}\n")

    if args.command == "update":
        # The review's own staleness check, then the same install a stale review offers (self_update).
        from .self_update import run_update
        return run_update(args, project)

    if args.command in ("intentions", "intend"):
        from .intentions import (RegistrationRefused, lookup, observe, register, render as render_intentions,
                                 render_lookup)
        try:
            if args.command == "intentions":
                report = observe(project)
            else:
                report = lookup(project, args.target, kind=args.kind, item=args.item, module=args.module,
                                parent=args.parent_pr)
                wanted = args.register or args.dry_run
                if (report["verdict"] == "no_exact_claim" and not wanted and not args.json
                        and sys.stdin.isatty() and sys.stdout.isatty()):
                    print(render_lookup(report))
                    wanted = input("Register an intention for it now? [y/N] ").strip().lower() in ("y", "yes")
                    if not wanted:
                        return 0
                    report["registration"] = register(project, report, parent=args.parent_pr, duration=args.duration)
                    from .intentions import render_registration
                    print(render_registration(report["registration"]))
                    return 0 if report["registration"]["state"] == "registered" else 1
                if wanted and report["verdict"] == "no_exact_claim":
                    report["registration"] = register(project, report, parent=args.parent_pr,
                                                      duration=args.duration, dry_run=args.dry_run)
        except RegistrationRefused as error:
            parser.exit(2, f"sphereceti intend: not registered: {error}\n")
        except (RecordError, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, RecordError) else f"incomplete GitHub data ({type(error).__name__})"
            parser.exit(2, f"sphereceti {args.command}: GitHub lookup failed: {reason}; nothing was registered\n")
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(render_intentions(report) if args.command == "intentions" else render_lookup(report))
        state = (report.get("registration") or {}).get("state")
        return 1 if state in ("claimed", "lost_race", "unconfirmed") else 0

    if args.command == "evaluation":
        try:
            report = run_evaluation(args, project, preferences)
        except (ValueError, OSError, KeyError, TypeError) as error:
            parser.exit(2, f"sphereceti: evaluation failed: {error}\n")
        print(json.dumps(report, indent=2) if args.json else render_evaluation(report, args.action))
        return 0

    if args.command == "archive":
        try:
            report = run_archive(args, project, preferences)
        except (ValueError, OSError, KeyError, TypeError) as error:
            parser.exit(2, f"sphereceti: archive operation failed ({type(error).__name__}): {error}\n")
        print(json.dumps(report, indent=2) if args.json else f"Archive: {report['state']}")
        return 0
    if args.command in ("merge-doctor", "merge-control"):
        try:
            report = run_controller(args, project)
        except (RecordError, ReviewError, GateError, ConfigError, OSError, ValueError, KeyError,
                TypeError, subprocess.SubprocessError) as error:
            if isinstance(error, (RecordError, ConfigError, ReviewError)):
                reason = str(error)
            else:
                # Name the failure so a refused run is diagnosable from its log; the decision is
                # unchanged (nothing merges), only the explanation is no longer generic.
                detail = ' '.join(str(error).split())[:300] or 'no detail'
                reason = (f'incomplete or unavailable controller evidence '
                          f'({type(error).__name__}: {detail})')
            parser.exit(2, f"sphereceti {args.command}: {reason}\n")
        print(json.dumps(report, indent=2) if args.json else render_controller(report))
        return 2 if report.get('state') in ('unconfirmed', 'stopped') else 0
    if args.command == 'maintenance':
        try:
            report = run_maintenance(args, project)
        except (RecordError, ReviewError, GateError, ConfigError, OSError, ValueError, KeyError,
                TypeError, subprocess.SubprocessError):
            report = {'state': 'error', 'reason': 'incomplete or unavailable lifecycle evidence',
                      'merge_allowed': False}
        # JSON escaping also protects logs from candidate-controlled workflow commands.
        print(json.dumps(report, indent=2))
        return int(report.get('state') in ('error', 'disabled'))

    if args.command == "merge-observe":
        try:
            report = observe(args, project)
        except (RecordError, ReviewError, GateError, ConfigError, OSError, ValueError, KeyError,
                TypeError, subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, (RecordError, ConfigError, ReviewError)) else 'incomplete or unavailable observation evidence'
            parser.exit(2, f"sphereceti merge-observe: {reason}\n")
        print(json.dumps(report, indent=2) if args.json else
              f"PR #{args.pr}: {report['eligibility']}; " + '; '.join(report['reasons']) + '\nObservation only; merging is disabled.')
        return 0

    if args.command == "auto-approve-check":
        try:
            report = auto_approval(args, project)
        except (RecordError, ReviewError, GateError, ConfigError, OSError, ValueError, KeyError,
                TypeError, subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, (RecordError, ConfigError, ReviewError)) else 'incomplete or unavailable decision evidence'
            parser.exit(2, f"sphereceti auto-approve-check: {reason}\n")
        # A computed decision exits 0 either way; JSON escaping keeps candidate text inert.
        print(json.dumps(report, indent=2) if args.json else render_auto_approval(report))
        return 0

    if args.command == "review-check-sandbox":
        try:
            report = check_sandbox(args, project, preferences)
        except (ReviewError, OSError, ValueError, subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, ReviewError) else f"diagnostic setup failed ({type(error).__name__})"
            parser.exit(2, f"sphereceti review-check-sandbox: {reason}\n")
        # JSON escaping keeps launcher stderr from becoming terminal or workflow commands.
        print(json.dumps(report, indent=2))
        return 0 if report["ok"] else 1

    if args.command == "review-publish":
        from .review_publish import PublishRefused, publish_saved, render as render_publish
        try:
            report = publish_saved(args, project, preferences)
        except PublishRefused as error:
            if args.json:
                print(json.dumps({"schema": "sphereceti.review-publish/v1", "state": "refused",
                                  "reasons": error.reasons, "merge_eligible": False}, indent=2))
                return 2
            parser.exit(2, "sphereceti review-publish: not published:\n"
                        + "".join(f"- {reason}\n" for reason in error.reasons))
        except (ReviewError, RecordError, GateError, ConfigError, OSError, ValueError, KeyError,
                TypeError, subprocess.SubprocessError) as error:
            reason = (str(error) if isinstance(error, (ReviewError, RecordError, ConfigError)) else
                      f"source or GitHub operation failed ({type(error).__name__}); nothing was posted")
            parser.exit(2, f"sphereceti review-publish: {reason}\n")
        run = args.run if args.run is not None else f"--latest {args.latest}"
        print(json.dumps(report, indent=2) if args.json else "\n".join(render_publish(report, run)))
        return 0 if report["state"] in ("published", "already_published") else 2

    if args.command == "merge-ready":
        from .merge_ready import Sweep, render as render_sweep
        if args.limit < 1 or args.wait_ci < 0 or args.wait_review < 0:
            parser.exit(2, "sphereceti merge-ready: --limit must be at least 1 and waits cannot be negative\n")
        # A stale install does not stop the sweep (nothing it writes is advisory), but it says so first,
        # before any write, as `reviews` does.
        installed = installed_report(project, False)
        warning = stale_line(installed)
        if warning and not args.json:
            print(warning, flush=True)
        try:
            report = Sweep(project, policy, preferences, apply=args.apply, limit=args.limit, wait_ci=args.wait_ci,
                           wait_review=args.wait_review, retarget=args.retarget_children).run()
        except (WorkerError, RecordError, OSError, ValueError, KeyError, TypeError,
                subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, (WorkerError, RecordError)) else \
                f"queue lookup failed ({type(error).__name__}); nothing was written"
            parser.exit(2, f"sphereceti merge-ready: {reason}\n")
        if args.json:
            report["installed"] = installed
        print(json.dumps(report, indent=2) if args.json else "\n".join(render_sweep(report)))
        return 1 if report["stopped"] else 0

    if args.command == "reviews":
        import threading
        from .feedback import current as progress, duration
        from .review_queue import queue, render as render_queue, render_concise
        began = time.monotonic()
        progress().summary("Reading open PRs…")
        # Whether the install is approved main, read beside the queue; informational only (a
        # daemon thread, so a failed queue read never waits for it).
        installed = {}
        check = threading.Thread(target=lambda: installed.update(installed_report(project, False)), daemon=True)
        check.start()
        try:
            report = queue(project, policy, preferences, use_cache=not args.no_cache)
        except (WorkerError, RecordError, OSError, ValueError, KeyError, TypeError,
                subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, (WorkerError, RecordError)) else \
                f"queue lookup failed ({type(error).__name__}); nothing is listed"
            progress().summary("Reading open PRs… failed", final=True)
            parser.exit(2, f"sphereceti reviews: {reason}\n")
        total = progress().total
        progress().summary(f"Reading {total if total is not None else 'the'} open PRs… done in "
                           f"{duration(time.monotonic() - began)}", final=True)
        check.join()
        warning = stale_line(installed)
        if args.json:
            report["installed"] = installed
        elif warning:
            print(warning)
        print(json.dumps(report, indent=2) if args.json else
              render_queue(report) if args.all or args.verbose else render_concise(report))
        return 0

    if args.command == "review":
        from .self_update import StaleInstall, preflight
        if (args.new or args.revised or args.all or args.limit is not None) and (
                args.pr is not None or not (args.new or args.revised or args.all)):
            parser.exit(2, "sphereceti review: --new/--revised/--all take no PR number, and --limit needs one of them\n")
        # An install that is not approved main stops here, before any queue read, claim or model call.
        try:
            preflight(args, project, preferences)
        except StaleInstall as error:
            return stale_install(parser, error, project, argv)

    if args.command == "review" and (args.new or args.revised or args.all or args.limit is not None):
        from .review_queue import run_batch
        try:
            from .review_approval import Approval
            say = None if args.json else lambda line: print(line, flush=True)
            batch = run_batch(args, project, policy, preferences, announce=say,
                              prepare=(lambda: first_run(provider=args.provider)) if setup_needed else None,
                              approval=lambda: Approval(project, announce=say))
        except StaleInstall as error:
            return stale_install(parser, error, project, argv)
        except (WorkerError, ReviewError, RecordError, GateError, ConfigError, OSError, ValueError, KeyError,
                TypeError, subprocess.SubprocessError) as error:
            reason = (str(error) if isinstance(error, (WorkerError, ReviewError, RecordError, ConfigError,
                                                       SetupError)) else
                      f"batch operation failed ({type(error).__name__}); no further review was started")
            parser.exit(2, f"sphereceti review: {reason}\n")
        print(json.dumps(batch, indent=2) if args.json else "\n".join([batch["line"], *batch["lines"]]))
        return 2 if batch["lookup_failed"] else 1 if batch["failed"] else 0

    if args.command == "review" and args.pr is None:
        from .review_select import render as render_selection, run_bare
        from .review_approval import Approval
        announce = None if args.json else lambda line: print(line, flush=True)
        try:
            selection = run_bare(args, project, policy, preferences,
                                 approval=lambda: Approval(project, announce=announce), announce=announce,
                                 prepare=(lambda: first_run(provider=args.provider)) if setup_needed else None)
        except StaleInstall as error:
            return stale_install(parser, error, project, argv)
        except (WorkerError, ReviewError, RecordError, GateError, ConfigError, OSError, ValueError,
                KeyError, TypeError, subprocess.SubprocessError) as error:
            reason = (str(error) if isinstance(error, (WorkerError, ReviewError, RecordError, ConfigError,
                                                       SetupError)) else
                      f"queue or source operation failed ({type(error).__name__}); nothing was selected")
            parser.exit(2, f"sphereceti review: {reason}\n")
        if args.json:
            print(json.dumps(selection, indent=2))
        elif selection["review"] is not None:
            print("\n".join(render_selection(selection, args)))
        review = selection["review"]
        return 1 if review is not None and review["completion"] == "error" else 0

    if args.command == "review":
        from .review_claims import note as claim_note, run_claimed
        from .review_summary import announcing, summarize
        planned = {}
        say = None if args.json else lambda line: print(line, flush=True)
        from .review_approval import Approval, note as approval_note
        if setup_needed:
            try:
                preferences = first_run(provider=args.provider)
            except (SetupError, ConfigError, OSError) as error:
                parser.exit(2, f"sphereceti: {error}\n")
        try:
            report = run_claimed(args, project, preferences,
                                 wrap=lambda inner: announcing(preferences, say, planned, inner=inner),
                                 approval=Approval(project, announce=say))
        except StaleInstall as error:
            return stale_install(parser, error, project, argv)
        except (ReviewError, GateError, ConfigError, OSError, ValueError, KeyError,
                subprocess.SubprocessError) as error:
            reason = (str(error) if isinstance(error, (ReviewError, RecordError, ConfigError)) else
                      f"source/resource operation failed ({type(error).__name__}); check exact revisions and paths")
            parser.exit(2, f"sphereceti: {reason}\n")
        if not args.read_records:
            report["plan"] = planned or None
            report["summary"] = summarize(args, report, posting=posting_note(args, report))
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(f"Review #{args.pr}: {report['completion']}")
            print(f"T={report['tooling']} H={report['head']} D={report['dependency_digest']}")
            print(f"Evidence and result: {report['output']}")
            print("This command does not authorize merging.")
            if report["missing_context"]:
                print("Missing approved context: " + ", ".join(report["missing_context"]))
            if "review_safe" in report:
                print("Authorized review evidence: " + ("current and approving" if report["review_safe"] else
                      "; ".join(report["reasons"])))
                for item in report.get("carry_over") or []:
                    print(f"  Older review {item['from'][:7]}: {item['status']}")
            if not args.read_records:
                print(posting_note(args, report))
            if report.get("approval"):
                print(approval_note(report["approval"]))
            if report.get("claim"):
                print(claim_note(report["claim"]))
            if not args.read_records:
                print(report["summary"]["line"])
                print("Next: " + report["summary"]["next_action"])
        return 1 if report["completion"] == "error" else 0

    if args.command == "worker":
        try:
            report = run_worker(args, project, policy, preferences)
        except (WorkerError, ReviewError, RecordError, GateError, OSError, UnicodeError,
                subprocess.SubprocessError, KeyError, TypeError, ValueError) as error:
            reason = str(error) if isinstance(error, (WorkerError, ReviewError, RecordError)) else "worker operation failed; exact evidence remains unconfirmed"
            parser.exit(2, f"sphereceti worker: {reason}\n")
        print(json.dumps(report, indent=2) if args.json else render(report))
        return 1 if report.get("state") in ("error", "partial", "unconfirmed_publication", "stale_authorization") or report.get("state_publication", {}).get("state") == "unconfirmed" else 0
    if args.command == "progress":
        try:
            report = run_progress(args, project)
        except (OSError, ValueError, RuntimeError, KeyError, TypeError, subprocess.SubprocessError) as error:
            reason = str(error) if isinstance(error, ProgressError) else f"invalid or unavailable reporting evidence ({type(error).__name__})"
            parser.exit(2, f"sphereceti progress: {reason}\n")
        print(json.dumps(report, indent=2) if args.json else report.get("prompt", json.dumps(report, indent=2)))
        return 1 if report['state'] == 'missing_evidence' else 0

    config = {"project": asdict(project), "policy": asdict(policy), "sources": sources}
    report = {
        "schema_version": 1, "version": __version__, **config,
        "configuration_digest": hashlib.sha256(json.dumps(config, sort_keys=True).encode()).hexdigest(),
        "operator": asdict(preferences),
        "roadmap": {"state": "approved" if project.roadmap_approved else "not_installed",
                    "reason": "Approved roadmap is not installed; an open PR is not approved specification."
                    if not project.roadmap_approved else "Profile records approved roadmap sources."},
        # Policy requests do not establish installed identity or operational readiness.
        "capabilities": {name: {"implemented": name in ("review_generation", "posting", "merging"), "enabled": False,
                                "policy_requested": getattr(policy, name),
                                "readiness": "not_implemented" if name in ("authoring", "reporting") else "unverified"}
                         for name in ("review_generation", "posting", "authoring", "reporting", "merging")},
        "worker": {"planning": True, "review_round": True, "execution_readiness": "unverified",
                   "mathematical_authoring": False},
        "local_review": {"implemented": True, "advisory_only": True, "publishing": True},
        "progress": {"implemented": True, "local_drafts": True, "publishing": False,
                     "production_evidence": "not_configured"},
        "merge_observation": {"implemented": True, "read_only": True, "activation_verified": False},
        "auto_approval_decision": {"implemented": True, "read_only": True, "approving": False},
        "merge_controller": {"implemented": True, "enabled": False,
                             "policy_requested": policy.merging, "readiness": "unverified",
                             "activation_verified": False},
        "maintenance": {"implemented": True, "labels_enabled": False, "automatic_closure": False},
        "queue": {"state": "not_checked", "pull_requests": None},
        "setup": {"state": "not_verified", "merging_ready": False,
                  "reason": "App installation, required checks, branch protection, and production adapter are not verified."},
    }
    exit_code = 0
    if not args.offline:
        try:
            report["queue"] = {"state": "available", "pull_requests": pull_requests(project.repository)}
        except QueueError as error:
            report["queue"] = {"state": "error", "pull_requests": None, "reason": str(error)}
            exit_code = 1
    if args.command == "doctor":
        report["executables"] = {name: shutil.which(name) for name in ("git", "gh", "lean", "lake")}
        if not all(report["executables"].values()):
            exit_code = 1
        report["installed"] = installed_report(project, args.offline)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f"SphereCeti {__version__}: {project.repository} ({project.phase})")
        print(f"Mathematical destination: {project.implementation_repository}")
        print(report["roadmap"]["reason"])
        queue = report["queue"]
        print(f"Queue: {len(queue['pull_requests'])} open PR(s)" if queue["state"] == "available"
              else f"Queue: {queue.get('reason', 'not checked (offline)')}")
        print("Local review, worker review execution, posting, local report drafts, and merge control are implemented.")
        requested = [name for name, item in report["capabilities"].items() if item["policy_requested"]]
        print("Repository policy requests: " + (", ".join(requested) if requested else "none") + ".")
        print("Execution readiness is unverified; automated authoring and reporting are not implemented.")
        print(f"Operational setup: {report['setup']['reason']}")
        if args.command == "doctor":
            from .provenance import doctor_line
            installed = report["installed"]
            print(doctor_line(installed) + (f" ({installed['reason']})" if installed.get("reason") else ""))
            for name, path in report["executables"].items():
                print(f"{name}: {path or 'missing'}")
        pending = [s["name"] for s in sources if s["license_status"] == "unresolved" and s["state"] == "planned"]
        if pending:
            print(f"Planned imports awaiting reuse terms: {', '.join(pending)}")
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
