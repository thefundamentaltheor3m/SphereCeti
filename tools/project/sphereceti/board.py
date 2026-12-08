# SPDX-License-Identifier: Apache-2.0
"""The open queue as everyone sees it: who can move each PR next. Read-only, viewer-independent.

`sphereceti reviews` answers "what should *I* review?"; this answers "what does each open PR need,
and from whom?", for the progress dashboard (scripts/progress_dashboard.py). It reuses the CLI's own
pieces rather than re-deriving them:

- the survey and readiness (worker_cli.survey, worker.plan, review_select.readiness): CI
  review-ready, not a draft, not conflicting;
- stacks (stacks.StackGate, review_queue.blocked_by_parent): waiting on a parent PR or on a base
  branch no PR heads;
- review records (review_records.collect_records: authorized publishers, unedited, parsed), the
  author's own records excluded, and carry-over through update-branch merges
  (carry_over.carried_records).

Each PR's review state is about its current head, never about the account that runs this: `new`
(no record), `revised` (records only on older heads that do not carry over), `author_replied`
(findings on this head, answered since), `changes` / `blocked` (findings on this head; a partial
review that stopped on a block counts), `partial` (an incomplete review with no finding yet), or
`approved` (an official 10/10 on this head, or carried over to it).
"""
from __future__ import annotations

from datetime import datetime, timezone
import re

from .local_review import RUBRICS
from .review_records import collect_records

NEEDS_REVIEW = ("new", "revised", "author_replied", "partial")
FINDINGS = ("block", "request_changes")


def login(comment):
    return ((comment.get("user") or {}).get("login") or "").casefold()


def findings(verdicts):
    """(blocked rubrics, rubrics requesting changes), in rubric order."""
    return ([r for r in RUBRICS if verdicts.get(r) == "block"],
            [r for r in RUBRICS if verdicts.get(r) == "request_changes"])


def review_of(client, comments, repository, pr, policy, main=None) -> dict:
    """The review state of this PR's current head, from authorized records by anyone but its author."""
    from .carry_over import carried_records
    from .review_queue import since
    from .ready_to_merge import link
    author = (pr.get("author") or "").casefold()
    context = {"repository": repository, "pr": pr["number"], "head": pr["head"]}
    records = sorted(((c, r) for c, r in collect_records(comments, context, policy).values()
                      if r["pr"] == pr["number"] and r["execution_mode"] in ("commit", "manual")
                      and login(c) != author), key=lambda item: item[0]["id"])
    official = lambda r: r["completion"] == "complete" and not r["advisory"]
    on_head = [(c, r) for c, r in records if r["head"] == pr["head"] and (official(r) or r["completion"] == "partial")]
    carried = None
    if not on_head and any(official(r) for _, r in records):
        items, result = carried_records(client, comments, repository, pr["number"], pr["head"], main)
        if items:
            on_head = [(c, r) for c, r in items if official(r)]
            carried = result
    if not on_head:
        return {"state": "revised" if any(official(r) for _, r in records) else "new", "rubrics": [],
                "record": None, "partial": False, "carried": None}
    c, r = on_head[-1]
    blocks, changes = findings(r["verdicts"])
    out = {"record": link(repository, pr["number"], c), "publisher": login(c), "partial": not official(r),
           "rubrics": blocks + changes, "carried": carried, "approvals": sum(r["verdicts"].get(k) == "approve"
                                                                             for k in RUBRICS)}
    if not blocks and not changes:
        return {**out, "state": "approved" if official(r) else "partial"}
    replies, contests = since(comments, c["id"], pr.get("author") or "")
    if (replies or contests) and official(r):
        return {**out, "state": "author_replied", "replies": len(replies), "contests": len(contests)}
    return {**out, "state": "blocked" if blocks else "changes", "blocks": blocks, "changes": changes}


STACKED_ON = re.compile(r"stacked on ((?:#\d+(?:,\s*|\s+and\s+|,\s*and\s+)?)+)", re.I)


def stacked_on(title):
    """PR numbers a title says it is stacked on ("stacked on #229 and #212"), the repository's convention."""
    match = STACKED_ON.search(title or "")
    return [int(n) for n in re.findall(r"#(\d+)", match.group(1))] if match else []


def bundled(client, repository, default, branch, heads):
    """([open PR numbers whose current head the branch contains beyond main], note or None)."""
    from urllib.parse import quote
    from .review_records import RecordError
    try:
        value = client.call(f"repos/{repository}/compare/{quote(default, safe='')}...{quote(branch, safe='/')}")
    except RecordError:
        return [], "its commits could not be read"
    commits = value.get("commits") if isinstance(value, dict) else None
    if not isinstance(commits, list):
        return [], "its commits could not be read"
    if value.get("ahead_by") == 0:
        return [], f"everything on it is already on {default}: retarget its PRs"
    found = sorted({heads[c.get("sha")] for c in commits if isinstance(c, dict) and c.get("sha") in heads})
    complete = value.get("total_commits") in (None, len(commits))
    return found, None if complete else "only its newest commits were compared"


def board(project, policy, *, api=None, client=None, controller=None, now=None) -> dict:
    """Every open PR with its review state, readiness, stack position and next mover.

    `controller(number)` returns the merge controller's read-only preview for a 10/10 PR as
    {'state', 'reasons'}, or raises with why it could not be consulted."""
    from .ready_to_merge import Cached, held_reason
    from .review_queue import blocked_by_parent
    from .review_select import readiness
    from .stacks import StackGate
    from .worker import plan
    from .worker_cli import survey
    if client is None:
        from .review_post import GitHub
        client = GitHub()
    if api is None:
        from .worker_cli import GitHub as Survey
        api = Survey()
    client = Cached(client)  # comments from the survey's bulk pass; immutable commit facts per run
    snapshot = survey(project, None, api=api)
    client.bulk = getattr(api, "queue_comments", None) or {}
    planned = plan(snapshot, project, now=now or datetime.now(timezone.utc))
    ready = {c["pr"] for c in planned["candidates"] if c["stage"] == "review-assessment"}
    by_number = {pr["number"]: pr for pr in snapshot["pull_requests"]}
    gate = StackGate(snapshot, project, policy, client, ready)
    groups = blocked_by_parent(gate, by_number, "")
    repository = project.repository
    prs = []
    for number in sorted(by_number):
        pr = by_number[number]
        comments = client.comments(repository, number)
        review = review_of(client, comments, repository, pr, policy)
        waiting = gate.waiting(number)
        code, reason = (None, None) if number in ready else readiness(pr)
        if code == "awaiting_ci":
            reason = held_reason(client, repository, pr) or reason
        info = gate.info.get(number, {})
        prs.append({"number": number, "title": pr["title"], "author": pr["author"], "head": pr["head"],
                    "base_ref": pr.get("base_ref"), "draft": pr["draft"], "mergeable": pr["mergeable"],
                    "review": review, "ready": number in ready, "readiness": code, "readiness_reason": reason,
                    "waiting_on": waiting[1] if waiting else None,
                    "descendants": sorted(n for n, e in gate.info.items() if number in e.get("chain", []))
                    if info.get("descendants") else []})
    for entry in prs:
        if entry["review"]["state"] == "approved":
            if entry["draft"] or entry["mergeable"] == "CONFLICTING":
                continue
            if (entry["base_ref"] or project.default_branch) != project.default_branch:
                entry["controller"] = {"state": None, "reasons": [f"stacked on {entry['base_ref']}: it merges "
                                                                  "after its parent"]}
                continue
            if controller is None:
                entry["controller"] = {"state": None, "reasons": ["controller not consulted"]}
                continue
            try:
                entry["controller"] = controller(entry["number"])
            except Exception as error:  # the dashboard says why, and shows the 10/10 without it
                entry["controller"] = {"state": None, "reasons": [f"controller not consulted: {error}"]}
    # A base branch no PR heads (e.g. stack/*-base): its children wait on the open PRs it bundles,
    # those whose current head is among the branch's commits not on main, and those their titles
    # name ("stacked on #229 and #212").
    bases = []
    heads = {pr["head"]: n for n, pr in by_number.items()}
    for g in groups:
        if g["root"] is not None:
            continue
        named = [n for item in g["items"] for n in stacked_on(by_number[item["pr"]]["title"]) if n in by_number]
        contained, note = bundled(client, repository, project.default_branch, g["branch"], heads)
        children = {item["pr"] for item in g["items"]}
        parents = [n for n in dict.fromkeys(named + contained) if n not in children]
        bases.append({"branch": g["branch"], "children": sorted(children), "parents": parents, "note": note})
    return {"repository": repository, "observed_at": snapshot["observed_at"], "prs": prs, "bases": bases}


def lists(data) -> dict:
    """The three "who can move what" lists."""
    by_number = {p["number"]: p for p in data["prs"]}
    movable = lambda p: not p["draft"] and p["mergeable"] != "CONFLICTING" and not p["waiting_on"]
    ready = [p for p in data["prs"] if movable(p) and p["ready"] and p["review"]["state"] in NEEDS_REVIEW]
    ci = [p for p in data["prs"] if movable(p) and p["readiness"] in ("awaiting_ci", "awaiting_refresh", "awaiting_github")
          and p["review"]["state"] in (*NEEDS_REVIEW, "approved")]
    unblock = {}
    for p in data["prs"]:
        if p["review"]["state"] in ("changes", "blocked") and p["descendants"]:
            unblock[p["number"]] = {"pr": p, "unblocks": list(p["descendants"]), "via": []}
    for base in data["bases"]:
        for parent in base["parents"]:
            p = by_number[parent]
            if p["review"]["state"] in ("changes", "blocked"):
                entry = unblock.setdefault(parent, {"pr": p, "unblocks": [], "via": []})
                entry["unblocks"] = sorted(set(entry["unblocks"]) | set(base["children"]))
                entry["via"].append(base["branch"])
    return {"ready": ready, "ci": ci, "unblock": [unblock[n] for n in sorted(unblock)]}
