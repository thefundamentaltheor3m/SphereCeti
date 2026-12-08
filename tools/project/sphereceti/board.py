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


TRUSTED = ("trusted-build", "trusted-scope", "trusted-merge")


def trusted_missing(raw):
    """Why the trusted checks have not passed on this head yet, or None when they have (or the
    rollup is unknown). trusted-scope may be the expected human-review failure, which review
    readiness has already authenticated."""
    if raw is None:
        return None
    states = {c.get("context"): c.get("state") for c in raw.get("statusCheckRollup") or []
              if c.get("__typename") == "StatusContext" and c.get("context") in TRUSTED}
    absent = [c for c in TRUSTED if c not in states]
    if absent:
        return f"{', '.join(absent)} not posted yet"
    pending = [c for c in TRUSTED if states[c] in ("PENDING", "EXPECTED")]
    if pending:
        return f"{', '.join(pending)} pending"
    return None


def base_commits(client, repository, default, branch):
    """(the branch's commit SHAs beyond main, note or None); the note says when they are unknown."""
    from urllib.parse import quote
    from .review_records import RecordError
    try:
        value = client.call(f"repos/{repository}/compare/{quote(default, safe='')}...{quote(branch, safe='/')}")
    except RecordError:
        return set(), "its commits could not be read"
    commits = value.get("commits") if isinstance(value, dict) else None
    if not isinstance(commits, list):
        return set(), "its commits could not be read"
    found = {c.get("sha") for c in commits if isinstance(c, dict) and isinstance(c.get("sha"), str)}
    complete = value.get("total_commits") in (None, len(commits))
    return found, None if complete else "only its newest commits were compared"


def own_line(commits, head):
    """A PR's own line of work: its head's first-parent chain within its PR commits. Merges of main
    or of another branch enter as second parents, so work bundled from another PR is not its own."""
    parents = {c.get("sha"): [(p or {}).get("sha") for p in c.get("parents") or []] for c in commits
               if isinstance(c, dict)}
    line, current = [], head
    while current in parents and current not in line:
        line.append(current)
        current = (parents[current] or [None])[0]
    return line


def pr_commits(client, repository, number):
    from .review_records import RecordError
    pages = client.call(f"repos/{repository}/pulls/{number}/commits?per_page=100", paginate=True)
    if not isinstance(pages, list) or any(not isinstance(p, list) for p in pages):
        raise RecordError(f"incomplete commits of #{number}")
    return [c for page in pages for c in page]


def base_parents(commits, lines, heads, children):
    """Open PRs a base branch was built from: any commit of a PR's own line is among the base's
    commits beyond main, even when the PR was revised since (then its head is not). A PR that only
    reaches the base through another candidate's commits (it bundled or branched from it) is left
    out: ([numbers], {number: revised since the base was built})."""
    found = {n: set(line) & commits for n, line in lines.items() if n not in children and set(line) & commits}
    parents = [n for n, shared in found.items()
               if not any(m != n and shared <= other and (shared < other or m < n) for m, other in found.items())]
    return sorted(parents), {n: heads[n] not in commits for n in parents}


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
        if code is None:
            # Reviewable needs the trusted checks on this very head: right after a push, the rest of
            # CI can be green before the trusted run has posted anything.
            missing = trusted_missing((getattr(api, "queue_raw", None) or {}).get(number))
            if missing:
                code, reason = "awaiting_ci", f"awaits the trusted build on {pr['head'][:7]} ({missing})"
        if code == "awaiting_ci":
            reason = held_reason(client, repository, pr) or reason
        info = gate.info.get(number, {})
        prs.append({"number": number, "title": pr["title"], "author": pr["author"], "head": pr["head"],
                    "base_ref": pr.get("base_ref"), "draft": pr["draft"], "mergeable": pr["mergeable"],
                    "review": review, "ready": number in ready, "readiness": code, "readiness_reason": reason,
                    "waiting_on": waiting[1] if waiting else None, "parent": info.get("parent"),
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
    base_groups = [g for g in groups if g["root"] is None]
    lines = {}
    if base_groups:
        from .pool import concurrent, ordered
        numbers = sorted(by_number)
        listed = ordered(lambda n: pr_commits(client, repository, n), numbers,
                         parallel=concurrent(getattr(client, "client", client)))
        lines = {n: own_line(commits, by_number[n]["head"]) for n, commits in zip(numbers, listed)}
    heads = {n: pr["head"] for n, pr in by_number.items()}
    for g in base_groups:
        children = {item["pr"] for item in g["items"]}
        commits, note = base_commits(client, repository, project.default_branch, g["branch"])
        found, revised = base_parents(commits, lines, heads, children)
        named = [n for item in g["items"] for n in stacked_on(by_number[item["pr"]]["title"])
                 if n in by_number and n not in children]
        parents = sorted(set(found) | set(named))
        bases.append({"branch": g["branch"], "children": sorted(children), "parents": parents,
                      "revised": sorted(n for n in parents if revised.get(n)), "note": note})
    # A base built from another base contains that base's parents' work too: keep only its nearest
    # parents (the others are reached through them), so only the base actually built from an
    # earlier head of a PR is said to need refreshing from it.
    reach = unblocked({"prs": prs, "bases": bases})
    for base in bases:
        near = [x for x in base["parents"] if not any(y != x and y in reach.get(x, ()) for y in base["parents"])]
        base.update(parents=near, revised=[n for n in base["revised"] if n in near])
    return {"repository": repository, "observed_at": snapshot["observed_at"], "prs": prs, "bases": bases}


def unblocked(data) -> dict:
    """{PR: every open PR it unblocks, transitively}: stacked children, and the children of any base
    branch built from it."""
    edges = {p["number"]: set() for p in data["prs"]}
    for p in data["prs"]:
        if p.get("parent") in edges:
            edges[p["parent"]].add(p["number"])
    for base in data["bases"]:
        for parent in base["parents"]:
            edges.setdefault(parent, set()).update(base["children"])
    closure = {}
    for start in edges:
        seen, todo = set(), list(edges[start])
        while todo:
            n = todo.pop()
            if n not in seen and n != start:
                seen.add(n)
                todo.extend(edges.get(n, ()))
        closure[start] = sorted(seen)
    return closure


def action(p) -> list[str]:
    """What the author can do now: address findings, resolve conflicts, fix CI."""
    review, out = p["review"], []
    if review["state"] in ("changes", "blocked"):
        word = "blocked on" if review["state"] == "blocked" else "address"
        out.append(f"{word} {', '.join(review['rubrics'])}" + (" (partial review)" if review.get("partial") else ""))
    if p["mergeable"] == "CONFLICTING":
        out.append("resolve conflicts")
    elif p["readiness"] == "not_ready":
        out.append("fix CI")
    return out


def issues(p) -> list[str]:
    """A PR's own blockers, besides any parent: what keeps it from moving even once its parents land."""
    review, out = p["review"]["state"], []
    if p["draft"]:
        out.append("draft")
    if review in ("changes", "blocked"):
        out.append("changes requested" if review == "changes" else "blocked")
    if p["mergeable"] == "CONFLICTING":
        out.append("conflicts")
    elif p["readiness"] == "not_ready":
        out.append("failing CI")
    return out


def lists(data) -> dict:
    """The three "who can move what" lists, and the base branches that need a maintainer.

    Each PR that unblocks others lists every child it unblocks (transitively), and for each child
    what else it waits on: another parent not yet review-satisfied, or its own findings, conflicts
    or failing CI, so that nothing promises a child is ready once this one lands."""
    closure = unblocked(data)
    by_number = {p["number"]: p for p in data["prs"]}
    parents_of = {p["number"]: ({p["parent"]} if p.get("parent") in by_number else set()) for p in data["prs"]}
    for base in data["bases"]:
        for child in base["children"]:
            parents_of.setdefault(child, set()).update(n for n in base["parents"] if n in by_number)

    def nearest(parents):
        """Only the nearest of a child's parents: waiting on #138 already means waiting on what #138
        itself waits on, such as the PR its base branch was built from."""
        return {x for x in parents if not any(y != x and y in closure.get(x, ()) for y in parents)}

    def children(number):
        out = []
        for c in closure.get(number, []):
            if c not in by_number:
                continue
            others = sorted(x for x in nearest(parents_of.get(c, set()) | {number}) if x != number
                            and by_number[x]["review"]["state"] != "approved")
            out.append({"pr": c, "also_waiting": others, "also": issues(by_number[c])})
        return out

    def bases_of(number):
        via = [b for b in data["bases"] if number in b["parents"]]
        return [b["branch"] for b in via], [b["branch"] for b in via if number in b["revised"]]

    movable = lambda p: not p["draft"] and p["mergeable"] != "CONFLICTING" and not p["waiting_on"]
    ready = []
    for p in data["prs"]:
        if movable(p) and p["ready"] and p["readiness"] is None and p["review"]["state"] in NEEDS_REVIEW:
            via, refresh = bases_of(p["number"])
            ready.append({**p, "children": children(p["number"]), "via": via, "refresh": refresh})
    ci = [p for p in data["prs"] if movable(p) and p["readiness"] in ("awaiting_ci", "awaiting_refresh", "awaiting_github")
          and p["review"]["state"] in (*NEEDS_REVIEW, "approved")]
    authors = []
    for p in data["prs"]:
        todo = action(p)
        if todo and not p["draft"] and closure.get(p["number"]):
            via, refresh = bases_of(p["number"])
            authors.append({"pr": p, "action": todo, "children": children(p["number"]), "via": via,
                            "refresh": refresh})
    authors.sort(key=lambda e: (-len(e["children"]), e["pr"]["number"]))
    stale = [b for b in data["bases"] if not b["parents"]]
    return {"ready": ready, "ci": ci, "unblock": authors, "stale_bases": stale}
