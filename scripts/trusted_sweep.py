#!/usr/bin/env python3
"""Start the trusted builds and area labels that no `pull_request_target` run starts.

Since 2026-12-02 GitHub blocks `pull_request_target` workflows on public repositories unless an
Actions policy allows them, so `area-labels.yml` no longer runs when a PR is pushed. `pr-build.yml`
(Trusted candidate) no longer declares that trigger at all, since each blocked run only produced a
startup failure and a notification. Run by .github/workflows/trusted-sweep.yml on a schedule, from
the default branch, with the job's GITHUB_TOKEN:

- `refresh` dispatches pr-build.yml's refresh mode (`workflow_dispatch` on main, its only trigger)
  for each open, non-draft PR against main whose current head has no trusted-build status, once per
  head, and again only after a refresh that succeeded without publishing (main moved during it).
  The refresh runs main's workflow and tooling, resolves the PR from the API and checks the head
  itself; the dispatch inputs are only a request. Nothing here reads or runs PR code.
- `recent` prints the numbers of open PRs updated in the last N minutes, for the labeler.

Trusted statuses therefore come only from dispatched refreshes: these, and the ones the merge
controller or a maintainer dispatches.
"""
from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
import os
import re
import sys
import urllib.request

WORKFLOW = "pr-build.yml"
MAX_DISPATCHES = 10  # per sweep; the rest wait for the next one
RUN_WINDOW_DAYS = 7  # how far back earlier trusted runs are looked up
HEAD = re.compile(r"[0-9a-f]{40}")


class GitHub:
    """Minimal REST client for the job token; every failure stops the job visibly."""
    def __init__(self, repository: str, token: str):
        self.base = f"https://api.github.com/repos/{repository}"
        self.token = token

    def request(self, method, path, payload=None):
        url = path if path.startswith("https://") else self.base + path
        request = urllib.request.Request(url, method=method, data=None if payload is None else json.dumps(payload).encode(),
                                         headers={"Authorization": f"Bearer {self.token}",
                                                  "Accept": "application/vnd.github+json",
                                                  "X-GitHub-Api-Version": "2022-11-28",
                                                  "User-Agent": "sphereceti-trusted-sweep"})
        with urllib.request.urlopen(request, timeout=30) as response:
            text = response.read().decode()
            links = re.findall(r'<([^>]+)>;\s*rel="next"', response.headers.get("Link") or "")
        return (json.loads(text) if text else None), (links[0] if links else None)

    def pages(self, path, key=None):
        items, url = [], path
        while url:
            page, url = self.request("GET", url)
            items += page[key] if key else page
        return items

    def open_pulls(self):
        return self.pages("/pulls?state=open&per_page=100")

    def has_trusted_build(self, head):
        statuses = self.pages(f"/commits/{head}/statuses?per_page=100")
        return any(s.get("context") == "trusted-build" for s in statuses)

    def trusted_runs(self, since):
        return self.pages(f"/actions/workflows/{WORKFLOW}/runs?per_page=100&created=%3E%3D{since}", "workflow_runs")

    def dispatch(self, number, head):
        self.request("POST", f"/actions/workflows/{WORKFLOW}/dispatches",
                     {"ref": "main", "inputs": {"pr": str(number), "head": head}})


def candidates(pulls):
    """Open, non-draft PRs against main, as (number, head); stacked PRs never get trusted runs."""
    out = []
    for pr in pulls:
        head = (pr.get("head") or {}).get("sha") or ""
        if pr.get("state") == "open" and not pr.get("draft") and (pr.get("base") or {}).get("ref") == "main" \
                and type(pr.get("number")) is int and HEAD.fullmatch(head):
            out.append((pr["number"], head))
    return sorted(out)


def covered(number, head, runs):
    """Whether a trusted run already covers this head: a dispatched refresh for it that is still
    going or ended without success (one automatic attempt per head), and a pull_request_target run
    (from before pr-build.yml dropped that trigger) that is still going or succeeded (one blocked at
    startup does not count).

    A refresh that succeeded covers its head only through the trusted-build status it published,
    which `plan` checks separately. One that main overtook (superseded) publishes nothing and still
    succeeds, so its head is dispatched again, on the new main."""
    for run in runs:
        if run.get("event") == "workflow_dispatch" and run.get("display_title") == f"refresh #{number} at {head}":
            if run.get("status") == "completed" and run.get("conclusion") == "success":
                continue
            return True
        if run.get("event") == "pull_request_target" and run.get("head_sha") == head and \
                (run.get("status") != "completed" or run.get("conclusion") == "success"):
            return True
    return False


def plan(pulls, runs, has_trusted_build, limit=MAX_DISPATCHES):
    """The (number, head) pairs to refresh now, oldest PR first, at most `limit`."""
    todo = []
    for number, head in candidates(pulls):
        if len(todo) >= limit:
            break
        if covered(number, head, runs) or has_trusted_build(head):
            continue
        todo.append((number, head))
    return todo


def recent(pulls, now, minutes):
    """Open PRs (stacked ones too) updated within the last `minutes`, as labeler input."""
    cutoff = now - timedelta(minutes=minutes)
    numbers = [pr["number"] for pr in pulls if pr.get("state") == "open" and type(pr.get("number")) is int
               and datetime.fromisoformat(pr["updated_at"].replace("Z", "+00:00")) >= cutoff]
    return sorted(numbers)


def main(argv) -> int:
    if len(argv) < 2 or argv[1] not in ("refresh", "recent"):
        print("usage: trusted_sweep.py refresh | recent MINUTES", file=sys.stderr)
        return 2
    api = GitHub(os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_TOKEN"])
    now = datetime.now(timezone.utc)
    pulls = api.open_pulls()
    if argv[1] == "recent":
        print("\n".join(str(n) for n in recent(pulls, now, int(argv[2]))))
        return 0
    since = (now - timedelta(days=RUN_WINDOW_DAYS)).date().isoformat()
    todo = plan(pulls, api.trusted_runs(since), api.has_trusted_build)
    for number, head in todo:
        api.dispatch(number, head)
        print(f"dispatched a trusted refresh for #{number} at {head}")
    if not todo:
        print("every open PR against main has a trusted build or one under way")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
