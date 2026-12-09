#!/usr/bin/env python3
"""Advisory stack check: one comment on each open PR that appears to carry another open PR's commits.

Policy (CONTRIBUTING.md, "Stacked PRs"): a PR against main shows only the change under review. A PR
that depends on one open PR targets that parent's branch and names it in the description; a PR that
needs several open parents waits for them to land. The check reports what the Git history shows and
suggests a next step. It never closes anything or judges a PR; the contributor guide states the rule.

Run by .github/workflows/stack-check.yml from the default branch with the job token only. Nothing
here checks out or runs pull-request code, and nothing reads PR titles or descriptions:

- Git: a blobless (`--filter=blob:none`) bare fetch of this repository's own branches and
  `refs/pull/*/head` into a temporary directory: commits and trees only, never file contents.
- Ownership: each commit beyond main belongs to the PR (open or closed) or the non-main base branch
  whose head is nearest to it, that is, one that contains it while no other head containing it lies
  below its own. Ties, such as a parent that has moved on since a child merged it, go to a PR before
  a base branch, then to the oldest PR. Commits that belong to a closed PR or to a base branch
  are ignored: they have landed, were abandoned, or are a stack branch's own merges.
- Landed content: a parent's commits also stop counting once their change is on main in content
  (`Store.landed`): the child has main's version of every file they change, so its diff no longer
  contains their change, or some recent first-parent main commit has the parent's version of all
  those files. So a squash-merged parent clears its children even though its original commits stay
  in their history. A merge counts only for the files where it differs from all its parents.
- What counts: for a PR against main, every commit beyond main; for a stacked PR, only the commits
  beyond its base branch, so a child that targets its parent's branch is quiet however many
  ancestors that parent has. Findings:
  - `bundle`: a PR against main carries commits of other open PRs;
  - `extra`: a stacked PR carries, beyond its base branch, commits of other open PRs;
  - `multi`: a stacked PR's base is a branch no open PR heads (such as `stack/*-base`) that combines
    two or more open PRs, neither carried by the other;
  - `single`: any other stacked PR. It gets no comment, only the `stacked` label if it lacks it (the
    labeler's own rule: its base is not main).
- Output: one comment per `bundle`, `extra` or `multi` finding, by github-actions[bot] and marked
  with MARKER, created or edited in place, and replaced by a short resolved note when the finding
  goes away. Duplicates of that comment are deleted.

Shared ancestry shows where to look but cannot always tell which PR depends on which, so the
comments say "appears to". Same author and same head repository are reported as hints only.

Usage: stack_check.py [--apply] [--repo OWNER/NAME] [--bodies]. Without --apply it prints what it
would write and writes nothing. GITHUB_TOKEN must be set; for a local dry run use `gh auth token`.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

MARKER = "<!-- sphereceti-stack-check:v1 -->"
BOT = "github-actions[bot]"
LABEL = "stacked"
MAIN = "main"
API = "https://api.github.com"
MAX_READS = 20   # GraphQL pages and REST comment pages per run
MAX_WRITES = 30  # comments created, edited or deleted and labels added per run; the rest wait
MAX_MAIN = 20    # main commits examined per landed-content question, besides main's tip
SHOWN = 5        # commits named per parent
PULL_REF = re.compile(r"refs/pull/(\d+)/head")
RESOLVED = (f"{MARKER}\n**Stack check: resolved.** This PR no longer appears to carry commits from another "
            "open PR beyond the branch it targets.")

QUERY = """
query($owner: String!, $name: String!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 50, after: $after, orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number isDraft baseRefName headRefName headRefOid
        headRepository { nameWithOwner }
        author { __typename login }
        labels(first: 100) { nodes { name } }
        comments(first: 100) { totalCount nodes { fullDatabaseId author { __typename login } body } }
      }
    }
  }
}
"""


class Budget(RuntimeError):
    pass


class GitHub:
    """Reads open PRs and their marker comments (GraphQL, REST for long threads); writes over REST."""

    def __init__(self, repository: str, token: str, max_reads: int = MAX_READS):
        self.repository, self.token, self.max_reads = repository, token, max_reads
        self.reads = self.writes = 0

    def call(self, method, url, payload=None):
        request = urllib.request.Request(url, method=method,
                                         data=None if payload is None else json.dumps(payload).encode(),
                                         headers={"Authorization": f"Bearer {self.token}",
                                                  "Accept": "application/vnd.github+json",
                                                  "X-GitHub-Api-Version": "2022-11-28",
                                                  "User-Agent": "sphereceti-stack-check"})
        with urllib.request.urlopen(request, timeout=30) as response:
            text = response.read().decode()
        return json.loads(text) if text else None

    def read(self, method, url, payload=None):
        if self.reads >= self.max_reads:
            raise Budget(f"read budget of {self.max_reads} calls exhausted")
        self.reads += 1
        return self.call(method, url, payload)

    def write(self, method, path, payload=None):
        self.writes += 1
        return self.call(method, f"{API}/repos/{self.repository}{path}", payload)

    def open_pulls(self):
        owner, name = self.repository.split("/")
        pulls, after = [], None
        while True:
            data = self.read("POST", f"{API}/graphql",
                             {"query": QUERY, "variables": {"owner": owner, "name": name, "after": after}})
            if data.get("errors") or not data.get("data"):
                raise RuntimeError(f"GraphQL error: {json.dumps(data.get('errors'))[:500]}")
            page = data["data"]["repository"]["pullRequests"]
            for node in page["nodes"]:
                pr = normalize(node)
                if node["comments"]["totalCount"] > len(node["comments"]["nodes"]):
                    pr["comments"] = self.all_comments(pr["number"])
                pulls.append(pr)
            if not page["pageInfo"]["hasNextPage"]:
                return pulls
            after = page["pageInfo"]["endCursor"]

    def all_comments(self, number):
        comments, page = [], 1
        while True:
            batch = self.read("GET", f"{API}/repos/{self.repository}/issues/{number}/comments?per_page=100&page={page}")
            comments += [{"id": c["id"], "user": {"login": (c.get("user") or {}).get("login"),
                                                  "type": (c.get("user") or {}).get("type")},
                          "body": c.get("body") or ""} for c in batch if MARKER in (c.get("body") or "")]
            if len(batch) < 100:
                return comments
            page += 1


def normalize(node) -> dict:
    """A GraphQL pull request as the plain dict the rest of the script uses; only marker comments kept."""
    def user(author):
        if not author:
            return {"login": None, "type": None}
        login = author["login"]
        if author["__typename"] == "Bot" and not login.endswith("[bot]"):
            login += "[bot]"
        return {"login": login, "type": author["__typename"]}
    return {"number": node["number"], "draft": node["isDraft"], "base": node["baseRefName"],
            "head_ref": node["headRefName"], "head": node["headRefOid"],
            "head_repo": (node.get("headRepository") or {}).get("nameWithOwner"),
            "author": user(node.get("author"))["login"],
            "labels": [label["name"] for label in node["labels"]["nodes"]],
            "comments": [{"id": int(c["fullDatabaseId"]), "user": user(c.get("author")), "body": c["body"] or ""}
                         for c in node["comments"]["nodes"] if MARKER in (c["body"] or "")]}


class Store:
    """A temporary blobless bare fetch of this repository's branches and pull refs; nothing checked out."""

    def __init__(self, path: str):
        self.path = path
        self.cache = {}

    def git(self, *args, stdin=None) -> str:
        env = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GIT_NO_LAZY_FETCH": "1",
               "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        result = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "--git-dir", self.path, *args],
                                input=stdin, capture_output=True, text=True, env=env, timeout=600)
        if result.returncode:
            raise RuntimeError(f"git {args[0]} failed: {result.stderr.strip()[:500]}")
        return result.stdout

    def fetch(self, url: str):
        subprocess.run(["git", "init", "-q", "--bare", self.path], check=True, capture_output=True)
        self.git("config", "remote.origin.url", url)
        self.git("config", "remote.origin.promisor", "true")
        self.git("config", "remote.origin.partialclonefilter", "blob:none")
        self.git("fetch", "-q", "--no-tags", "--filter=blob:none", "origin",
                 "+refs/heads/*:refs/heads/*", "+refs/pull/*/head:refs/pull/*/head")

    def refs(self) -> dict:
        out = self.git("for-each-ref", "--format=%(objectname) %(refname)", "refs/heads", "refs/pull")
        return {name: sha for sha, name in (line.split(" ", 1) for line in out.splitlines())}

    def graph(self, tips, main: str) -> dict:
        """Each commit reachable from `tips` but not from main, mapped to its parents; children first."""
        out = self.git("rev-list", "--topo-order", "--parents", "--stdin",
                       stdin="".join(f"{tip}\n" for tip in tips) + f"^{main}\n")
        return {commit: parents for commit, *parents in (line.split() for line in out.splitlines())}

    def touched(self, commits) -> set:
        """Files that `commits` change. A merge counts only for files that differ from all its parents
        (its conflict resolutions and new work), not for what it brings in from the merged branches."""
        if not commits:
            return set()
        out = self.git("diff-tree", "--stdin", "-r", "-c", "--name-only", "--no-renames",
                       stdin="".join(f"{c}\n" for c in commits))
        return {line for line in out.splitlines() if line and line not in commits}

    def changed(self, base, head) -> set:
        """Files changed between the merge base of `base` and `head` and `head`, as a PR diff shows them."""
        fork = self.git("merge-base", base, head).split()[0]
        return set(self.git("diff-tree", "-r", "--name-only", "--no-renames", fork, head).split("\n")) - {""}

    def blobs(self, commit, files) -> dict:
        """{path: blob} at `commit` for those of `files` that exist there."""
        if not files:
            return {}  # `ls-tree` with no paths would list every file
        out = self.git("ls-tree", "-r", "-z", commit, "--", *sorted(files))
        return {entry.split("\t", 1)[1]: entry.split()[2] for entry in out.split("\0") if entry}

    def landed(self, main, head, commits) -> bool:
        """Whether one PR's `commits` (newest first), as carried by the branch at `head`, are on main in
        content: `head` has main's version of every file they touch (the branch's diff against main no
        longer contains their change), or some first-parent main commit not behind them has the newest
        commit's version of all those files (the change landed, as by a squash merge)."""
        key = (main, head, tuple(commits))
        if key not in self.cache:
            files = self.touched(commits)
            if not files:
                self.cache[key] = True  # clean merges only: nothing of that PR's own
            else:
                on_main = self.blobs(main, files)
                want = self.blobs(commits[0], files)
                later = self.git("rev-list", "--first-parent", f"--max-count={MAX_MAIN}", main, f"^{commits[0]}",
                                 "--", *sorted(files)).split()
                self.cache[key] = (self.blobs(head, files) == on_main or want == on_main
                                   or any(self.blobs(m, files) == want for m in later))
        return self.cache[key]


def snapshot(pulls, refs):
    """(main tip, closed PR heads, base tips, open PRs to analyse) from the fetched refs.

    An open PR is analysed at its fetched pull ref. When that ref lags the API's head it is marked
    not `fresh`: it still owns its commits, but nothing is written to it until a later run.
    """
    main = refs[f"refs/heads/{MAIN}"]
    numbers = {pr["number"] for pr in pulls}
    closed = {int(m[1]): sha for name, sha in refs.items()
              if (m := PULL_REF.fullmatch(name)) and int(m[1]) not in numbers}
    analysed = [{**pr, "head": refs[f"refs/pull/{pr['number']}/head"],
                 "fresh": refs[f"refs/pull/{pr['number']}/head"] == pr["head"]}
                for pr in pulls if f"refs/pull/{pr['number']}/head" in refs]
    bases = {pr["base"]: refs[f"refs/heads/{pr['base']}"] for pr in pulls
             if pr["base"] != MAIN and f"refs/heads/{pr['base']}" in refs}
    return main, closed, bases, analysed


def reach(graph, tip) -> frozenset:
    """Commits reachable from `tip` and not from main (the graph holds exactly those)."""
    seen, todo = set(), [tip]
    while todo:
        commit = todo.pop()
        if commit in graph and commit not in seen:
            seen.add(commit)
            todo.extend(graph[commit])
    return frozenset(seen)


def analyze(pulls, closed, bases, graph, repository, landed=None) -> dict:
    """Findings per open PR (see the module docstring). `landed(head, commits)` says whether one PR's
    commits, newest first, are on main in content as carried by the branch at `head`; without it
    nothing counts as landed."""
    landed = landed or (lambda head, commits: False)
    owners = ([{"number": pr["number"], "open": True, "head": pr["head"]} for pr in pulls]
              + [{"number": n, "open": False, "head": sha} for n, sha in sorted(closed.items())]
              + [{"number": None, "branch": b, "open": False, "head": sha} for b, sha in sorted(bases.items())])
    for owner in owners:
        owner["commits"] = reach(graph, owner["head"])
    containing = defaultdict(list)
    for index, owner in enumerate(owners):
        for commit in owner["commits"]:
            containing[commit].append(index)

    def rank(index):
        owner = owners[index]
        return owner["number"] is None, owner["number"] or 0, owner.get("branch") or ""

    def below(lower, upper):
        return owners[lower]["head"] != owners[upper]["head"] and owners[lower]["head"] in owners[upper]["commits"]

    memo = {}

    def owner_of(commit):
        candidates = tuple(containing[commit])
        if candidates not in memo:
            nearest = [i for i in candidates if not any(below(j, i) for j in candidates if j != i)]
            memo[candidates] = min(nearest or candidates, key=rank)
        return memo[candidates]

    order = {commit: k for k, commit in enumerate(graph)}

    def carried(commits, number, head):
        """{open PR: its commits among `commits`, newest first} for open PRs other than `number`,
        leaving out a PR whose change, as carried by the branch at `head`, is on main in content."""
        shares = defaultdict(list)
        for commit in sorted(commits, key=order.__getitem__):
            owner = owners[owner_of(commit)]
            if owner["open"] and owner["number"] != number:
                shares[owner["number"]].append(commit)
        return {q: shared for q, shared in shares.items() if not landed(head, shared)}

    own = {pr["number"]: [c for c in owners[i]["commits"] if owner_of(c) == i] for i, pr in enumerate(pulls)}
    everything = {pr["number"]: carried(owners[i]["commits"], pr["number"], pr["head"]) for i, pr in enumerate(pulls)}

    def direct(parents):
        """The parents not reached through another of them (one carries the other, not vice versa)."""
        return [q for q in parents if not any(q in everything[r] and r not in everything[q]
                                              for r in parents if r != q)] or list(parents)

    by_number = {pr["number"]: pr for pr in pulls}
    findings = {}
    for index, pr in enumerate(pulls):
        mine = owners[index]["commits"]
        base_tip = bases.get(pr["base"]) if pr["base"] != MAIN else None
        in_base = reach(graph, base_tip) if base_tip else frozenset()
        parent = next((q["number"] for q in pulls if pr["base"] != MAIN and q["head_ref"] == pr["base"]
                       and q["head_repo"] == repository and q["number"] != pr["number"]), None)
        extra = {q: shared for q, shared in carried(mine - in_base, pr["number"], pr["head"]).items() if q != parent}
        if pr["base"] == MAIN:
            kind, shares = ("bundle", extra) if extra else (None, {})
        elif extra:
            kind, shares = "extra", extra
        else:
            shares = {parent: []} if parent else carried(in_base, pr["number"], pr["head"])
            kind = "multi" if parent is None and len(direct(shares)) >= 2 else "single" if shares else None
        if kind is None:
            continue
        first = direct(shares)
        entries = []
        for q in sorted(shares):
            other = by_number[q]
            evidence = ("same" if other["head"] == pr["head"] else "head" if other["head"] in mine else "partial")
            entries.append({"number": q, "head_ref": other["head_ref"], "head_repo": other["head_repo"],
                            "head": other["head"], "commits": shares[q], "total": len(own[q]),
                            "evidence": evidence, "direct": q in first,
                            "same_author": bool(pr["author"]) and pr["author"] == other["author"],
                            "same_repo": bool(pr["head_repo"]) and pr["head_repo"] == other["head_repo"]})
        findings[pr["number"]] = {"number": pr["number"], "kind": kind, "base": pr["base"], "parent": parent,
                                  "parents": entries, "own": own[pr["number"]]}
    return findings


def branch(entry, repository) -> str:
    if entry["head_repo"] == repository or not entry["head_repo"]:
        return entry["head_ref"]
    return f"{entry['head_repo'].split('/')[0]}:{entry['head_ref']}"


def describe(entry, repository) -> str:
    count, total = len(entry["commits"]), entry["total"]
    shas = ", ".join(f"`{c[:7]}`" for c in entry["commits"][:SHOWN])
    more = f" and {count - SHOWN} more" if count > SHOWN else ""
    what = ("its only commit" if total == 1 else f"all {total} of its commits") if count == total \
        else f"{count} of its {total} commits"
    why = {"same": "this PR has the same head commit",
           "head": f"its current head `{entry['head'][:7]}` is in this branch",
           "partial": "its current head is not in this branch"}[entry["evidence"]]
    fork = entry["head_repo"] not in (None, repository)
    hint = {(True, True): "same author and fork" if fork else "same author", (True, False): "same author",
            (False, True): "same fork" if fork else ""}.get((entry["same_author"], entry["same_repo"]), "")
    label = f"`{branch(entry, repository)}`" + (f", {hint}" if hint else "")
    return f"#{entry['number']} ({label}): {what} ({shas}{more}); {why}"


def verb(count, one, many) -> str:
    return one if count == 1 else many


def plural(count, noun) -> str:
    return f"{count} {noun}{'' if count == 1 else 's'}"


def numbers(entries) -> str:
    return ", ".join(f"#{e['number']}" for e in entries)


def render(finding, repository) -> str:
    """The comment for a `bundle`, `extra` or `multi` finding: what the history shows and a next step.
    Neutral by design; it names no people, so it notifies nobody."""
    direct = [e for e in finding["parents"] if e["direct"]]
    through = [e for e in finding["parents"] if not e["direct"]]
    guide = f"https://github.com/{repository}/blob/main/CONTRIBUTING.md#stacked-prs"
    others = "other open PRs" if len(finding["parents"]) > 1 else "another open PR"
    if finding["kind"] == "bundle":
        intro = f"this PR targets `main` and appears to carry commits from {others}:"
    elif finding["kind"] == "extra":
        intro = (f"this PR targets `{finding['base']}` and, beyond that branch, appears to carry commits from "
                 f"{others}:")
    else:
        intro = f"this PR targets `{finding['base']}`, which appears to combine commits from several open PRs:"
    lines = [MARKER, f"**Stack check:** {intro}", ""]
    lines += [f"- {describe(e, repository)}" for e in direct]
    if through:
        via = f"#{direct[0]['number']}" if len(direct) == 1 else "those"
        lines += ["", f"<details><summary>Through {via}, it also appears to carry commits from {len(through)} more "
                  f"open PR{'s' if len(through) > 1 else ''}: {numbers(through)}</summary>", ""]
        lines += [f"- #{e['number']} (`{branch(e, repository)}`): {len(e['commits'])} commit"
                  f"{'s' if len(e['commits']) > 1 else ''}" for e in through]
        lines += ["", "</details>"]
    files = finding.get("files")
    if files:
        against = "`main`" if finding["kind"] == "bundle" else f"`{finding['base']}`"
        carried = files["carried"]
        text = (f"Against {against}, this PR changes {plural(files['total'], 'file')}. Its own commits touch "
                f"{files['own']} of them; {carried} more {verb(carried, 'is', 'are')} touched only by the commits "
                f"it appears to carry from other open PRs")
        if files["same"]:
            text += (f"; {files['same']} {verb(files['same'], 'is', 'are')} already identical on {against} and "
                     f"{verb(files['same'], 'drops', 'drop')} out of the diff once {against} is merged in")
        if files["other"]:
            text += f"; {files['other']} {verb(files['other'], 'comes', 'come')} from elsewhere in its history"
        lines += ["", text + "."]
    lines.append("")
    if finding["kind"] == "multi":
        lines.append(f"Building on several open PRs at once is discouraged for new work. A stack like this one "
                     f"drains as {numbers(direct)} land, and a maintainer retargets this PR when one parent (or none) "
                     f"is left; no action is needed here.")
    elif len(direct) == 1:
        q, ref = direct[0]["number"], direct[0]["head_ref"]
        onto = "" if finding["kind"] == "bundle" else f" instead of `{finding['base']}`"
        if direct[0]["head_repo"] in (None, repository):
            lines.append(f"Suggested next step: if this PR depends on #{q}, target #{q}'s branch (`{ref}`){onto} and "
                         f"name #{q} in the description, so the diff shows only this PR's own change. Otherwise, wait "
                         f"for #{q} to land and then merge `main`.")
        else:
            lines.append(f"Suggested next step: #{q}'s branch is in a fork, so it cannot be a base here. If this PR "
                         f"depends on #{q}, wait for it to land and then merge `main`; the diff then shows only this "
                         f"PR's own change.")
    else:
        here = [e for e in direct if e["head_repo"] in (None, repository)]
        forks = [e for e in direct if e not in here]
        step = (f"Suggested next step: if this PR needs several of these ({numbers(direct)}), wait for them to land "
                f"and then merge `main`; the diff then shows only this PR's own change.")
        if here:
            step += (f" If it depends on just one of {numbers(here)}, target that PR's branch and name it in the "
                     f"description.")
        if forks:
            step += f" Branches in forks ({numbers(forks)}) cannot be bases here."
        lines.append(step)
    guess = (" Commits found in two PRs whose heads do not contain each other are attributed to the older PR."
             if any(e["evidence"] == "partial" for e in finding["parents"]) else "")
    lines += ["", "Shared Git history shows where to look, but it cannot always tell which PR depends on which." + guess
              + " If this looks wrong, say so here. This comment is updated automatically and never closes "
              f"anything; see [Stacked PRs]({guide})."]
    return "\n".join(lines)


def trusted(comment) -> bool:
    user = comment.get("user") or {}
    return user.get("login") == BOT and user.get("type") == "Bot"


def same(a: str, b: str) -> bool:
    return a.replace("\r\n", "\n").strip() == b.replace("\r\n", "\n").strip()


def plan(pulls, findings, repository) -> list:
    """The writes that bring each fresh open PR's marker comment and `stacked` label up to date."""
    actions = []
    for pr in sorted(pulls, key=lambda p: p["number"]):
        if not pr.get("fresh", True):
            continue
        number, finding = pr["number"], findings.get(pr["number"])
        body = render(finding, repository) if finding and finding["kind"] != "single" else None
        mine = sorted((c for c in pr["comments"] if trusted(c) and MARKER in c["body"]), key=lambda c: c["id"])
        if body is not None and not mine:
            actions.append({"op": "create", "pr": number, "body": body})
        elif mine:
            wanted = RESOLVED if body is None else body
            if not same(mine[0]["body"], wanted):
                actions.append({"op": "update", "pr": number, "id": mine[0]["id"], "body": wanted})
            actions += [{"op": "delete", "pr": number, "id": c["id"]} for c in mine[1:]]
        if pr["base"] != MAIN and LABEL not in pr["labels"]:
            actions.append({"op": "label", "pr": number})
    return actions


def execute(api, actions, limit=MAX_WRITES):
    """Apply at most `limit` writes in order; (done, failed, deferred)."""
    done, failed = [], []
    for action in actions[:limit]:
        try:
            if action["op"] == "create":
                api.write("POST", f"/issues/{action['pr']}/comments", {"body": action["body"]})
            elif action["op"] == "update":
                api.write("PATCH", f"/issues/comments/{action['id']}", {"body": action["body"]})
            elif action["op"] == "delete":
                api.write("DELETE", f"/issues/comments/{action['id']}")
            else:
                api.write("POST", f"/issues/{action['pr']}/labels", {"labels": [LABEL]})
            done.append(action)
        except urllib.error.HTTPError as error:
            failed.append((action, error.code))
    return done, failed, actions[limit:]


def describe_action(action) -> str:
    resolved = action.get("body") == RESOLVED
    return {"create": f"create the comment on #{action['pr']}",
            "update": f"{'resolve' if resolved else 'update'} the comment on #{action['pr']}",
            "delete": f"delete a duplicate comment on #{action['pr']}",
            "label": f"add the `{LABEL}` label to #{action['pr']}"}[action["op"]]


KINDS = {"bundle": "PRs against main that appear to carry other open PRs' commits",
         "extra": "Stacked PRs that appear to carry other open PRs' commits beyond their base",
         "multi": "Stacked PRs on a base that combines several open PRs",
         "single": "Single-parent stacks (no comment)"}


def report(pulls, findings, actions, main, unfetched=()) -> str:
    lines = [f"Stack check at main {main[:7]}: {len(pulls)} open PRs analysed."]
    for kind, title in KINDS.items():
        found = [f for n, f in sorted(findings.items()) if f["kind"] == kind]
        lines.append(f"{title}: {len(found)}")
        for f in found:
            if kind == "single" and f["parent"]:
                lines.append(f"  #{f['number']}: targets #{f['parent']}'s branch {f['base']}")
                continue
            parents = ", ".join(f"#{e['number']}" + ("" if e["direct"] else " (through another)") for e in f["parents"])
            lines.append(f"  #{f['number']} ({f['base']}): {parents}")
    stale = [pr["number"] for pr in pulls if not pr.get("fresh", True)]
    if stale:
        lines.append("Pull refs not yet at the API head (left alone this run): " + ", ".join(f"#{n}" for n in stale))
    if unfetched:
        lines.append("No pull ref yet (not analysed): " + ", ".join(f"#{n}" for n in unfetched))
    lines.append(f"Writes: {len(actions)}")
    lines += [f"  {describe_action(a)}" for a in actions]
    return "\n".join(lines)


def inspect(pulls, store, repository):
    """(main tip, analysed PRs, findings) from the fetched store."""
    main_tip, closed, bases, analysed = snapshot(pulls, store.refs())
    tips = [pr["head"] for pr in analysed] + list(closed.values()) + list(bases.values())
    graph = store.graph(tips, main_tip)
    findings = analyze(analysed, closed, bases, graph, repository,
                       landed=lambda head, commits: store.landed(main_tip, head, commits))
    heads = {pr["number"]: pr["head"] for pr in analysed}
    for finding in findings.values():
        if finding["kind"] in ("bundle", "extra"):
            base = main_tip if finding["kind"] == "bundle" else bases[finding["base"]]
            head = heads[finding["number"]]
            total = store.changed(base, head)
            own = total & store.touched(finding["own"])
            carried = total & store.touched([c for e in finding["parents"] for c in e["commits"]]) - own
            rest = total - own - carried
            on_base = store.blobs(base, rest)
            same = {f for f, blob in store.blobs(head, rest).items() if on_base.get(f) == blob}
            same |= {f for f in rest if f not in on_base} - set(store.blobs(head, rest))  # deleted on both
            finding["files"] = {"total": len(total), "own": len(own), "carried": len(carried),
                                "same": len(same), "other": len(rest - same)}
    return main_tip, analysed, findings


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Advisory stack check (see the module docstring).")
    parser.add_argument("--apply", action="store_true", help="write comments and labels (default: dry run)")
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY"), help="OWNER/NAME")
    parser.add_argument("--bodies", action="store_true", help="also print each comment body")
    args = parser.parse_args(argv)
    token = os.environ.get("GITHUB_TOKEN")
    if not args.repo or not token:
        print("stack_check.py needs --repo (or GITHUB_REPOSITORY) and GITHUB_TOKEN", file=sys.stderr)
        return 2
    api = GitHub(args.repo, token)
    pulls = api.open_pulls()
    with tempfile.TemporaryDirectory(prefix="stack-check-") as scratch:
        store = Store(os.path.join(scratch, "store.git"))
        store.fetch(f"https://github.com/{args.repo}.git")
        main_tip, analysed, findings = inspect(pulls, store, args.repo)
    actions = plan(analysed, findings, args.repo)
    unfetched = sorted({pr["number"] for pr in pulls} - {pr["number"] for pr in analysed})
    text = report(analysed, findings, actions, main_tip, unfetched)
    if args.bodies:
        text += "".join(f"\n\n--- #{a['pr']} ({a['op']}) ---\n{a['body']}" for a in actions if "body" in a)
    status = 0
    if args.apply:
        done, failed, deferred = execute(api, actions)
        text += f"\nApplied {len(done)} writes; {len(deferred)} wait for the next run."
        for action, code in failed:
            text += f"\nFAILED ({code}): {describe_action(action)}"
        status = 1 if failed else 0
    else:
        text += "\nDry run: nothing was written."
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
            summary.write(f"```\n{text}\n```\n")
    return status


if __name__ == "__main__":
    sys.exit(main())
