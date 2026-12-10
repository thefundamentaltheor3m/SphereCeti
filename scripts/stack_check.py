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
  - `single`: any other stacked PR.
- Output: a comment only where it changes what a reviewer would do, that is for `bundle` and
  `extra`. With up to SMALL carried PRs it leads with their work (the files of the diff they touch)
  and the order to land them; a bigger bundle gets the list in a collapsible block. Every comment
  accounts for each file of the diff. `multi` and `single` PRs only get the `stacked` label if they
  lack it (the labeler's own rule: the base is not main); such stacks drain on their own.
- One comment per PR, by github-actions[bot], whose first line carries MARKER and a digest of its
  evidence. It is rewritten only when that digest changes, so an unchanged sweep writes nothing,
  and it becomes a short resolved note when the finding goes away. Duplicates are deleted. No new
  comment is started on a PR where a maintainer other than its author has already raised stacking.

Shared ancestry shows where to look but cannot always tell which PR depends on which, so the
comments say "appears to". Same author and same head repository are reported as hints only.

Usage: stack_check.py [--apply] [--repo OWNER/NAME] [--bodies]. Without --apply it prints what it
would write and writes nothing. GITHUB_TOKEN must be set; for a local dry run use `gh auth token`.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

MARKER = "<!-- sphereceti-stack-check:v1"  # the first line ends with ` evidence=<digest> -->`
EVIDENCE = re.compile(r"<!-- sphereceti-stack-check:v1 evidence=([0-9a-f]{16}|resolved) -->")
BOT = "github-actions[bot]"
LABEL = "stacked"
MAIN = "main"
API = "https://api.github.com"
MAX_READS = 20   # GraphQL pages and REST comment pages per run
MAX_WRITES = 30  # comments created, edited or deleted and labels added per run; the rest wait
MAX_MAIN = 20    # main commits examined per landed-content question, besides main's tip
SHOWN = 5        # commits named per parent
FILES = 3        # files named per parent
SMALL = 5        # up to this many carried PRs, the comment leads with the order to land them
MAINTAINERS = ("OWNER", "MEMBER", "COLLABORATOR")
NOTE = re.compile(r"\bstack", re.I)  # a maintainer's comment that already raises stacking
PULL_REF = re.compile(r"refs/pull/(\d+)/head")
RESOLVED = (f"{MARKER} evidence=resolved -->\n**Stack check: resolved.** This PR's diff no longer appears to "
            "include another open PR's work.")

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
        comments(first: 100) {
          totalCount nodes { fullDatabaseId authorAssociation author { __typename login } body }
        }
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
                long = node["comments"]["totalCount"] > len(node["comments"]["nodes"])
                pulls.append(normalize(node, self.all_comments(node["number"]) if long else None))
            if not page["pageInfo"]["hasNextPage"]:
                return pulls
            after = page["pageInfo"]["endCursor"]

    def all_comments(self, number):
        comments, page = [], 1
        while True:
            batch = self.read("GET", f"{API}/repos/{self.repository}/issues/{number}/comments?per_page=100&page={page}")
            comments += [{"id": c["id"], "user": {"login": (c.get("user") or {}).get("login"),
                                                  "type": (c.get("user") or {}).get("type")},
                          "association": c.get("author_association"), "body": c.get("body") or ""} for c in batch]
            if len(batch) < 100:
                return comments
            page += 1


def normalize(node, comments=None) -> dict:
    """A GraphQL pull request as the plain dict the rest of the script uses. Of its comments it keeps
    only this check's markers, and whether a maintainer other than the author already raised stacking."""
    def user(author):
        if not author:
            return {"login": None, "type": None}
        login = author["login"]
        if author["__typename"] == "Bot" and not login.endswith("[bot]"):
            login += "[bot]"
        return {"login": login, "type": author["__typename"]}
    if comments is None:
        comments = [{"id": int(c["fullDatabaseId"]), "user": user(c.get("author")),
                     "association": c.get("authorAssociation"), "body": c["body"] or ""}
                    for c in node["comments"]["nodes"]]
    author = user(node.get("author"))["login"]
    return {"number": node["number"], "draft": node["isDraft"], "base": node["baseRefName"],
            "head_ref": node["headRefName"], "head": node["headRefOid"],
            "head_repo": (node.get("headRepository") or {}).get("nameWithOwner"), "author": author,
            "labels": [label["name"] for label in node["labels"]["nodes"]],
            "comments": [{key: c[key] for key in ("id", "user", "body")} for c in comments if MARKER in c["body"]],
            "noted": any(noted(c, author) for c in comments)}


def noted(comment, author) -> bool:
    """A maintainer's own comment (not the PR author's, not a bot's, not a tool record) about stacking."""
    user = comment.get("user") or {}
    body = comment.get("body") or ""
    return (comment.get("association") in MAINTAINERS and user.get("type") == "User" and user.get("login") != author
            and "<!--sphereceti-" not in body and "<!-- sphereceti-" not in body and bool(NOTE.search(body)))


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

    def touched_by(self, commits) -> dict:
        """{commit: files it changes}, as `touched` counts them."""
        out = self.git("diff-tree", "--stdin", "-r", "-c", "--name-only", "--no-renames",
                       stdin="".join(f"{c}\n" for c in commits)) if commits else ""
        result, current = {c: set() for c in commits}, None
        for line in out.splitlines():
            if line in result:
                current = line
            elif line and current:
                result[current].add(line)
        return result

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
        listed = {c for shared in shares.values() for c in shared}
        sources = {}  # the counted commits that are neither this PR's own nor a listed parent's, and why
        for commit in (mine - in_base) - listed:
            other = owners[owner_of(commit)]
            if other is not owners[index]:
                sources[commit] = (f"the `{other['branch']}` branch" if other["number"] is None
                                   else f"closed #{other['number']}" if not other["open"]
                                   else f"#{other['number']}, whose change is on `main`")
        findings[pr["number"]] = {"number": pr["number"], "kind": kind, "base": pr["base"], "parent": parent,
                                  "parents": entries, "own": own[pr["number"]], "sources": sources,
                                  "order": landing_order(sorted(shares), everything)}
    return findings


def landing_order(numbers, carries) -> list:
    """`numbers` with each PR after the PRs it carries (`carries[n]`), else oldest first."""
    order, left = [], list(numbers)
    while left:
        ready = [n for n in left if not any(m in carries.get(n, {}) and n not in carries.get(m, {})
                                            for m in left if m != n)] or left
        order.append(min(ready))
        left.remove(order[-1])
    return order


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


def plural(count, noun) -> str:
    return f"{count} {noun}{'' if count == 1 else 's'}"


def numbers(entries) -> str:
    names = [f"#{e['number']}" for e in entries]
    return names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]


def listing(items, limit, also=()) -> str:
    shown = ", ".join(f"`{item}`" + (" (also changed here)" if item in also else "") for item in items[:limit])
    return shown + (f" and {len(items) - limit} more" if len(items) > limit else "")


def digest(finding) -> str:
    """A short digest of everything the comment reports, so an unchanged finding is never rewritten."""
    evidence = {"kind": finding["kind"], "base": finding["base"], "order": finding["order"],
                "parents": [{k: e.get(k) for k in ("number", "head_ref", "head_repo", "commits", "total", "evidence",
                                                   "direct", "files")} for e in finding["parents"]],
                "files": finding.get("files")}
    return hashlib.sha256(json.dumps(evidence, sort_keys=True).encode()).hexdigest()[:16]


def breakdown(finding) -> list:
    """Lines accounting for every file in the PR's diff; the counts sum to the total."""
    files = finding.get("files")
    if not files:
        return []
    against = "`main`" if finding["kind"] == "bundle" else f"`{finding['base']}`"
    lines = ["", f"Against {against}, this PR changes {plural(files['total'], 'file')}:"]
    if files["own"]:
        lines.append(f"- {files['own']} touched by its own commits;")
    if files["carried"]:
        names = numbers([{"number": q} for q in finding["order"]]) if len(finding["order"]) <= SMALL else ""
        lines.append(f"- {files['carried']} touched only by the commits it appears to carry from "
                     f"{names or 'other open PRs'};")
    if files["same"]:
        lines.append(f"- {files['same']} already identical on {against}, which drop out of the diff once {against} "
                     f"is merged in;")
    for reason, names in files["other"].items():  # every file not counted above, named
        lines.append(f"- {len(names)} from commits of {reason} rather than an open PR, in a version that differs "
                     f"from {against}'s: {listing(names, len(names))};")
    lines[-1] = lines[-1][:-1] + "."
    return lines


def render(finding, repository, evidence=None) -> str:
    """The comment for a `bundle` or `extra` finding: what the reviewer gets in the diff and in what
    order to land it. Neutral by design; it names no people, so it notifies nobody."""
    evidence = evidence or digest(finding)
    entries = {e["number"]: e for e in finding["parents"]}
    order = [entries[q] for q in finding["order"]]
    direct = [e for e in order if e["direct"]]
    guide = f"https://github.com/{repository}/blob/main/CONTRIBUTING.md#stacked-prs"
    beyond = "" if finding["kind"] == "bundle" else f" beyond `{finding['base']}`"
    lines = [f"{MARKER} evidence={evidence} -->"]
    if len(order) <= SMALL:
        mine = (finding.get("files") or {}).get("own_files", ())
        works = [f"#{e['number']}'s work" + (f" ({listing(e['files'], FILES, mine)})" if e.get("files") else "")
                 for e in order]
        work = works[0] if len(works) == 1 else ", ".join(works[:-1]) + " and " + works[-1]
        sequence = (f"#{order[0]['number']}" if len(order) == 1
                    else "these first, in this order: " + numbers(order) + ";")
        if finding["kind"] == "bundle":
            step = (f"Review and land {sequence}{' first,' if len(order) == 1 else ''} then merge `main` into this "
                    f"PR; its diff will then show only its own change.")
            if len(direct) == 1 and direct[0]["head_repo"] in (None, repository):
                q = direct[0]["number"]
                step += f" Or target #{q}'s branch (`{direct[0]['head_ref']}`) and name #{q} in the description."
        else:
            step = (f"If this PR needs that work, review and land {sequence}{' first,' if len(order) == 1 else ''} "
                    f"and merge `main` into `{finding['base']}`; otherwise drop those commits from this PR.")
        lines += [f"**Stack check:** this PR's diff{beyond} appears to include {work}. {step}", "",
                  "Shared commits:"]
        lines += [f"- {describe(e, repository)}" for e in order]
    else:
        through = [e for e in order if not e["direct"]]
        lines += [f"**Stack check:** this PR's diff{beyond} appears to include the work of "
                  f"{plural(len(order), 'other open PR')}. It carries these directly:", ""]
        lines += [f"- {describe(e, repository)}" for e in direct]
        via = f"#{direct[0]['number']}" if len(direct) == 1 else "those"
        lines += ["", f"<details><summary>Through {via}, it also carries commits from {len(through)} more: "
                  f"{numbers(through)}</summary>", ""]
        lines += [f"- #{e['number']} (`{branch(e, repository)}`): {plural(len(e['commits']), 'commit')}"
                  for e in through]
        lines += ["", "</details>", "",
                  f"Suggested next step: wait for {numbers(direct)} to land, then merge `main` into this PR; its "
                  f"diff will then show only its own change."]
    lines += breakdown(finding)
    guess = (" Commits found in two PRs whose heads do not contain each other are attributed to the older PR."
             if any(e["evidence"] == "partial" for e in finding["parents"]) else "")
    lines += ["", "Found from shared Git history, which cannot always tell which PR depends on which." + guess
              + " If this looks wrong, say so here. This comment is updated automatically and never closes "
              f"anything; see [Stacked PRs]({guide})."]
    return "\n".join(lines)


def trusted(comment) -> bool:
    user = comment.get("user") or {}
    return user.get("login") == BOT and user.get("type") == "Bot"


def recorded(body: str):
    """The evidence digest a marker comment was written for (`resolved` for the resolved note)."""
    match = EVIDENCE.search(body or "")
    return match[1] if match else None


def commented(finding) -> bool:
    """Whether a finding gets a comment: only where it changes what a reviewer would do."""
    return bool(finding) and finding["kind"] in ("bundle", "extra")


def plan(pulls, findings, repository) -> list:
    """The writes that bring each fresh open PR's marker comment and `stacked` label up to date.

    A comment is rewritten only when the digest of its evidence changes, so a sweep that finds the
    same evidence writes nothing. Where a maintainer has already raised stacking on the PR, no new
    comment is started (an existing one is still kept up to date)."""
    actions = []
    for pr in sorted(pulls, key=lambda p: p["number"]):
        if not pr.get("fresh", True):
            continue
        number, finding = pr["number"], findings.get(pr["number"])
        mine = sorted((c for c in pr["comments"] if trusted(c) and MARKER in c["body"]), key=lambda c: c["id"])
        if commented(finding):
            evidence = digest(finding)
            wanted = None if pr.get("noted") and not mine else (evidence, render(finding, repository, evidence))
        else:
            wanted = ("resolved", RESOLVED) if mine else None
        if wanted and not mine:
            actions.append({"op": "create", "pr": number, "body": wanted[1]})
        elif wanted:
            if recorded(mine[0]["body"]) != wanted[0]:
                actions.append({"op": "update", "pr": number, "id": mine[0]["id"], "body": wanted[1]})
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


KINDS = {"bundle": "PRs against main whose diff appears to include other open PRs' work (comment)",
         "extra": "Stacked PRs whose diff appears to include other open PRs' work beyond their base (comment)",
         "multi": "Stacked PRs on a base that combines several open PRs (label only)",
         "single": "Single-parent stacks (label only)"}


def report(pulls, findings, actions, main, unfetched=()) -> str:
    lines = [f"Stack check at main {main[:7]}: {len(pulls)} open PRs analysed."]
    quiet = {pr["number"] for pr in pulls if pr.get("noted") and not any(trusted(c) for c in pr["comments"])}
    for kind, title in KINDS.items():
        found = [f for n, f in sorted(findings.items()) if f["kind"] == kind]
        lines.append(f"{title}: {len(found)}")
        for f in found:
            if kind == "single" and f["parent"]:
                lines.append(f"  #{f['number']}: targets #{f['parent']}'s branch {f['base']}")
                continue
            entries = {e["number"]: e for e in f["parents"]}
            parents = ", ".join(f"#{q}" + ("" if entries[q]["direct"] else " (through another)") for q in f["order"])
            note = " [quiet: a maintainer already raised stacking]" if commented(f) and f["number"] in quiet else ""
            lines.append(f"  #{f['number']} ({f['base']}): {parents}{note}")
    stale = [pr["number"] for pr in pulls if not pr.get("fresh", True)]
    if stale:
        lines.append("Pull refs not yet at the API head (left alone this run): " + ", ".join(f"#{n}" for n in stale))
    if unfetched:
        lines.append("No pull ref yet (not analysed): " + ", ".join(f"#{n}" for n in unfetched))
    lines.append(f"Writes: {len(actions)}")
    lines += [f"  {describe_action(a)}" for a in actions]
    return "\n".join(lines)


def account(finding, store, base, head):
    """Attach to a finding the files of its diff against `base`, each counted once: touched by the
    PR's own commits, else by a listed parent's commits, else identical on `base` (the diff is behind
    it), else named with the closed PR or branch whose commits brought it in. Each parent also lists
    the diff's files its commits touch that no parent landing before it touches."""
    total = store.changed(base, head)
    own = total & store.touched(finding["own"])
    carried, seen = set(), set()
    for q in finding["order"]:
        entry = next(e for e in finding["parents"] if e["number"] == q)
        touched = total & store.touched(entry["commits"])
        entry["files"] = sorted(touched - seen)
        seen |= touched
        carried |= touched
    carried -= own
    rest = total - own - carried
    on_base, on_head = store.blobs(base, rest), store.blobs(head, rest)
    same = {f for f in rest if on_base.get(f) == on_head.get(f)}  # including deleted on both
    by_commit = store.touched_by(sorted(finding["sources"]))
    other = defaultdict(list)
    for name in sorted(rest - same):
        reasons = sorted({finding["sources"][c] for c, files in by_commit.items() if name in files})
        other[" and ".join(reasons) if reasons else "merges in its history"].append(name)
    finding["files"] = {"total": len(total), "own": len(own), "carried": len(carried), "same": len(same),
                        "other": dict(sorted(other.items())), "own_files": sorted(own)}


def inspect(pulls, store, repository):
    """(main tip, analysed PRs, findings) from the fetched store."""
    main_tip, closed, bases, analysed = snapshot(pulls, store.refs())
    tips = [pr["head"] for pr in analysed] + list(closed.values()) + list(bases.values())
    graph = store.graph(tips, main_tip)
    findings = analyze(analysed, closed, bases, graph, repository,
                       landed=lambda head, commits: store.landed(main_tip, head, commits))
    heads = {pr["number"]: pr["head"] for pr in analysed}
    for finding in findings.values():
        if commented(finding):
            base = main_tip if finding["kind"] == "bundle" else bases.get(finding["base"], main_tip)
            account(finding, store, base, heads[finding["number"]])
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
