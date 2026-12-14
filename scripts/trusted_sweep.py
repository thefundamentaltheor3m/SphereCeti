#!/usr/bin/env python3
"""Start trusted builds and keep PR labels current, which `pull_request_target` no longer does.

Since 2026-12-02 GitHub blocks `pull_request_target` workflows on public repositories unless an
Actions policy allows them, so `pr-build.yml` (Trusted candidate) no longer runs when a PR is pushed,
and the former `area-labels.yml` never ran. Run by .github/workflows/trusted-sweep.yml on a schedule,
from the default branch, with the job's GITHUB_TOKEN:

- `refresh` dispatches pr-build.yml's existing refresh mode (`workflow_dispatch` on main) for each
  open, non-draft PR against main whose current head has no trusted-build status, at most once per
  head. The refresh runs main's workflow and tooling, resolves the PR from the API and checks the
  head itself; the dispatch inputs are only a request. Nothing here reads or runs PR code.
- `labels [--dry-run]` brings every open PR's labels up to date (see `label_plan`): the area labels
  of .github/labeler.yml, evaluated as actions/labeler v7 does with `sync-labels`, and `stacked`
  from the PR's base branch. One GraphQL query lists every open PR with its base, labels and files.

When an Actions policy allows `pull_request_target` again, pushes get their trusted run directly,
the head then has a run or a status, and the sweep dispatches nothing.
"""
from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

WORKFLOW = "pr-build.yml"
MAX_DISPATCHES = 10  # per sweep; the rest wait for the next one
RUN_WINDOW_DAYS = 7  # how far back earlier trusted runs are looked up
HEAD = re.compile(r"[0-9a-f]{40}")
MAIN = "main"
STACKED = "stacked"
LABELER = Path(__file__).resolve().parents[1] / ".github/labeler.yml"
MAX_LABEL_WRITES = 60  # label additions and removals per sweep; the rest wait for the next


class GitHub:
    """Minimal REST client for the job token; every failure stops the job visibly."""
    def __init__(self, repository: str, token: str):
        self.repository = repository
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

    def graphql(self, query, variables):
        data, _ = self.request("POST", "https://api.github.com/graphql", {"query": query, "variables": variables})
        if not isinstance(data, dict) or data.get("errors") or not isinstance(data.get("data"), dict):
            raise RuntimeError(f"GraphQL query failed: {json.dumps((data or {}).get('errors'))[:500]}")
        return data["data"]

    def open_pulls_with_files(self):
        """Every open PR as {number, base, labels, files}: one GraphQL page per 50 PRs. A PR with more
        than 100 files is completed from the REST file list, as actions/labeler reads it."""
        owner, name = self.repository.split("/", 1)
        pulls, after = [], None
        while True:
            page = self.graphql(PULLS_QUERY, {"owner": owner, "name": name, "after": after})
            connection = page["repository"]["pullRequests"]
            for node in connection["nodes"]:
                files = node.get("files")
                if files is None or files["pageInfo"]["hasNextPage"]:
                    paths = [f["filename"] for f in self.pages(f"/pulls/{node['number']}/files?per_page=100")]
                else:
                    paths = [f["path"] for f in files["nodes"]]
                pulls.append({"number": node["number"], "base": node["baseRefName"],
                              "labels": {label["name"] for label in node["labels"]["nodes"]}, "files": paths})
            if not connection["pageInfo"]["hasNextPage"]:
                return pulls
            after = connection["pageInfo"]["endCursor"]

    def label_events(self, number):
        """The PR's latest base changes and label additions, oldest first."""
        owner, name = self.repository.split("/", 1)
        page = self.graphql(TIMELINE_QUERY, {"owner": owner, "name": name, "number": number})
        return page["repository"]["pullRequest"]["timelineItems"]["nodes"]

    def add_labels(self, number, labels):
        self.request("POST", f"/issues/{number}/labels", {"labels": labels})

    def remove_label(self, number, label):
        try:
            self.request("DELETE", f"/issues/{number}/labels/{urllib.parse.quote(label, safe='')}")
        except urllib.error.HTTPError as error:
            if error.code != 404:  # already gone, for example removed by hand meanwhile
                raise


PULLS_QUERY = """query($owner: String!, $name: String!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 50, after: $after) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        baseRefName
        labels(first: 100) { nodes { name } }
        files(first: 100) { pageInfo { hasNextPage } nodes { path } }
      }
    }
  }
}"""

TIMELINE_QUERY = """query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      timelineItems(last: 100, itemTypes: [BASE_REF_CHANGED_EVENT, LABELED_EVENT]) {
        nodes {
          __typename
          ... on BaseRefChangedEvent { previousRefName currentRefName }
          ... on LabeledEvent { label { name } }
        }
      }
    }
  }
}"""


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
    """Whether a trusted run already covers this head: one dispatched refresh per head, ever, and a
    pull_request_target run that is still going or succeeded (one blocked at startup does not count)."""
    for run in runs:
        if run.get("event") == "workflow_dispatch" and run.get("display_title") == f"refresh #{number} at {head}":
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


# Area labels: the subset of actions/labeler v7's configuration that .github/labeler.yml uses,
# evaluated exactly as the action does (actions/labeler@bf12e9b00b37c5c0ca2b87b79b2daf7891dbda13,
# src/labeler.ts, src/changedFiles.ts, src/api/get-label-configs.ts). Anything outside the subset
# (branch rules, top-level options, other glob syntax, other YAML) is refused, so the job fails
# visibly instead of labelling differently from the documented semantics.

FILE_OPTIONS = ("any-glob-to-any-file", "any-glob-to-all-files", "all-globs-to-any-file", "all-globs-to-all-files")
PLAIN = re.compile(r"[A-Za-z0-9_./*!-]+")
UNSUPPORTED = set('"&|>%@`{}[]')  # double quotes, anchors, block scalars, directives, flow style
GLOB = re.compile(r"!?[A-Za-z0-9_.*-]+(?:/[A-Za-z0-9_.*-]+)*")


class ConfigError(ValueError):
    pass


def yaml_subset(text):
    """Block mappings, block sequences (also indentless ones) and single-quoted or plain scalars:
    the YAML that .github/labeler.yml uses. Anything else raises ConfigError."""
    lines = []
    for number, raw in enumerate(text.splitlines(), 1):
        if "\t" in raw:
            raise ConfigError(f"labeler.yml line {number}: tab")
        body = strip_comment(raw, number).rstrip()
        if body.strip():
            lines.append([len(body) - len(body.lstrip()), body.strip(), number])
    if not lines:
        raise ConfigError("labeler.yml is empty")
    node, end = yaml_block(lines, 0)
    if end != len(lines) or lines[0][0] != 0:
        raise ConfigError(f"labeler.yml line {lines[min(end, len(lines) - 1)][2]}: unexpected indentation")
    return node


def strip_comment(raw, number):
    quoted = False
    for i, char in enumerate(raw):
        if char == "'":
            quoted = not quoted
        elif char == "#" and not quoted and (i == 0 or raw[i - 1] == " "):
            return raw[:i]
        elif char in UNSUPPORTED and not quoted:
            raise ConfigError(f"labeler.yml line {number}: unsupported YAML ({char!r})")
    return raw


def is_item(text):
    return text == "-" or text.startswith("- ")


def yaml_block(lines, i):
    if is_item(lines[i][1]):
        return yaml_sequence(lines, i, lines[i][0])
    return yaml_mapping(lines, i, lines[i][0])


def yaml_sequence(lines, i, column):
    items = []
    while i < len(lines) and lines[i][0] == column and is_item(lines[i][1]):
        content = lines[i][1][1:].lstrip()
        if not content:
            raise ConfigError(f"labeler.yml line {lines[i][2]}: empty sequence item")
        if key_value(content):
            lines[i] = [column + len(lines[i][1]) - len(content), content, lines[i][2]]
            node, i = yaml_mapping(lines, i, lines[i][0])
        else:
            node, i = yaml_scalar(content, lines[i][2]), i + 1
        items.append(node)
    return items, i


def yaml_mapping(lines, i, column):
    out = {}
    while i < len(lines) and lines[i][0] == column and not is_item(lines[i][1]):
        pair = key_value(lines[i][1])
        if not pair:
            raise ConfigError(f"labeler.yml line {lines[i][2]}: expected `key:`")
        key, rest = pair
        if key in out:
            raise ConfigError(f"labeler.yml line {lines[i][2]}: duplicate key {key!r}")
        number, i = lines[i][2], i + 1
        if rest:
            out[key] = yaml_scalar(rest, number)
        elif i < len(lines) and (lines[i][0] > column or (lines[i][0] == column and is_item(lines[i][1]))):
            out[key], i = yaml_block(lines, i)
        else:
            out[key] = None
    if i < len(lines) and lines[i][0] > column:
        raise ConfigError(f"labeler.yml line {lines[i][2]}: unexpected indentation")
    return out, i


def key_value(content):
    """(key, rest) for `key:` or `key: rest` with a plain key, else None."""
    match = re.fullmatch(r"([A-Za-z0-9_.-]+(?::[A-Za-z0-9_.-]+)*):(?: +(.*))?", content)
    return (match.group(1), match.group(2) or "") if match else None


def yaml_scalar(content, number):
    if len(content) >= 2 and content[0] == content[-1] == "'":
        inner = content[1:-1]
        if re.search(r"(?<!')'(?!')", inner.replace("''", "")):
            raise ConfigError(f"labeler.yml line {number}: malformed quoted scalar")
        return inner.replace("''", "'")
    if PLAIN.fullmatch(content) and content[0] not in "!*-" and content.lower() not in (
            "true", "false", "yes", "no", "on", "off", "null", "~") and not re.fullmatch(r"[-+0-9.]+", content):
        return content
    raise ConfigError(f"labeler.yml line {number}: unsupported scalar {content!r}")


def glob_matcher(glob):
    """minimatch(glob, {dot: true}).match for the globs labeler.yml uses: `*` within one path segment,
    `**` as a whole segment for any number of segments, and one leading `!` that negates."""
    if not isinstance(glob, str) or not GLOB.fullmatch(glob):
        raise ConfigError(f"unsupported glob {glob!r}")
    negate, body = glob.startswith("!"), glob.lstrip("!")
    parts = body.split("/")
    regex = ""
    for index, part in enumerate(parts):
        last = index == len(parts) - 1
        if part == "**":
            regex += ".*" if last else "(?:[^/]+/)*"
        elif "**" in part or "!" in part:
            raise ConfigError(f"unsupported glob {glob!r}")
        else:
            regex += re.escape(part).replace(r"\*", "[^/]*") + ("" if last else "/")
    pattern = re.compile(regex)
    return lambda path: (pattern.fullmatch(path) is None) if negate else (pattern.fullmatch(path) is not None)


def file_option(option, matchers, files):
    if option == "any-glob-to-any-file":
        return any(m(f) for m in matchers for f in files)
    if option == "any-glob-to-all-files":
        return any(all(m(f) for f in files) for m in matchers)
    if option == "all-globs-to-any-file":
        return any(all(m(f) for m in matchers) for f in files)
    return all(m(f) for m in matchers for f in files)  # all-globs-to-all-files


def match_config(value):
    """labeler's toMatchConfig for a `changed-files` rule: a list of (option, matchers)."""
    if not isinstance(value, dict) or set(value) - {"changed-files"}:
        raise ConfigError(f"only `changed-files` rules are supported, not {value!r}")
    entries = value.get("changed-files")
    if not entries:
        return None
    if not isinstance(entries, list):  # labeler would silently ignore a mapping here
        raise ConfigError(f"`changed-files` must be a list, not {entries!r}")
    options = []
    for entry in entries:
        if not isinstance(entry, dict) or set(entry) - set(FILE_OPTIONS):
            raise ConfigError(f"unsupported changed-files option {entry!r}")
        for option, globs in entry.items():
            options.append((option, [glob_matcher(g) for g in (globs if isinstance(globs, list) else [globs])]))
    return options


def area_rules(text):
    """{label: [["any" or "all", [options or None, ...]], ...]}, as labeler's getLabelConfigMapFromObject."""
    config = yaml_subset(text)
    if not isinstance(config, dict):
        raise ConfigError("labeler.yml must map labels to rules")
    rules = {}
    for label, items in config.items():
        if label == STACKED:
            raise ConfigError("`stacked` follows the PR's base branch; it is not a labeler.yml rule")
        if not isinstance(items, list) or not all(isinstance(item, dict) for item in items):
            raise ConfigError(f"label {label!r} must have a list of rules")
        groups = []
        for item in items:
            for key, value in item.items():
                if key in ("any", "all"):
                    if not isinstance(value, list):
                        raise ConfigError(f"label {label!r}: `{key}` must be a list")
                    groups.append([key, [match_config(v) for v in value]])
                elif key == "changed-files":
                    config_any = next((g for g in groups if g[0] == "any"), None)
                    if config_any:
                        config_any[1].append(match_config({key: value}))
                    else:
                        groups.append(["any", [match_config({key: value})]])
                else:
                    raise ConfigError(f"label {label!r}: unsupported rule {key!r}")
        if groups:
            rules[label] = groups
    return rules


def rule_matches(groups, files):
    """labeler's checkMatchConfigs: every group holds; `all` with no changed files fails."""
    for kind, configs in groups:
        if not any(c is not None for c in configs):
            return False
        if kind == "all":
            for options in configs:
                if options is not None and (not files or not all(file_option(o, m, files) for o, m in options)):
                    return False
        elif not any(options is not None and any(file_option(o, m, files) for o, m in options) for options in configs):
            return False
    return True


def added_while_stacked(base, events):
    """Whether the PR's newest `stacked` label was added while its base was not main. Walk back from
    the current base through the base changes (previousRefName); an inconsistent or incomplete
    history answers False, which keeps the label."""
    for event in reversed(events):
        kind = event.get("__typename")
        if kind == "LabeledEvent" and (event.get("label") or {}).get("name") == STACKED:
            return base != MAIN
        if kind == "BaseRefChangedEvent":
            if event.get("currentRefName") != base or not event.get("previousRefName"):
                return False
            base = event["previousRefName"]
    return False


def label_plan(pulls, rules, events):
    """[(number, add, remove)] for open PRs whose labels differ from what they should be.

    - Area labels: as actions/labeler with `sync-labels` does, add the labeler.yml labels whose rules
      match the PR's files and remove those that no longer match; other labels are never touched.
    - `stacked`: added when the base is not main. On a PR against main it is removed only when it was
      added while the PR was stacked (the PR has since been retargeted). A `stacked` label added while
      the PR was already against main stays: the stack check proposed in #288, or a maintainer, may
      have put it on a bundle. `events(number)` returns the PR's timeline, read only for this case."""
    plan_ = []
    for pr in sorted(pulls, key=lambda p: p["number"]):
        labels = pr["labels"]
        wanted = {label for label, groups in rules.items() if rule_matches(groups, pr["files"])}
        add = sorted(wanted - labels)
        remove = sorted((labels & set(rules)) - wanted)
        if pr["base"] != MAIN and STACKED not in labels:
            add.append(STACKED)
        elif pr["base"] == MAIN and STACKED in labels and added_while_stacked(MAIN, events(pr["number"])):
            remove.append(STACKED)
        if add or remove:
            plan_.append((pr["number"], add, remove))
    return plan_


def apply_labels(api, plan_, limit=MAX_LABEL_WRITES):
    """Apply at most `limit` writes (one per addition request, one per removal); return the rest."""
    writes = 0
    for index, (number, add, remove) in enumerate(plan_):
        if writes + bool(add) + len(remove) > limit:
            return plan_[index:]
        if add:
            api.add_labels(number, add)
        for label in remove:
            api.remove_label(number, label)
        writes += bool(add) + len(remove)
        print(f"#{number}: " + "; ".join(filter(None, [add and "added " + ", ".join(add),
                                                       remove and "removed " + ", ".join(remove)])))
    return []


def sync_labels(api, dry_run=False):
    started = time.monotonic()
    rules = area_rules(LABELER.read_text())
    pulls = api.open_pulls_with_files()
    plan_ = label_plan(pulls, rules, api.label_events)
    if dry_run:
        for number, add, remove in plan_:
            print(f"would update #{number}: add {add}, remove {remove}")
        left = []
    else:
        left = apply_labels(api, plan_)
    print(f"labels: {len(pulls)} open PRs checked, {len(plan_)} to update, {len(left)} left for the next sweep, "
          f"{time.monotonic() - started:.1f}s")
    return 0


def main(argv) -> int:
    if len(argv) < 2 or argv[1] not in ("refresh", "labels") or argv[2:] not in ([], ["--dry-run"]) or \
            (argv[1] == "refresh" and argv[2:]):
        print("usage: trusted_sweep.py refresh | labels [--dry-run]", file=sys.stderr)
        return 2
    api = GitHub(os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_TOKEN"])
    if argv[1] == "labels":
        return sync_labels(api, dry_run=argv[2:] == ["--dry-run"])
    now = datetime.now(timezone.utc)
    pulls = api.open_pulls()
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
