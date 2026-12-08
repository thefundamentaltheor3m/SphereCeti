#!/usr/bin/env python3
"""Render, and optionally publish, SphereCeti's progress dashboard issue.

Run by .github/workflows/progress-dashboard.yml every hour from the default branch with the job
token (`issues: write`), or locally with `gh` signed in. It reads only:

- `SphereCetiRoadmap/Suggested.lean` at main, for the admitted targets in each roadmap layer;
- merged and open pull requests through the GitHub API (titles, files, mergeability, and the
  `sphereceti review` record markers in their comments);
- `policy/automation.toml` at main, for the authorized reviewers whose records count.

`render` prints the Markdown; `publish ISSUE` replaces that issue's body. The dashboard is a
summary for people. It never affects review, merging or CI, and comment text is parsed as data.

Layers come from PR titles ("Layer 6", "Layers 7 and 8"; the first is used), which the
contribution guide asks for. A content PR is one that changes `SphereCeti/`. The admitted-target
count is the `sorry` count in each layer's section of `Suggested.lean`; it falls only when a target
is connected to its library proof, so merged PRs are the better measure of day-to-day progress.
"""
from __future__ import annotations

import base64
import collections
from datetime import datetime, timedelta, timezone
import json
import re
import subprocess
import sys
import tomllib

REPO = "thefundamentaltheor3m/SphereCeti"
MARKER = "sphereceti-review:v1 "
LAYERS = {0: "toolchain migration", 1: "packing API", 2: "lattice bridge", 3: "periodic density",
          4: "Poisson summation, Cohn–Elkies", 5: "theta series", 6: "E8 and Leech lattices",
          7: "radial profiles, signed kernels", 8: "contour deformation", 9: "magic functions",
          10: "equality and rigidity", 11: "main theorems"}
STATES = ("10/10, merging", "revised, awaiting re-review", "awaiting first review",
          "changes requested", "stacked, 10/10", "stacked, revised", "stacked, unreviewed",
          "stacked, changes requested",
          "conflicting", "draft")
OPEN_QUERY = """query($endCursor:String){repository(owner:"thefundamentaltheor3m",name:"SphereCeti"){
pullRequests(states:OPEN,first:30,after:$endCursor){pageInfo{hasNextPage endCursor}
nodes{number title isDraft baseRefName headRefOid mergeable author{login} files(first:100){nodes{path}}
comments(last:100){nodes{body author{login ... on User{databaseId}}}}}}}}"""


def gh(*args) -> str:
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True, timeout=300).stdout


def stream(text: str):
    """Concatenated JSON documents, as `gh api --paginate` prints them."""
    decoder, i, out = json.JSONDecoder(), 0, []
    while i < len(text):
        while i < len(text) and text[i].isspace():
            i += 1
        if i < len(text):
            value, i = decoder.raw_decode(text, i)
            out.append(value)
    return out


def targets_per_layer(suggested: str) -> dict[int, int]:
    heads = [(m.start(), int(m.group(1))) for m in re.finditer(r"^/-! ## Layer (\d+)", suggested, re.M)]
    counts = {}
    for k, (start, layer) in enumerate(heads):
        end = heads[k + 1][0] if k + 1 < len(heads) else len(suggested)
        counts[layer] = len(re.findall(r"\bsorry\b", suggested[start:end]))
    return counts


def layer_of(title: str):
    m = re.search(r"\bLayers? (\d+)", title)
    return int(m.group(1)) if m and int(m.group(1)) in LAYERS else None


def is_content(paths) -> bool:
    return any(p.startswith("SphereCeti/") for p in paths)


def is_e8(title: str, paths) -> bool:
    return "E8" in title or any(p.startswith("SphereCeti/E8/") for p in paths)


def record(body: str):
    if MARKER not in body:
        return None
    payload = body.split(MARKER, 1)[1].split("-->", 1)[0].strip()
    for decode in (base64.b64decode, base64.urlsafe_b64decode):
        try:
            return json.loads(decode(payload + "=" * (-len(payload) % 4)))
        except Exception:
            continue
    return None


def review_state(pr, authorized) -> str:
    if pr["isDraft"]:
        return "draft"
    if pr["mergeable"] == "CONFLICTING":
        return "conflicting"
    latest = None
    for comment in pr["comments"]["nodes"]:
        data = record(comment["body"])
        author = comment.get("author") or {}
        if not data or data.get("advisory") or data.get("completion") != "complete":
            continue
        if str(author.get("databaseId")) not in authorized or author.get("login") == pr["author"]["login"]:
            continue
        latest = data
    stacked = pr["baseRefName"] != "main"
    if latest is None:
        return "stacked, unreviewed" if stacked else "awaiting first review"
    if latest.get("head") != pr["headRefOid"]:
        return "stacked, revised" if stacked else "revised, awaiting re-review"
    verdicts = [v if isinstance(v, str) else (v or {}).get("verdict") for v in (latest.get("verdicts") or {}).values()]
    if verdicts.count("approve") == 10:
        return "stacked, 10/10" if stacked else "10/10, merging"
    return "stacked, changes requested" if stacked else "changes requested"


def summarize(counter) -> str:
    return ", ".join(f"{n} {s}" for s, n in sorted(counter.items(), key=lambda x: (STATES.index(x[0]), -x[1]))) or "—"


def render(suggested, merged, open_prs, authorized, now) -> str:
    targets = targets_per_layer(suggested)
    week = now - timedelta(days=7)
    merged = [p for p in merged if is_content(f["path"] for f in p["files"])]
    recent = sorted((p for p in merged if datetime.fromisoformat(p["mergedAt"].replace("Z", "+00:00")) >= week),
                    key=lambda p: p["mergedAt"])
    merged_by_layer = collections.Counter(layer_of(p["title"]) for p in merged)
    open_by_layer, open_states, e8_open = collections.defaultdict(collections.Counter), collections.Counter(), []
    for pr in open_prs:
        paths = [f["path"] for f in pr["files"]["nodes"]]
        if not is_content(paths):
            continue
        state = review_state(pr, authorized)
        open_by_layer[layer_of(pr["title"])][state] += 1
        open_states[state] += 1
        if is_e8(pr["title"], paths):
            e8_open.append((pr["number"], state))
    e8_merged = sum(1 for p in merged if is_e8(p["title"], [f["path"] for f in p["files"]]))

    out = [f"_Updated {now:%Y-%m-%d %H:%M} UTC by `scripts/progress_dashboard.py`; regenerated hourly._", "",
           f"**{len(merged)} content PRs merged** ({len(recent)} in the last 7 days). "
           f"**{sum(open_states.values())} open:** {summarize(open_states)}.", "",
           "| Layer | Admitted targets | Merged PRs | Open PRs |", "|---|---:|---:|---|"]
    for layer, name in LAYERS.items():
        out.append(f"| {layer} · {name} | {targets.get(layer, '—')} | {merged_by_layer.get(layer, 0)} "
                   f"| {summarize(open_by_layer.get(layer, {}))} |")
    if merged_by_layer.get(None) or open_by_layer.get(None):
        out.append(f"| no layer in the title | | {merged_by_layer.get(None, 0)} | {summarize(open_by_layer.get(None, {}))} |")
    out += ["", f"### E8 track", "", f"{e8_merged} E8 PRs merged; {len(e8_open)} open."]
    for state in STATES:
        numbers = [f"#{n}" for n, s in sorted(e8_open) if s == state]
        if numbers:
            out.append(f"- **{state}:** {', '.join(numbers)}")
    out += ["", "### Merged in the last 7 days", "",
            ", ".join(f"#{p['number']}" for p in recent) or "none", "",
            "<sub>Admitted targets: `sorry` count in each layer's section of `SphereCetiRoadmap/Suggested.lean`; it "
            "falls only when a target is connected to its library proof. Layers come from PR titles. Review states "
            "use official `sphereceti review` records by authorized reviewers. Stacked PRs are reviewed after "
            "their parent merges.</sub>"]
    return "\n".join(out) + "\n"


def collect():
    suggested = base64.b64decode(json.loads(gh("api", f"repos/{REPO}/contents/SphereCetiRoadmap/Suggested.lean?ref=main"))["content"]).decode()
    policy = base64.b64decode(json.loads(gh("api", f"repos/{REPO}/contents/policy/automation.toml?ref=main"))["content"]).decode()
    authorized = {entry.split(":", 1)[1] for entry in tomllib.loads(policy)["authorized_reviewers"]}
    merged = json.loads(gh("pr", "list", "--repo", REPO, "--state", "merged", "--limit", "1000",
                           "--json", "number,title,mergedAt,files"))
    open_prs = [n for page in stream(gh("api", "graphql", "--paginate", "-f", f"query={OPEN_QUERY}"))
                for n in page["data"]["repository"]["pullRequests"]["nodes"]]
    return suggested, merged, open_prs, authorized


def main(argv) -> int:
    if len(argv) < 2 or argv[1] not in ("render", "publish") or (argv[1] == "publish" and len(argv) != 3):
        print("usage: progress_dashboard.py render | publish ISSUE", file=sys.stderr)
        return 2
    body = render(*collect(), datetime.now(timezone.utc))
    if argv[1] == "render":
        print(body)
        return 0
    gh("issue", "edit", argv[2], "--repo", REPO, "--body", body)
    print(f"updated #{argv[2]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
