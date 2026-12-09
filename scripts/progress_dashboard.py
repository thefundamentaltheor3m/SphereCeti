#!/usr/bin/env python3
"""Render, and optionally publish, SphereCeti's progress dashboard issue.

Run by .github/workflows/progress-dashboard.yml from the default branch with the job token
(`issues: write`), or locally with `gh` signed in. `render` prints the Markdown; `publish ISSUE`
replaces that issue's body. The dashboard is a summary for people: it never affects review,
merging or CI, and comment text is parsed as data.

What each open PR needs comes from the CLI's own logic (sphereceti.board): the survey and
readiness that `sphereceti reviews` uses, its stack gate, the official review-record reader, and
for a 10/10 the merge controller's read-only preview (`merge-control --pr N --json`). It is about
each PR's current head, never about the account that runs it. Layers come from PR titles ("Layer
6", "Layers 7 and 8"; the first is used), which the contribution guide asks for. A content PR is
one that changes `SphereCeti/`.
"""
from __future__ import annotations

import base64
import collections
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools" / "project"
sys.path.insert(0, str(TOOLS))

REPO = "thefundamentaltheor3m/SphereCeti"
# Why a layer has no admitted targets, so an empty row is not read as "nothing to do" or "done".
NO_TARGETS = {0: "only `#check` lines for the dependencies; its work is the toolchain migration (MIGRATION A1–A2)",
              5: "proved in `Suggested.lean` from the pinned TauCeti theta-series API",
              11: "assembled: the main theorems rewrite with `E8.isOptimal`, `E8.packing_density` and their "
                  "Leech analogues, so they are complete once those targets are"}
LAYERS = {0: "toolchain migration", 1: "packing API", 2: "lattice bridge", 3: "periodic density",
          4: "Poisson summation, Cohn–Elkies", 5: "theta series", 6: "E8 and Leech lattices",
          7: "radial profiles, signed kernels", 8: "contour deformation", 9: "magic functions",
          10: "equality and rigidity", 11: "main theorems"}
# One state per open content PR, in the order the table lists them.
STATES = ("ready to merge", "10/10 on current head", "changes requested", "blocked", "author replied",
          "revised", "awaiting first review", "partial review", "waiting for CI", "failing CI",
          "waiting on a parent", "conflicting", "draft")
FILES_QUERY = """query($endCursor:String){repository(owner:"thefundamentaltheor3m",name:"SphereCeti"){
pullRequests(states:OPEN,first:50,after:$endCursor){pageInfo{hasNextPage endCursor}
nodes{number title body files(first:100){nodes{path}}}}}}"""
CONTROLLER_TIMEOUT = 600  # seconds for one read-only merge-controller preview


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
    """The PR's own target: its title first ("E8" or "Leech"); only an untitled track falls back to
    files, and then only when it touches E8 and not Leech. A PR bundled on or stacked over E8 work
    inherits those files, so files alone would count Leech PRs as E8."""
    if re.search(r"\bE8\b", title):
        return True
    if re.search(r"\bLeech\b", title):
        return False
    paths = list(paths)
    return any(p.startswith("SphereCeti/E8/") for p in paths) and not any(p.startswith("SphereCeti/Leech/") for p in paths)


def state(p) -> str:
    """The one state an open PR is counted under (see STATES)."""
    review = p["review"]["state"]
    if p["draft"]:
        return "draft"
    if p["mergeable"] == "CONFLICTING":
        return "conflicting"
    if review == "approved":
        return "ready to merge" if (p.get("controller") or {}).get("state") == "would_merge" else "10/10 on current head"
    if review in ("changes", "blocked"):
        return "changes requested" if review == "changes" else "blocked"
    if p["waiting_on"]:
        return "waiting on a parent"
    if p["readiness"] in ("awaiting_ci", "awaiting_refresh", "awaiting_github"):
        return "waiting for CI"
    if p["readiness"]:
        return "failing CI"  # not reviewable until it is fixed: the author's move
    return {"author_replied": "author replied", "revised": "revised", "new": "awaiting first review",
            "partial": "partial review"}.get(review, "awaiting first review")


def summarize(counter) -> str:
    return ", ".join(f"{n} {s}" for s, n in sorted(counter.items(), key=lambda x: (STATES.index(x[0]), -x[1]))) or "—"


def join(items) -> str:
    items = list(items)
    return "" if not items else items[0] if len(items) == 1 else ", ".join(items[:-1]) + " and " + items[-1]


def numbers(values) -> str:
    return join(f"#{n}" for n in values)


def clip(text, size=240) -> str:
    """Verbatim up to `size` characters, then cut at a word with an ellipsis."""
    if len(text) <= size:
        return text
    cut = text[:size - 1]
    return (cut.rsplit(" ", 1)[0] if " " in cut[size // 2:] else cut).rstrip(" ,;:") + "…"


def short(title, size=70) -> str:
    return title if len(title) <= size else title[:size - 1].rstrip() + "…"


DECLARATION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                         r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|irreducible_def)"
                         r"(?:\s+([^\s:({\[]+))?")
BAR = 20  # cells in every progress bar


def strip_comments(text: str) -> str:
    """Lean source with comments blanked out (nested block comments, line comments) and line
    breaks kept, so that line numbers still match the original."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if depth == 0 and two == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.append(" " * (end - i))
            i = end
        elif two == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth and two == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        else:
            out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def admitted_targets(suggested: str) -> list[dict]:
    """Declarations whose body contains `sorry`, per layer, with their namespace-qualified names
    (without `SphereCeti.Suggested`)."""
    layers = [(suggested.count("\n", 0, m.start()), int(m.group(1)))
              for m in re.finditer(r"^/-! ## Layer (\d+)", suggested, re.M)]
    lines = strip_comments(suggested).split("\n")
    stack, found, current = [], [], None

    def close():
        if current and current["name"] and re.search(r"\bsorry\b", "\n".join(current["body"])):
            layer = max((l for start, l in layers if start <= current["line"]), default=None)
            found.append({"name": current["name"], "layer": layer})

    for number, line in enumerate(lines):
        words = line.split()
        if words[:1] == ["namespace"] and len(words) > 1:
            close(); current = None
            stack.append(("namespace", words[1].split(".")))
        elif words[:1] == ["section"] or words[:2] == ["noncomputable", "section"]:
            close(); current = None
            stack.append(("section", []))
        elif words[:1] == ["end"] and line[:1] != " ":
            close(); current = None
            if stack:
                stack.pop()
        elif (match := DECLARATION.match(line)) and line[:1] != " ":
            close()
            name = (match.group(2) or "").removeprefix("_root_.") or None
            spaces = [part for kind, parts in stack if kind == "namespace" for part in parts]
            spaces = spaces[2:] if spaces[:2] == ["SphereCeti", "Suggested"] else spaces
            current = {"name": ".".join(spaces + [name]) if name else None, "line": number, "body": [line]}
        elif current is not None:
            current["body"].append(line)
    close()
    return found


def aliases(targets) -> dict:
    """{name as a description may write it: target}: every namespace suffix of two or more parts,
    the `SphereCeti.Suggested.`-qualified name, and the bare short name when it is unique among the
    targets and at least 8 characters. A form two targets share is ambiguous and dropped."""
    forms = collections.defaultdict(set)
    shorts = collections.Counter(t["name"].rsplit(".", 1)[-1] for t in targets)
    for t in targets:
        parts = t["name"].split(".")
        names = {".".join(parts[i:]) for i in range(len(parts) - 1)} | {"SphereCeti.Suggested." + t["name"]}
        if shorts[parts[-1]] == 1 and len(parts[-1]) >= 8:
            names.add(parts[-1])
        for name in names:
            forms[name].add(t["name"])
    return {name: next(iter(owners)) for name, owners in forms.items() if len(owners) == 1}


def named_by(texts, targets) -> dict:
    """{target name: [PR numbers whose description names it]} (word-boundary matches)."""
    found = collections.defaultdict(set)
    forms = aliases(targets)
    patterns = [(re.compile(r"(?<![\w.'])" + re.escape(form) + r"(?![\w'₀-₉ᵢ-ᵪ])"), target)
                for form, target in forms.items()]
    for number, text in texts.items():
        for pattern, target in patterns:
            if pattern.search(text or ""):
                found[target].add(number)
    return {target: sorted(numbers) for target, numbers in found.items()}


def bar(merged, open_only, total, width=BAR) -> str:
    """A fixed-width bar: merged (█), named only in open PRs (▒), no linked PR (░). Every bar has
    exactly `width` cells."""
    if not total:
        return "░" * width
    full = round(width * merged / total)
    reached = round(width * (merged + open_only) / total)
    return "█" * full + "▒" * (reached - full) + "░" * (width - reached)


LABELS = ("none", "open", "merged")  # the details list order: where contributors can start, first
TITLES = {"merged": "Named in merged PRs", "open": "Named only in open PRs", "none": "No linked PR found"}


def classify(suggested, merged_text, open_text) -> list[dict]:
    """Each admitted target with one label, the first that applies: named in merged PRs, named only
    in open PRs, or no linked PR found; and the PRs that name it."""
    targets = admitted_targets(suggested)
    merged, active = named_by(merged_text, targets), named_by(open_text, targets)
    out = []
    for t in targets:
        if t["name"] in merged:
            out.append({**t, "label": "merged", "prs": merged[t["name"]]})
        elif t["name"] in active:
            out.append({**t, "label": "open", "prs": active[t["name"]]})
        else:
            out.append({**t, "label": "none", "prs": []})
    return out


def prs(numbers) -> str:
    return ", ".join(f"#{n}" for n in numbers)


def progress_by_layer(classified) -> list[str]:
    """A table with one fixed-width bar per layer and a Total row, a pointer for contributors, then
    each layer's targets grouped by label, unlinked ones first."""
    out = ["## Progress by layer", "",
           "_Name matching only: a target's name in a PR description means that PR was about the target, not "
           "necessarily that it proved it. The roadmap's admission count falls only when a target is connected._", "",
           "| Layer | Progress | Named in merged PRs | Named only in open PRs | No linked PR | Targets |",
           "|---|---|---:|---:|---:|---:|"]
    count = lambda items, label: sum(1 for t in items if t["label"] == label)
    for layer, title in LAYERS.items():
        mine = [t for t in classified if t["layer"] == layer]
        if not mine:
            out.append(f"| {layer} · {title} | _{NO_TARGETS.get(layer, 'no admitted targets')}_ | — | — | — | — |")
            continue
        m, o, n = count(mine, "merged"), count(mine, "open"), count(mine, "none")
        out.append(f"| {layer} · {title} | `{bar(m, o, len(mine))}` | {m} | {o} | {n} | {len(mine)} |")
    m, o, n = (count(classified, label) for label in ("merged", "open", "none"))
    out.append(f"| **Total** | `{bar(m, o, len(classified))}` | **{m}** | **{o}** | **{n}** | **{len(classified)}** |")
    out += ["", "Targets with no linked PR are open for work: run `sphereceti intend <declaration>` to see whether "
            "anyone has already claimed one, and add `--register` to claim it (see #43).", ""]
    for layer, title in LAYERS.items():
        mine = [t for t in classified if t["layer"] == layer]
        if not mine:
            continue
        out += [f"<details><summary>Layer {layer} · {title} — {len(mine)} targets "
                f"({count(mine, 'none')} with no linked PR)</summary>", ""]
        for label in LABELS:
            group = [t for t in mine if t["label"] == label]
            if not group:
                continue
            out.append(f"**{TITLES[label]} ({len(group)})**")
            out += [f"- `{t['name']}`" + (f" — {prs(t['prs'])}" if t["prs"] else "") for t in group]
            out.append("")
        out += ["</details>", ""]
    while out and out[-1] == "":
        out.pop()
    return out


def raw_counts(sorry_counts) -> list[str]:
    out = ["<details><summary>Raw admitted-target counts (<code>sorry</code> in "
           "<code>SphereCetiRoadmap/Suggested.lean</code>)</summary>", "",
           "| Layer | `sorry` count |", "|---|---:|"]
    out += [f"| {layer} · {title} | {sorry_counts.get(layer, '—')} |" for layer, title in LAYERS.items()]
    out += ["", "The count falls only when a target is connected to its library proof, so it lags merged work. "
            "A layer can read 0 while its theorems still depend on unfinished results (Layer 11 does), so the bare "
            "number is not a measure of completeness.", "", "</details>"]
    return out


def headline(classified, merged_count, this_week, main_sha=None) -> list[str]:
    """Overall progress in two lines: the targets by label (summing to the total), then the merges."""
    total = len(classified)
    m, o, n = (sum(1 for t in classified if t["label"] == label) for label in ("merged", "open", "none"))
    share = f" ({round(100 * m / total)}%)" if total else ""
    source = f" · counts from main at {main_sha[:7]}" if main_sha else ""
    return [f"**{total} admitted roadmap targets** · {m} named in merged PRs{share} · {o} named only in open PRs · "
            f"{n} with no linked PR found", "", f"{merged_count} content PRs merged, {this_week} this week{source}"]


CHILDREN = 6  # children listed under one PR in "Who can move what?"; the rest are counted


def child_lines(children) -> list[str]:
    out = []
    for c in children[:CHILDREN]:
        notes = ([f"also waiting on {numbers(c['also_waiting'])}"] if c["also_waiting"] else []) + \
                ([f"also: {', '.join(c['also'])}"] if c["also"] else [])
        out.append(f"  - #{c['pr']}" + (f" — {'; '.join(notes)}" if notes else ""))
    if len(children) > CHILDREN:
        out.append(f"  - +{len(children) - CHILDREN} more: {prs(c['pr'] for c in children[CHILDREN:])}")
    return out


def refresh_note(entry) -> str:
    bases = entry["refresh"]
    if not bases:
        return ""
    if len(bases) > 2:
        return f" ({len(bases)} base branches were built from an earlier head of it: refresh them)"
    return f" ({join(f'`{b}`' for b in bases)} {'was' if len(bases) == 1 else 'were'} built from an earlier head of it: " \
           f"refresh {'it' if len(bases) == 1 else 'them'})"


def who_can_move(data) -> list[str]:
    from sphereceti.board import lists
    found = lists(data)
    out = ["## Who can move what?", "",
           "_Account-independent: who can help, PR by PR, from each PR's current head. "
           "`sphereceti reviews` answers what you should review._", "",
           f"**Ready for an eligible reviewer ({len(found['ready'])})** — trusted checks pass on the current "
           "head and no parent holds it:"]
    for p in found["ready"]:
        review = p["review"]
        tag = {"revised": "revised since its last review", "author_replied": "author replied",
               "new": "no review yet", "partial": f"partial review ({review.get('approvals', 0)}/10, no finding)"}
        unblocks = f"; unblocks {len(p['children'])}:" if p["children"] else ""
        out.append(f"- #{p['number']} {short(p['title'])} — {tag[review['state']]}{refresh_note(p)}{unblocks}")
        out += child_lines(p["children"])
    out += ([] if found["ready"] else ["- none"]) + ["",
            f"**Waiting for CI ({len(found['ci'])})** — each moves up once the trusted checks pass on its current head:"]
    for p in found["ci"]:
        why = (p["readiness_reason"] or "awaits CI").removeprefix("awaits ")
        then = " (10/10; then the merge controller)" if p["review"]["state"] == "approved" else ""
        out.append(f"- #{p['number']} {short(p['title'])} — {why}{then}")
    out += ([] if found["ci"] else ["- none"]) + ["",
            f"**Author action that unblocks others ({len(found['unblock'])})** — most unblocked first:"]
    for entry in found["unblock"]:
        p = entry["pr"]
        record = p["review"].get("record")
        link = f" ([review]({record}))" if record and p["review"]["state"] in ("changes", "blocked") else ""
        out.append(f"- #{p['number']} — {'; '.join(entry['action'])}{link}{refresh_note(entry)}; "
                   f"unblocks {len(entry['children'])}:")
        out += child_lines(entry["children"])
    if not found["unblock"]:
        out.append("- none")
    if found["stale_bases"]:
        out += ["", "**Stacks needing a refresh or retarget** (maintainers) — no open PR is among their parents:"]
        for base in found["stale_bases"]:
            verb = "waits" if len(base["children"]) == 1 else "wait"
            note = f"; {base['note']}" if base.get("note") else ""
            out.append(f"- `{base['branch']}` — {numbers(base['children'])} {verb} on it: refresh it from its "
                       f"parents' merged work, or retarget{note}")
    return out


def render(suggested, merged, open_files, data, now, descriptions=None, main_sha=None) -> str:
    targets = targets_per_layer(suggested)
    week = now - timedelta(days=7)
    merged = [p for p in merged if is_content(f["path"] for f in p["files"])]
    recent = sorted((p for p in merged if datetime.fromisoformat(p["mergedAt"].replace("Z", "+00:00")) >= week),
                    key=lambda p: p["mergedAt"])
    merged_by_layer = collections.Counter(layer_of(p["title"]) for p in merged)
    open_by_layer, open_states, e8_open = collections.defaultdict(collections.Counter), collections.Counter(), []
    content = [p for p in data["prs"] if is_content(open_files.get(p["number"], []))]
    for p in content:
        s = state(p)
        open_by_layer[layer_of(p["title"])][s] += 1
        open_states[s] += 1
        if is_e8(p["title"], open_files.get(p["number"], [])):
            e8_open.append((p["number"], s))
    e8_merged = sum(1 for p in merged if is_e8(p["title"], [f["path"] for f in p["files"]]))
    controller = [p for p in content if p["review"]["state"] == "approved" and state(p) == "10/10 on current head"]

    open_text = {p["number"]: (descriptions or {}).get(p["number"], p["title"]) for p in content}
    merged_text = {p["number"]: f"{p['title']}\n{p.get('body') or ''}" for p in merged}
    classified = classify(suggested, merged_text, open_text)
    out = [f"_Updated {now:%Y-%m-%d %H:%M} UTC by `scripts/progress_dashboard.py`; regenerated after each push to "
           "main and hourly._", ""] + headline(classified, len(merged), len(recent), main_sha) + [""]
    out += progress_by_layer(classified)
    out += [""] + who_can_move({**data, "prs": content, "bases": [b for b in data["bases"]
                                                                if any(n in {p["number"] for p in content}
                                                                       for n in b["children"])]})
    out += ["", "## Pipeline", "",
            f"**{len(merged)} content PRs merged** ({len(recent)} in the last 7 days) · "
            f"**{len(content)} open:** {summarize(open_states)}.", ""]
    if controller:
        out.append("**10/10 on current head, not yet ready to merge** (the merge controller's read-only preview):")
        for p in controller:
            c = p.get("controller") or {}
            why = clip("; ".join(c.get("reasons") or []) or "no reason given")
            what = f"controller: {c['state']} ({why})" if c.get("state") else why
            out.append(f"- #{p['number']} — 10/10 on current head; {what}")
        out.append("")
    out += ["| Layer | Merged PRs | Open PRs |", "|---|---:|---|"]
    for layer, name in LAYERS.items():
        out.append(f"| {layer} · {name} | {merged_by_layer.get(layer, 0)} | {summarize(open_by_layer.get(layer, {}))} |")
    if merged_by_layer.get(None) or open_by_layer.get(None):
        out.append(f"| no layer in the title | {merged_by_layer.get(None, 0)} | {summarize(open_by_layer.get(None, {}))} |")
    out += ["",
            "## E8 track", "", f"{e8_merged} E8 PRs merged; {len(e8_open)} open (classified by each PR's own "
            "target: its title, not files inherited from a bundled or stacked branch)."]
    for s in STATES:
        found = [f"#{n}" for n, t in sorted(e8_open) if t == s]
        if found:
            out.append(f"- **{s}:** {', '.join(found)}")
    out += ["", "## Merged in the last 7 days", "", prs(p['number'] for p in recent) or "none", ""]
    out += raw_counts(targets) + ["",
            "<sub>Review states use official `sphereceti review` records by authorized reviewers other than the "
            "author, about each PR's current head (a partial review that stopped on a block counts as blocked). "
            "\"Ready to merge\" means the merge controller's own preview would merge it. Readiness and stacks are "
            "the CLI's (`sphereceti reviews`). Layers come from PR titles. Roadmap targets are the declarations "
            "whose body contains `sorry` in each layer's section of `SphereCetiRoadmap/Suggested.lean`, with comments "
            "stripped and namespaces tracked; an earlier rough count gave 239, so compare with counts made this "
            "way.</sub>"]
    return "\n".join(out) + "\n"


def controller(number) -> dict:
    """The merge controller's read-only preview for one PR: {'state', 'reasons'}."""
    command = [sys.executable, "-c", f"import sys; sys.path.insert(0, {str(TOOLS)!r}); "
               "from sphereceti.cli import main; sys.exit(main(sys.argv[1:]))",
               "merge-control", "--pr", str(number), "--json"]
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=CONTROLLER_TIMEOUT)
    except subprocess.TimeoutExpired:
        raise RuntimeError(f"its preview took longer than {CONTROLLER_TIMEOUT // 60} minutes")
    if result.returncode:
        last = (result.stderr.strip().splitlines() or ["no diagnostic"])[-1]
        raise RuntimeError(last.removeprefix("sphereceti merge-control: "))
    report = json.loads(result.stdout)
    [entry] = [r for r in report.get("results") or [] if r.get("pr") == number] or [{}]
    reasons = entry.get("reasons") or ([entry["reason"]] if entry.get("reason") else [])
    return {"state": entry.get("state"), "reasons": reasons}


def collect():
    from sphereceti.board import board
    from sphereceti.config import parse_policy, parse_project, resource_text
    project = parse_project(resource_text("sphereceti.toml"))
    policy = parse_policy(resource_text("automation.toml"))
    main_sha = json.loads(gh("api", f"repos/{REPO}/commits/main"))["sha"]
    suggested = base64.b64decode(json.loads(gh("api", f"repos/{REPO}/contents/SphereCetiRoadmap/Suggested.lean"
                                                     f"?ref={main_sha}"))["content"]).decode()
    merged = json.loads(gh("pr", "list", "--repo", REPO, "--state", "merged", "--limit", "1000",
                           "--json", "number,title,body,mergedAt,files"))
    nodes = [n for page in stream(gh("api", "graphql", "--paginate", "-f", f"query={FILES_QUERY}"))
             for n in page["data"]["repository"]["pullRequests"]["nodes"]]
    open_files = {n["number"]: [f["path"] for f in n["files"]["nodes"]] for n in nodes}
    descriptions = {n["number"]: f"{n.get('title') or ''}\n{n.get('body') or ''}" for n in nodes}
    data = board(project, policy, controller=controller)
    return suggested, merged, open_files, data, descriptions, main_sha


def main(argv) -> int:
    if len(argv) < 2 or argv[1] not in ("render", "publish") or (argv[1] == "publish" and len(argv) != 3):
        print("usage: progress_dashboard.py render | publish ISSUE", file=sys.stderr)
        return 2
    suggested, merged, open_files, data, descriptions, main_sha = collect()
    body = render(suggested, merged, open_files, data, datetime.now(timezone.utc), descriptions, main_sha)
    if argv[1] == "render":
        print(body)
        return 0
    gh("issue", "edit", argv[2], "--repo", REPO, "--body", body)
    print(f"updated #{argv[2]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
