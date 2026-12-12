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
NO_TARGETS = {0: "Toolchain and dependency checks tracked in MIGRATION.md",
              5: "Theta identities supplied by pinned TauCeti and specialized through SphereCeti's lattice bridge",
              11: "Final formulas assembled; each depends on optimality and the packing's density in its dimension"}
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


def declarations(suggested: str) -> list[dict]:
    """Every named declaration, per layer, with its namespace-qualified name (without
    `SphereCeti.Suggested`), its text without comments, and whether it is admitted: its body
    contains `sorry`."""
    layers = [(suggested.count("\n", 0, m.start()), int(m.group(1)))
              for m in re.finditer(r"^/-! ## Layer (\d+)", suggested, re.M)]
    lines = strip_comments(suggested).split("\n")
    stack, found, current = [], [], None

    def close():
        if current and current["name"]:
            layer = max((l for start, l in layers if start <= current["line"]), default=None)
            body = "\n".join(current["body"])
            found.append({"name": current["name"], "layer": layer, "body": body,
                          "admitted": bool(re.search(r"\bsorry\b", body))})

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


def admitted_targets(suggested: str) -> list[dict]:
    """The admitted declarations (body contains `sorry`), per layer: the roadmap's targets."""
    return [{"name": d["name"], "layer": d["layer"]} for d in declarations(suggested) if d["admitted"]]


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


CAVEAT = ("_Name matching only: a target's name in a PR description means that PR was about the target, not "
          "necessarily that it proved it. The roadmap's admission count falls only when a target is connected._")


def count(items, label) -> int:
    return sum(1 for t in items if t["label"] == label)


def grouped(targets, notes=None) -> list[str]:
    """Targets grouped by label, unlinked ones first, each with the PRs that name it and its note."""
    notes, out = notes or {}, []
    for label in LABELS:
        group = [t for t in targets if t["label"] == label]
        if group:
            out.append(f"**{TITLES[label]} ({len(group)})**")
            out += [f"- `{t['name']}`" + (f" — {prs(t['prs'])}" if t["prs"] else "")
                    + (f" — _{notes[t['name']]}_" if t["name"] in notes else "") for t in group]
            out.append("")
    return out


def progress_by_layer(classified) -> list[str]:
    """A table with one fixed-width bar per layer and a Total row, a pointer for contributors, then
    each layer's targets grouped by label, unlinked ones first."""
    out = ["## Progress by layer", "", CAVEAT, "",
           "| Layer | Progress | Named in merged PRs | Named only in open PRs | No linked PR | Targets |",
           "|---|---|---:|---:|---:|---:|"]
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
                f"({count(mine, 'none')} with no linked PR)</summary>", ""] + grouped(mine) + ["</details>", ""]
    while out and out[-1] == "":
        out.pop()
    return out


# The planned proof route to E8 optimality, in four milestones. Layer 11's `spherePackingConstant_eight`
# is `rw [E8.isOptimal, E8.packing_density]`. Each milestone lists, by the names `admitted_targets` gives
# them, the Suggested.lean targets its part of the argument needs, shared infrastructure included, and
# each target counts toward one milestone only. Left out: Leech-only targets, and those that only periodic
# uniqueness (the equality case, Layer 10), the root count or the stability estimates use. Besides
# "targets", a milestone may have:
# - "pinned": declarations it uses that invoke a `SphereCeti.Pinned` placeholder (body `sorry`), shown
#   under the table while they do;
# - "related": declarations its details mention but do not count, with why: counted under another
#   milestone, or only on a possible route;
# - "notes": a note for one of its own targets;
# - "remark": one line for its details.
# The tests check that every name is declared in Suggested.lean, so a renamed target fails them instead of
# silently leaving its milestone.
PINNED = "Production density formula pinned; local bridge still admitted"
ZERO_SET = ("needed direction: vanishing on nonzero lattice and dual-lattice points (shell ⇒ zero); the converse "
            "rules out extra zeros and is stronger than optimality needs")
E8_MILESTONES = (
    {"name": "E8 packing density",
     "why": "E8 as the lattice packing at separation √2: its even unimodular presentation, minimum norm 2 and "
            "packing data, the bridges that make it even and self-dual as a real lattice, the canonical lattice "
            "packing with its density, and density ≤ the packing constant. `E8.packing_density` itself is not a "
            "target: it invokes the pinned production density formula.",
     "pinned": ("E8.packing_density",),
     "related": {"E8.integralLatticeIsometry": "possible route to evenness and unimodularity (MIGRATION H1); "
                                               "counted only if the implementation takes that route"},
     "targets": ("E8.integralPresentation", "E8.integralPresentation_even", "E8.integralPresentation_unimodular",
                 "E8.hasMinNormSq", "E8.packing_centers", "E8.packing_lattice", "E8.packing_separation",
                 "SpherePacking.density_le_constant",
                 "EuclideanLattice.IntegralPresentation.isIntegral_real",
                 "EuclideanLattice.IntegralPresentation.ratModelIsometry",
                 "EuclideanLattice.IntegralPresentation.dual_eq_self_of_isUnimodular",
                 "PeriodicSpherePacking.ofZLattice", "PeriodicSpherePacking.ofZLattice_centers",
                 "PeriodicSpherePacking.ofZLattice_lattice", "PeriodicSpherePacking.ofZLattice_separation",
                 "PeriodicSpherePacking.ofZLattice_density")},
    {"name": "Unrestricted Cohn–Elkies bound",
     "why": "The linear-programming bound for every packing: the periodic bound (orbit count and density "
            "formula, Poisson summation over orbit representatives, the two nonnegative defects), extended to "
            "arbitrary packings by periodic approximation; and the lattice sharpness relation, which equates a "
            "sharp certificate's bound with a lattice density.",
     "targets": ("CohnElkies.bound", "CohnElkies.poisson_orbitReps", "CohnElkies.directDefect_nonneg",
                 "CohnElkies.fourierDefect_nonneg", "CohnElkies.defect_identity",
                 "CohnElkies.normalized_gap_eq_defects", "CohnElkies.bound_eq_lattice_density_of_isSharp",
                 "PeriodicSpherePacking.constant_le_general",
                 "PeriodicSpherePacking.orbitFinite", "PeriodicSpherePacking.exists_lattice_vadd_orbitRep",
                 "PeriodicSpherePacking.orbitRep_sub_mem_lattice_iff",
                 "PeriodicSpherePacking.density_eq_numOrbits_mul_ballVolume_div_covolume",
                 "PeriodicSpherePacking.finitePatternInBoxAt", "PeriodicSpherePacking.mem_finitePatternInBoxAt",
                 "PeriodicSpherePacking.ofFinitePatternInBoxAt",
                 "PeriodicSpherePacking.ofFinitePatternInBoxAt_centers",
                 "PeriodicSpherePacking.ofFinitePatternInBoxAt_separation",
                 "PeriodicSpherePacking.periodicizeAt_isPacking", "PeriodicSpherePacking.density_periodicizeAt",
                 "PeriodicSpherePacking.boundaryLayer_volume_div_volume_tendsto_zero",
                 "PeriodicSpherePacking.exists_translatedBox_normalizedCount_ge_finiteDensity_sub",
                 "PeriodicSpherePacking.exists_translatedBox_density_ge_density_sub",
                 "PeriodicSpherePacking.exists_periodic_density_ge_density_sub",
                 "PeriodicSpherePacking.constant_eq_general")},
    {"name": "Auxiliary function and its Fourier transform",
     "why": "The E8 magic function: the Schwartz profiles of its +1 and −1 Fourier eigencomponents, their six-piece "
            "contour kernels with the facts that apply Layer 8's generic contour identities to them, and the "
            "Fourier transform of the final function; with the radial-profile constructor and the contour toolkit.",
     "remark": "The contour toolkit (Layer 8) also feeds milestone 4's sign arguments; its targets are counted "
               "here only.",
     "targets": ("E8.magicPlusProfile", "E8.magicMinusProfile",
                 "E8.plusKernelLeft", "E8.plusKernelRight", "E8.plusKernelCentral", "E8.plusKernelRay",
                 "E8.minusKernelLeft", "E8.minusKernelRight", "E8.minusKernelCentral", "E8.minusKernelRay",
                 "E8.magicPlus_eq_sixPieceComponent", "E8.magicMinus_eq_sixPieceComponent",
                 "E8.plusKernels_componentIntegrable", "E8.plusKernels_centralIntegrable", "E8.plusKernels_cont",
                 "E8.plusKernels_law_leftRight", "E8.plusKernels_closed", "E8.plusKernels_law_centralRay",
                 "E8.plusKernels_rayIntegrable", "E8.plusKernels_integrablePieces",
                 "E8.plusKernels_continuousPieces",
                 "E8.minusKernels_componentIntegrable", "E8.minusKernels_centralIntegrable", "E8.minusKernels_cont",
                 "E8.minusKernels_law_leftRight", "E8.minusKernels_closed", "E8.minusKernels_law_centralRay",
                 "E8.minusKernels_rayIntegrable", "E8.minusKernels_integrablePieces",
                 "E8.minusKernels_continuousPieces",
                 "E8.fourier_magic", "E8.fourier_magic_apply_profile",
                 "MagicFunction.ofNormSq", "MagicFunction.ofNormSq_apply",
                 "Contour.horizontal_add_vertical_eq_vertical_of_tendsto_top",
                 "Contour.tendsto_top_edge_of_uniform_decay", "Contour.curveIntegral_segment_change_of_variables",
                 "Contour.ClosedOneFormOn.of_diffContOnCl", "Contour.hasDerivAt_mobiusInv",
                 "Contour.mobiusInv_im_pos", "Contour.isOpen_wedgeSet", "Contour.convex_wedgeSet",
                 "Contour.closure_wedgeSet_inter_real", "Contour.perm_leftLegs_eq_smul_rightLegs",
                 "Contour.fourier_leftComponent", "Contour.fourier_centralComponent", "Contour.fourier_reverse",
                 "Contour.fourier_sixPieceComponent")},
    {"name": "Signs and normalization",
     "why": "The certificate conditions for the magic function (real values, ≤ 0 from √2 on, a transform ≥ 0 and "
            "> 0 at the origin), its exact shell zero sets and normalization, then sharpness on E8, bound = E8 "
            "density, and `E8.isOptimal`.",
     "targets": ("E8.magic_zero_iff", "E8.fourier_magic_zero_iff", "E8.magic_re_nonpos_of_sqrtTwo_le_norm",
                 "E8.fourier_magic_re_nonneg", "E8.fourier_magic_re_pos_of_not_shell", "E8.magic_im_eq_zero",
                 "E8.fourier_magic_im_eq_zero", "E8.certificate_normalized", "E8.certificate_isSharpForLattice",
                 "E8.certificate_bound_eq_density", "E8.isOptimal"),
     "notes": {"E8.magic_zero_iff": ZERO_SET, "E8.fourier_magic_zero_iff": ZERO_SET,
               "E8.fourier_magic_re_pos_of_not_shell": "used by the certificate at the origin"},
     "related": {"CohnElkies.bound_eq_lattice_density_of_isSharp":
                 "the generic sharpness theorem `E8.certificate_bound_eq_density` applies"}},
)
E8_ROUTE = "E8 optimality route"
MISSING = 3  # target names a "missing" status shows; the rest are counted


def milestone_status(targets, actions=None) -> str:
    """Where a milestone stands, from its admitted targets: named in merged PRs when all of them are;
    otherwise the open PRs naming those named only in open PRs, with the author action "Who can move
    what?" lists for any of them; otherwise a few of the targets with no linked PR."""
    if not targets:
        return "no admitted targets left"
    if all(t["label"] == "merged" for t in targets):
        return "named in merged PRs"
    pending = sorted({n for t in targets if t["label"] == "open" for n in t["prs"]})
    if pending:
        blockers = [f"#{n}: {'; '.join(actions[n])}" for n in pending if (actions or {}).get(n)]
        return f"in open PRs: {prs(pending)}" + (f" — {' · '.join(blockers)}" if blockers else "")
    missing = [f"`{t['name']}`" for t in targets if t["label"] == "none"]
    if len(missing) > MISSING:
        return f"missing: {', '.join(missing[:MISSING])} and {len(missing) - MISSING} more"
    return f"missing: {join(missing)}"


def author_actions(data) -> dict:
    """{PR: what its author can do now}, for the PRs "Who can move what?" lists under author action."""
    from sphereceti.board import lists
    return {entry["pr"]["number"]: entry["action"] for entry in lists(data)["unblock"]}


def pinned_inputs(milestones, declared) -> dict:
    """{milestone number: [(declaration, the `SphereCeti.Pinned` declarations it invokes)]} for each
    "pinned" declaration whose body still invokes one. Pinned.lean is frozen and its placeholders are
    `sorry`, so while one is invoked that input is not checked end to end."""
    found = collections.defaultdict(list)
    for number, milestone in enumerate(milestones, 1):
        for name in milestone.get("pinned", ()):
            uses = re.findall(r"\bPinned\.([A-Za-z_][\w.']*)", (declared.get(name) or {}).get("body", ""))
            if uses:
                found[number].append((name, uses))
    return found


def e8_optimality(classified, declared, actions=None, milestones=E8_MILESTONES) -> list[str]:
    """The planned proof route to E8 optimality, by milestone: a table like Progress by layer with each
    milestone's status and a last row with the route's counts, a note for each pinned input still
    invoked, then each milestone's targets (unlinked first) and what it mentions without counting.
    `declared` maps the names Suggested.lean declares to their declarations: a mapped target that is no
    longer admitted is listed apart, as connected when still declared and otherwise as not found."""
    by_name = {t["name"]: t for t in classified}
    home = {name: number for number, milestone in enumerate(milestones, 1) for name in milestone["targets"]}
    pinned = pinned_inputs(milestones, declared)
    out = ["## E8 optimality", "",
           "Layer 11's `spherePackingConstant_eight` is `rw [E8.isOptimal, E8.packing_density]`. These milestones "
           "are the planned proof route to it: each counts the admitted targets its part of the argument needs, "
           "shared infrastructure included, and leaves out Leech-only targets and those that only uniqueness, the "
           "root count or stability use (`E8_MILESTONES` in `scripts/progress_dashboard.py`).", "",
           CAVEAT, "",
           "| Milestone | Progress | Named in merged PRs | Named only in open PRs | No linked PR | Targets | Status |",
           "|---|---|---:|---:|---:|---:|---|"]

    def row(name, targets, status, bold=""):
        if not targets:
            return f"| {name} | | — | — | — | — | {status} |"
        m, o, n = count(targets, "merged"), count(targets, "open"), count(targets, "none")
        return (f"| {name} | `{bar(m, o, len(targets))}` | {bold}{m}{bold} | {bold}{o}{bold} | {bold}{n}{bold} | "
                f"{bold}{len(targets)}{bold} | {status} |")

    rows = []
    for number, milestone in enumerate(milestones, 1):
        mine = [by_name[name] for name in milestone["targets"] if name in by_name]
        out.append(row(f"{number} · {milestone['name']}", mine, milestone_status(mine, actions)))
        rows.append((number, milestone, mine))
    every = [t for _, _, mine in rows for t in mine]
    m, o, n = count(every, "merged"), count(every, "open"), count(every, "none")
    out += [row(f"**{E8_ROUTE}**", every, f"{m} targets named in merged PRs · {o} only in open PRs · {n} with no "
                                          "linked PR", bold="**"), "",
            f"The {len(every)} targets are coverage of the planned proof route. Whether the theorem itself is "
            "complete is a separate question, answered by checking its transitive dependencies for admissions, "
            "not by these counts."]
    for number, items in pinned.items():
        for name, uses in items:
            out += ["", f"**Pinned input, milestone {number}:** {PINNED}. `{name}` invokes "
                        f"{join(f'`Pinned.{use}`' for use in uses)}, a placeholder whose body in "
                        "`SphereCetiRoadmap/Pinned.lean` is `sorry`. It is outside these counts, and SphereCeti does "
                        "not check this input end to end."]
    out.append("")
    for number, milestone, mine in rows:
        gone = [name for name in milestone["targets"] if name not in by_name]
        apart = {"Connected: no `sorry` left in `Suggested.lean`": [n for n in gone if n in declared],
                 "Not found in `Suggested.lean`": [n for n in gone if n not in declared]}
        uncounted = [(name, PINNED) for name, _ in pinned.get(number, [])] + [
            (name, (f"counted under milestone {home[name]}: " if name in home else "") + why)
            for name, why in milestone.get("related", {}).items()]
        out += [f"<details><summary>{number} · {milestone['name']} — {len(mine)} targets "
                f"({count(mine, 'none')} with no linked PR)</summary>", "", milestone["why"], ""]
        out += ([milestone["remark"], ""] if milestone.get("remark") else []) + grouped(mine, milestone.get("notes"))
        if uncounted:
            out += [f"**Not counted here ({len(uncounted)})**"] + [f"- `{name}` — _{why}_" for name, why in uncounted]
            out.append("")
        for title, names in apart.items():
            if names:
                out += [f"**{title} ({len(names)})**"] + [f"- `{name}`" for name in names] + [""]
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
    open_by_layer, open_states = collections.defaultdict(collections.Counter), collections.Counter()
    content = [p for p in data["prs"] if is_content(open_files.get(p["number"], []))]
    for p in content:
        s = state(p)
        open_by_layer[layer_of(p["title"])][s] += 1
        open_states[s] += 1
    controller = [p for p in content if p["review"]["state"] == "approved" and state(p) == "10/10 on current head"]
    numbers_open = {p["number"] for p in content}
    queue = {**data, "prs": content, "bases": [b for b in data["bases"]
                                               if any(n in numbers_open for n in b["children"])]}

    open_text = {p["number"]: (descriptions or {}).get(p["number"], p["title"]) for p in content}
    merged_text = {p["number"]: f"{p['title']}\n{p.get('body') or ''}" for p in merged}
    classified = classify(suggested, merged_text, open_text)
    declared = {d["name"]: d for d in declarations(suggested)}
    out = [f"_Updated {now:%Y-%m-%d %H:%M} UTC by `scripts/progress_dashboard.py`; regenerated after each push to "
           "main and hourly._", ""] + headline(classified, len(merged), len(recent), main_sha) + [""]
    out += e8_optimality(classified, declared, author_actions(queue)) + [""]
    out += progress_by_layer(classified)
    out += [""] + who_can_move(queue)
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
