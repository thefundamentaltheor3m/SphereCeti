#!/usr/bin/env python3
"""Report imports that another import of the same Lean file already supplies.

Header-only: the check reads the import headers of the checked files and of the sources they
import (this repository, `.lake/packages/*` and the selected toolchain's `src/lean`). It needs the
dependency sources but no build. Run it from a checkout whose dependencies are fetched.

Criterion: in file F, the import of module X is redundant if some *other* import `Y` of F already
brings X into scope, i.e. X lies in the public re-export closure of Y,

    exports(Y) = {Y} | union of exports(Z) over each `public import Z` in Y,

where every import of a non-`module` file counts as public. A `public import X` of F is reported
only when the supplying import is itself public, because otherwise removing it would shrink what F
re-exports. A private `import X` may be supplied by either kind. An exact duplicate is reported
once, at the later line.

Conservative choices (never report what may be needed):
* `meta import` and `import all` lines are never reported, and `meta` edges are never followed
  when computing what an import supplies;
* a module whose source cannot be found or read is treated as supplying only itself;
* `lake shake`'s annotations are honoured: an import is kept when `shake: keep` appears on its line
  or in the comments that follow it (Lake attaches those to the import), and a file is skipped
  when its `module` keyword carries `shake: keep-all`;
* frozen files (the library root, `SphereCetiRoadmap/Pinned.lean`) and generated or dependency
  locations are skipped.

Imports that are merely unused need compiled `.olean`s (`lake shake`) and are out of scope here.
CI runs `--changed-since` on the PR's base, so only files the PR changes must be clean.

Exit status: 0 when nothing is reported, 1 when something is, 2 on usage, environment or parse
errors.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
# Frozen sources: their import lists are fixed by policy, so a finding there is not actionable.
FROZEN = {
    "SphereCeti.lean": "library root with frozen imports (scripts/check_roadmap.py)",
    "SphereCetiRoadmap/Pinned.lean": "frozen to the pinned production semantics (AGENTS.md)",
}
# Generated/dependency locations at the project root (check_modules.py's EXCLUDED and the trusted
# gate's RESERVED); never project source.
GENERATED = {".git", ".lake", ".venv", "lake-packages"}

SPACE = re.compile(r"\s*")
TOKEN = re.compile(r"(?:(?!--|/-)\S)+")
HEADER_WORDS = {"module", "prelude", "public", "meta", "import", "all"}


class CheckError(Exception):
    """The environment or a checked file cannot be processed (exit 2)."""


@dataclass(frozen=True)
class Token:
    text: str
    line: int
    start: int
    end: int


@dataclass(frozen=True)
class Import:
    module: str
    line: int
    public: bool  # re-exported: written `public`, or any import of a non-`module` file
    meta: bool
    all: bool
    keep: bool


@dataclass(frozen=True)
class Header:
    is_module: bool
    keep_all: bool
    imports: tuple[Import, ...]


def scan_header(text: str) -> tuple[list[Token], int]:
    """Leading tokens of a Lean file, skipping whitespace and (nested) comments.

    Scanning stops after the first token that cannot belong to the import header, or at the first
    doc comment (`/--`, `/-!`), which always begins a command. Returns the tokens and the offset
    where scanning stopped, so the comments after the last token are known.
    """
    tokens: list[Token] = []
    i, n, line, counted = 0, len(text), 1, 0
    while True:
        i = SPACE.match(text, i).end()
        if i >= n:
            return tokens, n
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            if text.startswith(("/--", "/-!"), i):
                return tokens, i
            start, depth, i = i, 1, i + 2
            while depth:
                a, b = text.find("/-", i), text.find("-/", i)
                if b < 0:
                    return tokens, start  # unterminated comment: Lean rejects the file anyway
                if 0 <= a < b:
                    depth, i = depth + 1, a + 2
                else:
                    depth, i = depth - 1, b + 2
        else:
            match = TOKEN.match(text, i)
            line += text.count("\n", counted, i)
            counted = i
            tokens.append(Token(match.group(0), line, i, match.end()))
            i = match.end()
            # A non-keyword token that is not a module name (the token after `import`/`all`)
            # ends the header; keep it, since its start bounds the previous token's comments.
            if (tokens[-1].text not in HEADER_WORDS and len(tokens) >= 2
                    and tokens[-2].text not in ("import", "all")):
                return tokens, i


def parse_header(text: str) -> Header:
    tokens, stop = scan_header(text)

    def annotated(first: int, last: int, annotation: str) -> bool:
        # The tokens' own lines plus the comments after the last one (Lake's trailing info).
        begin = text.rfind("\n", 0, tokens[first].start) + 1
        end = tokens[last + 1].start if last + 1 < len(tokens) else stop
        return annotation in text[begin:end]

    is_module = keep_all = False
    imports = []
    k = 0
    if k < len(tokens) and tokens[k].text == "module":
        is_module = True
        keep_all = annotated(k, k, "shake: keep-all")
        k += 1
    if k < len(tokens) and tokens[k].text == "prelude":
        k += 1
    while k < len(tokens):
        first = k
        public = meta = all_ = False
        if tokens[k].text == "public":
            public, k = True, k + 1
        if k < len(tokens) and tokens[k].text == "meta":
            meta, k = True, k + 1
        if k >= len(tokens) or tokens[k].text != "import":
            break
        line = tokens[k].line
        k += 1
        if k < len(tokens) and tokens[k].text == "all":
            all_, k = True, k + 1
        if k >= len(tokens) or tokens[k].text in HEADER_WORDS:
            raise CheckError(f"truncated import at line {line}")
        module = tokens[k].text.replace("«", "").replace("»", "")
        imports.append(Import(module, line, public or not is_module, meta, all_,
                              annotated(first, k, "shake: keep")))
        k += 1
    return Header(is_module, keep_all, tuple(imports))


def read_header(path: Path) -> Header:
    try:
        return parse_header(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError) as error:
        raise CheckError(f"cannot read: {error}") from error


class Sources:
    """Module sources in the project, its fetched dependencies and the toolchain."""

    def __init__(self, root: Path):
        packages = root / ".lake" / "packages"
        if not packages.is_dir():
            raise CheckError(f"dependency sources not found: {packages} is missing; fetch them "
                             "first (`lake exe cache get`)")
        try:
            prefix = subprocess.run(["lean", "--print-prefix"], cwd=root, text=True,
                                    capture_output=True, timeout=120, check=True).stdout.strip()
        except (OSError, subprocess.SubprocessError) as error:
            raise CheckError(f"cannot locate the Lean toolchain (`lean --print-prefix`): {error}; "
                             "install the pinned toolchain") from error
        lean_src = Path(prefix) / "src" / "lean"
        if not lean_src.is_dir():
            raise CheckError(f"toolchain sources not found at {lean_src}")
        self.roots = [root, *sorted(p for p in packages.iterdir() if p.is_dir()),
                      lean_src, lean_src / "lake"]
        self.paths: dict[str, Path | None] = {}
        self.edges: dict[str, list[str]] = {}
        self.unresolved: set[str] = set()
        self.unreadable: dict[str, str] = {}

    def resolve(self, module: str) -> Path | None:
        if module not in self.paths:
            relative = Path(*module.split(".")).with_suffix(".lean")
            self.paths[module] = next((r / relative for r in self.roots
                                       if (r / relative).is_file()), None)
        return self.paths[module]

    def public_edges(self, module: str) -> list[str]:
        """Modules that `module` re-exports: its non-`meta` public imports (every non-`meta`
        import if it is not a `module` file)."""
        if module not in self.edges:
            path = self.resolve(module)
            edges = []
            if path is None:
                self.unresolved.add(module)
            else:
                try:
                    header = read_header(path)
                except CheckError as error:
                    self.unreadable[module] = str(error)
                else:
                    edges = [i.module for i in header.imports if i.public and not i.meta]
            self.edges[module] = edges
        return self.edges[module]

    def exports(self, module: str) -> dict[str, str | None]:
        """Public re-export closure of `module`, as a parent map for chain reconstruction."""
        parent: dict[str, str | None] = {module: None}
        queue = deque([module])
        while queue:
            current = queue.popleft()
            for imported in self.public_edges(current):
                if imported not in parent:
                    parent[imported] = current
                    queue.append(imported)
        return parent


def chain(parent: dict[str, str | None], target: str) -> str:
    out: list[str] = []
    current: str | None = target
    while current is not None:
        out.append(current)
        current = parent[current]
    return " → ".join(reversed(out))


def findings(header: Header, sources: Sources) -> list[tuple[int, str]]:
    """(line, message) for each redundant import of a parsed header."""
    if header.keep_all:
        return []
    found = []
    closures: dict[str, dict[str, str | None]] = {}
    imports = header.imports
    for idx, imp in enumerate(imports):
        if imp.meta or imp.all or imp.keep:
            continue
        for jdx, sup in enumerate(imports):
            if jdx == idx or sup.meta or (imp.public and not sup.public):
                continue
            if sup.module == imp.module:
                if sup.public == imp.public and jdx > idx:
                    continue  # report an exact duplicate once, at the later line
                found.append((imp.line, f"redundant import {imp.module} "
                                        f"(duplicate of line {sup.line})"))
                break
            if sup.module not in closures:
                closures[sup.module] = sources.exports(sup.module)
            parent = closures[sup.module]
            if imp.module in parent:
                found.append((imp.line, f"redundant import {imp.module} (already supplied by "
                                        f"{sup.module} via {chain(parent, imp.module)})"))
                break
    return found


def git(root: Path, *args: str) -> str:
    result = subprocess.run(["git", "-C", str(root), *args], text=True, capture_output=True,
                            check=False)
    if result.returncode:
        raise CheckError(f"git {args[0]} failed: {result.stderr.strip() or 'no diagnostic'}")
    return result.stdout


def changed_files(root: Path, ref: str) -> list[str]:
    """`.lean` files that differ from the merge base with `ref` (committed, staged, unstaged or
    untracked), excluding deletions."""
    base = git(root, "merge-base", ref, "HEAD").strip()
    changed = git(root, "diff", "--name-only", "-z", "--no-renames", "--diff-filter=d", base,
                  "--", "*.lean")
    untracked = git(root, "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean")
    return sorted({p for p in (changed + untracked).split("\0") if p})


def skip_reason(root: Path, path: Path) -> str | None:
    try:
        relative = path.resolve().relative_to(root)
    except ValueError:
        return None
    if relative.parts and relative.parts[0] in GENERATED:
        return "generated or dependency location"
    return FROZEN.get(relative.as_posix())


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Report imports that another import of the same Lean file already supplies.")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="project root whose .lake/packages holds the dependency sources")
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--files", nargs="+", metavar="PATH", help="Lean files to check")
    selection.add_argument("--changed-since", metavar="REF",
                           help="check the .lean files changed since the merge base with REF")
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        if args.files is not None:
            selected = [(name, Path(name)) for name in args.files]
        else:
            selected = [(name, root / name) for name in changed_files(root, args.changed_since)]
    except CheckError as error:
        print(f"redundant imports: {error}", file=sys.stderr)
        return 2

    status = 0
    headers = []
    for name, path in selected:
        reason = skip_reason(root, path)
        if reason is not None:
            print(f"{name}: skipped ({reason})", file=sys.stderr)
            continue
        if not path.is_file():
            print(f"{name}: no such file", file=sys.stderr)
            status = 2
            continue
        try:
            headers.append((name, read_header(path)))
        except CheckError as error:
            print(f"{name}: cannot parse header: {error}", file=sys.stderr)
            status = 2
    if not headers:
        print("redundant imports: no Lean files to check", file=sys.stderr)
        return status
    try:
        sources = Sources(root)
    except CheckError as error:
        print(f"redundant imports: {error}", file=sys.stderr)
        return 2

    reported = 0
    for name, header in headers:
        for line, message in findings(header, sources):
            print(f"{name}:{line}: {message}")
            reported += 1
            status = max(status, 1)

    if sources.unresolved:
        print("note: no source found for " + ", ".join(sorted(sources.unresolved))
              + " (treated as re-exporting nothing)", file=sys.stderr)
    for module, error in sorted(sources.unreadable.items()):
        print(f"note: cannot read the header of {module}: {error} (treated as re-exporting "
              "nothing)", file=sys.stderr)
    summary = f"redundant imports: {len(headers)} file(s) checked, {reported} redundant import(s)"
    if reported:
        summary += ("; remove them, or keep one deliberately with `-- shake: keep` on its line "
                    "(CONTRIBUTING.md)")
    print(summary, file=sys.stderr)
    return status


if __name__ == "__main__":
    sys.exit(main())
