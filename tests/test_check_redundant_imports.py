"""Redundant-import check on disposable source trees; no Lean build or network is needed.

The historical fixtures reproduce, module for module, the public re-export chains of the pinned
Mathlib that made imports redundant in PRs #206 and #238.
"""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


REPO = Path(__file__).resolve().parents[1]
CHECKER = REPO / "scripts" / "check_redundant_imports.py"

# Verbatim headers before the fixes (#206 at 962833655dafbaa1050ff19e197d54b279e73d93, #238 at
# 3a9aa4876a1e9e3e05cee2f6a7114386d4f59824), through the first command.
EXPONENTIAL_DECAY_206 = """\
/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Asymptotics.Basic
import SphereCeti.Analysis.SpecialFunctions.Exp

/-!
# Schwartz functions from exponential derivative bounds
-/

public section
"""
SQRT_EXPONENTIAL_DECAY_238 = """\
/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Asymptotics.Basic
import SphereCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Schwartz functions from square-root exponential derivative bounds
-/

public section
"""
# SphereCeti/Analysis/Distribution/SchwartzSpace/Basic.lean at both commits (unchanged on main).
SCHWARTZ_BASIC = """\
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Constructing Schwartz functions from bounds at infinity
-/
"""
# Public re-export chains in the pinned Mathlib (lake-manifest.json), one `public import` per step.
TO_ASYMPTOTICS = [
    "Mathlib.Analysis.Distribution.SchwartzSpace.Basic",
    "Mathlib.MeasureTheory.Function.L2Space",
    "Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner",
    "Mathlib.Analysis.InnerProductSpace.Continuous",
    "Mathlib.Analysis.Normed.Operator.BoundedLinearMaps",
    "Mathlib.Analysis.Asymptotics.Prod",
    "Mathlib.Analysis.Asymptotics.Basic",
    "Mathlib.Analysis.Asymptotics.Defs",
]
TO_EXP = [
    "Mathlib.MeasureTheory.Function.L2Space",
    "Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions",
    "Mathlib.MeasureTheory.Function.LpSpace.Basic",
    "Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov",
    "Mathlib.MeasureTheory.Function.LpSeminorm.Basic",
    "Mathlib.MeasureTheory.Function.LpSeminorm.Defs",
    "Mathlib.Analysis.SpecialFunctions.Pow.NNReal",
    "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "Mathlib.Analysis.SpecialFunctions.Pow.Complex",
    "Mathlib.Analysis.SpecialFunctions.Complex.Log",
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Analysis.SpecialFunctions.Exp",
]
SCHWARTZ = "SphereCeti.Analysis.Distribution.SchwartzSpace.Basic"


def via(*modules):
    return " → ".join(modules)


class Project:
    """A disposable project with fetched-dependency and toolchain stand-ins."""

    def __init__(self, base: Path):
        self.root = base / "project"
        (self.root / ".lake" / "packages" / "dep").mkdir(parents=True)
        prefix = base / "toolchain"
        self.write_to(prefix / "src" / "lean" / "Init.lean", "prelude\n")
        (prefix / "src" / "lean" / "lake").mkdir()
        tools = base / "bin"
        tools.mkdir()
        lean = tools / "lean"
        lean.write_text(f"#!/bin/sh\nprintf '%s\\n' '{prefix}'\n")
        lean.chmod(0o755)
        self.env = {**os.environ, "PATH": f"{tools}{os.pathsep}{os.environ.get('PATH', '')}",
                    "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

    @staticmethod
    def write_to(target: Path, source: str) -> Path:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(source)
        return target

    def write(self, path: str, source: str) -> str:
        self.write_to(self.root / path, source)
        return path

    def dep(self, module: str, source: str, package: str = "dep") -> None:
        relative = Path(*module.split(".")).with_suffix(".lean")
        self.write_to(self.root / ".lake" / "packages" / package / relative, source)

    def run(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, str(CHECKER), "--root", str(self.root), *args],
                              cwd=self.root, env=self.env, capture_output=True, text=True,
                              timeout=60)

    def git(self, *args: str) -> None:
        subprocess.run(["git", "-C", str(self.root), "-c", "user.name=Test",
                        "-c", "user.email=test@example.com", *args],
                       env=self.env, check=True, capture_output=True)


class RedundantImportsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="sphereceti-imports-")
        self.addCleanup(temp.cleanup)
        self.project = Project(Path(temp.name))
        self.project.dep("Dep.A", "module\n")
        self.project.dep("Dep.B", "module\n\npublic import Dep.A\n")
        self.project.dep("Dep.C", "module\n\npublic import Dep.B\n")

    def check(self, source: str, path: str = "SphereCeti/F.lean") -> subprocess.CompletedProcess:
        self.project.write(path, source)
        return self.project.run("--files", path)

    def assert_reports(self, result, *lines):
        self.assertEqual(result.stdout.splitlines(), list(lines), result.stderr)
        self.assertEqual(result.returncode, 1 if lines else 0, result.stderr)

    def test_public_import_supplied_through_a_public_chain(self):
        result = self.check("module\n\npublic import Dep.C\npublic import Dep.A\n")
        self.assert_reports(result, "SphereCeti/F.lean:4: redundant import Dep.A (already "
                                    f"supplied by Dep.C via {via('Dep.C', 'Dep.B', 'Dep.A')})")

    def test_private_import_of_a_dependency_is_not_reexported(self):
        self.project.dep("Dep.P", "module\n\nimport Dep.A\n")
        self.assert_reports(self.check("module\n\nimport Dep.P\nimport Dep.A\n"))

    def test_private_import_does_not_supply_a_public_import(self):
        # Dropping the public import would shrink what the file re-exports.
        self.assert_reports(self.check("module\n\nimport Dep.B\npublic import Dep.A\n"))
        self.assert_reports(self.check("module\n\npublic import Dep.B\nimport Dep.A\n"),
                            "SphereCeti/F.lean:4: redundant import Dep.A (already supplied by "
                            f"Dep.B via {via('Dep.B', 'Dep.A')})")
        self.assert_reports(self.check("module\n\nimport Dep.B\nimport Dep.A\n"),
                            "SphereCeti/F.lean:4: redundant import Dep.A (already supplied by "
                            f"Dep.B via {via('Dep.B', 'Dep.A')})")

    def test_meta_imports_and_import_all_are_never_reported_or_followed(self):
        self.project.dep("Dep.M", "module\n\npublic meta import Dep.A\n")
        # `meta import` and `import all` lines stay even when another import supplies the module.
        self.assert_reports(self.check("module\n\npublic import Dep.B\nmeta import Dep.A\n"
                                       "import all Dep.A\n"))
        # A `meta` import supplies nothing; a dependency's `public meta import` re-exports nothing.
        self.assert_reports(self.check("module\n\npublic meta import Dep.B\nimport Dep.A\n"))
        self.assert_reports(self.check("module\n\npublic import Dep.M\nimport Dep.A\n"))

    def test_shake_keep_annotations(self):
        redundant = "module\n\npublic import Dep.B\nimport Dep.A\n"
        self.assert_reports(self.check("module\n\npublic import Dep.B\n"
                                       "import Dep.A -- shake: keep\n"))
        self.assert_reports(self.check(redundant.replace("module", "module -- shake: keep-all")))
        # Lake attaches the comments after a token to that token: these belong to `module` and to
        # `import Dep.A`.
        self.assert_reports(self.check(redundant.replace("module\n",
                                                         "module\n-- shake: keep-all\n")))
        self.assert_reports(self.check(redundant + "-- shake: keep\nimport Dep.X\n"))
        # An annotation keeps only its own import, and a module doc is not a comment.
        finding = ("SphereCeti/F.lean:4: redundant import Dep.A (already supplied by Dep.B via "
                   f"{via('Dep.B', 'Dep.A')})")
        self.assert_reports(self.check(redundant + "import Dep.X -- shake: keep\n"), finding)
        self.assert_reports(self.check(redundant + "/-! Mark it with `-- shake: keep`. -/\n"),
                            finding)

    def test_duplicate_imports(self):
        self.assert_reports(self.check("module\n\nimport Dep.A\nimport Dep.X\nimport Dep.A\n"),
                            "SphereCeti/F.lean:5: redundant import Dep.A (duplicate of line 3)")
        # The private copy goes, whichever comes first; the public one stays.
        self.assert_reports(self.check("module\n\nimport Dep.A\npublic import Dep.A\n"),
                            "SphereCeti/F.lean:3: redundant import Dep.A (duplicate of line 4)")
        self.assert_reports(self.check("module\n\npublic import Dep.A\nimport Dep.A\n"),
                            "SphereCeti/F.lean:4: redundant import Dep.A (duplicate of line 3)")

    def test_nested_comments_in_headers(self):
        self.project.dep("Dep.N", "/- Copyright /- nested -/ import Dep.X -/\nmodule\n"
                                  "/- c -/ public /- d -/ import /- e -/ «Dep».«A»"
                                  " -- import Dep.Y\n")
        result = self.check(
            "/- Copyright /- nested -/ still a comment: import Dep.A -/\n"  # 1
            "module\n"                                                       # 2
            "-- public import Dep.A\n"                                       # 3
            "public import Dep.N /- trailing /- nested -/ comment -/\n"      # 4
            "/- public import Dep.A -/ import Dep.X\n"                       # 5
            "import Dep.A--comment without a space\n"                        # 6
            "/-! A module doc ends the header:\n"                            # 7
            "import Dep.A\n"                                                 # 8
            "-/\n")
        self.assert_reports(result, "SphereCeti/F.lean:6: redundant import Dep.A (already supplied "
                                    f"by Dep.N via {via('Dep.N', 'Dep.A')})")

    def test_every_import_of_a_non_module_file_is_public(self):
        self.project.dep("Dep.Plain", "import Dep.A\n")
        expected = ("SphereCeti/F.lean:{}: redundant import Dep.A (already supplied by {} via {})")
        self.assert_reports(self.check("import Dep.Plain\nimport Dep.A\n"),
                            expected.format(2, "Dep.Plain", via("Dep.Plain", "Dep.A")))
        self.assert_reports(self.check("module\n\npublic import Dep.Plain\npublic import Dep.A\n"),
                            expected.format(4, "Dep.Plain", via("Dep.Plain", "Dep.A")))
        self.assert_reports(self.check("import Dep.C\nimport Dep.A\n"),
                            expected.format(2, "Dep.C", via("Dep.C", "Dep.B", "Dep.A")))

    def test_frozen_and_generated_files_are_skipped(self):
        redundant = "module\n\npublic import Dep.B\npublic import Dep.A\n"
        paths = ("SphereCeti.lean", "SphereCetiRoadmap/Pinned.lean", ".lake/packages/dep/G.lean")
        for path in paths:
            self.project.write(path, redundant)
        result = self.project.run("--files", *paths)
        self.assert_reports(result)
        self.assertIn("SphereCetiRoadmap/Pinned.lean: skipped (frozen", result.stderr)
        self.assertIn("SphereCeti.lean: skipped (library root", result.stderr)
        self.assertIn(".lake/packages/dep/G.lean: skipped (generated", result.stderr)

    def test_changed_since_checks_files_changed_from_the_merge_base(self):
        redundant = "module\n\npublic import Dep.B\nimport Dep.A\n"
        clean = "module\n\npublic import Dep.B\n"
        p = self.project
        p.write(".gitignore", "/.lake/\n")
        for path in ("SphereCeti/Unchanged.lean", "SphereCeti.lean",
                     "SphereCetiRoadmap/Pinned.lean"):
            p.write(path, redundant)
        for name in ("Committed", "Worktree", "Deleted"):
            p.write(f"SphereCeti/{name}.lean", clean)
        p.git("init", "-q", "-b", "main")
        p.git("add", "-A")
        p.git("commit", "-q", "-m", "base")
        p.git("checkout", "-q", "-b", "feature")
        p.write("SphereCeti/Committed.lean", redundant)
        p.write("SphereCeti/Added.lean", redundant)
        p.write("SphereCeti.lean", redundant + "-- edited\n")
        p.write("SphereCetiRoadmap/Pinned.lean", redundant + "-- edited\n")
        p.write("notes.md", "not Lean\n")
        (p.root / "SphereCeti/Deleted.lean").unlink()
        p.git("add", "-A")
        p.git("commit", "-q", "-m", "feature")
        p.write("SphereCeti/Worktree.lean", redundant)  # unstaged
        p.write("SphereCeti/Untracked.lean", redundant)
        # Main moves on after the branch point; only the merge base counts.
        p.git("stash", "-q", "-u")
        p.git("checkout", "-q", "main")
        p.write("SphereCeti/Unchanged.lean", redundant + "-- edited on main\n")
        p.git("commit", "-q", "-am", "main moves")
        p.git("checkout", "-q", "feature")
        p.git("stash", "pop", "-q")

        result = p.run("--changed-since", "main")
        finding = ":4: redundant import Dep.A (already supplied by Dep.B via Dep.B → Dep.A)"
        self.assert_reports(result, *(f"SphereCeti/{name}.lean{finding}"
                                      for name in ("Added", "Committed", "Untracked", "Worktree")))
        self.assertIn("SphereCetiRoadmap/Pinned.lean: skipped (frozen", result.stderr)
        self.assertIn("SphereCeti.lean: skipped (library root", result.stderr)

    def test_changed_since_without_lean_changes_needs_no_dependencies(self):
        p = self.project
        shutil.rmtree(p.root / ".lake")
        p.write("README.md", "start\n")
        p.git("init", "-q", "-b", "main")
        p.git("add", "-A")
        p.git("commit", "-q", "-m", "base")
        p.write("README.md", "changed\n")
        result = p.run("--changed-since", "main")
        self.assert_reports(result)
        self.assertIn("no Lean files to check", result.stderr)

    def test_errors_exit_two(self):
        p = self.project
        missing = p.run("--files", "SphereCeti/Missing.lean")
        self.assertEqual(missing.returncode, 2)
        self.assertIn("SphereCeti/Missing.lean: no such file", missing.stderr)
        # Findings are still printed when another file cannot be parsed.
        p.write("SphereCeti/Truncated.lean", "module\n\nimport\n")
        p.write("SphereCeti/F.lean", "module\n\nimport Dep.A\nimport Dep.A\n")
        mixed = p.run("--files", "SphereCeti/Truncated.lean", "SphereCeti/F.lean")
        self.assertEqual(mixed.returncode, 2)
        self.assertIn("SphereCeti/Truncated.lean: cannot parse header: truncated import at line 3",
                      mixed.stderr)
        self.assertEqual(mixed.stdout, "SphereCeti/F.lean:4: redundant import Dep.A "
                                       "(duplicate of line 3)\n")
        p.git("init", "-q")
        bad_ref = p.run("--changed-since", "no-such-ref")
        self.assertEqual(bad_ref.returncode, 2)
        self.assertIn("git merge-base failed", bad_ref.stderr)
        shutil.rmtree(p.root / ".lake")
        no_deps = p.run("--files", "SphereCeti/F.lean")
        self.assertEqual(no_deps.returncode, 2)
        self.assertIn("dependency sources not found", no_deps.stderr)

    def history_project(self):
        """Mathlib's chains to Asymptotics.Defs and SpecialFunctions.Exp, and SphereCeti's
        SchwartzSpace.Basic, as at the pinned revisions."""
        p = self.project
        public_imports: dict[str, list[str]] = {}
        for chain in (TO_ASYMPTOTICS, TO_EXP):
            for module, imported in zip(chain, chain[1:]):
                public_imports.setdefault(module, []).append(imported)
            public_imports.setdefault(chain[-1], [])
        for module, imported in public_imports.items():
            p.dep(module, "module\n\n" + "".join(f"public import {i}\n" for i in imported),
                  package="mathlib")
        p.write("SphereCeti/Analysis/Distribution/SchwartzSpace/Basic.lean", SCHWARTZ_BASIC)
        return p

    def test_history_206_exponential_decay(self):
        p = self.history_project()
        path = p.write("SphereCeti/Analysis/Distribution/SchwartzSpace/ExponentialDecay.lean",
                       EXPONENTIAL_DECAY_206)
        to_defs = via(SCHWARTZ, *TO_ASYMPTOTICS)
        to_exp = via(SCHWARTZ, TO_ASYMPTOTICS[0], *TO_EXP)
        to_basic = via(SCHWARTZ, *TO_ASYMPTOTICS[:-1])
        self.assert_reports(
            p.run("--files", path),
            f"{path}:10: redundant import Mathlib.Analysis.Asymptotics.Defs (already supplied by "
            f"{SCHWARTZ} via {to_defs})",
            f"{path}:11: redundant import Mathlib.Analysis.SpecialFunctions.Exp (already supplied "
            f"by {SCHWARTZ} via {to_exp})",
            f"{path}:13: redundant import Mathlib.Analysis.Asymptotics.Basic (already supplied by "
            f"{SCHWARTZ} via {to_basic})")

    def test_history_238_sqrt_exponential_decay(self):
        p = self.history_project()
        path = p.write("SphereCeti/Analysis/Distribution/SchwartzSpace/SqrtExponentialDecay.lean",
                       SQRT_EXPONENTIAL_DECAY_238)
        # Mathlib.Analysis.SpecialFunctions.Sqrt is not re-exported by SchwartzSpace.Basic; that
        # the file used only its Real.Sqrt part is a `lake shake` finding, out of scope here.
        self.assert_reports(
            p.run("--files", path),
            f"{path}:10: redundant import Mathlib.Analysis.Asymptotics.Defs (already supplied by "
            f"{SCHWARTZ} via {via(SCHWARTZ, *TO_ASYMPTOTICS)})",
            f"{path}:13: redundant import Mathlib.Analysis.Asymptotics.Basic (already supplied by "
            f"{SCHWARTZ} via {via(SCHWARTZ, *TO_ASYMPTOTICS[:-1])})")


@unittest.skipUnless((REPO / ".lake" / "packages" / "mathlib").is_dir() and shutil.which("lean"),
                     "needs this checkout's fetched dependencies and the pinned toolchain")
class RealDependenciesTest(unittest.TestCase):
    """The historical headers against this checkout's real dependency sources."""

    def flagged(self, source: str) -> set[str]:
        with tempfile.TemporaryDirectory(prefix="sphereceti-imports-") as temp:
            path = Path(temp) / "Historical.lean"
            path.write_text(source)
            result = subprocess.run([sys.executable, str(CHECKER), "--root", str(REPO),
                                     "--files", str(path)], cwd=REPO, capture_output=True,
                                    text=True, timeout=300)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        return {line.split("redundant import ", 1)[1].split()[0]
                for line in result.stdout.splitlines()}

    def test_history_206_and_238(self):
        self.assertEqual(self.flagged(EXPONENTIAL_DECAY_206),
                         {"Mathlib.Analysis.Asymptotics.Defs", "Mathlib.Analysis.Asymptotics.Basic",
                          "Mathlib.Analysis.SpecialFunctions.Exp"})
        self.assertEqual(self.flagged(SQRT_EXPONENTIAL_DECAY_238),
                         {"Mathlib.Analysis.Asymptotics.Defs",
                          "Mathlib.Analysis.Asymptotics.Basic"})


if __name__ == "__main__":
    unittest.main()
