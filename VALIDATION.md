# Validation status

On the pinned Lean 4.37.0-rc1 toolchain, `lake exe cache get` followed by `lake build` elaborates
every target signature locally; the only warnings are the intentional `sorry` markers in the
target-signature files. CI runs the same elaboration and audit checks.

What has been checked in this repository:

- `python3 scripts/check_roadmap.py` passes;
- the Lean, TauCeti, Mathlib, and Sphere-Packing pins agree across the toolchain, Lake files,
  README, and provenance record;
- the committed Lake manifest contains the exact TauCeti revision and the Mathlib revision resolved
  by that TauCeti snapshot;
- every local link in the roadmap's own Markdown documents resolves;
- the target files contain no theorem whose stated conclusion is merely `True`, and end with final
  newlines;
- the target-signature files contain 275 intentional `sorry` commands;
- the full Lean elaboration passes locally:

```bash
lake exe cache get
lake build
```

The GitHub workflow runs the static consistency check and the complete classified-source build
and compiled audit, restoring Mathlib from its cache and Tau Ceti from its public Lake artifact
service.  Elaboration fixes must preserve the mathematical target boundaries rather than
weaken them merely to satisfy the parser or typechecker.

## Compiled admission policy

The separate `SphereCetiRoadmap` library contains the target modules; the `SphereCeti` library
remains admission-free. The integration audit inventories 625 compiled declarations (86 in
`Pinned`, 539 in `Suggested`), including 359 with transitive `sorryAx` dependencies, and no lint
findings. The 275 textual `sorry` commands above are a different count: generated declarations
and dependents also enter the compiled admission ledger.

The 2026-11-10 dependency update moves TauCeti from `271e1af` (Lean 4.36.0-rc1, Mathlib
`2cabef9`) to `83769e4` (Lean 4.36.0-rc2, Mathlib `1b1ccf4`).  On the unchanged target file the
newer graph breaks only three Layer 0 `#check` lines, all TauCeti renames, and with those renamed
the inventory and admission ledger are exactly those of the rc1 pin.  The update then replaces
the targets that TauCeti now supplies:

- nine declarations are deleted: the eight `ThetaSeries` stand-ins (`thetaSeries_neg_inv`,
  `thetaForm`, `coe_thetaForm`, `qExpansion_thetaForm_coeff`, `thetaForm_eq_E₄`,
  `representationNumber_two_rank_eight`, `thetaForm_rank_24`, `coe_thetaForm_rank_24_rootless`),
  now typed `example`s against TauCeti, and `Leech.kissingNumber_integralLattice`, now an
  `example` proved by `TauCeti.kissingNumber_leechLattice`;
- `E8.even_unimodular_rank_eight_unique` is proved from TauCeti's classification and leaves the
  ledger;
- `IntegralPresentation.isIntegral_real`, `ratModelIsometry`, and `ratModelIsometry_single` are new
  bridge targets to TauCeti's rational model, and enter the ledger.  The `@[simp]` lemma
  `ratModelIsometry_single` has a `simp` example checking that it fires inside a sum;
- `scripts/check_roadmap.py` checks uses, not mere mentions: each TauCeti theta API must be applied
  in the proof of a `sorry`-free `example` in `section ThetaSeries`, and `isEven_real` and
  `isUnimodular_real` must be proved from TauCeti's `ratModel` comparisons transported along
  `P.ratModelIsometry`, which must be typed as an isometry into `ZLattice.ratModel`;
- `IntegralPresentation.isEven_real` and `isUnimodular_real`, the three `Theta` corollaries,
  `E8.theta_eq_E4`, `Leech.shellCard_four`, and `Leech.theta_eq_E4_cubed_sub_720_Delta` are now
  short proofs from TauCeti results and the remaining bridge targets.  They lose their textual
  `sorry` but stay in the ledger through those targets;
- five compiler-generated declarations without a `sorryAx` dependency are new: the equation lemmas
  `Theta.latticeTheta.eq_1`, `Theta.E4.eq_1`, and `Theta.rootCard.eq_1`, a match auxiliary of
  `E8.even_unimodular_rank_eight_unique`, and a proof auxiliary of `ratModelIsometry`.

The ledger therefore loses ten entries and gains three (341 to 334), and the textual count drops
from 268 to 253.  The audit's linter set, including Mathlib's default `tacticAlt` linter, is
unchanged by the update.

Statement corrections after the 2026-11-17 mathematical review on PR #1 keep every count: 253
textual `sorry` commands, 593 declarations, 334 admissions.  Equal counts do not validate changed
statements; these corrections need mathematical review in their own right:

- the central-pair Fourier identity `Contour.fourier_centralComponent` now assumes the inversion
  law with the negated sign, because `z ↦ -1/z` reverses the orientation of the central segment
  relative to `verticalRay`.  The four `…Kernels_law_centralRay` targets carry the negated
  eigenvalue, and the six-piece assemblies are unchanged;
- the review's proposed sign change in `E8.magicProfile` is not adopted.  With `b` defined by the
  contour convention of Viazovska's (52), `g = (πi/8640) a - (i/(240π)) b` is the function of
  (62): Theorem 4's printed `+` agrees with (58) but not with (52)–(53).  The docstring of
  `E8.magicProfile` records the coefficient check, and MIGRATION K5 follows.  The `-1` kernels
  use the corrected `J₆` sign of (52);
- `Leech.magic_zero_iff` becomes `Leech.magic_zero_iff_of_two_le_norm`, stated for `‖x‖ ≥ 2`, the
  scope of the published proof.  The ledger entry is renamed.  `E8.magic_zero_iff` and both
  Fourier-side zero sets keep their global statements.

The real-isometry adapter gains a pointwise target, `IntegralPresentation.realIsometryOfIsometry_basis`:
on each basis vector of the source presentation, the real isometry agrees with the given TauCeti
isometry in the target presentation's coordinates.  `realIsometry_maps_carrier` alone does not
determine the extension (for `ℤ ⊂ ℝ`, the identity and negation have the same image).  The new
target adds one textual `sorry`, one declaration, and one admission: 254, 594, and 335.

`policy/audits.json` proposes the exact 359-entry ledger for human review with this roadmap.
The profile’s `phase = "roadmap"` and `roadmap_approved = true` describe the state proposed
for landing; checking out the PR does not approve that policy. The authoritative gate continues
to use its already-approved tooling and policy. Initial adoption of the admission policy requires
human review, separately from successful candidate validation. No automation is enabled here.

```bash
python3 scripts/check_roadmap.py
lake env python3 -I scripts/check_audits.py
```

## Specification change of 2026-12-14: reuse of TauCeti

This change keeps the pins (Lean `v4.36.0-rc2`, TauCeti `83769e4`, Mathlib `1b1ccf4`); every new
statement elaborates against them.  Results that exist only at the planned shared revision
TauCeti `e0c9948` are recorded in prose as post-migration targets, not compiled.  The ledger was
regenerated from the compiled report of `scripts/check_audits.py --report`: its entries are
exactly the roadmap declarations whose axioms include `sorryAx`, sorted by module and name, with
the existing per-module reasons.

- Layer 6 representation numbers.  `E8.representationNumber_lattice`,
  `E8.representationNumber_lattice_two_mul`, and `Leech.representationNumber_lattice_two_mul` are
  short proofs from TauCeti's `Isometry.representationNumber_eq`,
  `representationNumber_typeE₈RootLattice_two_mul`, and `representationNumber_leechLattice_two_mul`
  and the existing bridge targets.  They add no textual `sorry`, but enter the ledger through
  `E8.integralPresentation`, `IntegralPresentation.shellEquiv`, `E8.integralLatticeIsometry`, and
  `Leech.representationNumber_lattice`: 254 textual `sorry` commands, 597 declarations, 338
  admissions.
- Critical path for optimality.  Thirteen new targets, each with one textual `sorry`: the
  count-to-volume bridge of Layer 3
  (`SpherePacking.encard_mul_volume_ball_le_volume_balls_inter_ball`,
  `volume_balls_inter_ball_le_encard_mul_volume_ball`,
  `density_le_of_limsup_encard_div_volume_le`, `density_eq_of_tendsto_encard_div_volume`); the
  real-part entry points of Layer 4 (`CohnElkies.density_le_of_re`,
  `constant_le_volume_ball_of_re_eq`) and the Poisson normalization lemma
  `apply_zero_eq_fourier_apply_zero_of_minusPart`; and, in each dimension, the three milestone-1
  statements of Layer 9 (`magicMinusProfile_two_mul_eq_zero`, `magic_zero_eq_fourier_magic_zero`,
  `fourier_magic_re_zero_pos`).  Two sorry-free `example`s check that milestone 1 composes with the
  existing weak-sign targets into an upper bound for `SpherePackingConstant 8` and
  `SpherePackingConstant 24`.  No existing target changes: 267 textual `sorry` commands, 610
  declarations, 351 admissions.
- Rootless rank-24 uniqueness by the direct route.  Five new targets, each with one textual
  `sorry`: `Leech.representationNumber_two_mul_eq_of_isRootless` (M2a, first step),
  `Leech.exists_frame_of_isRootless` (M2a), `Leech.isTypeII_frameCode` and
  `Leech.nonempty_isometry_of_isPermutationEquivalent_frameCode` (M2b), and
  `Leech.isPermutationEquivalent_golayCode_of_isTypeII` (M2c).  Both M2b targets are stated about
  the new sorry-free definition `Leech.frameCode L v`: with `F(x)_i = (x, v_i)`, the span over
  `ZMod 2` of the reductions of the integer vectors `a` with `2a = F(x)` for some `x ∈ L`.  It and
  its proof auxiliary `frameCode._proof_1` are compiled declarations without a `sorryAx`
  dependency.  All other objects are at the pin; the counting steps of M2a are recorded in
  `MIGRATION.md` as post-migration statements.  The first target is provable at the pin from
  TauCeti alone: a proof through the real model with no `sorryAx` dependency was checked locally,
  and is left to a library PR.  A sorry-free `example` checks that the three steps give
  `Leech.rootless_even_unimodular_rank_twentyFour_unique`, whose statement is unchanged: 272
  textual `sorry` commands, 617 declarations, 356 admissions.

## Dependency update of 2026-12-14

The pin moves from TauCeti `83769e4` (Lean `v4.36.0-rc2`, Mathlib `1b1ccf4`) to the shared revision
TauCeti `e0c9948` (Lean `v4.37.0-rc1`, Mathlib `9a422c5`), MIGRATION A1, step 3.  It adds no
targets and changes no target statement.  The only edits to the target files are the Poisson
import of `Suggested.lean` (`TauCeti.Analysis.Fourier.Poisson.Lattice`) and the toolchain sentence
of `Pinned.lean`'s module docstring.

- The textual `sorry` count stays 272 and the ledger stays exactly 356 entries: the roadmap
  declarations with a `sorryAx` dependency are the same set as before.
- Compiled roadmap declarations go from 617 to 622 (86 `Pinned`, 536 `Suggested`).  The five new
  ones are what the newer compiler generates for the `match` in
  `MagicFunction.FourierSign.scalar`: two equation lemmas, two congruence equations and a
  splitter.  None has a `sorryAx` dependency, so none is ledgered.
- The library has 154 classified sources instead of 155 (`SchwartzSpace/Dilation.lean` is
  deleted) and nine fewer compiled declarations.  Eleven are gone: the duplicates
  `SchwartzMap.dilate`, `dilate_apply`, `fourier_dilate_apply`, `fourier_fourier_apply` and
  `TauCeti.jacobiTheta₂_add_one_right`, all supplied by TauCeti now, four private proof auxiliaries
  of the deleted `dilate`, and two generated `simp` auxiliaries in `Fourier/PoissonSummation.lean`.
  Two generated auxiliaries are new.  The audit checks 2084 owned declarations, against 2088
  before; the axioms of 34 generated proof auxiliaries change within `propext`,
  `Classical.choice` and `Quot.sound`.
- The audit's linter set loses `checkType`, which Batteries removed from its default set; the
  policy must list that set exactly.

Checked at the new pin: `lake build SphereCeti` and `lake build SphereCetiRoadmap` (no warnings
other than the 272 intentional `sorry` markers), `python3 scripts/check_roadmap.py`,
`lake env python3 scripts/check_modules.py` (154 modules), and
`lake env python3 -I scripts/check_audits.py` (154 sources, 2084 owned declarations, 356 ledgered
roadmap admissions).  A scan of every public SphereCeti name against the compiled Mathlib and
TauCeti's full source tree finds no remaining duplicate apart from eight compiler-generated `eq_1`
and `congr_simp` lemmas, which Lean accepts from several modules: a file importing every module
involved elaborates.

## Specification change of 2026-12-16: the e0c9948 results

This change keeps the pins (Lean `v4.37.0-rc1`, TauCeti `e0c9948`, Mathlib `9a422c5`).  It is the
roadmap change of MIGRATION A1, step 3: `Suggested.lean` imports the TauCeti results first available
at `e0c9948` (eight new TauCeti imports and sixteen `#check` lines).  A result whose statement
already gives what the roadmap needs is used directly, through a sorry-free typed `example`; a
target is added only where TauCeti proves a statement for `leechLattice` alone and the roadmap needs
it for an arbitrary rootless lattice.  No existing target statement changes, and the snapshot
supplies none of the existing targets.  The ledger was regenerated from the compiled report of
`scripts/check_audits.py --report`, as in the specification change of 2026-12-14.

- Twelve sorry-free `example`s, which compile to no declaration.  Four concern ball volumes: from
  `TauCeti.unitBallVolume_eight`, `unitBallVolume_twentyFour` and
  `volume_ball_eq_unitBallVolume_mul`, the ball of radius `√2 / 2` in `V 8` has volume
  `ENNReal.ofReal (π ^ 4 / 384)` and the unit ball in `V 24` has volume
  `ENNReal.ofReal (π ^ 12 / 12!)` (Layer 6), and milestone 1 of Layer 9 bounds
  `SpherePackingConstant 8` and `SpherePackingConstant 24` by these constants.  Eight concern M2a:
  `r_L(8) = 398034000`, from the target `Leech.representationNumber_two_mul_eq_of_isRootless` at
  `m = 4` and `TauCeti.ncard_vectorsOfNorm_eight_leechLattice`; the nonsingularity of `Q₂` on
  `L / 2L`, its vanishing on the norm-eight classes, and its `2 ^ 23 ± 2 ^ 11` zeros; at most 48
  norm-eight vectors in a class, any two equal, opposite or orthogonal, and at most 48 times as many
  of them as classes; and TauCeti's Leech class count `8292375` against the bound below.
- Three new targets, each with one textual `sorry`, the bridges of M2a:
  `Leech.four_le_norm_of_isRootless`, `Leech.ncard_normClassesModTwo_eight_le`, and
  `Leech.exists_ncard_vectorsOfNorm_eight_mk_eq`.  The last two are the post-migration statements
  that `MIGRATION.md` recorded, unchanged; the third of those,
  `ncard_vectorsOfNorm_eight_of_isRootless` (`r_L(8) = 398034000`), is the first M2a `example`
  instead of a target.  The docstrings of
  `exists_frame_of_isRootless` and of the M2 section cite the new steps; the M2 assembly `example`
  is unchanged and still elaborates.
- Counts: 275 textual `sorry` commands, 625 compiled roadmap declarations (86 `Pinned`, 539
  `Suggested`), and 359 admissions.  The ledger gains exactly the three new targets and loses no
  entry; the `example`s, including those that use admitted targets, are not declarations.

Checked at the pin: `lake build SphereCeti` and `lake build SphereCetiRoadmap` (no warnings other
than the 275 intentional `sorry` markers), `python3 scripts/check_roadmap.py`,
`lake env python3 scripts/check_modules.py` (154 modules), and
`lake env python3 -I scripts/check_audits.py` (2087 owned declarations, 359 ledgered roadmap
admissions).

## Plan: completion metrics

This section is a plan; no tooling changes with it.  The progress dashboard (#279) counts a target
as done when its name appears in a merged PR.  That overcounts a PR that mentions a downstream
target it does not prove, and undercounts a general lemma that discharges targets it never names.
Replace name matching by a mapping from each target to evidence, and track three statuses
separately:

1. **Counterpart found**: a library or pinned upstream declaration, named with its exact source,
   carries the mathematical content of the target, possibly with more general types or unbundled
   outputs.
2. **Type checked**: a short specialization of that declaration elaborates against the target's
   exact statement.
3. **No transitive admissions**: the axiom report of that specialization lists only `propext`,
   `Classical.choice`, and `Quot.sound`.

The mapping and the reports are read from the compiled audit; they never edit the admission ledger
or `Suggested.lean`, and the library stays independent of the roadmap.  The acceptance tests are
the six end results: the two constants `spherePackingConstant_eight` and
`spherePackingConstant_twentyFour`, the optimality theorems `E8.isOptimal` and `Leech.isOptimal`,
and the periodic uniqueness theorems `E8.uniqueOptimalPeriodic` and
`Leech.uniqueOptimalPeriodic`.  Each passes only when it is proved, with its roadmap statement, in a
module that imports no admitted compatibility code (neither `SphereCetiRoadmap.Pinned` nor any
module with a ledgered admission) and whose axiom report has no `sorryAx`.  Until PR A2 replaces
the compatibility model, the packing statements depend on `Pinned`, so these tests can pass only
after A2.
