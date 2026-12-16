# Main-first migration and PR sequence

Use the phases below to identify dependencies and adapt source material. New mathematical
proofs land in SphereCeti under `SphereCeti/<Topic>/`. Start from this repository's current
`main` unless the PR names one immediate stacking dependency. Historical branches and PR
#420 are provenance sources.

Steps that edit existing Sphere-Packing-Lean files describe work specific to that repository.
A1 puts production and SphereCeti on one shared, exactly pinned dependency revision, and A2
replaces SphereCeti's frozen compatibility layer with direct imports. A proof using
SphereCeti's existing pinned dependencies can proceed today. A proof that requires direct
imports from the migrated external project still depends on A2.

## 1. Migration invariants

Every PR must preserve the following unless its title explicitly changes one of them.

1. `SpherePacking` stores center separation, and balls have half that radius.
2. Geometric density is `ℝ≥0∞` and infinite density is a limsup.
3. E8 remains available through its current public declarations during migration.
4. The Fourier kernel is Mathlib's `exp(-2πi⟪x,ξ⟫)` convention.
5. Public names receive compatibility aliases before removal.
6. No new theorem imports a tactic test file through the production root.
7. No hard proof is mixed with a tree-wide file move.
8. No source material adapted from `gauss2` or PR #420 is copied without a provenance note.
9. `@[simp]`, `@[grind]`, and `@[fun_prop]` changes include small, focused `example`s that check the
   intended behavior.
10. Build the full project at the PR head. Document any proposed specification change explicitly.
    A library proof of an existing target does not require changing its roadmap statement.

## 2. Material disposition

| Existing material | Disposition |
|---|---|
| `Basic/SpherePacking.lean` definitions | Preserve statements and semantics |
| scaling theorems | Preserve; add safe simp attributes |
| periodic density proof | Preserve mathematics; replace exposed implementation details |
| `Basic/E8.lean` | Preserve mathematical content; split only after PR H1's bridge results land |
| `ForMathlib/RadialSchwartz/*` | Make this the standard setting for Fourier analysis |
| Jacobi theta, E2/E4/E6, Δ, Serre derivative | Preserve; converge generic lemmas with TauCeti |
| `MagicFunction/a`, `b`, `g` | Preserve E8 proof content; move generic pieces out incrementally |
| `CohnElkies/Prereqs.lean` | Retire after genuine Poisson summation and dual-lattice results land |
| root aggregator test imports | Remove immediately |
| `numReps'` and basis-dependent public counting | Migrate to a single orbit-count definition |
| heterogeneous `NNReal`/`ENNReal` global instances | Remove in a focused PR |
| full periodic density formula marked `@[simp]` | Remove attribute; retain named theorem |
| `gauss2` completed theorem | Port theorem-by-theorem after foundations |
| PR #420 | Import TauCeti summability, duality, Poisson, and covolume APIs; adapt periodic Cohn–Elkies counting only |

## 3. Phase A — establish the exact dependency line

### PR A0 — initial SphereCeti roadmap

**Repository:** `thefundamentaltheor3m/SphereCeti`

Create the roadmap package with:

- exact Lean/TauCeti/Mathlib pins;
- `README.md`;
- `SphereCetiRoadmap/Suggested.lean`;
- the temporary `Pinned.lean` compatibility model;
- convention, migration, provenance, and upstream records;
- build-only CI.

Acceptance:

- manifest parses;
- every markdown link resolves;
- no placeholder theorem is disguised as `True`;
- `lake build` passes on the pinned toolchain.

### PR A1 — one shared dependency revision

**Repositories:** `Sphere-Packing-Lean` and `SphereCeti`

Production no longer has to be brought up to SphereCeti's pin: it is already newer.  Production
`main` at [`9cc76ab`][prod-toolchain] (2026-12-12) builds on Lean `v4.37.0-rc1` with Mathlib
[`31ce06e`][prod-manifest], and its open
[#528](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/pull/528) adds TauCeti
[`e0e414c`][tc-e0e414c] on those versions.  #528 adds no mathematical imports, and `e0e414c`
predates the results recorded for the next resync in the
[watchlist](UPSTREAM.md#g-resync-watchlist); it has, for example, no norm-eight Leech count.
SphereCeti's pin until 2026-12-14 (Lean `v4.36.0-rc2`, TauCeti `83769e4`, Mathlib `1b1ccf4`) was
older than both.  A1 therefore chooses one revision to which both projects resolve the same
dependency graph.

| Candidate | TauCeti | Lean | Mathlib |
|---|---|---|---|
| Preferred, adopted | [`e0c9948c9a026d0ec4127fb1b9869c43aac2c83c`][tc-e0c9948] | [`v4.37.0-rc1`][tc-e0c9948-toolchain] | [`9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`][tc-e0c9948-manifest] |
| Alternative | [`5d765cbcf944d5c0281663ce9d2d841a58d28e94`][tc-5d765cb] | [`v4.37.0-rc2`][tc-5d765cb-toolchain] | [`a7bad5ae42e320dcf36ebf887120108d5239c727`][tc-5d765cb-manifest] |

`e0c9948` is the last TauCeti revision before its switch to `v4.37.0-rc2`.  With it production keeps
its Lean line and moves only Mathlib, from `31ce06e` to `9a422c5`, and SphereCeti gains the
results that the watchlist records for the next resync.  The alternative moves both projects to
`v4.37.0-rc2`.  Step 1 built both on 2026-12-14 and chose `e0c9948`.  Both manifests must resolve
the same Mathlib commit and the same commit of every shared package.

Do the steps in order.  No mathematical change starts before step 1 is green.

1. **Test one shared manifest.**  On a branch of each repository, require the chosen TauCeti commit
   exactly, regenerate both manifests, and compare them package by package.  (#528 records
   `inputRev = "v4.37.0-rc1"`, a movable tag; the requirement must be the commit.)  Build production
   in full, and build SphereCeti's two libraries with the compiled audit.  The compiled audit is
   mandatory, and so is a scan for declarations that SphereCeti and the candidate snapshot both
   define: `lake build` sees a duplicate only in a module that imports both copies, and the audit
   only within SphereCeti's import closure, while most of TauCeti lies outside it.  Record every
   breakage; repair only syntax and API fallout.
2. **Production pin (Sphere-Packing-Lean).**  Land that manifest, superseding or updating #528.
   Scope: toolchain and Lake files, repairs forced by the bump, and exact imports of the required
   TauCeti modules; no mathematical refactor, no directory move, and no new abstraction beyond
   compatibility shims required for the build.
3. **SphereCeti pin.**  Make the atomic update of [CONTRIBUTING.md](CONTRIBUTING.md#pin-updates) to
   the same TauCeti commit.  Imports replace the local declarations that the new snapshot supplies.
   A separate roadmap change then imports the new results, replaces the local targets that the
   snapshot supplies, and turns the post-migration statements recorded in this file and in the
   watchlist into targets.

**Status on 2026-12-14.**

- *Step 1 is done.*  The trial used SphereCeti `448d391`, production `main` `9cc76ab`, and the
  #528 head `a3639e3`.  After `lake update TauCeti`, SphereCeti's manifest pins TauCeti
  `e0c9948` and resolves its nine other packages to the commits in TauCeti's own manifest.
  Production resolves the same ten commits once both of its requirements name commits;
  `checkdecls` is production-only.  Production then builds with no code
  changes; its only new warnings are four deprecations of `ENNReal.div_eq_top` in
  `SpherePacking/ForMathlib/ENNReal.lean`.  In SphereCeti, `lake build` passed while four
  declarations duplicated TauCeti's (`SchwartzMap.dilate`, `dilate_apply`, `fourier_dilate_apply`
  and `fourier_fourier_apply`); the compiled audit caught them.  A scan of TauCeti's whole source
  tree found a fifth, `TauCeti.jacobiTheta₂_add_one_right`, in a TauCeti module outside
  SphereCeti's import closure that neither the build nor the audit loads.  TauCeti moved Poisson
  summation from `TauCeti/Analysis/Fourier/PoissonSummation.lean` to
  `TauCeti/Analysis/Fourier/Poisson/Lattice.lean` (`e7840f3`, #47566), so every import of the old
  module, including `Suggested.lean`'s, names the new one.
- *Step 2 is open.*  Production's Lake files change in two lines.  Its Mathlib requirement
  `rev = "v4.37.0-rc1"` must name the commit `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`, since no
  tag exists there and a root requirement wins in Lake, so a tag would split the graph.  #528's
  TauCeti requirement `rev = "v4.37.0-rc1"`, a movable tag at `e0e414c`, must name
  `e0c9948c9a026d0ec4127fb1b9869c43aac2c83c`.  Mathlib advances 248 commits and batteries 16; Lean
  and the other shared packages are unchanged.
- *Step 3 is done for SphereCeti*, ahead of step 2: SphereCeti does not depend on production until
  A2.  The pin update repairs the API fallout and replaces the five duplicates by TauCeti's
  declarations.  TauCeti's `SchwartzMap.dilate` scales the argument by `c` where SphereCeti's
  scaled it by `c⁻¹` ([CONVENTIONS §10](CONVENTIONS.md#10-fourier-transform)).  The update adds
  no targets.
- *The roadmap change of step 3 is done* (2026-12-16): it imports the `e0c9948` results.  Typed
  `example`s in `Suggested.lean` check the results that apply as TauCeti states them, among them
  the unit-ball volumes, the norm-eight Leech count and the counting lemmas for the classes
  modulo `2L`.  Three M2a targets carry TauCeti's minimum and class counts from `leechLattice` to an
  arbitrary rootless lattice (PR M2a below).  The snapshot supplies no existing local target, so
  none is replaced;
  [VALIDATION](VALIDATION.md#specification-change-of-2026-12-16-the-e0c9948-results) records the
  counts.

Acceptance:

- both manifests record one Mathlib commit and one commit of each shared package;
- the full production build is green;
- E8 public declarations remain available;
- the main theorem retains its statement;
- checks of the Fourier convention pass: the kernel sign and Gaussian transform agree with
  [CONVENTIONS.md §10](CONVENTIONS.md#10-fourier-transform), using proofs without new admissions;
- no dependency has an unpinned branch or tag revision.

### PR A2 — direct SphereCeti imports

**Repository:** `SphereCeti`

Add `Sphere-Packing-Lean` as an exact dependency at the production commit of A1, step 2.  Import
the smallest production modules that define the real packings, namely
`SpherePacking/Basic/SpherePacking.lean`, `SpherePacking/Basic/PeriodicPacking.lean`, and
`SpherePacking/Basic/E8.lean` with what they import, not the production root.

1. **E8 carrier.**  Production's [`E8Lattice`][prod-e8-lattice] is the image of `Submodule.E8 ℝ`
   under `(WithLp.linearEquiv 2 ℤ (Fin 8 → ℝ)).symm`, with membership
   [`Submodule.mem_E8''`][prod-mem-e8]: the coordinates are all integers or all in `ℤ + 1/2`, and
   their sum is `0` modulo `2`.  Prove extensional equality with `SphereCeti.E8.lattice` from
   `SphereCeti.E8.mem_lattice_iff_coordinates`, after unwinding `WithLp` and matching the
   orientation of the coordinate equalities.  Do not introduce a third E8 carrier.
2. **E8 density.**  Reuse production's [`E8Packing_density`][prod-e8-density],
   `E8Packing.density = ENNReal.ofReal π ^ 4 / 384`, rather than proving the density again.  The
   roadmap states `ENNReal.ofReal (π ^ 4 / 384)`; reconcile the placement of `ENNReal.ofReal` in
   one named lemma (`ENNReal.ofReal_pow` with `0 ≤ π`, then `ENNReal.ofReal_div_of_pos`).
3. **Compatibility root.**  Replace the `SphereCetiRoadmap.Pinned` imports and temporary
   declarations by those production imports, and delete `Pinned.lean` in full.
4. **Duplicate audit.**  List every declaration and instance defined both in the imported production
   modules and in SphereCeti's library or roadmap: the packing structures and density,
   `Function.IsRadial` and `RadialSchwartzMap`, the E8 coordinates, and the global heterogeneous
   `NNReal`/`ENNReal` arithmetic instances.  Resolve each by an import, an alias, or a deletion,
   preserving the existing semantics: separation versus radius, limsup density in `ℝ≥0∞`, and the
   Fourier convention.

Acceptance:

- every required declaration in `Suggested.lean` resolves to production or pinned TauCeti
  declarations, and typed checks confirm the expected interfaces (a bare `#check` checks only
  name resolution);
- no duplicate `SpherePacking`, `PeriodicSpherePacking`, or `RadialSchwartzMap`, and no duplicate
  instance, remains;
- the manifest records exact commits for both dependencies.

[prod-toolchain]: https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/9cc76ab7daf2fb673bdd8b27802f570042aaa890/lean-toolchain
[prod-manifest]: https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/9cc76ab7daf2fb673bdd8b27802f570042aaa890/lake-manifest.json
[prod-mem-e8]: https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/9cc76ab7daf2fb673bdd8b27802f570042aaa890/SpherePacking/Basic/E8.lean#L195-L198
[prod-e8-lattice]: https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/9cc76ab7daf2fb673bdd8b27802f570042aaa890/SpherePacking/Basic/E8.lean#L528-L529
[prod-e8-density]: https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/9cc76ab7daf2fb673bdd8b27802f570042aaa890/SpherePacking/Basic/E8.lean#L673
[tc-e0e414c]: https://github.com/TauCetiProject/TauCeti/commit/e0e414ce57522ba17560057ad0d7f2edab91bf0c
[tc-e0c9948]: https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c
[tc-e0c9948-toolchain]: https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/lean-toolchain
[tc-e0c9948-manifest]: https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/lake-manifest.json
[tc-5d765cb]: https://github.com/TauCetiProject/TauCeti/tree/5d765cbcf944d5c0281663ce9d2d841a58d28e94
[tc-5d765cb-toolchain]: https://github.com/TauCetiProject/TauCeti/blob/5d765cbcf944d5c0281663ce9d2d841a58d28e94/lean-toolchain
[tc-5d765cb-manifest]: https://github.com/TauCetiProject/TauCeti/blob/5d765cbcf944d5c0281663ce9d2d841a58d28e94/lake-manifest.json

## 4. Phase B — stabilize the existing public definitions

### PR B1 — keep test files out of the production import graph

Split:

```text
SpherePacking.lean       -- production modules only
SpherePackingTests.lean  -- tactic tests and behavior checks
```

Do not change proofs beyond import fallout.

### PR B2 — basic lemmas for sphere packings

Add:

- directional center-separation theorem with a clean proof;
- `density_le_SpherePackingConstant`;
- `density_le_PeriodicSpherePackingConstant`;
- safe `[simp]` constructor projections;
- `[simp]` on positive scale density and scale-to-packing projections;
- basepointed finite density and a proof that upper density is basepoint-independent;
- transport by real affine isometries, with explicit formulas for the transported centers and
  separation;
- `IsCongruent` and `IsSimilar` with reflexivity, symmetry, and transitivity lemmas;
- positive density implies that the center set is nonempty.

The periodic `scale_density` target has no dimension-positivity hypothesis.  Translation invariance
must pass through basepoint independence rather than a finite-density rewrite at the origin.

Do not expand the full density formula under `simp`.

### PR B3 — checks of root declarations and namespaces

Add a small module of checks confirming:

- public declaration names and namespaces;
- separation/radius semantics;
- E8 normalization;
- Fourier convention;
- no test module in the production import graph.

This is intentionally separate from B2 to give downstream refactors a stable early check that fails
if any of these change.

## 5. Phase C — the real/rational lattice bridge

This phase can begin in parallel with the periodic refactors after A1.

### PR C1 — minimum norms over TauCeti's shells

Shells, their finiteness, representation numbers, and their invariance under linear isometries are
TauCeti's (`ZLattice.shell`, `ZLattice.finite_shell`, `ZLattice.representationNumber`,
`ZLattice.representationNumber_comap`).  Add only:

- a predicate expressing a lower bound on nonzero squared norms, and its attainment;
- membership simp lemmas where TauCeti does not already provide them;
- minimum-norm grind rules.

### PR C2 — integral presentations

Define explicit data:

```lean
EuclideanLattice.IntegralPresentation Λ
```

containing a finite `ℤ`-basis, integer symmetric Gram matrix, and compatibility with the real inner
product.  Construct the corresponding `TauCeti.IntegralLattice.ofGramMatrix`.

Acceptance:

- E8 obtains a presentation without changing `E8Lattice`;
- the presentation has no typeclass instance that would become ambiguous if a lattice has several
  bases;
- basis change produces an integral-lattice isometry.

Provide an `ofBasis` constructor that derives Gram symmetry from the real inner-product equation;
callers do not prove a separate `gram_isSymm` field.

### PR C3 — dual compatibility

Compare:

- the real inner-product dual `ZLattice.dual` (TauCeti);
- TauCeti's rational dual carrier.

Construct integral equivalences between the real carrier/dual and TauCeti's carrier/dual carrier.
Prove real-dual membership equivalence through the rational dual-carrier coordinates and transport
evenness and unimodularity to `ZLattice.IsEven` and `ZLattice.IsUnimodular`, rootlessness, and
exact norm shells between `ZLattice.shell` and `vectorsOfNorm`.

### PR C4 — discriminant/covolume compatibility

TauCeti proves that the squared covolume is the Gram determinant of any `ℤ`-basis
(`ZLattice.covolume_sq_eq_det_gram`) and that an integral real lattice is unimodular exactly when it
has covolume one (`ZLattice.IsIntegral.isUnimodular_iff_covolume_eq_one`).  Prove:

- TauCeti's discriminant of the presentation lattice is the squared real covolume;
- positive-definite unimodular presentations have covolume one;
- isometry invariance;
- every TauCeti classification isometry extends to a real linear isometry mapping carriers, and
  then to an affine isometry mapping lattice cosets.

Derive positive-definiteness from a full Euclidean presentation.  The determinant lower bound and
classification statements do not carry redundant positivity or nondegeneracy hypotheses.

Avoid global coercion instances between rational and real lattice types.  Compare
`IntegralPresentation` with TauCeti's rational model `ZLattice.ratModel` (#21332, superseding
#20950) through the basis-induced isometry `IntegralPresentation.ratModelIsometry` rather than
creating a second conversion, and obtain the real-side adapters by transporting TauCeti's model
comparisons along it; see the [resync watchlist](UPSTREAM.md#g-resync-watchlist).

## 6. Phase D — periodic packings and density

### PR D1 — canonical lattice packing constructor

Add:

```lean
PeriodicSpherePacking.ofZLattice
```

from a full discrete Euclidean lattice, a positive separation, and a minimum-norm hypothesis.

Refactor `E8Packing` through it while preserving the existing public name and theorem statements.

### PR D2 — orbit quotient and chosen representatives

Expose the quotient of the centers by the period lattice as `Orbit`, an abbreviation for the
existing `Quotient P.addAction.orbitRel`, and prove that it is finite.  Where an argument needs
actual centers, use the chosen representative `orbitRep` (through `Quotient.out`) and prove:

- every center differs from the representative of its orbit by a period
  (`exists_lattice_vadd_orbitRep`);
- representatives of distinct orbits lie in distinct cosets of the period lattice
  (`orbitRep_sub_mem_lattice_iff`).

Relate the quotient to production's basis-relative fundamental-domain representatives through
`addActionOrbitRelEquiv'`.  No separate pattern structure is introduced, and every statement that
uses the representatives is independent of the choice.

### PR D3 — retire duplicate representative counts

Define `numOrbits` as the `Fintype.card` of `Orbit` and prove that it agrees with the old `numReps`
and `numReps'`.  Migrate the declarations that use the old counts, define `centerIntensity` as
`numOrbits / covolume`, deprecate `numReps` and `numReps'`, then remove the duplicate
representative code in PR O3.

### PR D4 — the count-to-volume bridge and the basis-free density formula

First prove the bridge.  For a packing with separation `r`, ball radius `ρ = r / 2`,
`v_ρ = vol B(0, ρ)`, and `N(T) = #(centers ∩ closedBall 0 T)`, the disjointness of the open
packing balls gives

```text
v_ρ N(T - ρ) ≤ vol (B(0, T) ∩ balls) ≤ v_ρ N(T + ρ)
```

(`SpherePacking.encard_mul_volume_ball_le_volume_balls_inter_ball` and
`SpherePacking.volume_balls_inter_ball_le_encard_mul_volume_ball`).  Divide by the ball volume and
use the fixed-shift limit `MeasureTheory.Measure.tendsto_addHaar_closedBall_add_div`
(`SphereCeti/MeasureTheory/Measure/Haar/NormedSpace.lean`) to obtain
`SpherePacking.density_le_of_limsup_encard_div_volume_le` and
`SpherePacking.density_eq_of_tendsto_encard_div_volume`.  The bridge is the common input of this
PR and of F3, and follows the center-count bound of #124.

Then state the density formula in terms of:

- the canonical `P.numOrbits`;
- ball volume;
- lattice covolume,

proving it from `density_eq_of_tendsto_encard_div_volume` and the lattice and finite-coset counts
`ZLattice.tendsto_ncard_closedBall_inter_div_volume` and
`ZLattice.tendsto_ncard_closedBall_inter_iUnion_vadd_div_volume`
(`SphereCeti/ZLattice/BallCount.lean`).

Remove the global heterogeneous arithmetic instances.  Remove `@[simp]` from the large expansion.
Add explicit, short specializations for one-coset lattice packings.

### PR D5 — periodic approximation

This is a deliverable in its own right, `PeriodicSpherePackingConstant d = SpherePackingConstant d`,
but it is not on the dependency chain of the optimality or periodic-uniqueness theorems: F3 derives
the unrestricted bound from D4's bridge instead.

Use translated coordinate boxes with a guard band of one center separation.  Define the finite
patch, its period lattice, and the repeated center set, then state explicit equations
for the centers and separation of `ofFinitePatternInBoxAt`.

The volume estimate for coordinate boxes and the counting step of the averaging lemma do not
involve packings and may land first:

- a fixed-width coordinate-box boundary layer has volume ratio tending to zero;
- for a finite set `S` and a measurable set `Q`, the number of points of `S` in `a +ᵥ Q` has
  integral `#S * vol(Q)` over `a`, so some translate with `a` in a set of finite positive volume
  containing `S - Q` meets `S` in at least the average number of points.

Then prove in order:

- a Fubini/Følner averaging lemma: from an arbitrarily large ball whose finite density approaches
  the ball-limsup density, extract an arbitrarily large translated coordinate box whose normalized
  center count loses only a prescribed error, using the counting step;
- the repeated patch satisfies the packing inequality, including across adjacent boxes;
- its exact density in terms of the patch cardinality and box covolume;
- for every positive `ε`, every packing has a periodic packing `Q` with
  `P.density ≤ Q.density + ε`, using the boundary-layer estimate.

Deduce:

```lean
PeriodicSpherePackingConstant d = SpherePackingConstant d
```

as its own theorem/file.  The proof does not depend on E8 or dimension-specific modular forms.

## 7. Phase E — Poisson summation

TauCeti supplies Poisson summation over a full lattice, the dual lattice with its instances, and
`dual_dual` and `covolume_dual`.  The translated formula

```text
Σ_{x∈Λ} f(x+a) = covol(Λ)⁻¹ Σ_{y∈Λᵛ} f̂(y) exp(2πi⟪y,a⟫)
```

is `SchwartzMap.tsum_eq_tsum_dual_fourier`.  PR #420's summability, duality, and Poisson pieces are
therefore not ported; only its periodic counting is adapted, in Phase F.

### PR E1 — adopt TauCeti's Poisson summation

Replace the uses of the temporary Cohn–Elkies prerequisites by
`SchwartzMap.tsum_eq_tsum_dual_fourier` over `ZLattice.dual`, with the summability of both sides
from `ZLattice.summable_poisson_left` and `ZLattice.summable_poisson_right`.  Test the
normalization on the unit Gaussian and on the self-dual covolume-one case.

### PR E2 — structure factors

From the translated formula, derive the finite-pattern amplitude and structure factor:

```text
A_P(y) = Σ_{s∈pattern} exp(2πi⟪y,s⟫),
S_P(y) = |A_P(y)|².
```

Prove that the phase at a dual frequency is independent of the representative of `P.Orbit`.
Record `0 ≤ S_P(y)`, `S_P(y) = 0 ↔ A_P(y) = 0`, and the exact vanishing alternative required
by periodic equality cases.

## 8. Phase F — Cohn–Elkies as a reusable theorem

### PR F1 — certificate structure

Add a nonradial `CohnElkies.Certificate d r` and its basic theory:

- direct/Fourier real-valuedness;
- sign conditions;
- positivity at Fourier zero;
- scale and linear-isometry transport;
- `ofRadial`, the constructor from radial functions.

### PR F2 — lattice and periodic bounds

Prove the lattice bound first, then the finite-pattern periodic bound.  Keep all finite sums visible
until nonnegativity is applied.

### PR F3 — unrestricted bound

Derive the unrestricted bound from D4's bridge and the center-count bound for separated sets,
`SphereCeti.CohnElkies.limsup_encard_inter_closedBall_div_volume_le` (#124), not from periodic
approximation:

1. `CohnElkies.density_le_of_re`, for one packing at its own separation, from the real parts of the
   sign conditions alone;
2. `CohnElkies.bound`, by scaling each packing to separation `r`;
3. the first optimality milestone `CohnElkies.constant_le_volume_ball_of_re_eq`: the same bound when
   `Re f(0) = Re f̂(0) > 0`, with no reality hypothesis and no `Certificate`;
4. the Poisson normalization lemma `CohnElkies.apply_zero_eq_fourier_apply_zero_of_minusPart`:
   `SchwartzMap.fourier_apply_zero_eq_covolume_mul` applied to the `-1` part `B` of `f = A - B`,
   `f̂ = A + B` on a unimodular lattice gives `f(0) = f̂(0)`.

D5 is not an input.  Retire `CohnElkies/Prereqs.lean` once every result that uses it relies instead
on TauCeti's Poisson summation (E1).

### PR F4 — equality relation

Define the equality/sharpness data separately from the certificate.  Expose exact real-valued
nonnegative defects satisfying

```text
m f(0) - (m² / covol(Λ)) f̂(0) = D_Fourier + D_direct
```

and, for `0 < m`, the normalized gap identity obtained by division by `m f̂(0)`.  Prove:

- equality forces direct-side zero terms;
- equality forces Fourier-side products `f̂(y) * S_P(y)` to vanish;
- strict signs upgrade these products to exact shell or structure-factor statements.
- equality implies canonical pattern-independent sharpness;
- sharpness and `0 < P.numOrbits` imply equality.

Also derive `Certificate.f_zero_pos` and `Certificate.bound_pos` from Fourier inversion,
`fourier_nonneg`, and `fourier_zero_pos`.  Do not combine the two equality directions into an
unqualified `iff`: the empty packing makes termwise sharpness vacuous.

Do not yet prove dimension-specific rigidity.

## 9. Phase G — theta series from the TauCeti ThetaSeries roadmap

This phase can run in parallel with the magic-function port after E1/C4.  Lattice theta series
with their transformation laws, the theta series of an even unimodular lattice as a modular form,
and the identities in ranks 8 and 24 belong to the TauCeti ThetaSeries roadmap; SphereCeti uses
them.  TauCeti has implemented the theta series, its convergence, holomorphy, and q-expansion, and
its `T`-translation law (`ZLattice.thetaSeries` and related declarations), the `S`-transformation
`ZLattice.thetaSeries_S_smul`, the level-one form `ZLattice.thetaForm`, and the rank-8/24
identities; the [resync watchlist](UPSTREAM.md#g-resync-watchlist) records their sources.
Nothing in this phase is needed for the optimality theorems.

### PR G1 — import the ThetaSeries results

Import TauCeti's theta inversion, theta form, and rank-8/24 identities and keep typed checks of
their normalizations, as `Suggested.lean` Layer 5 does.  SphereCeti states no general theta
targets of its own and does not develop a second general theory.

### PR G2 — comparison with integral presentations

Relate integral presentations to TauCeti's real predicates: an even (unimodular) presentation makes
the real lattice `ZLattice.IsEven` (`ZLattice.IsUnimodular`), and the root count is the
representation number `ZLattice.representationNumber Λ 2`.

### PR G3 — E8/Leech theta corollaries

Derive, through these comparisons, the three corollaries used by the E8 and Leech lattice
packages:

```text
rank 8 even unimodular: Θ = E₄
rank 24 even unimodular: Θ = E₄³ + (N₂ - 720) Δ
rootless rank 24: Θ = E₄³ - 720 Δ
```

Each is a specialization of TauCeti's identity (`ZLattice.IsEven.thetaForm_eq_E₄`,
`ZLattice.IsEven.thetaSeries_eq_E₄_cube_add_mul_discriminant`) through G2.

## 10. Phase H — E8 as a fully bridged object

### PR H1 — bridge results without splitting the E8 file

Without moving the large existing E8 file, add:

- integral presentation;
- a Gram-preserving isometry from that presentation to TauCeti's
  `IntegralLattice.typeE₈RootLattice`;
- positive-definite/even/unimodular proofs;
- covolume-one bridge;
- shell compatibility.

### PR H2 — root count

Prove the cardinality `240` of the real shell of squared norm `2`, by transporting TauCeti's
enumeration `typeE₈RootEquiv` (equivalently `kissingNumber_typeE₈RootLattice`) through H1's
isometry.  This count is independent of theta theory.  Keep the direct minimum-norm proof as the
packing input.

### PR H3 — theta identity

After G3, prove `Theta_E8 = E₄` as a second characterization and regression test.  It is not an
input to E8 optimality.

### PR H4 — file split

Only after H1/H2, split the E8 development into basic, Gram/integral, packing, and theta modules,
with compatibility import shims.

## 11. Phase I — Golay and Leech

TauCeti supplies the coding theory, the extended binary Golay code `TauCeti.BinaryGolay.code`, and
the canonical Leech lattice `TauCeti.leechLattice` with its evenness, unimodularity, congruence
model, minimum `4`, and absence of roots.  This phase constructs no second Golay code or Leech
lattice; it transports TauCeti's lattice into the packing space and compares the other
descriptions with it.

### PR I1 — transported Euclidean Leech lattice

Define the Euclidean Leech lattice as the image of `leechLattice.carrier` under
`T(x) = x / √2`, so that `T(a / 2) = a / √8`.  Prove:

- `⟪T x, T y⟫ = B(x, y)`, where `B` is the form of `leechLattice`;
- discreteness and full rank of the image, and covolume one;
- transport of every norm shell, hence minimum squared norm `4` and no roots, from
  `minimum_leechLattice` and `vectorsOfNorm_two_leechLattice`;
- an integral presentation with an isometry to `leechLattice`, hence evenness and unimodularity.

### PR I2 — canonical packing

Construct the canonical unit-ball packing of separation `2` and prove its density `π^12 / 12!`.
The ball volume is TauCeti's `unitBallVolume_twentyFour`, `ω₂₄ = π^12 / 12!`, as a typed `example`
in `Suggested.lean` checks; what remains is the density formula of D4 with one orbit and
covolume one.  PR I1 and this PR are the only Leech inputs to optimality.

### PR I3 — secondary comparisons

Prove, with explicit finite certificates where the statement is computational:

- the residue-class coordinate description with TauCeti's code: `x / √8`, for integral `x`, lies in
  the lattice exactly when the coordinate-sum condition modulo eight holds and every residue-class
  word lies in `BinaryGolay.code`;
- the code generated by the parity extension of the first twelve shifts of
  `1 + X + X^5 + X^6 + X^7 + X^9 + X^11` equals `BinaryGolay.code` after a coordinate permutation;
- the 24 published basis rows, divided by `√8`, span the lattice after a coordinate permutation, and
  their integer matrix has determinant `8^12`.

The published rows are not in the cyclic code's coordinates: eleven of them fail its residue-class
condition.  Each comparison names its permutation; none is an identification by definition.

### PR I4 — kissing number and theta identity

Import `TauCeti.kissingNumber_leechLattice` and `TauCeti.ncard_vectorsOfNorm_four_leechLattice`
from `Rank24/Leech/MinimalVectors.lean`, which count by direct enumeration independently of theta
theory, and transport the count to the real shell of squared norm `4` through
`Leech.representationNumber_lattice`.  After G3, derive the theta identity.  Neither result is an
input to optimality.

## 12. Phase J — common analytic tools for the magic functions

### PR J1 — radial squared-norm profiles

Add `RadialSchwartzMap.ofNormSq`, evaluation/coercion lemmas, and its compatibility with the
Fourier eigenspace operations.

### PR J2 — signed transformation laws of the modular kernels

State the exact signed transformation laws under `z ↦ -1/z` satisfied by the kernels of each
concrete `+1` and `-1` component, in the form the Layer 8 contour theorems use directly.  The
Fourier sign occurs in the transformation law and determines the resulting eigenvalue; there is
no structure packaging kernel data, no shared constructor, and no free complex eigenvalue
parameter.

### PR J3 — integration and differentiation lemmas

Collect:

- integrability of parameterized Gaussian kernels;
- Fubini/Tonelli interchanges;
- differentiation under the integral;
- Schwartz decay from q-expansion Big-O estimates;
- TauCeti's predicates for functions on the imaginary axis.

### PR J4 — segment integrals, scalar one-forms, and change of variables

Add the following curve-integral definitions and results:

- the scalar one-form `F(z) dz` of a complex function;
- the identification of Mathlib curve integrals along a segment with parametrized interval
  integrals;
- change of variables along a segment, with a genuine derivative (chain-rule) hypothesis;
- the structure recording that a one-form is closed, and the implication that a function
  complex-differentiable (holomorphic) on a set and continuous on its closure has a closed scalar
  one-form there (the converse is not a target).

### PR J5 — the inversion `z ↦ -1/z`, the wedge, and the signed permutations

Prove the main result for finite contours:

- the inversion `z ↦ -1/z`, its derivative, and its action on the upper half-plane;
- openness and convexity of the wedge, and the fact that its closure meets the real axis only at
  `1`;
- the two signed contour-permutation theorems for a single pair of kernels, via Mathlib's
  Poincaré lemma for curve integrals;
- the general left/right and central-pair Fourier identities and the six-piece assembly, using
  the Fubini and Gaussian lemmas of J3.

Radial families are special cases of the single-pair statements; the homotopies inside the wedge
are proof devices, not public declarations.

### PR J6 — deformation of half-infinite rectangles

Prove the main result for unbounded contours: deformation of a horizontal edge into the two
vertical half-lines above its endpoints, with explicit integrability on the half-lines and the top
edge controlled by uniform decay or by convergence of the top-edge integrals.  This PR is
independent of J4–J5.

Across J4–J6, keep the two kinds of contour deformation separate:

- deformation of half-infinite rectangles at infinity;
- finite deformation inside the wedge, via the Poincaré lemma.

Do not force the two into one general contour framework; no circular-arc contour is a target.

## 13. Phase K — port the E8 proof from `gauss2`

Each PR adapts proofs from a named source range and is rebased onto current `main`.

Phases K and L deliver the three milestones of README Layer 9 in order.  Milestone 1, optimality,
needs the weak signs, the shell zeros of the `-1` component (including the first one),
`magic_zero_eq_fourier_magic_zero`, and `fourier_magic_re_zero_pos`; with F3 it gives the upper
bound without reality, exact zero sets, strict signs, or the exact normalization.  Milestone 2 adds
strict direct signs off the shells and reality for Phase N.  Milestone 3 proves the exact
normalization, the zero sets, the strict Fourier signs, and the zero orders.

### PR K1 — E8 `a` Fourier permutation

Port the completed integral/Fourier interchange and contour identities for the `+1`
eigencomponent.  Replace duplicate generic Fourier involution by
`RadialSchwartzMap.fourier_apply_apply`.

### PR K2 — E8 `b` Fourier permutation

Do the analogous migration for the `-1` eigencomponent through the common radial Schwartz lemmas.

The production source has a sign error to correct, not port.  At the pinned commit `bad3de9`
(and on production `main` as of 2026-11-17), `SpherePacking/MagicFunction/b/Basic.lean` defines
`J₆' := 2 * ∫ t in Ici 1, Ψ₆ x t`.  Viazovska's (52) and the production blueprint
(`construct-a-b.tex`) have `-2 ∫_i^{i∞} ψ_S …`.  With `+2`, `𝓕 J₅ = +J₆` and `b(0) ≠ 0`, so the
function is not a `-1` eigenfunction; production's `perm_J₅ : 𝓕 J₅ = -J₆` and `b_zero` are both
`sorry` there.  Open Sphere-Packing-Lean #504 changes `J₆'` to `-2 * ∫ …`.  The ray kernel `E8.minusKernelRay` follows the paper.  `Pinned.lean` stays frozen,
so the migration must account for the production correction explicitly.

### PR K3 — E8 Schwartz and special values

Port and clean the full Schwartz proof, normalization at zero, and lattice-shell zeros.  For `b`,
use the corrected `J₆` of PR K2: `b(0) = 0` fails for the production definition at `bad3de9`.

### PR K4 — E8 sign and exact zeros

Prove weak signs for optimality and strict signs/exact zero sets for rigidity.  Preserve zero
multiplicity and quantitative estimates needed by the stability roadmaps recorded in
`UPSTREAM.md`.

### PR K5 — E8 certificate and numerical bound

Assemble the final auxiliary function as
`((π * I) / 8640) • magicPlus - (I / (240 * π)) • magicMinus`, Viazovska's `g` for `b` defined by
(52).  Theorem 4 of arXiv:1603.04246 prints `+`, consistently with its (58) but not with
(52)–(53); the `ψ_I` coefficient of (62) forces `-` (see `E8.magicProfile`).  Production
`MagicFunction.g` at `bad3de9` has `+`, with the uncorrected `J₆`; Sphere-Packing-Lean #504
corrects both.  Derive its distinct Fourier
transform from the two component eigenvalue theorems, package the certificate, and prove its bound
equals `π^4/384`.  The volume `π^4/384` of the ball of radius `√2/2` is TauCeti's
`unitBallVolume_eight`, `ω₈ = π^4/24`, times `(√2/2)^8 = 1/16`; a typed `example` in
`Suggested.lean` checks it, and another that milestone 1 then bounds `SpherePackingConstant 8` by
`π^4/384`.

### PR K6 — E8 optimality main theorem

The main theorem has a short lower-bound/upper-bound `le_antisymm` proof.

## 14. Phase L — Leech magic function

Phase L follows Phase K for the Leech lattice, using the same common definitions and lemmas with
the dimension-24 kernels and modular forms, but does not copy E8 files wholesale.  Each file must
make clear which theorem is common and which modular identity is specifically 24-dimensional.

### PR L1 — dimension-24 modular forms and q-expansions

Define only the Leech-specific weakly holomorphic/quasimodular inputs and prove their finite
q-expansions, transformation laws, growth at the cusp, and reality on the imaginary axis, using
TauCeti's common results.

### PR L2 — the contour identities in dimension 24

Specialize the general contour results to the 24-dimensional kernels: the signed transformation
laws under `z ↦ -1/z`, closedness of the relevant one-forms on the wedge, the Fubini/Tonelli
interchanges, and the Gaussian Fourier transforms used by the component constructions below.
Import TauCeti's contour theorems only where their statement matches the actual geometry.

### PR L3 — +1 Fourier eigencomponent

Construct the `+1` Fourier eigencomponent through its defining formula as a six-piece contour
integral, so that the general left/right and central-pair Fourier identities apply to it.
Keep its normalization and contour decomposition explicit.

### PR L4 — −1 Fourier eigencomponent

Construct the `-1` Fourier eigencomponent in the same way, through its defining formula.  Reverse
permutations must use the radial Fourier involution rather than duplicate Fourier inversion.

### PR L5 — Schwartz estimates

Establish smoothness and rapid decay of every radial piece and the assembled functions.  Reuse the
q-coefficient/Big-O cusp dictionary and preserve quantitative bounds useful for the stability
roadmaps recorded in `UPSTREAM.md`.

### PR L6 — special values and exact shell zeros

Prove normalization at zero, all direct and Fourier shell zeros, their multiplicities where known,
and the absence of additional zeros in the sign ranges.

### PR L7 — strict signs and certificate

Assemble the final auxiliary function as
`-((π * I) / 113218560) • magicPlus - (I / (262080 * π)) • magicMinus`, derive its distinct
Fourier transform, prove the weak sign hypotheses for optimality and strict sign hypotheses for
equality rigidity, and package the resulting `CohnElkies.Certificate 24 2` together with the
equation identifying its function `f`.

### PR L8 — candidate comparison and Leech optimality main theorem

Prove lattice sharpness, identify the certificate bound with `π^12 / 12!` through the candidate
density, and assemble the Leech lower and upper bounds in a short `le_antisymm` theorem.  The
upper bound `SpherePackingConstant 24 ≤ π^12 / 12!` already follows from milestone 1 and
TauCeti's `unitBallVolume_twentyFour`, as a typed `example` in `Suggested.lean` checks.  No
contour, q-expansion, or sign calculation belongs in the main-theorem file.

## 15. Phase M — algebraic uniqueness in TauCeti-facing form

The reusable classification results have TauCeti's IntegralLattices roadmap extension as their
intended home.  They are required dependencies of this roadmap: if TauCeti has not provided them
when the uniqueness proofs need them, production proves them locally, with exactly the intended
statements, and replaces the local proofs by imports once TauCeti provides the results.

### PR M1 — rank-eight even-unimodular uniqueness

Target:

```text
Every positive-definite even unimodular integral lattice of rank 8 is isometric to E8.
```

TauCeti proves this, theta-independently and for the same `typeE₈RootLattice`, as
`TauCeti.IntegralLattice.IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven`
(`PosDef/SmallRankUnimodular.lean`).  SphereCeti's `E8.even_unimodular_rank_eight_unique` is that
theorem with the isometry reversed and the rank converted by `IntegralLattice.finrank_carrier`; no
local classification proof is needed, and M1 does not depend on G3.  The theorem does not mention
sphere packings.

### PR M2 — rootless rank-24 uniqueness

Target, unchanged (`Leech.rootless_even_unimodular_rank_twentyFour_unique`):

```text
Every positive-definite even unimodular rootless rank-24 lattice is isometric to Leech.
```

The primary route is direct, in three steps that can proceed independently; README, “Leech
rigidity”, gives the argument.  Each step is stated by targets in `Suggested.lean`, and an
`example` there checks that the three imply the target.

#### PR M2a — force a frame

Targets, in the order of the argument (README, “Leech rigidity”):

- `Leech.representationNumber_two_mul_eq_of_isRootless`: `r_L(2m) = r_Λ(2m)` for `m ≥ 1`, from
  `ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four` applied to
  `IntegralLattice.realModel` and transferred back by `representationNumber_realModel`, as TauCeti's
  `ThetaSeries/Leech.lean` does for `Λ`;
- `Leech.four_le_norm_of_isRootless`: every nonzero vector of `L` has norm at least `4`, being
  even, at least `2` (`IsPosDef.two_le_integralNorm`) and not `2`;
- `Leech.ncard_normClassesModTwo_eight_le`: at most `2^23 + 2^11 = 8390656` classes modulo `2L`
  contain a vector of norm eight, since they are zeros of `Q₂` and `(-1)^arf ≤ 1`;
- `Leech.exists_ncard_vectorsOfNorm_eight_mk_eq`: some class contains exactly 48 norm-eight
  vectors, by pigeonhole (`47 · 8390656 = 394360832 < 398034000`) and the bound of 48 per class;
- `Leech.exists_frame_of_isRootless`: 24 pairwise orthogonal norm-eight vectors in one class
  modulo `2L`, one from each antipodal pair of such a class.

The counting steps use TauCeti declarations at the pin `e0c9948`
([watchlist](UPSTREAM.md#results-of-tauceti-e0c9948-imported-by-the-roadmap)).  Those that TauCeti
proves for every lattice are not restated: sorry-free typed `example`s in `Suggested.lean` check
that they give what M2a needs.  For every even unimodular `L` of rank 24, the reduction `Q₂`
(`QuadraticForm.reduceModTwo`) of `IntegralLattice.quadraticForm` is nonsingular
(`nondegenerate_polarBilin_reduceModTwo_quadraticForm`), vanishes on the classes in
`normClassesModTwo 8` (`reduceModTwo_quadraticForm_of_mem_normClassesModTwo`), and has
`2^23 ± 2^11` zeros (`QuadraticMap.card_subtype_apply_eq_zero_of_pos_of_finrank_eq`, with
`finrank_zmod_quotSMulTop_two`).  Given `four_le_norm_of_isRootless`, a class holds at most 48
norm-eight vectors (`encard_setOf_mem_vectorsOfNorm_and_mk_eq_le`), any two of them are equal,
opposite or orthogonal (`eq_or_eq_neg_or_form_eq_zero_of_mk_eq`), and
`r_L(8) ≤ 48 · #(normClassesModTwo 8)` (`ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo`), the
reverse of the pigeonhole step.  `r_L(8) = 398034000` is also an `example`, not a target:
`representationNumber_two_mul_eq_of_isRootless` at `m = 4` with
`ncard_vectorsOfNorm_eight_leechLattice`.

TauCeti proves the minimum `4` and the number of norm-eight classes only for `leechLattice`
(`four_le_norm_leechLattice`, `ncard_normClassesModTwo_eight_leechLattice`), and it has no
pigeonhole statement for the classes.  The second, third and fourth targets are these bridges; an
`example` checks the third against TauCeti's exact count `8292375` on `Λ`.  Neither the exact
number of occupied classes nor the Arf invariant of `L` is needed.

#### PR M2b — the frame code

At the pin, about the frame code `Leech.frameCode L v`.  With `F(x)_i = (x, v_i)` for `x ∈ L`,
it is the set of reductions modulo 2 of the integer vectors `a` with `2a = F(x)` for some `x ∈ L`,
defined in `Suggested.lean` as the span over `ZMod 2` of that set, which is already a subgroup.
The definition is generic in `v`; the targets assume that `v` is a frame:

- `Leech.isTypeII_frameCode`: `frameCode L v` is a Type II binary code of length 24 with minimum
  weight at least 8;
- `Leech.nonempty_isometry_of_isPermutationEquivalent_frameCode`: a permutation equivalence of
  `frameCode L v` with `BinaryGolay.code` gives an isometry onto `leechLattice`, through TauCeti's
  congruence model `mem_leechLattice_carrier_iff_exists` (at the pin also in the integer form
  `intCast_div_two_mem_leechLattice_carrier_iff`).

Stating M2b about this definition ties the code to the frame; a target asserting only that some
such code exists would be met by `BinaryGolay.code` itself.  The proof is by duality with `F`; it
needs no index calculation and no glue classification.

#### PR M2c — binary Golay uniqueness

`Leech.isPermutationEquivalent_golayCode_of_isTypeII`, at the pin: every Type II binary code of
length 24 with minimum weight at least 8 is permutation equivalent to `BinaryGolay.code`.  It is
pure coding theory (UPSTREAM C2) and independent of M2a and M2b.  Prove it first by shortening on an
octad (README, “Leech rigidity”).  An alternative source is the
[Gauss development](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Uniqueness.lean)
(`math-inc/Sphere-Packing-Lean`, commit `1e98fb493088948ca7bbf47d7faed49cc5b39fc4`, path
`SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Uniqueness.lean`, Apache-2.0,
Lean `v4.28.0`), which derives the Steiner system `S(5, 8, 24)` from the 759 octads and uses its
uniqueness.  Adapt one coherent result at a time with that provenance; it is a source, not a branch
base.

#### Upstream alternative: Niemeier classification

[§4.2 of the TauCetiRoadmap mass roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8a3bb96e555138a28e6ddec3e89a539bcf3d0539/TauCetiRoadmap/OrthogonalTamagawaAndLatticeMass/README.md#L534-L540) targets the rank-24 class number and deduces
uniqueness of the rootless class; its status lists the class number as open.  TauCeti's rank-24
reference lattices already isolate the Leech row as the only one without roots
(`TauCeti.NiemeierType.vectorsOfNorm_two_lattice_eq_empty_iff`).  At the pin TauCeti also proves
a gluing step for the Golay Construction B lattice `K`: of the isotropic subgroups of order two of
its discriminant group, only the Leech glue subgroup glues `K` to a lattice without roots
(`TauCeti.BinaryGolay.vectorsOfNorm_two_ofIsotropicSubgroup_constructionBLattice_eq_empty_iff`).
It concerns overlattices of this fixed `K`, not an arbitrary rootless lattice, so it belongs to
this gluing alternative and the roadmap does not import it.  The classification sources are
Niemeier, *Journal of Number Theory* 5 (1973), 142–178, and Conway–Sloane, Chapter 16, §1 and
Table 16.1 plus §3; the root-system proof and the rootless characterization follow Conway–Sloane,
Chapter 18, §§2–5, especially §5.  The 24-case list, the glue codes, and the case analysis are
developed upstream, not in SphereCeti.  Whichever route lands first proves exactly the target; if
TauCeti provides it, import it.

Do not postulate the theorem as an opaque axiom in production.

## 16. Phase N — equality and periodic rigidity

### PR N1 — generated lattice from an equality configuration

For a canonical-separation optimal periodic packing:

- translate one center to zero;
- prove all nonzero pairwise differences have squared norm in the exact even shell spectrum;
- use polarization to prove integral inner products;
- form the generated additive subgroup;
- prove discreteness and full rank.

### PR N2 — Cohn–Elkies quotient and covolume squeeze

Do **not** argue that evenness by itself makes the generated lattice a valid Leech-scale
superpacking.  Instead formalize the exact Section-8 argument:

- the original period lattice maps into the generated lattice;
- define an explicit embedding from the canonical center-orbit quotient into the generated
  lattice modulo the period lattice;
- establish discreteness and full rank of the generated lattice, hence finiteness of the relative
  quotient;
- only then derive `numOrbits ≤ relIndex period generated` from the embedding;
- Mathlib's covolume/index theorem rewrites that relative index as a covolume ratio;
- the generated lattice has a full integral Gram matrix with nonzero integer determinant, so the
  determinant/covolume bridge gives `1 ≤ covolume generated`;
- at the canonical normalization, optimal density says the center density is one, equivalently
  `covolume period = numOrbits`;
- the inequalities squeeze the relative index to `numOrbits` and the generated covolume to one.

This PR must expose the quotient injection, determinant lower bound, and numerical squeeze as
separate reusable lemmas.  Their packing-free forms may land before N1 and F4: the embedding of
points pairwise incongruent modulo a sublattice `Λ` into the quotient of `Γ` by `Λ`, with its
cardinal bound for full lattices `Λ ≤ Γ`; the bound `1 ≤ covolume` for integral full lattices;
and the squeeze of a covolume and a relative index between these bounds.  Only their assembly
into the Section-8 argument waits for N1.
The cardinal inequality must carry the generated-lattice discreteness/full-rank hypotheses and use
the inclusion `periodLattice_le_generatedIntegralLattice`: without them the relative quotient can be
infinite and Mathlib's `relIndex` is zero.

### PR N3 — every generated-lattice coset is occupied

From equality of the quotient cardinalities, prove that the finite pattern occupies every coset of
the period lattice in the generated lattice.  Deduce

```text
translated centers = generated lattice.
```

Now—and only now—the packing separation transfers to all nonzero generated-lattice vectors.  Thus
the minimum squared norm is at least `2` in the E8 normalization and at least `4` in the Leech
normalization.  The latter is the rootlessness input needed by M2.

As in N2, the packing-free forms may land before N1 and F4: a finite family of points pairwise
incongruent modulo `Λ`, as many as the index of `Λ` in `Γ`, meets every coset of `Λ` in `Γ`; and
a set contained in the translates `x - x₀` of an `r`-separated set `X ∋ x₀` has all its nonzero
vectors of norm at least `r`.  Only their application to packings waits for N1 and N2.

The Fourier structure-factor conditions from F4 remain available as an independent equality
description, but Cohn–Elkies' exact periodic uniqueness argument does not need restrictions on the
Fourier-side root set.

### PR N4 — E8 periodic uniqueness

Show the generated rank-eight lattice is positive-definite, even, unimodular, and has the inherited
minimum norm; invoke M1; transport back through translation and scale to `IsSimilar E8.packing`.

The transport does not involve packings and may land before N1–N3: by M1 and the Layer 2 real
extension of an isometry, any two even unimodular lattices in `ℝ⁸` are carried onto each other by
a linear isometry, and any coset of one onto any coset of the other by an affine isometry.

### PR N5 — Leech periodic uniqueness

Show the generated rank-24 lattice is positive-definite, even, unimodular, and rootless using the
center-set equality from N3; invoke M2; transport back to `IsSimilar Leech.packing`.

### PR N6 — lattice uniqueness corollaries

State the cleaner lattice-packing versions and connect them to the classical uniqueness among
lattices results.

## 17. Phase O — final assembly and cleanup

### PR O1 — dimension-8 main-theorem module

Imports only stable API modules; proves the numerical constant, optimality, and periodic/lattice
uniqueness.

### PR O2 — dimension-24 main-theorem module

Analogous.

### PR O3 — compatibility removal

Remove the deprecated `numReps` and `numReps'` aliases and the duplicate representative
construction after D3 migrates the declarations that use them.  Delete `CohnElkies/Prereqs.lean`
after E1–E2 and F1 supply its replacements.  Remove every other compatibility alias only when an
earlier PR names both its canonical replacement and every migrated use.

### PR O4 — upstream issue creation

Turn `UPSTREAM.md` entries that have concrete uses and stable APIs into GitHub issues in the
appropriate repository.  This PR changes only the links and status recorded in `UPSTREAM.md`, not
production mathematics.

## 18. Parallelization map

After A1:

- B1–B3 can proceed independently of C1–C4.
- C1/C2 can proceed in parallel with D1/D2, but C4 is needed before lattice theta classification.
- E1/E2 can proceed in parallel with D3/D4.
- G1/G2 can begin once E1 and C2 exist.
- H1 can begin immediately after C2, and H2 immediately after H1; only H3 waits for G3.
- I1–I3 can run in parallel with E/F/G and the E8 magic-function port; only I4's theta identity
  waits for G3.
- J1–J6 can run in parallel with G and Leech lattice construction; J6 is independent of J4–J5.
- K can start after J foundations and F1; K5 waits for F2/F3.  K6 does not wait for H3.
- Milestone 1 in each dimension waits for F3 and D4's bridge, not for D5, reality, or exact zero
  sets.
- D5 runs in parallel with everything; no optimality or uniqueness PR waits for it.
- L1–L7 can start after J foundations and F1, in parallel with the Leech lattice package;
  L8 waits for I1/I2 and the generic lattice/periodic bound, not for I3, I4, or G.
- M1 is supplied by TauCeti's classifier; the E8 uniqueness argument that uses it needs only the
  lattice bridges, not G3 or the magic function.
- M2b and M2c can proceed now and in parallel; M2a's statements are at the pin, and since the
  pin update of A1, step 3 its counting steps can use TauCeti's results directly.  None of them
  waits for the magic function.
- N1–N3 wait for F4 plus the dimension-specific milestone 2 (strict direct signs off the shells
  and reality), and do not wait for M1/M2;
  N4 additionally waits for M1, N5 for M2, and N6 follows from N4/N5.  The packing-free lemmas of
  N2 and N3 wait for none of these.

## 19. PR description template

Every nontrivial PR must state:

```text
Mathematical topic:
Dependency/stacking:
Public declarations added or changed:
Compatibility aliases:
Automation attributes and behavior-checking examples:
Source provenance (if adapted):
Axiom/sorry delta:
Downstream roadmap targets discharged:
```

A green build alone does not establish that a refactor preserved the intended normalization; the
checks of the mathematical conventions are part of acceptance; notation linting alone is not enough.
