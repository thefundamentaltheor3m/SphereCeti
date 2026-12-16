# Potential Mathlib and TauCeti destinations

This file lists results and topics intended for Mathlib or TauCeti, each described so that it
can be filed as an issue.  It deliberately does **not** create a parallel directory tree of
upstream roadmaps.  Each item records the intended home, a precise statement or scope, and the
fallback used if the item has not landed upstream when it is needed (a local version, or an
existing TauCeti import); the items are not ordered.  Filing an item as an issue does not commit
Mathlib or TauCeti to accepting it.

Availability in sections A–C was audited at TauCeti `83769e442d55cda9d85b3927a93b286831c595ff`,
the pin adopted on 2026-11-10.  The pin is now TauCeti `e0c9948c9a026d0ec4127fb1b9869c43aac2c83c`,
adopted on 2026-12-14: every declaration cited below as available still resolves there, and the
one moved file is noted in A11, but items marked missing have not been re-audited at `e0c9948`
except A16.  The [resync watchlist](#g-resync-watchlist) records what each update brought in, with
exact sources.  A result that lands upstream after the pin still needs a dependency update and
interface validation before this package can import it.

The list follows two rules:

1. SphereCeti never waits for upstream work.  When the production development needs a general
   theorem, it proves it locally, stated in the form intended for its upstream home, and keeps the
   proof usable.
2. Contributing a result upstream lets the local proof be replaced by an import; it is not part of
   the proof of the sphere-packing main theorems.

## Issue title suggestion

```text
[SphereCeti upstream candidates] General lattice, Fourier, contour, and rigidity results
```

## A. Focused Mathlib candidates

### A1. Continuity of the Fourier transform of an integrable function on a finite-dimensional real
inner-product space

- [ ] **Destination:** Mathlib Fourier analysis.
- [ ] **Current source:** `TauCeti.Analysis.Fourier.Continuous`.
- [ ] **Candidate declarations:**

  ```lean
  MeasureTheory.Integrable.continuous_fourier
  MeasureTheory.Integrable.continuous_fourierInv
  ```

- [ ] **Why general:** these are specializations of Mathlib's vector Fourier theorem.
- [ ] **SphereCeti use:** pointwise Fourier sign conditions and limits in Cohn–Elkies.
- [ ] **Fallback:** import TauCeti.

### A2. Generic restriction to the positive imaginary axis

- [ ] **Destination:** Mathlib upper-half-plane analysis.
- [ ] **Current source:**
  `TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis`.
- [ ] **Candidate declarations:**

  ```lean
  UpperHalfPlane.resToImagAxis
  UpperHalfPlane.RealOnImagAxis
  UpperHalfPlane.PosOnImagAxis
  UpperHalfPlane.EventuallyPosOnImagAxis
  ```

  together with evaluation, algebraic closure, differentiability, and appropriate `@[simp]` and
  `@[fun_prop]` lemmas.

- [ ] **Why general:** none of the definitions is intrinsically modular-form-specific.
- [ ] **SphereCeti use:** sign proofs for E8 and Leech modular kernels.
- [ ] **Fallback:** import TauCeti and migrate Sphere-Packing's older duplicate API by aliases.

### A3. Slash-by-`S` restriction identity

- [ ] **Destination:** Mathlib modular forms, if the maintainers prefer it there; otherwise TauCeti.
- [ ] **Current source:** `TauCeti.NumberTheory.ModularForms.ResToImagAxis`.
- [ ] **Candidate declaration:**

  ```lean
  UpperHalfPlane.resToImagAxis_slash_S
  ```

- [ ] **Why general:** it is a direct identity for Mathlib's slash action and the general
  imaginary-axis restriction.
- [ ] **SphereCeti use:** the `t ↦ 1/t` symmetry underlying Fourier eigenfunction constructions.
- [ ] **Fallback:** exact TauCeti import.

### A4. Generic `S`-transformation of a slash-invariant form and its logarithmic derivative

- [ ] **Destination:** Mathlib modular forms or complex analysis.
- [ ] **Current source:** `TauCeti.NumberTheory.ModularForms.STransform`.
- [ ] **Candidate declarations:**

  ```lean
  TauCeti.ModularForm.comp_ofComplex_S_transform
  TauCeti.ModularForm.differentiableAt_comp_ofComplex_S_transform_iff
  TauCeti.ModularForm.logDeriv_comp_ofComplex_S_transform
  ```

  These are stated for subgroups `Γ` of `GL (Fin 2) ℝ` containing `S`.

- [ ] **SphereCeti use:** contour pairing and zero-counting arguments.
- [ ] **Fallback:** exact TauCeti import.

### A5. q-coefficient vanishing versus cusp-function Big-O

- [ ] **Destination:** Mathlib q-expansion theory, or TauCeti if Mathlib considers it too
  specialized.
- [ ] **Current source:** `TauCeti.NumberTheory.ModularForms.QExpansion.BigO`.
- [ ] **Candidate declarations:**

  ```lean
  TauCeti.UpperHalfPlane.cuspFunction_isBigO_pow_iff_qExpansion_coeff_eq_zero
  TauCeti.UpperHalfPlane.tendsto_valueAtInfty
  ```

  The equivalence assumes analyticity of the cusp function of a raw function `f : ℍ → ℂ`; the
  former one-directional lemmas are its two directions.  Mathlib's
  `UpperHalfPlane.orderAtInfty` and `orderAtInfty_eq_qExpansion_order` cover part of this
  dictionary but do not replace it.

- [ ] **Why general:** the main layer is about periodic functions with analytic cusp functions,
  with modular-form corollaries.
- [ ] **SphereCeti use:** uniform cusp decay and Schwartz estimates from finite q-data.
- [ ] **Fallback:** import TauCeti.

### A6. `SchwartzMap.mkOfCocompact`

- [ ] **Destination:** Mathlib Schwartz space.
- [ ] **Current source:**
  `SpherePacking.ForMathlib.RadialSchwartz.SchwartzMap`.
- [ ] **Candidate declaration:** construct a Schwartz map when all polynomial derivative bounds hold
  eventually in the cocompact filter, using compact boundedness for the remaining region.
- [ ] **Why general:** no sphere-packing content.
- [ ] **SphereCeti use:** magic-function Schwartz proofs.
- [ ] **Fallback:** retain a focused `ForMathlib` file with provenance and regression tests.

### A7. Radial Schwartz submodule and Fourier involution

- [ ] **Destination:** Mathlib Schwartz/Fourier analysis.
- [ ] **Current source:** `SpherePacking.ForMathlib.RadialSchwartz.Basic` and related files.
- [ ] **Candidate declarations:**

  ```lean
  RadialSchwartzMap
  RadialSchwartzMap.fourierTransformCLM
  RadialSchwartzMap.fourier_apply_apply
  ```

  plus self/skew-adjoint eigenspace decompositions.

- [ ] **Why general:** it is a reusable Fourier-analytic subspace on arbitrary finite-dimensional
  inner-product spaces.
- [ ] **SphereCeti use:** common 8+24 magic-function layer.
- [ ] **Fallback:** preserve the current production implementation and make it the standard
  version there.
- [ ] **Design note:** intrinsic radiality factors through `‖x‖`; `ofNormSq` is a separate
  constructor, not the definition of radiality.
- [x] **Already in Mathlib:** `Function.IsRadial`, defined as factoring through `‖·‖`, with
  `Function.isRadial_def` giving the pointwise form used by production
  (`Mathlib/Analysis/Normed/Group/RadialFunction.lean`, mathlib4#44305).  The frozen
  `SphereCeti.Pinned.Function.IsRadial` mirrors production and is not changed; production should
  adopt Mathlib's definition.

### A8. Euclidean `ZLattice` norm-shell finiteness

- [ ] **Destination:** Mathlib `Algebra/Module/ZLattice`.
- [ ] **Candidate declarations:** finiteness of

  ```lean
  {x : Λ | ‖(x : V)‖ ≤ R}
  {x : Λ | ‖(x : V)‖ ^ 2 = a}
  ```

  and transport under linear isometries.
- [ ] **SphereCeti use:** theta coefficients, minimum norms, equality spectra.
- [x] **Available in TauCeti at the pin:** `ZLattice.shell`, `ZLattice.finite_shell`,
  `ZLattice.representationNumber`, and `ZLattice.representationNumber_comap`
  (`TauCeti/Algebra/Module/ZLattice/Shell.lean`).  SphereCeti uses these; a later move to Mathlib
  would change only the import.

### A9. Real inner-product dual lattice versus the bilinear-form dual

- [ ] **Destination:** Mathlib bilinear-form dual lattice / `ZLattice` comparison.
- [ ] **Candidate statement:** identify the inner-product dual of a full Euclidean `ℤ`-lattice with
  `LinearMap.BilinForm.dualSubmodule`, and establish discreteness/full rank.
- [ ] **SphereCeti use:** Poisson summation and self-duality.
- [x] **Available in TauCeti at the pin:** `ZLattice.dual` with `ZLattice.dual_def`, its
  `DiscreteTopology` and `IsZLattice` instances, and `ZLattice.dual_dual`
  (`TauCeti/Algebra/Module/ZLattice/Dual.lean`).  SphereCeti uses these.  The comparison with
  TauCeti's rational dual carrier remains SphereCeti's (Layer 2).

### A10. Covolume squared versus Gram determinant

- [ ] **Destination:** Mathlib `ZLattice`/Haar measure.
- [ ] **Candidate statement:** for a real lattice basis, square of the covolume equals the
  determinant of its Gram matrix; include basis independence and positive-definite square-root
  corollaries.
- [ ] **SphereCeti use:** compare real covolume with TauCeti discriminant/unimodularity.
- [x] **Available in TauCeti at the pin:** `ZLattice.covolume_sq_eq_det_gram`,
  `ZLattice.covolume_dual`, `ZLattice.det_eq_det_gram`, and
  `ZLattice.IsIntegral.isUnimodular_iff_covolume_eq_one`
  (`TauCeti/Algebra/Module/ZLattice/{Covolume,Determinant}.lean`).  SphereCeti uses these.

### A11. Lattice Poisson summation and theta series

- [ ] **Destination:** the TauCeti ThetaSeries roadmap, where general real-lattice duality,
  Poisson summation, theta series, transformation laws, the modular theta form, and the
  rank-8/rank-24 classifications are to be developed.
- [x] **Available in TauCeti at the pin:** Poisson summation over a full lattice,
  `SchwartzMap.tsum_eq_tsum_dual_fourier`, with `SchwartzMap.tsum_eq_tsum_dual_fourier_neg` and
  `SchwartzMap.tsum_eq_tsum_dual_fourier_of_even`
  (`TauCeti/Analysis/Fourier/Poisson/Lattice.lean`; at `83769e4`,
  `TauCeti/Analysis/Fourier/PoissonSummation.lean`); the summability of both sides,
  `ZLattice.summable_poisson_left` and `ZLattice.summable_poisson_right`
  (`TauCeti/Analysis/Distribution/SchwartzSpace/ZLattice.lean`); the theta series `ZLattice.thetaSeries` and
  `ZLattice.thetaCoset`, their convergence, holomorphy, q-expansions, and `T`-translation law
  (`TauCeti/NumberTheory/ModularForms/ThetaSeries/`).  SphereCeti uses these and keeps no copy.
- [x] **Available in TauCeti at the pin: the theta `S`-transformation.**  For a full lattice of even
  rank `2k`,

  ```text
  Θ_L(-1/τ) = covol(L)⁻¹ (-i)^k τ^k Θ_{L^∨}(τ),
  ```

  obtained by applying `SchwartzMap.tsum_eq_tsum_dual_fourier` to the Gaussian
  `x ↦ exp(π i ‖x‖² τ)`.  Acceptance conditions: the Fourier transform of the complex Gaussian is
  proved for every `τ` in the upper half-plane in Mathlib's `exp(-2πi⟪x,ξ⟫)` normalization; the
  factor `(-iτ)^(d/2)` is stated through natural powers `(-i)^k τ^k` in even rank, so that no
  complex square-root branch occurs; and the statement uses TauCeti's `ZLattice.dual` and
  `ZLattice.covolume` with no extra hypotheses.  TauCeti's `ZLattice.thetaSeries_S_smul`
  (`ThetaSeries/Inversion.lean`) meets these conditions.  The theta series of an even unimodular
  lattice as a level-one modular form, `ZLattice.thetaForm`, and the rank-8 and rank-24 identities
  are also at the pin; watchlist G lists them.
- [x] **Upstream test:** the provisional `ThetaSeries` namespace is deleted; `Suggested.lean`
  imports these declarations and keeps only typed checks of their normalizations.

### A12. Contour deformation for half-infinite rectangles

- [ ] **Destination:** Mathlib complex analysis, beside the bounded rectangular Cauchy–Goursat
  theorem.
- [ ] **Current source:** `Sphere-Packing-Lean` `ForMathlib/CauchyGoursat/OpenRectangular.lean`
  (see `PROVENANCE.md`).
- [ ] **Candidate declaration:** deformation of a horizontal edge into the two vertical
  half-lines above its endpoints, with explicit `IntegrableOn` hypotheses on the half-lines and
  the top edge controlled by convergence of the top-edge integrals to zero.
- [ ] **Why general:** it depends only on the bounded rectangle theorem and dominated limits; the
  statement mentions no packing or modular object.
- [ ] **SphereCeti use:** vertical-line rewrites, Laplace representations, and double-zero
  arguments for the magic functions.
- [ ] **Fallback:** the Layer 8 target in `Suggested.lean`.
- [ ] **Upstream test:** no project import remains in a minimal reproduction.

**Partial upstream coverage at the pin:** Mathlib's unbounded-rectangle theorem is in the pinned
dependency graph; see watchlist G.  It assumes uniform decay of the function
throughout the strip.  The local `horizontal_add_vertical_eq_vertical_of_tendsto_top` assumes
only that the top-edge integrals tend to zero.  Keep that more general target and use the landed
theorem for the uniform-decay specialization; do not strengthen the local hypothesis to remove it.

### A13. Segment change of variables for curve integrals

- [ ] **Destination:** Mathlib `MeasureTheory.Integral.CurveIntegral`.
- [ ] **Current source:** `Sphere-Packing-Lean` `Contour/MobiusInv/WedgeSetContour.lean`
  (see `PROVENANCE.md`), restated for a single pair of kernels with genuine derivative
  hypotheses.
- [ ] **Candidate declaration:** change of variables along `Path.segment a b` under
  `ContinuousOn` plus interior `HasDerivAt` hypotheses, with the image path given by
  `Path.map'`.  Mathlib already provides `Path.map'` and `curveIntegral_segment`; the
  change-of-variables lemma is the genuinely new piece.
- [ ] **Why general:** it is a basic curve-integral lemma about Mathlib's own `curveIntegral`
  and `Path.segment`, independent of any application geometry.
- [ ] **SphereCeti use:** the change of variables `z ↦ -1/z` in the magic-function contour
  integrals.
- [ ] **Fallback:** the Layer 8 target in `Suggested.lean`.
- [ ] **Upstream test:** no project import remains in a minimal reproduction.

The structure `ClosedOneFormOn` (which packages the closed-one-form hypotheses together), the
wedge set, and the two signed contour permutations are application geometry and remain in
SphereCeti/Sphere-Packing (section E); Mathlib's Poincaré lemma takes the differentiability and
closure-continuity hypotheses separately.

### A14. Exact zero orders of functions of a real variable

- [ ] **Destination:** TauCeti analysis, as the real-variable companion of
  `TauCeti.IsZeroMultiplicity` in `TauCeti.Analysis.Complex.ZeroMultiplicity`, which records the
  same continuous-cofactor factorization for functions on `ℂ`.
- [ ] **Current source:** `SphereCeti/Analysis/ExactZeroOrder.lean`.
- [ ] **Candidate declarations:**

  ```lean
  SphereCeti.HasExactZeroOrder
  SphereCeti.hasExactZeroOrder_iff
  SphereCeti.HasExactZeroOrder.quantitativeLowerBound
  ```

  The predicate says that `f : ℝ → ℂ` factors near `a` as `(x - a) ^ m * g x` with `g`
  continuous at `a` and `g a ≠ 0`; the lower bound gives `c > 0` with `c * |x - a| ^ m ≤ ‖f x‖`
  near `a`.
- [ ] **Why general:** the statements involve only continuity and norms of a function of a real
  variable; nothing refers to radial profiles or packings.
- [ ] **SphereCeti use:** the Layer 7 predicate `MagicFunction.HasExactZeroOrder` and its
  quantitative lower bound, for the exact zeros of the E8 and Leech radial profiles at the shells
  (Layer 9) and the quantitative stability estimates of D3.

### A15. Finite index of a full sublattice

- [ ] **Destination:** Mathlib `Mathlib/Algebra/Module/ZLattice/Covolume.lean`, beside
  `ZLattice.covolume_div_covolume_eq_relIndex'`.
- [ ] **Current source:** `SphereCeti/ZLattice/RelativeQuotient/Basic.lean`.
- [ ] **Candidate declaration:** for full lattices `Λ ≤ Γ` in a finite-dimensional real inner
  product space, the quotient `Γ / Λ` is finite (`SphereCeti.ZLattice.finite_relativeQuotient`),
  equivalently `Λ.toAddSubgroup.relIndex Γ.toAddSubgroup ≠ 0`.  The abbreviation
  `SphereCeti.ZLattice.RelativeQuotient` for the quotient is local notation and is not proposed.
- [ ] **Why general:** it involves only the two lattices and their covolumes; nothing refers to
  packings.
- [ ] **SphereCeti use:** the Layer 10 embedding of the center orbits of an optimal periodic
  packing into the quotient of the generated lattice by the period lattice.

- [ ] **Fallback:** the local SphereCeti declarations.

### A16. Integral lattices have covolume at least one

- [ ] **Destination:** TauCeti `TauCeti/Algebra/Module/ZLattice/Determinant.lean`, beside
  `ZLattice.IsIntegral.one_le_det`.
- [ ] **Current source:** `SphereCeti/ZLattice/Covolume/Bound.lean`.
- [ ] **Candidate declaration:** an integral full lattice in a finite-dimensional real inner
  product space has covolume at least one (`ZLattice.IsIntegral.one_le_covolume`).
- [ ] **Why general:** it involves only the lattice and its determinant; nothing refers to
  packings.
- [ ] **SphereCeti use:** the Layer 10 lower bound on the covolume of the lattice generated by the
  translated centers of an optimal periodic packing.
- [ ] **Fallback:** the local SphereCeti declaration.
- [x] **Landed after the pin:** TauCeti
  [`0008050`](https://github.com/TauCetiProject/TauCeti/commit/0008050ad043a8cce0593ecee427084aff82957d)
  (#50729, 2026-12-12) adds `ZLattice.IsIntegral.one_le_covolume` to
  `TauCeti/Algebra/Module/ZLattice/Determinant.lean`, after the pin `e0c9948`.  The local
  declaration stays until a later pin includes it; that update must delete it, since the two names
  collide, and use `hΓ.one_le_covolume IsZLattice.span_top` in
  `SphereCeti/ZLattice/Covolume/IndexSqueeze.lean`.

### A18. Positivity at the origin from a nonnegative Fourier transform

- [ ] **Destination:** Mathlib `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean`, beside
  the Schwartz Fourier inversion `FourierPair.fourierInv_fourier_eq`.
- [ ] **Current source:** `SphereCeti/Analysis/Distribution/SchwartzSpace/FourierPositivity.lean`.
- [ ] **Candidate declaration:** a Schwartz function on a finite-dimensional real inner product
  space whose Fourier transform has nonnegative real part, positive at some point, has positive
  real part at the origin (`SchwartzMap.re_apply_zero_pos_of_fourier_nonneg`).
- [ ] **Why general:** it uses only Fourier inversion and positivity of integrals; nothing refers
  to packings.
- [ ] **SphereCeti use:** positivity of `f(0)` and of the density bound of a Cohn–Elkies
  certificate.
- [ ] **Fallback:** the local declaration in the root `SchwartzMap` namespace.

- [ ] **Upstream test:** no project import remains in a minimal reproduction.

### A20. Coordinate boxes in Euclidean space and their boundary layers

- [ ] **Destination:** TauCeti `TauCeti/MeasureTheory/Measure/Haar/EuclideanSpace.lean`, beside the
  cube measures `EuclideanSpace.measure_preimage_ofLp_closedBall`.
- [ ] **Current source:** `SphereCeti/MeasureTheory/Measure/Haar/EuclideanSpace.lean`.
- [ ] **Candidate declarations:** the centered coordinate box `EuclideanSpace.centeredBox ι R` and
  its boundary layer `EuclideanSpace.boxBoundaryLayer ι R t`, their membership and measurability
  lemmas, `volume_centeredBox` (`ENNReal.ofReal (2R) ^ card ι`), `volume_boxBoundaryLayer`, and
  `boundaryLayer_volume_div_volume_tendsto_zero`: a boundary layer of fixed thickness is negligible
  compared with the box as `R → ∞`.
- [ ] **Why general:** the statements are Euclidean measure theory of coordinate boxes; nothing
  refers to packings.
- [ ] **SphereCeti use:** the periodic approximation of sphere packings (MIGRATION D5, Layer 3).
- [ ] **Fallback:** the local declarations in the `EuclideanSpace` namespace.
- [ ] **Upstream test:** no project import remains in a minimal reproduction.

## B. TauCeti IntegralLattices roadmap extensions

These are general algebraic lattice results.  Their sphere-packing consequences remain in
SphereCeti.

### B0. Cohn–Elkies generated-lattice lemma

- [ ] **Destination:** TauCeti IntegralLattices, with a possible later Mathlib extraction of the
  Euclidean subgroup lemma.
- [ ] **Source:** Cohn–Elkies, *New upper bounds on sphere packings I*, Lemma 8.2.
- [ ] **Target statement:** if `S ⊆ V` contains `0`, spans a finite-dimensional real
  inner-product space, and every pairwise squared distance is an even integer, then the additive
  subgroup generated by `S` is a full even integral lattice.
- [ ] **Reusable proof ingredients:** polarization, finite generation from a real basis chosen in
  `S`, discreteness of an integral Gram lattice, and an `IntegralLattice` presentation of the
  generated group.
- [ ] **Why TauCeti:** this is pure integral-lattice formation and is independent of packing
  density or Cohn–Elkies certificates once its hypotheses are stated.
- [ ] **SphereCeti fallback:** `Rigidity.generatedIntegralLattice_evenIntegral_full`.

### B1. E8 as the unique positive-definite even unimodular rank-eight lattice

- [x] **Destination:** `TauCetiRoadmap/IntegralLattices`, milestone 6C, implemented at the pin by
  a theta-independent classification (watchlist G).
- [ ] **Target statement:** every positive-definite even unimodular integral lattice of rank `8` is
  integrally isometric to a canonical E8 integral lattice.
- [ ] **Supporting results for the former local fallback route:**
  - canonical E8 Gram/integral lattice built from TauCeti root data;
  - roots/vectors of norm `2`;
  - finite crystallographic root system, spanning, and ADE decomposition;
  - rank `8` plus `240` roots identifies type E8;
  - the E8 root sublattice has index one;
  - isometry from equality of Gram data;
  - invariance of evenness, unimodularity, and rank.
- [ ] **Why TauCeti:** the statement mentions no real packing, density, or Fourier analysis.
- [x] **Adopted:** `E8.even_unimodular_rank_eight_unique` is TauCeti's
  `IntegralLattice.IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven` with the rank converted
  by `IntegralLattice.finrank_carrier` and the isometry reversed.  It already uses the canonical
  `typeE₈RootLattice`; no new classification proof or theta identity is needed.  The explicit
  production E8 presentation and extension to real isometries remain separate bridges.
- [ ] **Not the preferred proof:** a mass-formula proof would require much more infrastructure and
  yields less explicit data for transporting packings.

### B2. Rootless rank-24 even-unimodular uniqueness

- [ ] **Destination:** TauCeti, by one of two routes; the endpoint stays a mandatory SphereCeti
  dependency until one of them lands.
- [ ] **Target statement:** every positive-definite even unimodular integral lattice of rank `24`
  with no norm-`2` vectors is isometric to the Leech lattice.
- [ ] **Boundary predicate:** upstream statements take the hypothesis as `L.vectorsOfNorm 2 = ∅`,
  the form of TauCeti's `vectorsOfNorm_two_leechLattice` and
  `NiemeierType.vectorsOfNorm_two_lattice_eq_empty_iff`.  The predicate
  `TauCeti.IntegralLattice.IsRootless` and its equivalence `isRootless_iff` in
  [Rootless.lean](SphereCeti/LinearAlgebra/IntegralLattice/Rootless.lean) stay local, like the
  roadmap's `EuclideanLattice.IsRootless`, which unfolds to the same condition.
- [ ] **Upstream route, Niemeier completeness:**
  [OrthogonalTamagawaAndLatticeMass §4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8a3bb96e555138a28e6ddec3e89a539bcf3d0539/TauCetiRoadmap/OrthogonalTamagawaAndLatticeMass/README.md#L534-L540)
  of TauCetiRoadmap proves the automorphism orders of the twenty-four lattices
  `RootfulNiemeierType.lattice` and `leechLattice`, the rank-24 mass, `rank24_classNumber`, and
  uniqueness of the rootless class.  Its
  [2026-12-13 status](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8a3bb96e555138a28e6ddec3e89a539bcf3d0539/TauCetiRoadmap/OrthogonalTamagawaAndLatticeMass/STATUS.md#L30) lists the rank-24
  class number as open.  The isolation theorem, that the Leech row is the only row without roots,
  is already at the pin (`TauCeti.NiemeierType.vectorsOfNorm_two_lattice_eq_empty_iff`, [rank-24
  reference lattices][rank24-reference]); the enumeration of the cases and the selection of the
  matching case are developed upstream, not in SphereCeti.
- [ ] **Direct route, SphereCeti's primary route (MIGRATION, PR M2):** M2a
  (`Leech.exists_frame_of_isRootless`) forces a frame of 24 pairwise orthogonal norm-eight vectors
  in one class modulo `2L`; M2b (`Leech.isTypeII_frameCode`,
  `Leech.nonempty_isometry_of_isPermutationEquivalent_frameCode`) shows that the code
  `Leech.frameCode L v = {ā : 2a ∈ F(L)}` read off from the frame, where `F(x)_i = (x, v_i)`, is
  doubly even self-dual of length 24 and minimum distance at least `8`, and identifies `L` with
  TauCeti's congruence model once that code is the Golay code; M2c
  (`Leech.isPermutationEquivalent_golayCode_of_isTypeII`) proves that every such code is
  permutation equivalent to `BinaryGolay.code`.  M2a and M2b are IntegralLattices candidates (rank
  24, Leech); M2c is a coding-theory candidate (C2).  The final target statement is the same for
  both routes.
- [ ] **M2a bridges:** `Leech.four_le_norm_of_isRootless`, that every nonzero vector of a rootless
  positive-definite even lattice has norm at least `4`, generalizes `four_le_norm_leechLattice`
  and belongs beside `IsPosDef.two_le_integralNorm` in
  `TauCeti/LinearAlgebra/IntegralLattice/PosDef/Minimum.lean`.
  `Leech.ncard_normClassesModTwo_eight_le`, at most `2^23 + 2^11` norm-eight classes modulo `2L`
  in an even unimodular lattice of rank 24, and `Leech.exists_ncard_vectorsOfNorm_eight_mk_eq`, a
  class with 48 norm-eight vectors under the hypotheses of M2, generalize
  `ncard_normClassesModTwo_eight_leechLattice` and belong in
  `TauCeti/LinearAlgebra/IntegralLattice/Rank24/`.  Upstream they take rootlessness as
  `L.vectorsOfNorm 2 = ∅`.
- [ ] **Fallback:** if TauCeti has not provided it when the production uniqueness proof needs
  it, production proves it locally by the direct route, stated and namespaced in the form intended
  upstream, never as an axiom, and replaces the local proof by an import once TauCeti provides it.

### B3. Canonical E8 integral lattice from root-system data

- [ ] **Destination:** TauCeti integral-lattice/root-system bridge.
- [ ] **Target:** convert TauCeti's E8 Cartan/root data into `IntegralLattice`, prove positive
  definiteness, evenness, unimodularity, determinant one, and identify its 240 roots.
- [ ] **SphereCeti use:** compare the existing Euclidean E8 definition with the canonical algebraic
  E8 object.
- [x] **Available in TauCeti at the pin:** `IntegralLattice.typeE₈RootLattice` with
  `isEven_typeE₈RootLattice`, `isPosDef_typeE₈RootLattice`, and `determinant_typeE₈RootLattice`
  (`RootLattice/TypeE/Basic.lean`), and its roots `typeE₈RootEquiv : Fin 240 ≃ _`,
  `representationNumber_typeE₈RootLattice_two`, and `kissingNumber_typeE₈RootLattice`
  (`RootLattice/TypeE/Roots.lean`).  SphereCeti adopts `typeE₈RootLattice` as its canonical E8
  object; the Gram-preserving isometry from the production presentation remains SphereCeti's.

### B4. Explicit Leech integral lattice

- [ ] **Destination:** TauCeti rank-24/code-lattice roadmap.
- [ ] **Target:** a canonical rational integral-lattice object with coordinate/glue and Gram
  presentations, equality between them, evenness, unimodularity, rootlessness, and minimum norm.
- [ ] **SphereCeti use:** the algebraic object behind the real packing.
- [x] **Available in TauCeti at the pin:** `leechLattice`, built from Construction B of
  `BinaryGolay.code` and the odd shift, with `isEven_leechLattice`, `isUnimodular_leechLattice`,
  `isPosDef_leechLattice`, `finrank_leechLattice` (`Rank24/Leech/Basic.lean`), the congruence model
  `mem_leechLattice_carrier_iff_exists`, `minimum_leechLattice`, and
  `vectorsOfNorm_two_leechLattice` (`Rank24/Leech/Minimum.lean`).  SphereCeti adopts `leechLattice`
  as its canonical Leech object and transports it into the packing space; no Gram presentation is
  needed upstream for that.
- [x] **Available in TauCeti at the pin: the kissing number.**  `TauCeti.kissingNumber_leechLattice`
  proves `leechLattice.kissingNumber = 196560` by direct enumeration in
  `Rank24/Leech/MinimalVectors.lean`.  SphereCeti imports it in place of its former local target;
  `Leech.shellCard_four` follows from `TauCeti.ncard_vectorsOfNorm_four_leechLattice` and
  `Leech.representationNumber_lattice`.  The later `ZLattice.IsEven.representationNumber_four_of_rootless` gives another
  route to the real count once the real lattice hypotheses are established (watchlist G).

### B5. Integral-presentation bridge to the ThetaSeries roadmap

- [ ] **Destination:** the analytic theta series, its modularity, and the low-rank
  classifications belong to the TauCeti ThetaSeries roadmap; evenness and unimodularity of
  presentations belong to the IntegralLattices side.
- [ ] **Target:** the bridge from an integral presentation to the roadmap's real-lattice
  evenness, unimodularity, and shell coefficients.
- [ ] **SphereCeti use:** the Layer 5 presentation bridges; avoid a sphere-packing-specific theta
  namespace.
- [ ] **Status:** the real predicates `ZLattice.IsIntegral`, `ZLattice.IsEven`, and
  `ZLattice.IsUnimodular` are in TauCeti at the pin, as are `ZLattice.ratModel`,
  `IntegralLattice.realModel`, inverse isometries, dual transport, and shell comparisons.
  PR #20950 closed unmerged; #21332 supplied the rational model.  SphereCeti reuses these APIs
  through `IntegralPresentation.ratModelIsometry`, the basis-induced isometry from the Gram
  presentation to `ratModel`, and keeps the explicit presentation and application-specific
  transport results (watchlist G).

## C. TauCeti coding-theory and code-lattice roadmap

### C1. Linear codes over finite fields

- [ ] **Destination:** new TauCeti coding-theory roadmap.
- [ ] **Scope:** linear codes, duality, Hamming weight/distance, weight enumerators, self-dual and
  doubly-even binary codes, equivalence under coordinate permutations.
- [ ] **Scope limit:** reusable algebraic coding theory, not a one-off Golay matrix verification.
- [x] **Available in TauCeti at the pin:** `LinearCode`, Euclidean duality, Hamming weights,
  weight enumerators, and doubly-even and Type II binary codes
  (`TauCeti/InformationTheory/Coding/`).

### C2. Extended binary Golay code

- [ ] **Destination:** coding-theory roadmap.
- [ ] **Targets:** explicit construction; dimension `12`; self-duality; doubly-evenness; minimum
  distance `8`; relevant weight enumerator and automorphism facts.
- [ ] **SphereCeti use:** Leech coordinate/glue construction and rootlessness.
- [ ] **Uniqueness (missing upstream):** every doubly even self-dual binary code of length 24 with
  minimum weight at least 8 is permutation equivalent to `BinaryGolay.code`, the roadmap's
  `Leech.isPermutationEquivalent_golayCode_of_isTypeII` (M2c); it is not at the pin nor at
  `e0c9948`.  Fallback: the local proof by shortening on an octad; alternative source in
  `PROVENANCE.md` §4.
- [x] **Available in TauCeti at the pin:** `BinaryGolay.code`, generated by the systematic matrix
  `[I₁₂ | B]`, with `finrank_code`, `natCard_code`, `isSelfDual_code`, `isDoublyEven_code`,
  `eight_le_hammingNorm`, and `weightEnumerator_code`
  (`Binary/Golay/Basic.lean`).  It was already present at the previous pin `1308f31`.
  SphereCeti adopts it as the canonical code and states that its cyclic-generator description is
  permutation equivalent to it, with TauCeti's `IsPermutationEquivalent`
  (`Coding/Equivalence.lean`).

### C3. Code-lattice constructions

- [ ] **Destination:** code-lattice roadmap connected to IntegralLattices.
- [ ] **Targets:** Construction A and its dual/even/unimodular criteria, shifted/glue variants, and
  explicit E8/Leech comparisons.
- [x] **Available in TauCeti at the pin:** Construction A and Construction B, and the Leech lattice
  as the odd-shift glue of Construction B of the Golay code (B4).
- [ ] **Critical naming rule:** naive Construction A from the extended Golay code is not itself the
  Leech lattice.

## D. Larger TauCeti roadmaps suggested by the uniqueness literature

These are not required to finish SphereCeti's main theorems on density and exact periodic
uniqueness.

### D1. Radial Fourier interpolation in dimensions 8 and 24

- [ ] **Scope:** interpolation bases, uniqueness of radial Schwartz functions from values and radial
  derivatives at E8/Leech radii, construction of the magic functions as basis elements.
- [ ] **Source:** the E8/Leech universal-optimality and interpolation theory.
- [ ] **SphereCeti preparation:** retain exact zero multiplicities and radial derivative data.

### D2. Universal optimality of E8 and Leech

- [ ] **Scope:** point configurations, admissible pair potentials, completely monotone functions of
  squared distance, energy per point, periodic and lattice formulations, interpolation-derived
  lower bounds, equality and uniqueness.
- [ ] **Why separate:** this is a theory of energies, not merely sphere radius and packing density.
- [ ] **Dependencies:** D1 plus point-configuration/energy infrastructure.

### D3. Quantitative stability for sharp lattice inequalities

- [ ] **Scope:** norms/metrics on Gram matrices and lattices modulo isometry, quantitative
  determinant and minimum-norm rigidity, E8/Leech stability estimates.
- [ ] **SphereCeti preparation:** retain numerical constants and multiplicity estimates instead of
  collapsing every argument to qualitative zero/nonzero facts.

### D4. Periodic local-frame stability

- [ ] **Scope:** almost-optimal periodic packings, large finite frames locally modeled on E8 or
  Leech, quantitative dependence on density defect.
- [ ] **Why separate:** the conclusion is local-frame resemblance, not global congruence.
- [ ] **Dependencies:** D3 plus finite-pattern geometry and quantitative Cohn–Elkies estimates.

### D5. Equality and rigidity for sharp linear-programming bounds

- [ ] **Scope:** an abstract framework that turns strict direct/Fourier signs and exact zero sets
  into structural constraints on optimal periodic configurations.
- [ ] **Potential destination:** TauCeti discrete geometry or harmonic analysis.
- [ ] **SphereCeti role:** first substantial worked example in dimensions 8 and 24.
- [ ] **Upstream threshold:** wait until E8 and Leech reveal a genuinely common statement; do not
  abstract a single proof prematurely.

### D6. Euclidean point configurations and energy density

- [ ] **Scope:** locally finite configurations, periodic configurations, finite-pattern quotient,
  energy per point, translation/isometry/scale actions, and limits independent of fundamental
  domains.
- [ ] **Use:** universal optimality and other sharp energy problems.

### D7. Niemeier lattices

- [ ] **Scope:** rank-24 positive-definite even unimodular lattices, root systems, glue codes,
  construction and classification of the 24 isometry classes.
- [ ] **Relationship to SphereCeti:** supplies B2 as the rootless case, but is much broader than the
  minimum needed for Leech packing uniqueness.

## E. Candidates that should remain in SphereCeti/Sphere-Packing

The following are application-specific and should not be pushed upstream merely because they are
important:

- [ ] the `SpherePacking` and `PeriodicSpherePacking` semantics;
- [ ] the `CohnElkies.Certificate` structure specialized to packing density;
- [ ] E8 and Leech magic modular forms;
- [ ] the exact E8 and Leech auxiliary functions;
- [ ] dimension-specific contour decompositions and sign inequalities;
- [ ] the closed-one-form structure `ClosedOneFormOn`, the wedge set, and the signed contour
  permutations under `z ↦ -1/z`;
- [ ] E8/Leech packing density formulas, and the count-to-volume bridge between center counts and
  `SpherePacking.density`;
- [ ] the equality-case path from a periodic packing to a generated lattice;
- [ ] the main theorems on optimality and periodic uniqueness.

General sublemmas inside those developments may still be upstream candidates, but the application
assembly belongs with the application.

## F. Conversion to GitHub issues

When an item is ready, its issue should contain:

```text
Destination repository/roadmap:
Motivating SphereCeti use:
Proposed declarations:
Current local or sibling implementation:
Exact source commit/path:
Mathlib/TauCeti overlap search:
Normalization decisions:
Minimal first PR:
Deletion/import payoff after landing:
```

Mark an item complete here only after SphereCeti has switched to the upstream declaration or has
explicitly decided that the local version is permanent.

## G. Resync watchlist

The current pin, TauCeti `e0c9948`, was adopted on 2026-12-14; see
[the dependency update of 2026-12-14](#dependency-update-of-2026-12-14).  The audit that opens this
section was made for the previous pin.

Checked on **2026-11-10** against exact public Git snapshots, including source statements and
mainline history, and adopted the same day: the package pin moved from TauCeti
`271e1af4dd54c50b9192cf3e213b7686843a0b3a` (Lean `v4.36.0-rc1`, Mathlib
`2cabef97b63d3275776b8b060d802de6a6fa1055`) to the snapshot below, and both Lean libraries and the
compiled admission audit pass on it (see `VALIDATION.md`).  This supersedes the 2026-10-25
watchlist, against TauCeti `8384538` and TauCetiRoadmap `6493273`: the former open items have
landed.  TauCetiRoadmap was rechecked at upstream `20833089`.

| Audited component | Exact revision / toolchain |
|---|---|
| TauCeti | [`83769e442d55cda9d85b3927a93b286831c595ff`][tc-snapshot] |
| Its Lean toolchain | `leanprover/lean4:v4.36.0-rc2` |
| Its resolved Mathlib | [`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`][tc-manifest] |
| Mathlib master, checked separately | [`21fc68be3752a8b64e4829512cdb95a8917e4d7f`][mathlib-snapshot] |
| Sphere-Packing-Lean main | [`803f1623539ece84a19b2b6805764b8dea9ea6e6`][production-toolchain], Lean `v4.35.0` |

Mathlib master is not an independent upgrade candidate: SphereCeti follows the exact graph in
TauCeti's manifest.  Production has advanced beyond the frozen 4.32 semantic baseline, but still
needs the synchronized migration before `Pinned.lean` can be removed.

### Dependency update of 2026-12-14

| Component | Before | After |
|---|---|---|
| Lean | `v4.36.0-rc2` | `v4.37.0-rc1` |
| TauCeti | `83769e442d55cda9d85b3927a93b286831c595ff` | [`e0c9948c9a026d0ec4127fb1b9869c43aac2c83c`](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c) |
| Mathlib, resolved | `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` | `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` |
| batteries, resolved | `6d971e7` | `3b21c69` |

This is step 3 of [MIGRATION A1](MIGRATION.md#pr-a1--one-shared-dependency-revision).  It imports
none of the results first available at `e0c9948` and adds no targets; the roadmap change of
2026-12-16 [imports them](#results-of-tauceti-e0c9948-imported-by-the-roadmap).  It absorbs the
following changes, all without deprecated aliases.

- **Moved TauCeti modules:** `TauCeti.Analysis.Complex.LaplaceTransform` to
  `TauCeti.Analysis.LaplaceTransform.Truncated` (`270d799`, #42172), which no longer re-exports
  `Mathlib.Analysis.Complex.LocallyUniformLimit`; `TauCeti.Analysis.Fourier.PoissonSummation` to
  `TauCeti.Analysis.Fourier.Poisson.Lattice` (`e7840f3`, #47566);
  `TauCeti.Analysis.Normed.Lp.PiLp` to `TauCeti.Analysis.Normed.Lp.PiLp.Basic` (`5dd9ea4`, #43261);
  `TauCeti.Analysis.Normed.Module.LocalFactorization` to
  `TauCeti.Topology.Algebra.Module.LocalFactorization` (`a47b973`, #49963).
  `TauCeti.NumberTheory.ModularForms.LevelOne.GradedRing` was deleted (`7fc30d9`, #45095): Mathlib's
  `ModularForm.mvPolynomialEquiv` replaces `TauCeti.ModularForm.mvPolynomialEquivModularForms`.
- **Renamed TauCeti declarations:** `TauCeti.UpperHalfPlane.qExpansion_coeff_unique` and
  `TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul` are now Mathlib's
  `UpperHalfPlane.qExpansion_coeff_unique` and `UpperHalfPlane.upperRightHom_smul`;
  `TauCeti.eq_of_eventually_sub_pow_smul_eq` is `ContinuousAt.eq_of_eventually_sub_pow_smul_eq`,
  with the factorizations assumed on `𝓝[≠] z`; the field `IntegralLattice.isLattice` is
  `IntegralLattice.isFullLattice`.
- **Changed signatures:** `TauCeti.fourier_im_eq_zero_of_map_neg_eq_conj` no longer assumes
  integrability, so `Function.Even.im_fourier_eq_zero` applies it directly;
  `Asymptotics.IsBigO.isBigO_principal_Ici` takes one boundedness hypothesis in place of two;
  `TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul` no longer assumes interval
  integrability, so under the `unusedArguments` linter that hypothesis also leaves SphereCeti's
  `TauCeti.contDiff_intervalIntegral_mul_cexp_neg_mul_real`,
  `TauCeti.contDiff_integral_Ioc_mul_cexp_neg_pi_mul` and
  `TauCeti.contDiff_integral_Ioc_mul_cexp_neg_pi_mul_norm_sq`.
- **Mathlib:** mathlib4 #46495 removed the coercion from a `ContinuousMapClass` to `C(α, β)`
  (use `toContinuousMap`).  Deprecated names were replaced: `Real.exp_nat_mul` and
  `Complex.exp_nat_mul` by `exp_natCast_mul`, `Complex.exp_int_mul` by `exp_intCast_mul`,
  `LinearEquiv.coe_coe` by `LinearEquiv.coe_toLinearMap`, `div_left_inj'` by `div_left_inj₀`,
  `div_div_cancel_left'` by `div_div_cancel_left₀`, and `Set.nonempty_iff_ne_empty` by
  `Set.ne_empty_iff_nonempty`.
- **Batteries:** the linter namespace `Batteries.Tactic.Lint` is now `Batteries.Linter` (deprecated
  since 2026-10-10), which `scripts/Audit.lean` opens, and `checkType` left the default linter
  set, so `policy/audits.json` no longer lists it.
- **Duplicates replaced by TauCeti's declarations:** `SchwartzMap.dilate`,
  `SchwartzMap.dilate_apply` and `SchwartzMap.fourier_dilate_apply` (TauCeti's `f.dilate hc` is
  `x ↦ f (c • x)`, the opposite scale convention to the deleted `dilate hc f`, `x ↦ f (c⁻¹ • x)`;
  see [CONVENTIONS §10](CONVENTIONS.md#10-fourier-transform)), `SchwartzMap.fourier_fourier_apply`,
  and `TauCeti.jacobiTheta₂_add_one_right` (added by TauCeti `b53e5ea`, #49126, in
  `TauCeti/NumberTheory/ModularForms/JacobiTheta/TwoVariable.lean`).

**Standing collision hazard.**  About 107 public SphereCeti declarations, in 18 files, live in
`TauCeti.*` namespaces: theta functions, Laplace transforms, q-expansions, Gaussian Fourier
transforms and a few lattice and coding lemmas.  A TauCeti declaration of the same name breaks every
module that imports both.  `lake build` and the compiled audit see only SphereCeti's import
closure, about 1,050 of TauCeti's roughly 68,000 modules at `e0c9948`: the duplicate
`TauCeti.jacobiTheta₂_add_one_right` lay outside it and was found only by scanning TauCeti's
source tree.  Every dependency update therefore scans TauCeti's full source tree and the compiled
Mathlib for SphereCeti's public names.  A16 is a known collision at the next pin.  Moving these
declarations out of the `TauCeti` namespace, or upstreaming them, removes the hazard.

### Results of TauCeti e0c9948 imported by the roadmap

Checked on **2026-12-14** against TauCeti
[`e0c9948c9a026d0ec4127fb1b9869c43aac2c83c`](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c)
(Lean `v4.37.0-rc1`, Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`), the preferred shared
revision of [MIGRATION A1](MIGRATION.md#pr-a1--one-shared-dependency-revision); the alternative
`5d765cbcf944d5c0281663ce9d2d841a58d28e94` (`v4.37.0-rc2`, Mathlib
`a7bad5ae42e320dcf36ebf887120108d5239c727`) has the same files.  Production `main` was
[`9cc76ab7daf2fb673bdd8b27802f570042aaa890`](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/9cc76ab7daf2fb673bdd8b27802f570042aaa890/lean-toolchain),
Lean `v4.37.0-rc1`.  This revision is the pin since 2026-12-14 (A1, step 3; see
[the dependency update of 2026-12-14](#dependency-update-of-2026-12-14)), and the roadmap change of
2026-12-16 imports the results below into `Suggested.lean`.  A result whose statement already gives
what the roadmap needs is used directly, through a sorry-free typed `example`; where TauCeti proves
a statement only for `leechLattice` and the roadmap needs it for an arbitrary rootless lattice, a
bridge target remains.  No existing target is supplied by these results.

| Result | Declarations and exact source | Treatment in `Suggested.lean` |
|---|---|---|
| Unit-ball volumes in dimensions 8 and 24 | `TauCeti.unitBallVolume_eight`, `TauCeti.unitBallVolume_twentyFour`, and the scaling `TauCeti.volume_ball_eq_unitBallVolume_mul`, [UnitBall.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Geometry/Euclidean/Volume/UnitBall.lean#L102-L221) | typed `example`s: the balls of radius `√2/2` in `V 8` and `1` in `V 24` have volumes `π⁴/384` and `π¹²/12!`, and milestone 1 of Layer 9 bounds `SpherePackingConstant 8` and `SpherePackingConstant 24` by these constants; the densities `E8.packing_density` and `Leech.packing_density` keep their statements |
| The norm-eight Leech count | `TauCeti.ncard_vectorsOfNorm_eight_leechLattice`, [Count.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/NormEightVectors/Count.lean#L643-L649) | typed `example`: `r_L(8) = 398034000` for every rootless `L`, with the target `Leech.representationNumber_two_mul_eq_of_isRootless` at `m = 4` |
| Vectors in one class modulo `2L` | `TauCeti.IntegralLattice.normClassesModTwo`, `eq_or_eq_neg_or_form_eq_zero_of_mk_eq`, `encard_setOf_mem_vectorsOfNorm_and_mk_eq_le`, `ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo`, [AntipodalPairs/ModTwo.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/AntipodalPairs/ModTwo.lean#L188-L246) | typed `example`s at norm eight: at most `48` vectors per class, pairwise equal, opposite or orthogonal.  Their minimum hypothesis is the bridge target `Leech.four_le_norm_of_isRootless` (TauCeti has `four_le_norm_leechLattice` only); the pigeonhole step is the bridge target `Leech.exists_ncard_vectorsOfNorm_eight_mk_eq` |
| The quadratic space `L / 2L` | `TauCeti.IntegralLattice.nondegenerate_polarBilin_reduceModTwo_quadraticForm`, `reduceModTwo_quadraticForm_of_mem_normClassesModTwo`, [Isometry/ModTwo.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Isometry/ModTwo.lean#L62-L107), on `QuadraticForm.reduceModTwo` of `TauCeti.IntegralLattice.quadraticForm`; the dimension `TauCeti.finrank_zmod_quotSMulTop_two` | typed `example`s for every even unimodular `L`: `Q₂` is nonsingular and vanishes on the norm-eight classes |
| The Arf zero count | `QuadraticMap.card_subtype_apply_eq_zero_of_pos_of_finrank_eq`, [Arf/Basic.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/QuadraticForm/Arf/Basic.lean#L546-L556) | typed `example`: `Q₂` has `2^23 ± 2^11` zeros on `L / 2L` for every even unimodular `L` of rank 24.  The bound `2^23 + 2^11 = 8390656` on the norm-eight classes is the bridge target `Leech.ncard_normClassesModTwo_eight_le` |
| The norm-eight classes of Leech | `TauCeti.ncard_normClassesModTwo_eight_leechLattice`, [Arf.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Arf.lean#L288-L299) | typed `example`: the Leech lattice, with `8292375` classes, meets `Leech.ncard_normClassesModTwo_eight_le` |
| The general rank-24 representation formula | `ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four`, [RankTwentyFour.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/NumberTheory/ModularForms/ThetaSeries/RankTwentyFour.lean#L180-L194) | already imported at `83769e4`, unchanged; Layer 6 representation numbers and the M2a target `Leech.representationNumber_two_mul_eq_of_isRootless` |

The three bridge targets of M2a are candidates for TauCeti beside the Leech statements they
generalize ([B2](#b2-rootless-rank-24-even-unimodular-uniqueness)).

### Results of TauCeti e0c9948 not used by the roadmap

These are in the dependency graph, but no roadmap statement needs them.

| Result | Declarations and exact source | Reason |
|---|---|---|
| Packing radius and densities of a positive definite form | `TauCeti.PosDefForm.packingRadius`, `centerDensity`, `density` and `measureReal_iUnion_ball_packingRadius_inter_div`, [Density.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/NumberTheory/GeometryOfNumbers/PosDefForm/Density.lean#L146-L258) | not imported: they describe `ℤⁿ` in the space `FormSpace A` of a positive definite real matrix `A`, with other normalizations; see the note below |
| Leech frame and Arf invariant | `TauCeti.leechFrameVector`, `leechFrameClass`, `mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff`, [Frame.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Frame.lean#L74-L151); `arf_reduceModTwo_quadraticForm_leechLattice`, [Arf.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Arf.lean#L217-L229) | proof material for M2b, the frame `±4 eᵢ` of the target lattice; no target statement needs it.  `Frame.lean` is not imported; `Arf.lean` is, for the class count above |
| Integer form of the congruence model | `TauCeti.intCast_div_two_mem_leechLattice_carrier_iff`, [Minimum.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Minimum.lean#L144-L158) | proof material for M2b, in the coordinates `a / 2`; in scope through `Minimum.lean`, while the target statements use `mem_leechLattice_carrier_iff_exists` |
| Rootless gluing of Golay Construction B | `TauCeti.BinaryGolay.vectorsOfNorm_two_ofIsotropicSubgroup_constructionBLattice_eq_empty_iff`, [Overlattices.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Overlattices.lean#L78-L98) | not imported: it assumes the fixed Construction B sublattice, not an arbitrary rootless lattice, and belongs to the gluing alternative of [MIGRATION M2](MIGRATION.md#upstream-alternative-niemeier-classification) |

**Two notions of center density.**  TauCeti's `PosDefForm.centerDensity` is `ρ^d / covol`, with `ρ`
the packing radius, half the minimal separation.  SphereCeti's
`PeriodicSpherePacking.centerIntensity`, used by rigidity, is `N / covol` for `N` center orbits.
On E8, with `ρ = √2/2` and covolume one, they are `1/16` and `1`.  TauCeti's `density` is a real
number and its fundamental-domain result is a proportion of one fundamental domain; it still needs
a comparison with the limsup ball density `SpherePacking.density` in `ℝ≥0∞` (Layer 3).  No typed
check relates the two: TauCeti's form `A` would first have to be identified with the Gram matrix
of a basis of the packing lattice, through an isometry of `FormSpace A` onto `V d`.

**Still missing at `e0c9948`:** rootless rank-24 uniqueness and binary Golay uniqueness.  The
first is B2; the second is M2c.

### Landed targets adopted in the dependency update of 2026-11-10

| Former local target / use | Landed declaration and exact source |
|---|---|
| `ThetaSeries.thetaSeries_neg_inv` | `ZLattice.thetaSeries_S_smul`, [Inversion.lean][theta-inversion] |
| `ThetaSeries.thetaForm`, `coe_thetaForm`, `qExpansion_thetaForm_coeff` | `ZLattice.thetaForm`, `ZLattice.coe_thetaForm`, `ZLattice.qExpansion_thetaForm_coeff`, [LevelOne.lean][theta-levelone] |
| `ThetaSeries.thetaForm_eq_E₄`, `representationNumber_two_rank_eight` | `ZLattice.IsEven.thetaForm_eq_E₄`, `ZLattice.IsEven.representationNumber_two_of_finrank_eq_eight`, [Eisenstein.lean][theta-eisenstein] |
| `ThetaSeries.thetaForm_rank_24`, `coe_thetaForm_rank_24_rootless` | `ZLattice.IsEven.thetaForm_eq_E₄_cube_add_smul_discriminant` and pointwise `thetaSeries_eq_E₄_cube_add_mul_discriminant`, [RankTwentyFour.lean][theta-rank24]; specialize the root count to zero for the rootless identity |
| `E8.even_unimodular_rank_eight_unique` | `TauCeti.IntegralLattice.IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven`, [SmallRankUnimodular.lean][e8-classification] |
| `Leech.kissingNumber_integralLattice` | `TauCeti.kissingNumber_leechLattice`, [MinimalVectors.lean][leech-minimal] |
| Alternative route to `Leech.shellCard_four` | `ZLattice.IsEven.representationNumber_four_of_rootless`, [RankTwentyFour.lean][theta-rank24] |

The theta inversion theorem uses the same `ModularGroup.S • τ`, positive Poisson phase, inverse
covolume, and natural powers as the local target; only multiplication is grouped differently.
The modular-form constructor takes evenness, unimodularity, then rank, instead of the local
argument order.  `Suggested.lean` imports these APIs in place of the former `ThetaSeries`
stand-ins, records the normalizations as typed `example`s, and keeps the application-facing
`Theta` corollaries with their presentation hypotheses as short specializations.

The rank-eight classification is **theta-independent** and uses the same canonical
`typeE₈RootLattice`.  Its conclusion is `Nonempty (Isometry typeE₈RootLattice L)`, so the local
orientation uses `Isometry.symm`.  Its rank hypothesis is `Module.finrank ℤ L = 8`; convert the
local ambient rational rank with `IntegralLattice.finrank_carrier`.  This removes the theta
identity from the E8 periodic-uniqueness dependency chain.  The production E8
presentation and extension to real isometries still require their own comparisons.

The Leech kissing number is proved by direct enumeration, independently of theta series.  It
directly supplies the algebraic target; `Leech.shellCard_four` follows from its norm-four count
`TauCeti.ncard_vectorsOfNorm_four_leechLattice` through `Leech.representationNumber_lattice`,
which reaches the chosen Euclidean embedding.  Alternatively the general rootless rank-24 theorem applies directly to that
Euclidean lattice once its evenness, unimodularity, rank, and absence of norm-two vectors have
been established.  A count in TauCeti's `realModel` is not automatically a count in SphereCeti's
coordinate image.

### Real/rational models: reuse the generic transport

- [RationalModel.lean][rational-model] supplies `ZLattice.ratModel`, `ratModelCarrierEquiv`,
  `isPosDef_ratModel`, `finrank_ratModel`, `isEven_ratModel_iff`, `isUnimodular_ratModel_iff`,
  `determinant_ratModel`, `discriminant_ratModel`, `ratModelDualEquiv`, and
  `ratModelDiscriminantGroupEquiv`.  The namespace is `ZLattice`, not the old proposal's
  `TauCeti.ThetaSeries`.
- [RealModel.lean][real-model] supplies `TauCeti.IntegralLattice.realModel`,
  `ratModelRealModelIsometry`, `realModelDualEquiv`, `realModelDiscriminantGroupEquiv`,
  `Isometry.ofRealModel`, and `ZLattice.realModelRatModelIsometry`.  The former watchlist's
  assertion that the converse, inverses, and dual transport are missing is obsolete.
- [ModelShell.lean][model-shell] supplies `ZLattice.shell_eq_image_vectorsOfNorm_ratModel`,
  `ZLattice.ncard_vectorsOfNorm_ratModel`, and
  `TauCeti.IntegralLattice.representationNumber_realModel`.

The remaining comparison is concrete: `P.toIntegralLattice` has ambient space `Fin d → ℚ`,
whereas `ZLattice.ratModel` has ambient space `ℚ ⊗[ℤ] Λ`.  The roadmap target
`IntegralPresentation.ratModelIsometry` is their `IntegralLattice.Isometry`, induced by `P.basis`
(`ratModelIsometry_single`) and depending on the Gram equation, with `isIntegral_real` supplying
the integrality hypothesis of `ratModel`.  `isEven_real` and `isUnimodular_real` are now proved by
transporting `isEven_ratModel_iff` and `isUnimodular_ratModel_iff` along it; the dual, shell, and
discriminant adapters are to be obtained the same way.  Do not delete `IntegralPresentation`, introduce another
abstract conversion, or infer that a returned carrier equivalence alone establishes the required
Gram compatibility.  Audit `carrierEquiv`, `dualCarrierEquiv`, `shellEquiv`, and
`realIsometryOfIsometry` as application adapters instead of reproving their generic ingredients.

### API changes absorbed in the update of 2026-11-10

Renames without deprecated aliases between `271e1af` and the pin:

- `TauCeti.continuous_fourier_of_integrable` is replaced by
  `MeasureTheory.Integrable.continuous_fourier`, with inverse counterpart `continuous_fourierInv`
  in [Continuous.lean][fourier-continuous] (#23743).  The `#check` in `Suggested.lean` was updated.
- `TauCeti.UpperHalfPlane.cuspFunction_isBigO_pow_of_qExpansion_coeff_eq_zero` is replaced by
  `cuspFunction_isBigO_pow_iff_qExpansion_coeff_eq_zero` in [BigO.lean][q-bigo] (#31801).  It
  assumes analyticity of the raw function's cusp function and gives an equivalence; the old
  implication uses its `.mpr` direction.  The `#check` was updated.
- `TauCeti.ModularForm.sturm_bound_finiteIndex` is now `ModularForm.sturm_bound_finiteIndex`, still
  defined in TauCeti's `SturmBound.lean` but in Mathlib's root `ModularForm` namespace (#24387).
  The `#check` was updated.
- `TauCeti.fourier_gaussian_of_im_pos` and `..._of_finrank_eq_two_mul` from the 1F Gaussian PR
  #19284 were removed as duplicates (#32129); the surviving forms are
  `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul` and its `_of_finrank_eq` variant.  SphereCeti
  imports neither; `SchwartzMap.gaussian` and `gaussian_apply` remain.
- The differentiability S-transform theorem is now
  `TauCeti.ModularForm.differentiableAt_comp_ofComplex_S_transform_iff`, for subgroups of
  `GL (Fin 2) ℝ`, in [STransform.lean][s-transform].  The transformation and logarithmic-derivative
  names remain; compare hypotheses when porting production uses.

No Mathlib change between `2cabef9` and `1b1ccf4` renames or deprecates a declaration used by
`Suggested.lean`, `Pinned.lean`, or `scripts/Audit.lean`, and the audit's linter set is unchanged.

The [atomic update checklist](CONTRIBUTING.md#pin-updates) covers both Lean libraries, the
compiled admission ledger, the exact manifest, configuration/publication pins, and affected tests.
Delete only targets whose full statements are supplied or whose application adapters have been
checked.  No imported Poisson, density, or theta transformation becomes a simp rule.

### Mathlib changes in and beyond the pinned graph

- **Unbounded rectangles (A12), in the pinned graph.**  Mathlib
  [`1a22a591d08f49075418a57625c7c52e2956a169`][mathlib-rectangles] adds
  `Complex.integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on`
  and limit variants in `Mathlib/Analysis/Complex/CauchyIntegral.lean`.  The theorem assumes
  `Tendsto f (comap Complex.im atTop ⊓ 𝓟 strip) (𝓝 0)`, uniform decay of `f` through the strip.
  Our target assumes only that the top-edge integrals tend to zero, so retain it.  Use the new
  theorem for uniform-decay applications and preserve the derivative/integrability hypotheses.
- **Order at infinity, in the pinned graph.**  Mathlib
  [`e1b16f5f6a696c975ec188a85ed08ba1cc98f3bc`][mathlib-order] adds
  `Mathlib/NumberTheory/ModularForms/OrderAtInfty.lean`, including
  `UpperHalfPlane.orderAtInfty`, `orderAtInfty_eq_qExpansion_order`, `isTheta_orderAtInfty`, and
  `orderAtInfty_mul_of_holo`.  Search these before adding generic order/cusp estimates; they do
  not replace all of TauCeti's A5 coefficient/Big-O dictionary or Sturm theory.
- **No new replacement found for A13, A6, or the rest of A7.**  The curve-integral changes
  preserve the existing API while changing definition transparency; there is still no matching
  segment substitution theorem.  The inspected Schwartz/Fourier changes do not supply the cocompact
  constructor or radial Schwartz submodule; `Function.IsRadial` itself predates the range (A7).  No substantive new covolume/index result changes
  the current rigidity plan.
- **Mathlib master only at that audit; in the pinned graph since 2026-12-14.**  The
  [cusp API change][mathlib-cusps] moves an arithmetic-group cusp instance to `Cusps.lean` and
  adds cusp/width transport.  The [discriminant derivative change][mathlib-discriminant] supplies
  `ModularForm.normalizedDerivOfComplex_discriminant` and
  `ModularForm.serreDerivative_discriminant`.  Both commits are ancestors of Mathlib `9a422c5`, so
  they can be imported at the current pin.

### Remaining classification and disposition of the former watch items

`Leech.rootless_even_unimodular_rank_twentyFour_unique` remains a required development.  The
new [rank-24 reference-lattice file][rank24-reference] constructs and distinguishes the 24
examples but explicitly does not prove Niemeier completeness.  Neither the theta identities nor
the kissing number removes this dependency.

The former watched PRs are no longer open work: #19284 (Gaussian), #21080 (E₄/Δ polynomial
basis), #21251 (uniform root counts), #19380 (orthogonal sums), #20834 (rank-one theta), and
#20976 (Gauss sums) all landed.  #20950 was superseded by landed #21332 (rational model),
#20860 by #21484 (scaling), and #20694 by #21601 (level).  This disposition was checked against
mainline source/history: a Bors-integrated original PR can be closed with its REST `merged` flag
false even though the code landed.  Additive results are not by themselves reasons to create new
SphereCeti targets.

[tc-snapshot]: https://github.com/TauCetiProject/TauCeti/commit/83769e442d55cda9d85b3927a93b286831c595ff
[tc-manifest]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/lake-manifest.json
[mathlib-snapshot]: https://github.com/leanprover-community/mathlib4/commit/21fc68be3752a8b64e4829512cdb95a8917e4d7f
[production-toolchain]: https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean/blob/803f1623539ece84a19b2b6805764b8dea9ea6e6/lean-toolchain
[theta-inversion]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/NumberTheory/ModularForms/ThetaSeries/Inversion.lean
[theta-levelone]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/NumberTheory/ModularForms/ThetaSeries/LevelOne.lean
[theta-eisenstein]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/NumberTheory/ModularForms/ThetaSeries/Eisenstein.lean
[theta-rank24]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/NumberTheory/ModularForms/ThetaSeries/RankTwentyFour.lean
[e8-classification]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/LinearAlgebra/IntegralLattice/PosDef/SmallRankUnimodular.lean
[leech-minimal]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/MinimalVectors.lean
[rational-model]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/Algebra/Module/ZLattice/RationalModel.lean
[real-model]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/Algebra/Module/ZLattice/RealModel.lean
[model-shell]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/Algebra/Module/ZLattice/ModelShell.lean
[fourier-continuous]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/Analysis/Fourier/Continuous.lean
[q-bigo]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/NumberTheory/ModularForms/QExpansion/BigO.lean
[s-transform]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/NumberTheory/ModularForms/STransform.lean
[mathlib-rectangles]: https://github.com/leanprover-community/mathlib4/commit/1a22a591d08f49075418a57625c7c52e2956a169
[mathlib-order]: https://github.com/leanprover-community/mathlib4/commit/e1b16f5f6a696c975ec188a85ed08ba1cc98f3bc
[mathlib-cusps]: https://github.com/leanprover-community/mathlib4/commit/0e248bc7cb5345837452035093e94bb36398fc0a
[mathlib-discriminant]: https://github.com/leanprover-community/mathlib4/commit/34603ccd1f9d2780659eb9749003e4027e76e250
[rank24-reference]: https://github.com/TauCetiProject/TauCeti/blob/83769e442d55cda9d85b3927a93b286831c595ff/TauCeti/LinearAlgebra/IntegralLattice/Rank24/ReferenceLattices.lean

## H. Coordination with TauCetiRoadmap requests

### H1. LatticePackingsAndPerfectForms §4.11: the lattice Cohn–Elkies bound and the Leech function

- [ ] **Request:** [§4.11](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8a3bb96e555138a28e6ddec3e89a539bcf3d0539/TauCetiRoadmap/LatticePackingsAndPerfectForms/README.md#L1143-L1190) of the
  TauCetiRoadmap LatticePackingsAndPerfectForms roadmap asks for
  [`centerDensity_le_cohnElkies` and `exists_leech_auxiliary`](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8a3bb96e555138a28e6ddec3e89a539bcf3d0539/TauCetiRoadmap/LatticePackingsAndPerfectForms/Suggested.lean#L420-L439):
  the Cohn–Elkies bound for the center density `ρ^n / √det A` of a lattice packing, for a real
  Schwartz function with the usual sign conditions, and a real Schwartz function on `ℝ^24` with
  `f(0) = f̂(0) = 1`, `f ≤ 0` beyond `2` and `f̂ ≥ 0`, giving `γ₂₄ = 4`.  Its
  [status](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8a3bb96e555138a28e6ddec3e89a539bcf3d0539/TauCetiRoadmap/LatticePackingsAndPerfectForms/STATUS.md#L30) records that layer as untouched.
- [ ] **Overlap:** SphereCeti's Layer 4 (Poisson summation over a lattice and the Cohn–Elkies
  bound), Layer 7 (radial eigencomponents), Layer 8 (contour deformation) and the Leech half of
  Layer 9 (`Leech.magic`, its weak signs, `Leech.magic_zero_eq_fourier_magic_zero` and
  `Leech.fourier_magic_re_zero_pos`) contain the analytic content of both requests.  The lattice
  bound is the one-orbit case of `CohnElkies.density_le_of_re`, after scaling the shortest length
  to `r`.
- [ ] **Direction:** the dependency is one-way: SphereCeti imports TauCeti, never the reverse.  When
  the common analytic development is complete, contribute it to TauCeti in the form §4.11 states
  (positive-definite forms and center density), then let SphereCeti import it and keep only the
  comparison with its packing API.  TauCeti does not wait for SphereCeti, and SphereCeti does not
  wait for TauCeti.
- [ ] **What stays in SphereCeti:** arbitrary (non-lattice) packings, periodic packings and the
  periodic equality case, the geometric limsup density in `ℝ≥0∞`, and the count-to-volume bridge
  between them (section E).
- [ ] **Convention to reconcile:** §4.11 bounds `PosDefForm.centerDensity = ρ^n / √det A`, with `ρ`
  half the minimal length; SphereCeti's `centerIntensity` is `N / covol` for `N` center orbits (see
  the [watchlist](#results-of-tauceti-e0c9948-not-used-by-the-roadmap)).  The sign hypotheses
  also differ: §4.11 assumes reality of `f` and `f̂`, whereas SphereCeti's lower-level entry points
  `CohnElkies.density_le_of_re` and `CohnElkies.constant_le_volume_ball_of_re_eq`, like the
  center-count bound `SphereCeti.CohnElkies.limsup_encard_inter_closedBall_div_volume_le`
  ([DensityBound.lean](SphereCeti/CohnElkies/DensityBound.lean)), need only real parts.

