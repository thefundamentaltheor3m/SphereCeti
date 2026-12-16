/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCetiRoadmap.Pinned

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Integral
public import TauCeti.Algebra.Module.ZLattice.ModelShell
public import TauCeti.Algebra.Module.ZLattice.RationalModel
public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.Algebra.Module.ZLattice.Shell
public import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
public import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.Analysis.Fourier.Poisson.Lattice
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.NormEightVectors.Count
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ModTwo
public import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
public import TauCeti.NumberTheory.ModularForms.ResToImagAxis
public import TauCeti.NumberTheory.ModularForms.STransform
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.E8
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Eisenstein
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Leech
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankTwentyFour

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Suggested SphereCeti target statements

This file states the definitions and theorems that the roadmap asks to be formalized, with `sorry`
in place of the proofs and of some definitions: sphere packings and their densities, lattices and
their duals, the Cohn–Elkies bound, lattice theta series, the E8 and Leech lattices, the contour
integrals defining the magic functions, the equality case, and the main theorems on optimality and
periodic uniqueness in dimensions 8 and 24.  The accompanying `README.md` is the definitive
roadmap.  The statements here are suggestions and deliberately nonexhaustive; names and argument
order may change when implementation reveals a form closer to Mathlib's conventions.

Unlike an ordinary TauCetiRoadmap target file, this package imports a fixed version of TauCeti,
the one named in `lakefile.toml`.  The temporary namespace `SphereCeti.Pinned` reproduces the
public Sphere-Packing-Lean definitions at a fixed version of that library.  It is deleted (PR A2
in `MIGRATION.md`) once Sphere-Packing-Lean is built on the same Lean and Mathlib versions and can
be imported directly (PR A1).
-/

public section

open BigOperators MeasureTheory Metric Set Filter Module
open Complex UpperHalfPlane MatrixGroups
open scoped ENNReal FourierTransform Real Topology ModularForm CongruenceSubgroup
open scoped Pointwise SchwartzMap InnerProductSpace Manifold

namespace SphereCeti.Suggested

noncomputable section

universe u

abbrev V (d : ℕ) := SphereCeti.Pinned.V d
abbrev SpherePacking (d : ℕ) := SphereCeti.Pinned.SpherePacking d
abbrev PeriodicSpherePacking (d : ℕ) := SphereCeti.Pinned.PeriodicSpherePacking d
abbrev SpherePackingConstant := SphereCeti.Pinned.SpherePackingConstant
abbrev PeriodicSpherePackingConstant := SphereCeti.Pinned.PeriodicSpherePackingConstant
abbrev RadialSchwartzMap := SphereCeti.Pinned.RadialSchwartzMap

/-! ## Layer 0: exact dependencies and `#check` lines for the declarations used below -/

#check TauCeti.IntegralLattice
#check TauCeti.IntegralLattice.IsEven
#check TauCeti.IntegralLattice.IsUnimodular
#check TauCeti.IntegralLattice.Isometry
#check TauCeti.IntegralLattice.ofGramMatrix
#check UpperHalfPlane.resToImagAxis
#check UpperHalfPlane.resToImagAxis_slash_S
#check TauCeti.UpperHalfPlane.cuspFunction_isBigO_pow_iff_qExpansion_coeff_eq_zero
#check ModularForm.sturm_bound_finiteIndex
#check MeasureTheory.Integrable.continuous_fourier

#check ZLattice.dual
#check ZLattice.dual_def
#check ZLattice.dual_dual
#check ZLattice.covolume_dual
#check ZLattice.covolume_sq_eq_det_gram
#check ZLattice.IsIntegral.isUnimodular_iff_covolume_eq_one
#check ZLattice.IsEven
#check ZLattice.IsUnimodular
#check ZLattice.shell
#check ZLattice.finite_shell
#check ZLattice.representationNumber
#check SchwartzMap.tsum_eq_tsum_dual_fourier
#check ZLattice.summable_poisson_left
#check ZLattice.summable_poisson_right
#check ZLattice.ratModel
#check ZLattice.ratModelCarrierEquiv
#check ZLattice.isEven_ratModel_iff
#check ZLattice.isUnimodular_ratModel_iff
#check ZLattice.discriminant_ratModel
#check ZLattice.ratModelDualEquiv
#check ZLattice.shell_eq_image_vectorsOfNorm_ratModel
#check ZLattice.realModelRatModelIsometry
#check TauCeti.IntegralLattice.realModel
#check ZLattice.thetaSeries
#check ZLattice.IsEven.qExpansion_thetaSeries_coeff
#check ZLattice.thetaSeries_S_smul
#check ZLattice.thetaForm
#check ZLattice.coe_thetaForm
#check ZLattice.qExpansion_thetaForm_coeff
#check ZLattice.IsEven.thetaForm_eq_E₄
#check ZLattice.IsEven.representationNumber_two_of_finrank_eq_eight
#check ZLattice.IsEven.thetaSeries_eq_E₄_cube_add_mul_discriminant
#check ZLattice.IsEven.representationNumber_four_of_rootless
#check ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four
#check TauCeti.IntegralLattice.representationNumber_typeE₈RootLattice_two_mul
#check TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul
#check TauCeti.IntegralLattice.Isometry.representationNumber_eq
#check TauCeti.IntegralLattice.IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven
#check TauCeti.IntegralLattice.typeE₈RootLattice
#check TauCeti.IntegralLattice.typeE₈RootEquiv
#check TauCeti.IntegralLattice.kissingNumber_typeE₈RootLattice
#check TauCeti.IntegralLattice.kissingNumber
#check TauCeti.IntegralLattice.representationNumber
#check TauCeti.BinaryGolay.code
#check TauCeti.IsPermutationEquivalent
#check TauCeti.BinaryGolay.finrank_code
#check TauCeti.BinaryGolay.isSelfDual_code
#check TauCeti.BinaryGolay.isDoublyEven_code
#check TauCeti.BinaryCode.IsTypeII
#check TauCeti.BinaryGolay.isTypeII_code
#check TauCeti.BinaryGolay.eight_le_hammingNorm
#check TauCeti.BinaryGolay.weightEnumerator_code
#check TauCeti.leechLattice
#check TauCeti.isEven_leechLattice
#check TauCeti.isUnimodular_leechLattice
#check TauCeti.isPosDef_leechLattice
#check TauCeti.mem_leechLattice_carrier_iff_exists
#check TauCeti.minimum_leechLattice
#check TauCeti.vectorsOfNorm_two_leechLattice
#check TauCeti.kissingNumber_leechLattice
#check TauCeti.ncard_vectorsOfNorm_four_leechLattice
#check TauCeti.ncard_vectorsOfNorm_eight_leechLattice
#check TauCeti.ncard_normClassesModTwo_eight_leechLattice
#check TauCeti.IntegralLattice.normClassesModTwo
#check TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq
#check TauCeti.IntegralLattice.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le
#check TauCeti.IntegralLattice.ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo
#check TauCeti.IntegralLattice.quadraticForm
#check QuadraticForm.reduceModTwo
#check TauCeti.IntegralLattice.nondegenerate_polarBilin_reduceModTwo_quadraticForm
#check TauCeti.IntegralLattice.reduceModTwo_quadraticForm_of_mem_normClassesModTwo
#check TauCeti.finrank_zmod_quotSMulTop_two
#check QuadraticMap.card_subtype_apply_eq_zero_of_pos_of_finrank_eq
#check TauCeti.unitBallVolume
#check TauCeti.volume_ball_eq_unitBallVolume_mul
#check TauCeti.unitBallVolume_eight
#check TauCeti.unitBallVolume_twentyFour

#check SphereCeti.Pinned.SpherePacking
#check SphereCeti.Pinned.PeriodicSpherePacking
#check SphereCeti.Pinned.PeriodicSpherePacking.addAction
#check SphereCeti.Pinned.SpherePacking.balls
#check SphereCeti.Pinned.SpherePacking.finiteDensity
#check SphereCeti.Pinned.SpherePacking.density
#check SphereCeti.Pinned.SpherePackingConstant
#check SphereCeti.Pinned.PeriodicSpherePackingConstant
#check SphereCeti.Pinned.RadialSchwartzMap
#check SphereCeti.Pinned.E8Lattice
#check SphereCeti.Pinned.E8Packing
#check SphereCeti.Pinned.E8Packing_density

/-! ## Layer 1: packing semantics, scaling, and congruence -/

namespace SpherePacking

@[grind]
theorem separation_le_dist {d : ℕ} (P : SpherePacking d) {x y : V d}
    (hx : x ∈ P.centers) (hy : y ∈ P.centers) (hxy : x ≠ y) :
    P.separation ≤ dist x y := by
  exact P.centers_dist' x y hx hy hxy

/-- Every packing density lies below the global packing constant. -/
theorem density_le_constant {d : ℕ} (P : SpherePacking d) :
    P.density ≤ SpherePackingConstant d := by
  sorry

/-- Density observed in a ball centered at an arbitrary basepoint. -/
noncomputable def finiteDensityAt {d : ℕ} (P : SpherePacking d) (a : V d) (R : ℝ) : ℝ≥0∞ :=
  volume (P.balls ∩ ball a R) / volume (ball a R)

/-- Upper asymptotic density computed from balls centered at `a`. -/
noncomputable def densityAt {d : ℕ} (P : SpherePacking d) (a : V d) : ℝ≥0∞ :=
  limsup (P.finiteDensityAt a) atTop

/-- Changing the fixed basepoint does not change upper asymptotic density. -/
theorem densityAt_eq_density {d : ℕ} (P : SpherePacking d) (a : V d) :
    P.densityAt a = P.density := by
  sorry

/-- Transport a packing by a real affine isometry. -/
noncomputable def map {d : ℕ} (e : V d ≃ᵃⁱ[ℝ] V d) (P : SpherePacking d) :
    SpherePacking d := by
  sorry

@[simp]
theorem map_centers {d : ℕ} (e : V d ≃ᵃⁱ[ℝ] V d) (P : SpherePacking d) :
    (P.map e).centers = e '' P.centers := by
  sorry

@[simp]
theorem map_separation {d : ℕ} (e : V d ≃ᵃⁱ[ℝ] V d) (P : SpherePacking d) :
    (P.map e).separation = P.separation := by
  sorry

/-- Affine isometries preserve density; translations use `densityAt_eq_density`. -/
@[simp]
theorem map_density {d : ℕ} (e : V d ≃ᵃⁱ[ℝ] V d) (P : SpherePacking d) :
    (P.map e).density = P.density := by
  sorry

/-- Congruence is equality after transport by a real affine isometry. -/
def IsCongruent {d : ℕ} (P Q : SpherePacking d) : Prop :=
  ∃ e : V d ≃ᵃⁱ[ℝ] V d, P.map e = Q

/-- Similarity permits one positive scaling before congruence.  This is the scale-free uniqueness
notion appropriate to `SpherePackingConstant`. -/
def IsSimilar {d : ℕ} (P Q : SpherePacking d) : Prop :=
  ∃ (c : ℝ) (hc : 0 < c), IsCongruent (P.scale hc) Q

@[refl]
theorem isCongruent_refl {d : ℕ} (P : SpherePacking d) : P.IsCongruent P := by
  sorry

@[symm]
theorem IsCongruent.symm {d : ℕ} {P Q : SpherePacking d} (h : P.IsCongruent Q) :
    Q.IsCongruent P := by
  sorry

@[trans]
theorem IsCongruent.trans {d : ℕ} {P Q R : SpherePacking d}
    (hPQ : P.IsCongruent Q) (hQR : Q.IsCongruent R) : P.IsCongruent R := by
  sorry

@[refl]
theorem isSimilar_refl {d : ℕ} (P : SpherePacking d) : P.IsSimilar P := by
  sorry

@[symm]
theorem IsSimilar.symm {d : ℕ} {P Q : SpherePacking d} (h : P.IsSimilar Q) :
    Q.IsSimilar P := by
  sorry

@[trans]
theorem IsSimilar.trans {d : ℕ} {P Q R : SpherePacking d}
    (hPQ : P.IsSimilar Q) (hQR : Q.IsSimilar R) : P.IsSimilar R := by
  sorry

@[simp]
theorem congruent_density {d : ℕ} {P Q : SpherePacking d} (h : P.IsCongruent Q) :
    P.density = Q.density := by
  sorry

@[simp]
theorem similar_density {d : ℕ} {P Q : SpherePacking d} (h : P.IsSimilar Q) :
    P.density = Q.density := by
  sorry

/-- Positive density supplies a center for the rigidity argument. -/
theorem density_pos_imp_centers_nonempty {d : ℕ} {P : SpherePacking d}
    (h : 0 < P.density) : P.centers.Nonempty := by
  sorry

end SpherePacking

namespace PeriodicSpherePacking

/-- Periodic density lies below the periodic packing constant. -/
theorem density_le_constant {d : ℕ} (P : PeriodicSpherePacking d) :
    P.density ≤ PeriodicSpherePackingConstant d := by
  sorry

/-- Forgetting periodicity proves the easy inequality between the two constants. -/
theorem constant_le_general (d : ℕ) :
    PeriodicSpherePackingConstant d ≤ SpherePackingConstant d := by
  sorry

/-- Positive scaling preserves the density of a periodic sphere packing. -/
@[simp]
theorem scale_density {d : ℕ} (P : PeriodicSpherePacking d) {c : ℝ} (hc : 0 < c) :
    (P.scale hc).density = P.density := by
  sorry

end PeriodicSpherePacking

/-! ## Layer 2: real Euclidean lattices and TauCeti integral presentations -/

/-! The dual `ZLattice.dual`, the predicates `ZLattice.IsIntegral`, `ZLattice.IsEven`, and
`ZLattice.IsUnimodular`, the shells `ZLattice.shell`, and the representation numbers
`ZLattice.representationNumber` are TauCeti's, as is the rational model `ZLattice.ratModel` of an
integral real lattice with its invariant, dual, and shell comparisons.  This layer adds only
minimum-norm predicates and the comparison of explicit integral presentations with that rational
model: a presentation is a basis with its Gram matrix, and `IntegralPresentation.ratModelIsometry`
is the isometry its basis induces.  The real-side consequences are then TauCeti's comparisons
transported along that isometry. -/

namespace EuclideanLattice

/-- A lower bound on every nonzero squared norm. -/
def MinNormSqAtLeast {d : ℕ} (Λ : Submodule ℤ (V d)) (a : ℝ) : Prop :=
  ∀ x : Λ, x ≠ 0 → a ≤ ‖(x : V d)‖ ^ 2

/-- The lower bound is attained. -/
def HasMinNormSq {d : ℕ} (Λ : Submodule ℤ (V d)) (a : ℝ) : Prop :=
  MinNormSqAtLeast Λ a ∧ ∃ x : Λ, x ≠ 0 ∧ ‖(x : V d)‖ ^ 2 = a

@[grind]
theorem normSq_lower_bound {d : ℕ} {Λ : Submodule ℤ (V d)} {a : ℝ}
    (h : MinNormSqAtLeast Λ a) (x : Λ) (hx : x ≠ 0) :
    a ≤ ‖(x : V d)‖ ^ 2 := h x hx

/-- The integer span of a Euclidean point set. -/
def generatedSubmodule {d : ℕ} (S : Set (V d)) : Submodule ℤ (V d) :=
  Submodule.span ℤ S

/-- A concrete integral Gram presentation of a real Euclidean lattice.  The algebraic
integral-lattice object belongs to TauCeti; SphereCeti records the comparison with the existing
real `ZLattice`. -/
structure IntegralPresentation {d : ℕ} (Λ : Submodule ℤ (V d)) where
  basis : Basis (Fin d) ℤ Λ
  gram : Matrix (Fin d) (Fin d) ℤ
  gram_isSymm : gram.IsSymm
  gram_spec : ∀ i j,
    ((gram i j : ℤ) : ℝ) = ⟪((basis i : Λ) : V d), ((basis j : Λ) : V d)⟫_ℝ

/-- Constructor that derives Gram symmetry from the real inner-product specification. -/
noncomputable def IntegralPresentation.ofBasis {d : ℕ} {Λ : Submodule ℤ (V d)}
    (basis : Basis (Fin d) ℤ Λ) (gram : Matrix (Fin d) (Fin d) ℤ)
    (gram_spec : ∀ i j,
      ((gram i j : ℤ) : ℝ) = ⟪((basis i : Λ) : V d), ((basis j : Λ) : V d)⟫_ℝ) :
    IntegralPresentation Λ := by
  sorry

@[simp]
theorem IntegralPresentation.ofBasis_basis {d : ℕ} {Λ : Submodule ℤ (V d)}
    (basis : Basis (Fin d) ℤ Λ) (gram : Matrix (Fin d) (Fin d) ℤ)
    (gram_spec : ∀ i j,
      ((gram i j : ℤ) : ℝ) = ⟪((basis i : Λ) : V d), ((basis j : Λ) : V d)⟫_ℝ) :
    (IntegralPresentation.ofBasis basis gram gram_spec).basis = basis := by
  sorry

@[simp]
theorem IntegralPresentation.ofBasis_gram {d : ℕ} {Λ : Submodule ℤ (V d)}
    (basis : Basis (Fin d) ℤ Λ) (gram : Matrix (Fin d) (Fin d) ℤ)
    (gram_spec : ∀ i j,
      ((gram i j : ℤ) : ℝ) = ⟪((basis i : Λ) : V d), ((basis j : Λ) : V d)⟫_ℝ) :
    (IntegralPresentation.ofBasis basis gram gram_spec).gram = gram := by
  sorry

/-- The TauCeti rational integral lattice associated to an integral presentation. -/
noncomputable def IntegralPresentation.toIntegralLattice {d : ℕ}
    {Λ : Submodule ℤ (V d)} (P : IntegralPresentation Λ) :
    TauCeti.IntegralLattice (Fin d → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin d)) P.gram P.gram_isSymm

abbrev IntegralPresentation.IsEven {d : ℕ} {Λ : Submodule ℤ (V d)}
    (P : IntegralPresentation Λ) : Prop := P.toIntegralLattice.IsEven

abbrev IntegralPresentation.IsUnimodular {d : ℕ} {Λ : Submodule ℤ (V d)}
    (P : IntegralPresentation Λ) : Prop := P.toIntegralLattice.IsUnimodular

abbrev IntegralPresentation.IsPosDef {d : ℕ} {Λ : Submodule ℤ (V d)}
    (P : IntegralPresentation Λ) : Prop := P.toIntegralLattice.IsPosDef

/-- A presentation of a full Euclidean lattice is automatically positive definite. -/
theorem IntegralPresentation.isPosDef {d : ℕ} {Λ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (P : IntegralPresentation Λ) :
    P.IsPosDef := by
  sorry

/-- A presented lattice is integral in TauCeti's real sense: the inner products of the basis
vectors are the integer Gram entries. -/
theorem IntegralPresentation.isIntegral_real {d : ℕ} {Λ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (P : IntegralPresentation Λ) :
    ZLattice.IsIntegral Λ := by
  sorry

/-- The isometry from the Gram-coordinate lattice to TauCeti's rational model of the real lattice
induced by the presentation basis: it sends the `i`-th coordinate vector to `1 ⊗ P.basis i`
(`ratModelIsometry_single`).  The Gram equation `gram_spec` is what makes it an isometry; TauCeti's
comparisons for `ZLattice.ratModel` then transport along it. -/
noncomputable def IntegralPresentation.ratModelIsometry {d : ℕ} {Λ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (P : IntegralPresentation Λ) :
    TauCeti.IntegralLattice.Isometry P.toIntegralLattice (ZLattice.ratModel P.isIntegral_real) := by
  sorry

@[simp]
theorem IntegralPresentation.ratModelIsometry_single {d : ℕ} {Λ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (P : IntegralPresentation Λ) (i : Fin d) :
    P.ratModelIsometry (Pi.single i 1) = (1 : ℚ) ⊗ₜ[ℤ] P.basis i := by
  sorry

/-- Check that `simp` evaluates the bridge on coordinate vectors, including inside a sum. -/
example {d : ℕ} {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) (i j : Fin d) :
    P.ratModelIsometry (Pi.single i 1) + P.ratModelIsometry (Pi.single j 1) =
      (1 : ℚ) ⊗ₜ[ℤ] P.basis i + (1 : ℚ) ⊗ₜ[ℤ] P.basis j := by
  simp

/-- An even integral presentation makes the real lattice even in TauCeti's real sense:
`ZLattice.isEven_ratModel_iff` transported along `ratModelIsometry`. -/
theorem IntegralPresentation.isEven_real {d : ℕ} {Λ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) (heven : P.IsEven) :
    ZLattice.IsEven Λ :=
  (ZLattice.isEven_ratModel_iff P.isIntegral_real).mp (P.ratModelIsometry.isEven_iff.mp heven)

/-- A unimodular integral presentation makes the real lattice unimodular in TauCeti's real
sense: `ZLattice.isUnimodular_ratModel_iff` transported along `ratModelIsometry`. -/
theorem IntegralPresentation.isUnimodular_real {d : ℕ} {Λ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) (hunimodular : P.IsUnimodular) :
    ZLattice.IsUnimodular Λ :=
  (ZLattice.isUnimodular_ratModel_iff P.isIntegral_real).mp
    (P.ratModelIsometry.isUnimodular_iff.mp hunimodular)

/-- Cohn–Elkies Lemma 8.2 for an arbitrary point set.  A full-dimensional set containing zero whose
pairwise squared distances are even integers generates a discrete full-rank even integral lattice.
The conclusion is expressed through the real/TauCeti presentation bridge used throughout this
roadmap. -/
theorem generatedSubmodule_evenIntegral_full {d : ℕ}
    (S : Set (V d)) (hzero : 0 ∈ S)
    (hspan : Submodule.span ℝ S = ⊤)
    (heven : ∀ x ∈ S, ∀ y ∈ S, ∃ n : ℤ, ‖x - y‖ ^ 2 = 2 * n) :
    ∃ (_ : DiscreteTopology (generatedSubmodule S))
      (_ : IsZLattice ℝ (generatedSubmodule S))
      (G : IntegralPresentation (generatedSubmodule S)),
      G.IsEven := by
  sorry

/-- The real carrier and TauCeti's Gram-coordinate carrier are integrally equivalent: TauCeti's
`ZLattice.ratModelCarrierEquiv` followed by the carrier equivalence of
`ratModelIsometry.symm`. -/
noncomputable def IntegralPresentation.carrierEquiv {d : ℕ}
    {Λ : Submodule ℤ (V d)} (P : IntegralPresentation Λ) :
    Λ ≃ₗ[ℤ] P.toIntegralLattice.carrier := by
  sorry

/-- The real dual and TauCeti's rational dual carrier have the same integral coordinates:
TauCeti's `ZLattice.ratModelDualEquiv` transported along `ratModelIsometry`. -/
noncomputable def IntegralPresentation.dualCarrierEquiv {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) :
    ZLattice.dual Λ ≃ₗ[ℤ] P.toIntegralLattice.dualCarrier := by
  sorry

/-- Explicit membership comparison through the rational dual-carrier coordinates. -/
theorem IntegralPresentation.mem_dual_iff_exists_dualCarrier_coordinates {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) (x : V d) :
    x ∈ ZLattice.dual Λ ↔
      ∃ q : P.toIntegralLattice.dualCarrier,
        x = ∑ i : Fin d, ((q : Fin d → ℚ) i : ℝ) • ((P.basis i : Λ) : V d) := by
  sorry

/-- The determinant/covolume bridge used to move between TauCeti's Gram discriminant and Mathlib's
real Haar covolume: TauCeti's `ZLattice.discriminant_ratModel` and
`ZLattice.covolume_sq_eq_det_gram`, with the discriminant transported along `ratModelIsometry`. -/
theorem IntegralPresentation.covolume_sq_eq_discriminant {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) :
    ZLattice.covolume Λ ^ 2 = P.toIntegralLattice.discriminant := by
  sorry

/-- Unimodularity agrees exactly with real covolume one. -/
theorem IntegralPresentation.isUnimodular_iff_covolume_eq_one {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) :
    P.IsUnimodular ↔ ZLattice.covolume Λ = 1 := by
  sorry

/-- A unimodular presentation identifies the real dual lattice with the original carrier. -/
theorem IntegralPresentation.dual_eq_self_of_isUnimodular {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) (h : P.IsUnimodular) :
    ZLattice.dual Λ = Λ := by
  sorry

/-- Rootlessness in the even-lattice normalization means absence of squared norm `2`. -/
def IsRootless {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) : Prop := L.vectorsOfNorm 2 = ∅

/-- Presentation coordinates identify each real shell `ZLattice.shell Λ n` with the corresponding
TauCeti shell: TauCeti's `ZLattice.shell_eq_image_vectorsOfNorm_ratModel` transported along
`ratModelIsometry`. -/
noncomputable def IntegralPresentation.shellEquiv {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) (n : ℕ) :
    ↑(ZLattice.shell Λ n) ≃ ↑(P.toIntegralLattice.vectorsOfNorm n) := by
  sorry

/-- The algebraic root condition is exactly emptiness of the real norm-two shell. -/
theorem IntegralPresentation.isRootless_iff_shell_two_eq_empty {d : ℕ}
    {Λ : Submodule ℤ (V d)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : IntegralPresentation Λ) :
    IsRootless P.toIntegralLattice ↔ ZLattice.shell Λ 2 = ∅ := by
  sorry

/-- Extend an algebraic classification isometry to the ambient real Euclidean space.  TauCeti's
`ZLattice.realModelRatModelIsometry` identifies `V d` with the real model of each rational model;
TauCeti supplies no rational-to-real extension of an isometry, so this adapter remains local. -/
noncomputable def IntegralPresentation.realIsometryOfIsometry {d : ℕ}
    {Λ Μ : Submodule ℤ (V d)} (P : IntegralPresentation Λ)
    (Q : IntegralPresentation Μ)
    (e : TauCeti.IntegralLattice.Isometry P.toIntegralLattice Q.toIntegralLattice) :
    V d ≃ₗᵢ[ℝ] V d := by
  sorry

@[simp]
theorem IntegralPresentation.realIsometry_maps_carrier {d : ℕ}
    {Λ Μ : Submodule ℤ (V d)} (P : IntegralPresentation Λ)
    (Q : IntegralPresentation Μ)
    (e : TauCeti.IntegralLattice.Isometry P.toIntegralLattice Q.toIntegralLattice) :
    realIsometryOfIsometry P Q e '' (Λ : Set (V d)) = (Μ : Set (V d)) := by
  sorry

/-- The real isometry extends the given rational isometry: on each basis vector of `P` it agrees
with `e` read in `Q`'s coordinates.  The basis spans `V d` over `ℝ`, so this determines the real
linear map.  `realIsometry_maps_carrier` is strictly weaker: already for `ℤ ⊂ ℝ` the identity and
negation have the same image. -/
theorem IntegralPresentation.realIsometryOfIsometry_basis {d : ℕ}
    {Λ Μ : Submodule ℤ (V d)} (P : IntegralPresentation Λ)
    (Q : IntegralPresentation Μ)
    (e : TauCeti.IntegralLattice.Isometry P.toIntegralLattice Q.toIntegralLattice) (i : Fin d) :
    realIsometryOfIsometry P Q e ((P.basis i : Λ) : V d) =
      ∑ j : Fin d, ((e (Pi.single i 1) j : ℚ) : ℝ) • ((Q.basis j : Μ) : V d) := by
  sorry

/-- Add translations to the real linear extension supplied by a classification isometry. -/
noncomputable def IntegralPresentation.affineIsometryOfIsometry {d : ℕ}
    {Λ Μ : Submodule ℤ (V d)} (P : IntegralPresentation Λ)
    (Q : IntegralPresentation Μ)
    (e : TauCeti.IntegralLattice.Isometry P.toIntegralLattice Q.toIntegralLattice)
    (v w : V d) : V d ≃ᵃⁱ[ℝ] V d := by
  sorry

@[simp]
theorem IntegralPresentation.affineIsometry_maps_coset {d : ℕ}
    {Λ Μ : Submodule ℤ (V d)} (P : IntegralPresentation Λ)
    (Q : IntegralPresentation Μ)
    (e : TauCeti.IntegralLattice.Isometry P.toIntegralLattice Q.toIntegralLattice)
    (v w : V d) :
    affineIsometryOfIsometry P Q e v w '' (v +ᵥ (Λ : Set (V d))) =
      w +ᵥ (Μ : Set (V d)) := by
  sorry

end EuclideanLattice

/-! ## Layer 3: canonical lattice packings and finite periodic patterns -/

/-! ### Counting centers against covered volume

The bridge common to the density formulas (PR D4) and the unrestricted Cohn–Elkies bound (PR F3).
For a packing with center separation `r`, the balls have radius `ρ = r / 2`; write
`v_ρ = vol B(0, ρ)` and `N(T) = #(centers ∩ closedBall 0 T)`.  The open balls are pairwise
disjoint, so `v_ρ N(T - ρ) ≤ vol (balls ∩ B(0, T)) ≤ v_ρ N(T + ρ)`.  Dividing by the volume of
`B(0, T)` and using the fixed-shift limit `MeasureTheory.Measure.tendsto_addHaar_closedBall_add_div`
turns a center count per unit volume into a density.  The radius `ρ` is half the separation, never
the separation itself. -/

namespace SpherePacking

/-- Lower half of the count-to-volume squeeze: the disjoint packing balls about the centers in
`closedBall 0 (T - ρ)`, with `ρ = P.separation / 2`, lie in `ball 0 T`.  For `T < ρ` the count is
zero, so no hypothesis on `T` is needed. -/
theorem encard_mul_volume_ball_le_volume_balls_inter_ball {d : ℕ} (P : SpherePacking d)
    (T : ℝ) :
    ((P.centers ∩ closedBall (0 : V d) (T - P.separation / 2)).encard : ℝ≥0∞) *
        volume (ball (0 : V d) (P.separation / 2)) ≤
      volume (P.balls ∩ ball (0 : V d) T) := by
  sorry

/-- Upper half of the count-to-volume squeeze: a point of `P.balls ∩ ball 0 T` lies in the ball of
radius `ρ = P.separation / 2` about a center in `closedBall 0 (T + ρ)`. -/
theorem volume_balls_inter_ball_le_encard_mul_volume_ball {d : ℕ} (P : SpherePacking d)
    (T : ℝ) :
    volume (P.balls ∩ ball (0 : V d) T) ≤
      ((P.centers ∩ closedBall (0 : V d) (T + P.separation / 2)).encard : ℝ≥0∞) *
        volume (ball (0 : V d) (P.separation / 2)) := by
  sorry

/-- Upper density from a center count: if the centers number at most `κ` per unit volume in
large balls, in the sense of the limit superior, the density is at most `κ` times the volume of a
packing ball.  From the upper half of the squeeze and the fixed-shift limit.  With the center-count
bound for separated sets, `SphereCeti.CohnElkies.limsup_encard_inter_closedBall_div_volume_le`,
this gives `CohnElkies.density_le_of_re`. -/
theorem density_le_of_limsup_encard_div_volume_le {d : ℕ} (P : SpherePacking d) {κ : ℝ≥0∞}
    (h : limsup (fun T : ℝ => ((P.centers ∩ closedBall (0 : V d) T).encard : ℝ≥0∞) /
      volume (closedBall (0 : V d) T)) atTop ≤ κ) :
    P.density ≤ κ * volume (ball (0 : V d) (P.separation / 2)) := by
  sorry

/-- Exact density from a center-count limit, from both halves of the squeeze.  With the lattice
and coset counts `ZLattice.tendsto_ncard_closedBall_inter_div_volume` and
`ZLattice.tendsto_ncard_closedBall_inter_iUnion_vadd_div_volume` of the library, this gives
`PeriodicSpherePacking.ofZLattice_density` and
`PeriodicSpherePacking.density_eq_numOrbits_mul_ballVolume_div_covolume`. -/
theorem density_eq_of_tendsto_encard_div_volume {d : ℕ} (P : SpherePacking d) {κ : ℝ≥0∞}
    (h : Tendsto (fun T : ℝ => ((P.centers ∩ closedBall (0 : V d) T).encard : ℝ≥0∞) /
      volume (closedBall (0 : V d) T)) atTop (𝓝 κ)) :
    P.density = κ * volume (ball (0 : V d) (P.separation / 2)) := by
  sorry

end SpherePacking

namespace PeriodicSpherePacking

/-- The canonical packing whose centers are a full Euclidean lattice. -/
noncomputable def ofZLattice {d : ℕ} (Λ : Submodule ℤ (V d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V d)‖) :
    PeriodicSpherePacking d := by
  sorry

@[simp]
theorem ofZLattice_centers {d : ℕ} (Λ : Submodule ℤ (V d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V d)‖) :
    (ofZLattice Λ r hr hsep).centers = Λ := by
  sorry

@[simp]
theorem ofZLattice_lattice {d : ℕ} (Λ : Submodule ℤ (V d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V d)‖) :
    (ofZLattice Λ r hr hsep).lattice = Λ := by
  sorry

@[simp]
theorem ofZLattice_separation {d : ℕ} (Λ : Submodule ℤ (V d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V d)‖) :
    (ofZLattice Λ r hr hsep).separation = r := by
  sorry

/-- Basis-free density formula for the one-orbit lattice packing. -/
theorem ofZLattice_density {d : ℕ} (hd : 0 < d)
    (Λ : Submodule ℤ (V d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V d)‖) :
    (ofZLattice Λ r hr hsep).density =
      volume (ball (0 : V d) (r / 2)) / ENNReal.ofReal (ZLattice.covolume Λ) := by
  sorry

/-- Canonical quotient of centers by the period-lattice action. -/
abbrev Orbit {d : ℕ} (P : PeriodicSpherePacking d) := Quotient P.addAction.orbitRel

/-- The canonical orbit quotient is finite. -/
noncomputable instance orbitFinite {d : ℕ} (P : PeriodicSpherePacking d) :
    Finite P.Orbit := by
  sorry

noncomputable instance orbitFintype {d : ℕ} (P : PeriodicSpherePacking d) :
    Fintype P.Orbit := Fintype.ofFinite P.Orbit

/-- The canonical number of center orbits. -/
noncomputable def numOrbits {d : ℕ} (P : PeriodicSpherePacking d) : ℕ :=
  Fintype.card P.Orbit

/-- Canonical number of center orbits per unit covolume. -/
@[expose] noncomputable def centerIntensity {d : ℕ} (P : PeriodicSpherePacking d) : ℝ :=
  (P.numOrbits : ℝ) / ZLattice.covolume P.lattice

/-- A chosen orbit representative, through `Quotient.out`; the quotient `P.Orbit` is the
canonical object.  Phases and structure
factors at dual frequencies are independent of the choice; production's basis-relative
fundamental-domain representatives realize the same quotient through
`addActionOrbitRelEquiv'`. -/
noncomputable def orbitRep {d : ℕ} (P : PeriodicSpherePacking d) (q : P.Orbit) : V d :=
  ((Quotient.out q : P.centers) : V d)

theorem orbitRep_mem_centers {d : ℕ} (P : PeriodicSpherePacking d) (q : P.Orbit) :
    P.orbitRep q ∈ P.centers :=
  (Quotient.out q).2

/-- Every center differs from its orbit's representative by a period. -/
theorem exists_lattice_vadd_orbitRep {d : ℕ} (P : PeriodicSpherePacking d) (x : P.centers) :
    ∃ z : P.lattice, (x : V d) = (z : V d) + P.orbitRep (Quotient.mk _ x) := by
  sorry

/-- Distinct orbits have representatives in distinct lattice cosets. -/
theorem orbitRep_sub_mem_lattice_iff {d : ℕ} (P : PeriodicSpherePacking d) (q q' : P.Orbit) :
    P.orbitRep q - P.orbitRep q' ∈ P.lattice ↔ q = q' := by
  sorry

/-- Basis-free periodic density formula with a finite orbit count. -/
theorem density_eq_numOrbits_mul_ballVolume_div_covolume {d : ℕ} (hd : 0 < d)
    (P : PeriodicSpherePacking d) :
    P.density = P.numOrbits * volume (ball (0 : V d) (P.separation / 2)) /
      ENNReal.ofReal (ZLattice.covolume P.lattice) := by
  sorry

/-- The centered coordinate box of radius `R`. -/
def centeredBox (d : ℕ) (R : ℝ) : Set (V d) :=
  {x | ∀ i, |x i| ≤ R}

/-- Coordinate box of radius `R` centered at `a`. -/
def centeredBoxAt {d : ℕ} (a : V d) (R : ℝ) : Set (V d) :=
  a +ᵥ centeredBox d R

/-- Centers of a packing lying in a translated box.  Separation makes this set finite. -/
noncomputable def finitePatternInBoxAt {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) :
    Finset P.centers := by
  sorry

@[simp]
theorem mem_finitePatternInBoxAt {d : ℕ} (P : SpherePacking d) (a : V d) (R : ℝ)
    (x : P.centers) :
    x ∈ finitePatternInBoxAt P a R ↔ (x : V d) ∈ centeredBoxAt a R := by
  sorry

/-- The origin-centered specialization retained for production compatibility. -/
noncomputable def finitePatternInBox {d : ℕ} (P : SpherePacking d) (R : ℝ) :
    Finset P.centers :=
  finitePatternInBoxAt P 0 R

@[simp]
theorem mem_finitePatternInBox {d : ℕ} (P : SpherePacking d) (R : ℝ)
    (x : P.centers) :
    x ∈ finitePatternInBox P R ↔ (x : V d) ∈ centeredBox d R := by
  simp [finitePatternInBox, centeredBoxAt, mem_finitePatternInBoxAt]

/-- Periodically repeat a translated finite box patch, leaving a guard band of one separation
between neighboring boxes. -/
noncomputable def periodicizeCentersAt {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) : Set (V d) :=
  {x | ∃ z : Fin d → ℤ, ∃ s ∈ finitePatternInBoxAt P a R,
    x = (s : V d) + fun i => (2 * (R + P.separation)) * (z i : ℝ)}

/-- Origin-centered periodicized centers retained for production compatibility. -/
noncomputable def periodicizeCenters {d : ℕ} (P : SpherePacking d) (R : ℝ) : Set (V d) :=
  periodicizeCentersAt P 0 R

/-- The periodic packing obtained from a guarded translated box patch. -/
noncomputable def ofFinitePatternInBoxAt {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) (hR : 0 < R) : PeriodicSpherePacking d := by
  sorry

@[simp]
theorem ofFinitePatternInBoxAt_centers {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) (hR : 0 < R) :
    (ofFinitePatternInBoxAt P a R hR).centers = periodicizeCentersAt P a R := by
  sorry

@[simp]
theorem ofFinitePatternInBoxAt_separation {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) (hR : 0 < R) :
    (ofFinitePatternInBoxAt P a R hR).separation = P.separation := by
  sorry

/-- Origin-centered periodicization retained as a transparent specialization. -/
noncomputable def ofFinitePatternInBox {d : ℕ} (P : SpherePacking d)
    (R : ℝ) (hR : 0 < R) : PeriodicSpherePacking d :=
  ofFinitePatternInBoxAt P 0 R hR

@[simp]
theorem ofFinitePatternInBox_centers {d : ℕ} (P : SpherePacking d)
    (R : ℝ) (hR : 0 < R) :
    (ofFinitePatternInBox P R hR).centers = periodicizeCenters P R := by
  simp [ofFinitePatternInBox, periodicizeCenters]

@[simp]
theorem ofFinitePatternInBox_separation {d : ℕ} (P : SpherePacking d)
    (R : ℝ) (hR : 0 < R) :
    (ofFinitePatternInBox P R hR).separation = P.separation := by
  simp [ofFinitePatternInBox]

/-- Guarded repetition preserves the packing inequality across distinct box translates. -/
theorem periodicizeAt_isPacking {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) (hR : 0 < R) :
    Pairwise (P.separation ≤ dist · · :
      (ofFinitePatternInBoxAt P a R hR).centers →
        (ofFinitePatternInBoxAt P a R hR).centers → Prop) := by
  sorry

/-- Exact density of a guarded translated periodicization. -/
theorem density_periodicizeAt {d : ℕ} (hd : 0 < d) (P : SpherePacking d)
    (a : V d) (R : ℝ) (hR : 0 < R) :
    (ofFinitePatternInBoxAt P a R hR).density =
      (finitePatternInBoxAt P a R).card *
        volume (ball (0 : V d) (P.separation / 2)) /
          ENNReal.ofReal ((2 * (R + P.separation)) ^ d) := by
  sorry

/-- Packing-volume density represented by the centers in a translated box before guard loss. -/
noncomputable def boxPackingDensity {d : ℕ} (P : SpherePacking d)
    (a : V d) (R : ℝ) : ℝ≥0∞ :=
  (finitePatternInBoxAt P a R).card *
    volume (ball (0 : V d) (P.separation / 2)) /
      ENNReal.ofReal ((2 * R) ^ d)

/-- The coordinate-box boundary layer of thickness `t`. -/
def boxBoundaryLayer (d : ℕ) (R t : ℝ) : Set (V d) :=
  centeredBox d (R + t) \ centeredBox d (R - t)

/-- A fixed-width boundary layer is negligible compared with the box volume. -/
theorem boundaryLayer_volume_div_volume_tendsto_zero {d : ℕ} (hd : 0 < d)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => volume (boxBoundaryLayer d R t) / volume (centeredBox d R))
      atTop (𝓝 0) := by
  sorry

/-- Fubini/Følner bridge from ball-limsup density to translated coordinate boxes.  The favorable
translation and the finite-density radius may depend on the scale, and the box half-width can be
required to exceed any prescribed lower bound. -/
theorem exists_translatedBox_normalizedCount_ge_finiteDensity_sub {d : ℕ} (hd : 0 < d)
    (P : SpherePacking d) (ε : ℝ≥0∞) (hε : 0 < ε) (R₀ : ℝ) :
    ∃ T : ℝ, ∃ a : V d, ∃ R : ℝ,
      max R₀ 0 < R ∧ R < T ∧
      P.density ≤ P.finiteDensity T + ε ∧
      P.finiteDensity T ≤ boxPackingDensity P a R + ε := by
  sorry

/-- Consequently, arbitrarily large translated boxes approximate the ball-limsup density. -/
theorem exists_translatedBox_density_ge_density_sub {d : ℕ} (hd : 0 < d)
    (P : SpherePacking d) (ε : ℝ≥0∞) (hε : 0 < ε) (R₀ : ℝ) :
    ∃ a : V d, ∃ R : ℝ,
      max R₀ 0 < R ∧ P.density ≤ boxPackingDensity P a R + ε := by
  sorry

/-- Every packing density is approximated from below by guarded periodicization of a translated
box supplied by the averaging theorem. -/
theorem exists_periodic_density_ge_density_sub {d : ℕ} (hd : 0 < d)
    (P : SpherePacking d) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ Q : PeriodicSpherePacking d, P.density ≤ Q.density + ε := by
  sorry

/-- Periodic approximation: periodic and unrestricted packing constants agree. -/
theorem constant_eq_general (d : ℕ) :
    PeriodicSpherePackingConstant d = SpherePackingConstant d := by
  sorry

end PeriodicSpherePacking

/-! ## Layer 4: Poisson summation and the Cohn–Elkies certificate -/

/-! Poisson summation is TauCeti's `SchwartzMap.tsum_eq_tsum_dual_fourier`, over the dual
`ZLattice.dual`, which carries its own discreteness and full-rank instances; TauCeti also proves
`ZLattice.dual_dual` and `ZLattice.covolume_dual`, and the summability of both sides,
`ZLattice.summable_poisson_left` and `ZLattice.summable_poisson_right`.  SphereCeti keeps the
Poisson identity over center orbits and the theory of Cohn–Elkies certificates. -/

namespace Poisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Check of the imported Poisson summation: the positive phase `exp (2πi⟪v, m⟫)` and the inverse
covolume factor in Mathlib's Fourier normalization. -/
example (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (f : 𝓢(E, ℂ)) (v : E) :
    ∑' ℓ : L, f (v + (ℓ : E)) =
      ((ZLattice.covolume L : ℂ)⁻¹) *
        ∑' m : ZLattice.dual L, 𝓕 (fun x : E => f x) (m : E) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪v, (m : E)⟫_ℝ) :=
  SchwartzMap.tsum_eq_tsum_dual_fourier f L v

/-- Check that TauCeti's dual is the inner-product dual submodule. -/
example (L : Submodule ℤ E) :
    ZLattice.dual L = LinearMap.BilinForm.dualSubmodule (innerₗ E) L :=
  ZLattice.dual_def L

/-- Check of the imported lattice-side summability of a translated Schwartz function. -/
example (L : Submodule ℤ E) [DiscreteTopology L] (f : 𝓢(E, ℂ)) (v : E) :
    Summable fun ℓ : L => f (v + (ℓ : E)) :=
  ZLattice.summable_poisson_left L f v

/-- Check of the imported dual-side summability, with the phase of Poisson summation. -/
example (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (f : 𝓢(E, ℂ)) (v : E) :
    Summable fun m : ZLattice.dual L => 𝓕 (fun x : E => f x) (m : E) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪v, (m : E)⟫_ℝ) :=
  ZLattice.summable_poisson_right L f v

/-- Unit-Gaussian check of the Fourier and covolume normalizations, a consequence of TauCeti's
Poisson summation. -/
theorem gaussian_one {d : ℕ} (Λ : Submodule ℤ (V d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∑' x : Λ, Real.exp (-Real.pi * ‖(x : V d)‖ ^ 2) =
      (ZLattice.covolume Λ)⁻¹ * ∑' y : ZLattice.dual Λ,
        Real.exp (-Real.pi * ‖(y : V d)‖ ^ 2) := by
  sorry

end Poisson

namespace CohnElkies

/-- A general, not necessarily radial, Schwartz certificate. -/
structure Certificate (d : ℕ) (r : ℝ) where
  radius_pos : 0 < r
  f : 𝓢(V d, ℂ)
  real_f : ∀ x, (f x).im = 0
  real_fourier : ∀ x, (𝓕 f x).im = 0
  nonpos_of_radius_le_norm : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0
  fourier_nonneg : ∀ x, 0 ≤ (𝓕 f x).re
  fourier_zero_pos : 0 < (𝓕 f 0).re

/-- The density bound supplied by the certificate. -/
def Certificate.bound {d : ℕ} {r : ℝ} (C : Certificate d r) : ℝ≥0∞ :=
  ENNReal.ofReal ((C.f 0).re / (𝓕 C.f 0).re) * volume (ball (0 : V d) (r / 2))

/-- The common normalization used by the magic functions. -/
def Certificate.IsNormalized {d : ℕ} {r : ℝ} (C : Certificate d r) : Prop :=
  C.f 0 = 1 ∧ 𝓕 C.f 0 = 1

/-- A radial Schwartz function with the certificate properties gives a certificate, so the generic
theorem needs no radiality hypothesis. -/
noncomputable def Certificate.ofRadial {d : ℕ} {r : ℝ}
    (hr : 0 < r) (f : RadialSchwartzMap ℂ (V d) ℂ)
    (hreal : ∀ x, (f x).im = 0)
    (hrealFourier : ∀ x, (𝓕 (f : 𝓢(V d, ℂ)) x).im = 0)
    (hnonpos : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0)
    (hfourierNonneg : ∀ x, 0 ≤ (𝓕 (f : 𝓢(V d, ℂ)) x).re)
    (hfourierZeroPos : 0 < (𝓕 (f : 𝓢(V d, ℂ)) 0).re) :
    Certificate d r where
  radius_pos := hr
  f := f
  real_f := hreal
  real_fourier := hrealFourier
  nonpos_of_radius_le_norm := hnonpos
  fourier_nonneg := hfourierNonneg
  fourier_zero_pos := hfourierZeroPos

@[simp]
theorem Certificate.ofRadial_f {d : ℕ} {r : ℝ}
    (hr : 0 < r) (f : RadialSchwartzMap ℂ (V d) ℂ)
    (hreal : ∀ x, (f x).im = 0)
    (hrealFourier : ∀ x, (𝓕 (f : 𝓢(V d, ℂ)) x).im = 0)
    (hnonpos : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0)
    (hfourierNonneg : ∀ x, 0 ≤ (𝓕 (f : 𝓢(V d, ℂ)) x).re)
    (hfourierZeroPos : 0 < (𝓕 (f : 𝓢(V d, ℂ)) 0).re) :
    (Certificate.ofRadial hr f hreal hrealFourier hnonpos hfourierNonneg
      hfourierZeroPos).f = (f : 𝓢(V d, ℂ)) := by
  simp [Certificate.ofRadial]

/-- Fourier inversion and nonnegativity make the direct value at zero strictly positive. -/
theorem Certificate.f_zero_pos {d : ℕ} {r : ℝ} (C : Certificate d r) :
    0 < (C.f 0).re := by
  sorry

/-- Every certificate supplies a strictly positive density bound. -/
theorem Certificate.bound_pos {d : ℕ} {r : ℝ} (C : Certificate d r) :
    0 < C.bound := by
  sorry

/-- The unrestricted Cohn–Elkies upper bound. -/
theorem bound {d : ℕ} {r : ℝ} (hd : 0 < d) (C : Certificate d r) :
    SpherePackingConstant d ≤ C.bound := by
  sorry

/-- The Cohn–Elkies bound for the density of one packing, from real parts alone: a Schwartz
function with `Re f ≤ 0` at norm at least the separation, `Re 𝓕 f ≥ 0`, and `Re 𝓕 f(0) > 0` bounds
the density by `Re f(0) / Re 𝓕 f(0)` times the volume of a packing ball.  Neither reality,
radiality, nor periodic approximation is assumed: this is the center-count bound
`SphereCeti.CohnElkies.limsup_encard_inter_closedBall_div_volume_le` composed with
`SpherePacking.density_le_of_limsup_encard_div_volume_le`.  `bound` follows by scaling each
packing to separation `r`. -/
theorem density_le_of_re {d : ℕ} (P : SpherePacking d) (f : 𝓢(V d, ℂ))
    (hf : ∀ x, P.separation ≤ ‖x‖ → (f x).re ≤ 0)
    (hfourier : ∀ x, 0 ≤ (𝓕 f x).re) (hpos : 0 < (𝓕 f 0).re) :
    P.density ≤ ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) *
      volume (ball (0 : V d) (P.separation / 2)) := by
  sorry

/-- First optimality milestone, the weaker entry point beside `bound`: a Schwartz function with the
weak real-part signs and equal positive real parts at zero bounds the packing constant by the
volume of a ball of radius `r / 2`.  Reality of `f` and `𝓕 f` is not assumed, and no
`Certificate` is built.  Positivity at zero follows from positivity of `Re 𝓕 f` at any one point
by Fourier inversion (`SchwartzMap.re_apply_zero_pos_of_fourier_nonneg`), and for the magic
functions the equality at zero is `apply_zero_eq_fourier_apply_zero_of_minusPart`.  Proof: scale
each packing to separation `r` and apply `density_le_of_re`. -/
theorem constant_le_volume_ball_of_re_eq {d : ℕ} {r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (f : 𝓢(V d, ℂ)) (hf : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0)
    (hfourier : ∀ x, 0 ≤ (𝓕 f x).re) (hzero : (f 0).re = (𝓕 f 0).re)
    (hpos : 0 < (𝓕 f 0).re) :
    SpherePackingConstant d ≤ volume (ball (0 : V d) (r / 2)) := by
  sorry

/-- Poisson normalization through the `-1` part.  Write `f = A - B` and `𝓕 f = A + B` with
`𝓕 B = -B`, and suppose that `B` vanishes at the nonzero vectors of a unimodular lattice `Λ`.  Since
`ZLattice.dual Λ = Λ`, `𝓕 B = -B` vanishes at the nonzero dual vectors too, and the library's
`SchwartzMap.fourier_apply_zero_eq_covolume_mul` applied to `B`, with covolume one, gives
`-B(0) = B(0)`.  Hence `f(0) = 𝓕 f(0)` without evaluating `A`.  Not a simp lemma. -/
theorem apply_zero_eq_fourier_apply_zero_of_minusPart {d : ℕ} (Λ : Submodule ℤ (V d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hΛ : ZLattice.IsUnimodular Λ)
    {f A B : 𝓢(V d, ℂ)} (hf : f = A - B) (hfourier : 𝓕 f = A + B) (hB : 𝓕 B = -B)
    (hBzero : ∀ x : Λ, x ≠ 0 → B x = 0) :
    f 0 = 𝓕 f 0 := by
  sorry

/-- Sharpness for a one-orbit lattice packing. -/
def Certificate.IsSharpForLattice {d : ℕ} {r : ℝ}
    (C : Certificate d r) (Λ : Submodule ℤ (V d)) : Prop :=
  (∀ x : Λ, x ≠ 0 → C.f (x : V d) = 0) ∧
  (∀ y : ZLattice.dual Λ, y ≠ 0 → 𝓕 C.f (y : V d) = 0)

/-- The finite complex Fourier amplitude of the chosen orbit representatives. -/
noncomputable def structureAmplitude {d : ℕ} (P : PeriodicSpherePacking d) (y : V d) : ℂ :=
  ∑ q : P.Orbit, Complex.exp (2 * Real.pi * Complex.I * ⟪y, P.orbitRep q⟫_ℝ)

/-- Changing an orbit representative by a period does not change its phase at a dual frequency. -/
theorem phase_eq_of_sub_mem_lattice {d : ℕ} {P : PeriodicSpherePacking d}
    (y : ZLattice.dual P.lattice) (s t : P.centers)
    (hst : (s : V d) - (t : V d) ∈ P.lattice) :
    Complex.exp (2 * Real.pi * Complex.I * ⟪(y : V d), (s : V d)⟫_ℝ) =
      Complex.exp (2 * Real.pi * Complex.I * ⟪(y : V d), (t : V d)⟫_ℝ) := by
  sorry

/-- The nonnegative real structure factor is the squared norm of the amplitude. -/
@[expose] noncomputable def structureFactor {d : ℕ} (P : PeriodicSpherePacking d)
    (y : V d) : ℝ :=
  ‖structureAmplitude P y‖ ^ 2

theorem structureFactor_nonneg {d : ℕ} (P : PeriodicSpherePacking d) (y : V d) :
    0 ≤ structureFactor P y :=
  sq_nonneg _

theorem structureFactor_eq_zero_iff {d : ℕ} (P : PeriodicSpherePacking d) (y : V d) :
    structureFactor P y = 0 ↔ structureAmplitude P y = 0 := by
  simp [structureFactor]

/-- Phase of a canonical center orbit at a dual frequency. -/
noncomputable def orbitPhase {d : ℕ} (P : PeriodicSpherePacking d)
    (y : ZLattice.dual P.lattice) : P.Orbit → ℂ := by
  sorry

@[simp]
theorem orbitPhase_mk {d : ℕ} (P : PeriodicSpherePacking d)
    (y : ZLattice.dual P.lattice) (s : P.centers) :
    orbitPhase P y (Quotient.mk _ s) =
      Complex.exp (2 * Real.pi * Complex.I * ⟪(y : V d), (s : V d)⟫_ℝ) := by
  sorry

/-- Pattern-independent structure factor on the canonical orbit quotient. -/
@[expose] noncomputable def orbitStructureFactor {d : ℕ} (P : PeriodicSpherePacking d)
    (y : ZLattice.dual P.lattice) : ℝ :=
  ‖∑ q : P.Orbit, orbitPhase P y q‖ ^ 2

theorem orbitStructureFactor_nonneg {d : ℕ} (P : PeriodicSpherePacking d)
    (y : ZLattice.dual P.lattice) : 0 ≤ orbitStructureFactor P y :=
  sq_nonneg _

/-- At a dual frequency, the representative-based structure factor is the canonical one. -/
theorem structureFactor_eq_orbitStructureFactor {d : ℕ} (P : PeriodicSpherePacking d)
    (y : ZLattice.dual P.lattice) :
    structureFactor P (y : V d) = orbitStructureFactor P y := by
  sorry

/-- Summing shifted Poisson over the chosen representatives produces the squared structure
amplitude. -/
theorem poisson_orbitReps {d : ℕ} (P : PeriodicSpherePacking d) (f : 𝓢(V d, ℂ)) :
    ∑' z : P.lattice, ∑ q : P.Orbit, ∑ q' : P.Orbit,
        f ((z : V d) + P.orbitRep q - P.orbitRep q') =
      ((ZLattice.covolume P.lattice : ℂ)⁻¹) *
        ∑' y : ZLattice.dual P.lattice,
          𝓕 f (y : V d) * (structureFactor P (y : V d) : ℂ) := by
  sorry

/-- Pattern-independent equality conditions for a periodic packing.  On the direct side every
nonzero center difference lies in the zero set of `f`; on the Fourier side either `f̂` or the
canonical orbit structure factor vanishes at each nonzero dual frequency. -/
def Certificate.IsSharpForPeriodic {d : ℕ} {r : ℝ}
    (C : Certificate d r) (P : PeriodicSpherePacking d) : Prop :=
  (∀ x : P.centers, ∀ y : P.centers, x ≠ y →
      C.f ((x : V d) - (y : V d)) = 0) ∧
  (∀ y : ZLattice.dual P.lattice, y ≠ 0 →
      𝓕 C.f (y : V d) = 0 ∨ orbitStructureFactor P y = 0)

/-- Negative of the nontrivial direct-side sum over the chosen representatives. -/
noncomputable def directDefect {d : ℕ} {r : ℝ} (C : Certificate d r)
    (P : PeriodicSpherePacking d) : ℝ :=
  -∑' z : P.lattice, ∑ q : P.Orbit, ∑ q' : P.Orbit,
    if (z : V d) + P.orbitRep q - P.orbitRep q' = 0 then 0
    else (C.f ((z : V d) + P.orbitRep q - P.orbitRep q')).re

/-- Nonzero-frequency Fourier contribution. -/
noncomputable def fourierDefect {d : ℕ} {r : ℝ} (C : Certificate d r)
    (P : PeriodicSpherePacking d) : ℝ :=
  (ZLattice.covolume P.lattice)⁻¹ *
    ∑' y : ZLattice.dual P.lattice,
      if y = 0 then 0
      else (𝓕 C.f (y : V d)).re * structureFactor P (y : V d)

theorem directDefect_nonneg {d : ℕ} {r : ℝ} (C : Certificate d r)
    (P : PeriodicSpherePacking d)
    (hsep : r = P.separation) : 0 ≤ directDefect C P := by
  sorry

theorem fourierDefect_nonneg {d : ℕ} {r : ℝ} (C : Certificate d r)
    (P : PeriodicSpherePacking d) :
    0 ≤ fourierDefect C P := by
  sorry

/-- Exact real-valued equality behind the periodic Cohn–Elkies bound. -/
theorem defect_identity {d : ℕ} {r : ℝ} (C : Certificate d r)
    (P : PeriodicSpherePacking d) :
    (P.numOrbits : ℝ) * (C.f 0).re -
        (P.numOrbits : ℝ) ^ 2 / ZLattice.covolume P.lattice *
          (𝓕 C.f 0).re =
      fourierDefect C P + directDefect C P := by
  sorry

/-- The center-intensity gap is the sum of the two nonnegative defects. -/
theorem normalized_gap_eq_defects {d : ℕ} {r : ℝ} (C : Certificate d r)
    (P : PeriodicSpherePacking d)
    (horbits : 0 < P.numOrbits) :
    (C.f 0).re / (𝓕 C.f 0).re -
        (P.numOrbits : ℝ) / ZLattice.covolume P.lattice =
      (fourierDefect C P + directDefect C P) /
        ((P.numOrbits : ℝ) * (𝓕 C.f 0).re) := by
  sorry

/-- Equality in the periodic bound forces every termwise sharpness condition. -/
theorem isSharpForPeriodic_of_density_eq_bound {d : ℕ} {r : ℝ} (hd : 0 < d)
    (C : Certificate d r) (P : PeriodicSpherePacking d)
    (hsep : r = P.separation) (h : P.density = C.bound) :
    C.IsSharpForPeriodic P := by
  sorry

/-- Sharpness gives equality once the canonical orbit quotient is nonempty. -/
theorem density_eq_bound_of_isSharpForPeriodic {d : ℕ} {r : ℝ} (hd : 0 < d)
    (C : Certificate d r) (P : PeriodicSpherePacking d)
    (hsep : r = P.separation) (horbits : 0 < P.numOrbits)
    (hsharp : C.IsSharpForPeriodic P) : P.density = C.bound := by
  sorry

/-- The lattice sharpness relation identifies the bound with the canonical lattice-packing
density. -/
theorem bound_eq_lattice_density_of_isSharp {d : ℕ} {r : ℝ} (hd : 0 < d)
    (C : Certificate d r)
    (Λ : Submodule ℤ (V d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V d)‖)
    (hsharp : C.IsSharpForLattice Λ) :
    C.bound = (PeriodicSpherePacking.ofZLattice Λ r C.radius_pos hsep).density := by
  sorry

end CohnElkies

/-! ## Layer 5: lattice theta series

The theta series `ZLattice.thetaSeries` with its convergence, holomorphy, q-expansion, and
`T`-translation law, the `S`-transformation `ZLattice.thetaSeries_S_smul`, the level-one modular
form `ZLattice.thetaForm` of an even unimodular lattice, and the identities in ranks 8 and 24 are
TauCeti's.  The typed checks below record the normalizations this roadmap relies on; the `Theta`
namespace specializes them to packing lattices through the presentation bridge.  None of them is
needed for the optimality theorems. -/

section ThetaSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Check that TauCeti's theta series has the exponent `π i ‖v‖² τ`. -/
example (τ : UpperHalfPlane) :
    ZLattice.thetaSeries L τ =
      ∑' v : L, Complex.exp (Real.pi * Complex.I * (‖(v : E)‖ ^ 2 : ℝ) * (τ : ℂ)) :=
  ZLattice.thetaSeries_apply L τ

variable [MeasurableSpace E] [BorelSpace E]

/-- Check the normalization of theta inversion: the argument `ModularGroup.S • τ`, the inverse
covolume, and the natural powers `(-i)^k τ^k` in rank `2k`. -/
example (k : ℕ) (hn : Module.finrank ℝ E = 2 * k) (τ : UpperHalfPlane) :
    ZLattice.thetaSeries L (ModularGroup.S • τ) =
      ((ZLattice.covolume L : ℂ)⁻¹) * (-Complex.I) ^ k * (τ : ℂ) ^ k *
        ZLattice.thetaSeries (ZLattice.dual L) τ := by
  rw [ZLattice.thetaSeries_S_smul L hn τ]
  ring

/-- Check that the theta form of an even unimodular lattice is a level-one form whose coercion is
the theta series and whose `m`-th q-expansion coefficient counts the vectors of squared norm
`2m`. -/
example (k : ℕ) (hn : Module.finrank ℝ E = 2 * k)
    (he : ZLattice.IsEven L) (hu : ZLattice.IsUnimodular L) (m : ℕ) :
    ⇑(ZLattice.thetaForm he hu hn : ModularForm 𝒮ℒ (k : ℤ)) = ZLattice.thetaSeries L ∧
      (UpperHalfPlane.qExpansion 1 (ZLattice.thetaForm he hu hn)).coeff m =
        (ZLattice.representationNumber L (2 * m) : ℂ) :=
  ⟨ZLattice.coe_thetaForm he hu hn, ZLattice.qExpansion_thetaForm_coeff he hu hn m⟩

/-- Check the rank-eight identity and root count for every even unimodular lattice. -/
example (hn : Module.finrank ℝ E = 8)
    (he : ZLattice.IsEven L) (hu : ZLattice.IsUnimodular L) :
    ZLattice.thetaForm he hu (k := 4) hn = ModularForm.E₄ ∧
      ZLattice.representationNumber L 2 = 240 :=
  ⟨he.thetaForm_eq_E₄ hu hn, he.representationNumber_two_of_finrank_eq_eight hu hn⟩

/-- Check the rank-24 identity in terms of the root count. -/
example (hn : Module.finrank ℝ E = 24)
    (he : ZLattice.IsEven L) (hu : ZLattice.IsUnimodular L) (τ : UpperHalfPlane) :
    ZLattice.thetaSeries L τ = (ModularForm.E₄ τ) ^ 3 +
      ((ZLattice.representationNumber L 2 : ℂ) - 720) * ModularForm.discriminant τ :=
  he.thetaSeries_eq_E₄_cube_add_mul_discriminant hu hn τ

/-- Check the rootless rank-24 shell count. -/
example (hn : Module.finrank ℝ E = 24)
    (he : ZLattice.IsEven L) (hu : ZLattice.IsUnimodular L)
    (hr : ZLattice.representationNumber L 2 = 0) :
    ZLattice.representationNumber L 4 = 196560 :=
  he.representationNumber_four_of_rootless hu hn hr

end ThetaSeries

namespace Theta

/-- The theta series used for packings is TauCeti's, applied in the ambient space. -/
noncomputable abbrev latticeTheta {d : ℕ} (Λ : Submodule ℤ (V d)) : UpperHalfPlane → ℂ :=
  ZLattice.thetaSeries Λ

/-- The normalized weight-four Eisenstein series used in the E8 identity. -/
noncomputable def E4 : ModularForm 𝒮ℒ 4 := ModularForm.E₄

/-- Root count, the number of vectors of squared norm two. -/
noncomputable def rootCard {d : ℕ} (Λ : Submodule ℤ (V d)) : ℕ :=
  ZLattice.representationNumber Λ 2

/-- TauCeti's rank-eight identity `ZLattice.IsEven.thetaForm_eq_E₄`, specialized through the
presentation bridge. -/
theorem theta_eq_E4_of_even_unimodular
    (Λ : Submodule ℤ (V 8)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : EuclideanLattice.IntegralPresentation Λ)
    (heven : P.IsEven) (hunimodular : P.IsUnimodular) :
    latticeTheta Λ = fun τ => E4 τ := by
  have hn : Module.finrank ℝ (V 8) = 8 := finrank_euclideanSpace_fin
  have he := P.isEven_real heven
  rw [latticeTheta, ← ZLattice.coe_thetaForm he (P.isUnimodular_real hunimodular) (k := 4) hn,
    he.thetaForm_eq_E₄ _ hn]
  rfl

/-- TauCeti's rank-24 identity `ZLattice.IsEven.thetaSeries_eq_E₄_cube_add_mul_discriminant`,
specialized through the presentation bridge. -/
theorem theta_rank24_eq_E4_cubed_add_rootCard_sub_720_Delta
    (Λ : Submodule ℤ (V 24)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : EuclideanLattice.IntegralPresentation Λ)
    (heven : P.IsEven) (hunimodular : P.IsUnimodular) :
    latticeTheta Λ = fun τ =>
      (E4 τ) ^ 3 + ((rootCard Λ : ℤ) - 720) * ModularForm.discriminant τ := by
  funext τ
  rw [latticeTheta, (P.isEven_real heven).thetaSeries_eq_E₄_cube_add_mul_discriminant
    (P.isUnimodular_real hunimodular) finrank_euclideanSpace_fin τ]
  simp [E4, rootCard]

/-- The rootless case of `theta_rank24_eq_E4_cubed_add_rootCard_sub_720_Delta`. -/
theorem theta_rank24_rootless_eq_E4_cubed_sub_720_Delta
    (Λ : Submodule ℤ (V 24)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (P : EuclideanLattice.IntegralPresentation Λ)
    (heven : P.IsEven) (hunimodular : P.IsUnimodular)
    (hrootless : rootCard Λ = 0) :
    latticeTheta Λ = fun τ =>
      (E4 τ) ^ 3 - 720 * ModularForm.discriminant τ := by
  rw [theta_rank24_eq_E4_cubed_add_rootCard_sub_720_Delta Λ P heven hunimodular, hrootless]
  funext τ
  push_cast
  ring

end Theta

/-! ## Layer 6: E8 and Leech lattice data -/

namespace E8

abbrev lattice : Submodule ℤ (V 8) := SphereCeti.Pinned.E8Lattice
abbrev packing : PeriodicSpherePacking 8 := SphereCeti.Pinned.E8Packing

/-- Canonical algebraic E8 reference object: TauCeti's Gram lattice of the E8 Cartan matrix in
simple-root coordinates. -/
noncomputable abbrev integralLattice : TauCeti.IntegralLattice (Fin 8 → ℚ) :=
  TauCeti.IntegralLattice.typeE₈RootLattice

/-- Every positive-definite even unimodular lattice of rank eight is isometric to E8, in the
orientation and ambient-rank form used by the E8 uniqueness proof.  This is TauCeti's
theta-independent classification
`TauCeti.IntegralLattice.IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven`, reversed, with
the rank converted by `TauCeti.IntegralLattice.finrank_carrier`. -/
theorem even_unimodular_rank_eight_unique
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 8)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular) :
    Nonempty (TauCeti.IntegralLattice.Isometry L integralLattice) :=
  let ⟨e⟩ := hpos.nonempty_isometry_typeE₈RootLattice_of_isEven hunimodular heven
    (L.finrank_carrier.trans hrank)
  ⟨e.symm⟩

/-- The explicit production basis and integer Gram matrix packaged for TauCeti. -/
noncomputable def integralPresentation : EuclideanLattice.IntegralPresentation lattice := by
  sorry

/-- Identification of the presentation extracted from the real E8 lattice with the canonical
algebraic E8 reference object.  The two use different bases, so this is a Gram-preserving
isometry, not an equality of coordinates. -/
noncomputable def integralLatticeIsometry :
    TauCeti.IntegralLattice.Isometry integralPresentation.toIntegralLattice integralLattice := by
  sorry

@[simp]
theorem integralPresentation_even : integralPresentation.IsEven := by
  sorry

@[simp]
theorem integralPresentation_unimodular : integralPresentation.IsUnimodular := by
  sorry

/-- Minimum squared norm two, proved independently of theta-series classification. -/
theorem hasMinNormSq : EuclideanLattice.HasMinNormSq lattice 2 := by
  sorry

/-- E8 has 240 roots: TauCeti's enumeration `typeE₈RootEquiv` transported through
`integralLatticeIsometry`, independently of the theta identity. -/
theorem rootCard : Theta.rootCard lattice = 240 := by
  sorry

/-- Every real shell of E8 is a shell of the canonical algebraic E8 lattice, the analogue of
`Leech.representationNumber_lattice`: the presentation identifies the real shell of squared norm
`n` with the vectors of norm `n` in Gram coordinates (`IntegralPresentation.shellEquiv`), and
`integralLatticeIsometry` preserves representation numbers. -/
theorem representationNumber_lattice (n : ℕ) :
    ZLattice.representationNumber lattice n = integralLattice.representationNumber n := by
  rw [ZLattice.representationNumber_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (integralPresentation.shellEquiv n), Nat.card_coe_set_eq,
    ← TauCeti.IntegralLattice.representationNumber_def,
    integralLatticeIsometry.representationNumber_eq]

open scoped ArithmeticFunction.sigma in
/-- E8 has `240 σ₃(m)` vectors of squared norm `2m` for every `m ≥ 1`: TauCeti's
`representationNumber_typeE₈RootLattice_two_mul`, a consequence of `Θ = E₄`, transported by
`representationNumber_lattice`.  At `m = 1` this is `rootCard`.  It is not an input to the
optimality theorem. -/
theorem representationNumber_lattice_two_mul {m : ℕ} (hm : m ≠ 0) :
    ZLattice.representationNumber lattice (2 * m : ℝ) = 240 * σ 3 m := by
  have h := representationNumber_lattice (2 * m)
  push_cast at h
  rw [h, TauCeti.IntegralLattice.representationNumber_typeE₈RootLattice_two_mul hm]

/-- The analytic theta identity, from `Theta.theta_eq_E4_of_even_unimodular`. -/
theorem theta_eq_E4 : Theta.latticeTheta lattice = fun τ => Theta.E4 τ :=
  Theta.theta_eq_E4_of_even_unimodular lattice integralPresentation integralPresentation_even
    integralPresentation_unimodular

@[simp]
theorem packing_centers : packing.centers = lattice := by
  sorry

@[simp]
theorem packing_lattice : packing.lattice = lattice := by
  sorry

@[simp]
theorem packing_separation : packing.separation = Real.sqrt 2 := by
  sorry

/-- The E8 packing has density `π ^ 4 / 384`. -/
theorem packing_density :
    packing.density = ENNReal.ofReal (Real.pi ^ 4 / 384) := by
  exact SphereCeti.Pinned.E8Packing_density

/-- The ball of radius `√2 / 2`, half the E8 separation, has volume `π ^ 4 / 384`: TauCeti's
`volume_ball_eq_unitBallVolume_mul` and `unitBallVolume_eight`, `ω₈ = π ^ 4 / 24`, with
`(√2 / 2) ^ 8 = 1 / 16`.  At covolume one this is the density of the E8 packing. -/
example : volume (ball (0 : V 8) (Real.sqrt 2 / 2)) = ENNReal.ofReal (Real.pi ^ 4 / 384) := by
  rw [TauCeti.volume_ball_eq_unitBallVolume_mul _ (by positivity), finrank_euclideanSpace_fin,
    TauCeti.unitBallVolume_eight, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow, show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end E8

namespace Leech

/-- Canonical algebraic Leech reference object: TauCeti's Leech lattice in `ℚ^24`, whose points are
`a / 2` for integral `a` and whose form is half the dot product. -/
noncomputable abbrev integralLattice : TauCeti.IntegralLattice (Fin 24 → ℚ) :=
  TauCeti.leechLattice

/-- Check that the form of the canonical Leech lattice is half the dot product. -/
example (x y : Fin 24 → ℚ) : integralLattice.form x y = (x ⬝ᵥ y) / 2 := by
  rw [TauCeti.leechLattice_form, TauCeti.ConstructionA.form_apply]
  norm_num

/-- Assumed theorem, that is, an unproved roadmap target on which the Leech uniqueness proof
relies: every positive-definite even unimodular lattice of rank 24 without roots (vectors of
squared norm `2`) is isometric to the Leech lattice.  The primary route is the direct
frame-and-code program of the next section, whose `example` checks that it gives this statement:
M2a forces a frame `v`; M2b shows that the frame code `frameCode L v` is a Type II code of minimum
weight at least 8, and that `L` is isometric to Leech once that code is permutation equivalent to
the Golay code; M2c proves binary Golay uniqueness.  M2a's first step,
`representationNumber_two_mul_eq_of_isRootless`, is provable from TauCeti alone, and its counting
steps are TauCeti results at the pin together with three bridges to an arbitrary `L`.  The upstream
alternative is Niemeier completeness, targeted by §4.2 of the TauCetiRoadmap mass roadmap;
SphereCeti does not restate the list of Niemeier lattices or the case analysis.  Whichever route
lands first proves exactly this statement, and a local proof is replaced by an import once TauCeti
provides the result.  Positive-definiteness supplies nondegeneracy internally. -/
theorem rootless_even_unimodular_rank_twentyFour_unique
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L) :
    Nonempty (TauCeti.IntegralLattice.Isometry L integralLattice) := by
  sorry

/-! ### The direct route to rootless uniqueness (M2a–M2c)

`rootless_even_unimodular_rank_twentyFour_unique` follows from three steps, as the `example` after
them checks: M2a forces a frame of norm-eight vectors; M2b shows that the binary code
`frameCode L v` read off from the frame is a Type II code of minimum weight at least 8, and that
`L` is isometric to TauCeti's congruence model once that code is the Golay code; and M2c proves
binary Golay uniqueness.  Every object in these statements is at the pin, apart from `frameCode`,
which is defined here from pinned objects.  The counting steps inside M2a are TauCeti results at
the pin: typed `example`s check those that TauCeti proves for every lattice, and three targets,
`four_le_norm_of_isRootless`, `ncard_normClassesModTwo_eight_le`, and
`exists_ncard_vectorsOfNorm_eight_mk_eq`, carry TauCeti's minimum and class counts from
`leechLattice` over to an arbitrary rootless `L`.  "Norm" means `L.norm`, the squared length. -/

/-- M2a, first step: a rootless even unimodular lattice of rank 24 has the representation numbers
of the Leech lattice.  The rank-24 formula
`ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four`, applied to the real model
`L.realModel hpos` and transferred back by `TauCeti.IntegralLattice.representationNumber_realModel`,
depends on `L` only through `r_L(2) = 0`; compare
`TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul`.  Provable from TauCeti alone;
with TauCeti's norm-eight count it gives `r_L(8) = 398034000`, as the next `example` checks. -/
theorem representationNumber_two_mul_eq_of_isRootless
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L) {m : ℕ} (hm : m ≠ 0) :
    L.representationNumber (2 * m) = integralLattice.representationNumber (2 * m) := by
  sorry

/-- M2a: `r_L(8) = 398034000`.  This is `representationNumber_two_mul_eq_of_isRootless` at `m = 4`
with TauCeti's `ncard_vectorsOfNorm_eight_leechLattice`, the number of norm-eight vectors of
`leechLattice`, so it needs no target of its own. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L) :
    (L.vectorsOfNorm 8).ncard = 398034000 := by
  have h := representationNumber_two_mul_eq_of_isRootless L hrank hpos heven hunimodular
    hrootless (m := 4) (by norm_num)
  rw [TauCeti.IntegralLattice.representationNumber_def,
    TauCeti.IntegralLattice.representationNumber_def] at h
  norm_num at h
  rw [h, TauCeti.ncard_vectorsOfNorm_eight_leechLattice]

/-- M2a: a nonzero vector of a rootless positive-definite even lattice has norm at least `4`.  Its
norm is even and at least `2` (`TauCeti.IntegralLattice.IsPosDef.two_le_integralNorm`), and it is
not `2`.  TauCeti proves this only for `leechLattice` (`TauCeti.four_le_norm_leechLattice`).  It
gives the minimum hypotheses of TauCeti's lemmas on the classes modulo `2L` at norm eight. -/
theorem four_le_norm_of_isRootless
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hpos : L.IsPosDef) (heven : L.IsEven)
    (hrootless : EuclideanLattice.IsRootless L) {x : L} (hx : x ≠ 0) :
    4 ≤ L.norm x := by
  sorry

/-- TauCeti, for every even unimodular `L`: the reduction `Q₂` modulo two of
`TauCeti.IntegralLattice.quadraticForm`, `x ↦ (x, x) / 2`, is a nonsingular quadratic form on
`L / 2L`. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W] (L : TauCeti.IntegralLattice W)
    (heven : L.IsEven) (hunimodular : L.IsUnimodular) :
    (L.quadraticForm heven).reduceModTwo.polarBilin.Nondegenerate :=
  TauCeti.IntegralLattice.nondegenerate_polarBilin_reduceModTwo_quadraticForm heven hunimodular

/-- TauCeti, for every even `L`: the classes of the norm-eight vectors are zeros of `Q₂`, which is
`t / 2` modulo two on the classes of the vectors of norm `t`. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W] (L : TauCeti.IntegralLattice W)
    (heven : L.IsEven) {c : QuotSMulTop (2 : ℤ) L} (hc : c ∈ L.normClassesModTwo 8) :
    (L.quadraticForm heven).reduceModTwo c = 0 :=
  (TauCeti.IntegralLattice.reduceModTwo_quadraticForm_of_mem_normClassesModTwo heven (t := 8)
    (by exact_mod_cast hc)).trans (by decide)

/-- TauCeti, for every even unimodular `L` of rank 24: `Q₂` has `2 ^ 23 ± 2 ^ 11` zeros, with the
sign given by its Arf invariant, since `L / 2L` has dimension `24 = 2 · 12` over `ZMod 2`. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W] (L : TauCeti.IntegralLattice W)
    (hrank : Module.finrank ℚ W = 24) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    [Fintype (QuotSMulTop (2 : ℤ) L)] :
    (Fintype.card {c // (L.quadraticForm heven).reduceModTwo c = 0} : ℤ) =
      2 ^ 23 + (-1) ^ (L.quadraticForm heven).reduceModTwo.arf.val * 2 ^ 11 :=
  QuadraticMap.card_subtype_apply_eq_zero_of_pos_of_finrank_eq
    (TauCeti.IntegralLattice.nondegenerate_polarBilin_reduceModTwo_quadraticForm heven hunimodular)
    (m := 12) (by norm_num)
    (by rw [TauCeti.finrank_zmod_quotSMulTop_two, L.finrank_carrier, hrank])

/-- M2a: an even unimodular lattice of rank 24 has at most `2 ^ 23 + 2 ^ 11 = 8390656` classes
modulo `2L` containing a vector of norm eight, whatever the Arf invariant of `Q₂`: they are zeros
of `Q₂`, counted by the three `example`s above.  TauCeti proves the exact count `8292375` only
for `leechLattice` (`TauCeti.ncard_normClassesModTwo_eight_leechLattice`, compared with this bound
below).  Positive-definiteness is not needed. -/
theorem ncard_normClassesModTwo_eight_le
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (heven : L.IsEven) (hunimodular : L.IsUnimodular) :
    (L.normClassesModTwo 8).ncard ≤ 2 ^ 23 + 2 ^ 11 := by
  sorry

/-- Check `ncard_normClassesModTwo_eight_le` on the Leech lattice, where TauCeti counts the
classes exactly. -/
example : (TauCeti.leechLattice.normClassesModTwo 8).ncard ≤ 2 ^ 23 + 2 ^ 11 := by
  rw [TauCeti.ncard_normClassesModTwo_eight_leechLattice]
  norm_num

/-- TauCeti, for every lattice whose nonzero vectors have norm at least `4`, hence by
`four_le_norm_of_isRootless` for every rootless positive-definite even `L` of rank 24: a class
modulo `2L` contains at most `2 · 24 = 48` vectors of norm eight. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hrootless : EuclideanLattice.IsRootless L)
    (c : QuotSMulTop (2 : ℤ) L) :
    {x ∈ L.vectorsOfNorm 8 | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c}.encard ≤
      48 := by
  have h := L.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le (n := 8) (by norm_num)
    (fun z hz => by linarith [four_le_norm_of_isRootless L hpos heven hrootless hz]) c
  rwa [L.finrank_carrier, hrank] at h

/-- TauCeti, under the same minimum: two norm-eight vectors in one class modulo `2L` are equal,
opposite, or orthogonal. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W] (L : TauCeti.IntegralLattice W)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hrootless : EuclideanLattice.IsRootless L)
    {x y : L} (hx : x ∈ L.vectorsOfNorm 8) (hy : y ∈ L.vectorsOfNorm 8)
    (h : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk y) :
    x = y ∨ x = -y ∨ L.form x y = 0 :=
  L.eq_or_eq_neg_or_form_eq_zero_of_mk_eq (fun z hz => by
    rw [TauCeti.IntegralLattice.mem_vectorsOfNorm.mp hx,
      TauCeti.IntegralLattice.mem_vectorsOfNorm.mp hy]
    linarith [four_le_norm_of_isRootless L hpos heven hrootless hz]) h

/-- TauCeti, under the same minimum: there are at most 48 times as many norm-eight vectors as
classes containing one.  With `r_L(8) = 398034000` this bounds the number of those classes from
below by `8292375`; it is the reverse of the pigeonhole step of
`exists_ncard_vectorsOfNorm_eight_mk_eq`. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hrootless : EuclideanLattice.IsRootless L) :
    (L.vectorsOfNorm 8).ncard ≤ 48 * (L.normClassesModTwo 8).ncard := by
  have h := L.ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo (n := 8) (by norm_num)
    (fun z hz => by linarith [four_le_norm_of_isRootless L hpos heven hrootless hz])
  rwa [L.finrank_carrier, hrank] at h

/-- M2a: some class modulo `2L` contains exactly 48 vectors of norm eight.  There are
`r_L(8) = 398034000` of them, in at most `8390656` classes (`ncard_normClassesModTwo_eight_le`);
since `47 · 8390656 = 394360832 < 398034000`, some class contains at least 48, and by TauCeti's
class bound (the `example` above, with `four_le_norm_of_isRootless`) at most 48. -/
theorem exists_ncard_vectorsOfNorm_eight_mk_eq
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L) :
    ∃ c : QuotSMulTop (2 : ℤ) L,
      {x ∈ L.vectorsOfNorm 8 | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c}.ncard =
        48 := by
  sorry

/-- M2a: a rootless positive-definite even unimodular lattice of rank 24 contains 24 pairwise
orthogonal vectors of norm eight, all in one class modulo `2L`.  Take a class with 48 norm-eight
vectors (`exists_ncard_vectorsOfNorm_eight_mk_eq`).  Any two of them are equal, opposite, or
orthogonal (TauCeti's `eq_or_eq_neg_or_form_eq_zero_of_mk_eq`, with
`four_le_norm_of_isRootless`), and `-x` lies in the class of `x`, so they form 24 pairwise
orthogonal antipodal pairs.  One vector from each pair is the frame. -/
theorem exists_frame_of_isRootless
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L) :
    ∃ v : Fin 24 → L, (∀ i, L.norm (v i) = 8) ∧
      Pairwise (fun i j => L.form (v i) (v j) = 0) ∧
      ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
        Submodule.Quotient.mk (v j) := by
  sorry

/-- The frame code of `v : Fin 24 → L`.  Put `F(x)_i = (x, v_i)` for `x ∈ L`, an integer.  The frame
code is the set of reductions modulo 2 of the integer vectors `a` with `2a = F(x)` for some
`x ∈ L`, that is, `{ā : 2a ∈ F(L)}`.  That set is already an additive subgroup of `(ZMod 2)^24`, so
taking the span adds nothing.  The definition is generic in `v`; M2b assumes that `v` is a frame.
Changing the signs of the `v i` does not change the code. -/
@[expose] noncomputable def frameCode {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (v : Fin 24 → L) : TauCeti.LinearCode (ZMod 2) (Fin 24) :=
  Submodule.span (ZMod 2) {c | ∃ (x : L) (a : Fin 24 → ℤ),
    (∀ i, L.form x (v i) = 2 * a i) ∧ c = fun i => (a i : ZMod 2)}

/-- M2b, the code: the frame code of a frame is a Type II binary code of length 24 with minimum
weight at least 8.  With `F(x)_i = (x, v i)`, `(x, z) = F(x) ⬝ F(z) / 8`, the coordinates of `F(x)`
are integers of one parity, and some `x` is odd (otherwise `v 0 / 2` would be a root of
`L = L^*`).  For `C = frameCode L v`, pairing with `F(L)` shows `C = C^⊥`; evenness makes `C`
doubly even, and a word of weight 4 would lift to a root. -/
theorem isTypeII_frameCode
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L)
    (v : Fin 24 → L) (hnorm : ∀ i, L.norm (v i) = 8)
    (horth : Pairwise fun i j => L.form (v i) (v j) = 0)
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j)) :
    TauCeti.BinaryCode.IsTypeII (frameCode L v) ∧
      ∀ c ∈ frameCode L v, c ≠ 0 → 8 ≤ hammingNorm c := by
  sorry

/-- M2b, the lattice: if the frame code of a frame is permutation equivalent to
`BinaryGolay.code`, then `L` is isometric to the Leech lattice.  Choose the signs of the `v i` so
that an odd `F(x)` is `1 + 4t`; then for `m ∈ {0, 1}`, `2u + m·1 ∈ F(L)` if and only if `ū` lies in
the frame code and `Σ (2u_i + m) ≡ 4m mod 8`.  After a coordinate permutation carrying the frame
code onto `BinaryGolay.code`, `F / 2` is an isometry onto TauCeti's congruence model
`TauCeti.mem_leechLattice_carrier_iff_exists`. -/
theorem nonempty_isometry_of_isPermutationEquivalent_frameCode
    {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L)
    (v : Fin 24 → L) (hnorm : ∀ i, L.norm (v i) = 8)
    (horth : Pairwise fun i j => L.form (v i) (v j) = 0)
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j))
    (hgolay : TauCeti.IsPermutationEquivalent (frameCode L v) TauCeti.BinaryGolay.code) :
    Nonempty (TauCeti.IntegralLattice.Isometry L integralLattice) := by
  sorry

/-- M2c, binary Golay uniqueness: every doubly even self-dual binary code of length 24 with minimum
weight at least 8 is permutation equivalent to TauCeti's `BinaryGolay.code`.  Shortening on ten
coordinates produces an octad `S`; the subcode supported on its complement is a first-order
Reed–Muller code; and comparing two such codes reduces to an automorphism of the graph on the 28
pair classes of `S`, which is induced by a permutation of `S`.  The statement is pure coding
theory; its intended home is TauCeti's coding-theory library. -/
theorem isPermutationEquivalent_golayCode_of_isTypeII
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : TauCeti.BinaryCode.IsTypeII C)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    TauCeti.IsPermutationEquivalent C TauCeti.BinaryGolay.code := by
  sorry

/-- Check that M2a, M2b, and M2c give `rootless_even_unimodular_rank_twentyFour_unique`. -/
example {W : Type u} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : EuclideanLattice.IsRootless L) :
    Nonempty (TauCeti.IntegralLattice.Isometry L integralLattice) := by
  obtain ⟨v, hnorm, horth, hclass⟩ :=
    exists_frame_of_isRootless L hrank hpos heven hunimodular hrootless
  obtain ⟨hC, hmin⟩ :=
    isTypeII_frameCode L hrank hpos heven hunimodular hrootless v hnorm horth hclass
  exact nonempty_isometry_of_isPermutationEquivalent_frameCode L hrank hpos heven hunimodular
    hrootless v hnorm horth hclass (isPermutationEquivalent_golayCode_of_isTypeII _ hC hmin)

/-! ### The transported Euclidean lattice -/

/-- The isometric embedding `x ↦ x / √2` of TauCeti's rational Leech coordinates into the packing
space.  It carries the form of `integralLattice` to the inner product and `a / 2` to `a / √8`.  It
is an isometric embedding of the rational lattice, not a real-linear equivalence. -/
noncomputable def embedding : (Fin 24 → ℚ) →+ V 24 where
  toFun x := WithLp.toLp 2 fun i => (x i : ℝ) / Real.sqrt 2
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [add_div]

/-- The Euclidean Leech lattice: the image of TauCeti's Leech lattice under `embedding`.  It is not
the naive unshifted Construction-A lattice of the Golay code. -/
noncomputable def lattice : Submodule ℤ (V 24) :=
  integralLattice.carrier.map embedding.toIntLinearMap

theorem mem_lattice_iff (x : V 24) :
    x ∈ lattice ↔ ∃ y ∈ integralLattice.carrier, embedding y = x :=
  Iff.rfl

/-- The embedding carries the form of the canonical Leech lattice to the inner product. -/
theorem inner_embedding (x y : Fin 24 → ℚ) :
    ⟪embedding x, embedding y⟫_ℝ = (integralLattice.form x y : ℝ) := by
  sorry

/-- The point `a / 2` of TauCeti's coordinates is the point `a / √8` of the packing space. -/
theorem embedding_div_two (a : Fin 24 → ℤ) :
    embedding (fun i => (a i : ℚ) / 2) = WithLp.toLp 2 fun i => (a i : ℝ) / Real.sqrt 8 := by
  sorry

noncomputable instance lattice_discrete : DiscreteTopology lattice := by
  sorry

noncomputable instance lattice_isZLattice : IsZLattice ℝ lattice := by
  sorry

/-- The Euclidean Leech lattice has covolume one. -/
theorem covolume_lattice : ZLattice.covolume lattice = 1 := by
  sorry

/-- Every real shell is the transported shell of the canonical Leech lattice. -/
theorem representationNumber_lattice (n : ℕ) :
    ZLattice.representationNumber lattice n = integralLattice.representationNumber n := by
  sorry

/-- TauCeti's congruence model of the Leech lattice, transported to the packing space. -/
theorem mem_lattice_iff_exists (x : V 24) :
    x ∈ lattice ↔ ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ ∃ b : Fin 24 → ℤ,
      (fun i => (b i : ZMod 2)) ∈ TauCeti.BinaryGolay.code ∧
      ∑ i, (2 * b i + m) ≡ 4 * m [ZMOD 8] ∧
      x = WithLp.toLp 2 fun i => ((2 * b i + m : ℤ) : ℝ) / Real.sqrt 8 := by
  sorry

/-- An explicit basis/Gram presentation, for instance transported from a `ℤ`-basis of
`integralLattice`. -/
noncomputable def integralPresentation : EuclideanLattice.IntegralPresentation lattice := by
  sorry

/-- Identification with the canonical algebraic Leech reference object. -/
noncomputable def integralLatticeIsometry :
    TauCeti.IntegralLattice.Isometry integralPresentation.toIntegralLattice integralLattice := by
  sorry

@[simp]
theorem integralPresentation_even : integralPresentation.IsEven := by
  sorry

@[simp]
theorem integralPresentation_unimodular : integralPresentation.IsUnimodular := by
  sorry

/-- Minimum squared norm four, from TauCeti's `minimum_leechLattice`; in particular the lattice is
rootless. -/
theorem hasMinNormSq : EuclideanLattice.HasMinNormSq lattice 4 := by
  sorry

@[simp]
theorem rootCard : Theta.rootCard lattice = 0 := by
  sorry

/-- Canonical lattice packing with separation two. -/
noncomputable def packing : PeriodicSpherePacking 24 := by
  sorry

@[simp]
theorem packing_centers : packing.centers = lattice := by
  sorry

@[simp]
theorem packing_lattice : packing.lattice = lattice := by
  sorry

@[simp]
theorem packing_separation : packing.separation = 2 := by
  sorry

/-- Density of unit balls centered at the Leech lattice. -/
theorem packing_density :
    packing.density = ENNReal.ofReal (Real.pi ^ 12 / Nat.factorial 12) := by
  sorry

/-- The unit ball, of radius half the Leech separation, has volume `π ^ 12 / 12!`: this is
TauCeti's `unitBallVolume_twentyFour`, since `unitBallVolume 24` is the volume of the unit ball of
`V 24` (`unitBallVolume_def`).  At covolume one (`covolume_lattice`) this is the density of the
Leech packing. -/
example : volume (ball (0 : V 24) 1) = ENNReal.ofReal (Real.pi ^ 12 / Nat.factorial 12) := by
  rw [← TauCeti.unitBallVolume_twentyFour, TauCeti.unitBallVolume_def]

/-! ### Algebraic structure beyond optimality

These results are not inputs to the optimality theorem. -/

/-- The kissing number of the canonical Leech lattice is TauCeti's
`TauCeti.kissingNumber_leechLattice`, proved by direct enumeration. -/
example : integralLattice.kissingNumber = 196560 := TauCeti.kissingNumber_leechLattice

/-- The real shell of squared norm four: TauCeti's count
`TauCeti.ncard_vectorsOfNorm_four_leechLattice` of the norm-four vectors of the canonical lattice,
transported by `representationNumber_lattice`. -/
theorem shellCard_four : ZLattice.representationNumber lattice 4 = 196560 := by
  simpa [TauCeti.IntegralLattice.representationNumber_def,
    TauCeti.ncard_vectorsOfNorm_four_leechLattice] using representationNumber_lattice 4

open scoped ArithmeticFunction.sigma in
/-- The Leech lattice has `(65520/691)(σ₁₁(m) - τ(m))` vectors of squared norm `2m` for every
`m ≥ 1`, where `τ(m)` is the `m`-th q-coefficient of `Δ`.  As in TauCeti's
`representationNumber_leechLattice_two_mul`, which this transports by
`representationNumber_lattice`, the identity is stated after casting to `ℂ`.  At `m = 2` it gives
the kissing number `196560`, and at `m = 4` the `398034000` vectors of squared norm `8` used by
the rootless-uniqueness route. -/
theorem representationNumber_lattice_two_mul {m : ℕ} (hm : m ≠ 0) :
    (ZLattice.representationNumber lattice (2 * m : ℝ) : ℂ) =
      65520 / 691 * (σ 11 m - (qExpansion 1 ModularForm.discriminant).coeff m) := by
  have h := representationNumber_lattice (2 * m)
  push_cast at h
  rw [h, TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul hm]

/-- The Leech theta identity, from `Theta.theta_rank24_rootless_eq_E4_cubed_sub_720_Delta`. -/
theorem theta_eq_E4_cubed_sub_720_Delta :
    Theta.latticeTheta lattice = fun τ =>
      (Theta.E4 τ) ^ 3 - 720 * ModularForm.discriminant τ :=
  Theta.theta_rank24_rootless_eq_E4_cubed_sub_720_Delta lattice integralPresentation
    integralPresentation_even integralPresentation_unimodular rootCard

/-! ### Secondary comparisons

The residue-class coordinate condition, the cyclic-generator Golay code, and the published 24-row
basis are other descriptions of the same lattice.  They are not prerequisites for optimality.  The
cyclic code and the published basis use other coordinate orders than TauCeti's code, so they are
compared with the canonical lattice only through a named coordinate permutation. -/

/-- Binary word selecting coordinates in one residue class modulo four. -/
def residueWord (a : Fin 24 → ℤ) (r : ZMod 4) : Fin 24 → ZMod 2 := fun i =>
  if (a i : ZMod 4) = r then 1 else 0

/-- Integral coordinate condition, relative to a binary code `C`, whose `1 / √8` scaling is the
Leech lattice built from `C`. -/
def IsLeechIntegralCoordinate (C : Submodule (ZMod 2) (Fin 24 → ZMod 2)) (a : Fin 24 → ℤ) :
    Prop :=
  (∀ i, ((∑ j, a j : ℤ) : ZMod 8) = 4 * (a i : ZMod 8)) ∧
    ∀ r : ZMod 4, residueWord a r ∈ C

/-- The residue-class description with TauCeti's code is exact, with no permutation. -/
theorem mem_lattice_iff_isLeechIntegralCoordinate (x : V 24) :
    x ∈ lattice ↔ ∃ a : Fin 24 → ℤ, IsLeechIntegralCoordinate TauCeti.BinaryGolay.code a ∧
      x = WithLp.toLp 2 fun i => (a i : ℝ) / Real.sqrt 8 := by
  sorry

/-- Generator matrix of the cyclic description of the extended binary Golay code.  Its first 23
columns are the first 12 shifts of `1 + X + X^5 + X^6 + X^7 + X^9 + X^11`; column 23 is the parity
extension. -/
def golayGeneratorMatrix : Matrix (Fin 12) (Fin 24) (ZMod 2) := fun i j =>
  if j.val = 23 then 1
  else if (j.val + 23 - i.val) % 23 ∈ ({0, 1, 5, 6, 7, 9, 11} : Finset ℕ) then 1
  else 0

/-- The first twelve columns form the pinned unitriangular row-reduction certificate. -/
def golayPivotMinor : Matrix (Fin 12) (Fin 12) (ZMod 2) := fun i j =>
  golayGeneratorMatrix i ⟨j.val, by omega⟩

/-- Executable check that the pivot minor is upper triangular with diagonal one. -/
theorem golayPivotMinor_unitriangular :
    (∀ i j : Fin 12, j < i → golayPivotMinor i j = 0) ∧
      ∀ i : Fin 12, golayPivotMinor i i = 1 := by
  constructor
  · intro i j hji
    fin_cases i <;> fin_cases j <;> norm_num at hji <;> decide
  · intro i
    fin_cases i <;> decide

/-- Executable check that every parity-extended generator row has weight eight. -/
theorem golayGeneratorMatrix_rowWeight :
    ∀ i : Fin 12, hammingNorm (golayGeneratorMatrix i) = 8 := by
  intro i
  fin_cases i <;> decide

/-- The cyclic description of the extended binary Golay code: the row span of the cyclic
generator matrix.  It is not TauCeti's `BinaryGolay.code`, which uses other coordinates. -/
noncomputable def cyclicGolayCode : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i => golayGeneratorMatrix i)

/-- The cyclic code is TauCeti's code after a coordinate permutation, in TauCeti's sense of
permutation equivalence. -/
theorem isPermutationEquivalent_cyclicGolayCode :
    TauCeti.IsPermutationEquivalent cyclicGolayCode TauCeti.BinaryGolay.code := by
  sorry

/-- A permutation of the coordinates of `V 24`, as a linear isometry. -/
noncomputable def coordPerm (σ : Equiv.Perm (Fin 24)) : V 24 ≃ₗᵢ[ℝ] V 24 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- Published row-basis matrix; the actual basis vectors are these rows divided by `√8`.  Its
coordinates are those of a third realization of the Golay code: eleven of its rows fail the
residue-class condition both for `cyclicGolayCode` and for TauCeti's code. -/
def basisCoordinateMatrix : Matrix (Fin 24) (Fin 24) ℤ := ![
  ![8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
  ![2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0],
  ![0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
  ![-3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
]

/-- Exact determinant certificate for the published integer basis matrix. -/
theorem basisCoordinateMatrix_det : basisCoordinateMatrix.det = 8 ^ 12 := by
  sorry

/-- The 24 explicit real basis vectors. -/
noncomputable def basisVector (i : Fin 24) : V 24 :=
  WithLp.toLp 2 fun j => (basisCoordinateMatrix i j : ℝ) / Real.sqrt 8

/-- After a coordinate permutation, the published rows span exactly the Euclidean Leech
lattice. -/
theorem exists_coordPerm_span_basisVectors :
    ∃ σ : Equiv.Perm (Fin 24), ∀ x : V 24,
      x ∈ lattice ↔ coordPerm σ x ∈ Submodule.span ℤ (Set.range basisVector) := by
  sorry

end Leech

/-! ## Layer 7: radial profiles, parametric integration, and signed kernels -/

namespace MagicFunction

/-- Compose a one-variable Schwartz profile with squared norm. -/
noncomputable def ofNormSq {d : ℕ} (f : 𝓢(ℝ, ℂ)) :
    RadialSchwartzMap ℂ (V d) ℂ := by
  sorry

@[simp]
theorem ofNormSq_apply {d : ℕ} (f : 𝓢(ℝ, ℂ)) (x : V d) :
    ofNormSq f x = f (‖x‖ ^ 2) := by
  sorry

/-- Exact local zero order, expressed by a nonvanishing continuous cofactor. -/
def HasExactZeroOrder (f : ℝ → ℂ) (a : ℝ) (m : ℕ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousAt g a ∧ g a ≠ 0 ∧
    ∀ᶠ x in 𝓝 a, f x = (x - a) ^ m * g x

/-- Exact local order gives the quantitative lower bound required by the stability roadmap in
`UPSTREAM.md`. -/
theorem HasExactZeroOrder.quantitativeLowerBound {f : ℝ → ℂ} {a : ℝ} {m : ℕ}
    (h : HasExactZeroOrder f a m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 a, c * |x - a| ^ m ≤ ‖f x‖ := by
  sorry

/-- The only Fourier eigenvalues used by the E8 and Leech component constructions. -/
inductive FourierSign
  | plus
  | minus

namespace FourierSign

/-- Complex scalar represented by a Fourier sign. -/
@[expose] def scalar : FourierSign → ℂ
  | .plus => 1
  | .minus => -1

@[simp]
theorem scalar_plus : scalar .plus = 1 := rfl

@[simp]
theorem scalar_minus : scalar .minus = -1 := rfl

@[simp]
theorem scalar_sq (sign : FourierSign) : sign.scalar ^ 2 = 1 := by
  cases sign <;> simp [scalar]

end FourierSign

/- The Fourier sign of each component is determined by the transformation law of its kernels
under `z ↦ -1/z`, which the Layer 8 contour theorems take as a hypothesis.  The eigenvalue is
therefore not a free parameter, and no structure packaging kernel data appears among the
targets.  Each component is built from a radial profile whose body is `sorry`, and comes with a
theorem, its defining formula, identifying it with the six-piece contour integral of its
kernels. -/

end MagicFunction

/-! ## Layer 8: contour deformation for the magic-function integrals

All required finite deformations use straight segments and their images under the inversion
`z ↦ -1/z` (circular arcs, which occur only inside proofs); all required unbounded deformations
use half-infinite axis-aligned rectangles.  The declarations are stated in the form intended for
the production `SpherePacking.Contour` and `SpherePacking.Integration` namespaces; Mathlib's
`curveIntegral`, `Path.segment`, and curve-integral Poincaré lemma are used directly. -/

namespace Contour

/-! ### Mathlib declarations used by the two kinds of contour deformation -/

#check @Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
#check @curveIntegral
#check @ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_diffContOnCl

/-! ### Unbounded branch: half-infinite rectangles -/

/-- Deformation of a horizontal edge into the two vertical half-lines above its endpoints, off a
countable exceptional set, matching the generality of Mathlib's bounded rectangle theorem.  The
half-line integrability hypotheses are explicit, and the top edge is controlled by convergence of
the top-edge integrals to zero. -/
theorem horizontal_add_vertical_eq_vertical_of_tendsto_top
    {f : ℂ → ℂ} {x₁ x₂ y : ℝ} {s : Set ℂ} (hs : s.Countable)
    (hcont : ContinuousOn f {z : ℂ | z.re ∈ Set.uIcc x₁ x₂ ∧ y ≤ z.im})
    (hdiff : ∀ z ∈ {z : ℂ | z.re ∈ Set.Ioo (min x₁ x₂) (max x₁ x₂) ∧ y < z.im} \ s,
      DifferentiableAt ℂ f z)
    (hint₁ : IntegrableOn (fun t : ℝ => f (x₁ + t * Complex.I)) (Set.Ioi y))
    (hint₂ : IntegrableOn (fun t : ℝ => f (x₂ + t * Complex.I)) (Set.Ioi y))
    (htop : Tendsto (fun m : ℝ => ∫ x in x₁..x₂, f (x + m * Complex.I)) atTop (𝓝 0)) :
    (∫ x in x₁..x₂, f (x + y * Complex.I))
        + Complex.I * ∫ t in Set.Ioi y, f (x₂ + t * Complex.I)
      = Complex.I * ∫ t in Set.Ioi y, f (x₁ + t * Complex.I) := by
  sorry

/-- The top-edge hypothesis follows from uniform decay of `f` on the edge as the imaginary part
grows.  Interval integrability of each edge is an explicit hypothesis, so a non-integrable
integral's junk value cannot satisfy the conclusion vacuously. -/
theorem tendsto_top_edge_of_uniform_decay
    {f : ℂ → ℂ} {x₁ x₂ : ℝ}
    (hint : ∀ m : ℝ, IntervalIntegrable (fun x : ℝ => f (x + m * Complex.I)) volume x₁ x₂)
    (hdecay : TendstoUniformlyOn (fun m : ℝ => fun x : ℝ => f (x + m * Complex.I)) 0 atTop
      (Set.uIcc x₁ x₂)) :
    Tendsto (fun m : ℝ => ∫ x in x₁..x₂, f (x + m * Complex.I)) atTop (𝓝 0) := by
  sorry

/-! ### Finite branch: curve integrals and change of variables -/

/-- The scalar one-form `v ↦ F z * v` of a function `F : ℂ → ℂ`. -/
@[expose]
noncomputable def scalarOneForm (F : ℂ → ℂ) : ℂ → ℂ →L[ℂ] ℂ :=
  fun z => F z • ContinuousLinearMap.id ℂ ℂ

@[simp]
theorem scalarOneForm_apply (F : ℂ → ℂ) (z v : ℂ) : scalarOneForm F z v = F z * v := rfl

/- The interval-integral/segment bridge is Mathlib's `curveIntegral_segment`, used directly. -/
#check @curveIntegral_segment

/-- Change of variables along a segment, with a genuine chain-rule hypothesis: `f` is continuous
on the segment, differentiable along its interior with derivative `f'`, and the kernels
correspond under the substitution.  The image path is Mathlib's `Path.map'`. -/
theorem curveIntegral_segment_change_of_variables
    {F G f f' : ℂ → ℂ} {a b : ℂ}
    (hf : ContinuousOn f (Set.range ⇑(Path.segment a b)))
    (hderiv : ∀ z ∈ Set.range ⇑(Path.segment a b) \ {a, b}, HasDerivAt f (f' z) z)
    (hlaw : ∀ z ∈ Set.range ⇑(Path.segment a b) \ {a, b}, F z = f' z * G (f z)) :
    (∫ᶜ z in Path.segment a b, scalarOneForm F z)
      = ∫ᶜ z in (Path.segment a b).map' hf, scalarOneForm G z := by
  sorry

/-- Closedness of a one-form on a set, as one structure combining two hypotheses: differentiability
with continuity up to the closure, and symmetry of the within-derivative on tangent vectors.  This
local structure packages the hypotheses of Mathlib's curve-integral Poincaré lemma, which takes them
separately. -/
structure ClosedOneFormOn (ω : ℂ → ℂ →L[ℂ] ℂ) (s : Set ℂ) : Prop where
  diffContOnCl : DiffContOnCl ℝ ω s
  symm : ∀ x ∈ s, ∀ u ∈ tangentConeAt ℝ s x, ∀ v ∈ tangentConeAt ℝ s x,
    fderivWithin ℝ ω s x u v = fderivWithin ℝ ω s x v u

/-- Sufficient condition: complex differentiability (holomorphy) of `F` on `s` with continuity on
the closure makes its scalar one-form closed.  The converse is not a target. -/
theorem ClosedOneFormOn.of_diffContOnCl {F : ℂ → ℂ} {s : Set ℂ}
    (hF : DiffContOnCl ℂ F s) : ClosedOneFormOn (scalarOneForm F) s := by
  sorry

/-! ### Finite branch: the wedge and the signed permutations -/

/-- The inversion `z ↦ -1/z`, the Möbius transformation of the modular matrix `S`. -/
@[expose]
noncomputable def mobiusInv : ℂ → ℂ := fun z => -z⁻¹

@[simp]
theorem mobiusInv_apply (z : ℂ) : mobiusInv z = -z⁻¹ := rfl

theorem hasDerivAt_mobiusInv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt mobiusInv ((z ^ 2)⁻¹) z := by
  sorry

theorem mobiusInv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (mobiusInv z).im := by
  sorry

/-- The wedge: an open convex subset of the upper half-plane whose closure meets the real axis
only at `1`. -/
def wedgeSet : Set ℂ := {z | 0 < z.im ∧ z.re - 1 < z.im ∧ 1 - z.re < z.im}

theorem isOpen_wedgeSet : IsOpen wedgeSet := by
  sorry

theorem convex_wedgeSet : Convex ℝ wedgeSet := by
  sorry

theorem closure_wedgeSet_inter_real : closure wedgeSet ∩ {z : ℂ | z.im = 0} = {1} := by
  sorry

/-- The left legs of the magic contour: `-1 → -1+i → i`. -/
noncomputable def leftLegs (Ψ : ℂ → ℂ) : ℂ :=
  (∫ᶜ z in Path.segment (-1) (-1 + Complex.I), scalarOneForm Ψ z)
    + ∫ᶜ z in Path.segment (-1 + Complex.I) Complex.I, scalarOneForm Ψ z

/-- The right legs of the magic contour: `1 → 1+i → i`. -/
noncomputable def rightLegs (Ψ : ℂ → ℂ) : ℂ :=
  (∫ᶜ z in Path.segment 1 (1 + Complex.I), scalarOneForm Ψ z)
    + ∫ᶜ z in Path.segment (1 + Complex.I) Complex.I, scalarOneForm Ψ z

/-- Signed contour permutation for a single pair of kernels: under the signed transformation law
for `z ↦ -1/z` on the upper half-plane, with `Ψ` continuous on the left legs and the
transported one-form closed on the wedge, the sum of the two left-leg integrals equals the
correspondingly signed sum of the two right-leg integrals.  Radial families are special cases of
this statement. -/
theorem perm_leftLegs_eq_smul_rightLegs (sign : MagicFunction.FourierSign)
    {Ψ Ψ' : ℂ → ℂ}
    (hcont : ContinuousOn Ψ
      (segment ℝ (-1) (-1 + Complex.I) ∪ segment ℝ (-1 + Complex.I) Complex.I))
    (hlaw : ∀ z : ℂ, 0 < z.im → Ψ z = sign.scalar * (z ^ 2)⁻¹ * Ψ' (mobiusInv z))
    (hclosed : ClosedOneFormOn (scalarOneForm Ψ') wedgeSet) :
    leftLegs Ψ = sign.scalar * rightLegs Ψ' := by
  sorry

/-! ### Final result of Layer 8: the generic component Fourier identity -/

/-- The exponential kernel of a contour component at radial parameter `r`. -/
noncomputable def expKernel (g : ℂ → ℂ) (r : ℝ) : ℂ → ℂ :=
  fun z => g z * Complex.exp (Real.pi * Complex.I * (r : ℂ) * z)

/-- Absolute product integrability of the left-leg component integrand: the explicit hypothesis
required to interchange the Fourier integral with the two segment integrals.  Lean's junk value
for a non-integrable integral cannot vacuously satisfy the Fourier identity below. -/
def ComponentIntegrable (k : ℕ) (g : ℂ → ℂ) : Prop :=
  ∀ p : ℂ × ℂ, p ∈ ({(-1, -1 + Complex.I), (-1 + Complex.I, Complex.I)} : Set (ℂ × ℂ)) →
    Integrable
      (fun q : V (2 * k) × ℝ =>
        ‖g (p.1 + q.2 • (p.2 - p.1))‖ *
          Real.exp (-Real.pi * ‖q.1‖ ^ 2 * (p.1 + q.2 • (p.2 - p.1)).im))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))

/-- Generic left/right Fourier identity.  In even dimension `2k`, the Fourier transform of the
radial left-leg component of `g` is computed from explicit hypotheses: absolute product
integrability, continuity of the Gaussian-transformed source kernel on the left legs, the
signed inversion law, independent of the radial variable `r`, relating that kernel to `g'`, and
closedness of the transported kernels on the wedge. -/
theorem fourier_leftComponent {k : ℕ} (hk : 0 < k)
    (sign : MagicFunction.FourierSign) {g g' : ℂ → ℂ}
    (hint : ComponentIntegrable k g)
    (hcont : ∀ r : ℝ, 0 ≤ r → ContinuousOn
      (fun z : ℂ =>
        (Complex.I / z) ^ k * g z *
          Complex.exp (Real.pi * Complex.I * (r : ℂ) * mobiusInv z))
      (segment ℝ (-1) (-1 + Complex.I) ∪ segment ℝ (-1 + Complex.I) Complex.I))
    (hlaw : ∀ z : ℂ, 0 < z.im →
      (Complex.I / z) ^ k * g z = sign.scalar * (z ^ 2)⁻¹ * g' (mobiusInv z))
    (hclosed : ∀ r : ℝ, 0 ≤ r →
      ClosedOneFormOn (scalarOneForm (expKernel g' r)) wedgeSet) :
    𝓕 (fun x : V (2 * k) => leftLegs (expKernel g (‖x‖ ^ 2)))
      = fun ξ : V (2 * k) => sign.scalar * rightLegs (expKernel g' (‖ξ‖ ^ 2)) := by
  sorry

/-- The central leg of the magic contour: the segment from `0` to `i`. -/
noncomputable def centralLeg (Ψ : ℂ → ℂ) : ℂ :=
  ∫ᶜ z in Path.segment 0 Complex.I, scalarOneForm Ψ z

/-- The vertical ray of the magic contour, from `i` towards `i∞`. -/
noncomputable def verticalRay (Ψ : ℂ → ℂ) : ℂ :=
  Complex.I * ∫ t in Set.Ioi (1 : ℝ), Ψ (t * Complex.I)

/-- Absolute product integrability of the central-leg component integrand. -/
def CentralIntegrable (k : ℕ) (g : ℂ → ℂ) : Prop :=
  Integrable
    (fun q : V (2 * k) × ℝ =>
      ‖g (q.2 • Complex.I)‖ * Real.exp (-Real.pi * ‖q.1‖ ^ 2 * q.2))
    (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))

/-- Generic central-pair Fourier identity.  The inversion `z ↦ -1/z` carries the central segment
onto the vertical ray directly, so no wedge homotopy is required; the transported ray
integrability is an explicit hypothesis.

Unlike the left legs, whose image `1 → i` has the orientation of `rightLegs`, the central segment
`0 → i` is carried onto the ray traversed from `i∞` down to `i`, opposite to `verticalRay`.  The
inversion law therefore carries the negated sign: with `z = it` it reads
`t^{-k} g(it) = sign · t^{-2} g'(i/t)`, and `u = 1/t` turns the Gaussian transform of the central
leg into `sign` times the vertical ray of `g'`. -/
theorem fourier_centralComponent {k : ℕ} (hk : 0 < k)
    (sign : MagicFunction.FourierSign) {g g' : ℂ → ℂ}
    (hint : CentralIntegrable k g)
    (hint' : ∀ r : ℝ, 0 ≤ r → IntegrableOn
      (fun t : ℝ => ‖g' (t * Complex.I)‖ * Real.exp (-Real.pi * r * t)) (Set.Ioi 1))
    (hlaw : ∀ z : ℂ, 0 < z.im →
      (Complex.I / z) ^ k * g z = -sign.scalar * (z ^ 2)⁻¹ * g' (mobiusInv z)) :
    𝓕 (fun x : V (2 * k) => centralLeg (expKernel g (‖x‖ ^ 2)))
      = fun ξ : V (2 * k) => sign.scalar * verticalRay (expKernel g' (‖ξ‖ ^ 2)) := by
  sorry

/-- Reversal by Fourier inversion and evenness: for integrable `F` and `G` with `F` continuous and
even, and a sign with square one, `𝓕 F = s • G` implies `𝓕 G = s • F`.  Continuity of `F` is
needed for the pointwise conclusion: Fourier inversion recovers an integrable function with
integrable transform only almost everywhere, and changing `F` at a single point changes neither
`𝓕 F` nor `G`.  This supplies the right-to-left and ray-to-central directions of the assembly
from the left-to-right and central-to-ray identities. -/
theorem fourier_reverse {d : ℕ} (sign : MagicFunction.FourierSign) {F G : V d → ℂ}
    (hF : Integrable F) (hG : Integrable G) (hFc : Continuous F)
    (heven : ∀ x, F (-x) = F x)
    (h : 𝓕 F = fun ξ => sign.scalar * G ξ) :
    𝓕 G = fun ξ => sign.scalar * F ξ := by
  sorry

/-- The full six-piece magic contour component: left legs, right legs, central leg, and vertical
ray, each with its own kernel. -/
noncomputable def sixPieceComponent (k : ℕ) (gL gR gC gRay : ℂ → ℂ) (x : V (2 * k)) : ℂ :=
  leftLegs (expKernel gL (‖x‖ ^ 2)) + rightLegs (expKernel gR (‖x‖ ^ 2))
    + centralLeg (expKernel gC (‖x‖ ^ 2)) + verticalRay (expKernel gRay (‖x‖ ^ 2))

/-- Six-piece assembly: when each piece is integrable and the four piecewise Fourier identities
exchange left with right and central with ray at a common sign, the assembled component is a
Fourier eigenfunction with that sign.  The E8 and Leech components are special cases, through
their defining formulas as six-piece contour integrals. -/
theorem fourier_sixPieceComponent {k : ℕ} (hk : 0 < k)
    (sign : MagicFunction.FourierSign) {gL gR gC gRay : ℂ → ℂ}
    (hintL : Integrable (fun x : V (2 * k) => leftLegs (expKernel gL (‖x‖ ^ 2))))
    (hintR : Integrable (fun x : V (2 * k) => rightLegs (expKernel gR (‖x‖ ^ 2))))
    (hintC : Integrable (fun x : V (2 * k) => centralLeg (expKernel gC (‖x‖ ^ 2))))
    (hintRay : Integrable (fun x : V (2 * k) => verticalRay (expKernel gRay (‖x‖ ^ 2))))
    (hLR : 𝓕 (fun x : V (2 * k) => leftLegs (expKernel gL (‖x‖ ^ 2)))
      = fun ξ : V (2 * k) => sign.scalar * rightLegs (expKernel gR (‖ξ‖ ^ 2)))
    (hRL : 𝓕 (fun x : V (2 * k) => rightLegs (expKernel gR (‖x‖ ^ 2)))
      = fun ξ : V (2 * k) => sign.scalar * leftLegs (expKernel gL (‖ξ‖ ^ 2)))
    (hCRay : 𝓕 (fun x : V (2 * k) => centralLeg (expKernel gC (‖x‖ ^ 2)))
      = fun ξ : V (2 * k) => sign.scalar * verticalRay (expKernel gRay (‖ξ‖ ^ 2)))
    (hRayC : 𝓕 (fun x : V (2 * k) => verticalRay (expKernel gRay (‖x‖ ^ 2)))
      = fun ξ : V (2 * k) => sign.scalar * centralLeg (expKernel gC (‖ξ‖ ^ 2))) :
    𝓕 (sixPieceComponent k gL gR gC gRay)
      = fun ξ : V (2 * k) => sign.scalar * sixPieceComponent k gL gR gC gRay ξ := by
  sorry

end Contour

/-! ## Layer 9: dimension-specific magic certificates and strict zero sets -/

namespace E8

/- The final Cohn–Elkies auxiliary function is not a Fourier eigenfunction.  It is the
dimension-specific linear combination below of a `+1` and a `-1` eigenfunction. -/
noncomputable def magicPlusProfile : 𝓢(ℝ, ℂ) := by
  sorry

noncomputable def magicMinusProfile : 𝓢(ℝ, ℂ) := by
  sorry

noncomputable def magicPlus : RadialSchwartzMap ℂ (V 8) ℂ :=
  MagicFunction.ofNormSq magicPlusProfile

noncomputable def magicMinus : RadialSchwartzMap ℂ (V 8) ℂ :=
  MagicFunction.ofNormSq magicMinusProfile

@[simp]
theorem magicPlus_apply (x : V 8) : magicPlus x = magicPlusProfile (‖x‖ ^ 2) :=
  MagicFunction.ofNormSq_apply _ _

@[simp]
theorem magicMinus_apply (x : V 8) : magicMinus x = magicMinusProfile (‖x‖ ^ 2) :=
  MagicFunction.ofNormSq_apply _ _

/-- Kernels of the six-piece contour presentation of the `+1` component.  Production sources are
the `MagicFunction.a` integrals `I₁`–`I₆`: `I₁/I₂` share the left kernel, `I₃/I₄` the right,
`I₅` the central, and `I₆` the ray kernel. -/
noncomputable def plusKernelLeft : ℂ → ℂ := by
  sorry

noncomputable def plusKernelRight : ℂ → ℂ := by
  sorry

noncomputable def plusKernelCentral : ℂ → ℂ := by
  sorry

noncomputable def plusKernelRay : ℂ → ℂ := by
  sorry

/-- Kernels of the six-piece contour presentation of the `-1` component.  Production sources are
the `MagicFunction.b` integrals `J₁`–`J₆`, except that the ray kernel follows Viazovska's (52),
`-2 ψ_S`: production's `J₆'` at the pin has `+2` (see `MIGRATION.md`, PR K2). -/
noncomputable def minusKernelLeft : ℂ → ℂ := by
  sorry

noncomputable def minusKernelRight : ℂ → ℂ := by
  sorry

noncomputable def minusKernelCentral : ℂ → ℂ := by
  sorry

noncomputable def minusKernelRay : ℂ → ℂ := by
  sorry

/-- Defining formula for the `+1` component: it is the six-piece contour integral of its four
kernels.  Through this formula `fourier_magicPlus` follows from the general Fourier identities of
Layer 8, so the profile cannot be implemented independently of the contour integrals. -/
theorem magicPlus_eq_sixPieceComponent (x : V 8) :
    magicPlus x =
      Contour.sixPieceComponent 4 plusKernelLeft plusKernelRight
        plusKernelCentral plusKernelRay x := by
  sorry

/-- Defining formula for the `-1` component as a six-piece contour integral. -/
theorem magicMinus_eq_sixPieceComponent (x : V 8) :
    magicMinus x =
      Contour.sixPieceComponent 4 minusKernelLeft minusKernelRight
        minusKernelCentral minusKernelRay x := by
  sorry

/-! Concrete facts needed to apply the generic contour identities to the `+1` kernels. -/

theorem plusKernels_componentIntegrable : Contour.ComponentIntegrable 4 plusKernelLeft := by
  sorry

theorem plusKernels_centralIntegrable : Contour.CentralIntegrable 4 plusKernelCentral := by
  sorry

theorem plusKernels_cont : ∀ r : ℝ, 0 ≤ r → ContinuousOn
    (fun z : ℂ => (Complex.I / z) ^ 4 * plusKernelLeft z *
      Complex.exp (Real.pi * Complex.I * (r : ℂ) * Contour.mobiusInv z))
    (segment ℝ (-1) (-1 + Complex.I) ∪ segment ℝ (-1 + Complex.I) Complex.I) := by
  sorry

theorem plusKernels_law_leftRight : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 4 * plusKernelLeft z =
      (MagicFunction.FourierSign.plus).scalar * (z ^ 2)⁻¹ *
        plusKernelRight (Contour.mobiusInv z) := by
  sorry

theorem plusKernels_closed : ∀ r : ℝ, 0 ≤ r →
    Contour.ClosedOneFormOn (Contour.scalarOneForm (Contour.expKernel plusKernelRight r))
      Contour.wedgeSet := by
  sorry

/-- The central/ray inversion law carries the negated eigenvalue; see
`Contour.fourier_centralComponent` for the orientation. -/
theorem plusKernels_law_centralRay : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 4 * plusKernelCentral z =
      -(MagicFunction.FourierSign.plus).scalar * (z ^ 2)⁻¹ *
        plusKernelRay (Contour.mobiusInv z) := by
  sorry

theorem plusKernels_rayIntegrable : ∀ r : ℝ, 0 ≤ r → IntegrableOn
    (fun t : ℝ => ‖plusKernelRay (t * Complex.I)‖ * Real.exp (-Real.pi * r * t))
    (Set.Ioi 1) := by
  sorry

theorem plusKernels_integrablePieces :
    Integrable (fun x : V 8 => Contour.leftLegs (Contour.expKernel plusKernelLeft (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 8 => Contour.rightLegs (Contour.expKernel plusKernelRight (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 8 =>
      Contour.centralLeg (Contour.expKernel plusKernelCentral (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 8 =>
      Contour.verticalRay (Contour.expKernel plusKernelRay (‖x‖ ^ 2))) := by
  sorry

/-- Continuity of the left-leg and central-leg pieces of the `+1` kernels, needed for the pointwise
Fourier inversion in `Contour.fourier_reverse`.  For `r ≥ 0` and `Im z ≥ 0`, `‖exp (π i r z)‖ ≤ 1`,
so continuity in `r = ‖x‖ ^ 2` follows by dominated convergence with a dominating function
independent of `r`, including at `x = 0`.  On the left legs the kernel is continuous on the compact
legs, by `plusKernels_cont` at `r = 0` since `z ≠ 0` there.  On the central leg,
`plusKernels_centralIntegrable` has integrable slices for almost every `x₀`; choose one such `x₀`
(not necessarily `0`).  Since `exp (-π ‖x₀‖ ^ 2 t) ≥ exp (-π ‖x₀‖ ^ 2) > 0` for `0 < t ≤ 1`, the
kernel itself is integrable along `(0, i]`, which gives the dominating function. -/
theorem plusKernels_continuousPieces :
    Continuous (fun x : V 8 =>
      Contour.leftLegs (Contour.expKernel plusKernelLeft (‖x‖ ^ 2))) ∧
    Continuous (fun x : V 8 =>
      Contour.centralLeg (Contour.expKernel plusKernelCentral (‖x‖ ^ 2))) := by
  sorry

/-- Contour Fourier identity for the `+1` kernels: an application of the generic identities with
no independent analytic content. -/
theorem fourier_sixPiece_plus :
    𝓕 (Contour.sixPieceComponent 4 plusKernelLeft plusKernelRight plusKernelCentral
        plusKernelRay)
      = fun ξ : V 8 => (MagicFunction.FourierSign.plus).scalar *
          Contour.sixPieceComponent 4 plusKernelLeft plusKernelRight plusKernelCentral
            plusKernelRay ξ := by
  obtain ⟨hL, hR, hC, hRay⟩ := plusKernels_integrablePieces
  obtain ⟨hLc, hCc⟩ := plusKernels_continuousPieces
  have hLR := Contour.fourier_leftComponent (k := 4) (by norm_num) .plus
    plusKernels_componentIntegrable plusKernels_cont plusKernels_law_leftRight
    plusKernels_closed
  have hCRay := Contour.fourier_centralComponent (k := 4) (by norm_num) .plus
    plusKernels_centralIntegrable plusKernels_rayIntegrable plusKernels_law_centralRay
  have hRL := Contour.fourier_reverse .plus hL hR hLc (fun x => by simp) hLR
  have hRayC := Contour.fourier_reverse .plus hC hRay hCc (fun x => by simp) hCRay
  exact Contour.fourier_sixPieceComponent (by norm_num) .plus hL hR hC hRay hLR hRL hCRay hRayC

/-! Concrete facts needed to apply the generic contour identities to the `-1` kernels. -/

theorem minusKernels_componentIntegrable : Contour.ComponentIntegrable 4 minusKernelLeft := by
  sorry

theorem minusKernels_centralIntegrable : Contour.CentralIntegrable 4 minusKernelCentral := by
  sorry

theorem minusKernels_cont : ∀ r : ℝ, 0 ≤ r → ContinuousOn
    (fun z : ℂ => (Complex.I / z) ^ 4 * minusKernelLeft z *
      Complex.exp (Real.pi * Complex.I * (r : ℂ) * Contour.mobiusInv z))
    (segment ℝ (-1) (-1 + Complex.I) ∪ segment ℝ (-1 + Complex.I) Complex.I) := by
  sorry

theorem minusKernels_law_leftRight : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 4 * minusKernelLeft z =
      (MagicFunction.FourierSign.minus).scalar * (z ^ 2)⁻¹ *
        minusKernelRight (Contour.mobiusInv z) := by
  sorry

theorem minusKernels_closed : ∀ r : ℝ, 0 ≤ r →
    Contour.ClosedOneFormOn (Contour.scalarOneForm (Contour.expKernel minusKernelRight r))
      Contour.wedgeSet := by
  sorry

/-- The central/ray inversion law carries the negated eigenvalue; see
`Contour.fourier_centralComponent` for the orientation. -/
theorem minusKernels_law_centralRay : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 4 * minusKernelCentral z =
      -(MagicFunction.FourierSign.minus).scalar * (z ^ 2)⁻¹ *
        minusKernelRay (Contour.mobiusInv z) := by
  sorry

theorem minusKernels_rayIntegrable : ∀ r : ℝ, 0 ≤ r → IntegrableOn
    (fun t : ℝ => ‖minusKernelRay (t * Complex.I)‖ * Real.exp (-Real.pi * r * t))
    (Set.Ioi 1) := by
  sorry

theorem minusKernels_integrablePieces :
    Integrable (fun x : V 8 => Contour.leftLegs (Contour.expKernel minusKernelLeft (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 8 =>
      Contour.rightLegs (Contour.expKernel minusKernelRight (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 8 =>
      Contour.centralLeg (Contour.expKernel minusKernelCentral (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 8 =>
      Contour.verticalRay (Contour.expKernel minusKernelRay (‖x‖ ^ 2))) := by
  sorry

/-- Continuity of the left-leg and central-leg pieces of the `-1` kernels, needed for the pointwise
Fourier inversion in `Contour.fourier_reverse`.  For `r ≥ 0` and `Im z ≥ 0`, `‖exp (π i r z)‖ ≤ 1`,
so continuity in `r = ‖x‖ ^ 2` follows by dominated convergence with a dominating function
independent of `r`, including at `x = 0`.  On the left legs the kernel is continuous on the compact
legs, by `minusKernels_cont` at `r = 0` since `z ≠ 0` there.  On the central leg,
`minusKernels_centralIntegrable` has integrable slices for almost every `x₀`; choose one such `x₀`
(not necessarily `0`).  Since `exp (-π ‖x₀‖ ^ 2 t) ≥ exp (-π ‖x₀‖ ^ 2) > 0` for `0 < t ≤ 1`, the
kernel itself is integrable along `(0, i]`, which gives the dominating function. -/
theorem minusKernels_continuousPieces :
    Continuous (fun x : V 8 =>
      Contour.leftLegs (Contour.expKernel minusKernelLeft (‖x‖ ^ 2))) ∧
    Continuous (fun x : V 8 =>
      Contour.centralLeg (Contour.expKernel minusKernelCentral (‖x‖ ^ 2))) := by
  sorry

/-- Contour Fourier identity for the `-1` kernels. -/
theorem fourier_sixPiece_minus :
    𝓕 (Contour.sixPieceComponent 4 minusKernelLeft minusKernelRight minusKernelCentral
        minusKernelRay)
      = fun ξ : V 8 => (MagicFunction.FourierSign.minus).scalar *
          Contour.sixPieceComponent 4 minusKernelLeft minusKernelRight minusKernelCentral
            minusKernelRay ξ := by
  obtain ⟨hL, hR, hC, hRay⟩ := minusKernels_integrablePieces
  obtain ⟨hLc, hCc⟩ := minusKernels_continuousPieces
  have hLR := Contour.fourier_leftComponent (k := 4) (by norm_num) .minus
    minusKernels_componentIntegrable minusKernels_cont minusKernels_law_leftRight
    minusKernels_closed
  have hCRay := Contour.fourier_centralComponent (k := 4) (by norm_num) .minus
    minusKernels_centralIntegrable minusKernels_rayIntegrable minusKernels_law_centralRay
  have hRL := Contour.fourier_reverse .minus hL hR hLc (fun x => by simp) hLR
  have hRayC := Contour.fourier_reverse .minus hC hRay hCc (fun x => by simp) hCRay
  exact Contour.fourier_sixPieceComponent (by norm_num) .minus hL hR hC hRay hLR hRL hCRay hRayC

/-- The `+1` component is a Fourier eigenfunction with eigenvalue `1`.  The proof only combines
the defining formula, the agreement of the Fourier transform of a Schwartz function with the
Fourier integral of the underlying function, and the contour Fourier identity. -/
theorem fourier_magicPlus :
    𝓕 (magicPlus : 𝓢(V 8, ℂ)) = (magicPlus : 𝓢(V 8, ℂ)) := by
  have hchar : ⇑((magicPlus : 𝓢(V 8, ℂ))) =
      Contour.sixPieceComponent 4 plusKernelLeft plusKernelRight plusKernelCentral
        plusKernelRay := by
    funext x
    rw [SphereCeti.Pinned.RadialSchwartzMap.coe_coe]
    exact magicPlus_eq_sixPieceComponent x
  ext ξ
  calc (𝓕 (magicPlus : 𝓢(V 8, ℂ))) ξ
      = 𝓕 ((magicPlus : 𝓢(V 8, ℂ)) : V 8 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe _) ξ
    _ = (fun ξ' : V 8 => (MagicFunction.FourierSign.plus).scalar *
          Contour.sixPieceComponent 4 plusKernelLeft plusKernelRight plusKernelCentral
            plusKernelRay ξ') ξ := by rw [hchar, fourier_sixPiece_plus]
    _ = (magicPlus : 𝓢(V 8, ℂ)) ξ := by
        simp only [MagicFunction.FourierSign.scalar_plus, one_mul, ← hchar]

/-- The `-1` component is a Fourier eigenfunction with eigenvalue `-1`, by the same argument. -/
theorem fourier_magicMinus :
    𝓕 (magicMinus : 𝓢(V 8, ℂ)) = -(magicMinus : 𝓢(V 8, ℂ)) := by
  have hchar : ⇑((magicMinus : 𝓢(V 8, ℂ))) =
      Contour.sixPieceComponent 4 minusKernelLeft minusKernelRight minusKernelCentral
        minusKernelRay := by
    funext x
    rw [SphereCeti.Pinned.RadialSchwartzMap.coe_coe]
    exact magicMinus_eq_sixPieceComponent x
  ext ξ
  calc (𝓕 (magicMinus : 𝓢(V 8, ℂ))) ξ
      = 𝓕 ((magicMinus : 𝓢(V 8, ℂ)) : V 8 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe _) ξ
    _ = (fun ξ' : V 8 => (MagicFunction.FourierSign.minus).scalar *
          Contour.sixPieceComponent 4 minusKernelLeft minusKernelRight minusKernelCentral
            minusKernelRay ξ') ξ := by rw [hchar, fourier_sixPiece_minus]
    _ = (-(magicMinus : 𝓢(V 8, ℂ))) ξ := by
        simp only [MagicFunction.FourierSign.scalar_minus, neg_one_mul, ← hchar, neg_apply]

/-- Viazovska's E8 auxiliary function as a norm-squared profile,
`g = (πi/8640) a - (i/(240π)) b`, with `a = magicPlus` and `b = magicMinus` defined by the contour
convention of arXiv:1603.04246, (52).

Sign convention.  Theorem 4 of the paper prints `+` before the `b` term, consistently with its
(58) but not with (52)–(53).  For `r > √2`, (53) gives the `ψ_I` integral in `b` the prefactor
`-4i sin²(πr²/2)`; multiplied by `-i/(240π)` this is `-1/(60π) sin²(πr²/2)`, which is exactly the
`ψ_I` coefficient `(π/2160)(-36/π²)` of `A(t)` in (62).  So `-` is the sign that makes this `g`
the function of (62), with `g ≤ 0` beyond `√2`.  With `b` fixed, the other sign gives `ĝ`
instead: the two share the shell zero set, but their sign inequalities and first-shell zero
orders differ.  Sphere-Packing-Lean #504 makes the same correction (together with the sign of
`J₆`) and checks it numerically at `‖x‖² = 3`. -/
noncomputable def magicProfile : 𝓢(ℝ, ℂ) :=
  (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlusProfile -
    (Complex.I / (240 * (Real.pi : ℂ))) • magicMinusProfile

/-- Viazovska's E8 auxiliary function `g`, with the sign convention of `magicProfile`. -/
noncomputable def magic : RadialSchwartzMap ℂ (V 8) ℂ :=
  MagicFunction.ofNormSq magicProfile

@[simp]
theorem magic_apply (x : V 8) : magic x = magicProfile (‖x‖ ^ 2) :=
  MagicFunction.ofNormSq_apply _ _

/-- Norm-squared profile of the distinct Fourier transform. -/
noncomputable def fourierMagicProfile : 𝓢(ℝ, ℂ) :=
  (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlusProfile +
    (Complex.I / (240 * (Real.pi : ℂ))) • magicMinusProfile

/-- Fourier transform of the final auxiliary function, with the minus component sign reversed. -/
theorem fourier_magic : 𝓕 (magic : 𝓢(V 8, ℂ)) =
    (((Real.pi : ℂ) * Complex.I) / 8640) • (magicPlus : 𝓢(V 8, ℂ)) +
      (Complex.I / (240 * (Real.pi : ℂ))) • (magicMinus : 𝓢(V 8, ℂ)) := by
  sorry

@[simp]
theorem fourier_magic_apply_profile (x : V 8) :
    𝓕 (magic : 𝓢(V 8, ℂ)) x = fourierMagicProfile (‖x‖ ^ 2) := by
  sorry

/-- Exact direct-side zeros outside the origin, including inside the threshold `√2`: Viazovska,
arXiv:1603.04246, Theorems 3 and 4, assert nonvanishing of the auxiliary function `g` away from
the shell radii (for the sign convention of `g`, see `magicProfile`).  Absence of
extraneous zeros is the input needed for periodic uniqueness, not merely for optimal density;
uniqueness itself uses only distances at least the separation. -/
theorem magic_zero_iff {x : V 8} (hx : x ≠ 0) :
    magic x = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ ‖x‖ ^ 2 = 2 * n := by
  sorry

/-- The Fourier-side zeros outside the origin are exactly the E8 shell radii. -/
theorem fourier_magic_zero_iff {x : V 8} (hx : x ≠ 0) :
    𝓕 (magic : 𝓢(V 8, ℂ)) x = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ ‖x‖ ^ 2 = 2 * n := by
  sorry

/-- Direct-side nonpositivity beyond the packing threshold. -/
theorem magic_re_nonpos_of_sqrtTwo_le_norm {x : V 8} (hx : Real.sqrt 2 ≤ ‖x‖) :
    (magic x).re ≤ 0 := by
  sorry

/-- Strict negativity away from the shell zeros. -/
theorem magic_re_lt_zero_of_sqrtTwo_le_norm_of_not_shell {x : V 8}
    (hx : Real.sqrt 2 ≤ ‖x‖)
    (hnot : ¬∃ n : ℕ, 1 ≤ n ∧ ‖x‖ ^ 2 = 2 * n) :
    (magic x).re < 0 := by
  sorry

/-- Fourier-side nonnegativity. -/
theorem fourier_magic_re_nonneg (x : V 8) :
    0 ≤ (𝓕 (magic : 𝓢(V 8, ℂ)) x).re := by
  sorry

/-- Fourier-side strict positivity away from the shell zeros. -/
theorem fourier_magic_re_pos_of_not_shell {x : V 8}
    (hnot : ¬∃ n : ℕ, 1 ≤ n ∧ ‖x‖ ^ 2 = 2 * n) :
    0 < (𝓕 (magic : 𝓢(V 8, ℂ)) x).re := by
  sorry

/-- The final direct auxiliary function is real-valued. -/
theorem magic_im_eq_zero (x : V 8) : (magic x).im = 0 := by
  sorry

/-- The distinct Fourier transform is also real-valued. -/
theorem fourier_magic_im_eq_zero (x : V 8) :
    (𝓕 (magic : 𝓢(V 8, ℂ)) x).im = 0 := by
  sorry

/-- The threshold shell is a simple direct-side zero. -/
theorem magicProfile_exactZeroOrder_at_firstShell :
    MagicFunction.HasExactZeroOrder magicProfile 2 1 := by
  sorry

/-- Every later direct-side shell is a double zero. -/
theorem magicProfile_exactZeroOrder_at_laterShell (n : ℕ) (hn : 2 ≤ n) :
    MagicFunction.HasExactZeroOrder magicProfile (2 * n) 2 := by
  sorry

/-- Every nonzero E8 shell is a double Fourier-side zero. -/
theorem fourierMagicProfile_exactZeroOrder (n : ℕ) (hn : 1 ≤ n) :
    MagicFunction.HasExactZeroOrder fourierMagicProfile (2 * n) 2 := by
  sorry

/-! #### Milestone 1: optimality from the weak signs

The three statements below, with the weak signs `magic_re_nonpos_of_sqrtTwo_le_norm` and
`fourier_magic_re_nonneg`, bound the packing constant through
`CohnElkies.constant_le_volume_ball_of_re_eq`, as the `example` after them checks.  None of them
evaluates the `+1` component, and none needs reality, exact zero sets, strict signs, or the exact
normalization `certificate_normalized`, which implies the second. -/

/-- The `-1` component vanishes on every nonzero E8 shell.  The library proves the shells `n ≥ 2`
from the Laplace representation and its sine-squared factor
(`SphereCeti.E8.magicMinusProfile_two_mul_nat_eq_zero`); the first shell, squared radius `2`, is
the remaining case. -/
theorem magicMinusProfile_two_mul_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    magicMinusProfile (2 * n) = 0 := by
  sorry

/-- Equality of the auxiliary function and its Fourier transform at zero, without evaluating the
`+1` component: `magic = A - B` and `𝓕 magic = A + B` for `A = (πi / 8640) • magicPlus` and
`B = (i / (240π)) • magicMinus`, with `𝓕 B = -B` by `fourier_magicMinus` and `B` vanishing on the
nonzero vectors of the unimodular E8 lattice by `magicMinusProfile_two_mul_eq_zero`; then apply
`CohnElkies.apply_zero_eq_fourier_apply_zero_of_minusPart`. -/
theorem magic_zero_eq_fourier_magic_zero : magic 0 = 𝓕 (magic : 𝓢(V 8, ℂ)) 0 := by
  sorry

/-- Nontriviality at zero.  If `Re 𝓕 magic` vanished identically, evenness and Fourier inversion
would make `Re magic` vanish identically, whereas `Re (𝓕 magic - magic) = 2 Re B` is nonzero at
squared radius `3`, where the library's `SphereCeti.E8.magicMinusProfile_im_neg_iff` gives a
negative imaginary part of the `-1` profile.  So `Re 𝓕 magic` is positive somewhere,
`SchwartzMap.re_apply_zero_pos_of_fourier_nonneg` gives `0 < Re magic 0`, and
`magic_zero_eq_fourier_magic_zero` moves the value to the Fourier side.  The strict sign
`fourier_magic_re_pos_of_not_shell` is stronger. -/
theorem fourier_magic_re_zero_pos : 0 < (𝓕 (magic : 𝓢(V 8, ℂ)) 0).re := by
  sorry

/-- Check that milestone 1 composes: the weak signs and the three statements above bound the
packing constant by the volume of a ball of radius `√2 / 2`, which is the density of the E8
packing at covolume one. -/
example : SpherePackingConstant 8 ≤ volume (ball (0 : V 8) (Real.sqrt 2 / 2)) :=
  CohnElkies.constant_le_volume_ball_of_re_eq (d := 8) (by norm_num)
    (Real.sqrt_pos.2 (by norm_num)) magic (fun _ hx => magic_re_nonpos_of_sqrtTwo_le_norm hx)
    fourier_magic_re_nonneg (congrArg Complex.re magic_zero_eq_fourier_magic_zero)
    fourier_magic_re_zero_pos

/-- With TauCeti's `ω₈ = π ^ 4 / 24` (`unitBallVolume_eight`), the same bound is the constant of
`spherePackingConstant_eight`.  This upper bound needs neither the E8 packing nor its density. -/
example : SpherePackingConstant 8 ≤ ENNReal.ofReal (Real.pi ^ 4 / 384) := by
  refine (CohnElkies.constant_le_volume_ball_of_re_eq (d := 8) (by norm_num)
    (Real.sqrt_pos.2 (by norm_num)) magic (fun _ hx => magic_re_nonpos_of_sqrtTwo_le_norm hx)
    fourier_magic_re_nonneg (congrArg Complex.re magic_zero_eq_fourier_magic_zero)
    fourier_magic_re_zero_pos).trans_eq ?_
  rw [TauCeti.volume_ball_eq_unitBallVolume_mul _ (by positivity), finrank_euclideanSpace_fin,
    TauCeti.unitBallVolume_eight, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow, show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Normalized Cohn–Elkies certificate. -/
@[expose] noncomputable def certificate : CohnElkies.Certificate 8 (Real.sqrt 2) :=
  CohnElkies.Certificate.ofRadial (Real.sqrt_pos.2 (by norm_num)) magic
    magic_im_eq_zero fourier_magic_im_eq_zero
    (fun _ hx => magic_re_nonpos_of_sqrtTwo_le_norm hx) fourier_magic_re_nonneg
    (fourier_magic_re_pos_of_not_shell (by
      rintro ⟨n, hn, hnorm⟩
      norm_num at hnorm
      omega))

@[simp]
theorem certificate_f : certificate.f = (magic : 𝓢(V 8, ℂ)) := by
  simp [certificate]

@[simp]
theorem certificate_normalized : certificate.IsNormalized := by
  sorry

/-- The exact shell zeros make the certificate sharp on the E8 lattice. -/
theorem certificate_isSharpForLattice : certificate.IsSharpForLattice lattice := by
  sorry

/-- The certificate bound equals the E8 density through lattice sharpness. -/
theorem certificate_bound_eq_density : certificate.bound = packing.density := by
  sorry

/-- Density optimality. -/
theorem isOptimal : SpherePackingConstant 8 = packing.density := by
  sorry

end E8

namespace Leech

/- The final Leech auxiliary function is the exact linear combination of the two Fourier
eigencomponents constructed in Sections 2 and 3 of Cohn–Kumar–Miller–Radchenko–Viazovska. -/
noncomputable def magicPlusProfile : 𝓢(ℝ, ℂ) := by
  sorry

noncomputable def magicMinusProfile : 𝓢(ℝ, ℂ) := by
  sorry

noncomputable def magicPlus : RadialSchwartzMap ℂ (V 24) ℂ :=
  MagicFunction.ofNormSq magicPlusProfile

noncomputable def magicMinus : RadialSchwartzMap ℂ (V 24) ℂ :=
  MagicFunction.ofNormSq magicMinusProfile

@[simp]
theorem magicPlus_apply (x : V 24) : magicPlus x = magicPlusProfile (‖x‖ ^ 2) :=
  MagicFunction.ofNormSq_apply _ _

@[simp]
theorem magicMinus_apply (x : V 24) : magicMinus x = magicMinusProfile (‖x‖ ^ 2) :=
  MagicFunction.ofNormSq_apply _ _

/-- Kernels of the six-piece contour presentation of the dimension-24 `+1` component. -/
noncomputable def plusKernelLeft : ℂ → ℂ := by
  sorry

noncomputable def plusKernelRight : ℂ → ℂ := by
  sorry

noncomputable def plusKernelCentral : ℂ → ℂ := by
  sorry

noncomputable def plusKernelRay : ℂ → ℂ := by
  sorry

/-- Kernels of the six-piece contour presentation of the dimension-24 `-1` component. -/
noncomputable def minusKernelLeft : ℂ → ℂ := by
  sorry

noncomputable def minusKernelRight : ℂ → ℂ := by
  sorry

noncomputable def minusKernelCentral : ℂ → ℂ := by
  sorry

noncomputable def minusKernelRay : ℂ → ℂ := by
  sorry

/-- Defining formula for the dimension-24 `+1` component as a six-piece contour integral. -/
theorem magicPlus_eq_sixPieceComponent (x : V 24) :
    magicPlus x =
      Contour.sixPieceComponent 12 plusKernelLeft plusKernelRight
        plusKernelCentral plusKernelRay x := by
  sorry

/-- Defining formula for the dimension-24 `-1` component as a six-piece contour integral. -/
theorem magicMinus_eq_sixPieceComponent (x : V 24) :
    magicMinus x =
      Contour.sixPieceComponent 12 minusKernelLeft minusKernelRight
        minusKernelCentral minusKernelRay x := by
  sorry

/-! Concrete facts needed to apply the generic contour identities to the dimension-24 kernels. -/

theorem plusKernels_componentIntegrable : Contour.ComponentIntegrable 12 plusKernelLeft := by
  sorry

theorem plusKernels_centralIntegrable : Contour.CentralIntegrable 12 plusKernelCentral := by
  sorry

theorem plusKernels_cont : ∀ r : ℝ, 0 ≤ r → ContinuousOn
    (fun z : ℂ => (Complex.I / z) ^ 12 * plusKernelLeft z *
      Complex.exp (Real.pi * Complex.I * (r : ℂ) * Contour.mobiusInv z))
    (segment ℝ (-1) (-1 + Complex.I) ∪ segment ℝ (-1 + Complex.I) Complex.I) := by
  sorry

theorem plusKernels_law_leftRight : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 12 * plusKernelLeft z =
      (MagicFunction.FourierSign.plus).scalar * (z ^ 2)⁻¹ *
        plusKernelRight (Contour.mobiusInv z) := by
  sorry

theorem plusKernels_closed : ∀ r : ℝ, 0 ≤ r →
    Contour.ClosedOneFormOn (Contour.scalarOneForm (Contour.expKernel plusKernelRight r))
      Contour.wedgeSet := by
  sorry

/-- The central/ray inversion law carries the negated eigenvalue; see
`Contour.fourier_centralComponent` for the orientation. -/
theorem plusKernels_law_centralRay : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 12 * plusKernelCentral z =
      -(MagicFunction.FourierSign.plus).scalar * (z ^ 2)⁻¹ *
        plusKernelRay (Contour.mobiusInv z) := by
  sorry

theorem plusKernels_rayIntegrable : ∀ r : ℝ, 0 ≤ r → IntegrableOn
    (fun t : ℝ => ‖plusKernelRay (t * Complex.I)‖ * Real.exp (-Real.pi * r * t))
    (Set.Ioi 1) := by
  sorry

theorem plusKernels_integrablePieces :
    Integrable (fun x : V 24 => Contour.leftLegs (Contour.expKernel plusKernelLeft (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 24 =>
      Contour.rightLegs (Contour.expKernel plusKernelRight (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 24 =>
      Contour.centralLeg (Contour.expKernel plusKernelCentral (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 24 =>
      Contour.verticalRay (Contour.expKernel plusKernelRay (‖x‖ ^ 2))) := by
  sorry

/-- Continuity of the left-leg and central-leg pieces of the `+1` kernels, needed for
the pointwise Fourier inversion in `Contour.fourier_reverse`.  For `r ≥ 0` and `Im z ≥ 0`,
`‖exp (π i r z)‖ ≤ 1`, so continuity in `r = ‖x‖ ^ 2` follows by dominated convergence with a
dominating function independent of `r`, including at `x = 0`.  On the left legs the kernel is
continuous on the compact legs, by `plusKernels_cont` at `r = 0` since `z ≠ 0` there.  On the
central leg, `plusKernels_centralIntegrable` has integrable slices for almost every `x₀`; choose
one such `x₀` (not necessarily `0`).  Since `exp (-π ‖x₀‖ ^ 2 t) ≥ exp (-π ‖x₀‖ ^ 2) > 0` for
`0 < t ≤ 1`, the kernel itself is integrable along `(0, i]`, which gives the dominating function. -/
theorem plusKernels_continuousPieces :
    Continuous (fun x : V 24 =>
      Contour.leftLegs (Contour.expKernel plusKernelLeft (‖x‖ ^ 2))) ∧
    Continuous (fun x : V 24 =>
      Contour.centralLeg (Contour.expKernel plusKernelCentral (‖x‖ ^ 2))) := by
  sorry

/-- Contour Fourier identity for the dimension-24 `+1` kernels. -/
theorem fourier_sixPiece_plus :
    𝓕 (Contour.sixPieceComponent 12 plusKernelLeft plusKernelRight plusKernelCentral
        plusKernelRay)
      = fun ξ : V 24 => (MagicFunction.FourierSign.plus).scalar *
          Contour.sixPieceComponent 12 plusKernelLeft plusKernelRight plusKernelCentral
            plusKernelRay ξ := by
  obtain ⟨hL, hR, hC, hRay⟩ := plusKernels_integrablePieces
  obtain ⟨hLc, hCc⟩ := plusKernels_continuousPieces
  have hLR := Contour.fourier_leftComponent (k := 12) (by norm_num) .plus
    plusKernels_componentIntegrable plusKernels_cont plusKernels_law_leftRight
    plusKernels_closed
  have hCRay := Contour.fourier_centralComponent (k := 12) (by norm_num) .plus
    plusKernels_centralIntegrable plusKernels_rayIntegrable plusKernels_law_centralRay
  have hRL := Contour.fourier_reverse .plus hL hR hLc (fun x => by simp) hLR
  have hRayC := Contour.fourier_reverse .plus hC hRay hCc (fun x => by simp) hCRay
  exact Contour.fourier_sixPieceComponent (by norm_num) .plus hL hR hC hRay hLR hRL hCRay hRayC

theorem minusKernels_componentIntegrable : Contour.ComponentIntegrable 12 minusKernelLeft := by
  sorry

theorem minusKernels_centralIntegrable : Contour.CentralIntegrable 12 minusKernelCentral := by
  sorry

theorem minusKernels_cont : ∀ r : ℝ, 0 ≤ r → ContinuousOn
    (fun z : ℂ => (Complex.I / z) ^ 12 * minusKernelLeft z *
      Complex.exp (Real.pi * Complex.I * (r : ℂ) * Contour.mobiusInv z))
    (segment ℝ (-1) (-1 + Complex.I) ∪ segment ℝ (-1 + Complex.I) Complex.I) := by
  sorry

theorem minusKernels_law_leftRight : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 12 * minusKernelLeft z =
      (MagicFunction.FourierSign.minus).scalar * (z ^ 2)⁻¹ *
        minusKernelRight (Contour.mobiusInv z) := by
  sorry

theorem minusKernels_closed : ∀ r : ℝ, 0 ≤ r →
    Contour.ClosedOneFormOn (Contour.scalarOneForm (Contour.expKernel minusKernelRight r))
      Contour.wedgeSet := by
  sorry

/-- The central/ray inversion law carries the negated eigenvalue; see
`Contour.fourier_centralComponent` for the orientation. -/
theorem minusKernels_law_centralRay : ∀ z : ℂ, 0 < z.im →
    (Complex.I / z) ^ 12 * minusKernelCentral z =
      -(MagicFunction.FourierSign.minus).scalar * (z ^ 2)⁻¹ *
        minusKernelRay (Contour.mobiusInv z) := by
  sorry

theorem minusKernels_rayIntegrable : ∀ r : ℝ, 0 ≤ r → IntegrableOn
    (fun t : ℝ => ‖minusKernelRay (t * Complex.I)‖ * Real.exp (-Real.pi * r * t))
    (Set.Ioi 1) := by
  sorry

theorem minusKernels_integrablePieces :
    Integrable (fun x : V 24 =>
      Contour.leftLegs (Contour.expKernel minusKernelLeft (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 24 =>
      Contour.rightLegs (Contour.expKernel minusKernelRight (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 24 =>
      Contour.centralLeg (Contour.expKernel minusKernelCentral (‖x‖ ^ 2))) ∧
    Integrable (fun x : V 24 =>
      Contour.verticalRay (Contour.expKernel minusKernelRay (‖x‖ ^ 2))) := by
  sorry

/-- Continuity of the left-leg and central-leg pieces of the `-1` kernels, needed for
the pointwise Fourier inversion in `Contour.fourier_reverse`.  For `r ≥ 0` and `Im z ≥ 0`,
`‖exp (π i r z)‖ ≤ 1`, so continuity in `r = ‖x‖ ^ 2` follows by dominated convergence with a
dominating function independent of `r`, including at `x = 0`.  On the left legs the kernel is
continuous on the compact legs, by `minusKernels_cont` at `r = 0` since `z ≠ 0` there.  On the
central leg, `minusKernels_centralIntegrable` has integrable slices for almost every `x₀`; choose
one such `x₀` (not necessarily `0`).  Since `exp (-π ‖x₀‖ ^ 2 t) ≥ exp (-π ‖x₀‖ ^ 2) > 0` for
`0 < t ≤ 1`, the kernel itself is integrable along `(0, i]`, which gives the dominating function. -/
theorem minusKernels_continuousPieces :
    Continuous (fun x : V 24 =>
      Contour.leftLegs (Contour.expKernel minusKernelLeft (‖x‖ ^ 2))) ∧
    Continuous (fun x : V 24 =>
      Contour.centralLeg (Contour.expKernel minusKernelCentral (‖x‖ ^ 2))) := by
  sorry

/-- Contour Fourier identity for the dimension-24 `-1` kernels. -/
theorem fourier_sixPiece_minus :
    𝓕 (Contour.sixPieceComponent 12 minusKernelLeft minusKernelRight minusKernelCentral
        minusKernelRay)
      = fun ξ : V 24 => (MagicFunction.FourierSign.minus).scalar *
          Contour.sixPieceComponent 12 minusKernelLeft minusKernelRight minusKernelCentral
            minusKernelRay ξ := by
  obtain ⟨hL, hR, hC, hRay⟩ := minusKernels_integrablePieces
  obtain ⟨hLc, hCc⟩ := minusKernels_continuousPieces
  have hLR := Contour.fourier_leftComponent (k := 12) (by norm_num) .minus
    minusKernels_componentIntegrable minusKernels_cont minusKernels_law_leftRight
    minusKernels_closed
  have hCRay := Contour.fourier_centralComponent (k := 12) (by norm_num) .minus
    minusKernels_centralIntegrable minusKernels_rayIntegrable minusKernels_law_centralRay
  have hRL := Contour.fourier_reverse .minus hL hR hLc (fun x => by simp) hLR
  have hRayC := Contour.fourier_reverse .minus hC hRay hCc (fun x => by simp) hCRay
  exact Contour.fourier_sixPieceComponent (by norm_num) .minus hL hR hC hRay hLR hRL hCRay hRayC

/-- The dimension-24 `+1` component is a Fourier eigenfunction with eigenvalue `1`.  The proof
only combines the defining formula and the contour Fourier identity. -/
theorem fourier_magicPlus :
    𝓕 (magicPlus : 𝓢(V 24, ℂ)) = (magicPlus : 𝓢(V 24, ℂ)) := by
  have hchar : ((magicPlus : 𝓢(V 24, ℂ)) : V 24 → ℂ) =
      Contour.sixPieceComponent 12 plusKernelLeft plusKernelRight plusKernelCentral
        plusKernelRay := by
    funext x
    rw [SphereCeti.Pinned.RadialSchwartzMap.coe_coe]
    exact magicPlus_eq_sixPieceComponent x
  ext ξ
  calc (𝓕 (magicPlus : 𝓢(V 24, ℂ))) ξ
      = 𝓕 ((magicPlus : 𝓢(V 24, ℂ)) : V 24 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe _) ξ
    _ = (fun ξ' : V 24 => (MagicFunction.FourierSign.plus).scalar *
          Contour.sixPieceComponent 12 plusKernelLeft plusKernelRight plusKernelCentral
            plusKernelRay ξ') ξ := by rw [hchar, fourier_sixPiece_plus]
    _ = (magicPlus : 𝓢(V 24, ℂ)) ξ := by
        simp only [MagicFunction.FourierSign.scalar_plus, one_mul, ← hchar]

/-- The dimension-24 `-1` component is a Fourier eigenfunction with eigenvalue `-1`, by the same
argument. -/
theorem fourier_magicMinus :
    𝓕 (magicMinus : 𝓢(V 24, ℂ)) = -(magicMinus : 𝓢(V 24, ℂ)) := by
  have hchar : ((magicMinus : 𝓢(V 24, ℂ)) : V 24 → ℂ) =
      Contour.sixPieceComponent 12 minusKernelLeft minusKernelRight minusKernelCentral
        minusKernelRay := by
    funext x
    rw [SphereCeti.Pinned.RadialSchwartzMap.coe_coe]
    exact magicMinus_eq_sixPieceComponent x
  ext ξ
  calc (𝓕 (magicMinus : 𝓢(V 24, ℂ))) ξ
      = 𝓕 ((magicMinus : 𝓢(V 24, ℂ)) : V 24 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe _) ξ
    _ = (fun ξ' : V 24 => (MagicFunction.FourierSign.minus).scalar *
          Contour.sixPieceComponent 12 minusKernelLeft minusKernelRight minusKernelCentral
            minusKernelRay ξ') ξ := by rw [hchar, fourier_sixPiece_minus]
    _ = (-(magicMinus : 𝓢(V 24, ℂ))) ξ := by
        simp only [MagicFunction.FourierSign.scalar_minus, neg_one_mul, ← hchar, neg_apply]

/-- The dimension-24 norm-squared profile with the coefficients from the published proof. -/
noncomputable def magicProfile : 𝓢(ℝ, ℂ) :=
  (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlusProfile -
    (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinusProfile

/-- The dimension-24 auxiliary function, with the coefficients from the published proof. -/
noncomputable def magic : RadialSchwartzMap ℂ (V 24) ℂ :=
  MagicFunction.ofNormSq magicProfile

@[simp]
theorem magic_apply (x : V 24) : magic x = magicProfile (‖x‖ ^ 2) :=
  MagicFunction.ofNormSq_apply _ _

/-- Norm-squared profile of the distinct Fourier transform. -/
noncomputable def fourierMagicProfile : 𝓢(ℝ, ℂ) :=
  (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlusProfile +
    (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinusProfile

/-- Fourier transform of the final auxiliary function, with the minus component sign reversed. -/
theorem fourier_magic : 𝓕 (magic : 𝓢(V 24, ℂ)) =
    (-((Real.pi : ℂ) * Complex.I) / 113218560) • (magicPlus : 𝓢(V 24, ℂ)) +
      (Complex.I / (262080 * (Real.pi : ℂ))) • (magicMinus : 𝓢(V 24, ℂ)) := by
  sorry

@[simp]
theorem fourier_magic_apply_profile (x : V 24) :
    𝓕 (magic : 𝓢(V 24, ℂ)) x = fourierMagicProfile (‖x‖ ^ 2) := by
  sorry

/-- Exact direct-side zero set beyond the packing threshold: squared norms `2n` for `n ≥ 2`.
Cohn–Kumar–Miller–Radchenko–Viazovska (arXiv:1603.06518, Section 4) prove that the function has
no roots `r > 2` other than `r = √(2k)`; they do not treat `0 < r < 2`, and the rigidity argument
uses only distances at least the separation `2`.  This is a scope restriction to the source, not a
claim that the interior has zeros. -/
theorem magic_zero_iff_of_two_le_norm {x : V 24} (hx : 2 ≤ ‖x‖) :
    magic x = 0 ↔ ∃ n : ℕ, 2 ≤ n ∧ ‖x‖ ^ 2 = 2 * n := by
  sorry

/-- The Fourier-side zeros outside the origin are exactly the Leech shell radii.  This statement
stays global: dual frequencies need not satisfy the packing separation. -/
theorem fourier_magic_zero_iff {x : V 24} (hx : x ≠ 0) :
    𝓕 (magic : 𝓢(V 24, ℂ)) x = 0 ↔ ∃ n : ℕ, 2 ≤ n ∧ ‖x‖ ^ 2 = 2 * n := by
  sorry

/-- Direct-side nonpositivity beyond the packing threshold. -/
theorem magic_re_nonpos_of_two_le_norm {x : V 24} (hx : 2 ≤ ‖x‖) :
    (magic x).re ≤ 0 := by
  sorry

/-- Strict negativity away from shell zeros. -/
theorem magic_re_lt_zero_of_two_le_norm_of_not_shell {x : V 24}
    (hx : 2 ≤ ‖x‖)
    (hnot : ¬∃ n : ℕ, 2 ≤ n ∧ ‖x‖ ^ 2 = 2 * n) :
    (magic x).re < 0 := by
  sorry

/-- Fourier-side nonnegativity. -/
theorem fourier_magic_re_nonneg (x : V 24) :
    0 ≤ (𝓕 (magic : 𝓢(V 24, ℂ)) x).re := by
  sorry

/-- Fourier-side strict positivity away from the shell zeros. -/
theorem fourier_magic_re_pos_of_not_shell {x : V 24}
    (hnot : ¬∃ n : ℕ, 2 ≤ n ∧ ‖x‖ ^ 2 = 2 * n) :
    0 < (𝓕 (magic : 𝓢(V 24, ℂ)) x).re := by
  sorry

/-- The final direct auxiliary function is real-valued. -/
theorem magic_im_eq_zero (x : V 24) : (magic x).im = 0 := by
  sorry

/-- The distinct Fourier transform is also real-valued. -/
theorem fourier_magic_im_eq_zero (x : V 24) :
    (𝓕 (magic : 𝓢(V 24, ℂ)) x).im = 0 := by
  sorry

/-- The threshold shell is a simple direct-side zero. -/
theorem magicProfile_exactZeroOrder_at_firstShell :
    MagicFunction.HasExactZeroOrder magicProfile 4 1 := by
  sorry

/-- Every later direct-side shell is a double zero. -/
theorem magicProfile_exactZeroOrder_at_laterShell (n : ℕ) (hn : 3 ≤ n) :
    MagicFunction.HasExactZeroOrder magicProfile (2 * n) 2 := by
  sorry

/-- Every nonzero Leech shell is a double Fourier-side zero. -/
theorem fourierMagicProfile_exactZeroOrder (n : ℕ) (hn : 2 ≤ n) :
    MagicFunction.HasExactZeroOrder fourierMagicProfile (2 * n) 2 := by
  sorry

/-! #### Milestone 1: optimality from the weak signs

As in dimension 8: with the weak signs `magic_re_nonpos_of_two_le_norm` and
`fourier_magic_re_nonneg`, the three statements below bound the packing constant through
`CohnElkies.constant_le_volume_ball_of_re_eq`, without reality, exact zero sets, strict signs, or
`certificate_normalized`. -/

/-- The `-1` component vanishes on every nonzero Leech shell, squared radius `2n` with `n ≥ 2`.
The first shell, squared radius `4`, needs the dimension-24 Laplace representation of the `-1`
component and an `O(e^{4πt})` estimate of its kernel at the cusp, as in dimension 8 at squared
radius `2`. -/
theorem magicMinusProfile_two_mul_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    magicMinusProfile (2 * n) = 0 := by
  sorry

/-- Equality of the auxiliary function and its Fourier transform at zero, without evaluating the
`+1` component: `magic = A - B` and `𝓕 magic = A + B` for `A = (-πi / 113218560) • magicPlus` and
`B = (i / (262080π)) • magicMinus`, with `𝓕 B = -B` by `fourier_magicMinus` and `B` vanishing on
the nonzero vectors of the unimodular Leech lattice by `magicMinusProfile_two_mul_eq_zero`; then
apply `CohnElkies.apply_zero_eq_fourier_apply_zero_of_minusPart`. -/
theorem magic_zero_eq_fourier_magic_zero : magic 0 = 𝓕 (magic : 𝓢(V 24, ℂ)) 0 := by
  sorry

/-- Nontriviality at zero, by the argument of `E8.fourier_magic_re_zero_pos` at a squared radius
where the `-1` component has nonzero imaginary part.  The strict sign
`fourier_magic_re_pos_of_not_shell` is stronger. -/
theorem fourier_magic_re_zero_pos : 0 < (𝓕 (magic : 𝓢(V 24, ℂ)) 0).re := by
  sorry

/-- Check that milestone 1 composes in dimension 24: the bound is the volume of the unit ball, the
density of the Leech packing at covolume one. -/
example : SpherePackingConstant 24 ≤ volume (ball (0 : V 24) 1) := by
  have h := CohnElkies.constant_le_volume_ball_of_re_eq (d := 24) (r := 2) (by norm_num)
    (by norm_num) magic (fun _ hx => magic_re_nonpos_of_two_le_norm hx) fourier_magic_re_nonneg
    (congrArg Complex.re magic_zero_eq_fourier_magic_zero) fourier_magic_re_zero_pos
  rwa [div_self two_ne_zero] at h

/-- With TauCeti's `ω₂₄ = π ^ 12 / 12!` (`unitBallVolume_twentyFour`), the same bound is the
constant of `spherePackingConstant_twentyFour`, without the Leech packing or its density. -/
example : SpherePackingConstant 24 ≤ ENNReal.ofReal (Real.pi ^ 12 / Nat.factorial 12) := by
  have h := CohnElkies.constant_le_volume_ball_of_re_eq (d := 24) (r := 2) (by norm_num)
    (by norm_num) magic (fun _ hx => magic_re_nonpos_of_two_le_norm hx) fourier_magic_re_nonneg
    (congrArg Complex.re magic_zero_eq_fourier_magic_zero) fourier_magic_re_zero_pos
  rwa [div_self two_ne_zero, ← TauCeti.unitBallVolume_def 24,
    TauCeti.unitBallVolume_twentyFour] at h

@[expose] noncomputable def certificate : CohnElkies.Certificate 24 2 :=
  CohnElkies.Certificate.ofRadial (by norm_num) magic
    magic_im_eq_zero fourier_magic_im_eq_zero
    (fun _ hx => magic_re_nonpos_of_two_le_norm hx) fourier_magic_re_nonneg
    (fourier_magic_re_pos_of_not_shell (by
      rintro ⟨n, hn, hnorm⟩
      norm_num at hnorm
      omega))

@[simp]
theorem certificate_f : certificate.f = (magic : 𝓢(V 24, ℂ)) := by
  simp [certificate]

@[simp]
theorem certificate_normalized : certificate.IsNormalized := by
  sorry

/-- The exact shell zeros make the certificate sharp on the Leech lattice. -/
theorem certificate_isSharpForLattice : certificate.IsSharpForLattice lattice := by
  sorry

/-- The certificate bound equals the Leech density through lattice sharpness. -/
theorem certificate_bound_eq_density : certificate.bound = packing.density := by
  sorry

/-- Density optimality. -/
theorem isOptimal : SpherePackingConstant 24 = packing.density := by
  sorry

end Leech

/-! ## Layer 10: equality, rigidity, and uniqueness among periodic packings -/

namespace Rigidity

/-- Every nonzero pairwise difference has an allowed E8 squared distance. -/
def HasE8DistanceSpectrum (P : SpherePacking 8) : Prop :=
  ∀ x ∈ P.centers, ∀ y ∈ P.centers, x ≠ y →
    ∃ n : ℕ, 1 ≤ n ∧ ‖x - y‖ ^ 2 = 2 * n

/-- Every nonzero pairwise difference has an allowed Leech squared distance. -/
def HasLeechDistanceSpectrum (P : SpherePacking 24) : Prop :=
  ∀ x ∈ P.centers, ∀ y ∈ P.centers, x ≠ y →
    ∃ n : ℕ, 2 ≤ n ∧ ‖x - y‖ ^ 2 = 2 * n

/-- Equality in the E8 Cohn–Elkies bound forces the full distance spectrum. -/
theorem e8_distanceSpectrum_of_optimalPeriodic
    (P : PeriodicSpherePacking 8)
    (hsep : P.separation = Real.sqrt 2)
    (hopt : P.density = E8.packing.density) :
    HasE8DistanceSpectrum P.toSpherePacking := by
  sorry

/-- Equality in the Leech bound forces its full distance spectrum. -/
theorem leech_distanceSpectrum_of_optimalPeriodic
    (P : PeriodicSpherePacking 24)
    (hsep : P.separation = 2)
    (hopt : P.density = Leech.packing.density) :
    HasLeechDistanceSpectrum P.toSpherePacking := by
  sorry

/-- Polarization turns even squared norms of all differences into integral inner products after
translation by a center. -/
theorem integral_inner_of_even_distanceSpectrum {d : ℕ} (X : Set (V d)) (x₀ : V d)
    (hx₀ : x₀ ∈ X)
    (heven : ∀ x ∈ X, ∀ y ∈ X, ∃ n : ℤ, ‖x - y‖ ^ 2 = 2 * n) :
    ∀ x ∈ X, ∀ y ∈ X, ∃ n : ℤ, ⟪x - x₀, y - x₀⟫_ℝ = n := by
  sorry

/-- The subgroup generated by a translated optimal periodic pattern is a full integral Euclidean
lattice. -/
def generatedIntegralLattice {d : ℕ} (P : PeriodicSpherePacking d)
    (x₀ : V d) : Submodule ℤ (V d) :=
  EuclideanLattice.generatedSubmodule ((fun x => x - x₀) '' P.centers)

/-- The translated periodic center set is contained in its generated subgroup. -/
theorem translated_centers_subset_generatedIntegralLattice {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) :
    (fun x => x - x₀) '' P.centers ⊆ generatedIntegralLattice P x₀ := by
  sorry

/-- Cohn–Elkies Lemma 8.2 for a translated periodic center set.  A full-dimensional set
containing zero whose pairwise squared distances are even integers generates a discrete full-rank
even integral lattice.  The period lattice of a periodic packing supplies the full-dimensionality
hypothesis. -/
theorem generatedIntegralLattice_evenIntegral_full {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers)
    (heven : ∀ x ∈ P.centers, ∀ y ∈ P.centers,
      ∃ n : ℤ, ‖x - y‖ ^ 2 = 2 * n) :
    ∃ (_ : DiscreteTopology (generatedIntegralLattice P x₀))
      (_ : IsZLattice ℝ (generatedIntegralLattice P x₀))
      (G : EuclideanLattice.IntegralPresentation
        (generatedIntegralLattice P x₀)),
      G.IsEven := by
  sorry

/-- The original period lattice is contained in the subgroup generated by a translated periodic
center set: translating a center by a period produces another center. -/
theorem periodLattice_le_generatedIntegralLattice {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers) :
    P.lattice ≤ generatedIntegralLattice P x₀ := by
  sorry

/-- Quotient of a larger additive lattice by the relative subgroup cut out by a smaller one. -/
abbrev RelativeQuotient {d : ℕ} (Λ Γ : Submodule ℤ (V d)) :=
  Γ.toAddSubgroup ⧸ Λ.toAddSubgroup.addSubgroupOf Γ.toAddSubgroup

/-- The quotient of a full Euclidean lattice by a full sublattice is finite.  The inclusion is
necessary: `ℤ` and `√2 ℤ` are full lattices in `ℝ` with trivial intersection, and their relative
quotient is infinite.  The uniqueness proof supplies it by
`periodLattice_le_generatedIntegralLattice`. -/
theorem finite_relativeQuotient {d : ℕ}
    {Λ Γ : Submodule ℤ (V d)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hle : Λ ≤ Γ) : Finite (RelativeQuotient Λ Γ) := by
  sorry

/-- A center orbit maps to the coset of its translate in the generated lattice. -/
noncomputable def orbitEmbeddingGeneratedQuotient {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers) :
    P.Orbit ↪ RelativeQuotient P.lattice (generatedIntegralLattice P x₀) := by
  sorry

/-- The orbit-to-relative-quotient embedding sends the orbit of `s` to the coset of `s - x₀`. -/
theorem orbitEmbeddingGeneratedQuotient_mk {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers)
    (s : P.centers) :
    ∃ g : generatedIntegralLattice P x₀,
      (g : V d) = (s : V d) - x₀ ∧
      orbitEmbeddingGeneratedQuotient P x₀ hx₀ (Quotient.mk _ s) =
        QuotientAddGroup.mk'
          (P.lattice.toAddSubgroup.addSubgroupOf
            (generatedIntegralLattice P x₀).toAddSubgroup) g := by
  sorry

/-- Distinct center orbits inject into the now-finite relative quotient. -/
theorem numOrbits_le_relIndex_generated {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers)
    [DiscreteTopology (generatedIntegralLattice P x₀)]
    [IsZLattice ℝ (generatedIntegralLattice P x₀)] :
    P.numOrbits ≤ P.lattice.toAddSubgroup.relIndex
      (generatedIntegralLattice P x₀).toAddSubgroup := by
  sorry

/-- The covolume/index step is exactly Mathlib's correctly oriented theorem. -/
theorem covolume_div_covolume_eq_relIndex_generated {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d)
    [DiscreteTopology (generatedIntegralLattice P x₀)]
    [IsZLattice ℝ (generatedIntegralLattice P x₀)]
    (hle : P.lattice ≤ generatedIntegralLattice P x₀) :
    ZLattice.covolume P.lattice /
        ZLattice.covolume (generatedIntegralLattice P x₀) =
      P.lattice.toAddSubgroup.relIndex
        (generatedIntegralLattice P x₀).toAddSubgroup :=
  ZLattice.covolume_div_covolume_eq_relIndex' _ _ hle

/-- A full integral Euclidean lattice has covolume at least one: the square of its covolume is the
absolute value of a nonzero integer Gram determinant.  This lemma packages the real/TauCeti bridge
needed by the uniqueness proof. -/
theorem one_le_covolume_of_integralPresentation {d : ℕ}
    (Λ : Submodule ℤ (V d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (G : EuclideanLattice.IntegralPresentation Λ) :
    1 ≤ ZLattice.covolume Λ := by
  sorry

/-- The candidate normalization has one canonical center orbit per unit covolume. -/
def HasUnitCenterDensity {d : ℕ} (P : PeriodicSpherePacking d) : Prop :=
  P.centerIntensity = 1

/-- Positivity of lattice covolume converts unit intensity to the cross-multiplied identity used
by the quotient/index squeeze. -/
theorem hasUnitCenterDensity_iff_covolume_eq_numOrbits {d : ℕ}
    (P : PeriodicSpherePacking d) :
    HasUnitCenterDensity P ↔ ZLattice.covolume P.lattice = P.numOrbits := by
  sorry

/-- Optimal E8 density at separation `√2` is equivalent to one center per unit volume. -/
theorem e8_hasUnitCenterDensity_of_optimal
    (P : PeriodicSpherePacking 8)
    (hsep : P.separation = Real.sqrt 2)
    (hopt : P.density = E8.packing.density) :
    HasUnitCenterDensity P := by
  sorry

/-- Optimal Leech density at separation `2` is equivalent to one center per unit volume. -/
theorem leech_hasUnitCenterDensity_of_optimal
    (P : PeriodicSpherePacking 24)
    (hsep : P.separation = 2)
    (hopt : P.density = Leech.packing.density) :
    HasUnitCenterDensity P := by
  sorry

/-- Cohn–Elkies' covolume/index squeeze.  An optimal unit-center-density pattern contained in a
full integral generated lattice has generated covolume one, and the quotient index is exactly the
number of pattern representatives. -/
theorem generated_covolume_eq_one_and_index_eq_numOrbits {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers)
    (_ : DiscreteTopology (generatedIntegralLattice P x₀))
    (_ : IsZLattice ℝ (generatedIntegralLattice P x₀))
    (G : EuclideanLattice.IntegralPresentation (generatedIntegralLattice P x₀))
    (hunit : HasUnitCenterDensity P) :
    ZLattice.covolume (generatedIntegralLattice P x₀) = 1 ∧
      P.lattice.toAddSubgroup.relIndex
        (generatedIntegralLattice P x₀).toAddSubgroup = P.numOrbits := by
  sorry

/-- Equality of quotient cardinalities says every generated-lattice coset is represented by a
center.  Consequently the translated periodic center set is the entire generated lattice. -/
theorem translated_centers_eq_generatedIntegralLattice {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers)
    (hindex : P.lattice.toAddSubgroup.relIndex
      (generatedIntegralLattice P x₀).toAddSubgroup = P.numOrbits) :
    (fun x => x - x₀) '' P.centers =
      (generatedIntegralLattice P x₀ : Set (V d)) := by
  sorry

/-- Once the center set has been identified with the generated lattice, the original packing
separation applies to every nonzero lattice vector.  This is deliberately proved after the
covolume/index argument; evenness alone would not supply the Leech minimum norm. -/
theorem generated_minNorm_of_centers_eq {d : ℕ}
    (P : PeriodicSpherePacking d) (x₀ : V d) (hx₀ : x₀ ∈ P.centers)
    (hcenters : (fun x => x - x₀) '' P.centers =
      (generatedIntegralLattice P x₀ : Set (V d))) :
    ∀ x : generatedIntegralLattice P x₀,
      x ≠ 0 → P.separation ≤ ‖(x : V d)‖ := by
  sorry

/-- The E8 equality conditions produce a positive-definite even unimodular rank-eight integral
presentation of the generated lattice and show that all centers form one lattice coset. -/
theorem e8_reduction_to_evenUnimodular
    (P : PeriodicSpherePacking 8)
    (hsep : P.separation = Real.sqrt 2)
    (hopt : P.density = E8.packing.density) :
    ∃ (Λ : Submodule ℤ (V 8)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
      (G : EuclideanLattice.IntegralPresentation Λ) (v : V 8),
      G.IsEven ∧ G.IsUnimodular ∧ P.centers = v +ᵥ (Λ : Set (V 8)) := by
  sorry

/-- The Leech equality conditions produce a rootless positive-definite even unimodular rank-24
lattice and one lattice coset. -/
theorem leech_reduction_to_rootless_evenUnimodular
    (P : PeriodicSpherePacking 24)
    (hsep : P.separation = 2)
    (hopt : P.density = Leech.packing.density) :
    ∃ (Λ : Submodule ℤ (V 24)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
      (G : EuclideanLattice.IntegralPresentation Λ) (v : V 24),
      G.IsEven ∧ G.IsUnimodular ∧ EuclideanLattice.MinNormSqAtLeast Λ 4 ∧
        P.centers = v +ᵥ (Λ : Set (V 24)) := by
  sorry

end Rigidity

namespace E8

/-- Viazovska's uniqueness conclusion: E8 is the unique optimal periodic packing up to similarity.
There is deliberately no uniqueness statement over all packings, since finite defects do not change
upper density. -/
theorem uniqueOptimalPeriodic (P : PeriodicSpherePacking 8)
    (hopt : P.density = SpherePackingConstant 8) :
    SpherePacking.IsSimilar P.toSpherePacking packing.toSpherePacking := by
  sorry

/-- Lattice-packing uniqueness as a corollary. -/
theorem uniqueOptimalLattice
    (Λ : Submodule ℤ (V 8)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V 8)‖)
    (hopt : (PeriodicSpherePacking.ofZLattice Λ r hr hsep).density = SpherePackingConstant 8) :
    SpherePacking.IsSimilar (PeriodicSpherePacking.ofZLattice Λ r hr hsep).toSpherePacking
      packing.toSpherePacking := by
  sorry

end E8

namespace Leech

/-- The Leech lattice is the unique optimal periodic packing up to similarity. -/
theorem uniqueOptimalPeriodic (P : PeriodicSpherePacking 24)
    (hopt : P.density = SpherePackingConstant 24) :
    SpherePacking.IsSimilar P.toSpherePacking packing.toSpherePacking := by
  sorry

/-- Lattice-packing uniqueness as a corollary. -/
theorem uniqueOptimalLattice
    (Λ : Submodule ℤ (V 24)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (r : ℝ) (hr : 0 < r)
    (hsep : ∀ x : Λ, x ≠ 0 → r ≤ ‖(x : V 24)‖)
    (hopt : (PeriodicSpherePacking.ofZLattice Λ r hr hsep).density = SpherePackingConstant 24) :
    SpherePacking.IsSimilar (PeriodicSpherePacking.ofZLattice Λ r hr hsep).toSpherePacking
      packing.toSpherePacking := by
  sorry

end Leech

/-! ## Layer 11: the main theorems -/

theorem spherePackingConstant_eight :
    SpherePackingConstant 8 = ENNReal.ofReal (Real.pi ^ 4 / 384) := by
  rw [E8.isOptimal, E8.packing_density]

theorem spherePackingConstant_twentyFour :
    SpherePackingConstant 24 = ENNReal.ofReal (Real.pi ^ 12 / Nat.factorial 12) := by
  rw [Leech.isOptimal, Leech.packing_density]

end

end SphereCeti.Suggested
