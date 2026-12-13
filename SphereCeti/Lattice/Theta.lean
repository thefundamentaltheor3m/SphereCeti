/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Lattice.IntegralPresentation
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Eisenstein
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankTwentyFour

/-!
# Theta identities through integral presentations

The evenness and unimodularity of a Gram presentation transport to TauCeti's real lattice
predicates. Its theta identities then give the rank-eight identity and the rank-twenty-four
identity, including the rootless specialization, directly for the presented Euclidean lattice.
A presented lattice is discrete and of full rank, so no lattice instances are assumed.

The statements use TauCeti's theta series, Eisenstein series, discriminant and representation
numbers directly.

## Main statements

In the namespace `SphereCeti.EuclideanLattice.IntegralPresentation`:

* `thetaSeries_eq_E4`: an even unimodular presented lattice in `ℝ^8` has theta series `E₄`.
* `thetaSeries_rank24_eq_E4_cubed_add_mul_discriminant`: an even unimodular presented lattice in
  `ℝ^24` has theta series `E₄³ + (N₂ - 720) Δ`, where `N₂` is its number of vectors of squared
  norm `2`.
* `thetaSeries_rank24_rootless_eq_E4_cubed_sub_mul_discriminant`: without vectors of squared
  norm `2`, that theta series is `E₄³ - 720 Δ`.

## Source

The underlying identities `ZLattice.IsEven.thetaSeries_eq_E₄` and
`ZLattice.IsEven.thetaSeries_eq_E₄_cube_add_mul_discriminant` are TauCeti's (repository
`TauCetiProject/TauCeti`, commit `83769e442d55cda9d85b3927a93b286831c595ff`, files
`TauCeti/NumberTheory/ModularForms/ThetaSeries/Eisenstein.lean` and
`TauCeti/NumberTheory/ModularForms/ThetaSeries/RankTwentyFour.lean`).
-/

public section

namespace SphereCeti.EuclideanLattice.IntegralPresentation

/-- The theta series of an even unimodular presented lattice in `ℝ^8` is `E₄`. -/
theorem thetaSeries_eq_E4 {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 8))}
    (P : IntegralPresentation Λ) (heven : P.IsEven) (hunimodular : P.IsUnimodular) :
    ZLattice.thetaSeries Λ = fun τ ↦ ModularForm.E₄ τ := by
  have := P.discreteTopology
  have := P.isZLattice
  exact (P.isEven_real heven).thetaSeries_eq_E₄ (P.isUnimodular_real hunimodular)
    finrank_euclideanSpace_fin

/-- The theta series of an even unimodular presented lattice `Λ` in `ℝ^24` is
`E₄³ + (N₂ - 720) Δ`, where `N₂` is the number of vectors of `Λ` of squared norm `2`. -/
theorem thetaSeries_rank24_eq_E4_cubed_add_mul_discriminant
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}
    (P : IntegralPresentation Λ) (heven : P.IsEven) (hunimodular : P.IsUnimodular) :
    ZLattice.thetaSeries Λ = fun τ ↦
      (ModularForm.E₄ τ) ^ 3 +
        ((ZLattice.representationNumber Λ 2 : ℂ) - 720) * ModularForm.discriminant τ := by
  have := P.discreteTopology
  have := P.isZLattice
  funext τ
  exact (P.isEven_real heven).thetaSeries_eq_E₄_cube_add_mul_discriminant
    (P.isUnimodular_real hunimodular) finrank_euclideanSpace_fin τ

/-- The theta series of an even unimodular presented lattice in `ℝ^24` without vectors of squared
norm `2` is `E₄³ - 720 Δ`. -/
theorem thetaSeries_rank24_rootless_eq_E4_cubed_sub_mul_discriminant
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}
    (P : IntegralPresentation Λ) (heven : P.IsEven) (hunimodular : P.IsUnimodular)
    (hrootless : ZLattice.representationNumber Λ 2 = 0) :
    ZLattice.thetaSeries Λ = fun τ ↦
      (ModularForm.E₄ τ) ^ 3 - 720 * ModularForm.discriminant τ := by
  rw [P.thetaSeries_rank24_eq_E4_cubed_add_mul_discriminant heven hunimodular, hrootless]
  funext τ
  push_cast
  ring

/-- Check that the rank-eight identity evaluates pointwise, with no lattice instance in scope. -/
example {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 8))} (P : IntegralPresentation Λ)
    (heven : P.IsEven) (hunimodular : P.IsUnimodular) (τ : UpperHalfPlane) :
    ZLattice.thetaSeries Λ τ = ModularForm.E₄ τ :=
  congrFun (P.thetaSeries_eq_E4 heven hunimodular) τ

end SphereCeti.EuclideanLattice.IntegralPresentation
