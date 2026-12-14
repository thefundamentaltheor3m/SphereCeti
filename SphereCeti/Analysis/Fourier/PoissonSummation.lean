/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Poisson summation for the unit Gaussian, and for a function vanishing off the origin of a lattice

Let `E` be a finite-dimensional real inner product space, `Λ ⊆ E` a full lattice and
`Λ^∨ = {y ∈ E | ⟪x, y⟫ ∈ ℤ for all x ∈ Λ}` its dual lattice.  The unit Gaussian
`x ↦ exp (-π ‖x‖²)` is its own Fourier transform for the normalization
`𝓕 f w = ∫ x, exp (-2πi ⟪x, w⟫) f x`, so Poisson summation gives
`∑_{x ∈ Λ} exp (-π ‖x‖²) = (covol Λ)⁻¹ ∑_{y ∈ Λ^∨} exp (-π ‖y‖²)`.
The identity holds in every dimension; no parity or integrality condition on `Λ` is needed.
It pins down the Fourier and covolume normalizations of the Poisson summation formula, and is the
value at `τ = i` of the Jacobi theta transformation for the lattice theta series.

If a Schwartz function `f` vanishes at the nonzero vectors of `Λ` and its Fourier transform
vanishes at the nonzero vectors of `Λ^∨`, then in Poisson summation at the origin only the terms
at the origin survive, and it becomes `𝓕 f 0 = covol(Λ) * f 0`.  For a unimodular lattice,
`Λ^∨ = Λ` and `covol(Λ) = 1`, so a function `B` with `𝓕 B = -B` that vanishes on `Λ ∖ {0}`
satisfies `-B 0 = B 0`, that is, `B 0 = 0`.  Hence if `f = A - B` and `𝓕 f = A + B`, then
`f 0 = 𝓕 f 0`, whatever `A` is.

## Main statements

* `SphereCeti.Poisson.gaussian_one`: unit-Gaussian Poisson summation for a full lattice in an
  arbitrary finite-dimensional real inner product space, in particular in
  `EuclideanSpace ℝ (Fin d)`.
* `SchwartzMap.fourier_apply_zero_eq_covolume_mul`: if `f` vanishes on `Λ ∖ {0}` and `𝓕 f`
  vanishes on `Λ^∨ ∖ {0}`, then `𝓕 f 0 = covol(Λ) * f 0`.
* `SchwartzMap.apply_zero_eq_fourier_apply_zero_of_isUnimodular`: for a unimodular lattice `Λ`,
  if `f = A - B` and `𝓕 f = A + B`, where `𝓕 B = -B` and `B` vanishes on `Λ ∖ {0}`, then
  `f 0 = 𝓕 f 0`.

## Sources

The proof specializes TauCeti's Poisson summation `SchwartzMap.tsum_eq_tsum_dual_fourier`
(`TauCeti/Analysis/Fourier/PoissonSummation.lean`) to the Schwartz Gaussian
`SchwartzMap.gaussian` (`TauCeti/Analysis/Distribution/SchwartzSpace/Gaussian.lean`) at the
origin, using Mathlib's `fourier_gaussian_innerProductSpace` for its Fourier transform.
`SchwartzMap.fourier_apply_zero_eq_covolume_mul` specializes the same TauCeti theorem at the
origin, and `SchwartzMap.apply_zero_eq_fourier_apply_zero_of_isUnimodular` applies it with
TauCeti's `ZLattice.IsUnimodular.dual_eq` and `ZLattice.IsUnimodular.covolume_eq_one`.  This is an
independent formalization; no proof text is adapted from another repository.
-/

public section

open Complex
open scoped Real FourierTransform SchwartzMap

namespace SphereCeti.Poisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Poisson summation for the unit Gaussian.**  For a full lattice `Λ` in a finite-dimensional
real inner product space `E`,
`∑_{x ∈ Λ} exp (-π ‖x‖²) = (covol Λ)⁻¹ ∑_{y ∈ Λ^∨} exp (-π ‖y‖²)`. -/
theorem gaussian_one (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∑' x : Λ, Real.exp (-Real.pi * ‖(x : E)‖ ^ 2) =
      (ZLattice.covolume Λ)⁻¹ * ∑' y : ZLattice.dual Λ, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) := by
  have hb : 0 < (π : ℂ).re := by simpa using Real.pi_pos
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  have hg (x : E) : g x = (Real.exp (-π * ‖x‖ ^ 2) : ℂ) := by
    simp [g, SchwartzMap.gaussian_apply, ofReal_exp]
  -- `exp (-π ‖·‖²)` is its own Fourier transform: the factor `(π / π) ^ (finrank ℝ E / 2)` is `1`.
  have hFg (y : E) : 𝓕 (g : E → ℂ) y = (Real.exp (-π * ‖y‖ ^ 2) : ℂ) := by
    have hfun : (g : E → ℂ) = fun v ↦ cexp (-(π : ℂ) * ‖v‖ ^ 2) :=
      funext fun v ↦ SchwartzMap.gaussian_apply hb v
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hfun, fourier_gaussian_innerProductSpace hb, div_self hπ, one_cpow, one_mul,
      ofReal_exp]
    congr 1
    push_cast
    field_simp
  -- Poisson summation at the origin, where every phase factor is `1`.
  have h := SchwartzMap.tsum_eq_tsum_dual_fourier g Λ 0
  simp only [zero_add, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    hg, hFg] at h
  rw [← ofReal_tsum, ← ofReal_tsum, ← ofReal_inv, ← ofReal_mul] at h
  exact_mod_cast h

/-- The theorem applied to a full lattice in `EuclideanSpace ℝ (Fin d)`. -/
example {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∑' x : Λ, Real.exp (-Real.pi * ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      (ZLattice.covolume Λ)⁻¹ * ∑' y : ZLattice.dual Λ,
        Real.exp (-Real.pi * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) :=
  gaussian_one Λ

end SphereCeti.Poisson

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If a Schwartz function `f` vanishes at the nonzero vectors of a full lattice `Λ` and its
Fourier transform vanishes at the nonzero vectors of the dual lattice, then Poisson summation at
the origin reduces to `𝓕 f 0 = covol(Λ) * f 0`. -/
theorem fourier_apply_zero_eq_covolume_mul (f : 𝓢(E, ℂ)) (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hf : ∀ x : Λ, x ≠ 0 → f x = 0)
    (hfourier : ∀ y : ZLattice.dual Λ, y ≠ 0 → 𝓕 f (y : E) = 0) :
    𝓕 f 0 = ZLattice.covolume Λ * f 0 := by
  have h := f.tsum_eq_tsum_dual_fourier Λ 0
  rw [tsum_eq_single 0 fun x hx ↦ by simpa using hf x hx,
    tsum_eq_single 0 fun y hy ↦ by simpa [fourier_coe] using hfourier y hy] at h
  have hcov : (ZLattice.covolume Λ : ℂ) ≠ 0 := by
    exact_mod_cast (ZLattice.covolume_pos Λ MeasureTheory.volume).ne'
  simp only [ZeroMemClass.coe_zero, zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at h
  rw [h, fourier_coe, mul_inv_cancel_left₀ hcov]

/-- Let `Λ` be a unimodular lattice, and write `f = A - B` and `𝓕 f = A + B`, where `𝓕 B = -B` and
`B` vanishes at the nonzero vectors of `Λ`.  Then `f 0 = 𝓕 f 0`, whatever `A` is.  Since `Λ` is its
own dual, `𝓕 B = -B` vanishes at the nonzero dual vectors too, so
`fourier_apply_zero_eq_covolume_mul` applied to `B`, with covolume one, gives `-B 0 = B 0`. -/
theorem apply_zero_eq_fourier_apply_zero_of_isUnimodular (Λ : Submodule ℤ E)
    (hΛ : ZLattice.IsUnimodular Λ) {f A B : 𝓢(E, ℂ)} (hf : f = A - B) (hfourier : 𝓕 f = A + B)
    (hB : 𝓕 B = -B) (hBzero : ∀ x : Λ, x ≠ 0 → B x = 0) :
    f 0 = 𝓕 f 0 := by
  -- A unimodular lattice is discrete and of full rank.
  have := hΛ.isIntegral.discreteTopology
  have : IsZLattice ℝ Λ := ⟨hΛ.span_eq_top⟩
  have h := B.fourier_apply_zero_eq_covolume_mul Λ hBzero fun y hy ↦ by
    simpa [hB] using hBzero ⟨y, hΛ.dual_eq.le y.2⟩ (by simpa using hy)
  rw [hΛ.covolume_eq_one, hB] at h
  simp only [neg_apply, Complex.ofReal_one, one_mul] at h
  rw [hfourier, hf, add_apply, sub_apply]
  linear_combination h

end SchwartzMap
