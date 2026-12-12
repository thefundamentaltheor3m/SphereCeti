/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors, Sphere-Packing-Lean contributors, Bakhyt Momunov
-/

module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Translates and diagonal terms of the two-variable Jacobi theta function

Mathlib's two-variable Jacobi theta function
`jacobiTheta₂ z τ = ∑_{n ∈ ℤ} exp (2 π i n z + π i n² τ)` has period `2` in `τ`
(`jacobiTheta₂_add_right`) and period `1` in `z` (`jacobiTheta₂_add_left`). Translating `τ` by an
integer `m` is translating `z` by `m / 2`: `jacobiTheta₂ z (τ + m) = jacobiTheta₂ (z + m / 2) τ`
for all `z τ : ℂ` and `m : ℤ`.

## Main statements

* `TauCeti.jacobiTheta₂_add_intCast_right`: `jacobiTheta₂ z (τ + m) = jacobiTheta₂ (z + m / 2) τ`.
* `TauCeti.jacobiTheta₂_add_one_right`: `jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ`.

The diagonal-term identities were adapted from
`thefundamentaltheor3m/Sphere-Packing-Lean@bad3de916074748eb88b7d1ee6dbf9494361ad17`,
`SpherePacking/ModularForms/JacobiTheta/Basic.lean` (Apache-2.0).
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- Translating `τ` by an integer `m` in the two-variable Jacobi theta function is translating `z`
by `m / 2`: `jacobiTheta₂ z (τ + m) = jacobiTheta₂ (z + m / 2) τ`. -/
theorem jacobiTheta₂_add_intCast_right (z τ : ℂ) (m : ℤ) :
    jacobiTheta₂ z (τ + m) = jacobiTheta₂ (z + m / 2) τ := by
  simp only [jacobiTheta₂, jacobiTheta₂_term]
  refine tsum_congr fun n ↦ ?_
  -- The exponents are `π i` times numbers differing by `m n (n - 1) = 2 m k`.
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  have hk' : (n : ℂ) * (n - 1) = k + k := by exact_mod_cast hk
  calc cexp (2 * π * I * n * z + π * I * n ^ 2 * (τ + m))
      = cexp (π * I * (2 * n * z + n ^ 2 * (τ + m))) := by ring_nf
    _ = cexp (π * I * (2 * n * (z + m / 2) + n ^ 2 * τ)) :=
      Complex.exp_pi_mul_I_mul_eq_of_sub_eq (m := m * k) (by
        push_cast
        linear_combination (m : ℂ) * hk')
    _ = cexp (2 * π * I * n * (z + m / 2) + π * I * n ^ 2 * τ) := by ring_nf

/-- Translating `τ` by `1` in the two-variable Jacobi theta function is translating `z` by
`1 / 2`: `jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ`. -/
theorem jacobiTheta₂_add_one_right (z τ : ℂ) :
    jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  simpa using jacobiTheta₂_add_intCast_right z τ 1

/-- The norm of a diagonal theta summand, used for Gaussian domination. -/
theorem norm_jacobiTheta₂_term_half (n : ℤ) (τ : ℂ) :
    ‖jacobiTheta₂_term n (τ / 2) τ‖ =
      Real.exp (-Real.pi * ((n : ℝ) ^ 2 + n) * τ.im) := by
  rw [norm_jacobiTheta₂_term]
  congr 1
  norm_num [div_im]
  ring

/-- A diagonal theta summand has exponent `π i (n² + n) τ`. -/
theorem jacobiTheta₂_term_half (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term n (τ / 2) τ = cexp (Real.pi * I * ((n : ℂ) ^ 2 + n) * τ) := by
  rw [jacobiTheta₂_term]
  congr 1
  ring

end TauCeti
