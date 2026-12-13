/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.MeasureTheory.Integral.IntegrableOn

import SphereCeti.Analysis.SpecialFunctions.Exp

/-!
# Polynomial moments under an integrable exponential weight

If `‖f t‖ * exp (-σ * t)` is integrable on a ray `(a, ∞)`, for any real endpoint `a` and any
measure `μ` on `ℝ`, then so is every polynomial moment `t ^ n * ‖f t‖ * exp (-b * t)` with a
strictly larger rate `σ < b`: the exponential gap `exp (-(b - σ) * t)` absorbs the polynomial
weight on the positive part of the ray, and both factors are bounded on the bounded negative
part `(a, 0)`. No measurability of `f` beyond that of the weighted function is assumed.

## Main statements

* `MeasureTheory.integrableOn_pow_mul_norm_mul_exp_neg_mul`: integrability of the polynomial
  moments `t ^ n * ‖f t‖ * exp (-b * t)` on `(a, ∞)` for `σ < b`.
-/

public section

open Set

namespace MeasureTheory

variable {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} {a σ b : ℝ} {μ : Measure ℝ}

/-- If `‖f t‖ * exp (-σ * t)` is `μ`-integrable on `(a, ∞)`, then every polynomial moment
`t ^ n * ‖f t‖ * exp (-b * t)` with `σ < b` is `μ`-integrable there. -/
theorem integrableOn_pow_mul_norm_mul_exp_neg_mul
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ) (hb : σ < b) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * ‖f t‖ * Real.exp (-b * t)) (Ioi a) μ := by
  -- The gap factor is bounded on `(a, ∞)`: by `n! / (b - σ) ^ n` for `0 ≤ t`, and by
  -- `|a| ^ n * exp (-(b - σ) * a)` on the bounded negative part `(a, 0)`.
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, a < t → |t| ^ n * Real.exp (-(b - σ) * t) ≤ C := by
    refine ⟨n.factorial / (b - σ) ^ n + |a| ^ n * Real.exp (-(b - σ) * a), fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
      exact (Real.pow_mul_exp_neg_mul_le_factorial_div_pow (sub_pos.mpr hb) ht0 n).trans
        (le_add_of_nonneg_right (by positivity))
    · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg t) (abs_le_abs_of_nonpos ht0 ht.le) n)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ht.le (by linarith))) (by positivity)
        (by positivity))
  refine (hw.bdd_mul (c := C)
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ n * Real.exp (-(b - σ) * t)).aestronglyMeasurable
    ?_).congr (.of_forall fun t ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : a < t)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC t ht
  · beta_reduce
    rw [show -b * t = -(b - σ) * t + -σ * t by ring, Real.exp_add]
    ring

end MeasureTheory
