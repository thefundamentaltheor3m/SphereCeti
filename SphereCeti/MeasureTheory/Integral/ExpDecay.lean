/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

import SphereCeti.Analysis.SpecialFunctions.Exp

/-!
# Polynomial moments under an integrable exponential weight

If `‖f t‖ * exp (-σ * t)` is integrable on a ray `(a, ∞)` with `0 ≤ a`, with respect to any
measure `μ` on `ℝ`, then so is every polynomial moment `t ^ n * ‖f t‖ * exp (-b * t)` with a
strictly larger rate `σ < b`: the exponential gap `exp (-(b - σ) * t)` absorbs the polynomial
weight `t ^ n`. No measurability of `f` beyond that of the weighted function is assumed.

## Main statements

* `MeasureTheory.integrableOn_pow_mul_norm_mul_exp_neg_mul`: integrability of the polynomial
  moments `t ^ n * ‖f t‖ * exp (-b * t)` on `(a, ∞)` for `σ < b`.
-/

public section

open Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a σ b : ℝ} {μ : Measure ℝ}

/-- If `‖f t‖ * exp (-σ * t)` is `μ`-integrable on `(a, ∞)` with `0 ≤ a`, then every polynomial
moment `t ^ n * ‖f t‖ * exp (-b * t)` with `σ < b` is `μ`-integrable there. -/
theorem integrableOn_pow_mul_norm_mul_exp_neg_mul (ha : 0 ≤ a)
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ) (hb : σ < b) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * ‖f t‖ * Real.exp (-b * t)) (Ioi a) μ := by
  -- `‖f‖` is the weighted function times the continuous factor `exp (σ * t)`.
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ ‖f t‖) (μ.restrict (Ioi a)) := by
    refine (hw.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (σ * t)).aestronglyMeasurable).congr
      (.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      mul_one]
  refine (hw.const_mul ((n.factorial : ℝ) / (b - σ) ^ n)).mono'
    (((by fun_prop : Continuous fun t : ℝ ↦ t ^ n).aestronglyMeasurable.mul hm).mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-b * t)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := ha.trans ht.le
  have hexp : Real.exp (-b * t) = Real.exp (-(b - σ) * t) * Real.exp (-σ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    t ^ n * ‖f t‖ * Real.exp (-b * t) =
        (t ^ n * Real.exp (-(b - σ) * t)) * (‖f t‖ * Real.exp (-σ * t)) := by
      rw [hexp]
      ring
    _ ≤ (n.factorial : ℝ) / (b - σ) ^ n * (‖f t‖ * Real.exp (-σ * t)) := by
      gcongr
      exact Real.pow_mul_exp_neg_mul_le_factorial_div_pow (sub_pos.mpr hb) ht0 n

end MeasureTheory
