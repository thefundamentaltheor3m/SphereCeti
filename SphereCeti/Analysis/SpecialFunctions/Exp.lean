/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Polynomial weights against decaying exponentials

A decaying exponential `exp (-d * t)` dominates every polynomial weight on `t ≥ 0`, with the
explicit constant `n ! / d ^ n` for the weight `t ^ n`. This is a quantitative form of Mathlib's
`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`, useful when a decay estimate must hold uniformly
on the whole half-line.

## Main statements

* `Real.pow_mul_exp_neg_mul_le_factorial_div_pow`: `t ^ n * exp (-d * t) ≤ n ! / d ^ n` for
  `0 < d` and `0 ≤ t`.
-/

public section

open scoped Nat

namespace Real

/-- A decaying exponential dominates the polynomial weight `t ^ n` on `t ≥ 0`, with constant
`n ! / d ^ n`. -/
theorem pow_mul_exp_neg_mul_le_factorial_div_pow {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (n : ℕ) :
    t ^ n * exp (-d * t) ≤ n ! / d ^ n := by
  have h := pow_div_factorial_le_exp (d * t) (mul_nonneg hd.le ht) n
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (pow_pos hd n), neg_mul, exp_neg]
  calc t ^ n * (exp (d * t))⁻¹ * d ^ n = (d * t) ^ n / exp (d * t) := by ring
    _ ≤ n ! := (div_le_iff₀ (exp_pos _)).2 (h.trans_eq (mul_comm _ _))

end Real
