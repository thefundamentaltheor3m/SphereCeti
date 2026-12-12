/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import SphereCeti.Analysis.SpecialFunctions.Exp

/-!
# Polynomial weights against exponential decay in the square root

Decay of the form `exp (-b * √r)` still dominates every polynomial weight on `r ≥ 0`: the weight
`r ^ k` is `(√r) ^ (2 * k)`, so the polynomial-exponential bound for `√r` applies with exponent
`2 * k`.

## Main statements

* `Real.pow_mul_exp_neg_mul_sqrt_le_factorial_div_pow`:
  `r ^ k * exp (-b * √r) ≤ (2 * k) ! / b ^ (2 * k)` for `0 < b` and `0 ≤ r`.
-/

public section

open scoped Nat

namespace Real

/-- Exponential decay in `√r` dominates the polynomial weight `r ^ k` on `r ≥ 0`, with constant
`(2 * k) ! / b ^ (2 * k)`. -/
theorem pow_mul_exp_neg_mul_sqrt_le_factorial_div_pow {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (k : ℕ) : r ^ k * exp (-b * √r) ≤ (2 * k) ! / b ^ (2 * k) := by
  have h := pow_mul_exp_neg_mul_le_factorial_div_pow hb (sqrt_nonneg r) (2 * k)
  rwa [pow_mul, sq_sqrt hr] at h

end Real
