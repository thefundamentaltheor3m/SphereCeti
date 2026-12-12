/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A rescaled arithmetic-geometric mean inequality

For nonnegative `a`, `b` and a positive scale `t`, the sum `a / t + b t` is at least
`2 √a √b`. This balances reciprocal and linear terms, including exponential decay rates.
-/

public section

namespace Real

/-- A positive rescaling preserves the arithmetic-geometric mean lower bound. -/
theorem two_mul_sqrt_mul_sqrt_le_div_add_mul {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    2 * sqrt a * sqrt b ≤ a / t + b * t := by
  have h := two_mul_le_add_mul_sq (a := sqrt a) (b := sqrt b) (inv_pos.mpr ht)
  rwa [sq_sqrt ha, sq_sqrt hb, inv_inv, ← div_eq_inv_mul, mul_comm t] at h

end Real
