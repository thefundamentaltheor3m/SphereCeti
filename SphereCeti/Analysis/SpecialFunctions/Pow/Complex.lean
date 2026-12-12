/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Half-integer powers of `z / i`

For `n = 2k`, the complex power `(z / i)^(-n/2)` is the natural power `(i / z)^k`, for every
complex `z`, including `z = 0`.  This is the factor relating the Fourier transforms of Gaussians in
dimension `n` and in even dimension `2k`.

## Main statements

* `Complex.div_I_cpow_neg_natCast_div_two`: `(z / i)^(-n/2) = (i / z)^k` when `n = 2k`.
-/

public section

namespace Complex

/-- For `n = 2k`, the complex power `(z / i)^(-n/2)` is the natural power `(i / z)^k`. -/
theorem div_I_cpow_neg_natCast_div_two {n k : ℕ} (hn : n = 2 * k) (z : ℂ) :
    (z / I) ^ (-(n : ℂ) / 2) = (I / z) ^ k := by
  simp [hn, neg_div, cpow_neg, ← inv_pow, inv_div, -div_I]

end Complex
