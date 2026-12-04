/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The substitution `u = 1/t` on the ray `(1, ∞)`

For every function `h : ℝ → E` into a real normed space,
`∫_{(1, ∞)} h(u) du = ∫_{(0, 1]} t⁻² h(t⁻¹) dt`.  No integrability of `h` is assumed.

## Main statements

* `MeasureTheory.integral_Ioi_one_eq_integral_Ioc`: `∫_{(1, ∞)} h = ∫_{(0, 1]} t⁻² h(t⁻¹)`.
-/

public section

open Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `u = 1/t` carries an integral over the ray `(1, ∞)` onto one over `(0, 1]`:
`∫_{(1, ∞)} h(u) du = ∫_{(0, 1]} t⁻² h(t⁻¹) dt` for every `h : ℝ → E`. -/
theorem integral_Ioi_one_eq_integral_Ioc (h : ℝ → E) :
    ∫ u in Ioi (1 : ℝ), h u = ∫ t in Ioc (0 : ℝ) 1, (t ^ 2)⁻¹ • h t⁻¹ := by
  have himage : (fun u : ℝ ↦ u⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [image_inv_eq_inv, inv_Ioi₀ one_pos, inv_one]
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(u ^ 2)⁻¹) (Ioi 1) u :=
    fun u hu ↦ (hasDerivAt_inv (by linarith [mem_Ioi.mp hu] : u ≠ 0)).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    inv_injective.injOn fun t : ℝ ↦ (t ^ 2)⁻¹ • h t⁻¹
  rw [himage, ← integral_Ioc_eq_integral_Ioo] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : u ≠ 0 := by linarith [mem_Ioi.mp hu]
  rw [abs_neg, abs_of_pos (by positivity), inv_pow, inv_inv, inv_inv, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hu0), one_smul]

end MeasureTheory
