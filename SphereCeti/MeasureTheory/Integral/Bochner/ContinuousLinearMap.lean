/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of almost everywhere real functions

The Bochner integral of an almost everywhere real-valued complex function is real, so
multiplying it by `I` gives a purely imaginary number. No integrability is assumed: Mathlib's
conjugation identity `integral_conj` holds for totalized integrals. This applies, for example,
to a real kernel integrated along a vertical contour, whose tangent vector is `I`.

## Main statements

* `MeasureTheory.re_I_mul_integral_eq_zero`: `(I * ∫ t, f t ∂μ).re = 0` when `f` is almost
  everywhere real.
-/

public section

open Complex
open scoped ComplexConjugate

namespace MeasureTheory

/-- Multiplication by `I` makes the integral of an almost everywhere real function purely
imaginary. -/
theorem re_I_mul_integral_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hreal : ∀ᵐ t ∂μ, (f t).im = 0) : (I * ∫ t, f t ∂μ).re = 0 := by
  have hconj : conj (∫ t, f t ∂μ) = ∫ t, f t ∂μ := by
    rw [← integral_conj]
    exact integral_congr_ae (hreal.mono fun t ht ↦ conj_eq_iff_im.mpr ht)
  simp [mul_re, conj_eq_iff_im.mp hconj]

end MeasureTheory
