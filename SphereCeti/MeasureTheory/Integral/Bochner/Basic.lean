/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of products with a non-measurable factor

If `f` is not almost everywhere strongly measurable and `c` is almost everywhere strongly
measurable and almost everywhere nonzero, then `f * c` is not almost everywhere strongly measurable
either, so its Bochner integral is `0`.

## Main statements

* `MeasureTheory.integral_mul_eq_zero_of_not_aestronglyMeasurable`: `∫ f * c = 0` when `f` is not
  a.e. strongly measurable and `c` is a.e. strongly measurable and a.e. nonzero.
-/

public section

namespace MeasureTheory

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜] [NormedSpace ℝ 𝕜]

/-- If `f` is not a.e. strongly measurable and `c` is a.e. strongly measurable and a.e. nonzero,
then `∫ f * c = 0`: the product is not a.e. strongly measurable either. -/
theorem integral_mul_eq_zero_of_not_aestronglyMeasurable {f c : α → 𝕜}
    (hf : ¬ AEStronglyMeasurable f μ) (hc : AEStronglyMeasurable c μ) (hc0 : ∀ᵐ x ∂μ, c x ≠ 0) :
    ∫ x, f x * c x ∂μ = 0 :=
  integral_non_aestronglyMeasurable fun h ↦ hf <| (aestronglyMeasurable_fun_smul_iff₀ hc hc0).mp <|
    h.congr (ae_of_all _ fun x ↦ mul_comm (f x) (c x))

end MeasureTheory
