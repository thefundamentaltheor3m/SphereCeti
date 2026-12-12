/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of scalar multiples of a non-measurable function

If `f : α → F` is not almost everywhere strongly measurable and the scalar function `c : α → 𝕜` is
almost everywhere strongly measurable and almost everywhere nonzero, then `c • f` is not almost
everywhere strongly measurable either, so its Bochner integral is `0`.

## Main statements

* `MeasureTheory.integral_smul_eq_zero_of_not_aestronglyMeasurable`: `∫ c • f = 0` when `f` is
  not a.e. strongly measurable and `c` is a.e. strongly measurable and a.e. nonzero.
-/

public section

namespace MeasureTheory

variable {α 𝕜 F : Type*} [MeasurableSpace α] {μ : Measure α} [GroupWithZero 𝕜]
  [TopologicalSpace 𝕜] [ContinuousInv₀ 𝕜] [TopologicalSpace.MetrizableSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MulAction 𝕜 F] [ContinuousSMul 𝕜 F]

/-- If `f` is not a.e. strongly measurable and the scalar function `c` is a.e. strongly measurable
and a.e. nonzero, then `∫ c • f = 0`: the scalar multiple is not a.e. strongly measurable
either. -/
theorem integral_smul_eq_zero_of_not_aestronglyMeasurable {f : α → F} {c : α → 𝕜}
    (hf : ¬ AEStronglyMeasurable f μ) (hc : AEStronglyMeasurable c μ) (hc0 : ∀ᵐ x ∂μ, c x ≠ 0) :
    ∫ x, c x • f x ∂μ = 0 :=
  integral_non_aestronglyMeasurable fun h ↦ hf <| (aestronglyMeasurable_fun_smul_iff₀ hc hc0).mp h

end MeasureTheory
