/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Isometry invariance of translation-invariant measures via Hausdorff measure

On a finite-dimensional real normed space `E`, top-dimensional Hausdorff measure
`hausdorffMeasure (Module.finrank ℝ E)` is an additive Haar measure
(`MeasureTheory.isAddHaarMeasure_hausdorffMeasure`) that is preserved by every self-isometry
(`Isometry.hausdorffMeasure_image`). By Haar uniqueness
(`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`), every translation-invariant Borel measure
`μ` that is finite on compact sets (in particular, every additive Haar measure) is a scalar
multiple of top-dimensional Hausdorff measure, and therefore is also preserved by every
self-isometry `f : E → E` without assuming surjectivity.

This is the general translation-invariant analogue of `Isometry.euclideanHausdorffMeasure_image`
in `Mathlib.Geometry.Euclidean.Volume.Measure` (for Euclidean volume).

## Main statements

* `MeasureTheory.Measure.addHaar_image_of_isometry`: every self-isometry preserves every
  translation-invariant Borel measure that is finite on compact sets.
-/

public section

open Module

namespace MeasureTheory.Measure

/-- Every self-isometry of a finite-dimensional real normed space preserves every
translation-invariant Borel measure that is finite on compact sets (in particular, every additive
Haar measure). -/
theorem addHaar_image_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]
    {f : E → E} (hf : Isometry f) (s : Set E) :
    μ (f '' s) = μ s := by
  rw [isAddLeftInvariant_eq_smul μ (hausdorffMeasure (finrank ℝ E)),
    coe_nnreal_smul_apply, coe_nnreal_smul_apply,
    hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg (finrank ℝ E)))]

end MeasureTheory.Measure
