/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Isometry invariance of translation-invariant measures via Hausdorff measure

On a finite-dimensional real normed space `E`, every self-isometry `f : E → E` preserves every
σ-finite translation-invariant Borel measure `μ` (in particular, every translation-invariant Borel
measure finite on compact sets and every additive Haar measure), without assuming surjectivity of
`f`.

This is the general translation-invariant counterpart to `Isometry.euclideanHausdorffMeasure_image`
in `Mathlib.Geometry.Euclidean.Volume.Measure` (isometry invariance of Euclidean-normalized
Hausdorff measure).

## Main statements

* `MeasureTheory.Measure.measure_image_of_isAddLeftInvariant_of_isometry`: every self-isometry
  preserves every σ-finite translation-invariant Borel measure on a finite-dimensional real normed
  space.
-/

public section

open Metric Module

namespace MeasureTheory.Measure

/-- Every self-isometry of a finite-dimensional real normed space preserves every σ-finite
translation-invariant Borel measure (in particular, every additive Haar measure). -/
theorem measure_image_of_isAddLeftInvariant_of_isometry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {f : E → E} (hf : Isometry f) (s : Set E) :
    μ (f '' s) = μ s := by
  rw [measure_eq_sub_vadd μ (hausdorffMeasure (finrank ℝ E))
    (s := ball (0 : E) 1) (measure_ball_pos _ 0 one_pos).ne' measure_ball_lt_top.ne]
  simp only [smul_apply, smul_eq_mul,
    hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg (finrank ℝ E)))]

end MeasureTheory.Measure
