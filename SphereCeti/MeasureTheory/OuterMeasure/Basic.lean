/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Filter-limit positivity criteria for outer measures

For any outer measure or measure `μ` (`OuterMeasureClass`), if the upper limit along a filter `l`
of normalized intersections `μ (s ∩ t i) / d i` is strictly positive, then `s` itself has strictly
positive measure. This is used to deduce that a set with strictly positive upper asymptotic density
has positive measure (and in particular is nonempty), without requiring a measurable space.

## Main statements

* `MeasureTheory.measure_pos_of_limsup_measure_inter_div_pos`: a strictly positive upper limit of
  normalized intersections `μ (s ∩ t i) / d i` along any filter implies `0 < μ s`.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

/-- A strictly positive upper limit of normalized intersections `μ (s ∩ t i) / d i` along any
filter implies that `s` has strictly positive measure. -/
theorem measure_pos_of_limsup_measure_inter_div_pos {E ι F : Type*}
    [FunLike F (Set E) ℝ≥0∞] [OuterMeasureClass F E] {μ : F}
    {s : Set E} {t : ι → Set E} {d : ι → ℝ≥0∞} {l : Filter ι}
    (h : 0 < limsup (fun i ↦ μ (s ∩ t i) / d i) l) :
    0 < μ s := by
  obtain ⟨i, hi⟩ := (frequently_lt_of_lt_limsup (h := h)).exists
  exact measure_pos_of_superset Set.inter_subset_left (ENNReal.div_pos_iff.mp hi).1

end MeasureTheory
