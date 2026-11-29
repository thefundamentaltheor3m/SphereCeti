/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.LiminfLimsup

/-!
# Filter-limit positivity criteria for measures

For a measure `μ` on an arbitrary measurable space `E`, if the upper limit along a filter `l` of
normalized measures `μ (s ∩ t i) / d i` is strictly positive, then `s` itself has strictly positive
measure.

The proof extracts a strictly positive quotient along `l` via `Filter.frequently_lt_of_lt_limsup`
(which applies to arbitrary filters, including `⊥`) and concludes via `ENNReal.div_pos_iff` and
`MeasureTheory.measure_pos_of_superset`.

## Main statements

* `MeasureTheory.Measure.measure_pos_of_limsup_measure_inter_div_pos`: positive upper density
  along any family of sets, denominator family, and filter forces positive measure.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Positive upper density along any family of sets, denominator family, and filter implies
positive measure. -/
theorem measure_pos_of_limsup_measure_inter_div_pos {E ι : Type*} [MeasurableSpace E]
    (μ : Measure E) {s : Set E} {t : ι → Set E} {d : ι → ℝ≥0∞} {l : Filter ι}
    (h : 0 < limsup (fun i ↦ μ (s ∩ t i) / d i) l) :
    0 < μ s := by
  obtain ⟨i, hi⟩ := (frequently_lt_of_lt_limsup (h := h)).exists
  exact measure_pos_of_superset Set.inter_subset_left (ENNReal.div_pos_iff.mp hi).1

end MeasureTheory.Measure
