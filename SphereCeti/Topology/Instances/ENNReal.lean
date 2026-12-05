/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Multiplicative upper-limit invariance in `ℝ≥0∞`

If an `ℝ≥0∞`-valued family `w` tends to `1` along a filter `l`, then multiplying any family `v` by
`w` preserves `limsup v l` without assuming finiteness of `limsup v l` or non-triviality of `l`.
This is the multiplicative counterpart of Mathlib's `ENNReal.limsup_add_of_right_tendsto_zero`,
allowing asymptotic volume-ratio factors tending to `1` to drop out of upper-limit comparisons.

## Main statements

* `ENNReal.limsup_mul_of_right_tendsto_one`: if `w → 1` along `l`, then
  `limsup (v * w) l = limsup v l`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace ENNReal

/-- If `w → 1` along a filter `l`, then multiplying an `ℝ≥0∞`-valued family `v` by `w` preserves
its upper limit along `l`. -/
theorem limsup_mul_of_right_tendsto_one {α : Type*} {l : Filter α}
    {v w : α → ℝ≥0∞} (hw : Tendsto w l (𝓝 1)) :
    limsup (v * w) l = limsup v l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hsup : limsup w l = 1 := hw.limsup_eq
  have hinf : liminf w l = 1 := hw.liminf_eq
  refine le_antisymm ?_ ?_
  · calc
      limsup (v * w) l ≤ limsup v l * limsup w l :=
        ENNReal.limsup_mul_le'
          (Or.inr (by rw [hsup]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hsup]; exact one_ne_zero))
      _ = limsup v l := by rw [hsup, mul_one]
  · calc
      limsup v l = limsup v l * liminf w l := by rw [hinf, mul_one]
      _ ≤ limsup (v * w) l := ENNReal.le_limsup_mul

end ENNReal
