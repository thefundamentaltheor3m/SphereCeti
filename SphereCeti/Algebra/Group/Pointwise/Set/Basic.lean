/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Membership in the sum of two sets

In an additive commutative group, a point lies in the pointwise sum `S + T` of two sets exactly when
its difference with some point of `S` lies in `T`.

## Main statements

* `Set.mem_add_iff_exists_sub_mem`: a point `x` lies in the sum `S + T` of two sets if and only if
  `x - s ∈ T` for some `s ∈ S`.
-/

public section

open scoped Pointwise

variable {E : Type*} [AddCommGroup E]

namespace Set

/-- A point `x` lies in the sum `S + T` of two sets if and only if `x - s ∈ T` for some `s ∈ S`. -/
theorem mem_add_iff_exists_sub_mem {S T : Set E} {x : E} :
    x ∈ S + T ↔ ∃ s ∈ S, x - s ∈ T := by
  rw [Set.mem_add]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨x - s, h, ?_⟩⟩
  · rintro ⟨v, hv, rfl⟩
    rwa [add_sub_cancel_left]
  · exact add_sub_cancel s x

end Set
