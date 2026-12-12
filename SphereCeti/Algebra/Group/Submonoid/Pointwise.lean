/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# The sum of a set and an additive submonoid

Let `H` be an additive submonoid of an additive commutative monoid `E`, given as a term of any
`AddSubmonoidClass`, such as `AddSubmonoid E`, an additive subgroup, or a submodule.  The pointwise
sum `S + H` of a set `S` and `H` is the least set that contains `S` and is closed under translation
by the elements of `H`.  No inverses are needed, so this also covers saturation under a submonoid
such as the natural multiples `ℕ ∙ v` of an element `v`.

## Main statements

* `Set.add_addSubmonoid_subset_iff`, `Set.isLeast_add_addSubmonoid`: `S + H` is the least set that
  contains `S` and is closed under translation by `H`.
-/

public section

open scoped Pointwise

variable {E K : Type*} [AddCommMonoid E] [SetLike K E] [AddSubmonoidClass K E]

namespace Set

/-- The sum `S + H` of a set `S` and an additive submonoid `H` is contained in a set `T` closed
under translation by `H` if and only if `S` is. -/
theorem add_addSubmonoid_subset_iff {S T : Set E} {H : K} (hT : ∀ v ∈ H, ∀ x ∈ T, v + x ∈ T) :
    S + (H : Set E) ⊆ T ↔ S ⊆ T := by
  refine ⟨(subset_add_left S (zero_mem H)).trans, fun hST x hx ↦ ?_⟩
  obtain ⟨s, hs, v, hv, rfl⟩ := mem_add.mp hx
  rw [add_comm]
  exact hT v hv s (hST hs)

/-- The sum `S + H` of a set `S` and an additive submonoid `H` is the least set that contains `S`
and is closed under translation by `H`. -/
theorem isLeast_add_addSubmonoid (S : Set E) (H : K) :
    IsLeast {T | S ⊆ T ∧ ∀ v ∈ H, ∀ x ∈ T, v + x ∈ T} (S + (H : Set E)) := by
  refine ⟨⟨subset_add_left S (zero_mem H), ?_⟩,
    fun _ hT ↦ (add_addSubmonoid_subset_iff hT.2).mpr hT.1⟩
  intro v hv x hx
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨s, hs, v + w, add_mem hv hw, add_left_comm s v w⟩

end Set
