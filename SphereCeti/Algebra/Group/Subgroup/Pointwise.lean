/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# The sum of a set and an additive subgroup

Let `H` be an additive subgroup of an additive commutative group `E`, given as a term of any
`AddSubgroupClass`, such as `AddSubgroup E` or a period lattice `Λ : Submodule ℤ E`.  The
pointwise sum `S + H` of a set `S` and `H` consists of the points congruent modulo `H` to a point
of `S`.  It is invariant under translation by the vectors of `H`, and it is the least set that
contains `S` and is invariant under translation by `H`.

## Main statements

* `Set.mem_add_iff_exists_sub_mem`: a point `x` lies in the sum `S + T` of two sets if and only if
  `x - s ∈ T` for some `s ∈ S`; for an additive subgroup `T = H`, the points of `S + H` are the
  points congruent modulo `H` to a point of `S`.
* `Set.add_mem_add_addSubgroup_iff`: `S + H` is invariant under translation by the vectors of `H`.
* `Set.add_addSubgroup_subset_iff`, `Set.isLeast_add_addSubgroup`: `S + H` is the least set that
  contains `S` and is invariant under translation by `H`.
-/

public section

open scoped Pointwise

variable {E K : Type*} [AddCommGroup E]

namespace Set

/-- A point `x` lies in the sum `S + T` of two sets if and only if `x - s ∈ T` for some `s ∈ S`. -/
theorem mem_add_iff_exists_sub_mem {S T : Set E} {x : E} :
    x ∈ S + T ↔ ∃ s ∈ S, x - s ∈ T := by
  rw [Set.mem_add]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨x - s, h, ?_⟩⟩
  · rintro ⟨v, hv, rfl⟩
    rwa [add_sub_cancel_left]
  · exact add_sub_cancel s x

variable [SetLike K E] [AddSubgroupClass K E]

/-- The sum `S + H` of a set `S` and an additive subgroup `H` is invariant under translation by
every vector of `H`. -/
@[grind =]
theorem add_mem_add_addSubgroup_iff {S : Set E} {H : K} {v x : E} (hv : v ∈ H) :
    v + x ∈ S + (H : Set E) ↔ x ∈ S + (H : Set E) := by
  simp only [mem_add_iff_exists_sub_mem, SetLike.mem_coe, add_sub_assoc, add_mem_cancel_left hv]

/-- Check that `grind` removes a translation by a vector of `H` from a membership in `S + H`. -/
example {S : Set E} {H : K} {v x : E} (hv : v ∈ H) (hx : x ∈ S + (H : Set E)) :
    v + x ∈ S + (H : Set E) := by
  grind

/-- The sum `S + H` of a set `S` and an additive subgroup `H` is contained in a set `T` invariant
under translation by `H` if and only if `S` is. -/
theorem add_addSubgroup_subset_iff {S T : Set E} {H : K} (hT : ∀ v ∈ H, ∀ x ∈ T, v + x ∈ T) :
    S + (H : Set E) ⊆ T ↔ S ⊆ T := by
  refine ⟨(Set.subset_add_left S (zero_mem H)).trans, fun hST x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := mem_add_iff_exists_sub_mem.mp hx
  simpa using hT (x - s) hxs s (hST hs)

/-- The sum `S + H` of a set `S` and an additive subgroup `H` is the least set that contains `S`
and is invariant under translation by `H`. -/
theorem isLeast_add_addSubgroup (S : Set E) (H : K) :
    IsLeast {T | S ⊆ T ∧ ∀ v ∈ H, ∀ x ∈ T, v + x ∈ T} (S + (H : Set E)) :=
  ⟨⟨Set.subset_add_left S (zero_mem H), fun _ hv _ ↦ (add_mem_add_addSubgroup_iff hv).mpr⟩,
    fun _ hT ↦ (add_addSubgroup_subset_iff hT.2).mpr hT.1⟩

end Set
