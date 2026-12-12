/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import SphereCeti.Algebra.Group.Pointwise.Set.Basic

/-!
# The sum of a set and an additive subgroup

Let `H` be an additive subgroup of an additive commutative group `E`, given as a term of any
`AddSubgroupClass`, such as `AddSubgroup E` or a period lattice `Λ : Submodule ℤ E`.  The
pointwise sum `S + H` of a set `S` and `H` consists of the points congruent modulo `H` to a point
of `S`.  It is invariant under translation by the vectors of `H`, a fact that needs the inverses
in `H`.

The description by congruence is `Set.mem_add_iff_exists_sub_mem`, which holds for the sum of any
two sets and is proved in `SphereCeti.Algebra.Group.Pointwise.Set.Basic`.  The characterization of
`S + H` as the least set that contains `S` and is invariant under translation by `H` needs no
inverses: it is `Set.add_addSubmonoid_subset_iff` and `Set.isLeast_add_addSubmonoid` in
`SphereCeti.Algebra.Group.Submonoid.Pointwise`, which apply to an additive subgroup because every
`AddSubgroupClass` is an `AddSubmonoidClass`.

## Main statements

* `Set.add_mem_add_addSubgroup_iff`: `S + H` is invariant under translation by the vectors of `H`.
-/

public section

open scoped Pointwise

variable {E K : Type*} [AddCommGroup E] [SetLike K E] [AddSubgroupClass K E]

namespace Set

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

end Set
