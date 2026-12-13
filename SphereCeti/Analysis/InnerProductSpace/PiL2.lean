/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SphereCeti.Algebra.Group.Subgroup.Pointwise
public import SphereCeti.Algebra.Group.Submonoid.Pointwise

/-!
# Periodic repetition of a set in Euclidean space

For a finite index type `ι` and `c : ℝ`, the scaled integer vectors `c z` with `z : ι → ℤ` form
the `ℤ`-submodule `c ℤ^ι = c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)` of
`EuclideanSpace ℝ ι`.  For `c ≠ 0` it is a full-rank lattice; for `c = 0` it is `{0}`.

The periodic repetition `S.periodicRepetition c` of a set `S` is the pointwise sum `S + c ℤ^ι`:
the points `s + c z` with `s ∈ S` and `z : ι → ℤ`.  It is the least set that contains `S` and is
invariant under translation by the vectors of `c ℤ^ι`.  These algebraic facts hold for the sum
`S + H` of a set and any additive subgroup `H` of an additive commutative group, and are specialized
here to `H = c ℤ^ι`: the invariance is proved in `SphereCeti.Algebra.Group.Subgroup.Pointwise`, and
the least-superset characterization, which needs no inverses, for any additive submonoid in
`SphereCeti.Algebra.Group.Submonoid.Pointwise`.

## Main definitions

* `Set.periodicRepetition S c`: the periodic repetition `S + c ℤ^ι` of `S`.

## Main statements

* `EuclideanSpace.mem_smul_span_basisFun_iff`: the vectors of `c ℤ^ι` are the vectors `c z` with
  `z : ι → ℤ`.
* `Set.periodicRepetition_eq_iUnion_vadd`: the periodic repetition of `S` is the union of the
  cosets `s + c ℤ^ι` for `s ∈ S`.
* `Set.mem_periodicRepetition`, `Set.mem_periodicRepetition_iff_exists_sub_mem`: the points of
  `S.periodicRepetition c` are the points `s + c z` with `s ∈ S` and `z : ι → ℤ`, that is, the
  points congruent modulo `c ℤ^ι` to a point of `S`.
* `Set.subset_periodicRepetition`: the periodic repetition of `S` contains `S`.
* `Set.add_mem_periodicRepetition_iff`: the periodic repetition is invariant under translation by
  the vectors of `c ℤ^ι`.
* `Set.periodicRepetition_subset_iff`, `Set.isLeast_periodicRepetition`: the periodic repetition
  of `S` is the least set that contains `S` and is invariant under translation by `c ℤ^ι`.

## References

* H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157
  (2003), 689–714, Appendix A: the spheres of a packing that lie in a large fundamental cell of a
  lattice, repeated along the lattice, form periodic packings whose densities come arbitrarily
  close to the greatest packing density.
-/

public section

open Submodule
open scoped Pointwise

variable {ι : Type*} [Fintype ι]

namespace EuclideanSpace

/-- A vector lies in `c ℤ^ι = c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)` if and
only if it is `c z` for some `z : ι → ℤ`. -/
theorem mem_smul_span_basisFun_iff {c : ℝ} {v : EuclideanSpace ℝ ι} :
    v ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔
      ∃ z : ι → ℤ, WithLp.toLp 2 (fun i ↦ c * z i) = v := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Module.Basis.mem_span_iff_repr_mem] at hw
    choose z hz using hw
    refine ⟨z, ?_⟩
    ext i
    have hzi := hz i
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      algebraMap_int_eq, eq_intCast] at hzi
    simp [hzi]
  · rintro ⟨z, rfl⟩
    refine ⟨WithLp.toLp 2 fun i ↦ (z i : ℝ), ?_, ?_⟩
    · rw [Module.Basis.mem_span_iff_repr_mem]
      exact fun i ↦ ⟨z i, by simp⟩
    · ext i
      simp

end EuclideanSpace

namespace Set

/-- The periodic repetition of a set `S` along `c ℤ^ι`: the pointwise sum `S + c ℤ^ι`, the points
`s + c z` with `s ∈ S` and `z : ι → ℤ`. -/
noncomputable def periodicRepetition (S : Set (EuclideanSpace ℝ ι)) (c : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  S + (c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :
    Submodule ℤ (EuclideanSpace ℝ ι))

/-- The periodic repetition of `S` along `c ℤ^ι` is the pointwise sum `S + c ℤ^ι`. -/
theorem periodicRepetition_def (S : Set (EuclideanSpace ℝ ι)) (c : ℝ) :
    S.periodicRepetition c = S + (c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :
      Submodule ℤ (EuclideanSpace ℝ ι)) :=
  (rfl)

/-- The periodic repetition of `S` along `c ℤ^ι` is the union of the cosets `s + c ℤ^ι` for
`s ∈ S`. -/
theorem periodicRepetition_eq_iUnion_vadd (S : Set (EuclideanSpace ℝ ι)) (c : ℝ) :
    S.periodicRepetition c = ⋃ s ∈ S, s +ᵥ
      ((c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :
        Submodule ℤ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) := by
  simp only [periodicRepetition_def, ← Set.iUnion_add_left_image, ← Set.image_vadd, vadd_eq_add]

/-- A point lies in the periodic repetition of `S` along `c ℤ^ι` if and only if it is `s + c z` for
some `s ∈ S` and `z : ι → ℤ`. -/
@[simp]
theorem mem_periodicRepetition {S : Set (EuclideanSpace ℝ ι)} {c : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ S.periodicRepetition c ↔
      ∃ s ∈ S, ∃ z : ι → ℤ, s + WithLp.toLp 2 (fun i ↦ c * z i) = x := by
  simp only [periodicRepetition_def, Set.mem_add, SetLike.mem_coe,
    EuclideanSpace.mem_smul_span_basisFun_iff]
  constructor
  · rintro ⟨s, hs, _, ⟨z, rfl⟩, rfl⟩
    exact ⟨s, hs, z, rfl⟩
  · rintro ⟨s, hs, z, rfl⟩
    exact ⟨s, hs, _, ⟨z, rfl⟩, rfl⟩

/-- Check that `simp` reduces membership in a periodic repetition to its defining formula. -/
example {S : Set (EuclideanSpace ℝ ι)} {c : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ S.periodicRepetition c ↔
      ∃ s ∈ S, ∃ z : ι → ℤ, s + WithLp.toLp 2 (fun i ↦ c * z i) = x := by
  simp

/-- A point `x` lies in the periodic repetition of `S` along `c ℤ^ι` if and only if `x - s` lies in
`c ℤ^ι` for some `s ∈ S`. -/
theorem mem_periodicRepetition_iff_exists_sub_mem {S : Set (EuclideanSpace ℝ ι)} {c : ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ S.periodicRepetition c ↔
      ∃ s ∈ S, x - s ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :=
  mem_add_iff_exists_sub_mem

/-- A set is contained in its periodic repetition. -/
theorem subset_periodicRepetition (S : Set (EuclideanSpace ℝ ι)) (c : ℝ) :
    S ⊆ S.periodicRepetition c := by
  rw [periodicRepetition_def]
  exact Set.subset_add_left S (zero_mem _)

/-- The periodic repetition of `S` along `c ℤ^ι` is invariant under translation by every vector of
`c ℤ^ι`. -/
@[grind =]
theorem add_mem_periodicRepetition_iff {S : Set (EuclideanSpace ℝ ι)} {c : ℝ}
    {v x : EuclideanSpace ℝ ι}
    (hv : v ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) :
    v + x ∈ S.periodicRepetition c ↔ x ∈ S.periodicRepetition c :=
  add_mem_add_addSubgroup_iff hv

/-- Check that `grind` removes a translation by a vector of `c ℤ^ι` from a membership in a periodic
repetition. -/
example {S : Set (EuclideanSpace ℝ ι)} {c : ℝ} {v x : EuclideanSpace ℝ ι}
    (hv : v ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis))
    (hx : x ∈ S.periodicRepetition c) :
    v + x ∈ S.periodicRepetition c := by
  grind

-- A pre-lemma (`↓`): otherwise `mem_periodicRepetition` unfolds the membership first.
/-- The periodic repetition of `S` along `c ℤ^ι` is invariant under translation by the vector `c z`
of `c ℤ^ι`, for every `z : ι → ℤ`. -/
@[simp ↓]
theorem toLp_add_mem_periodicRepetition_iff {S : Set (EuclideanSpace ℝ ι)} {c : ℝ} {z : ι → ℤ}
    {x : EuclideanSpace ℝ ι} :
    WithLp.toLp 2 (fun i ↦ c * z i) + x ∈ S.periodicRepetition c ↔ x ∈ S.periodicRepetition c :=
  add_mem_periodicRepetition_iff (EuclideanSpace.mem_smul_span_basisFun_iff.mpr ⟨z, rfl⟩)

/-- Check that `simp` removes a translation by a vector of `c ℤ^ι` from a membership. -/
example {S : Set (EuclideanSpace ℝ ι)} {c : ℝ} {z : ι → ℤ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ S.periodicRepetition c) :
    WithLp.toLp 2 (fun i ↦ c * z i) + x ∈ S.periodicRepetition c := by
  simpa using hx

/-- The periodic repetition of `S` along `c ℤ^ι` is contained in a set `T` invariant under
translation by `c ℤ^ι` if and only if `S` is. -/
theorem periodicRepetition_subset_iff {S T : Set (EuclideanSpace ℝ ι)} {c : ℝ}
    (hT : ∀ v ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis), ∀ x ∈ T, v + x ∈ T) :
    S.periodicRepetition c ⊆ T ↔ S ⊆ T :=
  add_addSubmonoid_subset_iff hT

/-- The periodic repetition of `S` along `c ℤ^ι` is the least set that contains `S` and is
invariant under translation by `c ℤ^ι`. -/
theorem isLeast_periodicRepetition (S : Set (EuclideanSpace ℝ ι)) (c : ℝ) :
    IsLeast {T | S ⊆ T ∧
        ∀ v ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis), ∀ x ∈ T, v + x ∈ T}
      (S.periodicRepetition c) :=
  isLeast_add_addSubmonoid S _

end Set
