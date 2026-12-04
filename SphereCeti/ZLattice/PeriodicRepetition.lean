/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# The period lattice of a periodic repetition

For `c : ℝ`, the scaled integer vectors `c z` with `z : ι → ℤ` form the `ℤ`-submodule
`c ℤ^ι = c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)` of `EuclideanSpace ℝ ι`,
a full-rank lattice for `c ≠ 0`.  Its covolume is `|c|ⁿ` in dimension `n`, for every real `c`.
The periodic repetition `S.periodicRepetition c` of a set `S` is the union of the cosets
`s + c ℤ^ι` for `s ∈ S`.  These are the period lattice and the orbits of the periodic packing
obtained by repeating the centers in a box.

## Main statements

* `EuclideanSpace.covolume_smul_span_basisFun`: `c ℤ^ι` has covolume `|c|ⁿ`.
* `Set.periodicRepetition_eq_iUnion_vadd`: the periodic repetition of `S` along `c ℤ^ι` is the
  union of the cosets `s + c ℤ^ι` for `s ∈ S`.
-/

public section

open Module Submodule
open scoped Pointwise

variable {ι : Type*} [Fintype ι]

namespace EuclideanSpace

-- A pre-lemma (`↓`): simp would otherwise first rewrite `⇑(basisFun ι ℝ).toBasis` to
-- `⇑(basisFun ι ℝ)` and apply `ZLattice.covolume_smul`, so this lemma would never fire.
/-- The lattice `c ℤ^ι` has covolume `|c|ⁿ`, where `n` is the cardinality of `ι`. -/
@[simp ↓]
theorem covolume_smul_span_basisFun (c : ℝ) :
    ZLattice.covolume (c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) =
      |c| ^ Fintype.card ι := by
  have hU := ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)
  rw [← (EuclideanSpace.basisFun ι ℝ).coe_toBasis] at hU
  refine (ZLattice.covolume_smul (span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis))
    (c := c)).trans ?_
  rw [hU.covolume_eq_one, mul_one, finrank_euclideanSpace]

/-- Check that `simp` evaluates the covolume of the lattice `2 ℤ^ι`. -/
example : ZLattice.covolume ((2 : ℝ) • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) =
    2 ^ Fintype.card ι := by
  simp

end EuclideanSpace

namespace Set

/-- The periodic repetition of `S` along `c ℤ^ι` is the union of the cosets `s + c ℤ^ι` for
`s ∈ S`. -/
theorem periodicRepetition_eq_iUnion_vadd (S : Set (EuclideanSpace ℝ ι)) (c : ℝ) :
    S.periodicRepetition c = ⋃ s ∈ S, s +ᵥ
      ((c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :
        Submodule ℤ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) := by
  simp only [periodicRepetition_def, ← Set.iUnion_add_left_image, ← Set.image_vadd, vadd_eq_add]

end Set
