/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# The covolume of a scaled integer lattice

For an orthonormal basis `b` of a finite-dimensional real inner product space `E` and `c : ℝ`,
the scaled cubic lattice `c • span ℤ (Set.range b)` has covolume `|c|ⁿ` in dimension `n`, for
every real `c`.  The covolume is taken for the volume of `E`, for which the parallelepiped spanned
by any orthonormal basis has volume one.

In standard coordinates, the scaled integer vectors `c z` with `z : ι → ℤ` form the `ℤ`-submodule
`c ℤ^ι = c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)` of `EuclideanSpace ℝ ι`,
a full-rank lattice for `c ≠ 0`.  It is the period lattice of the periodic packing obtained by
repeating the centers in a box, and `simp` evaluates its covolume.

## Main statements

* `ZLattice.covolume_smul_span_orthonormalBasis`: for an orthonormal basis `b`, the lattice
  `c • span ℤ (Set.range b)` has covolume `|c|ⁿ`.
* `EuclideanSpace.covolume_smul_span_basisFun`: `c ℤ^ι` has covolume `|c|ⁿ`.
-/

public section

open Module Submodule MeasureTheory
open scoped Pointwise

variable {ι : Type*} [Fintype ι]

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For an orthonormal basis `b` and `c : ℝ`, the scaled cubic lattice `c • span ℤ (Set.range b)`
has covolume `|c|ⁿ`, where `n` is the dimension of the space. -/
theorem covolume_smul_span_orthonormalBasis (b : OrthonormalBasis ι ℝ E) (c : ℝ) :
    covolume (c • span ℤ (Set.range b)) = |c| ^ finrank ℝ E := by
  rw [covolume_smul (span ℤ (Set.range b)) volume,
    (isUnimodular_span_orthonormalBasis b).covolume_eq_one, mul_one]

end ZLattice

namespace EuclideanSpace

-- A pre-lemma (`↓`): simp would otherwise first rewrite `⇑(basisFun ι ℝ).toBasis` to
-- `⇑(basisFun ι ℝ)` and apply `ZLattice.covolume_smul`, so this lemma would never fire.
/-- The lattice `c ℤ^ι` has covolume `|c|ⁿ`, where `n` is the cardinality of `ι`. -/
@[simp ↓]
theorem covolume_smul_span_basisFun (c : ℝ) :
    ZLattice.covolume (c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) =
      |c| ^ Fintype.card ι := by
  rw [OrthonormalBasis.coe_toBasis, ZLattice.covolume_smul_span_orthonormalBasis,
    finrank_euclideanSpace]

/-- Check that `simp` evaluates the covolume of the lattice `2 ℤ^ι`. -/
example : ZLattice.covolume ((2 : ℝ) • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) =
    2 ^ Fintype.card ι := by
  simp

end EuclideanSpace
