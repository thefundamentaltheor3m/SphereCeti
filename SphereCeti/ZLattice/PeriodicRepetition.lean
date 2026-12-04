/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.MeasureTheory.Measure.Haar.EuclideanSpace
public import SphereCeti.ZLattice.BallCount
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
* `EuclideanSpace.tendsto_ncard_closedBall_inter_periodicRepetition_div_volume`: for a finite
  subset `S` of a translated box of radius `R` and `2R < |c|`, the number of points of the
  repetition of `S` along `c ℤ^ι` in the ball of radius `T`, divided by the volume of the ball,
  tends to `#S / |c|ⁿ`.
-/

public section

open Filter Metric MeasureTheory Module Submodule
open scoped Pointwise Topology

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

namespace EuclideanSpace

/-- For a finite subset `S` of a translated box of radius `R` and `2R < |c|`, the number of points
of the periodic repetition of `S` along `c ℤ^ι` in the ball of radius `T` about the origin, divided
by the volume of the ball, tends to `#S / |c|ⁿ` as `T → ∞`: the repetition is the union of the
`#S` distinct cosets `s + c ℤ^ι`, each of density `1 / |c|ⁿ`. -/
theorem tendsto_ncard_closedBall_inter_periodicRepetition_div_volume [Nonempty ι]
    {S : Set (EuclideanSpace ℝ ι)} (hS : S.Finite) {a : EuclideanSpace ℝ ι} {R c : ℝ}
    (hSbox : S ⊆ a +ᵥ centeredBox ι R) (hc : 2 * R < |c|) :
    Tendsto (fun T : ℝ ↦ ((closedBall (0 : EuclideanSpace ℝ ι) T ∩
        S.periodicRepetition c).ncard : ℝ) / volume.real (closedBall (0 : EuclideanSpace ℝ ι) T))
      atTop (𝓝 (S.ncard / |c| ^ Fintype.card ι)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp [Set.periodicRepetition_def]
  -- A point of the box forces `R ≥ 0`, hence `c ≠ 0`.
  have hc0 : c ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := hSbox hs₀
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_centeredBox] at h
    have := (abs_nonneg _).trans (h i)
    rintro rfl
    rw [abs_zero] at hc
    linarith
  have : NeZero c := ⟨hc0⟩
  have : Fintype S := hS.fintype
  set L : Submodule ℤ (EuclideanSpace ℝ ι) :=
    c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)
  have hp : ∀ q q' : S, (q : EuclideanSpace ℝ ι) - q' ∈ L → q = q' := fun q q' h ↦
    Subtype.ext (eq_of_sub_mem_smul_span_basisFun (hSbox q.2) (hSbox q'.2) hc h)
  have h := ZLattice.tendsto_ncard_closedBall_inter_iUnion_vadd_div_volume L
    (fun q : S ↦ (q : EuclideanSpace ℝ ι)) hp
  have hunion : (⋃ q : S, (q : EuclideanSpace ℝ ι) +ᵥ (L : Set (EuclideanSpace ℝ ι))) =
      S.periodicRepetition c := by
    rw [Set.periodicRepetition_eq_iUnion_vadd, Set.biUnion_eq_iUnion]
  rw [hunion, covolume_smul_span_basisFun, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h
  exact h

end EuclideanSpace
