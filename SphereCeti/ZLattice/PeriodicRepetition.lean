/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.MeasureTheory.Measure.Haar.EuclideanSpace
public import SphereCeti.ZLattice.BallCount
public import SphereCeti.ZLattice.Covolume.Scaling

/-!
# Points of a periodic repetition in large balls

For `c : ℝ`, the periodic repetition `S.periodicRepetition c` of a set `S` along the lattice
`c ℤ^ι = c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)` is the union of the cosets
`s + c ℤ^ι` for `s ∈ S`.  For a finite subset `S` of a translated box of radius `R` with
`2R < |c|`, these cosets are distinct, and each has `1 / |c|ⁿ` points per unit volume in large
balls.  Hence the repetition has asymptotically `#S / |c|ⁿ` points per unit volume.

This limit is the center (number) density of the repeated centers, not a packing density.  The
geometric density of a packing with these centers is the center density times the volume
`vol(B(separation / 2))` of a packed ball, and it needs a center separation, which is not assumed
here.  The count is the counting ingredient of the periodic packing density formula.

## Main statements

* `EuclideanSpace.tendsto_ncard_closedBall_inter_periodicRepetition_div_volume`: for a finite
  subset `S` of a translated box of radius `R` and `2R < |c|`, the number of points of the
  repetition of `S` along `c ℤ^ι` in the ball of radius `T`, divided by the volume of the ball,
  tends to `#S / |c|ⁿ`, the center density of the repetition.
-/

public section

open Filter Metric MeasureTheory Module Submodule
open scoped Pointwise Topology

variable {ι : Type*} [Fintype ι]

namespace EuclideanSpace

/-- For a finite subset `S` of a translated box of radius `R` and `2R < |c|`, the number of points
of the periodic repetition of `S` along `c ℤ^ι` in the ball of radius `T` about the origin, divided
by the volume of the ball, tends to `#S / |c|ⁿ` as `T → ∞`: the repetition is the union of the
`#S` distinct cosets `s + c ℤ^ι`, each with `1 / |c|ⁿ` points per unit volume.  The limit is the
center density of the repetition; a packing density would also multiply by the volume
`vol(B(separation / 2))` of a packed ball, for a center separation that is not assumed here. -/
theorem tendsto_ncard_closedBall_inter_periodicRepetition_div_volume
    {S : Set (EuclideanSpace ℝ ι)} (hS : S.Finite) {a : EuclideanSpace ℝ ι} {R c : ℝ}
    (hSbox : S ⊆ a +ᵥ centeredBox ι R) (hc : 2 * R < |c|) :
    Tendsto (fun T : ℝ ↦ ((closedBall (0 : EuclideanSpace ℝ ι) T ∩
        S.periodicRepetition c).ncard : ℝ) / volume.real (closedBall (0 : EuclideanSpace ℝ ι) T))
      atTop (𝓝 (S.ncard / |c| ^ Fintype.card ι)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension zero the space is a point, so the repetition is `S` itself, every ball of
    -- radius `T ≥ 0` is the whole space, of volume `1`, and `|c| ^ 0 = 1`; this covers `c = 0`.
    have hrep : S.periodicRepetition c = S :=
      ((Set.periodicRepetition_subset_iff fun v _ x hx ↦ Subsingleton.elim x (v + x) ▸ hx).2
        subset_rfl).antisymm (Set.subset_periodicRepetition S c)
    rw [Fintype.card_eq_zero, pow_zero, div_one]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun T hT ↦ ?_)
    have hball : closedBall (0 : EuclideanSpace ℝ ι) T = Set.univ :=
      Subsingleton.eq_univ_of_nonempty ⟨0, mem_closedBall_self hT⟩
    simp [hball, hrep, volume_euclideanSpace_eq_dirac]
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp [Set.periodicRepetition_def]
  -- A point of the box forces `R ≥ 0`, hence `c ≠ 0`.
  have hc0 : c ≠ 0 := by
    obtain ⟨i⟩ := hι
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
