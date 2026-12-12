/-
Copyright (c) 2026 The Tau Ceti contributors, SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, SphereCeti contributors
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import SphereCeti.MeasureTheory.Measure.Haar.NormedSpace
public import SphereCeti.Topology.MetricSpace.DiscreteAddSubgroup
public import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Lattice points in balls

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`, of any
dimension including `0`, and let `L` be a full lattice in `E`, with covolume
`covol(L) = ZLattice.covolume L μ`.  The number of points of `L` in the closed ball of radius `R`
about the origin, divided by the `μ`-measure of the ball, tends to `1 / covol(L)` as `R → ∞`.  The
same holds for a translate `p + L`, whose points in the ball of radius `R` are squeezed between
the lattice points in the balls of radii `R ∓ ‖p‖`.  Hence for finitely many points `p q`,
pairwise incongruent modulo `L`, the union of the cosets `p q + L` has asymptotically
`N / covol(L)` points per unit measure in large balls, where `N` is the number of cosets.

The measure argument `μ` defaults to `volume`, so on an inner product space the statements apply
to the volume and to `ZLattice.covolume L` without naming the measure.

In the theory of periodic sphere packings, the centers form finitely many cosets of the period
lattice, so this is the count behind the density formula: a periodic packing with `N` orbits,
period lattice `L` and balls of radius `ρ` has density `N / covol(L)` times the volume of a ball
of radius `ρ`.

## Main statements

* `ZLattice.tendsto_ncard_closedBall_inter_div_volume`: `#(B(R) ∩ L) / μ(B(R)) → 1 / covol(L)`.
* `ZLattice.tendsto_ncard_closedBall_inter_vadd_div_volume`: the same for a translate `p + L`.
* `ZLattice.tendsto_ncard_closedBall_inter_iUnion_vadd_div_volume`: for finitely many pairwise
  incongruent points `p q`, `#(B(R) ∩ ⋃ q, (p q + L)) / μ(B(R)) → N / covol(L)`.

## Provenance

The proof of `ZLattice.tendsto_ncard_closedBall_inter_div_volume` is adapted from the proof of
`ZLattice.ncard_closedBall_inter_isBigO` in TauCeti (`TauCetiProject/TauCeti`) at commit
`83769e442d55cda9d85b3927a93b286831c595ff`, file `TauCeti/Algebra/Module/ZLattice/Covolume.lean`.
-/
public section

open Filter Function Metric MeasureTheory Module Topology
open scoped Pointwise

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lattice points in balls.** For an additive Haar measure `μ`, the number of points of a full
lattice `L` in the closed ball of radius `R` about the origin, divided by the `μ`-measure of the
ball, tends to `1 / covol(L)` as `R → ∞`, where `covol(L) = ZLattice.covolume L μ`. -/
theorem tendsto_ncard_closedBall_inter_div_volume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    Tendsto (fun R : ℝ ↦ ((closedBall (0 : E) R ∩ L).ncard : ℝ) / μ.real (closedBall (0 : E) R))
      atTop (𝓝 (ZLattice.covolume L μ)⁻¹) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the zero space, a fundamental parallelepiped of `L` and each ball of radius `R ≥ 0` are
    -- the whole space, and the ball meets `L` in `0` alone.
    have hF : ZSpan.fundamentalDomain ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L) = Set.univ :=
      Set.Nonempty.eq_univ ⟨0, by simp [ZSpan.mem_fundamentalDomain]⟩
    rw [covolume_eq_measure_fundamentalDomain L μ
      (isAddFundamentalDomain (Free.chooseBasis ℤ L) μ), hF]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have h0 : closedBall (0 : E) R ∩ L = {0} :=
      Set.subsingleton_of_subsingleton.eq_singleton_of_mem ⟨mem_closedBall_self hR, L.zero_mem⟩
    rw [h0, Set.ncard_singleton, (nonempty_closedBall.2 hR).eq_univ, Nat.cast_one, one_div]
  set n := finrank ℝ E
  have hn : n ≠ 0 := finrank_pos.ne'
  -- The sublevel sets of `x ↦ ‖x‖ ^ n` are the closed balls.
  have hball : ∀ R, 0 ≤ R → {x : E | x ∈ Set.univ ∧ ‖x‖ ^ n ≤ R ^ n} = closedBall 0 R := by
    intro R hR
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hR hn]
  have h1 : {x : E | x ∈ Set.univ ∧ ‖x‖ ^ n ≤ 1} = closedBall 0 1 := by
    simpa using hball 1 zero_le_one
  -- Mathlib's asymptotic count of lattice points in the dilates of the unit ball, in the
  -- coordinates of a `ℤ`-basis `b` of `L`.
  let b := Free.chooseBasis ℤ L
  have : Nonempty (Free.ChooseBasisIndex ℤ L) := by
    have : Nontrivial L := nontrivial_of_finrank_pos <| (ZLattice.rank ℝ L).symm ▸ finrank_pos
    infer_instance
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = n := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  -- The image of the unit ball in the coordinates of `b` is convex, so its frontier is null.
  have hnull :
      volume (frontier ((b.ofZLatticeBasis ℝ L).equivFun '' closedBall (0 : E) 1)) = 0 :=
    ((convex_closedBall (0 : E) 1).linear_image
      (b.ofZLatticeBasis ℝ L).equivFun.toLinearMap).addHaar_frontier volume
  have key := ZLattice.covolume.tendsto_card_le_div'' b (X := Set.univ) (F := fun x ↦ ‖x‖ ^ n)
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x r hr ↦ by rw [hcard, norm_smul, Real.norm_of_nonneg hr, mul_pow])
    (h1 ▸ isBounded_closedBall) (h1 ▸ measurableSet_closedBall) (h1 ▸ hnull)
  -- The coordinates of `b` carry `μ` to `covolume L μ` times Lebesgue measure.
  rw [h1, measureReal_def, volume_image_eq_measure_div_covolume L b μ, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (covolume_pos L μ).le, ← measureReal_def] at key
  -- Along `c = R ^ n`, the count is that of the closed ball of radius `R`.
  have h2 : Tendsto (fun R : ℝ ↦ ((closedBall (0 : E) R ∩ L).ncard : ℝ) / R ^ n) atTop
      (𝓝 (μ.real (closedBall (0 : E) 1) / covolume L μ)) := by
    refine (key.comp (tendsto_pow_atTop hn)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    simp only [Function.comp_apply, Nat.card_coe_set_eq, hball R hR]
  -- The ball of radius `R` has measure `R ^ n * μ(B₁)`.
  have hB1 : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  have h3 := h2.div_const (μ.real (closedBall (0 : E) 1))
  rw [div_div_cancel_left' hB1.ne'] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [Measure.addHaar_real_closedBall' μ 0 hR, div_div]

/-- Changing the radius by a constant does not change the asymptotic count. -/
private theorem tendsto_ncard_closedBall_add_inter_div_volume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (c : ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Tendsto (fun R : ℝ ↦
        ((closedBall (0 : E) (R + c) ∩ L).ncard : ℝ) / μ.real (closedBall (0 : E) R))
      atTop (𝓝 (ZLattice.covolume L μ)⁻¹) := by
  have hcount := (tendsto_ncard_closedBall_inter_div_volume L μ).comp
    (tendsto_atTop_add_const_right atTop c tendsto_id)
  -- The measures of the balls of radii `R + c` and `R` have ratio tending to `1`.
  have hratio : Tendsto (fun R : ℝ ↦
      μ.real (closedBall (0 : E) (R + c)) / μ.real (closedBall (0 : E) R)) atTop (𝓝 1) := by
    simpa [measureReal_def, ENNReal.toReal_div, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (μ.tendsto_addHaar_closedBall_add_div 0 c)
  have hprod := hcount.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with R hR
  have hRc : 0 < R + c := by linarith [le_max_right 0 (-c)]
  have hpos : μ.real (closedBall (0 : E) (R + c)) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos μ 0 hRc).ne' measure_closedBall_lt_top.ne).ne'
  simp only [Function.comp_apply, id]
  rw [div_mul_div_cancel₀ hpos]

/-- **Translated lattice points in balls.** For an additive Haar measure `μ`, a full lattice `L`
and any `p`, the number of points of `p + L` in the closed ball of radius `R` about the origin,
divided by the `μ`-measure of the ball, tends to `1 / covol(L)` as `R → ∞`, where
`covol(L) = ZLattice.covolume L μ`. -/
theorem tendsto_ncard_closedBall_inter_vadd_div_volume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (p : E) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    Tendsto (fun R : ℝ ↦ ((closedBall (0 : E) R ∩ (p +ᵥ (L : Set E))).ncard : ℝ) /
        μ.real (closedBall (0 : E) R))
      atTop (𝓝 (ZLattice.covolume L μ)⁻¹) := by
  -- Translation by `-p` carries `B(R) ∩ (p + L)` onto the lattice points of the ball of radius `R`
  -- about `-p`, which lies between the balls of radii `R ∓ ‖p‖` about the origin.
  have hcard (R : ℝ) : (closedBall (0 : E) R ∩ (p +ᵥ (L : Set E))).ncard =
      (closedBall (-p) R ∩ (L : Set E)).ncard := by
    rw [← Set.ncard_vadd_set (-p), Set.vadd_set_inter, Metric.vadd_closedBall]
    simp
  have hlow (R : ℝ) : (closedBall (0 : E) (R + -‖p‖) ∩ L).ncard ≤
      (closedBall (0 : E) R ∩ (p +ᵥ (L : Set E))).ncard :=
    hcard R ▸ Set.ncard_le_ncard (Set.inter_subset_inter_left _
      (closedBall_subset_closedBall' (by simp))) (L.toAddSubgroup.finite_inter isBounded_closedBall)
  have hupp (R : ℝ) : (closedBall (0 : E) R ∩ (p +ᵥ (L : Set E))).ncard ≤
      (closedBall (0 : E) (R + ‖p‖) ∩ L).ncard :=
    hcard R ▸ Set.ncard_le_ncard (Set.inter_subset_inter_left _
      (closedBall_subset_closedBall' (by simp))) (L.toAddSubgroup.finite_inter isBounded_closedBall)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ncard_closedBall_add_inter_div_volume L (-‖p‖) μ)
    (tendsto_ncard_closedBall_add_inter_div_volume L ‖p‖ μ) (Eventually.of_forall fun R ↦ ?_)
    (Eventually.of_forall fun R ↦ ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hlow R)) measureReal_nonneg
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hupp R)) measureReal_nonneg

/-- **Points of finitely many lattice cosets in balls.**  Let `μ` be an additive Haar measure and
let `p : ι → E` be finitely many points, pairwise incongruent modulo a full lattice `L`.  The
number of points of `⋃ q, (p q + L)` in the closed ball of radius `R` about the origin, divided by
the `μ`-measure of the ball, tends to `card ι / covol(L)` as `R → ∞`, where
`covol(L) = ZLattice.covolume L μ`. -/
theorem tendsto_ncard_closedBall_inter_iUnion_vadd_div_volume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι] (p : ι → E)
    (hp : ∀ q q', p q - p q' ∈ L → q = q') (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    Tendsto (fun R : ℝ ↦ ((closedBall (0 : E) R ∩ ⋃ q, (p q +ᵥ (L : Set E))).ncard : ℝ) /
        μ.real (closedBall (0 : E) R))
      atTop (𝓝 (Fintype.card ι / ZLattice.covolume L μ)) := by
  -- The cosets are pairwise disjoint, so the count is the sum of the counts of the cosets.
  have hcount (R : ℝ) : ((closedBall (0 : E) R ∩ ⋃ q, (p q +ᵥ (L : Set E))).ncard : ℝ) =
      ∑ q, ((closedBall (0 : E) R ∩ (p q +ᵥ (L : Set E))).ncard : ℝ) := by
    have hdisj : Pairwise (Disjoint on fun q ↦ closedBall (0 : E) R ∩ (p q +ᵥ (L : Set E))) := by
      intro q q' hqq'
      refine Set.disjoint_left.mpr fun y hy hy' ↦ hqq' (hp q q' ?_)
      obtain ⟨x, hx, rfl⟩ := hy.2
      obtain ⟨x', hx', hxx'⟩ := hy'.2
      simp only [vadd_eq_add] at hxx'
      have : p q - p q' = x' - x := by
        rw [sub_eq_sub_iff_add_eq_add, ← hxx', add_comm]
      rw [this]
      exact L.sub_mem hx' hx
    rw [Set.inter_iUnion, Set.ncard_iUnion_of_finite ?_ hdisj, finsum_eq_sum_of_fintype,
      Nat.cast_sum]
    exact fun q ↦ L.toAddSubgroup.finite_inter_vadd (p q) isBounded_closedBall
  simp_rw [hcount, Finset.sum_div]
  have hsum := tendsto_finsetSum Finset.univ fun q _ ↦
    tendsto_ncard_closedBall_inter_vadd_div_volume L (p q) μ
  simpa [Finset.sum_const, Finset.card_univ, div_eq_mul_inv] using hsum

end ZLattice
