/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import SphereCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Coordinate boxes in Euclidean space and their boundary layers

The centered coordinate box of radius `R` in `EuclideanSpace ℝ ι`, for a finite index type `ι` of
cardinality `n`, is the set of points all of whose coordinates have absolute value at most `R`;
for `R ≥ 0` its volume is `(2R)^n`, and its points have norm at most `√n R`.  For `R < 0` it is
empty when `ι` is nonempty; when `ι` is empty every box is the whole one-point space, of volume
`1`.  The boundary layer of thickness `t` is the box of radius `R + t` with the box of radius
`R - t` removed; for `R ≥ t ≥ 0` its volume is `(2(R + t))^n - (2(R - t))^n`.  For fixed `t ≥ 0`,
the boundary layer is negligible compared with the box as `R → ∞`: for `R > t` the ratio of
volumes is `(1 + t / R)^n - (1 - t / R)^n`, which tends to `0`.

Boxes are the patches from which a sphere packing is approximated by periodic packings: the
centers in a box are repeated periodically, and only the centers near the boundary of the box
are lost.  Let `S` lie in a translated box of radius `R`, and let `S.periodicRepetition c` be its
periodic repetition `S + c ℤ^ι` along the scaled integer vectors `c z`, `z : ι → ℤ`.  Points `s + v`
and `s' + v'` with `s, s' ∈ S` and distinct `v, v' ∈ c ℤ^ι` are at distance at least `|c| - 2R`.
Consequently, for `2R < |c|` every point of the repetition has a unique representative in `S` modulo
`c ℤ^ι`, and for a `ρ`-separated `S` with `ρ ≤ |c| - 2R` the repetition is again `ρ`-separated.
With the period `c = 2(R + ρ)`, the repetition of a `ρ`-separated `S` is `ρ`-separated for all real
`R` and `ρ`.  When `ι` is nonempty, `R ≥ 0`, `ρ ≥ 0` and `R + ρ > 0`, neighboring translates of the
box by `2(R + ρ) ℤ^ι` are separated by gaps of width `2ρ`, a padding of `ρ` on each side of each
box; for `ρ < 0` every set is `ρ`-separated, since distances are nonnegative.

## Main definitions

* `EuclideanSpace.centeredBox ι R`: the centered coordinate box of radius `R`.
* `EuclideanSpace.boxBoundaryLayer ι R t`: its boundary layer of thickness `t`.

## Main statements

* `EuclideanSpace.mem_centeredBox`, `EuclideanSpace.mem_boxBoundaryLayer`: membership in a box and
  in its boundary layer.
* `EuclideanSpace.norm_le_of_mem_centeredBox`: points of the box of radius `R ≥ 0` have norm at
  most `√n R`.
* `EuclideanSpace.volume_centeredBox`: the box of radius `R` has volume `ENNReal.ofReal (2R) ^ n`,
  that is `(2R)^n` for `R ≥ 0`, and `0` for `R < 0` when `ι` is nonempty.
* `EuclideanSpace.boundaryLayer_volume_div_volume_tendsto_zero`: the volume of the boundary layer
  of fixed thickness is negligible compared with that of the box.
* `EuclideanSpace.abs_sub_two_mul_le_dist`: points of a translated box of radius `R` shifted by
  distinct vectors of `c ℤ^ι` are at distance at least `|c| - 2R`.
* `EuclideanSpace.eq_of_sub_mem_smul_span_basisFun`,
  `EuclideanSpace.existsUnique_sub_mem_of_mem_periodicRepetition`: for `2R < |c|`, points of a
  translated box of radius `R` congruent modulo `c ℤ^ι` are equal, and every point of the
  repetition of a subset `S` of the box has a unique representative in `S` modulo `c ℤ^ι`.
* `EuclideanSpace.pairwise_le_dist_periodicRepetition`: the repetition along `c ℤ^ι` of a
  `ρ`-separated subset of a translated box of radius `R` is `ρ`-separated when `ρ ≤ |c| - 2R`.
* `EuclideanSpace.pairwise_le_dist_periodicRepetition_two_mul_add`: the repetition of a
  `ρ`-separated subset of a translated box of radius `R` along `2(R + ρ) ℤ^ι` is `ρ`-separated,
  for all real `R` and `ρ`.

## References

* H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157
  (2003), 689–714, Appendix A: the spheres of a packing that lie in a large fundamental cell of a
  lattice, repeated along the lattice, form periodic packings whose densities come arbitrarily
  close to the greatest packing density.
-/

public section

open MeasureTheory Filter Set
open Submodule (span)
open scoped ENNReal Pointwise Topology

namespace EuclideanSpace

/-- The centered coordinate box of radius `R` in `EuclideanSpace ℝ ι`: the points whose
coordinates all have absolute value at most `R`. -/
def centeredBox (ι : Type*) (R : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, |x i| ≤ R}

/-- The boundary layer of thickness `t` of the centered coordinate box of radius `R`: the box of
radius `R + t` with the box of radius `R - t` removed. -/
def boxBoundaryLayer (ι : Type*) (R t : ℝ) : Set (EuclideanSpace ℝ ι) :=
  centeredBox ι (R + t) \ centeredBox ι (R - t)

variable {ι : Type*}

/-- The centered box is the set of points whose coordinates all have absolute value at most
`R`. -/
theorem centeredBox_def (R : ℝ) : centeredBox ι R = {x | ∀ i, |x i| ≤ R} :=
  (rfl)

/-- A point lies in the centered box of radius `R` when all of its coordinates have absolute value
at most `R`. -/
@[simp]
theorem mem_centeredBox {R : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ centeredBox ι R ↔ ∀ i, |x i| ≤ R :=
  Iff.rfl

/-- The boundary layer is the box of radius `R + t` with the box of radius `R - t` removed. -/
theorem boxBoundaryLayer_def (R t : ℝ) :
    boxBoundaryLayer ι R t = centeredBox ι (R + t) \ centeredBox ι (R - t) :=
  (rfl)

/-- A point lies in the boundary layer when it lies in the box of radius `R + t` but not in the box
of radius `R - t`. -/
@[simp]
theorem mem_boxBoundaryLayer {R t : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxBoundaryLayer ι R t ↔ x ∈ centeredBox ι (R + t) ∧ x ∉ centeredBox ι (R - t) :=
  Iff.rfl

/-- Check that `simp` reduces membership in a boundary layer to coordinate bounds. -/
example {R t : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ boxBoundaryLayer ι R t ↔ (∀ i, |x i| ≤ R + t) ∧ ∃ i, R - t < |x i| := by
  simp

/-- The centered box is the preimage of a product of intervals under `WithLp.ofLp`. -/
theorem centeredBox_eq_preimage (R : ℝ) :
    centeredBox ι R = WithLp.ofLp ⁻¹' Set.pi univ fun _ ↦ Icc (-R) R := by
  ext x
  simp [abs_le, Pi.le_def, forall_and]

theorem centeredBox_mono {R R' : ℝ} (h : R ≤ R') : centeredBox ι R ⊆ centeredBox ι R' :=
  fun _ hx ↦ mem_centeredBox.mpr fun i ↦ (mem_centeredBox.mp hx i).trans h

variable [Fintype ι]

theorem measurableSet_centeredBox (R : ℝ) : MeasurableSet (centeredBox ι R) := by
  rw [centeredBox_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (by fun_prop)

/-- A point of the centered box of radius `R ≥ 0` has norm at most `√(card ι) * R`. -/
theorem norm_le_of_mem_centeredBox {R : ℝ} (hR : 0 ≤ R) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ centeredBox ι R) : ‖x‖ ≤ √(Fintype.card ι) * R := by
  -- The coordinate vector of `x` lies in the sup-norm ball of radius `R`.
  have h : x.ofLp ∈ Metric.closedBall (WithLp.ofLp (0 : EuclideanSpace ℝ ι)) R := by
    rw [WithLp.ofLp_zero, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    exact fun i ↦ (Real.norm_eq_abs _).trans_le (mem_centeredBox.mp hx i)
  exact mem_closedBall_zero_iff.mp (PiLp.preimage_ofLp_closedBall_subset_closedBall 0 R h)

/-- The centered box of radius `R` in `EuclideanSpace ℝ ι` has volume
`ENNReal.ofReal (2R) ^ Fintype.card ι`: this is `(2R)^n` for `R ≥ 0`, and `0` for `R < 0` when `ι`
is nonempty, when the box is empty.  When `ι` is empty the box is the whole one-point space, of
volume `1` for every `R`. -/
theorem volume_centeredBox (R : ℝ) :
    volume (centeredBox ι R) = ENNReal.ofReal (2 * R) ^ Fintype.card ι := by
  rw [centeredBox_eq_preimage, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc, two_mul]

/-- For `t ≥ 0`, the boundary layer of thickness `t` of the box of radius `R` has volume
`ENNReal.ofReal (2(R + t)) ^ n - ENNReal.ofReal (2(R - t)) ^ n`, where `n = Fintype.card ι`: this
is `(2(R + t))^n - (2(R - t))^n` for `R ≥ t`. -/
theorem volume_boxBoundaryLayer (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume (boxBoundaryLayer ι R t) =
      ENNReal.ofReal (2 * (R + t)) ^ Fintype.card ι -
        ENNReal.ofReal (2 * (R - t)) ^ Fintype.card ι := by
  have hfin : volume (centeredBox ι (R - t)) ≠ ∞ := by
    rw [volume_centeredBox]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [boxBoundaryLayer_def, measure_sdiff (centeredBox_mono (by linarith))
    (measurableSet_centeredBox _).nullMeasurableSet hfin, volume_centeredBox,
    volume_centeredBox]

/-- A boundary layer of fixed thickness is negligible compared with the box: the ratio of their
volumes tends to `0` as the radius tends to infinity. -/
theorem boundaryLayer_volume_div_volume_tendsto_zero (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ ↦ volume (boxBoundaryLayer ι R t) / volume (centeredBox ι R)) atTop
      (𝓝 0) := by
  -- The ratio is `(1 + t / R) ^ n - (1 - t / R) ^ n` once `R > t`, for `n = Fintype.card ι`.
  have hreal : Tendsto (fun R : ℝ ↦ (1 + t / R) ^ Fintype.card ι - (1 - t / R) ^ Fintype.card ι)
      atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ ↦ t / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((h.const_add 1).pow (Fintype.card ι)).sub ((h.const_sub 1).pow (Fintype.card ι))
  have heq : ∀ᶠ R in atTop,
      ENNReal.ofReal ((1 + t / R) ^ Fintype.card ι - (1 - t / R) ^ Fintype.card ι) =
        volume (boxBoundaryLayer ι R t) / volume (centeredBox ι R) := by
    filter_upwards [eventually_gt_atTop t] with R hR
    have hR : 0 < R := ht.trans_lt hR
    have hplus : 0 ≤ 2 * (R + t) := by linarith
    have hminus : 0 ≤ 2 * (R - t) := by linarith
    have hbox : 0 < 2 * R := by linarith
    simp only [volume_boxBoundaryLayer R ht, volume_centeredBox, ← ENNReal.ofReal_pow hplus,
      ← ENNReal.ofReal_pow hminus, ← ENNReal.ofReal_pow hbox.le,
      ← ENNReal.ofReal_sub _ (pow_nonneg hminus (Fintype.card ι)),
      ← ENNReal.ofReal_div_of_pos (pow_pos hbox (Fintype.card ι))]
    congr 1
    -- Both bases are quotients by the side length `2R` of the box.
    have hplus' : 1 + t / R = 2 * (R + t) / (2 * R) := by field_simp
    have hminus' : 1 - t / R = 2 * (R - t) / (2 * R) := by field_simp
    rw [hplus', hminus', div_pow, div_pow, sub_div]
  simpa using (ENNReal.tendsto_ofReal hreal).congr' heq

/-- Points `s + v` and `s' + v'`, with `s` and `s'` in a translated box of radius `R` and distinct
vectors `v` and `v'` of `c ℤ^ι`, are at distance at least `|c| - 2R`. -/
theorem abs_sub_two_mul_le_dist {a s s' v v' : EuclideanSpace ℝ ι} {R c : ℝ}
    (hs : s ∈ a +ᵥ centeredBox ι R) (hs' : s' ∈ a +ᵥ centeredBox ι R)
    (hv : v ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis))
    (hv' : v' ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) (hvv' : v ≠ v') :
    |c| - 2 * R ≤ dist (s + v) (s' + v') := by
  obtain ⟨z, rfl⟩ := mem_smul_span_basisFun_iff.mp hv
  obtain ⟨z', rfl⟩ := mem_smul_span_basisFun_iff.mp hv'
  -- At a coordinate `i` where `z` and `z'` differ, the shifts differ by at least `|c|`, and the
  -- points of the box by at most `2R`.
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := Function.ne_iff.mp fun h ↦ hvv' (by rw [h])
  have hzi : (1 : ℝ) ≤ |(z i : ℝ) - z' i| := by
    simpa only [Int.dist_eq] using Int.pairwise_one_le_dist hi
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_centeredBox] at hs hs'
  have hsi := hs i
  have hs'i := hs' i
  rw [PiLp.add_apply, PiLp.neg_apply, neg_add_eq_sub, ← Real.dist_eq, dist_comm] at hsi hs'i
  have hc : |c| ≤ dist (a i + c * z i) (a i + c * z' i) := by
    rw [dist_add_left, Real.dist_eq, ← mul_sub, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg c) hzi
  refine le_trans ?_ (PiLp.dist_apply_le _ _ i)
  rw [PiLp.add_apply, PiLp.add_apply, PiLp.toLp_apply, PiLp.toLp_apply]
  have h := dist_triangle4_right (a i + c * z i) (a i + c * z' i) (s i + c * z i) (s' i + c * z' i)
  rw [dist_add_right, dist_add_right] at h
  linarith

/-- Two points of a translated box of radius `R` that are congruent modulo `c ℤ^ι`, with
`2R < |c|`, are equal. -/
@[grind →]
theorem eq_of_sub_mem_smul_span_basisFun {a s s' : EuclideanSpace ℝ ι} {R c : ℝ}
    (hs : s ∈ a +ᵥ centeredBox ι R) (hs' : s' ∈ a +ᵥ centeredBox ι R) (hc : 2 * R < |c|)
    (h : s - s' ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) : s = s' := by
  by_contra hne
  -- The point `s` is both `s + 0` and `s' + (s - s')`, with distinct shifts `0` and `s - s'`.
  have := abs_sub_two_mul_le_dist hs hs' (zero_mem _) h fun h0 ↦ hne (sub_eq_zero.mp h0.symm)
  rw [add_zero, add_sub_cancel, dist_self] at this
  linarith

/-- Check that `grind` identifies two points of a translated box of radius `R` that are congruent
modulo `c ℤ^ι`, with `2R < |c|`. -/
example {a s s' : EuclideanSpace ℝ ι} {R c : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hs : s ∈ a +ᵥ centeredBox ι R) (hs' : s' ∈ a +ᵥ centeredBox ι R) (hc : 2 * R < |c|)
    (h : s - s' ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) :
    f s = f s' := by
  grind

/-- For a subset `S` of a translated box of radius `R` and `2R < |c|`, every point `x` of the
periodic repetition of `S` along `c ℤ^ι` has a unique representative in `S` modulo `c ℤ^ι`: there
is exactly one `s ∈ S` with `x - s ∈ c ℤ^ι`. -/
theorem existsUnique_sub_mem_of_mem_periodicRepetition {S : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι} {R c : ℝ} (hS : S ⊆ a +ᵥ centeredBox ι R) (hc : 2 * R < |c|)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ S.periodicRepetition c) :
    ∃! s, s ∈ S ∧ x - s ∈ c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) := by
  obtain ⟨s, hs, hxs⟩ := mem_periodicRepetition_iff_exists_sub_mem.mp hx
  refine ⟨s, ⟨hs, hxs⟩, fun s' ⟨hs', hxs'⟩ ↦ ?_⟩
  -- `s' - s = (x - s) - (x - s')` lies in `c ℤ^ι`.
  refine eq_of_sub_mem_smul_span_basisFun (hS hs') (hS hs) hc ?_
  simpa using sub_mem hxs hxs'

/-- Repeating a `ρ`-separated subset of a translated box of radius `R` along `c ℤ^ι` with
`ρ ≤ |c| - 2R` gives a `ρ`-separated set. -/
theorem pairwise_le_dist_periodicRepetition {S : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι} {R ρ c : ℝ} (hS : S ⊆ a +ᵥ centeredBox ι R)
    (hsep : Pairwise (ρ ≤ dist · · : S → S → Prop)) (hgap : ρ ≤ |c| - 2 * R) :
    Pairwise (ρ ≤ dist · · : S.periodicRepetition c → S.periodicRepetition c → Prop) := by
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ hne
  rw [periodicRepetition_def] at hx hx'
  obtain ⟨s, hs, v, hv, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨s', hs', v', hv', rfl⟩ := Set.mem_add.mp hx'
  rw [Subtype.dist_eq]
  by_cases hvv' : v = v'
  · -- The same shift: `dist (s + v) (s' + v) = dist s s'`, and `s ≠ s'` since the points differ.
    subst hvv'
    have hss' : (⟨s, hs⟩ : S) ≠ ⟨s', hs'⟩ := fun h ↦
      hne (Subtype.ext (congrArg (· + v) (congrArg Subtype.val h)))
    simpa only [dist_add_right, Subtype.dist_eq] using hsep hss'
  · exact hgap.trans (abs_sub_two_mul_le_dist (hS hs) (hS hs') hv hv' hvv')

/-- Repeating a `ρ`-separated subset of a translated box of radius `R` along `2(R + ρ) ℤ^ι` gives a
`ρ`-separated set, for all real `R` and `ρ`. -/
theorem pairwise_le_dist_periodicRepetition_two_mul_add {S : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι} {R ρ : ℝ} (hS : S ⊆ a +ᵥ centeredBox ι R)
    (hsep : Pairwise (ρ ≤ dist · · : S → S → Prop)) :
    Pairwise (ρ ≤ dist · · :
      S.periodicRepetition (2 * (R + ρ)) → S.periodicRepetition (2 * (R + ρ)) → Prop) := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · -- Distances are nonnegative.
    exact fun _ _ _ ↦ hρ.le.trans dist_nonneg
  · exact pairwise_le_dist_periodicRepetition hS hsep (by linarith [le_abs_self (2 * (R + ρ))])

end EuclideanSpace
