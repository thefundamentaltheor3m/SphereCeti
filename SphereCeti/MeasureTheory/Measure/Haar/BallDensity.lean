/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import SphereCeti.MeasureTheory.Measure.Haar.Hausdorff
import SphereCeti.MeasureTheory.Measure.Haar.NormedSpace
import SphereCeti.Topology.Instances.ENNReal

/-!
# Upper asymptotic ball density under additive Haar measure

For a set `s` in a pseudometric measure space `(E, μ)` and a basepoint `a : E`, the upper
asymptotic ball density of `s` at `a` is
`limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop`.

These lemmas provide the geometric measure theory behind asymptotic packing densities, organized
by ambient hypotheses:

* **Locally compact seminormed spaces over a normed field `𝕜`** with a regular additive Haar
  measure `μ` (`[LocallyCompactSpace E] [μ.IsAddHaarMeasure] [μ.Regular]`): nonzero scaling
  (`c ≠ 0`) preserves finite-radius density when the comparison ball transforms from `ball a R` to
  `ball (c • a) (‖c‖ * R)`, and preserves upper asymptotic density when the center transports from
  `a` to `c • a`.
* **Finite-dimensional real normed spaces** with an additive Haar measure `μ` (including dimension
  `0`): upper asymptotic ball density is independent of the basepoint, and is therefore preserved
  at a fixed basepoint `a` under nonzero scaling by any normed field `𝕜` acting on `E` (`c ≠ 0`),
  under every self-isometry `f : E → E` without assuming surjectivity, and under every isometric
  additive action `v +ᵥ s`.

The fixed-center scaling and pointwise `vadd` invariance lemmas are registered with `@[simp]` as
canonical normal-form rules; transported-center scaling, finite-radius scaling, basepoint
independence, and general `Isometry` invariance remain explicit rewrite lemmas.

## Main statements

* `MeasureTheory.Measure.addHaar_smul_inter_ball_div`: finite-radius scaling invariance for `c ≠ 0`
  when `s` is scaled to `c • s` and the comparison ball changes from `ball a R` to
  `ball (c • a) (‖c‖ * R)`, on a locally compact seminormed space over a normed field `𝕜` with a
  regular additive Haar measure.
* `MeasureTheory.Measure.limsup_addHaar_smul_inter_ball_smul_div`: transported-center asymptotic
  scaling invariance for `c ≠ 0` (changing `ball a R` to `ball (c • a) R`) on a locally compact
  seminormed space over a normed field `𝕜` with a regular additive Haar measure.
* `MeasureTheory.Measure.limsup_addHaar_inter_ball_div_eq`: basepoint independence of upper
  asymptotic ball density on a finite-dimensional real normed space.
* `MeasureTheory.Measure.limsup_addHaar_smul_inter_ball_div`: fixed-center asymptotic scaling
  invariance for `c ≠ 0` over any normed field `𝕜` on a finite-dimensional real normed space.
* `MeasureTheory.Measure.limsup_addHaar_image_inter_ball_div_of_isometry`,
  `MeasureTheory.Measure.limsup_addHaar_vadd_inter_ball_div`: invariance under self-isometries
  and isometric additive actions on a finite-dimensional real normed space.
-/

public section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory.Measure

section LocallyCompact

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [μ.Regular]

/-- On a locally compact seminormed space over a normed field `𝕜` with a regular additive Haar
measure, scaling a set by a nonzero scalar `c` while transforming the comparison ball from
`ball a R` to `ball (c • a) (‖c‖ * R)` preserves the finite-radius Haar density ratio. -/
theorem addHaar_smul_inter_ball_div {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) (R : ℝ) :
    μ ((c • s) ∩ ball (c • a) (‖c‖ * R)) / μ (ball (c • a) (‖c‖ * R)) =
      μ (s ∩ ball a R) / μ (ball a R) := by
  have hsmul : ∀ t : Set E, μ (c • t) = distribHaarChar E (Units.mk0 c hc) * μ t := fun t ↦ by
    simpa only [Units.smul_def, Units.val_mk0] using (distribHaarChar_mul μ (Units.mk0 c hc) t).symm
  rw [← _root_.smul_ball hc a R, ← smul_set_inter₀ hc]
  simp only [hsmul]
  exact ENNReal.mul_div_mul_left _ _
    (ENNReal.coe_pos.mpr distribHaarChar_pos).ne' ENNReal.coe_ne_top

/-- On a locally compact seminormed space over a normed field `𝕜` with a regular additive Haar
measure, scaling a set by a nonzero scalar `c` while transporting the comparison center from `a`
to `c • a` preserves the upper asymptotic Haar ball density. -/
theorem limsup_addHaar_smul_inter_ball_smul_div {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball (c • a) R) / μ (ball (c • a) R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  symm
  simpa only [Function.comp_def, OrderIso.mulLeft₀_apply, OrderIso.map_atTop,
      μ.addHaar_smul_inter_ball_div hc s a] using
    Filter.limsup_comp (fun R : ℝ ↦ μ ((c • s) ∩ ball (c • a) R) / μ (ball (c • a) R))
      (OrderIso.mulLeft₀ ‖c‖ (norm_pos_iff.mpr hc)) atTop

end LocallyCompact

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem limsup_addHaar_inter_ball_div_le (s : Set E) (a b : E) :
    limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop ≤
      limsup (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) atTop := by
  have hle : ∀ᶠ R in atTop,
      μ (s ∩ ball a R) / μ (ball a R) ≤
        (μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) *
          (μ (ball b (R + dist a b)) / μ (ball a R)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRd : 0 < R + dist a b := add_pos_of_pos_of_nonneg hR dist_nonneg
    rw [← mul_div_assoc, ENNReal.div_mul_cancel (measure_ball_pos μ b hRd).ne'
      measure_ball_lt_top.ne]
    exact ENNReal.div_le_div_right
      (measure_mono <| inter_subset_inter_right s <| ball_subset_ball' le_rfl) _
  have hstep :
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop ≤
        limsup (fun R : ℝ ↦ μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) atTop := by
    calc
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop
        ≤ limsup ((fun R : ℝ ↦ μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) *
            (fun R : ℝ ↦ μ (ball b (R + dist a b)) / μ (ball a R))) atTop :=
          limsup_le_limsup (by simpa only [Pi.mul_apply] using hle)
      _ = limsup (fun R : ℝ ↦ μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) atTop :=
          ENNReal.limsup_mul_of_right_tendsto_one
            (μ.tendsto_addHaar_ball_add_const_div_addHaar_ball b a (dist a b))
  have hshift :
      limsup (fun R : ℝ ↦ μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) atTop =
        limsup (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) atTop := by
    simpa only [Function.comp_def, Filter.map_add_atTop_eq] using
      Filter.limsup_comp (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) (· + dist a b) atTop
  exact hstep.trans_eq hshift

/-- On a finite-dimensional real normed space, the upper asymptotic ball density of a set with
respect to an additive Haar measure is independent of the basepoint. -/
theorem limsup_addHaar_inter_ball_div_eq (s : Set E) (a b : E) :
    limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) atTop :=
  le_antisymm (μ.limsup_addHaar_inter_ball_div_le s a b)
    (μ.limsup_addHaar_inter_ball_div_le s b a)

/-- On a finite-dimensional real normed space, nonzero scaling over any normed field `𝕜` acting on
`E` preserves the upper asymptotic ball density of a set at a fixed basepoint `a` with respect to
an additive Haar measure, in every finite dimension (including dimension `0`). -/
@[simp]
theorem limsup_addHaar_smul_inter_ball_div {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  rw [μ.limsup_addHaar_inter_ball_div_eq (c • s) a (c • a)]
  exact μ.limsup_addHaar_smul_inter_ball_smul_div hc s a

example {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  simp [hc]

example {c : ℝ} (hc : c ≠ 0) (s : Set E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball 0 R) / μ (ball (0 : E) R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball 0 R) / μ (ball (0 : E) R)) atTop := by
  simp [hc]

example {c : ℝ} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball (c • a) R) / μ (ball (c • a) R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball (c • a) R) / μ (ball (c • a) R)) atTop := by
  simp [hc]

/-- On a finite-dimensional real normed space, self-isometries preserve the upper asymptotic ball
density of a set with respect to an additive Haar measure. -/
theorem limsup_addHaar_image_inter_ball_div_of_isometry
    {f : E → E} (hf : Isometry f) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ (f '' s ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  rw [μ.limsup_addHaar_inter_ball_div_eq (f '' s) a (f a)]
  refine limsup_congr (Eventually.of_forall fun R ↦ ?_)
  have hnum : μ (f '' s ∩ ball (f a) R) = μ (s ∩ ball a R) := by
    rw [← Set.image_inter_preimage, hf.preimage_ball,
      μ.measure_image_of_isAddLeftInvariant_of_isometry hf]
  have hden : μ (ball (f a) R) = μ (ball a R) := by
    rw [μ.addHaar_ball_center (f a) R, μ.addHaar_ball_center a R]
  rw [hnum, hden]

/-- On a finite-dimensional real normed space, isometric additive actions (in particular,
translations) preserve the upper asymptotic ball density of a set with respect to an additive Haar
measure. Marked `@[simp]` as the canonical normal-form rule matching Mathlib's `scoped[Pointwise]`
simp lemma `Set.image_vadd`. -/
@[simp]
theorem limsup_addHaar_vadd_inter_ball_div
    {G : Type*} [VAdd G E] [IsIsometricVAdd G E] (v : G) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((v +ᵥ s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  simp_rw [← Set.image_vadd]
  exact μ.limsup_addHaar_image_inter_ball_div_of_isometry (isometry_vadd E v) s a

example {G : Type*} [VAdd G E] [IsIsometricVAdd G E] (v : G) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((v +ᵥ s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  simp

example {G : Type*} [VAdd G E] [IsIsometricVAdd G E] (v : G) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ (((v +ᵥ ·) '' s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  simp

end AddHaar

end MeasureTheory.Measure
