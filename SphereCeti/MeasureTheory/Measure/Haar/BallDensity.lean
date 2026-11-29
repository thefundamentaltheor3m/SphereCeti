/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import SphereCeti.MeasureTheory.Measure.Haar.Hausdorff
import SphereCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Upper asymptotic ball density under additive Haar measure

For a set `s` in a pseudometric measure space `(E, μ)` and a basepoint `a : E`, the upper
asymptotic ball density of `s` at `a` is
`limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop`.

These lemmas provide the geometric measure theory behind asymptotic packing densities: they show
that upper density is independent of the choice of expanding-ball center and is invariant under
congruences (isometries and isometric additive actions) and similarities (nonzero scalings).

On any proper normed space `E` over a normed field `𝕜` equipped with an additive Haar measure `μ`:

* Mathlib's `MeasureTheory.addEquivAddHaarChar_smul_preimage`,
  `MeasureTheory.addEquivAddHaarChar_pos`, and `smul_ball` show that scaling `s` by a nonzero
  scalar `c : 𝕜` while simultaneously transforming the comparison ball from `ball a R` to
  `ball (c • a) (‖c‖ * R)` preserves the finite-radius Haar density ratio;
* reindexing the radius by `R ↦ ‖c‖ * R` via `OrderIso.mulLeft₀` yields transported-center
  scaling invariance of upper asymptotic ball density (`ball (c • a) R` to `ball a R`).

On a finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`:

* the shifted-radius ball volume limit
  `MeasureTheory.Measure.tendsto_addHaar_ball_add_const_div_addHaar_ball` (from
  `Measure.addHaar_ball_mul_of_pos`, `Measure.addHaar_ball_center`, and
  `TauCeti.tendsto_add_div_add_atTop`) implies that the upper asymptotic ball density of an
  arbitrary set `s` is independent of the basepoint, in every finite dimension (including
  dimension `0`);
* combining basepoint independence with the transported-center scaling theorem yields
  same-center invariance under nonzero real scalings `c • s` (`c ≠ 0`), in every finite dimension
  (including dimension `0`);
* combining basepoint independence with `MeasureTheory.Measure.addHaar_image_of_isometry` (proved
  via `Measure.isAddLeftInvariant_eq_smul`, `Isometry.hausdorffMeasure_image`, and
  `isAddHaarMeasure_hausdorffMeasure`) and `Measure.addHaar_ball_center` yields invariance under
  all self-isometries `f : E → E` (without assuming surjectivity) and all isometric additive
  actions `v +ᵥ s` (in particular, translations).

The canonical scaling and pointwise `vadd` invariance lemmas are registered with `@[simp]`; in
particular, `limsup_addHaar_vadd_inter_ball_div` provides the `@[simp]` normal-form rule matching
Mathlib's `@[simp] Set.image_vadd`.

## Main statements

* `MeasureTheory.Measure.addHaar_smul_inter_ball_div`: finite-radius scaling invariance when the
  set `s` is scaled to `c • s` and the comparison ball changes from `ball a R` to
  `ball (c • a) (‖c‖ * R)` over any normed field `𝕜` and proper normed space `E`.
* `MeasureTheory.Measure.limsup_addHaar_smul_inter_ball_smul_div`: transported-center asymptotic
  scaling invariance (changing `ball a R` to `ball (c • a) R`) over any normed field `𝕜` and
  proper normed space `E`.
* `MeasureTheory.Measure.limsup_addHaar_inter_ball_div_eq`: basepoint independence of upper
  asymptotic ball density on a finite-dimensional real normed space.
* `MeasureTheory.Measure.limsup_addHaar_smul_inter_ball_div`: same-center asymptotic scaling
  invariance under nonzero real scalars.
* `MeasureTheory.Measure.limsup_addHaar_image_inter_ball_div_of_isometry`,
  `MeasureTheory.Measure.limsup_addHaar_vadd_inter_ball_div`: invariance under self-isometries
  and isometric additive actions.
-/

public section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory.Measure

section ProperSpace

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Scaling a set by a nonzero scalar `c` while transforming the comparison ball from `ball a R`
to `ball (c • a) (‖c‖ * R)` preserves the finite-radius Haar density ratio. -/
@[simp]
theorem addHaar_smul_inter_ball_div {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) (R : ℝ) :
    μ ((c • s) ∩ ball (c • a) (‖c‖ * R)) / μ (ball (c • a) (‖c‖ * R)) =
      μ (s ∩ ball a R) / μ (ball a R) := by
  let φ : E ≃ₜ+ E :=
    { toEquiv := (Homeomorph.smulOfNeZero c hc).toEquiv
      map_add' := smul_add c
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  have hsmul : ∀ t : Set E, μ (c • t) = addEquivAddHaarChar φ • μ t := fun t ↦ by
    have hpre : φ ⁻¹' (c • t) = t := by
      ext x
      have hφx : φ x = c • x := rfl
      rw [mem_preimage, hφx]
      exact Set.smul_mem_smul_set_iff₀ hc t x
    rw [← addEquivAddHaarChar_smul_preimage μ φ, hpre]
  have hchar0 : (addEquivAddHaarChar φ : ℝ≥0∞) ≠ 0 :=
    (ENNReal.coe_pos.mpr (addEquivAddHaarChar_pos φ)).ne'
  rw [← _root_.smul_ball hc a R, ← smul_set_inter₀ hc, hsmul, hsmul,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  exact ENNReal.mul_div_mul_left _ _ hchar0 ENNReal.coe_ne_top

/-- Scaling a set by a nonzero scalar `c` while transporting the comparison center from `a` to
`c • a` preserves the upper asymptotic Haar ball density on any proper normed space. -/
@[simp]
theorem limsup_addHaar_smul_inter_ball_smul_div {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball (c • a) R) / μ (ball (c • a) R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  have hmap : Filter.map (fun R : ℝ ↦ ‖c‖ * R) atTop = atTop := by
    have hcoe :
        (⇑(OrderIso.mulLeft₀ ‖c‖ (norm_pos_iff.mpr hc)) : ℝ → ℝ) = fun R ↦ ‖c‖ * R :=
      funext fun R ↦ OrderIso.mulLeft₀_apply ‖c‖ (norm_pos_iff.mpr hc) R
    rw [← hcoe]
    exact (OrderIso.mulLeft₀ ‖c‖ (norm_pos_iff.mpr hc)).map_atTop
  symm
  simpa only [Function.comp_def, hmap, μ.addHaar_smul_inter_ball_div hc s a] using
    Filter.limsup_comp (fun R : ℝ ↦ μ ((c • s) ∩ ball (c • a) R) / μ (ball (c • a) R))
      (fun R : ℝ ↦ ‖c‖ * R) atTop

example {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) (R : ℝ) :
    μ ((c • s) ∩ ball (c • a) (‖c‖ * R)) / μ (ball (c • a) (‖c‖ * R)) =
      μ (s ∩ ball a R) / μ (ball a R) := by
  simp [hc]

example {c : 𝕜} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball (c • a) R) / μ (ball (c • a) R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  simp [hc]

end ProperSpace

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
  have h1 : limsup (fun R : ℝ ↦ μ (ball b (R + dist a b)) / μ (ball a R)) atTop = 1 :=
    (μ.tendsto_addHaar_ball_add_const_div_addHaar_ball b a (dist a b)).limsup_eq
  calc
    limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop
      ≤ limsup (fun R : ℝ ↦ (μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) *
          (μ (ball b (R + dist a b)) / μ (ball a R))) atTop := limsup_le_limsup hle
    _ ≤ limsup (fun R : ℝ ↦ μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b))) atTop *
          limsup (fun R : ℝ ↦ μ (ball b (R + dist a b)) / μ (ball a R)) atTop := by
        simpa only [Pi.mul_def] using ENNReal.limsup_mul_le'
          (u := fun R : ℝ ↦ μ (s ∩ ball b (R + dist a b)) / μ (ball b (R + dist a b)))
          (v := fun R : ℝ ↦ μ (ball b (R + dist a b)) / μ (ball a R))
          (Or.inr (by rw [h1]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [h1]; exact one_ne_zero))
    _ = limsup (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) atTop := by
        rw [h1, mul_one]
        simpa only [Function.comp_def, Filter.map_add_atTop_eq] using
          Filter.limsup_comp (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) (· + dist a b) atTop

/-- The upper asymptotic ball density of a set with respect to an additive Haar measure is
independent of the basepoint. -/
theorem limsup_addHaar_inter_ball_div_eq (s : Set E) (a b : E) :
    limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball b R) / μ (ball b R)) atTop :=
  le_antisymm (μ.limsup_addHaar_inter_ball_div_le s a b)
    (μ.limsup_addHaar_inter_ball_div_le s b a)

/-- Nonzero real scaling preserves the upper asymptotic ball density of a set at a fixed basepoint
with respect to an additive Haar measure, in every finite dimension (including dimension `0`). -/
@[simp]
theorem limsup_addHaar_smul_inter_ball_div {c : ℝ} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  rw [μ.limsup_addHaar_inter_ball_div_eq (c • s) a (c • a)]
  exact μ.limsup_addHaar_smul_inter_ball_smul_div hc s a

example {c : ℝ} (hc : c ≠ 0) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ ((c • s) ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  simp [hc]

/-- Self-isometries preserve the upper asymptotic ball density of a set with respect to an additive
Haar measure. -/
theorem limsup_addHaar_image_inter_ball_div_of_isometry
    {f : E → E} (hf : Isometry f) (s : Set E) (a : E) :
    limsup (fun R : ℝ ↦ μ (f '' s ∩ ball a R) / μ (ball a R)) atTop =
      limsup (fun R : ℝ ↦ μ (s ∩ ball a R) / μ (ball a R)) atTop := by
  rw [μ.limsup_addHaar_inter_ball_div_eq (f '' s) a (f a)]
  refine limsup_congr (Eventually.of_forall fun R ↦ ?_)
  have hnum : μ (f '' s ∩ ball (f a) R) = μ (s ∩ ball a R) := by
    rw [← Set.image_inter_preimage, hf.preimage_ball, μ.addHaar_image_of_isometry hf]
  have hden : μ (ball (f a) R) = μ (ball a R) := by
    rw [μ.addHaar_ball_center (f a) R, μ.addHaar_ball_center a R]
  rw [hnum, hden]

/-- Isometric additive actions (in particular, translations) preserve the upper asymptotic ball
density of a set with respect to an additive Haar measure. Marked `@[simp]` as the canonical
normal-form rule matching Mathlib's `@[simp] Set.image_vadd`. -/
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
