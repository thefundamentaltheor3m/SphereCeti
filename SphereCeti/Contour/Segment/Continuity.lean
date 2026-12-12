/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Analysis.GaussianKernel

/-!
# Continuity of Gaussian segment integrals

For a segment `z(t) = a + t (b - a)`, `0 < t ≤ 1`, and a kernel `g : ℂ → ℂ`, the Gaussian segment
integral is the function `x ↦ ∫₀¹ g(z(t)) exp(πi ‖x‖² z(t)) (b - a) dt` on a seminormed additive
group `E`.  If `‖g(z(t))‖` is integrable on `(0, 1]`, then this function is continuous: for `x`
near a given point, `|exp(πi ‖x‖² z(t))|` is bounded uniformly in `t`, since `Im z(t)` is bounded
below on the segment.

Let `μ` be a nonzero measure on `E`.  If the real kernel `‖g(z(t))‖ exp(-π ‖x‖² Im z(t))`
is integrable on `E × (0, 1]` for `μ` times Lebesgue measure, then `‖g(z(t))‖` is integrable on
`(0, 1]`, since `Im z(t)` is bounded on the segment.  Conversely, let `E` be a real inner product
space of dimension `n` with Lebesgue measure, and let `z(t)` lie in the open upper half-plane for
`0 < t ≤ 1`.  Then integrability of `‖g(z(t))‖ (Im z(t))^{-n/2}` on `(0, 1]` gives integrability of
`‖g(z(t))‖ exp(-π ‖x‖² Im z(t))` on `E × (0, 1]`, since the Gaussian `exp(-π s ‖x‖²)` has total
mass `s^{-n/2}`.  For Lebesgue measure on a finite-dimensional real inner product space, the
integrability of the real kernel is the integrability hypothesis of the Fourier identities of the
left and central legs of the magic contour, so the Gaussian segment integrals of those legs are
continuous.

## Main statements

* `SphereCeti.Contour.continuous_segment_gaussian_integral`: continuity of a Gaussian segment
  integral along a segment.
* `SphereCeti.Contour.integrableOn_norm_of_integrable_prod`: integrability of
  `‖g(z(t))‖ exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` gives integrability of `‖g(z(t))‖` on `(0, 1]`.
* `SphereCeti.Contour.integrable_prod_of_integrableOn_rpow`: integrability of
  `‖g(z(t))‖ (Im z(t))^{-n/2}` on `(0, 1]` gives integrability of `‖g(z(t))‖ exp(-π ‖x‖² Im z(t))`
  on `E × (0, 1]`.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace SphereCeti.Contour

/-- Along a segment `z(t) = a + t (b - a)`, if `‖g(z(t))‖` is integrable on `(0, 1]`, then the
Gaussian segment integral `x ↦ ∫₀¹ g(z(t)) exp(πi ‖x‖² z(t)) (b - a) dt` is continuous. -/
theorem continuous_segment_gaussian_integral {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℂ} {g : ℂ → ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ ‖g (a + t * (b - a))‖) (Ioc 0 1)) :
    Continuous (fun x : E ↦ ∫ t in (0 : ℝ)..1,
      g (a + t * (b - a)) * cexp (π * I * (‖x‖ ^ 2 : ℝ) * (a + t * (b - a))) * (b - a)) := by
  by_cases hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g (a + t * (b - a)))
    (volume.restrict (Ioc (0 : ℝ) 1))
  · refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    -- Near `x₀`, `‖x‖² ≤ R`, and `-Im z(t) ≤ C` on the segment, so `|exp(πi ‖x‖² z(t))|` is at
    -- most `exp(π R C)`.
    set R := (‖x₀‖ + 1) ^ 2
    set C := max 0 (max (-a.im) (-b.im))
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun t ↦ ‖g (a + t * (b - a))‖ * Real.exp (π * R * C) * ‖b - a‖)
      (.of_forall fun x ↦ ?_) ?_ ?_ ?_
    · rw [uIoc_of_le zero_le_one]
      exact (hmeas.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul_const _
    · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      refine ae_of_all _ fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul, norm_mul, Complex.norm_exp]
      gcongr
      have hr : 0 ≤ ‖x‖ ^ 2 := by positivity
      have hR : ‖x‖ ^ 2 ≤ R := pow_le_pow_left₀ (norm_nonneg _) (norm_lt_of_mem_ball hx).le 2
      have him : -(a + t * (b - a)).im ≤ C := by
        have h : -(a + t * (b - a)).im = (1 - t) * -a.im + t * -b.im := by
          simp only [add_im, im_ofReal_mul, sub_im]
          ring
        rw [h]
        linarith [mul_le_mul_of_nonneg_left (le_max_left (-a.im) (-b.im)) (sub_nonneg.2 ht.2),
          mul_le_mul_of_nonneg_left (le_max_right (-a.im) (-b.im)) ht.1.le,
          le_max_right (0 : ℝ) (max (-a.im) (-b.im))]
      generalize ‖x‖ ^ 2 = r at hr hR ⊢
      have hre : (π * I * (r : ℂ) * (a + t * (b - a))).re = π * r * -(a + t * (b - a)).im := by
        simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im, sub_re,
          sub_im]
        ring
      rw [hre]
      exact (mul_le_mul_of_nonneg_left him (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (le_max_left _ _))
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (hg.mul_const _).mul_const _
    · exact ae_of_all _ fun t _ ↦ by fun_prop
  · -- Without measurability of the kernel along the segment, the function is zero.
    rcases eq_or_ne b a with rfl | hba
    · simpa using continuous_const
    convert continuous_const (y := (0 : ℂ)) using 1
    funext x
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_non_aestronglyMeasurable fun h ↦ hmeas ?_
    refine (aestronglyMeasurable_fun_smul_iff₀ (c := fun t : ℝ ↦
      cexp (π * I * (‖x‖ ^ 2 : ℝ) * (a + t * (b - a))) * (b - a))
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ mul_ne_zero (exp_ne_zero _) (sub_ne_zero.mpr hba))).mp ?_
    exact h.congr (ae_of_all _ fun t ↦ by simp only [smul_eq_mul]; ring)

/-- Let `μ` be a nonzero measure on `E`.  If `‖g(z(t))‖ exp(-π ‖x‖² Im z(t))` is
integrable on `E × (0, 1]` for `μ` times Lebesgue measure, along the segment
`z(t) = a + t (b - a)`, then `‖g(z(t))‖` is integrable on `(0, 1]`. -/
theorem integrableOn_norm_of_integrable_prod {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [NeZero μ] {a b : ℂ} {g : ℂ → ℂ}
    (hint : Integrable (fun q : E × ℝ ↦
      ‖g (a + q.2 * (b - a))‖ * Real.exp (-π * ‖q.1‖ ^ 2 * (a + q.2 * (b - a)).im))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
    IntegrableOn (fun t : ℝ ↦ ‖g (a + t * (b - a))‖) (Ioc 0 1) := by
  -- Some slice `x₀` of the product is integrable on `(0, 1]`.
  obtain ⟨x₀, hx₀⟩ := ((integrable_prod_iff hint.aestronglyMeasurable).mp hint).1.exists
  -- Multiplying the slice by `exp(π ‖x₀‖² Im z(t))`, continuous on `[0, 1]`, gives `‖g(z(t))‖`.
  have hexp (t : ℝ) : ‖g (a + t * (b - a))‖ = (‖g (a + t * (b - a))‖ *
      Real.exp (-π * ‖x₀‖ ^ 2 * (a + t * (b - a)).im)) *
        Real.exp (π * ‖x₀‖ ^ 2 * (a + t * (b - a)).im) := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  exact (IntegrableOn.mul_continuousOn_of_subset
    (g' := fun t : ℝ ↦ Real.exp (π * ‖x₀‖ ^ 2 * (a + t * (b - a)).im)) hx₀ (by fun_prop)
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun (fun t _ ↦ (hexp t).symm)
    measurableSet_Ioc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Conversely, if `‖g(z(t))‖ (Im z(t))^{-n/2}` is integrable on `(0, 1]`, where `n` is the
dimension of `E` and the segment `z(t) = a + t (b - a)` lies in the upper half-plane for
`0 < t ≤ 1`, then the real kernel `‖g(z(t))‖ exp(-π ‖x‖² Im z(t))` is integrable on
`E × (0, 1]`: the Gaussian `exp(-π s ‖x‖²)` has total mass `s^{-n/2}`. -/
theorem integrable_prod_of_integrableOn_rpow {a b : ℂ}
    (hab : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (a + t * (b - a)).im) {g : ℂ → ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ ‖g (a + t * (b - a))‖ *
      (a + t * (b - a)).im ^ (-(Module.finrank ℝ E / 2 : ℝ))) (Ioc 0 1)) :
    Integrable (fun q : E × ℝ ↦
      ‖g (a + q.2 * (b - a))‖ * Real.exp (-π * ‖q.1‖ ^ 2 * (a + q.2 * (b - a)).im))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  -- Multiplying `hg`'s integrand by `(Im z(t))^{n/2}`, continuous on `[0, 1]`, gives `‖g(z(t))‖`.
  have hgint : IntegrableOn (fun t : ℝ ↦ ‖g (a + t * (b - a))‖) (Ioc 0 1) := by
    refine (hg.mul_continuousOn_of_subset
      (g' := fun t : ℝ ↦ (a + t * (b - a)).im ^ (Module.finrank ℝ E / 2 : ℝ))
      ((Real.continuous_rpow_const (by positivity)).comp (by fun_prop)).continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioc
    dsimp only
    rw [mul_assoc, ← Real.rpow_add (hab t ht), neg_add_cancel, Real.rpow_zero, mul_one]
  refine (integrable_mul_rexp_neg_pi_mul_sq_norm_prod_restrict_iff measurableSet_Ioc
    hgint.aestronglyMeasurable (by fun_prop) hab).mpr ?_
  simpa only [neg_div] using hg

end SphereCeti.Contour
