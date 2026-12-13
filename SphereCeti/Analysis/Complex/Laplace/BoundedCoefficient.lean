/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Laplace-type integrals with a bounded coefficient

For an integrable complex kernel `f` and an ae bounded measurable coefficient `g` on an
arbitrary measure space, the integral `∫ f(t) exp(z g(t)) dμ` has a complex derivative at every
`z`. Differentiation inserts a factor `g(t)`, so every complex or real derivative is a
polynomial moment of the same integral. The kernel need not be continuous and the measure need
not be finite.

For `g(t) = -t` on a bounded interval these specialize to the truncated Laplace transforms of
`TauCeti.hasDerivAt_intervalIntegral_mul_cexp_neg_mul`; the half-line case, where the
coefficient is unbounded, is `TauCeti.hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul`. Keeping
the whole exponent `z g(t)` inside the integral lets a single bound `Re g(t) ≤ -b` control
every derivative at once. This is how a contour integral along a finite segment, such as a
horizontal piece of a magic-function contour, becomes a Schwartz profile in the parameter
(`SchwartzMap.ofExponentialIntegral`).

## Main statements

* `TauCeti.hasDerivAt_integral_pow_mul_cexp_mul`: differentiating a moment inserts one more
  factor `g(t)`.
* `TauCeti.iteratedDeriv_integral_mul_cexp_mul`,
  `TauCeti.iteratedDeriv_integral_mul_cexp_mul_real`: every complex or real derivative is a
  moment.
* `TauCeti.contDiff_integral_mul_cexp_mul_real`: smoothness in a real parameter.
* `TauCeti.norm_integral_pow_mul_cexp_mul_le`: if `Re g(t) ≤ -b`, every moment at `r ≥ 0` is
  `O(exp (-b r))`.
-/

public section

open Filter MeasureTheory Metric
open scoped Topology Complex ContDiff

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ} {K : ℝ}

/-- Polynomial moments of an exponential integral with bounded coefficient are integrable. -/
theorem integrable_pow_mul_cexp_mul (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K) (n : ℕ) (z : ℂ) :
    Integrable (fun t ↦ (g t) ^ n * f t * cexp (z * g t)) μ := by
  refine (hf.norm.const_mul (K ^ n * Real.exp (‖z‖ * K))).mono'
    ((hg.pow n |>.mul hf.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hg))) ?_
  filter_upwards [hbound] with t ht
  simp only [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (z * g t).re ≤ ‖z‖ * K :=
    (Complex.re_le_norm _).trans (by rw [norm_mul]; gcongr)
  calc
    ‖g t‖ ^ n * ‖f t‖ * Real.exp (z * g t).re ≤
        K ^ n * ‖f t‖ * Real.exp (‖z‖ * K) := by gcongr
    _ = _ := by ring

/-- Differentiation under an exponential integral with bounded coefficient inserts one more
factor of the coefficient. -/
theorem hasDerivAt_integral_pow_mul_cexp_mul (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K)
    (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∫ t, (g t) ^ n * f t * cexp (w * g t) ∂μ)
      (∫ t, (g t) ^ (n + 1) * f t * cexp (z * g t) ∂μ) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t ↦ (g t) ^ n * f t * cexp (w * g t))
    (F' := fun w t ↦ (g t) ^ (n + 1) * f t * cexp (w * g t))
    (bound := fun t ↦ (K ^ (n + 1) * Real.exp ((‖z‖ + 1) * K)) * ‖f t‖)
    (ball_mem_nhds z one_pos)
    (.of_forall fun w ↦ (hg.pow n |>.mul hf.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hg)))
    (integrable_pow_mul_cexp_mul hf hg hK hbound n z)
    (integrable_pow_mul_cexp_mul hf hg hK hbound (n + 1) z).aestronglyMeasurable
    ?_ (hf.norm.const_mul _) (.of_forall fun t w _ ↦ ?_)).2
  · filter_upwards [hbound] with t ht w hw
    have hwN : ‖w‖ ≤ ‖z‖ + 1 := by
      rw [mem_ball_iff_norm] at hw
      have := norm_sub_norm_le w z
      linarith
    have hre : (w * g t).re ≤ (‖z‖ + 1) * K :=
      (Complex.re_le_norm _).trans (by rw [norm_mul]; gcongr)
    simp only [norm_mul, norm_pow, Complex.norm_exp]
    calc
      ‖g t‖ ^ (n + 1) * ‖f t‖ * Real.exp (w * g t).re ≤
          K ^ (n + 1) * ‖f t‖ * Real.exp ((‖z‖ + 1) * K) := by gcongr
      _ = _ := by ring
  · have h : HasDerivAt (fun w : ℂ ↦ cexp (w * g t)) (cexp (w * g t) * g t) w := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id' w).mul_const (g t)).cexp
    convert h.const_mul ((g t) ^ n * f t) using 1
    ring

/-- All complex derivatives of an exponential integral with bounded coefficient are moments. -/
theorem iteratedDeriv_integral_mul_cexp_mul (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K)
    (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ ∫ t, f t * cexp (w * g t) ∂μ) z =
      ∫ t, (g t) ^ n * f t * cexp (z * g t) ∂μ := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_integral_pow_mul_cexp_mul hf hg hK hbound n z).deriv

/-- All real derivatives of an exponential integral with bounded coefficient are moments. -/
theorem iteratedDeriv_integral_mul_cexp_mul_real (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K)
    (n : ℕ) (r : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ ∫ t, f t * cexp ((s : ℂ) * g t) ∂μ) r =
      ∫ t, (g t) ^ n * f t * cexp ((r : ℂ) * g t) ∂μ := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have h := (hasDerivAt_integral_pow_mul_cexp_mul hf hg hK hbound n (r : ℂ)).comp_ofReal
    simpa only [mul_one] using h.deriv

/-- The real-parameter integral with bounded coefficient is smooth everywhere. -/
theorem contDiff_integral_mul_cexp_mul_real (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ ∫ t, f t * cexp ((r : ℂ) * g t) ∂μ) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ ∫ t, f t * cexp (z * g t) ∂μ) := by
    intro z
    simpa only [pow_zero, one_mul] using
      (hasDerivAt_integral_pow_mul_cexp_mul hf hg hK hbound 0 z).differentiableAt
  exact (hd.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

/-- If the coefficient has real part at most `-b`, then at every parameter `r ≥ 0` the `n`-th
moment is at most `K ^ n ‖f‖₁ exp (-b r)`. -/
theorem norm_integral_pow_mul_cexp_mul_le (hf : Integrable f μ) (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K) {b : ℝ} (hre : ∀ᵐ t ∂μ, (g t).re ≤ -b)
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ t, (g t) ^ n * f t * cexp ((r : ℂ) * g t) ∂μ‖ ≤
      (K ^ n * ∫ t, ‖f t‖ ∂μ) * Real.exp (-b * r) := by
  calc
    _ ≤ ∫ t, (K ^ n * Real.exp (-b * r)) * ‖f t‖ ∂μ := by
      refine norm_integral_le_of_norm_le (hf.norm.const_mul _) ?_
      filter_upwards [hbound, hre] with t ht ht'
      simp only [norm_mul, norm_pow, Complex.norm_exp, Complex.re_ofReal_mul]
      have he : Real.exp (r * (g t).re) ≤ Real.exp (-b * r) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc
        ‖g t‖ ^ n * ‖f t‖ * Real.exp (r * (g t).re) ≤
            K ^ n * ‖f t‖ * Real.exp (-b * r) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

end TauCeti
