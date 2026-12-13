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
import SphereCeti.MeasureTheory.Integral.ExpDecay
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Derivatives of Laplace integrals on a half-line

An exponentially weighted integrable complex kernel has a holomorphic Laplace transform in
the interior of its half-plane of convergence. Every derivative inserts a factor `-t` in the
integrand. The lower endpoint may be any real number; for the infinite rays of magic-function
contours it is `1`.

Only one integrable exponential weight is assumed. The strict gap between that weight and the
real part of the parameter controls every polynomial moment. No continuity of the kernel is
required. Dominated differentiation applies on a vertical strip around the parameter: where
`t < 0`, the factor `exp (-w t)` grows with the real part of `w`.

The integrals are taken against an arbitrary measure `μ` on `ℝ`, since dominated
differentiation needs no property of Lebesgue measure. Lebesgue measure, the case of the contour
rays, is recovered by unification, as in the final example.

For a kernel bounded by `M exp (-b t)`, every weight `exp (-σ t)` with `σ > -b` is integrable,
and on `(1, ∞)` the real-parameter moments at `r ≥ 0` decay like `exp (-Re c · r)`. These two
estimates give the Schwartz decay of Laplace-tail profiles (`SchwartzMap.ofLaplaceTail`).

## Main statements

* `TauCeti.hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul`,
  `TauCeti.iteratedDeriv_integral_Ioi_mul_cexp_neg_mul`: complex derivatives of the Laplace
  tail are its polynomial moments.
* `TauCeti.iteratedDeriv_integral_Ioi_mul_cexp_neg_mul_real`: the real-parameter moment formula
  for a complex scale `c`.
* `TauCeti.contDiffOn_integral_Ioi_mul_cexp_neg_mul`,
  `TauCeti.contDiffOn_integral_Ioi_mul_cexp_neg_mul_real`: smoothness on the domain of
  convergence.
* `TauCeti.integrableOn_norm_mul_exp_neg_mul_of_norm_le`: an exponentially decaying kernel has
  an integrable growing weight.
* `TauCeti.norm_integral_Ioi_pow_mul_cexp_neg_mul_real_le`: exponential decay of the
  real-parameter moments.

## Provenance

Independent formalization. The derivative formulas apply Mathlib's dominated differentiation
theorem `hasDerivAt_integral_of_dominated_loc_of_deriv_le` in
`leanprover-community/mathlib4@1b1ccf4b088b32fa3f23f2de1127433254a81e1e`, file
`Mathlib/Analysis/Calculus/ParametricIntegral.lean` (Patrick Massot, Apache-2.0).
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology Complex ContDiff

namespace TauCeti

variable {f : ℝ → ℂ} {a σ : ℝ} {μ : Measure ℝ}

/-- Every polynomial moment of a Laplace integrand is integrable strictly inside the
half-plane determined by one integrable exponential weight. -/
theorem integrableOn_pow_mul_cexp_neg_mul_of_integrable_weight
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ)
    {z : ℂ} (hz : σ < z.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (-(t : ℂ)) ^ n * f t * cexp (-z * t)) (Ioi a) μ := by
  refine Integrable.mono (integrableOn_pow_mul_norm_mul_exp_neg_mul hw hz n)
    (((by fun_prop : Continuous fun t : ℝ ↦ (-(t : ℂ)) ^ n).aestronglyMeasurable.mul hf).mul
      (by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, norm_norm, Complex.norm_exp,
    Complex.re_mul_ofReal, Complex.neg_re, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_rfl

/-- Differentiating a polynomial moment of a Laplace transform inserts one more factor `-t`,
at every parameter `z` with `σ < z.re`. -/
theorem hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ)
    {z : ℂ} (hz : σ < z.re) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ ∫ (t : ℝ) in Ioi a, (-(t : ℂ)) ^ n * f t * cexp (-w * t) ∂μ)
      (∫ (t : ℝ) in Ioi a, (-(t : ℂ)) ^ (n + 1) * f t * cexp (-z * t) ∂μ) z := by
  -- Dominate on the strip `b < w.re < b'` around `z.re`, with `σ < b`. A strip, not a
  -- half-plane, since `exp (-w.re * t)` increases with `w.re` where `t < 0`.
  let b := (σ + z.re) / 2
  let b' := z.re + (z.re - σ) / 2
  have hb : σ < b := by dsimp [b]; linarith
  have hb' : σ < b' := by dsimp [b']; linarith
  have hzb : z.re ∈ Ioo b b' := ⟨by dsimp [b]; linarith, by dsimp [b']; linarith⟩
  have hm (w : ℂ) : AEStronglyMeasurable
      (fun t : ℝ ↦ (-(t : ℂ)) ^ n * f t * cexp (-w * t)) (μ.restrict (Ioi a)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (-(t : ℂ)) ^ n).aestronglyMeasurable.mul hf).mul
      (by fun_prop : Continuous fun t : ℝ ↦ cexp (-w * t)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (w : ℂ) (t : ℝ) ↦ (-(t : ℂ)) ^ (n + 1) * f t * cexp (-w * t))
    (bound := fun t : ℝ ↦ ‖t ^ (n + 1) * ‖f t‖ * Real.exp (-b * t)‖ +
      ‖t ^ (n + 1) * ‖f t‖ * Real.exp (-b' * t)‖)
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hzb)
    (.of_forall hm) (integrableOn_pow_mul_cexp_neg_mul_of_integrable_weight hf hw hz n)
    (integrableOn_pow_mul_cexp_neg_mul_of_integrable_weight hf hw hz
      (n + 1)).aestronglyMeasurable ?_
    ((integrableOn_pow_mul_norm_mul_exp_neg_mul hw hb (n + 1)).norm.add
      (integrableOn_pow_mul_norm_mul_exp_neg_mul hw hb' (n + 1)).norm) ?_).2
  · refine .of_forall fun t w (hw : w.re ∈ Ioo b b') ↦ ?_
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, norm_norm, Complex.norm_exp,
      Complex.re_mul_ofReal, Complex.neg_re, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_add]
    gcongr
    rcases le_total 0 t with ht | ht
    · exact (Real.exp_le_exp.2 (by nlinarith [hw.1])).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (by nlinarith [hw.2])).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact .of_forall fun t w _ ↦ by
      have h : HasDerivAt (fun v : ℂ ↦ cexp (-v * t))
          (cexp (-w * t) * (-(t : ℂ))) w := by
        simpa only [id_eq, Pi.neg_apply, neg_mul, one_mul] using
          ((hasDerivAt_id' w).neg.mul_const (t : ℂ)).cexp
      convert h.const_mul ((-(t : ℂ)) ^ n * f t) using 1
      ring

/-- The derivative of the Laplace tail of a complex kernel is its negative first moment. -/
theorem hasDerivAt_integral_Ioi_mul_cexp_neg_mul
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ)
    {z : ℂ} (hz : σ < z.re) :
    HasDerivAt (fun w : ℂ ↦ ∫ (t : ℝ) in Ioi a, f t * cexp (-w * t) ∂μ)
      (∫ (t : ℝ) in Ioi a, (-(t : ℂ)) * f t * cexp (-z * t) ∂μ) z := by
  simpa using hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul hf hw hz 0

/-- All complex derivatives of the Laplace tail are given by its polynomial moments. -/
theorem iteratedDeriv_integral_Ioi_mul_cexp_neg_mul
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ)
    {z : ℂ} (hz : σ < z.re) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ ∫ (t : ℝ) in Ioi a, f t * cexp (-w * t) ∂μ) z =
      ∫ (t : ℝ) in Ioi a, (-(t : ℂ)) ^ n * f t * cexp (-z * t) ∂μ := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun w : ℂ ↦ ∫ (t : ℝ) in Ioi a, f t * cexp (-w * t) ∂μ)
        =ᶠ[𝓝 z] (fun w : ℂ ↦ ∫ (t : ℝ) in Ioi a, (-(t : ℂ)) ^ n * f t * cexp (-w * t) ∂μ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      exact ih hw
    rw [heq.deriv_eq]
    exact (hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul hf hw hz n).deriv

/-- The real-parameter moment formula, with an arbitrary complex scale `c`. -/
theorem hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul_real
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ)
    (c : ℂ) (n : ℕ) {r : ℝ} (hr : σ < (c * (r : ℂ)).re) :
    HasDerivAt (fun s : ℝ ↦ ∫ (t : ℝ) in Ioi a,
        (-c * (t : ℂ)) ^ n * f t * cexp (-(c * (s : ℂ)) * t) ∂μ)
      (∫ (t : ℝ) in Ioi a,
        (-c * (t : ℂ)) ^ (n + 1) * f t * cexp (-(c * (r : ℂ)) * t) ∂μ) r := by
  have h := ((hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul hf hw hr n).comp
    (r : ℂ) ((hasDerivAt_id' (r : ℂ)).const_mul c)).comp_ofReal
  simp only [Function.comp_apply, mul_one] at h
  convert h.const_mul (c ^ n) using 1
  · funext s
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring
  · rw [← integral_mul_const, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring

/-- All real derivatives of a scaled Laplace tail insert powers of `-c t`. -/
theorem iteratedDeriv_integral_Ioi_mul_cexp_neg_mul_real
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ)
    (c : ℂ) {r : ℝ} (hr : σ < (c * (r : ℂ)).re) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ ∫ (t : ℝ) in Ioi a,
        f t * cexp (-(c * (s : ℂ)) * t) ∂μ) r =
      ∫ (t : ℝ) in Ioi a,
        (-c * (t : ℂ)) ^ n * f t * cexp (-(c * (r : ℂ)) * t) ∂μ := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun s : ℝ ↦ ∫ (t : ℝ) in Ioi a,
        f t * cexp (-(c * (s : ℂ)) * t) ∂μ) =ᶠ[𝓝 r]
        (fun s : ℝ ↦ ∫ (t : ℝ) in Ioi a,
          (-c * (t : ℂ)) ^ n * f t * cexp (-(c * (s : ℂ)) * t) ∂μ) := by
      have hopen : IsOpen {s : ℝ | σ < (c * (s : ℂ)).re} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hr] with s hs
      exact ih hs
    rw [heq.deriv_eq]
    exact (hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul_real hf hw c n hr).deriv

/-- A complex Laplace tail is smooth throughout the open half-plane of convergence. -/
theorem contDiffOn_integral_Ioi_mul_cexp_neg_mul
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ) :
    ContDiffOn ℂ ∞ (fun z : ℂ ↦ ∫ (t : ℝ) in Ioi a, f t * cexp (-z * t) ∂μ)
      {z | σ < z.re} := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ ∫ (t : ℝ) in Ioi a, f t * cexp (-z * t) ∂μ)
      {z | σ < z.re} := fun z hz ↦
    (hasDerivAt_integral_Ioi_mul_cexp_neg_mul hf hw hz).differentiableAt.differentiableWithinAt
  exact hd.contDiffOn (isOpen_lt continuous_const Complex.continuous_re)

/-- A scaled real Laplace tail is smooth on its open domain of convergence. -/
theorem contDiffOn_integral_Ioi_mul_cexp_neg_mul_real
    (hf : AEStronglyMeasurable f (μ.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) μ) (c : ℂ) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ ∫ (t : ℝ) in Ioi a,
      f t * cexp (-(c * (s : ℂ)) * t) ∂μ) {s | σ < (c * (s : ℂ)).re} :=
  ((contDiffOn_integral_Ioi_mul_cexp_neg_mul hf hw).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffOn (fun _ hs ↦ hs)

/-! ### Exponentially decaying kernels -/

/-- A kernel bounded by `M exp (-b t)` on `(a, ∞)` has an integrable exponential weight
`‖f t‖ exp (-σ t)` there for every `σ > -b`. -/
theorem integrableOn_norm_mul_exp_neg_mul_of_norm_le {b M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi a))) (hσ : -b < σ)
    (hbound : ∀ t ∈ Ioi a, ‖f t‖ ≤ M * Real.exp (-b * t)) :
    IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a) := by
  refine ((exp_neg_integrableOn_Ioi a (by linarith : 0 < b + σ)).const_mul M).mono'
    (hf.norm.mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-σ * t)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    ‖f t‖ * Real.exp (-σ * t) ≤ (M * Real.exp (-b * t)) * Real.exp (-σ * t) := by
      gcongr
      exact hbound t ht
    _ = M * Real.exp (-(b + σ) * t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- For a kernel bounded by `M exp (-b t)` on `(1, ∞)` and a scale with `0 ≤ Re c`, the `n`-th
real-parameter moment of the Laplace tail at `r ≥ 0` is at most
`‖c‖ ^ n M ∫ t ^ n exp (-b t) · exp (-Re c · r)`. -/
theorem norm_integral_Ioi_pow_mul_cexp_neg_mul_real_le {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ M * Real.exp (-b * t)) {c : ℂ} (hc : 0 ≤ c.re)
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ (t : ℝ) in Ioi 1, (-c * (t : ℂ)) ^ n * f t * cexp (-(c * (r : ℂ)) * t)‖ ≤
      ((‖c‖ ^ n * M) * ∫ t in Ioi (1 : ℝ), t ^ n * Real.exp (-b * t)) *
        Real.exp (-c.re * r) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-b * t)) (Ioi 1) := by
    simpa only [neg_mul] using
      (integrableOn_pow_mul_exp_neg_mul_Ioi n hb).mono_set (Ioi_subset_Ioi zero_le_one)
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), ((‖c‖ ^ n * M) * (t ^ n * Real.exp (-b * t))) *
        Real.exp (-c.re * r) := by
      refine norm_integral_le_of_norm_le ((hint.const_mul _).mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := zero_le_one.trans ht.le
      have he : Real.exp (-(c.re * r) * t) ≤ Real.exp (-c.re * r) := by
        apply Real.exp_le_exp.mpr
        have ht1 : 1 ≤ t := ht.le
        have := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hc hr)
        nlinarith
      simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht0, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      calc
        (‖c‖ * t) ^ n * ‖f t‖ * Real.exp (-(c.re * r) * t) ≤
            (‖c‖ * t) ^ n * (M * Real.exp (-b * t)) * Real.exp (-c.re * r) := by
          gcongr
          exact hbound t ht
        _ = _ := by rw [mul_pow]; ring
    _ = _ := by rw [integral_mul_const, integral_const_mul]

/-- At `r = 0`, when the kernel has an integrable growing exponential weight, the second
real derivative is the positive squared-scale moment, for Lebesgue measure. -/
example (hf : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hw : IntegrableOn (fun t : ℝ ↦ ‖f t‖ * Real.exp (-σ * t)) (Ioi a))
    (hσ : σ < 0) (c : ℂ) :
    iteratedDeriv 2 (fun s : ℝ ↦ ∫ (t : ℝ) in Ioi a,
      f t * cexp (-(c * (s : ℂ)) * t)) 0 =
      ∫ (t : ℝ) in Ioi a, (c * (t : ℂ)) ^ 2 * f t := by
  simpa using iteratedDeriv_integral_Ioi_mul_cexp_neg_mul_real hf hw c
    (r := 0) (by simpa using hσ) 2

end TauCeti
