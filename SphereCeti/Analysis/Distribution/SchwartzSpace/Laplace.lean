/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Complex.Laplace.BoundedCoefficient
public import SphereCeti.Analysis.Complex.Laplace.Decay
public import SphereCeti.Analysis.Complex.Laplace.Tail
public import SphereCeti.Analysis.Distribution.SchwartzSpace.HalfLine

/-!
# Schwartz profiles from finite and infinite Laplace integrals

Three kinds of Laplace-type integrals in a parameter `r` give Schwartz profiles on the
nonnegative half-line:

* a finite Laplace integral `∫ t in (0, T], f(t) exp(-c r t)` whose kernel has cusp decay
  `‖f(t)‖ ≤ M exp(-a/t)`;
* an integral `∫ f(t) exp(r g(t)) dμ` with a bounded coefficient `g` of real part at most
  `-b < 0`;
* a Laplace tail `∫ t in (1, ∞), f(t) exp(-c r t)` of an exponentially decaying kernel, with
  `Re c > 0`.

Each constructor extends the profile by a smooth cutoff at negative arguments
(`SchwartzMap.mkOfHalfLineSqrtExponentialDecay`) and has an evaluation theorem at every `r ≥ 0`.
In the contour integrals defining the eigencomponents of the magic functions they handle,
respectively, the finite vertical pieces ending at a cusp, the horizontal pieces, and the
infinite vertical ray.

## Main statements

* `SchwartzMap.ofFiniteLaplace`, `SchwartzMap.ofFiniteLaplace_apply_of_nonneg`;
* `SchwartzMap.ofExponentialIntegral`, `SchwartzMap.ofExponentialIntegral_apply_of_nonneg`;
* `SchwartzMap.ofLaplaceTail`, `SchwartzMap.ofLaplaceTail_apply_of_nonneg`.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology Complex ContDiff SchwartzMap

namespace SchwartzMap

/-- A finite Laplace profile with cusp decay, extended to a Schwartz function without changing
any nonnegative value. -/
noncomputable def ofFiniteLaplace {f : ℝ → ℂ} {a T M : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hf : IntegrableOn f (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, ‖f t‖ ≤ M * Real.exp (-a / t)) (c : ℂ) (hc : 0 < c.re) :
    𝓢(ℝ, ℂ) :=
  mkOfHalfLineSqrtExponentialDecay 1 one_pos
    (fun r : ℝ ↦ ∫ (t : ℝ) in Ioc 0 T, f t * cexp (-(c * (r : ℂ)) * t))
    (by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hf
      simpa only [intervalIntegral.integral_of_le hT.le] using
        (TauCeti.contDiff_intervalIntegral_mul_cexp_neg_mul_real hi c).contDiffOn)
    (fun n ↦ ⟨2 * Real.sqrt a * Real.sqrt c.re, by positivity,
      TauCeti.isBigO_iteratedDeriv_integral_Ioc_mul_cexp_neg_mul_exp_neg_mul_sqrt ha.le hT hf
        hbound c hc.le n⟩)

/-- The finite Laplace Schwartz profile agrees with its defining integral for `r ≥ 0`. -/
@[simp]
theorem ofFiniteLaplace_apply_of_nonneg {f : ℝ → ℂ} {a T M : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hf : IntegrableOn f (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, ‖f t‖ ≤ M * Real.exp (-a / t)) (c : ℂ) (hc : 0 < c.re)
    {r : ℝ} (hr : 0 ≤ r) :
    ofFiniteLaplace ha hT hf hbound c hc r =
      ∫ (t : ℝ) in Ioc 0 T, f t * cexp (-(c * (r : ℂ)) * t) := by
  unfold ofFiniteLaplace
  exact mkOfHalfLineSqrtExponentialDecay_apply_of_nonneg _ _ _ _ _ hr

/-- An integrable kernel with bounded exponential coefficient of strictly negative real part
has a Schwartz extension on the nonnegative half-line. -/
noncomputable def ofExponentialIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} {K b : ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K) (hb : 0 < b)
    (hre : ∀ᵐ t ∂μ, (g t).re ≤ -b) : 𝓢(ℝ, ℂ) :=
  mkOfHalfLineSqrtExponentialDecay 1 one_pos
    (fun r : ℝ ↦ ∫ t, f t * cexp ((r : ℂ) * g t) ∂μ)
    (TauCeti.contDiff_integral_mul_cexp_mul_real hf hg hK hbound).contDiffOn fun n ↦ by
      refine ⟨b, hb, Asymptotics.IsBigO.of_bound (K ^ n * ∫ t, ‖f t‖ ∂μ) ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [TauCeti.iteratedDeriv_integral_mul_cexp_mul_real hf hg hK hbound n r,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine (TauCeti.norm_integral_pow_mul_cexp_mul_le hf hK hbound hre n
        (zero_le_one.trans hr)).trans ?_
      have hs : Real.sqrt r ≤ r := Real.sqrt_le_self_iff.mpr (Or.inr hr)
      apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hK n)
        (integral_nonneg fun _ ↦ norm_nonneg _))
      apply Real.exp_le_exp.mpr
      nlinarith

/-- Evaluation of the Schwartz extension of a bounded-coefficient exponential integral. -/
@[simp]
theorem ofExponentialIntegral_apply_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} {K b : ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K) (hb : 0 < b)
    (hre : ∀ᵐ t ∂μ, (g t).re ≤ -b) {r : ℝ} (hr : 0 ≤ r) :
    ofExponentialIntegral hf hg hK hbound hb hre r = ∫ t, f t * cexp ((r : ℂ) * g t) ∂μ := by
  unfold ofExponentialIntegral
  exact mkOfHalfLineSqrtExponentialDecay_apply_of_nonneg _ _ _ _ _ hr

/-- The Laplace tail of an exponentially decaying complex kernel, with a complex scale `c` of
positive real part, has a Schwartz extension agreeing with the integral at every nonnegative
parameter. -/
noncomputable def ofLaplaceTail {f : ℝ → ℂ} {b M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hb : 0 < b) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ M * Real.exp (-b * t)) (c : ℂ) (hc : 0 < c.re) :
    𝓢(ℝ, ℂ) :=
  mkOfHalfLineSqrtExponentialDecay (b / (2 * c.re)) (div_pos hb (mul_pos two_pos hc))
    (fun r : ℝ ↦ ∫ (t : ℝ) in Ioi 1, f t * cexp (-(c * (r : ℂ)) * t))
    (by
      apply (TauCeti.contDiffOn_integral_Ioi_mul_cexp_neg_mul_real hf
        (TauCeti.integrableOn_norm_mul_exp_neg_mul_of_norm_le (σ := -b / 2) hf (by linarith)
          hbound) c).mono
      intro r hr
      simp only [mem_ofPred_eq, Complex.re_mul_ofReal]
      have he : c.re * (-(b / (2 * c.re))) = -b / 2 := by field_simp
      have := mul_lt_mul_of_pos_left (mem_Ioi.mp hr) hc
      linarith)
    (fun n ↦ by
      let C := (‖c‖ ^ n * M) * ∫ t in Ioi (1 : ℝ), t ^ n * Real.exp (-b * t)
      have hC : 0 ≤ C := by
        apply mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg c) n) hM)
        exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t ht ↦ by positivity [zero_le_one.trans ht.le])
      refine ⟨c.re, hc, Asymptotics.IsBigO.of_bound C ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [TauCeti.iteratedDeriv_integral_Ioi_mul_cexp_neg_mul_real hf
        (TauCeti.integrableOn_norm_mul_exp_neg_mul_of_norm_le (σ := -b / 2) hf (by linarith)
          hbound) c (by
          simp only [Complex.re_mul_ofReal]
          nlinarith [mul_nonneg hc.le (zero_le_one.trans hr)]) n,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine (TauCeti.norm_integral_Ioi_pow_mul_cexp_neg_mul_real_le hb hM hbound hc.le n
        (zero_le_one.trans hr)).trans ?_
      have hs : Real.sqrt r ≤ r := Real.sqrt_le_self_iff.mpr (Or.inr hr)
      apply mul_le_mul_of_nonneg_left ?_ hC
      apply Real.exp_le_exp.mpr
      nlinarith)

/-- Evaluation of the Schwartz extension of an exponentially decaying Laplace tail. -/
@[simp]
theorem ofLaplaceTail_apply_of_nonneg {f : ℝ → ℂ} {b M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hb : 0 < b) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ M * Real.exp (-b * t)) (c : ℂ) (hc : 0 < c.re)
    {r : ℝ} (hr : 0 ≤ r) :
    ofLaplaceTail hf hb hM hbound c hc r =
      ∫ (t : ℝ) in Ioi 1, f t * cexp (-(c * (r : ℂ)) * t) := by
  unfold ofLaplaceTail
  exact mkOfHalfLineSqrtExponentialDecay_apply_of_nonneg _ _ _ _ _ hr

/-! The evaluation rules apply under Schwartz-space operations once the parameter is known to be
nonnegative. -/

example {f : ℝ → ℂ} {a T M : ℝ} (ha : 0 < a) (hT : 0 < T) (hf : IntegrableOn f (Ioc 0 T))
    (hbound : ∀ t ∈ Ioc 0 T, ‖f t‖ ≤ M * Real.exp (-a / t)) (c : ℂ) (hc : 0 < c.re)
    {r : ℝ} (hr : 0 ≤ r) :
    ((2 : ℂ) • ofFiniteLaplace ha hT hf hbound c hc) r =
      2 * ∫ (t : ℝ) in Ioc 0 T, f t * cexp (-(c * (r : ℂ)) * t) := by
  simp [hr]

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ} {K b : ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ) (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ K) (hb : 0 < b) (hre : ∀ᵐ t ∂μ, (g t).re ≤ -b)
    {r : ℝ} (hr : 0 ≤ r) :
    (-ofExponentialIntegral hf hg hK hbound hb hre) r = -∫ t, f t * cexp ((r : ℂ) * g t) ∂μ := by
  simp [hr]

example {f : ℝ → ℂ} {b M : ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hb : 0 < b) (hM : 0 ≤ M) (hbound : ∀ t ∈ Ioi (1 : ℝ), ‖f t‖ ≤ M * Real.exp (-b * t))
    (c : ℂ) (hc : 0 < c.re) {r : ℝ} (hr : 0 ≤ r) :
    (ofLaplaceTail hf hb hM hbound c hc + ofLaplaceTail hf hb hM hbound c hc) r =
      2 * ∫ (t : ℝ) in Ioi 1, f t * cexp (-(c * (r : ℂ)) * t) := by
  simp [hr, two_mul]

end SchwartzMap
