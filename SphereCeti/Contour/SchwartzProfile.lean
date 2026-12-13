/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Bakhyt Momunov
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import SphereCeti.Analysis.Complex.UpperHalfPlane.Integral
public import SphereCeti.Contour.SixPiece

import SphereCeti.Analysis.Complex.UpperHalfPlane.Cone
import SphereCeti.Analysis.Distribution.SchwartzSpace.Laplace

/-!
# Schwartz profiles of six-piece contour components

Let `F : ℂ → ℂ` be holomorphic on the upper half-plane, with `‖F (t I)‖ ≤ M exp(-b t)` for all
`t ≥ 1` and some `b > 0`. Fix an inversion power `k : ℕ` and a ray coefficient `c : ℂ`. The
six-piece contour component with kernels `F(-1/(z+1)) (z+1)ᵏ` on the left legs,
`F(-1/(z-1)) (z-1)ᵏ` on the right legs, `-2 F(-1/z) zᵏ` on the central leg and `c F(z)` on the
vertical ray, at the parameter `r`, is the value at `r` of one Schwartz function on `ℝ`, for
every `r ≥ 0`. The `±1` eigencomponents of the E8 and Leech magic functions are of this form.

## Main definitions

* `SphereCeti.Contour.schwartzProfile`: the profile, from the uniform bound on the imaginary ray.
* `SphereCeti.Contour.schwartzProfileOfIsBigO`: the profile, from `F = O(exp(-b Im τ))` at `i∞`.

## Main statements

* `SphereCeti.Contour.curveIntegral_vertical_expKernel`,
  `SphereCeti.Contour.curveIntegral_horizontal_expKernel`,
  `SphereCeti.Contour.verticalRay_expKernel`: the integral of `g(z) exp(πirz)` along a vertical
  segment, along a horizontal segment and along the vertical ray, as an integral in one real
  variable.
* `SphereCeti.Contour.schwartzProfile_eq_contour`,
  `SphereCeti.Contour.schwartzProfileOfIsBigO_eq_contour`: at every `r ≥ 0` the profile is the
  contour component, including the ray coefficient `c` with its sign.

## Construction

Along the vertical segment over `a`, `exp(πirz)` is the phase `exp(πiar)` times `exp(-πrt)`.
After the shift by `a`, the two finite vertical legs and the central leg are
`i e^{-πir} L(r)`, `i e^{πir} L(r)` and `-2i L(r)` for the finite Laplace profile
`L(r) = ∫ t in (0, 1], F(-1/(tI)) (tI)ᵏ e^{-πrt}`, whose kernel has cusp decay
(`SchwartzMap.ofFiniteLaplace`). The two horizontal legs at height one have an exponential
coefficient of real part `-π` (`SchwartzMap.ofExponentialIntegral`), and the ray is `c i` times
the Laplace tail of `t ↦ F(it)` (`SchwartzMap.ofLaplaceTail`). The Schwartz extensions change no
value at a nonnegative argument.

## Provenance

The construction generalizes that of the E8 `-1` profile in `SphereCeti/E8/Minus/Schwartz.lean`
of `thefundamentaltheor3m/SphereCeti` at commit `0a76567aa6f7499dceaf632ce6bd07876e182290`, from
`ψ_S` to an arbitrary decaying kernel with explicit inversion power and ray coefficient. That
construction adapts the contour decomposition and cutoff strategy of
`SpherePacking/MagicFunction/b/Schwartz/Basic.lean` in
`thefundamentaltheor3m/Sphere-Packing-Lean` at commit
`01f23eccf963c50250c9e48dd103e8cc88c36f85` (Sidharth Hariharan, Apache-2.0).
-/

public section

open Complex MeasureTheory Set
open scoped Real SchwartzMap

namespace SphereCeti.Contour

/-! ### Contour pieces as integrals in one real variable -/

/-- Along the vertical segment `[a, a + i]`, the integral of `g(z) exp(πirz) dz` is
`i exp(πiar)` times the Laplace-type integral of `t ↦ g(a + ti)` over `(0, 1]`. -/
theorem curveIntegral_vertical_expKernel (g : ℂ → ℂ) (a r : ℝ) :
    (∫ᶜ z in Path.segment (a : ℂ) (a + I), scalarOneForm (expKernel g r) z) =
      I * cexp ((π * a * r : ℝ) * I) *
        ∫ t in Ioc (0 : ℝ) 1, g (a + t * I) * cexp (-((π : ℂ) * r) * t) := by
  rw [curveIntegral_segment_scalarOneForm, intervalIntegral.integral_of_le zero_le_one]
  simp only [expKernel_apply, add_sub_cancel_left]
  exact TauCeti.integral_vertical_mul_cexp_pi_mul_I g a r

/-- Along the horizontal segment `[a + i, b + i]`, the integral of `g(z) exp(πirz) dz` is an
integral over `(0, 1]` in the affine parameter `t ↦ a + t (b - a) + i`. -/
theorem curveIntegral_horizontal_expKernel (g : ℂ → ℂ) (a b r : ℝ) :
    (∫ᶜ z in Path.segment ((a : ℂ) + I) ((b : ℂ) + I), scalarOneForm (expKernel g r) z) =
      ∫ t in Ioc (0 : ℝ) 1, (g (a + t * (b - a) + I) * (b - a : ℝ)) *
        cexp ((r : ℂ) * ((π : ℂ) * I * (a + t * (b - a) + I))) := by
  rw [curveIntegral_segment_scalarOneForm, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have hz : (a : ℂ) + I + t * ((b + I) - (a + I)) = a + t * (b - a) + I := by ring
  have hd : (b + I : ℂ) - (a + I) = ((b - a : ℝ) : ℂ) := by push_cast; ring
  rw [expKernel_apply, hz, hd]
  ring_nf

/-- The integral of `g(z) exp(πirz)` along the vertical ray is `i` times the Laplace tail of
`t ↦ g(ti)` over `(1, ∞)`. -/
theorem verticalRay_expKernel (g : ℂ → ℂ) (r : ℝ) :
    verticalRay (expKernel g r) =
      I * ∫ t in Ioi (1 : ℝ), g (t * I) * cexp (-((π : ℂ) * r) * t) := by
  rw [verticalRay_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [expKernel_apply]
  congr 2
  ring_nf
  simp

/-! ### The Schwartz profile -/

variable {F : ℂ → ℂ} {b M : ℝ}

private noncomputable def cuspKernel (F : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  F (-1 / z) * z ^ k

private noncomputable def centralProfile (k : ℕ) (hb : 0 < b) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Ici (1 : ℝ), ‖F (t * I)‖ ≤ M * Real.exp (-b * t)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.ofFiniteLaplace hb one_pos
    (UpperHalfPlane.integrableOn_neg_one_div_mul_I_mul_pow_Ioc hb.le hM hF.continuousOn hbound k)
    (fun _ ↦ UpperHalfPlane.norm_neg_one_div_mul_I_mul_pow_le hM hbound k) (π : ℂ)
    (by simpa using Real.pi_pos)

private theorem centralProfile_apply (k : ℕ) (hb : 0 < b) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Ici (1 : ℝ), ‖F (t * I)‖ ≤ M * Real.exp (-b * t)) {r : ℝ} (hr : 0 ≤ r) :
    centralProfile k hb hM hF hbound r =
      ∫ t in Ioc (0 : ℝ) 1, cuspKernel F k (t * I) * cexp (-((π : ℂ) * r) * t) :=
  SchwartzMap.ofFiniteLaplace_apply_of_nonneg _ _ _ _ _ _ hr

private theorem continuousOn_shift (k : ℕ) (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (a : ℝ) : ContinuousOn (fun z : ℂ ↦ cuspKernel F k (z + a)) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.differentiableOn_neg_one_div_mul_pow hF k).continuousOn.comp (by fun_prop)
    fun z hz ↦ by simpa using hz

private noncomputable def horizontalPoint (a b t : ℝ) : ℂ := a + t * (b - a) + I

private noncomputable def horizontalCoeff (a b t : ℝ) : ℂ := (π : ℂ) * I * horizontalPoint a b t

private lemma horizontalPoint_im (a b t : ℝ) : (horizontalPoint a b t).im = 1 := by
  simp [horizontalPoint]

private lemma horizontalCoeff_re (a b t : ℝ) : (horizontalCoeff a b t).re = -π := by
  simp [horizontalCoeff, mul_re, mul_im, horizontalPoint_im]

private lemma continuous_horizontalPoint (a b : ℝ) : Continuous (horizontalPoint a b) := by
  unfold horizontalPoint
  fun_prop

private lemma continuous_horizontalCoeff (a b : ℝ) : Continuous (horizontalCoeff a b) :=
  continuous_const.mul (continuous_horizontalPoint a b)

private lemma exists_horizontal_bound (a b : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ‖horizontalCoeff a b t‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_horizontalCoeff a b).continuousOn
  exact ⟨max K 0, le_max_right _ _, fun t ht ↦
    (hK t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)⟩

private lemma integrable_horizontal {g : ℂ → ℂ}
    (hg : ContinuousOn g {z : ℂ | 0 < z.im}) (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ g (horizontalPoint a b t) * (b - a : ℝ)) (Ioc 0 1) :=
  ((hg.comp_continuous (continuous_horizontalPoint a b)
    fun t ↦ by simp [horizontalPoint_im]).mul continuous_const).integrableOn_Ioc

private noncomputable def horizontalProfile {g : ℂ → ℂ}
    (hg : ContinuousOn g {z : ℂ | 0 < z.im}) (a b : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.ofExponentialIntegral (integrable_horizontal hg a b)
    (continuous_horizontalCoeff a b).aestronglyMeasurable
    (Classical.choose_spec (exists_horizontal_bound a b)).1
    (ae_restrict_of_forall_mem measurableSet_Ioc
      (Classical.choose_spec (exists_horizontal_bound a b)).2)
    Real.pi_pos (.of_forall fun t ↦ (horizontalCoeff_re a b t).le)

private lemma horizontalProfile_apply {g : ℂ → ℂ}
    (hg : ContinuousOn g {z : ℂ | 0 < z.im}) (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    horizontalProfile hg a b r = ∫ t in Ioc (0 : ℝ) 1,
      (g (horizontalPoint a b t) * (b - a : ℝ)) * cexp ((r : ℂ) * horizontalCoeff a b t) :=
  SchwartzMap.ofExponentialIntegral_apply_of_nonneg _ _ _ _ _ _ hr

private noncomputable def rayProfile (hb : 0 < b) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Ici (1 : ℝ), ‖F (t * I)‖ ≤ M * Real.exp (-b * t)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.ofLaplaceTail
    ((hF.continuousOn.comp (by fun_prop) fun t ht ↦ by
      simpa using zero_lt_one.trans ht).aestronglyMeasurable measurableSet_Ioi)
    hb hM (fun t ht ↦ hbound t (le_of_lt ht)) (π : ℂ) (by simpa using Real.pi_pos)

private theorem rayProfile_apply (hb : 0 < b) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Ici (1 : ℝ), ‖F (t * I)‖ ≤ M * Real.exp (-b * t)) {r : ℝ} (hr : 0 ≤ r) :
    rayProfile hb hM hF hbound r = ∫ t in Ioi (1 : ℝ), F (t * I) * cexp (-((π : ℂ) * r) * t) :=
  SchwartzMap.ofLaplaceTail_apply_of_nonneg _ _ _ _ _ _ hr

private theorem vertical_cusp (F : ℂ → ℂ) (k : ℕ) (a r : ℝ) :
    (∫ᶜ z in Path.segment (a : ℂ) (a + I),
      scalarOneForm (expKernel (fun z ↦ cuspKernel F k (z - a)) r) z) =
      I * cexp ((π * a * r : ℝ) * I) *
        ∫ t in Ioc (0 : ℝ) 1, cuspKernel F k (t * I) * cexp (-((π : ℂ) * r) * t) := by
  simpa only [add_sub_cancel_left] using
    curveIntegral_vertical_expKernel (fun z ↦ cuspKernel F k (z - a)) a r

private theorem central_cusp (F : ℂ → ℂ) (k : ℕ) (r : ℝ) :
    centralLeg (expKernel (fun z ↦ -2 * cuspKernel F k z) r) =
      (-2 * I) * ∫ t in Ioc (0 : ℝ) 1, cuspKernel F k (t * I) * cexp (-((π : ℂ) * r) * t) := by
  rw [centralLeg_def, curveIntegral_segment_scalarOneForm,
    intervalIntegral.integral_of_le zero_le_one]
  simp only [expKernel_apply, sub_zero, zero_add]
  have h := TauCeti.integral_vertical_mul_cexp_pi_mul_I (fun z ↦ -2 * cuspKernel F k z) 0 r
    (μ := volume.restrict (Ioc 0 1))
  simp only [Complex.ofReal_zero, zero_add, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  ring

private theorem ray_cusp (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    verticalRay (expKernel (fun z ↦ c * F z) r) =
      (c * I) * ∫ t in Ioi (1 : ℝ), F (t * I) * cexp (-((π : ℂ) * r) * t) := by
  rw [verticalRay_expKernel, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- A Schwartz profile of the six-piece contour component with inversion power `k` and ray
coefficient `c`, from a uniform exponential bound on `F` along the imaginary ray. Its values at
nonnegative arguments are the contour component (`schwartzProfile_eq_contour`). -/
noncomputable def schwartzProfile (k : ℕ) (c : ℂ) (hb : 0 < b) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Ici (1 : ℝ), ‖F (t * I)‖ ≤ M * Real.exp (-b * t)) : 𝓢(ℝ, ℂ) :=
  (I : ℂ) • (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ cexp ((-π * r : ℝ) * I))
      (centralProfile k hb hM hF hbound) +
    SchwartzMap.smulLeftCLM ℂ (fun r : ℝ ↦ cexp ((π * r : ℝ) * I))
      (centralProfile k hb hM hF hbound) -
    (2 : ℂ) • centralProfile k hb hM hF hbound) +
    horizontalProfile (continuousOn_shift k hF 1) (-1) 0 +
    horizontalProfile (continuousOn_shift k hF (-1)) 1 0 +
    (c * I : ℂ) • rayProfile hb hM hF hbound

/-- At every `r ≥ 0` the Schwartz profile is the six-piece contour component with kernels
`F(-1/(z+1)) (z+1)ᵏ`, `F(-1/(z-1)) (z-1)ᵏ`, `-2 F(-1/z) zᵏ` and `c F(z)`. -/
@[simp]
theorem schwartzProfile_eq_contour (k : ℕ) (c : ℂ) (hb : 0 < b) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Ici (1 : ℝ), ‖F (t * I)‖ ≤ M * Real.exp (-b * t)) {r : ℝ} (hr : 0 ≤ r) :
    schwartzProfile k c hb hM hF hbound r =
      leftLegs (expKernel (fun z ↦ F (-1 / (z + 1)) * (z + 1) ^ k) r) +
      rightLegs (expKernel (fun z ↦ F (-1 / (z - 1)) * (z - 1) ^ k) r) +
      centralLeg (expKernel (fun z ↦ -2 * (F (-1 / z) * z ^ k)) r) +
      verticalRay (expKernel (fun z ↦ c * F z) r) := by
  have hphase (a : ℝ) : (fun r : ℝ ↦ cexp ((a * r : ℝ) * I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  have hL := vertical_cusp F k (-1) r
  have hR := vertical_cusp F k 1 r
  norm_num only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add, mul_neg_one] at hL
  simp only [Complex.ofReal_one, mul_one] at hR
  have hC := central_cusp F k r
  simp only [cuspKernel] at hL hR hC
  simp only [leftLegs_def, rightLegs_def]
  -- Parametrizing first removes the dependent path endpoints before normalizing the casts.
  simp only [curveIntegral_segment_scalarOneForm] at hL hR ⊢
  norm_num only [Complex.ofReal_neg, Complex.ofReal_one] at hL
  rw [hL, hR, hC, ray_cusp]
  have hl := curveIntegral_horizontal_expKernel (fun z ↦ cuspKernel F k (z + 1)) (-1) 0 r
  have hr' := curveIntegral_horizontal_expKernel (fun z ↦ cuspKernel F k (z - 1)) 1 0 r
  simp only [cuspKernel, curveIntegral_segment_scalarOneForm] at hl hr'
  norm_num only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_add] at hl hr'
  rw [hl, hr']
  simp only [schwartzProfile, add_apply, sub_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply (hphase (-π)),
    SchwartzMap.smulLeftCLM_apply_apply (hphase π), centralProfile_apply k hb hM hF hbound hr,
    rayProfile_apply hb hM hF hbound hr,
    horizontalProfile_apply (continuousOn_shift k hF 1) (-1) 0 hr,
    horizontalProfile_apply (continuousOn_shift k hF (-1)) 1 0 hr]
  simp only [horizontalPoint, horizontalCoeff, cuspKernel, sub_eq_add_neg]
  push_cast
  ring_nf

/-- A Schwartz profile of the six-piece contour component with inversion power `k` and ray
coefficient `c`, from `F = O(exp(-b Im τ))` at `i∞`. -/
noncomputable def schwartzProfileOfIsBigO {b : ℝ} (k : ℕ) (c : ℂ) (hb : 0 < b)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hO : (fun τ : UpperHalfPlane ↦ F τ) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-b * τ.im)) : 𝓢(ℝ, ℂ) :=
  let h := UpperHalfPlane.exists_norm_le_exp_mul_Ici hF.continuousOn hO
  schwartzProfile k c hb (Classical.choose_spec h).1 hF (Classical.choose_spec h).2

/-- At every `r ≥ 0` the profile constructed from the cusp bound is the six-piece contour
component with kernels `F(-1/(z+1)) (z+1)ᵏ`, `F(-1/(z-1)) (z-1)ᵏ`, `-2 F(-1/z) zᵏ` and
`c F(z)`. -/
@[simp]
theorem schwartzProfileOfIsBigO_eq_contour {b : ℝ} (k : ℕ) (c : ℂ) (hb : 0 < b)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hO : (fun τ : UpperHalfPlane ↦ F τ) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-b * τ.im)) {r : ℝ} (hr : 0 ≤ r) :
    schwartzProfileOfIsBigO k c hb hF hO r =
      leftLegs (expKernel (fun z ↦ F (-1 / (z + 1)) * (z + 1) ^ k) r) +
      rightLegs (expKernel (fun z ↦ F (-1 / (z - 1)) * (z - 1) ^ k) r) +
      centralLeg (expKernel (fun z ↦ -2 * (F (-1 / z) * z ^ k)) r) +
      verticalRay (expKernel (fun z ↦ c * F z) r) :=
  schwartzProfile_eq_contour _ _ _ _ _ _ hr

/-- Composed with a squared norm, the profile evaluates to the contour component by `simp`. -/
example {E : Type*} [SeminormedAddCommGroup E] {b : ℝ} (hb : 0 < b)
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hO : (fun τ : UpperHalfPlane ↦ F τ) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-b * τ.im)) (x : E) :
    schwartzProfileOfIsBigO 2 (-2) hb hF hO (‖x‖ ^ 2) =
      leftLegs (expKernel (fun z ↦ F (-1 / (z + 1)) * (z + 1) ^ 2) (‖x‖ ^ 2)) +
      rightLegs (expKernel (fun z ↦ F (-1 / (z - 1)) * (z - 1) ^ 2) (‖x‖ ^ 2)) +
      centralLeg (expKernel (fun z ↦ -2 * (F (-1 / z) * z ^ 2)) (‖x‖ ^ 2)) +
      verticalRay (expKernel (fun z ↦ -2 * F z) (‖x‖ ^ 2)) := by
  simp

end SphereCeti.Contour
