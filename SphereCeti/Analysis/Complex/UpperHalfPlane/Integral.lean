/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors, Bakhyt Momunov
-/

module

public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis

import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Integrability along the imaginary axis and along paths in the upper half-plane

Let `F : ℂ → ℂ` be continuous on the upper half-plane and `O(exp(-c Im τ))` at `i∞` for some
`c > 0`.  Then `t ↦ F (t I) t ^ s` is integrable on `(a, ∞)` for every `a > 0` and every real `s`,
and `t ↦ ‖F (i / t)‖ t ^ s` and `t ↦ ‖F (-1 / (t I)) (t I) ^ k‖ t ^ s` are integrable on `(0, 1]`
for every real `s` and every `k : ℕ`.  Without the decay hypothesis, `t ↦ ‖F (-1 / w t) (w t) ^ k‖`
is integrable on `(a, b]` for every `w : ℝ → ℂ` that is continuous on `[a, b]` with values there
in the upper half-plane.

A bound `F = O(exp(a Im τ))` at `i∞`, for `a` of either sign, is uniform on the closed imaginary
ray: `‖F (t I)‖ ≤ M exp(a t)` for all `t ≥ 1` and one constant `M`.  Through the inversion
`z ↦ -1 / z`, a bound `‖F (t I)‖ ≤ M exp(-b t)` on that ray becomes the cusp bound
`‖F (-1 / (t I)) (t I) ^ k‖ ≤ M exp(-b / t)` on `(0, 1]`, which makes the inverted function
integrable there.

The decay hypothesis also controls `F` along every vertical line and horizontal segment:
`t ↦ F (x + t I)` is integrable on `(a, ∞)` for every real `x` and every `a > 0`, and the integral
of `F` along `[a, b] + i y` tends to zero as `y → ∞`.

Exponential growth is enough for Laplace integrals with a fast enough exponential: if `F` is
continuous on the upper half-plane and `O(exp(a Im τ))` at `i∞`, for `a` of either sign, then
`t ↦ F (t I) exp(-π r t)` is integrable on `(b, ∞)` for every `b > 0` and every real `r` with
`a < π r`.

## Main statements

* `UpperHalfPlane.isBigO_mul_I_atTop_of_isBigO`: `F = O(exp(a Im τ))` at `i∞` restricts to
  `t ↦ F (t I) = O(exp(a t))` as `t → ∞`.
* `UpperHalfPlane.integrableOn_mul_I_mul_rpow_Ioi_of_isBigO`: for `0 < a` and `0 < c`,
  `t ↦ F (t I) t ^ s` is integrable on `(a, ∞)`.
* `UpperHalfPlane.integrableOn_mul_I_Ioi_of_isBigO`: for `0 < a` and `0 < c`,
  `t ↦ F (t I)` is integrable on `(a, ∞)`.
* `UpperHalfPlane.integrableOn_mul_I_mul_cexp_Ioi_of_isBigO`: if `F` is continuous on the upper
  half-plane and `O(exp(a Im τ))` at `i∞`, then for `0 < b` and `a < π r`,
  `t ↦ F (t I) exp(-π r t)` is integrable on `(b, ∞)`.
* `UpperHalfPlane.integrableOn_add_mul_I_Ioi_of_isBigO`: for `0 < a` and `0 < c`,
  `t ↦ F (x + t I)` is integrable on `(a, ∞)` for every real `x`.
* `UpperHalfPlane.tendsto_intervalIntegral_add_mul_I_of_isBigO`: for `0 < c`,
  `∫ x in a..b, F (x + y I) → 0` as `y → ∞`.
* `UpperHalfPlane.integrableOn_norm_inv_mul_I_mul_rpow_Ioc_of_isBigO`: for `0 < c`,
  `t ↦ ‖F (i / t)‖ t ^ s` is integrable on `(0, 1]`.
* `UpperHalfPlane.integrableOn_norm_neg_one_div_mul_I_mul_pow_mul_rpow_Ioc_of_isBigO`: for
  `0 < c`, `t ↦ ‖F (-1 / (t I)) (t I) ^ k‖ t ^ s` is integrable on `(0, 1]`.
* `UpperHalfPlane.integrableOn_norm_neg_one_div_mul_pow_comp_Ioc`: for `w` continuous on `[a, b]`
  with values there in the upper half-plane, `t ↦ ‖F (-1 / w t) (w t) ^ k‖` is integrable on
  `(a, b]`.
* `UpperHalfPlane.exists_norm_le_exp_mul_Ici`: if `F` is continuous on the upper half-plane and
  `O(exp(a Im τ))` at `i∞`, then `‖F (t I)‖ ≤ M exp(a t)` for all `t ≥ 1`.
* `UpperHalfPlane.norm_neg_one_div_mul_I_mul_pow_le`,
  `UpperHalfPlane.integrableOn_neg_one_div_mul_I_mul_pow_Ioc`: from a uniform bound on the
  imaginary ray, the cusp bound and the integrability of `t ↦ F (-1 / (t I)) (t I) ^ k` on
  `(0, 1]`.

## Provenance

`exists_norm_le_exp_mul_Ici`, `norm_neg_one_div_mul_I_mul_pow_le` and
`integrableOn_neg_one_div_mul_I_mul_pow_Ioc` generalize, from the E8 function `ψ_S` and the rate
`π` to an arbitrary `F` and rate, the proofs of `SphereCeti.E8.exists_psiS_exponential_bound` and
`SphereCeti.E8.psiI_cusp_bound` in `SphereCeti/E8/MinusKernel/Decay.lean` and of
`SphereCeti.E8.integrableOn_psiIExt_mul_I_Ioc` in `SphereCeti/E8/MinusKernel/Regularity.lean`, in
`thefundamentaltheor3m/SphereCeti` at commit `a62f70f8802d521af32b7fc020a7227ded51dc99` (Bakhyt
Momunov, Apache-2.0); the inversion power `2` becomes an arbitrary `k`.  Those bounds were written
for the Schwartz construction in `SphereCeti/E8/Minus/Schwartz.lean`, whose contour decomposition
is adapted from `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
`01f23eccf963c50250c9e48dd103e8cc88c36f85`, file `SpherePacking/MagicFunction/b/Schwartz/Basic.lean`
(Sidharth Hariharan, Apache-2.0).  At that commit the same roles are played by
`exists_bound_norm_ψS_resToImagAxis_exp_Ici_one` in `SpherePacking/MagicFunction/b/PsiBounds.lean`
and by `exists_bound_norm_ψI'_z₅'` in the Schwartz file.

`integrableOn_add_mul_I_Ioi_of_isBigO` and `tendsto_intervalIntegral_add_mul_I_of_isBigO` are
adapted from `integrableOn_shift_mul_I_of_exp_decay` and `tendsto_horizontal_integral_of_exp_decay`
in `SphereCeti/Contour/ExponentialDecay.lean` of `thefundamentaltheor3m/SphereCeti` at commit
`a4cc3dc55679da5db7085b3ad487bfb037f9bcc8` (pull request #257, Bakhyt Momunov, Apache-2.0),
written for the Laplace representation of the E8 minus component; the vertical rays there start
at height one.  `integrableOn_mul_I_mul_cexp_Ioi_of_isBigO` generalizes `integrable_tail` in
`SphereCeti/E8/MinusLaplace.lean` at the same commit from holomorphic kernels of growth rate `2π`
to continuous kernels of any rate, and from the ray `(1, ∞)` to `(b, ∞)`.
-/

public section

open Complex Filter Asymptotics MeasureTheory

namespace UpperHalfPlane

/-- If `F : ℂ → ℂ` is `O(exp(a Im τ))` at `i∞`, then `t ↦ F (t I)` is `O(exp(a t))` as `t → ∞`.
This is `Asymptotics.IsBigO.resToImagAxis` for a function on `ℂ`, read off the positive axis. -/
theorem isBigO_mul_I_atTop_of_isBigO {F : ℂ → ℂ} {a : ℝ}
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (a * τ.im)) :
    (fun t : ℝ ↦ F (t * Complex.I)) =O[atTop] fun t ↦ Real.exp (a * t) := by
  refine hO.resToImagAxis.congr' ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with t ht
  · rw [resToImagAxis_of_pos _ ht, coe_mk, mul_comm]
  · simp [ofComplex_apply_of_im_pos, ht]

/-- A function `F : ℂ → ℂ` that is continuous on the upper half-plane and is `O(exp(-c Im τ))`
at `i∞`, with `0 < c`, has `t ↦ F (t I) t ^ s` integrable on `(a, ∞)` for every `0 < a` and every
real `s`. -/
theorem integrableOn_mul_I_mul_rpow_Ioi_of_isBigO {F : ℂ → ℂ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ F (t * Complex.I) * (t ^ s : ℝ)) (Set.Ioi a) := by
  have him (t : ℝ) : ((t : ℂ) * Complex.I).im = t := by simp
  -- `t ^ s = o(exp(c t / 2))`, so the weighted function is `O(exp(-c t / 2))`.
  have hO'' : (fun t : ℝ ↦ F (t * Complex.I) * (t ^ s : ℝ)) =O[atTop]
      fun t ↦ Real.exp (-(c / 2) * t) :=
    ((isBigO_mul_I_atTop_of_isBigO hO).mul (Complex.isBigO_ofReal_left.mpr
      (isLittleO_rpow_exp_pos_mul_atTop s (half_pos hc)).isBigO)).congr_right fun t ↦ by
        rw [← Real.exp_add]
        ring_nf
  have hcont : ContinuousOn (fun t : ℝ ↦ F (t * Complex.I) * (t ^ s : ℝ)) (Set.Ici a) := by
    refine .mul (hF.comp (by fun_prop) fun t (ht : a ≤ t) ↦ ?_)
      (continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const fun t (ht : a ≤ t) ↦ ?_))
    · simpa [Set.mem_ofPred_eq, him] using ha.trans_le ht
    · exact Or.inl (ha.trans_le ht).ne'
  exact (hcont.locallyIntegrableOn measurableSet_Ici |>.integrableOn_of_isBigO_atTop hO''
    ⟨Set.Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 (half_pos hc)⟩).mono_set
    Set.Ioi_subset_Ici_self

/-- A function `F : ℂ → ℂ` that is continuous on the upper half-plane and is `O(exp(-c Im τ))`
at `i∞`, with `0 < c`, is integrable along the imaginary axis on `(a, ∞)` for every `0 < a`. -/
theorem integrableOn_mul_I_Ioi_of_isBigO {F : ℂ → ℂ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) :
    IntegrableOn (fun t : ℝ ↦ F (t * Complex.I)) (Set.Ioi a) := by
  simpa using integrableOn_mul_I_mul_rpow_Ioi_of_isBigO ha hc hF hO 0

/-- If `F : ℂ → ℂ` is continuous on the upper half-plane and `O(exp(a Im τ))` at `i∞`, then for
`a < π r` the Laplace-type integrand `t ↦ F (t I) exp(-π r t)` is integrable on `(b, ∞)` for every
`0 < b`. -/
theorem integrableOn_mul_I_mul_cexp_Ioi_of_isBigO {F : ℂ → ℂ} {a b r : ℝ} (hb : 0 < b)
    (har : a < Real.pi * r) (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (a * τ.im)) :
    IntegrableOn (fun t : ℝ ↦ F (t * Complex.I) * cexp (-((Real.pi : ℂ) * r) * t))
      (Set.Ioi b) := by
  -- The factor `exp(π i r z)` has modulus `exp(-π r Im z)`, so it turns the growth of `F` into
  -- decay at the rate `π r - a`.
  have he : (fun τ : ℍ ↦ cexp (Real.pi * Complex.I * r * τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(Real.pi * r) * τ.im) :=
    isBigO_of_le _ fun τ ↦ by simp [Complex.norm_exp, mul_re, mul_im]
  have hG : (fun τ : ℍ ↦ F τ * cexp (Real.pi * Complex.I * r * τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(Real.pi * r - a) * τ.im) :=
    (hO.mul he).congr_right fun τ ↦ by
      rw [← Real.exp_add]
      ring_nf
  refine (integrableOn_mul_I_Ioi_of_isBigO (F := fun z ↦ F z * cexp (Real.pi * Complex.I * r * z))
    hb (sub_pos.mpr har) (hF.mul (by fun_prop)) hG).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  -- On the imaginary axis, `exp(π i r (t I)) = exp(-π r t)`.
  have hI : (Real.pi : ℂ) * Complex.I * r * (t * Complex.I) = -((Real.pi : ℂ) * r) * t := by
    linear_combination (Real.pi * r * t : ℂ) * Complex.I_mul_I
  simp only [hI]

/-- A function `F : ℂ → ℂ` that is continuous on the upper half-plane and is `O(exp(-c Im τ))`
at `i∞`, with `0 < c`, is integrable along the vertical line `t ↦ x + t I` on `(a, ∞)` for every
real `x` and every `0 < a`. -/
theorem integrableOn_add_mul_I_Ioi_of_isBigO {F : ℂ → ℂ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ F (x + t * Complex.I)) (Set.Ioi a) := by
  -- The translate `z ↦ F (x + z)` satisfies the same hypotheses: translation by a real number
  -- preserves the imaginary part, hence the filter `atImInfty`.
  have ht : Tendsto (fun τ : ℍ ↦ x +ᵥ τ) atImInfty atImInfty := by
    simpa [atImInfty, tendsto_comap_iff, Function.comp_def] using
      (tendsto_comap : Tendsto im atImInfty atTop)
  refine integrableOn_mul_I_Ioi_of_isBigO (F := fun z ↦ F (x + z)) ha hc
    (hF.comp (by fun_prop) fun z (hz : 0 < z.im) ↦ by simpa using hz) ?_
  simpa only [Function.comp_def, coe_vadd, vadd_im] using hO.comp_tendsto ht

/-- If `F : ℂ → ℂ` is `O(exp(-c Im τ))` at `i∞`, with `0 < c`, then the integral of `F` along the
horizontal segment `[a, b] + i y` tends to zero as `y → ∞`. -/
theorem tendsto_intervalIntegral_add_mul_I_of_isBigO {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (a b : ℝ) :
    Tendsto (fun y : ℝ ↦ ∫ x in a..b, F (x + y * Complex.I)) atTop (nhds 0) := by
  obtain ⟨C, -, hbound⟩ := hO.exists_nonneg
  obtain ⟨N, hN⟩ := (atImInfty_mem _).mp hbound.bound
  -- Above height `max N 1` the integrand is bounded by `C exp(-c y)` on a segment of length
  -- `|b - a|`.
  have hlim : Tendsto (fun y : ℝ ↦ C * Real.exp (-c * y) * |b - a|) atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul, Function.comp_apply, id_eq] using
      ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C).mul_const |b - a|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (max N 1)] with y hy
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
  have hpos : 0 < ((x : ℂ) + y * Complex.I).im := by
    simpa using zero_lt_one.trans_le ((le_max_right N 1).trans hy)
  simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using
    hN ⟨x + y * Complex.I, hpos⟩ (by simpa using (le_max_left N 1).trans hy)

/-- A function `F : ℂ → ℂ` that is continuous on the upper half-plane and is `O(exp(-c Im τ))`
at `i∞`, with `0 < c`, has `t ↦ ‖F (i / t)‖ t ^ s` integrable on `(0, 1]` for every real `s`. -/
theorem integrableOn_norm_inv_mul_I_mul_rpow_Ioc_of_isBigO {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖F ((t⁻¹ : ℝ) * Complex.I)‖ * t ^ s) (Set.Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have himage : (fun u : ℝ ↦ u⁻¹) '' Set.Ioi 1 = Set.Ioo 0 1 := by
    rw [Set.image_inv_eq_inv, Set.inv_Ioi₀ one_pos, inv_one]
  have hderiv : ∀ u ∈ Set.Ioi (1 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(u ^ 2)⁻¹) (Set.Ioi 1) u :=
    fun u hu ↦ (hasDerivAt_inv (one_pos.trans hu).ne').hasDerivWithinAt
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
    inv_injective.injOn]
  refine IntegrableOn.congr_fun (integrableOn_mul_I_mul_rpow_Ioi_of_isBigO one_pos hc hF hO
    (-s - 2)).norm (fun u (hu : 1 < u) ↦ ?_) measurableSet_Ioi
  have hu0 : 0 < u := one_pos.trans hu
  simp [abs_of_pos (Real.rpow_pos_of_pos hu0 _), Real.inv_rpow hu0.le, Real.rpow_sub hu0,
    Real.rpow_neg hu0.le]
  ring

/-- A function `F : ℂ → ℂ` that is continuous on the upper half-plane and is `O(exp(-c Im τ))`
at `i∞`, with `0 < c`, has `t ↦ ‖F (-1 / (t I)) (t I) ^ k‖ t ^ s` integrable on `(0, 1]` for every
`k : ℕ` and every real `s`. -/
theorem integrableOn_norm_neg_one_div_mul_I_mul_pow_mul_rpow_Ioc_of_isBigO {F : ℂ → ℂ} {c : ℝ}
    (hc : 0 < c) (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (k : ℕ) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖F (-1 / (t * Complex.I)) * (t * Complex.I) ^ k‖ * t ^ s)
      (Set.Ioc 0 1) := by
  refine (integrableOn_norm_inv_mul_I_mul_rpow_Ioc_of_isBigO hc hF hO (k + s)).congr_fun
    (fun t (ht : t ∈ Set.Ioc 0 1) ↦ ?_) measurableSet_Ioc
  have h : -1 / ((t : ℂ) * Complex.I) = ((t⁻¹ : ℝ) : ℂ) * Complex.I := by
    field_simp
    simp
  simp [h, Real.rpow_add ht.1, abs_of_pos ht.1, mul_assoc]

/-- If `F : ℂ → ℂ` is continuous on the upper half-plane and `w : ℝ → ℂ` is continuous on `[a, b]`
with values there in the upper half-plane, then `t ↦ ‖F (-1 / w t) (w t) ^ k‖` is integrable on
`(a, b]` for every `k : ℕ`. -/
theorem integrableOn_norm_neg_one_div_mul_pow_comp_Ioc {F : ℂ → ℂ}
    (hF : ContinuousOn F {z : ℂ | 0 < z.im}) (k : ℕ) {w : ℝ → ℂ} {a b : ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (him : ∀ t ∈ Set.Icc a b, 0 < (w t).im) :
    IntegrableOn (fun t : ℝ ↦ ‖F (-1 / w t) * w t ^ k‖) (Set.Ioc a b) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ F (-1 / w t) * w t ^ k) (Set.Icc a b) :=
    (hF.comp (continuousOn_const.div hw fun t ht h ↦ by simpa [h] using him t ht)
      fun t ht ↦ TauCeti.im_neg_one_div_pos (him t ht)).mul (hw.pow k)
  exact hcont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- A function `F : ℂ → ℂ` that is continuous on the upper half-plane and is `O(exp(a Im τ))` at
`i∞` satisfies `‖F (t I)‖ ≤ M exp(a t)` for all `t ≥ 1`, with one constant `M ≥ 0`.  The rate `a`
may have either sign. -/
theorem exists_norm_le_exp_mul_Ici {F : ℂ → ℂ} {a : ℝ} (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (a * τ.im)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ici (1 : ℝ), ‖F (t * Complex.I)‖ ≤ M * Real.exp (a * t) := by
  -- Remove the exponential rate: `‖F (t I)‖ exp(-a t)` is bounded at `∞` and continuous, hence
  -- bounded on all of `[1, ∞)`.
  have hW : (fun t : ℝ ↦ ‖F (t * Complex.I)‖ * Real.exp (-a * t)) =O[atTop] fun _ ↦ (1 : ℝ) :=
    ((isBigO_mul_I_atTop_of_isBigO hO).norm_left.mul
      (isBigO_refl (fun t : ℝ ↦ Real.exp (-a * t)) atTop)).congr_right
      fun t ↦ by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hcont (b : ℝ) :
      ∃ B, ∀ t ∈ Set.Icc 1 b, ‖‖F (t * Complex.I)‖ * Real.exp (-a * t)‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn <|
      (hF.comp (by fun_prop) fun t ht ↦ by simpa using zero_lt_one.trans_le ht.1).norm.mul
        (by fun_prop)
  obtain ⟨M, hM, hMW⟩ :=
    (hW.isBigO_principal_Ici one_pos (fun _ _ ↦ by simp) hcont).exists_nonneg
  refine ⟨M, hM, fun t ht ↦ ?_⟩
  have h := isBigOWith_principal.mp hMW t ht
  rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)] at h
  calc
    ‖F (t * Complex.I)‖ = ‖F (t * Complex.I)‖ * Real.exp (-a * t) * Real.exp (a * t) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ M * Real.exp (a * t) := by gcongr

/-- If `‖F (t I)‖ ≤ M exp(-b t)` for all `t ≥ 1`, then `‖F (-1 / (t I)) (t I) ^ k‖ ≤ M exp(-b / t)`
for all `t ∈ (0, 1]`, since `-1 / (t I) = t⁻¹ I`. -/
theorem norm_neg_one_div_mul_I_mul_pow_le {F : ℂ → ℂ} {b M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Ici (1 : ℝ), ‖F (t * Complex.I)‖ ≤ M * Real.exp (-b * t)) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    ‖F (-1 / (t * Complex.I)) * (t * Complex.I) ^ k‖ ≤ M * Real.exp (-b / t) := by
  have hinv : -1 / ((t : ℂ) * Complex.I) = ((t⁻¹ : ℝ) : ℂ) * Complex.I := by
    field_simp
    simp
  rw [hinv, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
    Complex.norm_I, mul_one]
  calc
    ‖F ((t⁻¹ : ℝ) * Complex.I)‖ * t ^ k ≤ (M * Real.exp (-b * t⁻¹)) * 1 :=
      mul_le_mul (hbound _ ((one_le_inv₀ ht.1).mpr ht.2)) (pow_le_one₀ ht.1.le ht.2)
        (pow_nonneg ht.1.le k) (mul_nonneg hM (Real.exp_nonneg _))
    _ = M * Real.exp (-b / t) := by rw [mul_one, div_eq_mul_inv]

/-- If `F : ℂ → ℂ` is continuous on the upper half-plane and `‖F (t I)‖ ≤ M exp(-b t)` for all
`t ≥ 1`, with `0 ≤ b`, then `t ↦ F (-1 / (t I)) (t I) ^ k` is integrable on `(0, 1]`. -/
theorem integrableOn_neg_one_div_mul_I_mul_pow_Ioc {F : ℂ → ℂ} {b M : ℝ} (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hbound : ∀ t ∈ Set.Ici (1 : ℝ), ‖F (t * Complex.I)‖ ≤ M * Real.exp (-b * t)) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ F (-1 / (t * Complex.I)) * (t * Complex.I) ^ k) (Set.Ioc 0 1) := by
  have him {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < ((t : ℂ) * Complex.I).im := by
    simpa using ht.1
  have hcont : ContinuousOn (fun t : ℝ ↦ F (-1 / (t * Complex.I)) * (t * Complex.I) ^ k)
      (Set.Ioc 0 1) :=
    (hF.comp (continuousOn_const.div (by fun_prop) fun t ht h ↦ by simpa [h] using him ht)
      fun t ht ↦ TauCeti.im_neg_one_div_pos (him ht)).mul (by fun_prop)
  refine (integrableOn_const measure_Ioc_lt_top.ne (C := M)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (norm_neg_one_div_mul_I_mul_pow_le hM hbound k ht).trans ?_
  have he : Real.exp (-b / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ht.1.le)
  exact (mul_le_mul_of_nonneg_left he hM).trans_eq (mul_one _)

end UpperHalfPlane
