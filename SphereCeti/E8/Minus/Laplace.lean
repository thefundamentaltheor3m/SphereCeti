/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.E8.Minus.Schwartz

import SphereCeti.Analysis.Complex.Laplace.Transform
import SphereCeti.Contour.Components
import SphereCeti.Contour.ExponentialDecay
import SphereCeti.E8.MinusKernel.Growth
import SphereCeti.E8.MinusKernel.Holomorphic
import SphereCeti.E8.MinusKernel.Regularity

/-!
# The Laplace representation of the E8 minus component

Above squared radius two, the E8 `-1` Schwartz profile is a sine-squared factor times a convergent
Laplace integral of `ψ_I` along the positive imaginary axis: for `r > 2`,

`magicMinusProfile r = -4 i sin²(π r / 2) ∫_{(0, ∞)} ψ_I(i t) exp(-π r t) dt`.

Hence the profile vanishes at every squared shell radius `2n` with `n ≥ 2`.

## Main statements

* `SphereCeti.E8.magicMinusProfile_eq_integralPieces`: for `r ≥ 0`, the profile as the finite
  Laplace integral of `ψ_I` over `(0, 1]` with a phase factor, the two horizontal legs of `ψ_T` at
  height one, and the Laplace tail of `ψ_S`.
* `SphereCeti.E8.integrableOn_psiIExt_mul_exp_Ioi`: for `r > 2`, the Laplace integral of `ψ_I`
  converges absolutely.
* `SphereCeti.E8.magicMinusProfile_eq_laplace`: the Laplace representation for `r > 2`.
* `SphereCeti.E8.magicMinusProfile_two_mul_nat_eq_zero`: the zeros at `r = 2n`, `n ≥ 2`.

## Proof

The contour formula `SphereCeti.E8.magicMinusProfile_eq_contour` is split into its pieces with the
segment parametrizations of `SphereCeti.Contour`.  Since `ψ_I` and `ψ_T` are `O(exp(2π Im τ))`
(`SphereCeti.E8.isBigO_psiIExt`, `SphereCeti.E8.isBigO_psiTExt`), for `r > 2` the kernel
`ψ_T(z) exp(π i r z)` decays at `i∞`, and the two horizontal legs move to vertical rays
(`SphereCeti.Contour.horizontal_add_vertical_eq_vertical_of_exp_decay`).  After the translations
`ψ_T(z ∓ 1) = ψ_I(z)`, these rays are phases times the Laplace tail of `ψ_I` and of `ψ_T` on the
imaginary axis, and `ψ_I = ψ_T + ψ_S` combines them with the vertical ray of `-2 ψ_S`.

## References

* M. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017),
  991–1015, Section 4, equation (53), with the contour convention of equation (52).  The ray
  coefficient of the minus component is `-2`, as in `SphereCeti.E8.magicMinusProfile_eq_contour`.
-/

public section

open Complex Filter MeasureTheory Set Asymptotics Topology
open UpperHalfPlane hiding I
open scoped Real

namespace SphereCeti.E8

/-- The translation `ψ_T(z - 1) = ψ_I(z)`, in the form met on the legs over `-1`. -/
private theorem psiTExt_neg_one_add (z : ℂ) : psiTExt (-1 + z) = psiIExt z := by
  rw [psiTExt_eq_psiIExt_add_one, neg_add_cancel_comm]

/-- The translation `ψ_T(z + 1) = ψ_I(z)`, in the form met on the legs over `1`. -/
private theorem psiTExt_one_add (z : ℂ) : psiTExt (1 + z) = psiIExt z := by
  rw [psiTExt_eq_psiIExt_sub_one, add_sub_cancel_left]

/-- For `r ≥ 0`, the E8 minus profile split into its pieces: the three finite vertical legs give
the phase factor `i (exp(-π i r) + exp(π i r) - 2)` times the finite Laplace integral of `ψ_I`
over `(0, 1]`, the two horizontal legs at height one are interval integrals of
`ψ_T(z) exp(π i r z)`, and the vertical ray of `-2 ψ_S` is `-2 i` times the Laplace tail of
`ψ_S`. -/
theorem magicMinusProfile_eq_integralPieces {r : ℝ} (hr : 0 ≤ r) :
    magicMinusProfile r =
      I * (cexp ((-π * r : ℝ) * I) + cexp ((π * r : ℝ) * I) - 2) *
        (∫ t in Ioc (0 : ℝ) 1, psiIExt (t * I) * cexp (-((π : ℂ) * r) * t)) +
      (∫ x in (-1 : ℝ)..0, psiTExt (x + I) * cexp (π * I * r * (x + I))) +
      (∫ x in (1 : ℝ)..0, psiTExt (x + I) * cexp (π * I * r * (x + I))) -
      (2 * I) * ∫ t in Ioi (1 : ℝ), psiSExt (t * I) * cexp (-((π : ℂ) * r) * t) := by
  rw [magicMinusProfile_eq_contour hr, Contour.leftLegs_def, Contour.rightLegs_def,
    Contour.centralLeg_def, Contour.verticalRay_expKernel_eq]
  have hvL := Contour.curveIntegral_vertical_expKernel minusKernelLeft (-1) r
  have hvR := Contour.curveIntegral_vertical_expKernel minusKernelRight 1 r
  have hvC := Contour.curveIntegral_vertical_expKernel minusKernelCentral 0 r
  have hhL := Contour.curveIntegral_horizontal_eq_interval
    (Contour.expKernel minusKernelLeft r) (-1) 0 I
  have hhR := Contour.curveIntegral_horizontal_eq_interval
    (Contour.expKernel minusKernelRight r) 1 0 I
  -- Parametrizing first removes the dependent path endpoints before normalizing the casts.
  simp only [Contour.curveIntegral_segment_scalarOneForm] at hvL hvR hvC hhL hhR ⊢
  simp only [ofReal_neg, ofReal_one, ofReal_zero, zero_add, sub_zero, mul_neg_one, mul_one,
    mul_zero, zero_mul, exp_zero] at hvL hvR hvC hhL hhR ⊢
  rw [hvL, hvR, hvC, hhL, hhR]
  -- On the imaginary axis, `exp(π i r (t I)) = exp(-π r t)`.
  have hray (t : ℝ) : cexp (π * I * r * (t * I)) = cexp (-((π : ℂ) * r) * t) := by
    congr 1
    linear_combination (π * r * t : ℂ) * I_mul_I
  simp only [minusKernelLeft_def, minusKernelRight_def, minusKernelCentral_def, minusKernelRay_def,
    Contour.expKernel_apply, psiTExt_neg_one_add, psiTExt_one_add, hray]
  simp only [mul_assoc, integral_const_mul]
  ring

/-- The finite Laplace piece of `ψ_I` over `(0, 1]` is integrable for every `r`. -/
private theorem integrableOn_psiIExt_mul_cexp_Ioc (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ psiIExt (t * I) * cexp (-((π : ℂ) * r) * t)) (Ioc 0 1) :=
  integrableOn_psiIExt_mul_I_Ioc.mul_continuousOn_of_subset (K := Icc 0 1) (by fun_prop)
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self

/-- Above squared radius two, the E8 minus Laplace integral is absolutely convergent. -/
theorem integrableOn_psiIExt_mul_exp_Ioi {r : ℝ} (hr : 2 < r) :
    IntegrableOn (fun t : ℝ ↦ psiIExt (t * I) * cexp (-((π : ℂ) * r) * t)) (Ioi 0) := by
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using
    (integrableOn_psiIExt_mul_cexp_Ioc r).union
      (UpperHalfPlane.integrableOn_mul_I_mul_cexp_Ioi_of_isBigO one_pos (by nlinarith [Real.pi_pos])
        continuousOn_psiIExt isBigO_psiIExt)

/-- For `r > 2`, the horizontal leg of `ψ_T(z) exp(π i r z)` from `a + i` to `b + i` deforms into
the vertical rays above `a` and `b`. -/
private theorem horizontal_psiT {r : ℝ} (hr : 2 < r) (a b : ℝ) :
    (∫ x in a..b, psiTExt (x + I) * cexp (π * I * r * (x + I))) +
      I * ∫ t in Ioi (1 : ℝ), psiTExt (b + t * I) * cexp (π * I * r * (b + t * I)) =
      I * ∫ t in Ioi (1 : ℝ), psiTExt (a + t * I) * cexp (π * I * r * (a + t * I)) := by
  have hf : DifferentiableOn ℂ (Contour.expKernel psiTExt r) {z : ℂ | 0 < z.im} := by
    rw [funext (Contour.expKernel_apply psiTExt r)]
    exact differentiableOn_psiTExt.mul (by fun_prop)
  have hO : (fun τ : ℍ ↦ Contour.expKernel psiTExt r τ) =O[atImInfty]
      fun τ ↦ Real.exp (-(π * r - 2 * π) * τ.im) :=
    (Contour.isBigO_expKernel_of_growth r isBigO_psiTExt).congr_right fun τ ↦ by congr 1; ring
  have h := Contour.horizontal_add_vertical_eq_vertical_of_exp_decay
    (sub_pos.mpr (by nlinarith [Real.pi_pos] : 2 * π < π * r)) one_pos hf hO a b
  simpa only [Contour.expKernel_apply, ofReal_one, one_mul] using h

/-- For squared radius `r > 2`, the E8 minus Schwartz profile is its sine-squared
factor times the convergent Laplace integral of `ψ_I`. -/
theorem magicMinusProfile_eq_laplace {r : ℝ} (hr : 2 < r) :
    magicMinusProfile r = (-4 * I : ℂ) * (Real.sin (π * r / 2) ^ 2 : ℝ) *
      ∫ t in Ioi (0 : ℝ), psiIExt (t * I) * cexp (-((π : ℂ) * r) * t) := by
  have hr2 : 2 * π < π * r := by nlinarith [Real.pi_pos]
  have hI := UpperHalfPlane.integrableOn_mul_I_mul_cexp_Ioi_of_isBigO one_pos hr2
    continuousOn_psiIExt isBigO_psiIExt
  have hT := UpperHalfPlane.integrableOn_mul_I_mul_cexp_Ioi_of_isBigO one_pos hr2
    continuousOn_psiTExt isBigO_psiTExt
  -- On the imaginary axis `ψ_S = ψ_I - ψ_T`, so the tail of `ψ_S` is a difference of two tails.
  have hS : (∫ t in Ioi (1 : ℝ), psiSExt (t * I) * cexp (-((π : ℂ) * r) * t)) =
      (∫ t in Ioi (1 : ℝ), psiIExt (t * I) * cexp (-((π : ℂ) * r) * t)) -
      ∫ t in Ioi (1 : ℝ), psiTExt (t * I) * cexp (-((π : ℂ) * r) * t) := by
    rw [← integral_sub hI hT]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have hz : 0 < ((t : ℂ) * I).im := by simpa using zero_lt_one.trans ht
    simp only [psiIExt_of_im_pos hz, psiTExt_of_im_pos hz, psiSExt_of_im_pos hz,
      psiI_eq_psiT_add_psiS, Pi.add_apply]
    ring
  -- Along the vertical ray over `a`, `exp(π i r z)` is the phase `exp(π i a r)` times
  -- `exp(-π r t)`.
  have hv (F : ℂ → ℂ) (a : ℝ) :
      (∫ t in Ioi (1 : ℝ), F (a + t * I) * cexp (π * I * r * (a + t * I))) =
        cexp ((π * a * r : ℝ) * I) *
          ∫ t in Ioi (1 : ℝ), F (a + t * I) * cexp (-((π : ℂ) * r) * t) := by
    have h := TauCeti.integral_vertical_mul_cexp_pi_mul_I F a r (μ := volume.restrict (Ioi 1))
    rw [integral_mul_const] at h
    exact mul_right_cancel₀ I_ne_zero (h.trans (by ring))
  have hl := horizontal_psiT hr (-1) 0
  have hp := horizontal_psiT hr 1 0
  rw [hv psiTExt (-1), hv psiTExt 0] at hl
  rw [hv psiTExt 1, hv psiTExt 0] at hp
  simp only [ofReal_neg, ofReal_one, ofReal_zero, zero_add, mul_neg_one, mul_one, mul_zero,
    zero_mul, exp_zero, one_mul, psiTExt_neg_one_add, psiTExt_one_add] at hl hp
  have hsum :
      (∫ t in Ioc (0 : ℝ) 1, psiIExt (t * I) * cexp (-((π : ℂ) * r) * t)) +
        (∫ t in Ioi (1 : ℝ), psiIExt (t * I) * cexp (-((π : ℂ) * r) * t)) =
        ∫ t in Ioi (0 : ℝ), psiIExt (t * I) * cexp (-((π : ℂ) * r) * t) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_psiIExt_mul_cexp_Ioc r) hI, Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hphase : I * (cexp ((-π * r : ℝ) * I) + cexp ((π * r : ℝ) * I) - 2) =
      (-4 * I : ℂ) * (Real.sin (π * r / 2) ^ 2 : ℝ) := by
    have hc : Real.cos (π * r) = 1 - 2 * Real.sin (π * r / 2) ^ 2 := by
      convert Real.cos_two_mul_eq_one_sub (π * r / 2) using 2
      ring
    simp only [neg_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hc]
    push_cast
    ring
  rw [magicMinusProfile_eq_integralPieces (by linarith), hS, ← hsum, ← hphase]
  linear_combination hl + hp

/-- The E8 minus profile vanishes at every squared shell radius `2n` with `n ≥ 2`. -/
theorem magicMinusProfile_two_mul_nat_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    magicMinusProfile (2 * (n : ℝ)) = 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [magicMinusProfile_eq_laplace (by linarith : (2 : ℝ) < 2 * n)]
  have harg : π * (2 * (n : ℝ)) / 2 = n * π := by ring
  simp only [harg, Real.sin_nat_mul_pi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ofReal_zero, mul_zero, zero_mul]

end SphereCeti.E8
