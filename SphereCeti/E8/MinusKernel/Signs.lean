/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.E8.MinusKernel.Holomorphic
public import SphereCeti.NumberTheory.ModularForms.JacobiTheta.ImaginaryAxis
public import SphereCeti.NumberTheory.ModularForms.JacobiTheta.JacobiIdentity

/-!
# Strict imaginary-axis signs of the E8 minus modular functions

On the positive imaginary axis `ψ_I` and `ψ_T` are positive real numbers, whereas `ψ_S`
is negative.

These signs serve the sign arguments for the contour integral that defines the `-1`
eigencomponent of the E8 magic function. Two of its contour pieces, the central leg `0 → i` and
the vertical ray from `i` to `i∞`, lie on the positive imaginary axis, where the Gaussian factor
`exp(πi ‖x‖² z) = exp(-π ‖x‖² t)` at `z = it` is positive. There the integrands therefore have the
signs of their kernels: the central kernel `minusKernelCentral = -2 ψ_I` is strictly negative, and
the ray kernel `minusKernelRay = -2 ψ_S` (Viazovska (52)) is strictly positive. Being strict, the
signs also show that `ψ_I`, `ψ_S` and `ψ_T` do not vanish on the imaginary axis.

## Main statements

* `SphereCeti.E8.psiI_pos_of_re_eq_zero`: `0 < ψ_I` on the imaginary axis.
* `SphereCeti.E8.psiS_neg_of_re_eq_zero`: `ψ_S < 0` on the imaginary axis.
* `SphereCeti.E8.psiT_pos_of_re_eq_zero`: `0 < ψ_T` on the imaginary axis.
* `SphereCeti.E8.minusKernelCentral_neg_of_re_eq_zero`: the central kernel is negative there.
* `SphereCeti.E8.minusKernelRay_pos_of_re_eq_zero`: the ray kernel is positive there.

## Implementation notes

Jacobi's identity factors the non-manifest numerators as positive polynomials in `H₂` and `H₄`.
-/

public section

open Complex TauCeti.ModularForm
open scoped UpperHalfPlane ComplexOrder

namespace SphereCeti.E8

private theorem psiI_factor (τ : ℍ) :
    psiI τ = 128 * H₄ τ * (5 * H₂ τ ^ 2 + 5 * H₂ τ * H₄ τ + 2 * H₄ τ ^ 2) /
      (H₂ τ ^ 2 * H₃ τ ^ 2) := by
  rw [psiI_eq]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, smul_eq_mul]
  have h2 := (theta_constants_ne_zero τ).1
  have h3 := (theta_constants_ne_zero τ).2.1
  field_simp
  have hj := congrFun jacobi_identity τ
  simp only [Pi.add_apply] at hj
  rw [← hj]
  ring

private theorem psiS_factor (τ : ℍ) :
    psiS τ = -(128 * H₂ τ * (2 * H₂ τ ^ 2 + 5 * H₂ τ * H₄ τ + 5 * H₄ τ ^ 2) /
      (H₃ τ ^ 2 * H₄ τ ^ 2)) := by
  rw [psiS_eq]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, smul_eq_mul]
  have h3 := (theta_constants_ne_zero τ).2.1
  have h4 := (theta_constants_ne_zero τ).2.2
  field_simp
  have hj := congrFun jacobi_identity τ
  simp only [Pi.add_apply] at hj
  rw [← hj]
  ring

/-- `ψ_I` is strictly positive and real on the positive imaginary axis. -/
theorem psiI_pos_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : 0 < psiI τ := by
  have ha := H₂_pos_of_re_eq_zero τ hτ
  have hb := H₄_pos_of_re_eq_zero τ hτ
  have hc := H₃_pos_of_re_eq_zero τ hτ
  rw [psiI_factor]
  apply div_pos
  · positivity
  · exact mul_pos (pow_pos ha 2) (pow_pos hc 2)

/-- `ψ_S` is strictly negative and real on the positive imaginary axis. -/
theorem psiS_neg_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : psiS τ < 0 := by
  have ha := H₂_pos_of_re_eq_zero τ hτ
  have hb := H₄_pos_of_re_eq_zero τ hτ
  have hc := H₃_pos_of_re_eq_zero τ hτ
  rw [psiS_factor]
  apply neg_lt_zero.mpr
  apply div_pos
  · positivity
  · exact mul_pos (pow_pos hc 2) (pow_pos hb 2)

/-- `ψ_T` is strictly positive and real on the positive imaginary axis. -/
theorem psiT_pos_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : 0 < psiT τ := by
  have ha := H₂_pos_of_re_eq_zero τ hτ
  have hb := H₄_pos_of_re_eq_zero τ hτ
  have hc := H₃_pos_of_re_eq_zero τ hτ
  rw [psiT_eq]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, smul_eq_mul]
  apply mul_pos (by norm_num [Complex.lt_def] : (0 : ℂ) < 128)
  exact add_pos (div_pos (add_pos hc hb) (pow_pos ha 2))
    (div_pos (add_pos ha hc) (pow_pos hb 2))

/-- The central-leg kernel `-2 ψ_I` is strictly negative on the positive imaginary axis. -/
theorem minusKernelCentral_neg_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) :
    minusKernelCentral τ < 0 := by
  rw [minusKernelCentral_def, psiIExt_of_im_pos τ.2, neg_mul]
  exact neg_neg_of_pos (mul_pos (by norm_num [Complex.lt_def]) (psiI_pos_of_re_eq_zero τ hτ))

/-- The vertical-ray kernel `-2 ψ_S` is strictly positive on the positive imaginary axis. -/
theorem minusKernelRay_pos_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : 0 < minusKernelRay τ := by
  rw [minusKernelRay_def, psiSExt_of_im_pos τ.2, neg_mul, ← mul_neg]
  exact mul_pos (by norm_num [Complex.lt_def]) (neg_pos.mpr (psiS_neg_of_re_eq_zero τ hτ))

end SphereCeti.E8
