/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Leech.MinusKernels.Basic
public import SphereCeti.NumberTheory.ModularForms.JacobiTheta.Discriminant
public import SphereCeti.NumberTheory.ModularForms.JacobiTheta.ImaginaryAxis

/-!
# Strict imaginary-axis signs of the Leech minus modular functions

On the positive imaginary axis `ψ_I` and `ψ_T` are strictly positive real numbers,
whereas `ψ_S` is strictly negative.

These signs serve the sign arguments for the contour integral that defines the `-1`
eigencomponent of the Leech magic function. Two of its contour pieces, the central leg `0 → i` and
the vertical ray from `i` to `i∞`, lie on the positive imaginary axis, where the Gaussian factor
`exp(πi ‖x‖² z) = exp(-π ‖x‖² t)` at `z = it` is positive. There the integrands therefore have the
signs of their kernels: the central kernel `minusKernelCentral = -2 ψ_I` is strictly negative, and
the ray kernel `minusKernelRay = -2 ψ_S` is strictly positive.
Being strict, the signs also show that `ψ_I`, `ψ_S` and `ψ_T` do not vanish on the imaginary axis.

## Main statements

* `SphereCeti.Leech.psiI_pos_of_re_eq_zero`: `0 < ψ_I` on the imaginary axis.
* `SphereCeti.Leech.psiS_neg_of_re_eq_zero`: `ψ_S < 0` on the imaginary axis.
* `SphereCeti.Leech.psiT_pos_of_re_eq_zero`: `0 < ψ_T` on the imaginary axis.
* `SphereCeti.Leech.minusKernelCentral_neg_of_re_eq_zero`: the central kernel is negative there.
* `SphereCeti.Leech.minusKernelRay_pos_of_re_eq_zero`: the ray kernel is positive there.

## Implementation notes

The numerators of `ψ_I` and `-ψ_S` are sums of positive theta monomials, and their denominator
`Δ²` is positive by `TauCeti.ModularForm.discriminant_pos_of_re_eq_zero`. The sign of `ψ_T` then
follows from `ψ_T = ψ_I - ψ_S`.

## Provenance

The explanation of the two imaginary-axis contour pieces and the kernel-sign theorems
`minusKernelCentral_neg_of_re_eq_zero` and `minusKernelRay_pos_of_re_eq_zero` are adapted from
`thefundamentaltheor3m/SphereCeti` at commit `e8f414c1296226cded667bf43ab736b3e437f380`, file
`SphereCeti/E8/MinusKernel/Signs.lean` (Apache-2.0), where they are stated for the E8 functions.
Here the functions and kernels are the Leech ones; the statements and proofs are otherwise unchanged.
-/

public section

open Complex TauCeti.ModularForm
open scoped UpperHalfPlane ComplexOrder

namespace SphereCeti.Leech

/-- The Leech function `ψ_I` is strictly positive and real on the positive imaginary axis. -/
theorem psiI_pos_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : 0 < psiI τ := by
  have ha := H₂_pos_of_re_eq_zero τ hτ
  have hb := H₄_pos_of_re_eq_zero τ hτ
  have hd := discriminant_pos_of_re_eq_zero τ hτ
  rw [psiI_def]
  simp only [Pi.div_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
    smul_eq_mul, CuspForm.coe_discriminant]
  apply div_pos
  · positivity
  · exact pow_pos hd 2

/-- The Leech function `ψ_S` is strictly negative and real on the positive imaginary axis. -/
theorem psiS_neg_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : psiS τ < 0 := by
  have ha := H₂_pos_of_re_eq_zero τ hτ
  have hb := H₄_pos_of_re_eq_zero τ hτ
  have hd := discriminant_pos_of_re_eq_zero τ hτ
  rw [psiS_eq]
  simp only [Pi.neg_apply, Pi.div_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, CuspForm.coe_discriminant]
  apply neg_lt_zero.mpr
  apply div_pos
  · positivity
  · exact pow_pos hd 2

/-- The Leech function `ψ_T` is strictly positive and real on the positive imaginary axis. -/
theorem psiT_pos_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : 0 < psiT τ := by
  rw [eq_sub_of_add_eq psiI_eq_psiT_add_psiS.symm]
  exact sub_pos.mpr (lt_trans (psiS_neg_of_re_eq_zero τ hτ) (psiI_pos_of_re_eq_zero τ hτ))

/-- The central-leg kernel `-2 ψ_I` is strictly negative on the positive imaginary axis. -/
theorem minusKernelCentral_neg_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) :
    minusKernelCentral τ < 0 := by
  rw [minusKernelCentral_def, psiIExt_of_im_pos τ.2, neg_mul]
  exact neg_neg_of_pos (mul_pos (by norm_num [Complex.lt_def]) (psiI_pos_of_re_eq_zero τ hτ))

/-- The vertical-ray kernel `-2 ψ_S` is strictly positive on the positive imaginary axis. -/
theorem minusKernelRay_pos_of_re_eq_zero (τ : ℍ) (hτ : τ.re = 0) : 0 < minusKernelRay τ := by
  rw [minusKernelRay_def, psiSExt_of_im_pos τ.2, neg_mul, ← mul_neg]
  exact mul_pos (by norm_num [Complex.lt_def]) (neg_pos.mpr (psiS_neg_of_re_eq_zero τ hτ))

end SphereCeti.Leech
