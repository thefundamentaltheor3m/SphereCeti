/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.E8.MinusKernel.Holomorphic
public import SphereCeti.NumberTheory.ModularForms.JacobiTheta.Estimates

import Mathlib.NumberTheory.ModularForms.Petersson
import SphereCeti.Analysis.Complex.UpperHalfPlane.Integral

/-!
# Exponential decay of the E8 minus-component function `ψ_S`

The constant terms in `(H₄ - H₂) / H₃² - (H₂ + H₃) / H₄²` cancel.
The remaining numerator factors through `H₄ - H₃` and `H₂`, both of exponential size
`O(exp(-π Im τ))`, while the denominator tends to one. Thus `ψ_S` has the same decay rate.

These estimates serve the six-piece contour presentation of the `-1` eigenfunction. The decay
makes the vertical-ray piece converge: its kernel is `-2 ψ_S` (Viazovska (52)). The boundedness of
the extension `psiSExt` at `i∞` controls the pieces whose endpoints the inversion `τ ↦ -1/τ`
carries to the cusp.

On the imaginary axis the decay holds uniformly: one constant `psiSBound` gives
`‖ψ_S(it)‖ ≤ psiSBound · exp(-πt)` for all `t ≥ 1`. Through `ψ_I(z) = ψ_S(-1/z) z²` the same
constant gives the cusp bound `‖ψ_I(it)‖ ≤ psiSBound · exp(-π/t)` on `(0, 1]`, which makes the
finite vertical pieces Laplace transforms with cusp decay.

## Main statements

* `SphereCeti.E8.isBigO_psiS`, `SphereCeti.E8.isBigO_psiSExt`: `ψ_S = O(exp(-π Im τ))` at `i∞`.
* `SphereCeti.E8.isBoundedAtImInfty_psiSExt`: the extension is bounded at `i∞`.
* `SphereCeti.E8.exists_psiS_exponential_bound`, `SphereCeti.E8.psiS_bound`: the uniform bound
  on the imaginary axis for `t ≥ 1`, with the constant `SphereCeti.E8.psiSBound`.
* `SphereCeti.E8.psiI_cusp_bound`: the cusp bound for `ψ_I(it)` on `(0, 1]`.

## Provenance

The uniform bounds `exists_psiS_exponential_bound`, `psiS_bound` and `psiI_cusp_bound` were
written for the Schwartz construction in `SphereCeti/E8/Minus/Schwartz.lean`, whose contour
decomposition is adapted from `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
`01f23eccf963c50250c9e48dd103e8cc88c36f85`, file `SpherePacking/MagicFunction/b/Schwartz/Basic.lean`
(Sidharth Hariharan, Apache-2.0). At that commit the same roles are played by
`exists_bound_norm_ψS_resToImagAxis_exp_Ici_one` in `SpherePacking/MagicFunction/b/PsiBounds.lean`
and by `exists_bound_norm_ψI'_z₅'` in the Schwartz file. Here they are the instances for `ψ_S` of
the general `UpperHalfPlane.exists_norm_le_exp_mul_Ici` and
`UpperHalfPlane.norm_neg_one_div_mul_I_mul_pow_le`: the bound on `ψ_S` comes from
`isBigO_psiSExt` and continuity, and the bound on `ψ_I` keeps the factor `exp(-π/t)`.
-/

public section

open Complex Filter Topology Asymptotics
open UpperHalfPlane hiding I
open TauCeti.ModularForm

namespace SphereCeti.E8

/-- The inverted E8 minus-component function has exponential decay at the infinite cusp. -/
theorem isBigO_psiS : psiS =O[atImInfty] fun τ : ℍ => Real.exp (-Real.pi * τ.im) := by
  have h43 : (fun τ : ℍ => H₄ τ - H₃ τ) =O[atImInfty]
      (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) := by
    simpa only [sub_sub_sub_cancel_right] using
      isBigO_H₄_sub_one_atImInfty.sub isBigO_H₃_sub_one_atImInfty
  have hB : Tendsto (fun τ : ℍ => H₄ τ ^ 2 + H₄ τ * H₃ τ + H₃ τ ^ 2)
      atImInfty (𝓝 3) := by
    convert ((tendsto_H₄_atImInfty.pow 2).add
      (tendsto_H₄_atImInfty.mul tendsto_H₃_atImInfty)).add
      (tendsto_H₃_atImInfty.pow 2) using 1
    norm_num
  have hC : Tendsto (fun τ : ℍ => H₄ τ ^ 2 + H₃ τ ^ 2) atImInfty (𝓝 2) := by
    convert (tendsto_H₄_atImInfty.pow 2).add (tendsto_H₃_atImInfty.pow 2) using 1
    norm_num
  have hN : (fun τ : ℍ => (H₄ τ - H₃ τ) *
      (H₄ τ ^ 2 + H₄ τ * H₃ τ + H₃ τ ^ 2) - H₂ τ * (H₄ τ ^ 2 + H₃ τ ^ 2))
      =O[atImInfty] (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) := by
    simpa only [mul_one] using
      (h43.mul (hB.isBigO_one ℝ)).sub (isBigO_H₂_atImInfty.mul (hC.isBigO_one ℝ))
  have hD : Tendsto (fun τ : ℍ => (H₃ τ ^ 2 * H₄ τ ^ 2)⁻¹) atImInfty (𝓝 1) := by
    simpa using ((tendsto_H₃_atImInfty.pow 2).mul
      (tendsto_H₄_atImInfty.pow 2)).inv₀ (by norm_num : (1 : ℂ) ^ 2 * 1 ^ 2 ≠ 0)
  refine ((hN.mul (hD.isBigO_one ℝ)).const_mul_left (128 : ℂ)).congr_left (fun τ => ?_)
    |>.congr_right (fun τ => by simp only [mul_one])
  rw [psiS_eq]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.add_apply, smul_eq_mul]
  have h3 := (theta_constants_ne_zero τ).2.1
  have h4 := (theta_constants_ne_zero τ).2.2
  field_simp
  ring

/-- The exponential estimate for `ψ_S` extended by zero to the complex plane. -/
theorem isBigO_psiSExt : (fun τ : ℍ => psiSExt τ) =O[atImInfty]
    (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) :=
  isBigO_psiS.congr_left fun τ => (psiSExt_of_im_pos τ.im_pos).symm

/-- The extension of `ψ_S` is bounded at the infinite cusp. -/
theorem isBoundedAtImInfty_psiSExt : IsBoundedAtImInfty (fun τ : ℍ => psiSExt τ) :=
  (IsZeroAtImInfty.of_exp_decay ⟨Real.pi, Real.pi_pos, isBigO_psiSExt⟩).isBoundedAtImInfty

-- The constant factor in the corrected ray kernel preserves the decay rate.
example : (fun τ : ℍ => minusKernelRay τ) =O[atImInfty]
    (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) := by
  simpa only [minusKernelRay_def] using isBigO_psiSExt.const_mul_left (-2 : ℂ)

/-! ### Uniform bounds on the imaginary axis -/

section ImagAxis

open Set
open scoped Real

/-- On the imaginary axis `ψ_S` decays uniformly: one nonnegative constant `M` gives
`‖ψ_S(it)‖ ≤ M exp(-πt)` for every `t ≥ 1`. -/
theorem exists_psiS_exponential_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Ici (1 : ℝ), ‖psiSExt (t * I)‖ ≤ M * Real.exp (-π * t) :=
  UpperHalfPlane.exists_norm_le_exp_mul_Ici continuousOn_psiSExt isBigO_psiSExt

/-- A nonnegative constant `M` with `‖ψ_S(it)‖ ≤ M exp(-πt)` for every `t ≥ 1`, chosen by
`exists_psiS_exponential_bound`. -/
noncomputable def psiSBound : ℝ := Classical.choose exists_psiS_exponential_bound

/-- The uniform constant for `ψ_S` on the imaginary axis is nonnegative. -/
theorem psiSBound_nonneg : 0 ≤ psiSBound :=
  (Classical.choose_spec exists_psiS_exponential_bound).1

/-- `‖ψ_S(it)‖ ≤ psiSBound · exp(-πt)` for every `t ≥ 1`. -/
theorem psiS_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖psiSExt (t * I)‖ ≤ psiSBound * Real.exp (-π * t) :=
  (Classical.choose_spec exists_psiS_exponential_bound).2 t ht

/-- Cusp decay of `ψ_I` at `0`: `‖ψ_I(it)‖ ≤ psiSBound · exp(-π/t)` for `t ∈ (0, 1]`, since
`ψ_I(z) = ψ_S(-1/z) z²`. -/
theorem psiI_cusp_bound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖psiIExt (t * I)‖ ≤ psiSBound * Real.exp (-π / t) := by
  simpa only [← psiIExt_eq_psiSExt] using UpperHalfPlane.norm_neg_one_div_mul_I_mul_pow_le
    psiSBound_nonneg (fun _ ht ↦ psiS_bound ht) 2 ht

end ImagAxis

end SphereCeti.E8
