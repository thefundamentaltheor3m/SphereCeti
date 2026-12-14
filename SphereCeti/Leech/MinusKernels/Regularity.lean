/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Contour.Kernel.Continuity
public import SphereCeti.Contour.Kernel.Integrability
public import SphereCeti.Leech.MinusKernels.Basic
public import SphereCeti.NumberTheory.ModularForms.JacobiTheta.Estimates
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# Regularity of the `-1` Leech kernels

The kernels of the `-1` eigencomponent of the Leech magic function are all built from `ψ_S`,
extended by `0` to `ℂ`: the left, right and central kernels are `ψ_S(-1/(z+1)) (z+1)¹⁰`,
`ψ_S(-1/(z-1)) (z-1)¹⁰` and `-2 ψ_S(-1/z) z¹⁰` (`SphereCeti.Leech.minusKernelLeft_eq_psiSExt` and
its siblings), and the ray kernel is `-2 ψ_S(z)`. Moreover `ψ_S = O(exp(-π Im τ))` at `i∞`.

Let `E` be a finite-dimensional real inner product space. The kernels satisfy the absolute
integrability of `g(z(t)) exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` along the two left legs
`-1 → -1 + i → i`, the two right legs `1 → 1 + i → i` and the central leg `0 → i` of the magic
contour, and `t ↦ ψ_S(it)`, hence the norm `‖g_Ray(it)‖` of the ray kernel, is integrable on
`(1, ∞)`. For every `r`, the transported left kernel `(i/z)¹² g_L(z) exp(πir (-1/z))` is
continuous on the left legs, and the right kernel times `exp(πirz)` is holomorphic on the wedge
`{0 < Im z, |Re z - 1| < Im z}` and continuous on its closure.

## Main statements

* `SphereCeti.Leech.isBigO_psiS`, `SphereCeti.Leech.isBigO_psiSExt`: `ψ_S = O(exp(-π Im τ))` at
  `i∞`.
* `SphereCeti.Leech.integrableOn_psiSExt_mul_I`: `t ↦ ψ_S(it)` is integrable on `(1, ∞)`.
* `SphereCeti.Leech.integrableOn_norm_minusKernelRay_mul_I`: `t ↦ ‖g_Ray(it)‖` is integrable on
  `(1, ∞)`.
* `SphereCeti.Leech.integrable_minusKernelLeft`, `SphereCeti.Leech.integrable_minusKernelRight`,
  `SphereCeti.Leech.integrable_minusKernelCentral`: absolute integrability of the left-leg,
  right-leg and central-leg kernels.
* `SphereCeti.Leech.continuousOn_minusKernelLeft_transport`: the transported left kernel is
  continuous on the left legs.
* `SphereCeti.Leech.diffContOnCl_minusKernelRight_mul_cexp`: the right kernel times `exp(πirz)` is
  holomorphic on the wedge and continuous on its closure.

## References

* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, *The sphere packing problem in
  dimension 24*, Annals of Mathematics 185 (2017), 1017–1033, Section 3: the expansion (3.2) of
  `ψ_S` begins with `q^{1/2} = exp(π i τ)`.

## Provenance

The proofs of `integrableOn_psiSExt_mul_I`, `integrable_minusKernelLeft`,
`integrable_minusKernelRight`, `integrable_minusKernelCentral` and the decay lemma
`isBigO_psiSExt` are adapted from those of `integrableOn_varphiExt_mul_I`,
`integrable_plusKernelLeft`, `integrable_plusKernelRight`, `integrable_plusKernelCentral` and
`isBigO_varphiExt` in `thefundamentaltheor3m/SphereCeti` at commit
`2beb39f0eb11a9444ee8122a90c062b9bb010502` (pull request #167), file
`SphereCeti/Leech/PlusKernelIntegrability.lean` (since moved to
`SphereCeti/Leech/PlusKernels/Integrability.lean`).  The proofs of
`continuousOn_minusKernelLeft_transport`, `diffContOnCl_minusKernelRight_mul_cexp` and the private
boundedness lemma `isBoundedAtImInfty_psiSExt` are adapted from those of
`continuousOn_plusKernelLeft_transport`, `diffContOnCl_plusKernelRight_mul_cexp` and
`isBoundedAtImInfty_varphiExt` at commit `d0881ad640d73aee823c89ccf5eb66a953708ad6` (pull request
#169), file `SphereCeti/Leech/PlusKernelContinuity.lean` (since moved to
`SphereCeti/Leech/PlusKernels/Continuity.lean`).  There the form is the Leech `φ`, with
`φ = O(exp(-2π Im τ))`; here it is `ψ_S`, with `ψ_S = O(exp(-π Im τ))` (`isBigO_psiS`).  The
cusp exponent `10` and the transport factor `(i/z)¹²` are unchanged.

The proof of `integrableOn_norm_minusKernelRay_mul_I` is adapted from that of
`SphereCeti.E8.integrableOn_norm_plusKernelRay_mul_I` at commit
`e8f414c1296226cded667bf43ab736b3e437f380` (pull request #212), file
`SphereCeti/E8/PlusKernel/Integrability.lean`.  There the ray kernel is `2 φ₀(z)`; here it is
`-2 ψ_S(z)`, whose norm `2 ‖ψ_S(z)‖` is integrable along the ray by `integrableOn_psiSExt_mul_I`.
-/

public section

open Complex Filter Asymptotics MeasureTheory Set ModularForm TauCeti.ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace SphereCeti.Leech

/-! ### Decay of `ψ_S` at `i∞` -/

/-- `ψ_S = O(exp(-π Im τ))` at `i∞`. -/
theorem isBigO_psiS : psiS =O[atImInfty] fun τ ↦ Real.exp (-π * τ.im) := by
  -- `ψ_S = -H₂⁵ (7 H₄² + 7 H₂ H₄ + 2 H₂²) / Δ²`, where `H₂ = O(exp(-π Im τ))`, `H₂` and `H₄` are
  -- bounded, and `Δ⁻² = O(exp(4π Im τ))`
  have hden : (fun τ : ℍ ↦ (CuspForm.discriminant τ)⁻¹) =O[atImInfty]
      fun τ ↦ (Real.exp (-2 * π * τ.im))⁻¹ :=
    exp_isBigO_discriminant.inv_rev (Eventually.of_forall fun τ h ↦
      absurd h (Real.exp_pos _).ne')
  have h₂ : H₂ =O[atImInfty] fun _ ↦ (1 : ℝ) := isBoundedAtImInfty_H₂
  have h₄ : H₄ =O[atImInfty] fun _ ↦ (1 : ℝ) := isBoundedAtImInfty_H₄
  have h₄₄ : (fun τ ↦ H₄ τ ^ 2) =O[atImInfty] fun _ ↦ (1 : ℝ) := by simpa using h₄.pow 2
  have h₂₂ : (fun τ ↦ H₂ τ ^ 2) =O[atImInfty] fun _ ↦ (1 : ℝ) := by simpa using h₂.pow 2
  have h₂₄ : (fun τ ↦ H₂ τ * H₄ τ) =O[atImInfty] fun _ ↦ (1 : ℝ) := by simpa using h₂.mul h₄
  have hB : (fun τ ↦ 7 * H₄ τ ^ 2 + 7 * (H₂ τ * H₄ τ) + 2 * H₂ τ ^ 2) =O[atImInfty]
      fun _ ↦ (1 : ℝ) :=
    ((h₄₄.const_mul_left 7).add (h₂₄.const_mul_left 7)).add (h₂₂.const_mul_left 2)
  refine ((((isBigO_H₂_atImInfty.pow 5).mul hB).mul (hden.pow 2)).neg_left.congr_left fun τ ↦ ?_)
    |>.congr_right fun τ ↦ ?_
  · rw [psiS_eq]
    simp only [Pi.neg_apply, Pi.div_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      Pi.pow_apply, smul_eq_mul]
    ring
  · rw [mul_one, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- `ψ_S = O(exp(-π Im τ))` at `i∞`, for `ψ_S` extended by `0` to `ℂ`. -/
theorem isBigO_psiSExt :
    (fun τ : ℍ ↦ psiSExt τ) =O[atImInfty] fun τ ↦ Real.exp (-π * τ.im) :=
  isBigO_psiS.congr_left fun τ ↦ (psiSExt_of_im_pos τ.im_pos).symm

/-- `ψ_S` is bounded at `i∞`, for `ψ_S` extended by `0` to `ℂ`. -/
private lemma isBoundedAtImInfty_psiSExt : IsBoundedAtImInfty fun τ : ℍ ↦ psiSExt τ :=
  (IsZeroAtImInfty.of_exp_decay ⟨π, Real.pi_pos, isBigO_psiSExt⟩).isBoundedAtImInfty

/-! ### Integrability -/

/-- `ψ_S` on the imaginary axis, `t ↦ ψ_S(it)`, is integrable on `(1, ∞)`. -/
theorem integrableOn_psiSExt_mul_I : IntegrableOn (fun t : ℝ ↦ psiSExt (t * I)) (Ioi 1) :=
  UpperHalfPlane.integrableOn_mul_I_Ioi_of_isBigO one_pos Real.pi_pos continuousOn_psiSExt
    isBigO_psiSExt

/-- The norm `t ↦ ‖g_Ray(it)‖` of the ray kernel on the imaginary axis is integrable on
`(1, ∞)`. -/
theorem integrableOn_norm_minusKernelRay_mul_I :
    IntegrableOn (fun t : ℝ ↦ ‖minusKernelRay (t * I)‖) (Ioi 1) := by
  refine IntegrableOn.congr_fun (integrableOn_psiSExt_mul_I.norm.const_mul 2) (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [minusKernelRay_def, norm_mul, norm_neg, Complex.norm_two]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The left-leg kernel `ψ_T(z)` satisfies the absolute integrability of
`g(z(t)) exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` along both left legs `-1 → -1 + i` and
`-1 + i → i`. -/
theorem integrable_minusKernelLeft :
    ∀ p ∈ ({(-1, -1 + I), (-1 + I, I)} : Set (ℂ × ℂ)),
      Integrable (fun q : E × ℝ ↦ ‖minusKernelLeft (p.1 + q.2 * (p.2 - p.1))‖ *
        Real.exp (-π * ‖q.1‖ ^ 2 * (p.1 + q.2 * (p.2 - p.1)).im))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  simpa only [minusKernelLeft_eq_psiSExt] using
    Contour.integrable_leftLegs_of_isBigO Real.pi_pos continuousOn_psiSExt isBigO_psiSExt 10

/-- The right-leg kernel `ψ_T(z)` satisfies the absolute integrability of
`g(z(t)) exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` along both right legs `1 → 1 + i` and
`1 + i → i`. -/
theorem integrable_minusKernelRight :
    ∀ p ∈ ({(1, 1 + I), (1 + I, I)} : Set (ℂ × ℂ)),
      Integrable (fun q : E × ℝ ↦ ‖minusKernelRight (p.1 + q.2 * (p.2 - p.1))‖ *
        Real.exp (-π * ‖q.1‖ ^ 2 * (p.1 + q.2 * (p.2 - p.1)).im))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  simpa only [minusKernelRight_eq_psiSExt] using
    Contour.integrable_rightLegs_of_isBigO Real.pi_pos continuousOn_psiSExt isBigO_psiSExt 10

/-- The central-leg kernel `-2 ψ_I(z)` satisfies the absolute integrability of
`g(it) exp(-π ‖x‖² t)` on `E × (0, 1]`. -/
theorem integrable_minusKernelCentral :
    Integrable (fun q : E × ℝ ↦ ‖minusKernelCentral (q.2 * I)‖ * Real.exp (-π * ‖q.1‖ ^ 2 * q.2))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  refine ((Contour.integrable_centralLeg_of_isBigO Real.pi_pos continuousOn_psiSExt
    isBigO_psiSExt 10).const_mul 2).congr (ae_of_all _ fun q ↦ ?_)
  simp only [minusKernelCentral_eq_psiSExt, norm_mul, norm_neg, Complex.norm_two]
  ring

/-! ### Continuity at the cusps of the contour -/

/-- The transported left kernel `(i/z)¹² g_L(z) exp(πir (-1/z))` is continuous on the left legs
`-1 → -1 + i → i`, for every `r`. -/
theorem continuousOn_minusKernelLeft_transport (r : ℝ) :
    ContinuousOn (fun z : ℂ ↦ (I / z) ^ 12 * minusKernelLeft z * cexp (π * I * r * (-z⁻¹)))
      (segment ℝ (-1) (-1 + I) ∪ segment ℝ (-1 + I) I) :=
  Contour.continuousOn_I_div_pow_mul_mul_cexp
    ((Contour.continuousOn_neg_one_div_add_one_mul_pow continuousOn_psiSExt
      isBoundedAtImInfty_psiSExt (by norm_num)).congr fun z _ ↦ minusKernelLeft_eq_psiSExt z)
    12 _

/-- The transported right kernel `g_R(z) exp(πirz)` is holomorphic on the wedge
`{0 < Im z, |Re z - 1| < Im z}` and continuous on its closure, for every `r`. -/
theorem diffContOnCl_minusKernelRight_mul_cexp (r : ℝ) :
    DiffContOnCl ℂ (fun z : ℂ ↦ minusKernelRight z * cexp (π * I * r * z))
      {z : ℂ | 0 < z.im ∧ z.re - 1 < z.im ∧ 1 - z.re < z.im} := by
  have h := Contour.diffContOnCl_neg_one_div_sub_one_mul_pow (k := 10) differentiableOn_psiSExt
    isBoundedAtImInfty_psiSExt (by norm_num)
  simp only [minusKernelRight_eq_psiSExt]
  exact ⟨h.differentiableOn.mul (by fun_prop), h.continuousOn.mul (by fun_prop)⟩

end SphereCeti.Leech
