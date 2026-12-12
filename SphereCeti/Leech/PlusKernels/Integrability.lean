/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Contour.Kernel.Integrability
public import SphereCeti.Leech.PlusKernels.Basic

/-!
# Absolute integrability of the `+1` Leech kernels

Let `E` be a finite-dimensional real inner product space.  The kernels of the `+1` eigencomponent
of the Leech magic function satisfy the absolute integrability of `g(z(t)) exp(-π ‖x‖² Im z(t))`
on `E × (0, 1]` along the two left legs `-1 → -1 + i → i`, the two right legs `1 → 1 + i → i` and
the central leg `0 → i` of the magic contour, and the ray kernel is integrable along the vertical
ray above `i`.

## Main statements

* `SphereCeti.Leech.integrableOn_varphiExt_mul_I`: `t ↦ φ(it)` is integrable on `(1, ∞)`.
* `SphereCeti.Leech.integrable_plusKernelLeft`, `SphereCeti.Leech.integrable_plusKernelRight`:
  absolute integrability of the left-leg and right-leg kernels along both legs of each pair.
* `SphereCeti.Leech.integrable_plusKernelCentral`: absolute integrability of the central-leg
  kernel.
* `SphereCeti.Leech.integrableOn_norm_plusKernelRay_mul_I`: `t ↦ ‖g_Ray(it)‖` is integrable on
  `(1, ∞)`.

## Provenance

The private decay lemma and the three leg theorems are adapted from
`thefundamentaltheor3m/SphereCeti` at commit `920e532be4802dfe8ae30ffd3324fd3758dfa1f7`, file
`SphereCeti/E8/PlusKernel/Integrability.lean`, where they are stated for the E8 form `φ₀`.  Here the
form is the Leech `φ` (`phi0Ext`, `isBigO_phi0` and `continuousOn_phi0Ext` become `varphiExt`,
`isBigO_varphi` and `continuousOn_varphiExt`), and the leg weight `2` becomes `10`, so the kernels
carry `(z ± 1)¹⁰` and `z¹⁰` in place of `(z ± 1)²` and `z²`.  The ray theorem
`integrableOn_norm_plusKernelRay_mul_I` is adapted from its E8 namesake in the same file at
commit `e8f414c1296226cded667bf43ab736b3e437f380`, with `integrableOn_phi0Ext_mul_I` replaced by
`integrableOn_varphiExt_mul_I`.
-/

public section

open Complex MeasureTheory Set
open UpperHalfPlane (atImInfty)
open scoped Real UpperHalfPlane

namespace SphereCeti.Leech

/-- `φ = O(exp(-2π Im τ))` at `i∞`, for `φ` extended by `0` to `ℂ`. -/
private lemma isBigO_varphiExt :
    (fun τ : ℍ ↦ varphiExt τ) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π) * τ.im) :=
  (isBigO_varphi.congr_left fun τ ↦ (varphiExt_of_im_pos τ.im_pos).symm).congr_right
    fun τ ↦ by ring_nf

/-- `φ` on the imaginary axis, `t ↦ φ(it)`, is integrable on `(1, ∞)`. -/
theorem integrableOn_varphiExt_mul_I : IntegrableOn (fun t : ℝ ↦ varphiExt (t * I)) (Ioi 1) :=
  UpperHalfPlane.integrableOn_mul_I_Ioi_of_isBigO one_pos Real.two_pi_pos continuousOn_varphiExt
    isBigO_varphiExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The left-leg kernel `φ(-1/(z+1)) (z+1)¹⁰` satisfies the absolute integrability of
`g(z(t)) exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` along both left legs `-1 → -1 + i` and
`-1 + i → i`. -/
theorem integrable_plusKernelLeft :
    ∀ p ∈ ({(-1, -1 + I), (-1 + I, I)} : Set (ℂ × ℂ)),
      Integrable (fun q : E × ℝ ↦ ‖plusKernelLeft (p.1 + q.2 * (p.2 - p.1))‖ *
        Real.exp (-π * ‖q.1‖ ^ 2 * (p.1 + q.2 * (p.2 - p.1)).im))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  simpa only [plusKernelLeft_def] using
    Contour.integrable_leftLegs_of_isBigO Real.two_pi_pos continuousOn_varphiExt
      isBigO_varphiExt 10

/-- The right-leg kernel `φ(-1/(z-1)) (z-1)¹⁰` satisfies the absolute integrability of
`g(z(t)) exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` along both right legs `1 → 1 + i` and
`1 + i → i`. -/
theorem integrable_plusKernelRight :
    ∀ p ∈ ({(1, 1 + I), (1 + I, I)} : Set (ℂ × ℂ)),
      Integrable (fun q : E × ℝ ↦ ‖plusKernelRight (p.1 + q.2 * (p.2 - p.1))‖ *
        Real.exp (-π * ‖q.1‖ ^ 2 * (p.1 + q.2 * (p.2 - p.1)).im))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  simpa only [plusKernelRight_def] using
    Contour.integrable_rightLegs_of_isBigO Real.two_pi_pos continuousOn_varphiExt
      isBigO_varphiExt 10

/-- The central-leg kernel `-2 φ(-1/z) z¹⁰` satisfies the absolute integrability of
`g(it) exp(-π ‖x‖² t)` on `E × (0, 1]`. -/
theorem integrable_plusKernelCentral :
    Integrable (fun q : E × ℝ ↦ ‖plusKernelCentral (q.2 * I)‖ * Real.exp (-π * ‖q.1‖ ^ 2 * q.2))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  refine ((Contour.integrable_centralLeg_of_isBigO Real.two_pi_pos continuousOn_varphiExt
    isBigO_varphiExt 10).const_mul 2).congr (ae_of_all _ fun q ↦ ?_)
  simp only [plusKernelCentral_def, norm_mul, norm_neg, Complex.norm_two]
  ring

/-- The norm `t ↦ ‖g_Ray(it)‖` of the ray kernel on the imaginary axis is integrable on
`(1, ∞)`. -/
theorem integrableOn_norm_plusKernelRay_mul_I :
    IntegrableOn (fun t : ℝ ↦ ‖plusKernelRay (t * I)‖) (Ioi 1) := by
  refine IntegrableOn.congr_fun (integrableOn_varphiExt_mul_I.norm.const_mul 2) (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [plusKernelRay_def, norm_mul, Complex.norm_two]

end SphereCeti.Leech
