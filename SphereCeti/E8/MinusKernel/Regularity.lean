/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.E8.MinusKernel.Basic

import SphereCeti.Contour.Kernel.Continuity
import SphereCeti.Contour.Kernel.Integrability
import SphereCeti.E8.MinusKernel.Decay

/-!
# Regularity of the `-1` E8 kernels

The kernels of the `-1` eigencomponent of the E8 magic function are all built from Viazovska's
`ψ_S`, extended by `0` to `ℂ`: the left, right and central kernels are `ψ_S(-1/(z+1)) (z+1)²`,
`ψ_S(-1/(z-1)) (z-1)²` and `-2 ψ_S(-1/z) z²` (`SphereCeti.E8.minusKernelLeft_eq_psiSExt` and its
siblings), and the ray kernel is `-2 ψ_S(z)`.

Since `ψ_S` is holomorphic on the upper half-plane and `ψ_S = O(exp(-π Im τ))` at `i∞`
(`SphereCeti.E8.differentiableOn_psiSExt`, `SphereCeti.E8.isBigO_psiS`), the kernels have the
regularity the contour identities ask for.  Let `E` be a finite-dimensional real inner product
space.  The kernels satisfy the absolute integrability of `g(z(t)) exp(-π ‖x‖² Im z(t))` on
`E × (0, 1]` along the two left legs `-1 → -1 + i → i`, the two right legs `1 → 1 + i → i` and
the central leg `0 → i` of the magic contour, and `t ↦ ψ_S(it)`, hence the norm `‖g_Ray(it)‖` of
the ray kernel, is integrable on `(1, ∞)`, while `t ↦ ψ_I(it)` is integrable on `(0, 1]`.  For
every `r`, the transported left kernel `(i/z)⁴ g_L(z) exp(πir (-1/z))` is continuous on the left
legs, and the right kernel times `exp(πirz)` is holomorphic on the wedge
`{0 < Im z, |Re z - 1| < Im z}` and continuous on its closure.

## Main statements

* `SphereCeti.E8.integrableOn_psiSExt_mul_I`: `t ↦ ψ_S(it)` is integrable on `(1, ∞)`.
* `SphereCeti.E8.integrableOn_norm_minusKernelRay_mul_I`: `t ↦ ‖g_Ray(it)‖` is integrable on
  `(1, ∞)`.
* `SphereCeti.E8.integrableOn_psiIExt_mul_I_Ioc`: `t ↦ ψ_I(it)` is integrable on `(0, 1]`.
* `SphereCeti.E8.integrable_minusKernelLeft`, `SphereCeti.E8.integrable_minusKernelRight`,
  `SphereCeti.E8.integrable_minusKernelCentral`: absolute integrability of the left-leg,
  right-leg and central-leg kernels.
* `SphereCeti.E8.continuousOn_minusKernelLeft_transport`: the transported left kernel is
  continuous on the left legs.
* `SphereCeti.E8.diffContOnCl_minusKernelRight_mul_cexp`: the right kernel times `exp(πirz)` is
  holomorphic on the wedge and continuous on its closure.

## References

* M. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017),
  991–1015, Section 4: `ψ_I`, `ψ_T`, `ψ_S` are (43)–(45), and the `-1` eigenfunction `b` is (52).

## Provenance

The proofs of `integrableOn_psiSExt_mul_I`, `integrable_minusKernelLeft`,
`integrable_minusKernelRight`, `integrable_minusKernelCentral`,
`continuousOn_minusKernelLeft_transport` and `diffContOnCl_minusKernelRight_mul_cexp` are adapted
from those of the declarations of the same names in `SphereCeti.Leech`, in
`thefundamentaltheor3m/SphereCeti` at commit `696f189844e811188b711352759ed35317d48f53`
(pull request #213), file `SphereCeti/Leech/MinusKernelRegularity.lean`, where they are stated
for the Leech `ψ_S` of weight `-10`.  Here the form is the E8 `ψ_S` of weight `-2`, whose decay
and boundedness at `i∞` come from `SphereCeti.E8.isBigO_psiSExt` and
`SphereCeti.E8.isBoundedAtImInfty_psiSExt`; the cusp exponent `10` passed to the contour lemmas
becomes `2`, and the transport factor `(i/z)¹²` becomes `(i/z)⁴`.  The same file's identities
expressing the kernels through `ψ_S`, on which these proofs rest, are adapted in
`SphereCeti/E8/MinusKernel/Basic.lean`.  Its cone limit `tendsto_psiSExt_neg_one_div_mul_pow` is
not restated: for the E8 `ψ_S` it is
`SphereCeti.E8.isBoundedAtImInfty_psiSExt.tendsto_neg_one_div_mul_pow two_ne_zero`.

The ray theorem `integrableOn_norm_minusKernelRay_mul_I` is adapted from its `+1` namesake in
`SphereCeti/E8/PlusKernel/Integrability.lean` at commit `e8f414c1296226cded667bf43ab736b3e437f380`,
with `plusKernelRay` and `integrableOn_phi0Ext_mul_I` replaced by `minusKernelRay` and
`integrableOn_psiSExt_mul_I`, and `norm_neg` absorbing the sign of `g_Ray = -2 ψ_S`.  Its Leech
twin is in `SphereCeti/Leech/MinusEigen.lean` at commit `5ea1edc1e9700c869e64748531bf06ba67c9df52`
(pull request #230).

`integrableOn_psiIExt_mul_I_Ioc` was written for the Schwartz construction in
`SphereCeti/E8/Minus/Schwartz.lean`; it follows from the cusp bound `psiI_cusp_bound` of
`SphereCeti/E8/MinusKernel/Decay.lean`, whose provenance section records its sources.
-/

public section

open Complex Filter MeasureTheory Set Topology ModularGroup TauCeti.ModularForm
open UpperHalfPlane hiding I
open scoped Real

namespace SphereCeti.E8

/-! ### Integrability -/

/-- `ψ_S` on the imaginary axis, `t ↦ ψ_S(it)`, is integrable on `(1, ∞)`. -/
theorem integrableOn_psiSExt_mul_I : IntegrableOn (fun t : ℝ ↦ psiSExt (t * I)) (Ioi 1) :=
  UpperHalfPlane.integrableOn_mul_I_Ioi_of_isBigO one_pos Real.pi_pos continuousOn_psiSExt
    isBigO_psiSExt

/-- The norm `t ↦ ‖g_Ray(it)‖` of the ray kernel `g_Ray = -2 ψ_S` on the imaginary axis is
integrable on `(1, ∞)`. -/
theorem integrableOn_norm_minusKernelRay_mul_I :
    IntegrableOn (fun t : ℝ ↦ ‖minusKernelRay (t * I)‖) (Ioi 1) := by
  refine IntegrableOn.congr_fun (integrableOn_psiSExt_mul_I.norm.const_mul 2) (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [minusKernelRay_def, norm_mul, norm_neg, Complex.norm_two]

/-- `ψ_I` on the imaginary axis, `t ↦ ψ_I(it)`, is integrable on `(0, 1]`. -/
theorem integrableOn_psiIExt_mul_I_Ioc : IntegrableOn (fun t : ℝ ↦ psiIExt (t * I)) (Ioc 0 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ psiIExt (t * I)) (Ioc (0 : ℝ) 1) :=
    continuousOn_psiIExt.comp (by fun_prop) fun t ht ↦ by simpa using ht.1
  refine (integrableOn_const measure_Ioc_lt_top.ne (C := psiSBound)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (psiI_cusp_bound t ht).trans ?_
  have he : Real.exp (-π / t) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht.1.le)
  exact (mul_le_mul_of_nonneg_left he psiSBound_nonneg).trans_eq (mul_one _)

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
    Contour.integrable_leftLegs_of_isBigO Real.pi_pos continuousOn_psiSExt isBigO_psiSExt 2

/-- The right-leg kernel `ψ_T(z)` satisfies the absolute integrability of
`g(z(t)) exp(-π ‖x‖² Im z(t))` on `E × (0, 1]` along both right legs `1 → 1 + i` and
`1 + i → i`. -/
theorem integrable_minusKernelRight :
    ∀ p ∈ ({(1, 1 + I), (1 + I, I)} : Set (ℂ × ℂ)),
      Integrable (fun q : E × ℝ ↦ ‖minusKernelRight (p.1 + q.2 * (p.2 - p.1))‖ *
        Real.exp (-π * ‖q.1‖ ^ 2 * (p.1 + q.2 * (p.2 - p.1)).im))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  simpa only [minusKernelRight_eq_psiSExt] using
    Contour.integrable_rightLegs_of_isBigO Real.pi_pos continuousOn_psiSExt isBigO_psiSExt 2

/-- The central-leg kernel `-2 ψ_I(z)` satisfies the absolute integrability of
`g(it) exp(-π ‖x‖² t)` on `E × (0, 1]`. -/
theorem integrable_minusKernelCentral :
    Integrable (fun q : E × ℝ ↦ ‖minusKernelCentral (q.2 * I)‖ * Real.exp (-π * ‖q.1‖ ^ 2 * q.2))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  refine ((Contour.integrable_centralLeg_of_isBigO Real.pi_pos continuousOn_psiSExt
    isBigO_psiSExt 2).const_mul 2).congr (ae_of_all _ fun q ↦ ?_)
  simp only [minusKernelCentral_eq_psiSExt, norm_mul, norm_neg, Complex.norm_two]
  ring

/-! ### Continuity at the cusps of the contour -/

/-- The transported left kernel `(i/z)⁴ g_L(z) exp(πir (-1/z))` is continuous on the left legs
`-1 → -1 + i → i`, for every `r`. -/
theorem continuousOn_minusKernelLeft_transport (r : ℝ) :
    ContinuousOn (fun z : ℂ ↦ (I / z) ^ 4 * minusKernelLeft z * cexp (π * I * r * (-z⁻¹)))
      (segment ℝ (-1) (-1 + I) ∪ segment ℝ (-1 + I) I) :=
  Contour.continuousOn_I_div_pow_mul_mul_cexp
    ((Contour.continuousOn_neg_one_div_add_one_mul_pow continuousOn_psiSExt
      isBoundedAtImInfty_psiSExt two_ne_zero).congr fun z _ ↦ minusKernelLeft_eq_psiSExt z) 4 _

/-- The transported right kernel `g_R(z) exp(πirz)` is holomorphic on the wedge
`{0 < Im z, |Re z - 1| < Im z}` and continuous on its closure, for every `r`. -/
theorem diffContOnCl_minusKernelRight_mul_cexp (r : ℝ) :
    DiffContOnCl ℂ (fun z : ℂ ↦ minusKernelRight z * cexp (π * I * r * z))
      {z : ℂ | 0 < z.im ∧ z.re - 1 < z.im ∧ 1 - z.re < z.im} := by
  have h := Contour.diffContOnCl_neg_one_div_sub_one_mul_pow (k := 2) differentiableOn_psiSExt
    isBoundedAtImInfty_psiSExt two_ne_zero
  simp only [minusKernelRight_eq_psiSExt]
  exact ⟨h.differentiableOn.mul (by fun_prop), h.continuousOn.mul (by fun_prop)⟩

end SphereCeti.E8
