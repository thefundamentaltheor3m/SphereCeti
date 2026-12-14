/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Complex.UpperHalfPlane.Integral
public import SphereCeti.Contour.SixPiece

import SphereCeti.Contour.HalfInfiniteRectangle

/-!
# Exponential cusp decay of contour kernels

Let `F : ℂ → ℂ` be `O(exp(a Im τ))` at `i∞`.  Multiplying by the exponential of the contour
kernels lowers the growth rate by `π r`: the kernel `expKernel F r : z ↦ F z exp(π i r z)` is
`O(exp((a - π r) Im τ))`.  For `a < π r` it therefore decays exponentially, and then

* the Laplace-type integrand `t ↦ F (t I) exp(-π r t)` is integrable on every ray `(b, ∞)` with
  `b > 0`;
* for holomorphic `F`, a horizontal segment `[a, b] + i y` with `y > 0` can be deformed into the
  two vertical rays above its endpoints.

These are the two analytic inputs that move the horizontal legs of the six-piece contour to
vertical rays above the convergence threshold of a Laplace representation.

## Main statements

* `SphereCeti.Contour.isBigO_expKernel_of_growth`: `expKernel F r = O(exp((a - π r) Im τ))`.
* `SphereCeti.Contour.integrableOn_mul_I_mul_cexp_Ioi_of_isBigO`: for `a < π r`, the integrand
  `t ↦ F (t I) exp(-π r t)` is integrable on `(b, ∞)`.
* `SphereCeti.Contour.horizontal_add_vertical_eq_vertical_of_exp_decay`: the deformation of a
  horizontal segment into two vertical rays for holomorphic `F = O(exp(-c Im τ))`, `c > 0`.  It
  applies `SphereCeti.Contour.horizontal_add_vertical_eq_vertical_of_tendsto_top`.
-/

public section

open Complex Filter Asymptotics MeasureTheory Set
open UpperHalfPlane (atImInfty)
open scoped Real UpperHalfPlane

namespace SphereCeti.Contour

/-- Multiplication by the radial exponential subtracts `π r` from a cusp growth exponent:
if `F = O(exp(a Im τ))` at `i∞`, then `expKernel F r = O(exp((a - π r) Im τ))`. -/
theorem isBigO_expKernel_of_growth {F : ℂ → ℂ} {a : ℝ} (r : ℝ)
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (a * τ.im)) :
    (fun τ : ℍ ↦ expKernel F r τ) =O[atImInfty] fun τ ↦ Real.exp ((a - π * r) * τ.im) := by
  have he : (fun τ : ℍ ↦ cexp (π * I * r * τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(π * r) * τ.im) :=
    isBigO_of_le _ fun τ ↦ by simp [norm_exp, mul_re, mul_im]
  refine ((hO.mul he).congr_left fun τ ↦ (expKernel_apply F r τ).symm).congr_right fun τ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- If `F` is continuous on the upper half-plane and `O(exp(a Im τ))` at `i∞`, then for
`a < π r` the Laplace-type integrand `t ↦ F (t I) exp(-π r t)` is integrable on `(b, ∞)` for
every `b > 0`. -/
theorem integrableOn_mul_I_mul_cexp_Ioi_of_isBigO {F : ℂ → ℂ} {a b r : ℝ} (hb : 0 < b)
    (har : a < π * r) (hF : ContinuousOn F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (a * τ.im)) :
    IntegrableOn (fun t : ℝ ↦ F (t * I) * cexp (-((π : ℂ) * r) * t)) (Ioi b) := by
  have hK : ContinuousOn (expKernel F r) {z : ℂ | 0 < z.im} := by
    rw [funext (expKernel_apply F r)]
    exact hF.mul (by fun_prop)
  have hKO : (fun τ : ℍ ↦ expKernel F r τ) =O[atImInfty]
      fun τ ↦ Real.exp (-(π * r - a) * τ.im) :=
    (isBigO_expKernel_of_growth r hO).congr_right fun τ ↦ by congr 1; ring
  refine (UpperHalfPlane.integrableOn_mul_I_Ioi_of_isBigO hb (sub_pos.mpr har) hK hKO).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  -- On the imaginary axis, `exp(π i r (t I)) = exp(-π r t)`.
  have he : (π : ℂ) * I * r * (t * I) = -((π : ℂ) * r) * t := by
    linear_combination (π * r * t : ℂ) * I_mul_I
  simp only [expKernel_apply, he]

/-- Deformation of the horizontal segment `[a, b] + i y`, `y > 0`, into the vertical rays above
`a` and `b`, for `F` holomorphic on the upper half-plane with `F = O(exp(-c Im τ))` at `i∞`,
`c > 0`. -/
theorem horizontal_add_vertical_eq_vertical_of_exp_decay {F : ℂ → ℂ} {c y : ℝ} (hc : 0 < c)
    (hy : 0 < y) (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (a b : ℝ) :
    (∫ x in a..b, F (x + y * I)) + I * ∫ t in Ioi y, F (b + t * I) =
      I * ∫ t in Ioi y, F (a + t * I) := by
  have h := horizontal_add_vertical_eq_vertical_of_tendsto_top (f := F)
    (x₁ := a) (x₂ := b) (y := y) (s := ∅) countable_empty ?_ ?_
    (UpperHalfPlane.integrableOn_add_mul_I_Ioi_of_isBigO hy hc hF.continuousOn hO a)
    (UpperHalfPlane.integrableOn_add_mul_I_Ioi_of_isBigO hy hc hF.continuousOn hO b)
    (UpperHalfPlane.tendsto_intervalIntegral_add_mul_I_of_isBigO hc hO a b)
  · simpa only [smul_eq_mul] using h
  · exact hF.continuousOn.mono fun z hz ↦ hy.trans_le hz.2
  · intro z hz
    exact hF.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (hy.trans hz.1.2))

end SphereCeti.Contour
