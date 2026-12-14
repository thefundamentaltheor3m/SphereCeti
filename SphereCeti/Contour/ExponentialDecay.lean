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
`O(exp((a - π r) Im τ))`.  For `a < π r` it therefore decays exponentially, and if `F` is
holomorphic on the upper half-plane, the integral of the kernel along a horizontal segment
`[x₁, x₂] + i y` with `y > 0` can be deformed into the two vertical rays above its endpoints.

This moves the horizontal legs of the six-piece contour to vertical rays wherever the kernel
decays at `i∞`, as in the range where a Laplace representation converges.

## Main statements

* `SphereCeti.Contour.isBigO_expKernel_of_growth`: `expKernel F r = O(exp((a - π r) Im τ))`.
* `SphereCeti.Contour.horizontal_add_vertical_eq_vertical_of_exp_decay`: the deformation of a
  horizontal segment into two vertical rays for holomorphic `F = O(exp(-c Im τ))`, `c > 0`.
-/

public section

open Complex Filter Asymptotics MeasureTheory Set
open UpperHalfPlane (atImInfty)
open scoped Real Topology UpperHalfPlane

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

/-- Deformation of the horizontal segment `[a, b] + i y`, `y > 0`, into the vertical rays above
`a` and `b`, for `F` holomorphic on the upper half-plane with `F = O(exp(-c Im τ))` at `i∞`,
`c > 0`. -/
theorem horizontal_add_vertical_eq_vertical_of_exp_decay {F : ℂ → ℂ} {c y : ℝ} (hc : 0 < c)
    (hy : 0 < y) (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hO : (fun τ : ℍ ↦ F τ) =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) (a b : ℝ) :
    (∫ x in a..b, F (x + y * I)) + I * ∫ t in Ioi y, F (b + t * I) =
      I * ∫ t in Ioi y, F (a + t * I) := by
  -- The decay makes both vertical rays integrable and `F` tend to zero as `Im z → ∞`, so the
  -- horizontal integrals at height `t` tend to zero as `t → ∞` and the half-infinite rectangle
  -- above the segment contributes zero.
  have hexp : Tendsto (fun τ : ℍ ↦ Real.exp (-c * τ.im)) atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hlim : Tendsto F (comap im atTop) (𝓝 0) := by
    refine ((hO.trans_tendsto hexp).comp UpperHalfPlane.tendsto_comap_im_ofComplex).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop 0)] with z hz
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have h := horizontal_add_vertical_eq_vertical_of_tendsto_top (f := F)
    (x₁ := a) (x₂ := b) (y := y) (s := ∅) countable_empty ?_ ?_
    (UpperHalfPlane.integrableOn_add_mul_I_Ioi_of_isBigO hy hc hF.continuousOn hO a)
    (UpperHalfPlane.integrableOn_add_mul_I_Ioi_of_isBigO hy hc hF.continuousOn hO b)
    (tendsto_integral_atTop_nhds_zero_of_tendsto_im_atTop_nhds_zero (hlim.mono_left inf_le_left))
  · simpa only [smul_eq_mul] using h
  · exact hF.continuousOn.mono fun z hz ↦ hy.trans_le hz.2
  · intro z hz
    exact hF.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (hy.trans hz.1.2))

end SphereCeti.Contour
