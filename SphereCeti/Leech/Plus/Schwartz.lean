/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.CompNormSq
public import SphereCeti.Leech.PlusKernels.Basic
public import SphereCeti.Contour.SixPiece

import SphereCeti.Contour.SchwartzProfile
import SphereCeti.Leech.Plus.Eigen

/-!
# The Schwartz profile of the Leech `+1` eigencomponent

The `+1` Fourier eigenfunction `a` of Cohn, Kumar, Miller, Radchenko and Viazovska in dimension 24
is the six-piece contour component of the kernels `φ(-1/(z+1)) (z+1)¹⁰`, `φ(-1/(z-1)) (z-1)¹⁰`,
`-2 φ(-1/z) z¹⁰` and `2 φ(z)`, whose eigenvalue is `SphereCeti.Leech.fourier_sixPiece_plus`.
Since `φ = O(exp(-2π Im τ))` at `i∞` (`SphereCeti.Leech.isBigO_varphiExt`), the inversion power
ten and the ray coefficient `2` give a Schwartz profile `magicPlusProfile : 𝓢(ℝ, ℂ)` whose value at
every `r ≥ 0` is that contour integral with parameter `r`
(`SphereCeti.Contour.schwartzProfileOfIsBigO`). Hence `magicPlus x = magicPlusProfile (‖x‖ ^ 2)`
is a radial Schwartz function on every real inner product space, equal to the six-piece
component, and in dimension 24 it is fixed by the Fourier transform on Schwartz space.

## Main statements

* `SphereCeti.Leech.magicPlusProfile`, `SphereCeti.Leech.magicPlusProfile_eq_contour`: the
  profile and its contour formula at nonnegative parameters.
* `SphereCeti.Leech.magicPlus`, `SphereCeti.Leech.magicPlus_apply`,
  `SphereCeti.Leech.isRadial_magicPlus`: the radial Schwartz function.
* `SphereCeti.Leech.magicPlus_eq_sixPieceComponent`: it is the six-piece component.
* `SphereCeti.Leech.fourier_magicPlus`: `𝓕 magicPlus = magicPlus` in dimension 24.

## References

* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, *The sphere packing problem in
  dimension 24*, Annals of Mathematics 185 (2017), 1017–1033, Section 2, where the `+1`
  eigenfunction `a` is this contour integral.

## Provenance

The module is adapted from `SphereCeti/E8/Plus/Schwartz.lean` in
`thefundamentaltheor3m/SphereCeti` at commit `33feb841bcb278dbca2dea83a347b54dc6268e7c`, where the
same statements and proofs are given for the E8 `+1` kernels, built from `φ₀` with inversion
power two, in dimension `8`. Here the kernels are built from the Leech `φ`, the inversion power is
ten and the dimension is `24`.
-/

public section

open scoped SchwartzMap FourierTransform

namespace SphereCeti.Leech

/-- A one-variable Schwartz profile of the Leech `+1` Fourier eigencomponent. Its nonnegative
values are the six-piece contour integral; the extension at negative arguments is immaterial
when the profile is composed with squared norm. -/
noncomputable def magicPlusProfile : 𝓢(ℝ, ℂ) :=
  Contour.schwartzProfileOfIsBigO 10 2 Real.two_pi_pos continuousOn_varphiExt isBigO_varphiExt

/-- At a nonnegative profile parameter, the Schwartz profile is exactly the prescribed six-piece
contour integral. -/
theorem magicPlusProfile_eq_contour {r : ℝ} (hr : 0 ≤ r) :
    magicPlusProfile r = Contour.leftLegs (Contour.expKernel plusKernelLeft r) +
      Contour.rightLegs (Contour.expKernel plusKernelRight r) +
      Contour.centralLeg (Contour.expKernel plusKernelCentral r) +
      Contour.verticalRay (Contour.expKernel plusKernelRay r) := by
  unfold magicPlusProfile
  rw [funext plusKernelLeft_def, funext plusKernelRight_def,
    funext plusKernelCentral_def, funext plusKernelRay_def]
  exact Contour.schwartzProfileOfIsBigO_eq_contour 10 2 Real.two_pi_pos
    continuousOn_varphiExt isBigO_varphiExt hr

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Leech plus component as a radial Schwartz function on a real inner product space. -/
noncomputable def magicPlus : 𝓢(E, ℂ) :=
  SchwartzMap.compNormSqCLM ℂ E magicPlusProfile

/-- The radial plus component evaluates the Schwartz profile at squared norm. -/
@[simp]
theorem magicPlus_apply (x : E) : magicPlus x = magicPlusProfile (‖x‖ ^ 2) :=
  SchwartzMap.compNormSqCLM_apply magicPlusProfile x

/-- The plus component is radial in every real inner product space. -/
@[fun_prop]
theorem isRadial_magicPlus : Function.IsRadial (magicPlus (E := E)) :=
  SchwartzMap.isRadial_compNormSqCLM magicPlusProfile

/-- The Schwartz plus component has exactly the prescribed six-piece contour presentation. -/
theorem magicPlus_eq_sixPieceComponent (x : E) :
    magicPlus x = Contour.sixPieceComponent plusKernelLeft plusKernelRight
      plusKernelCentral plusKernelRay x := by
  rw [magicPlus_apply, Contour.sixPieceComponent_def]
  exact magicPlusProfile_eq_contour (sq_nonneg ‖x‖)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension twenty-four, the Schwartz plus component is fixed by the Fourier transform. -/
@[simp]
theorem fourier_magicPlus (hE : Module.finrank ℝ E = 24) :
    𝓕 (magicPlus (E := E)) = magicPlus := by
  have heq : (magicPlus : E → ℂ) = Contour.sixPieceComponent plusKernelLeft plusKernelRight
      plusKernelCentral plusKernelRay := funext magicPlus_eq_sixPieceComponent
  apply DFunLike.coe_injective
  rw [SchwartzMap.fourier_coe, heq, fourier_sixPiece_plus hE]

example (x : E) : magicPlus x = magicPlusProfile (‖x‖ ^ 2) := by simp

/-- `simp` removes the Fourier transform from the plus component, given the dimension. -/
example (hE : Module.finrank ℝ E = 24) : 𝓕 (magicPlus (E := E)) = magicPlus := by simp [hE]

example : Function.IsRadial (magicPlus (E := E)) := by fun_prop

end Radial

end SphereCeti.Leech
