/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.CompNormSq
public import SphereCeti.E8.MinusKernel.Basic
public import SphereCeti.Contour.SixPiece

import SphereCeti.Contour.SchwartzProfile
import SphereCeti.E8.Minus.Eigen
import SphereCeti.E8.MinusKernel.Decay

/-!
# The Schwartz profile of the E8 `-1` eigencomponent

Viazovska's `-1` Fourier eigenfunction `b` in dimension 8 is the six-piece contour component of
the kernels `ψ_T`, `ψ_T`, `-2 ψ_I` and `-2 ψ_S`, whose eigenvalue is
`SphereCeti.E8.fourier_sixPiece_minus`. This file constructs a Schwartz profile
`magicMinusProfile : 𝓢(ℝ, ℂ)` whose value at every `r ≥ 0` is that contour integral with
parameter `r`. Hence `magicMinus x = magicMinusProfile (‖x‖ ^ 2)` is a radial Schwartz function
on every real inner product space, equal to the six-piece component, and in dimension 8 it is a
`-1` eigenfunction of the Fourier transform on Schwartz space.

## Main statements

* `SphereCeti.E8.magicMinusProfile`, `SphereCeti.E8.magicMinusProfile_eq_contour`: the profile
  and its contour formula at nonnegative parameters.
* `SphereCeti.E8.magicMinus`, `SphereCeti.E8.magicMinus_apply`,
  `SphereCeti.E8.isRadial_magicMinus`: the radial Schwartz function.
* `SphereCeti.E8.magicMinus_eq_sixPieceComponent`: it is the six-piece component.
* `SphereCeti.E8.fourier_magicMinus`: `𝓕 magicMinus = -magicMinus` in dimension 8.

## Construction

Since `ψ_I(z) = ψ_S(-1/z) z²` and `ψ_T(z) = ψ_S(-1/(z ± 1)) (z ± 1)²`, the four kernels are those
of `SphereCeti.Contour.schwartzProfileOfIsBigO` for `ψ_S`, with inversion power two and ray
coefficient `-2`; the decay `ψ_S = O(exp(-π Im τ))` at `i∞` is `SphereCeti.E8.isBigO_psiSExt`.

## References

* M. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017),
  991–1015, Section 4: the `-1` eigenfunction `b` is (52), with ray coefficient `-2`.

## Provenance

The contour decomposition and cutoff strategy are adapted from
`SpherePacking/MagicFunction/b/Schwartz/Basic.lean` in `thefundamentaltheor3m/Sphere-Packing-Lean`
at commit `01f23eccf963c50250c9e48dd103e8cc88c36f85` (Sidharth Hariharan, Apache-2.0). Here they
are carried out once for all decaying kernels in `SphereCeti/Contour/SchwartzProfile.lean`, of
which this profile is the instance for `ψ_S`.
-/

public section

open scoped SchwartzMap FourierTransform

namespace SphereCeti.E8

/-- A one-variable Schwartz profile of the E8 `-1` Fourier eigencomponent. Its nonnegative
values are the six-piece contour integral; the extension at negative arguments is immaterial
when the profile is composed with squared norm. -/
noncomputable def magicMinusProfile : 𝓢(ℝ, ℂ) :=
  Contour.schwartzProfileOfIsBigO 2 (-2) Real.pi_pos continuousOn_psiSExt isBigO_psiSExt

/-- At a nonnegative profile parameter, the Schwartz profile is exactly the prescribed
six-piece contour integral, including the negative ray coefficient. -/
theorem magicMinusProfile_eq_contour {r : ℝ} (hr : 0 ≤ r) :
    magicMinusProfile r = Contour.leftLegs (Contour.expKernel minusKernelLeft r) +
      Contour.rightLegs (Contour.expKernel minusKernelRight r) +
      Contour.centralLeg (Contour.expKernel minusKernelCentral r) +
      Contour.verticalRay (Contour.expKernel minusKernelRay r) := by
  rw [funext minusKernelLeft_eq_psiSExt, funext minusKernelRight_eq_psiSExt,
    funext minusKernelCentral_eq_psiSExt, funext minusKernelRay_def]
  exact Contour.schwartzProfileOfIsBigO_eq_contour 2 (-2) Real.pi_pos continuousOn_psiSExt
    isBigO_psiSExt hr

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The E8 minus component as a radial Schwartz function on a real inner product space. -/
noncomputable def magicMinus : 𝓢(E, ℂ) :=
  SchwartzMap.compNormSqCLM ℂ E magicMinusProfile

/-- The radial minus component evaluates the Schwartz profile at squared norm. -/
@[simp]
theorem magicMinus_apply (x : E) : magicMinus x = magicMinusProfile (‖x‖ ^ 2) :=
  SchwartzMap.compNormSqCLM_apply magicMinusProfile x

/-- The minus component is radial in every real inner product space. -/
@[fun_prop]
theorem isRadial_magicMinus : Function.IsRadial (magicMinus (E := E)) :=
  SchwartzMap.isRadial_compNormSqCLM magicMinusProfile

/-- The Schwartz minus component has exactly the prescribed six-piece contour presentation. -/
theorem magicMinus_eq_sixPieceComponent (x : E) :
    magicMinus x = Contour.sixPieceComponent minusKernelLeft minusKernelRight
      minusKernelCentral minusKernelRay x := by
  rw [magicMinus_apply, Contour.sixPieceComponent_def]
  exact magicMinusProfile_eq_contour (sq_nonneg ‖x‖)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension eight, the Schwartz minus component is a `-1` Fourier eigenfunction. -/
@[simp]
theorem fourier_magicMinus (hE : Module.finrank ℝ E = 8) :
    𝓕 (magicMinus (E := E)) = -magicMinus := by
  have heq : (magicMinus : E → ℂ) = Contour.sixPieceComponent minusKernelLeft minusKernelRight
      minusKernelCentral minusKernelRay := funext magicMinus_eq_sixPieceComponent
  ext x
  rw [SchwartzMap.fourier_coe, neg_apply, heq, fourier_sixPiece_minus hE]

example (x : E) : magicMinus x = magicMinusProfile (‖x‖ ^ 2) := by simp

/-- `simp` removes the Fourier transform from the minus component, given the dimension. -/
example (hE : Module.finrank ℝ E = 8) : 𝓕 (magicMinus (E := E)) = -magicMinus := by simp [hE]

example : Function.IsRadial (magicMinus (E := E)) := by fun_prop

end Radial

end SphereCeti.E8
