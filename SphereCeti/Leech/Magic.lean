/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Leech.Minus.Schwartz
public import SphereCeti.Leech.Plus.Schwartz

/-!
# The Leech auxiliary function and its Fourier transform

The auxiliary function of Cohn, Kumar, Miller, Radchenko and Viazovska in dimension 24 is
`g = -(πi/113218560) a - (i/(262080π)) b` (written `f` in their paper), where `a = magicPlus` and
`b = magicMinus` are the radial Schwartz `+1` and `-1` Fourier eigencomponents. This file defines
its squared-norm profile `magicProfile` and the radial Schwartz function
`magic x = magicProfile (‖x‖ ^ 2)` on every real inner product space. In dimension 24 the Fourier
transform fixes `a` and negates `b`, so `𝓕 g = -(πi/113218560) a + (i/(262080π)) b`, the radial
Schwartz function with squared-norm profile `fourierMagicProfile`.

## Main definitions

* `SphereCeti.Leech.magicProfile`, `SphereCeti.Leech.fourierMagicProfile`: the squared-norm
  profiles of `g` and of `𝓕 g`.
* `SphereCeti.Leech.magic`: the auxiliary function `g`.

## Main statements

* `SphereCeti.Leech.magicProfile_def`, `SphereCeti.Leech.fourierMagicProfile_def`,
  `SphereCeti.Leech.magicProfile_apply`, `SphereCeti.Leech.fourierMagicProfile_apply`: the two
  profiles as combinations of the eigencomponent profiles.
* `SphereCeti.Leech.magic_apply`, `SphereCeti.Leech.isRadial_magic`: `g` is radial, with profile
  `magicProfile`.
* `SphereCeti.Leech.magic_eq_smul_magicPlus_sub_smul_magicMinus`: `g` is the stated combination
  of the eigencomponents.
* `SphereCeti.Leech.fourier_magic`, `SphereCeti.Leech.fourier_magic_apply_profile`: in dimension
  24, `𝓕 g = -(πi/113218560) a + (i/(262080π)) b`, with profile `fourierMagicProfile`.

## References

* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, *The sphere packing problem in
  dimension 24*, Annals of Mathematics 185 (2017), 1017–1033, Section 4: the auxiliary function
  is the unnumbered display opening the proof of Theorem 1.1, with the coefficients used here;
  `a` and `b` are constructed in Sections 2 and 3.

## Provenance

The module is adapted from `SphereCeti/E8/Magic.lean` in `thefundamentaltheor3m/SphereCeti` at
commit `33feb841bcb278dbca2dea83a347b54dc6268e7c`, where the same definitions, statements and
proofs are given for Viazovska's auxiliary function `(πi/8640) a - (i/(240π)) b` in dimension `8`.
Here the eigencomponents are the Leech ones, the coefficients are those above and the dimension is
`24`.
-/

public section

open scoped SchwartzMap FourierTransform

namespace SphereCeti.Leech

/-- The squared-norm profile of the Leech auxiliary function. -/
noncomputable def magicProfile : 𝓢(ℝ, ℂ) :=
  (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlusProfile -
    (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinusProfile

/-- The squared-norm profile of the Fourier transform in dimension twenty-four. -/
noncomputable def fourierMagicProfile : 𝓢(ℝ, ℂ) :=
  (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlusProfile +
    (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinusProfile

/-- The profile of `g` is `-(πi/113218560)` times the plus profile minus `i/(262080π)` times the
minus profile. -/
theorem magicProfile_def : magicProfile =
    (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlusProfile -
      (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinusProfile :=
  (rfl)

/-- The profile of `𝓕 g` is `-(πi/113218560)` times the plus profile plus `i/(262080π)` times the
minus profile. -/
theorem fourierMagicProfile_def : fourierMagicProfile =
    (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlusProfile +
      (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinusProfile :=
  (rfl)

/-- Evaluate the profile of `g` through the profiles of the eigencomponents. -/
@[simp]
theorem magicProfile_apply (r : ℝ) : magicProfile r =
    -((Real.pi : ℂ) * Complex.I) / 113218560 * magicPlusProfile r -
      Complex.I / (262080 * (Real.pi : ℂ)) * magicMinusProfile r := by
  simp [magicProfile_def]

/-- Evaluate the profile of `𝓕 g` through the profiles of the eigencomponents. -/
@[simp]
theorem fourierMagicProfile_apply (r : ℝ) : fourierMagicProfile r =
    -((Real.pi : ℂ) * Complex.I) / 113218560 * magicPlusProfile r +
      Complex.I / (262080 * (Real.pi : ℂ)) * magicMinusProfile r := by
  simp [fourierMagicProfile_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Leech auxiliary function, as a radial Schwartz function. -/
noncomputable def magic : 𝓢(E, ℂ) :=
  SchwartzMap.compNormSqCLM ℂ E magicProfile

/-- Evaluate the auxiliary function using its squared-norm profile. -/
@[simp]
theorem magic_apply (x : E) : magic x = magicProfile (‖x‖ ^ 2) :=
  SchwartzMap.compNormSqCLM_apply magicProfile x

/-- The auxiliary function is radial. -/
@[fun_prop]
theorem isRadial_magic : Function.IsRadial (magic (E := E)) :=
  SchwartzMap.isRadial_compNormSqCLM magicProfile

/-- The auxiliary function is `-(πi/113218560) a - (i/(262080π)) b` in terms of the
eigencomponents. -/
theorem magic_eq_smul_magicPlus_sub_smul_magicMinus :
    magic (E := E) = (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlus -
      (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinus := by
  ext x
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension twenty-four the Fourier transform reverses the coefficient of the minus
component. -/
theorem fourier_magic (hE : Module.finrank ℝ E = 24) :
    𝓕 (magic (E := E)) = (-((Real.pi : ℂ) * Complex.I) / 113218560) • magicPlus +
      (Complex.I / (262080 * (Real.pi : ℂ))) • magicMinus := by
  simp only [magic_eq_smul_magicPlus_sub_smul_magicMinus, sub_eq_add_neg,
    FourierTransform.fourier_add, FourierTransform.fourier_neg,
    FourierTransform.fourier_smul, fourier_magicPlus hE, fourier_magicMinus hE,
    smul_neg, neg_neg]

/-- Evaluate the Fourier transform using its distinct squared-norm profile. -/
@[simp]
theorem fourier_magic_apply_profile (hE : Module.finrank ℝ E = 24) (x : E) :
    𝓕 (magic (E := E)) x = fourierMagicProfile (‖x‖ ^ 2) := by
  rw [fourier_magic hE]
  simp

example (x : E) : magic x = magicProfile (‖x‖ ^ 2) := by simp

-- `magicProfile_apply` and `fourierMagicProfile_apply` fire only on an applied profile, and their
-- right-hand sides contain neither `magicProfile` nor `fourierMagicProfile`, so they cannot loop.
-- With `magic_apply`, `magicPlus_apply` and `magicMinus_apply` they evaluate `g` and `𝓕 g`
-- through the eigencomponents.
example (x : E) : magic x = -((Real.pi : ℂ) * Complex.I) / 113218560 * magicPlus x -
    Complex.I / (262080 * (Real.pi : ℂ)) * magicMinus x := by
  simp

example : Function.IsRadial (magic (E := E)) := by fun_prop

example (x : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (magic (E := EuclideanSpace ℝ (Fin 24))) x = fourierMagicProfile (‖x‖ ^ 2) := by
  simp

example (x : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (magic (E := EuclideanSpace ℝ (Fin 24))) x =
      -((Real.pi : ℂ) * Complex.I) / 113218560 * magicPlus x +
        Complex.I / (262080 * (Real.pi : ℂ)) * magicMinus x := by
  simp

end SphereCeti.Leech
