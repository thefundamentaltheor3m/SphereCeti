/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.E8.Minus.Schwartz
public import SphereCeti.E8.Plus.Schwartz

/-!
# The E8 auxiliary function and its Fourier transform

Viazovska's auxiliary function in dimension 8 is `g = (πi/8640) a - (i/(240π)) b`, where
`a = magicPlus` and `b = magicMinus` are the radial Schwartz `+1` and `-1` Fourier
eigencomponents. This file defines its squared-norm profile `magicProfile` and the radial
Schwartz function `magic x = magicProfile (‖x‖ ^ 2)` on every real inner product space. In
dimension 8 the Fourier transform fixes `a` and negates `b`, so `𝓕 g = (πi/8640) a + (i/(240π)) b`,
the radial Schwartz function with squared-norm profile `fourierMagicProfile`.

## Main definitions

* `SphereCeti.E8.magicProfile`, `SphereCeti.E8.fourierMagicProfile`: the squared-norm profiles of
  `g` and of `𝓕 g`.
* `SphereCeti.E8.magic`: the auxiliary function `g`.

## Main statements

* `SphereCeti.E8.magicProfile_def`, `SphereCeti.E8.fourierMagicProfile_def`,
  `SphereCeti.E8.magicProfile_apply`, `SphereCeti.E8.fourierMagicProfile_apply`: the two profiles
  as combinations of the eigencomponent profiles.
* `SphereCeti.E8.magic_apply`, `SphereCeti.E8.isRadial_magic`: `g` is radial, with profile
  `magicProfile`.
* `SphereCeti.E8.magic_eq_smul_magicPlus_sub_smul_magicMinus`: `g` is the stated combination of
  the eigencomponents.
* `SphereCeti.E8.fourier_magic`, `SphereCeti.E8.fourier_magic_apply_profile`: in dimension 8,
  `𝓕 g = (πi/8640) a + (i/(240π)) b`, with profile `fourierMagicProfile`.

## Sign convention

Theorem 4 of Viazovska's paper prints `+` before the `b` term, consistently with its (58) but not
with (52)–(53). For `r > √2`, (53) gives the `ψ_I` integral in `b` the prefactor
`-4i sin²(πr²/2)`; multiplied by `-i/(240π)` this is `-sin²(πr²/2)/(60π)`, which is exactly the
`ψ_I` coefficient `(π/2160)(-36/π²)` of `A(t)` in (62). So `-` is the sign that makes `g` the
function of (62), with `g ≤ 0` beyond `√2`; with `b` fixed, the other sign gives `𝓕 g`.
Sphere-Packing-Lean pull request #504 makes the same correction.

## References

* M. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017),
  991–1015, Section 4: Theorem 4 and equations (52), (53), (58) and (62).
-/

public section

open scoped SchwartzMap FourierTransform

namespace SphereCeti.E8

/-- The squared-norm profile of Viazovska's auxiliary function. -/
noncomputable def magicProfile : 𝓢(ℝ, ℂ) :=
  (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlusProfile -
    (Complex.I / (240 * (Real.pi : ℂ))) • magicMinusProfile

/-- The squared-norm profile of the Fourier transform in dimension eight. -/
noncomputable def fourierMagicProfile : 𝓢(ℝ, ℂ) :=
  (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlusProfile +
    (Complex.I / (240 * (Real.pi : ℂ))) • magicMinusProfile

/-- The profile of `g` is `(πi/8640)` times the plus profile minus `i/(240π)` times the minus
profile. -/
theorem magicProfile_def : magicProfile =
    (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlusProfile -
      (Complex.I / (240 * (Real.pi : ℂ))) • magicMinusProfile :=
  (rfl)

/-- The profile of `𝓕 g` is `(πi/8640)` times the plus profile plus `i/(240π)` times the minus
profile. -/
theorem fourierMagicProfile_def : fourierMagicProfile =
    (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlusProfile +
      (Complex.I / (240 * (Real.pi : ℂ))) • magicMinusProfile :=
  (rfl)

/-- Evaluate the profile of `g` through the profiles of the eigencomponents. -/
@[simp]
theorem magicProfile_apply (r : ℝ) : magicProfile r =
    (Real.pi : ℂ) * Complex.I / 8640 * magicPlusProfile r -
      Complex.I / (240 * (Real.pi : ℂ)) * magicMinusProfile r := by
  simp [magicProfile_def]

/-- Evaluate the profile of `𝓕 g` through the profiles of the eigencomponents. -/
@[simp]
theorem fourierMagicProfile_apply (r : ℝ) : fourierMagicProfile r =
    (Real.pi : ℂ) * Complex.I / 8640 * magicPlusProfile r +
      Complex.I / (240 * (Real.pi : ℂ)) * magicMinusProfile r := by
  simp [fourierMagicProfile_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The E8 auxiliary function, as a radial Schwartz function. -/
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

/-- The auxiliary function is `(πi/8640) a - (i/(240π)) b` in terms of the eigencomponents. -/
theorem magic_eq_smul_magicPlus_sub_smul_magicMinus :
    magic (E := E) = (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlus -
      (Complex.I / (240 * (Real.pi : ℂ))) • magicMinus := by
  ext x
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension eight the Fourier transform reverses the coefficient of the minus component. -/
theorem fourier_magic (hE : Module.finrank ℝ E = 8) :
    𝓕 (magic (E := E)) = (((Real.pi : ℂ) * Complex.I) / 8640) • magicPlus +
      (Complex.I / (240 * (Real.pi : ℂ))) • magicMinus := by
  simp only [magic_eq_smul_magicPlus_sub_smul_magicMinus, sub_eq_add_neg,
    FourierTransform.fourier_add, FourierTransform.fourier_neg,
    FourierTransform.fourier_smul, fourier_magicPlus hE, fourier_magicMinus hE,
    smul_neg, neg_neg]

/-- Evaluate the Fourier transform using its distinct squared-norm profile. -/
@[simp]
theorem fourier_magic_apply_profile (hE : Module.finrank ℝ E = 8) (x : E) :
    𝓕 (magic (E := E)) x = fourierMagicProfile (‖x‖ ^ 2) := by
  rw [fourier_magic hE]
  simp

example (x : E) : magic x = magicProfile (‖x‖ ^ 2) := by simp

-- `magicProfile_apply` and `fourierMagicProfile_apply` fire only on an applied profile, and their
-- right-hand sides contain neither `magicProfile` nor `fourierMagicProfile`, so they cannot loop.
-- With `magic_apply`, `magicPlus_apply` and `magicMinus_apply` they evaluate `g` and `𝓕 g`
-- through the eigencomponents.
example (x : E) : magic x = (Real.pi : ℂ) * Complex.I / 8640 * magicPlus x -
    Complex.I / (240 * (Real.pi : ℂ)) * magicMinus x := by
  simp

example : Function.IsRadial (magic (E := E)) := by fun_prop

example (x : EuclideanSpace ℝ (Fin 8)) :
    𝓕 (magic (E := EuclideanSpace ℝ (Fin 8))) x = fourierMagicProfile (‖x‖ ^ 2) := by
  simp

example (x : EuclideanSpace ℝ (Fin 8)) :
    𝓕 (magic (E := EuclideanSpace ℝ (Fin 8))) x =
      (Real.pi : ℂ) * Complex.I / 8640 * magicPlus x +
        Complex.I / (240 * (Real.pi : ℂ)) * magicMinus x := by
  simp

end SphereCeti.E8
