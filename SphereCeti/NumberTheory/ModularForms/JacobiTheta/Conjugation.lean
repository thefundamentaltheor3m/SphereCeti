/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Reality of the Jacobi theta function on the imaginary axis

Conjugation reflects the upper half-plane by `τ ↦ -conj τ`, which fixes the imaginary axis.
For a real first argument, Mathlib's two-variable conjugation identity `jacobiTheta₂_conj`
therefore shows that the theta function is real on the imaginary axis. This supports reality
arguments for theta-based contour kernels.
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti

/-- A real first argument and a purely imaginary modulus give a real theta value. -/
@[simp]
theorem jacobiTheta₂_im_eq_zero (z t : ℝ) : (jacobiTheta₂ z (I * t)).im = 0 := by
  have h := jacobiTheta₂_conj (z : ℂ) (I * t)
  simp only [conj_ofReal, map_mul, conj_I, neg_mul, neg_neg] at h
  exact Complex.conj_eq_iff_im.mp h

-- Simplification removes the imaginary part of a theta value on the imaginary axis.
example (z t : ℝ) (w : ℂ) : (jacobiTheta₂ z (I * t) + w).im = w.im := by
  simp

-- The alternating theta series on the imaginary axis is covered at z = 1/2.
example (t : ℝ) : (jacobiTheta₂ (1 / 2) (I * t)).im = 0 := by
  simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using jacobiTheta₂_im_eq_zero (1 / 2) t

end TauCeti
