/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.Basic

import SphereCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Schwartz functions from square-root exponential derivative bounds

Decay of the form `exp (-b √‖x‖)` dominates every polynomial weight. Thus a smooth function
whose iterated derivatives satisfy such cocompact bounds is Schwartz. Each derivative may
have its own positive rate, and the domain need not be finite dimensional.

These bounds arise for Laplace profiles with a cusp factor `exp (-a/t)`: balancing it against
`exp (-r t)` produces decay in `√r`. The statement assumes smoothness of the function, not of
the square-root majorant at the origin.

## Provenance

The definition `mkOfSqrtExponentialDecay`, its evaluation lemma `mkOfSqrtExponentialDecay_apply`
and the closing example are adapted from `SchwartzMap.mkOfExponentialDecay`,
`SchwartzMap.mkOfExponentialDecay_apply` and the example after it in
`thefundamentaltheor3m/SphereCeti` at commit `fdaf74e25f88f473b1c130163955687325769928`, file
`SphereCeti/Analysis/Distribution/SchwartzSpace/ExponentialDecay.lean`.  Here the majorant
`exp (-b ‖x‖)` becomes `exp (-b √‖x‖)`, so the polynomial weight `‖x‖ ^ k` is absorbed by
`Real.pow_mul_exp_neg_mul_sqrt_le_factorial_div_pow`, with constant `(2 * k) ! / b ^ (2 * k)` in
place of `k ! / b ^ k`.
-/

public section

open Filter Topology Asymptotics
open scoped ContDiff SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct a Schwartz function from square-root exponential cocompact bounds on all
iterated derivatives. The positive rate may depend on the derivative order. -/
noncomputable def mkOfSqrtExponentialDecay (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (iteratedFDeriv ℝ n f) =O[cocompact E] (fun x ↦ Real.exp (-b * Real.sqrt ‖x‖))) :
    𝓢(E, F) :=
  mkOfCocompact f smooth fun k n ↦ by
    obtain ⟨b, hb, hdecay⟩ := decay n
    obtain ⟨C, hC, hbound⟩ := hdecay.exists_nonneg
    refine ⟨C * (((2 * k).factorial : ℝ) / b ^ (2 * k)), ?_⟩
    filter_upwards [hbound.bound] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hx
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤
          ‖x‖ ^ k * (C * Real.exp (-b * Real.sqrt ‖x‖)) :=
        mul_le_mul_of_nonneg_left hx (pow_nonneg (norm_nonneg x) k)
      _ = C * (‖x‖ ^ k * Real.exp (-b * Real.sqrt ‖x‖)) := by ring
      _ ≤ C * (((2 * k).factorial : ℝ) / b ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left
          (Real.pow_mul_exp_neg_mul_sqrt_le_factorial_div_pow hb (norm_nonneg x) k) hC

/-- Evaluation of the Schwartz function constructed from square-root exponential bounds. -/
@[simp]
theorem mkOfSqrtExponentialDecay_apply (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (iteratedFDeriv ℝ n f) =O[cocompact E] (fun x ↦ Real.exp (-b * Real.sqrt ‖x‖))) (x : E) :
    mkOfSqrtExponentialDecay f smooth decay x = f x := by
  unfold mkOfSqrtExponentialDecay
  exact mkOfCocompact_apply _ _ _ x

example {G : Type*} (h : F → G) (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (iteratedFDeriv ℝ n f) =O[cocompact E] (fun x ↦ Real.exp (-b * Real.sqrt ‖x‖))) (x : E) :
    h (mkOfSqrtExponentialDecay f smooth decay x) = h (f x) := by simp

end SchwartzMap
