/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Asymptotics.Basic
import SphereCeti.Analysis.SpecialFunctions.Exp

/-!
# Schwartz functions from exponential derivative bounds

A smooth function is Schwartz if every iterated derivative has exponential decay outside
compact sets. Each derivative may have its own positive decay rate. The construction works
on any real normed space, without a finite-dimensionality assumption.

Since an exponential bound dominates every polynomial weight at once, a single exponential
estimate for each derivative suffices to package a smooth function as a Schwartz map; no
separate bound for each polynomial weight needs to be supplied.
-/

public section

open Filter Topology Asymptotics
open scoped ContDiff SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct a Schwartz function from exponential cocompact bounds on every derivative.
The positive exponential rate is allowed to depend on the derivative order. -/
noncomputable def mkOfExponentialDecay (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (iteratedFDeriv ℝ n f) =O[cocompact E] (fun x => Real.exp (-b * ‖x‖))) : 𝓢(E, F) :=
  mkOfCocompact f smooth fun k n => by
    obtain ⟨b, hb, hdecay⟩ := decay n
    obtain ⟨C, hC, hbound⟩ := hdecay.exists_nonneg
    refine ⟨C * ((k.factorial : ℝ) / b ^ k), ?_⟩
    filter_upwards [hbound.bound] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hx
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ ‖x‖ ^ k * (C * Real.exp (-b * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hx (pow_nonneg (norm_nonneg x) k)
      _ = C * (‖x‖ ^ k * Real.exp (-b * ‖x‖)) := by ring
      _ ≤ C * ((k.factorial : ℝ) / b ^ k) :=
        mul_le_mul_of_nonneg_left
          (Real.pow_mul_exp_neg_mul_le_factorial_div_pow hb (norm_nonneg x) k) hC

/-- Evaluation of a Schwartz function constructed from exponential derivative bounds. -/
@[simp]
theorem mkOfExponentialDecay_apply (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (iteratedFDeriv ℝ n f) =O[cocompact E] (fun x => Real.exp (-b * ‖x‖))) (x : E) :
    mkOfExponentialDecay f smooth decay x = f x := by
  unfold mkOfExponentialDecay
  exact mkOfCocompact_apply _ _ _ x

-- The evaluation rule works inside another function without exposing decay witnesses.
example {G : Type*} (h : F → G) (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      (iteratedFDeriv ℝ n f) =O[cocompact E] (fun x => Real.exp (-b * ‖x‖))) (x : E) :
    h (mkOfExponentialDecay f smooth decay x) = h (f x) := by simp

end SchwartzMap
