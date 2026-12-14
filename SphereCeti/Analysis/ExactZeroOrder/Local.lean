/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.ExactZeroOrder

import TauCeti.Topology.Algebra.Module.LocalFactorization

/-!
# Local properties of exact zero orders

A function with an exact zero order at a point is continuous there and is nonzero on a
punctured neighborhood. The order is unique, so two local power factorizations with continuous
nonvanishing cofactors cannot assign different multiplicities to the same function.

## Source

The uniqueness theorem applies `TauCeti.eq_of_eventually_sub_pow_smul_eq` from
`TauCetiProject/TauCeti@83769e442d55cda9d85b3927a93b286831c595ff`, file
`TauCeti/Analysis/Normed/Module/LocalFactorization.lean` (Apache-2.0).
The continuity and isolation arguments follow the local-factorization arguments in
`TauCeti/Analysis/Complex/ContinuousLog/ArgumentPrinciple.lean` at the same commit.
The original license and author credit are retained.  At the current pin
`TauCetiProject/TauCeti@e0c9948c9a026d0ec4127fb1b9869c43aac2c83c` the theorem is
`ContinuousAt.eq_of_eventually_sub_pow_smul_eq`, in
`TauCeti/Topology/Algebra/Module/LocalFactorization.lean` (TauCeti `a47b973`, #49963), with the
factorizations assumed only on a punctured neighborhood.
-/

public section

open Filter
open scoped Topology

namespace SphereCeti

/-- A local power factorization with a continuous cofactor gives continuity at its center. -/
theorem HasExactZeroOrder.continuousAt {f : ℝ → ℂ} {a : ℝ} {m : ℕ}
    (hf : HasExactZeroOrder f a m) : ContinuousAt f a := by
  obtain ⟨u, hu, -, hfu⟩ := hasExactZeroOrder_iff.mp hf
  have hc : ContinuousAt (fun x : ℝ => (x - a : ℂ) ^ m * u x) a :=
    ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).pow m).mul hu
  exact hc.congr_of_eventuallyEq hfu

/-- A function with an exact zero order is nonzero on a punctured neighborhood of the center. -/
theorem HasExactZeroOrder.eventually_ne_zero {f : ℝ → ℂ} {a : ℝ} {m : ℕ}
    (hf : HasExactZeroOrder f a m) : ∀ᶠ x in 𝓝[≠] a, f x ≠ 0 := by
  obtain ⟨u, hu, hua, hfu⟩ := hasExactZeroOrder_iff.mp hf
  filter_upwards [nhdsWithin_le_nhds (hu.eventually_ne hua),
    nhdsWithin_le_nhds hfu, self_mem_nhdsWithin] with x hux hfx hxa
  have hxa' : (x - a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hxa
  rw [hfx]
  exact mul_ne_zero (pow_ne_zero m hxa') hux

/-- Two exact zero orders of the same function at the same point agree. -/
theorem HasExactZeroOrder.unique {f : ℝ → ℂ} {a : ℝ} {m n : ℕ}
    (hf : HasExactZeroOrder f a m) (hf' : HasExactZeroOrder f a n) : m = n := by
  obtain ⟨u, hu, hua, hfu⟩ := hasExactZeroOrder_iff.mp hf
  obtain ⟨v, hv, hva, hfv⟩ := hasExactZeroOrder_iff.mp hf'
  apply ContinuousAt.eq_of_eventually_sub_pow_smul_eq hu hua hv hva
  refine nhdsWithin_le_nhds ?_
  filter_upwards [hfu, hfv] with x hfx hfx'
  simpa only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_sub] using hfx.symm.trans hfx'

end SphereCeti
