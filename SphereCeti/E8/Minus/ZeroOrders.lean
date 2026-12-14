/-
Copyright (c) 2026 Bakhyt Momunov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.ExactZeroOrder
public import SphereCeti.E8.Minus.Zeros

import SphereCeti.Analysis.Complex.Laplace.Tail
import SphereCeti.Analysis.ExactZeroOrder.Sine
import SphereCeti.E8.MinusKernel.Holomorphic

/-!
# Exact double zeros of the E8 minus profile above the first shell

For `r > 2` the E8 minus profile is `-4 i sin²(π r / 2)` times the Laplace cofactor
`SphereCeti.E8.minusLaplaceCofactor r`.  Near a squared radius `r > 2`, the integrand at `r` is
dominated by the integrable integrand at a smaller squared radius `s ∈ (2, r)`, so the cofactor is
continuous on `(2, ∞)` (Mathlib's `continuousAt_of_dominated`).  Being nonzero there, it preserves
the exact double zeros of `sin²(π r / 2)` at the squared radii `2n`, `n ≥ 2`, which come with
quantitative quadratic lower bounds.

The zero orders are in the squared-norm variable `r`, not in the radius.  They concern the minus
component alone; the first shell `r = 2` and the assembled auxiliary function need separate
arguments.

## Main statements

* `SphereCeti.E8.continuousAt_minusLaplaceCofactor`: the cofactor is continuous on `(2, ∞)`.
* `SphereCeti.E8.magicMinusProfile_hasExactZeroOrder`: every squared radius `2n`, `n ≥ 2`, is an
  exact double zero of the minus profile.

## References

* M. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017),
  991–1015, Section 4, equation (53): the Laplace representation of the minus component.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SphereCeti.E8

/-- The Laplace cofactor varies continuously strictly inside its convergence range. -/
theorem continuousAt_minusLaplaceCofactor {r : ℝ} (hr : 2 < r) :
    ContinuousAt minusLaplaceCofactor r := by
  -- The cofactor is a Laplace transform in `r`, and the integrable weight at any squared radius
  -- `s ∈ (2, r)` makes it differentiable at `r`.
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hf : AEStronglyMeasurable (fun t : ℝ ↦ psiIExt (t * I)) (volume.restrict (Ioi 0)) :=
    (continuousOn_psiIExt.comp (s := Ioi 0) (by fun_prop) fun t (ht : 0 < t) ↦ by
      simpa using ht).aestronglyMeasurable measurableSet_Ioi
  have hw : IntegrableOn (fun t : ℝ ↦ ‖psiIExt (t * I)‖ * Real.exp (-(π * s) * t)) (Ioi 0) := by
    simpa [IntegrableOn, norm_exp] using (integrableOn_psiIExt_mul_exp_Ioi hs).norm
  have h := TauCeti.hasDerivAt_integral_Ioi_pow_mul_cexp_neg_mul_real hf hw (π : ℂ) 0
    (r := r) (by simpa using mul_lt_mul_of_pos_left hsr Real.pi_pos)
  simp only [pow_zero, one_mul] at h
  rw [funext minusLaplaceCofactor_eq_integral]
  exact h.continuousAt

/-- Every later even shell is an exact double zero of the E8 minus profile.
The argument is in the squared-norm variable, not the radius. -/
theorem magicMinusProfile_hasExactZeroOrder (n : ℕ) (hn : 2 ≤ n) :
    HasExactZeroOrder magicMinusProfile (2 * (n : ℝ)) 2 := by
  have ha : (2 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 < 2 * n)
  have hs : HasExactZeroOrder (fun r : ℝ ↦ (Real.sin (π * r / 2) : ℂ) ^ 2)
      (2 * (n : ℝ)) 2 := by
    simpa using hasExactZeroOrder_sin_pi_mul_div_two_sq (n : ℤ)
  have hg : ContinuousAt (fun r : ℝ ↦ (-4 * I : ℂ) * minusLaplaceCofactor r)
      (2 * (n : ℝ)) := continuousAt_const.mul (continuousAt_minusLaplaceCofactor ha)
  have hgn : (-4 * I : ℂ) * minusLaplaceCofactor (2 * (n : ℝ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (minusLaplaceCofactor_ne_zero ha)
  obtain ⟨g, hgc, hga, hfactor⟩ :=
    hasExactZeroOrder_iff.mp (hs.mul_continuousAt hg hgn)
  apply hasExactZeroOrder_iff.mpr
  refine ⟨g, hgc, hga, ?_⟩
  filter_upwards [hfactor, lt_mem_nhds ha] with r hrf hr
  rw [magicMinusProfile_eq_laplace hr, ← minusLaplaceCofactor_eq_integral]
  convert hrf using 1; push_cast; ring

example (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝 (2 * (n : ℝ)),
      c * |r - 2 * (n : ℝ)| ^ 2 ≤ ‖magicMinusProfile r‖ :=
  (magicMinusProfile_hasExactZeroOrder n hn).quantitativeLowerBound

end SphereCeti.E8
