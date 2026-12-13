/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Bakhyt Momunov
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.SqrtExponentialDecay

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Schwartz extensions of profiles on a half-line

A profile `f : ℝ → F`, with values in any real normed space, smooth on `(-ε, ∞)` and whose
derivatives decay like `exp (-b √r)` at `+∞`, has a Schwartz extension agreeing with `f` on
`[0, ∞)`: multiply by a real smooth transition that vanishes on `(-∞, -ε/2]` and equals `1` on
`[0, ∞)`. Only nonnegative arguments matter once a profile is composed with the squared norm
(`SchwartzMap.compNormSqCLM`), so this turns Laplace-type profiles, which are defined and smooth
only near the nonnegative half-line, into Schwartz functions on `ℝ`.

## Main statements

* `SchwartzMap.mkOfHalfLineSqrtExponentialDecay`: the Schwartz extension of `f`.
* `SchwartzMap.mkOfHalfLineSqrtExponentialDecay_apply_of_nonneg`: it agrees with `f` on
  `[0, ∞)`.

## Provenance

The cutoff is adapted from `cutoff` in `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
`01f23eccf963c50250c9e48dd103e8cc88c36f85`, file `SpherePacking/ForMathlib/DerivHelpers.lean`
(Sidharth Hariharan, Apache-2.0). There it is `Real.smoothTransition (2 r + 1)`; here it is
`Real.smoothTransition (2 r / ε + 1)` for any `ε > 0`, and the derivative bounds are asymptotic.
-/

public section

open Filter Topology Set Asymptotics
open scoped ContDiff SchwartzMap

namespace SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def halfLineCutoff (ε r : ℝ) : ℝ :=
  Real.smoothTransition (2 * r / ε + 1)

private lemma halfLineCutoff_zero {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ -ε / 2) :
    halfLineCutoff ε r = 0 := by
  have h2r : 2 * r ≤ (-1 : ℝ) * ε := by linarith
  have h : 2 * r / ε + 1 ≤ 0 := by
    have := (div_le_iff₀ hε).mpr h2r
    linarith
  exact Real.smoothTransition.zero_of_nonpos h

private lemma halfLineCutoff_one {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    halfLineCutoff ε r = 1 := by
  have h : 1 ≤ 2 * r / ε + 1 := by
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) hε.le]
  exact Real.smoothTransition.one_of_one_le h

private lemma halfLineCutoff_smooth (ε : ℝ) : ContDiff ℝ ∞ (halfLineCutoff ε) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).div_const ε |>.add contDiff_const)

private lemma tsupport_halfLineCutoff_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (halfLineCutoff ε) ⊆ Ici (-ε / 2) :=
  closure_minimal (fun _r hr ↦ le_of_not_gt fun h ↦ hr (halfLineCutoff_zero hε h.le))
    isClosed_Ici

private lemma halfLineCutoff_smul_smooth {ε : ℝ} (hε : 0 < ε) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (Ioi (-ε))) :
    ContDiff ℝ ∞ (fun r ↦ halfLineCutoff ε r • f r) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.contDiff_of_tsupport_subset_right hf
    (halfLineCutoff_smooth ε).contDiffOn isOpen_Ioi
    ((tsupport_halfLineCutoff_subset hε).trans (Ici_subset_Ioi.mpr (by linarith)))

/-- Extend a smooth profile from `(-ε,∞)` to a Schwartz function agreeing on `[0,∞)`.
Only derivative decay at positive infinity is required. -/
noncomputable def mkOfHalfLineSqrtExponentialDecay (ε : ℝ) (hε : 0 < ε) (f : ℝ → F)
    (smooth : ContDiffOn ℝ ∞ f (Ioi (-ε)))
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      iteratedDeriv n f =O[atTop] (fun r ↦ Real.exp (-b * Real.sqrt r))) : 𝓢(ℝ, F) :=
  mkOfSqrtExponentialDecay (fun r ↦ halfLineCutoff ε r • f r)
    (halfLineCutoff_smul_smooth hε smooth) fun n ↦ by
      obtain ⟨b, hb, hdecay⟩ := decay n
      obtain ⟨C, hC, hbound⟩ := hdecay.exists_nonneg
      refine ⟨b, hb, Asymptotics.IsBigO.of_bound C ?_⟩
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      constructor
      · -- Left of the cutoff's support every derivative of the extension vanishes.
        filter_upwards [eventually_lt_atBot (-ε / 2)] with r hr
        have hr' : r ∉ tsupport (fun s ↦ halfLineCutoff ε s • f s) := fun h ↦
          (mem_Ici.mp (tsupport_halfLineCutoff_subset hε
            (tsupport_smul_subset_left _ _ h))).not_gt hr
        rw [Function.notMem_support.mp fun h ↦ hr' (support_iteratedFDeriv_subset n h),
          norm_zero]
        exact mul_nonneg hC (norm_nonneg _)
      · filter_upwards [hbound.bound, eventually_gt_atTop (0 : ℝ)] with r hr hpos
        have heq : (fun s ↦ halfLineCutoff ε s • f s) =ᶠ[𝓝 r] f := by
          filter_upwards [Ioi_mem_nhds hpos] with s hs
          rw [halfLineCutoff_one hε hs.le, one_smul]
        rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.norm_of_nonneg hpos.le]
        exact hr

/-- The half-line extension preserves all values at nonnegative arguments. -/
@[simp]
theorem mkOfHalfLineSqrtExponentialDecay_apply_of_nonneg (ε : ℝ) (hε : 0 < ε) (f : ℝ → F)
    (smooth : ContDiffOn ℝ ∞ f (Ioi (-ε)))
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      iteratedDeriv n f =O[atTop] (fun r ↦ Real.exp (-b * Real.sqrt r)))
    {r : ℝ} (hr : 0 ≤ r) : mkOfHalfLineSqrtExponentialDecay ε hε f smooth decay r = f r := by
  simp only [mkOfHalfLineSqrtExponentialDecay, mkOfSqrtExponentialDecay_apply]
  rw [halfLineCutoff_one hε hr, one_smul]

/-- The evaluation rule applies under Schwartz-space operations once the argument is known to
be nonnegative. -/
example (ε : ℝ) (hε : 0 < ε) (f : ℝ → F) (smooth : ContDiffOn ℝ ∞ f (Ioi (-ε)))
    (decay : ∀ n : ℕ, ∃ b : ℝ, 0 < b ∧
      iteratedDeriv n f =O[atTop] (fun r ↦ Real.exp (-b * Real.sqrt r)))
    (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (c • mkOfHalfLineSqrtExponentialDecay ε hε f smooth decay) r = c • f r := by
  simp [hr]

end SchwartzMap
