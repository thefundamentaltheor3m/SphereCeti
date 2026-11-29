/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Measures of large balls for an additive Haar measure

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`.  For fixed `c : ℝ`, the closed balls of radii `T + c` and `T` about a point have measure
ratio `((T + c) / T)ⁿ` when `T > 0` and `T + c ≥ 0`, and this ratio tends to `1` as `T → ∞`:
enlarging a large ball by a fixed amount changes its measure by a factor close to one.

Similarly, for open balls with possibly different centers `a, b : E` and fixed radius shift
`d : ℝ`, Mathlib's ball scaling and translation formulas (`Measure.addHaar_ball_mul_of_pos` and
`Measure.addHaar_ball_center`) together with TauCeti's shifted-quotient limit
(`TauCeti.tendsto_add_div_add_atTop`) show that `μ (ball a (R + d)) / μ (ball b R)` tends to `1`
as `R → ∞` in every finite dimension (including dimension `0`).

## Main statements

* `MeasureTheory.Measure.tendsto_addHaar_closedBall_add_div`: the ratio
  `μ (closedBall x (T + c)) / μ (closedBall x T)` tends to `1` as `T → ∞`.
* `MeasureTheory.Measure.tendsto_addHaar_ball_add_const_div_addHaar_ball`: the ratio
  `μ (ball a (R + d)) / μ (ball b R)` tends to `1` as `R → ∞`.
-/

public section

open Filter Metric Module Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- For an additive Haar measure `μ` on a finite-dimensional real normed space, the closed balls
of radii `T + c` and `T` about a point have measure ratio tending to one as `T → ∞`. -/
theorem tendsto_addHaar_closedBall_add_div (x : E) (c : ℝ) :
    Tendsto (fun T : ℝ ↦ μ (closedBall x (T + c)) / μ (closedBall x T)) atTop (𝓝 1) := by
  -- The ratio is `((T + c) / T) ^ n` for `n = finrank ℝ E`, and `(T + c) / T = 1 + c / T → 1`.
  have hlim : Tendsto (fun T : ℝ ↦ ((T + c) / T) ^ finrank ℝ E) atTop (𝓝 1) := by
    have h : Tendsto (fun T : ℝ ↦ 1 + c / T) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).const_add 1
    refine (by simpa using h.pow (finrank ℝ E) :
      Tendsto (fun T : ℝ ↦ (1 + c / T) ^ finrank ℝ E) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [add_div, div_self hT.ne']
  have h1 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have h1' : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.tendsto_ofReal hlim).congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with T hT
  have hT0 : 0 < T := (le_max_left _ _).trans_lt hT
  have hTc : 0 ≤ T + c := by linarith [le_max_right 0 (-c)]
  rw [addHaar_closedBall' μ x hTc, addHaar_closedBall' μ x hT0.le,
    ENNReal.mul_div_mul_right _ _ h1 h1', div_pow, ENNReal.ofReal_div_of_pos (pow_pos hT0 _)]

/-- For an additive Haar measure on a finite-dimensional real normed space, the volume ratio
`μ (ball a (R + d)) / μ (ball b R)` tends to `1` as `R → ∞`, for any centers `a, b` and fixed
radius shift `d`. -/
theorem tendsto_addHaar_ball_add_const_div_addHaar_ball (a b : E) (d : ℝ) :
    Tendsto (fun R : ℝ ↦ μ (ball a (R + d)) / μ (ball b R)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun R : ℝ ↦ ((R + d) / R) ^ finrank ℝ E) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using
      (TauCeti.tendsto_add_div_add_atTop d (0 : ℝ)).pow (finrank ℝ E)
  have heq : ∀ᶠ R in atTop,
      ENNReal.ofReal (((R + d) / R) ^ finrank ℝ E) = μ (ball a (R + d)) / μ (ball b R) := by
    filter_upwards [eventually_gt_atTop (max 0 (-d))] with R hR
    have hR0 : 0 < R := (le_max_left 0 (-d)).trans_lt hR
    have hRd : 0 < R + d := by linarith [(le_max_right 0 (-d)).trans_lt hR]
    have hball : μ (ball a (R + d)) =
        ENNReal.ofReal (((R + d) / R) ^ finrank ℝ E) * μ (ball 0 R) := by
      simpa only [div_mul_cancel₀ (R + d) hR0.ne'] using
        μ.addHaar_ball_mul_of_pos a (div_pos hRd hR0) R
    rw [hball, μ.addHaar_ball_center b R,
      ENNReal.mul_div_cancel_right (measure_ball_pos μ 0 hR0).ne' measure_ball_lt_top.ne]
  simpa only [ENNReal.ofReal_one] using (ENNReal.tendsto_ofReal hreal).congr' heq

end MeasureTheory.Measure
