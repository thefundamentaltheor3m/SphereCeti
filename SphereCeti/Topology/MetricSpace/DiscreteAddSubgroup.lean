/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Translates of a discrete additive subgroup in balls

A translate `p + L` of a discrete `ℤ`-submodule `L` of a proper normed additive group meets every
closed ball about the origin in a finite set.

## Main statements

* `ZLattice.finite_closedBall_inter_vadd`: `closedBall 0 R ∩ (p + L)` is finite for every point
  `p` and every radius `R`.
-/

public section

open Metric
open scoped Pointwise

namespace ZLattice

/-- A translate `p + L` of a discrete `ℤ`-submodule `L` of a proper normed additive group has
finitely many points in each closed ball. -/
theorem finite_closedBall_inter_vadd {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (p : E) (R : ℝ) :
    (closedBall (0 : E) R ∩ (p +ᵥ (L : Set E))).Finite := by
  have h : closedBall (0 : E) R ∩ (p +ᵥ (L : Set E)) = p +ᵥ (closedBall (-p) R ∩ (L : Set E)) := by
    rw [Set.vadd_set_inter, Metric.vadd_closedBall]
    simp
  rw [h]
  exact (L.toAddSubgroup.finite_inter isBounded_closedBall).vadd_set

end ZLattice
