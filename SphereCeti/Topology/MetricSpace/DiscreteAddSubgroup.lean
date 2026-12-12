/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Translates of a discrete additive subgroup in bounded sets

A translate `p + L` of a discrete additive subgroup `L` of a proper metric additive group meets
every bounded set in a finite set.

## Main statements

* `AddSubgroup.finite_inter_vadd`: `s ∩ (p + L)` is finite for every point `p` and every bounded
  set `s`.
-/

public section

open Bornology Metric
open scoped Pointwise

namespace AddSubgroup

variable {E : Type*} [AddGroup E] [MetricSpace E] [IsTopologicalAddGroup E] [ProperSpace E]

/-- A translate `p + L` of a discrete additive subgroup `L` of a proper metric additive group meets
a bounded set in a finite set. -/
theorem finite_inter_vadd (L : AddSubgroup E) [DiscreteTopology L] (p : E) {s : Set E}
    (hs : IsBounded s) : (s ∩ (p +ᵥ (L : Set E))).Finite := by
  -- The translate `p + L` is the image of the closed discrete set `L` under a homeomorphism.
  refine finite_isBounded_inter_isClosed ?_ hs (L.isClosed_of_discreteTopology.vadd p)
  rw [← Set.image_vadd]
  exact (SetLike.isDiscrete_iff_discreteTopology.2 ‹_›).image (Homeomorph.vadd p).isInducing

end AddSubgroup
