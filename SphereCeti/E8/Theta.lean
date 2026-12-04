/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.E8.Lattice
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Eisenstein

/-!
# The E8 theta series

The theta series of the Euclidean E8 lattice is the normalized weight-four Eisenstein series.
This is the rank-eight even unimodular identity specialized through E8's integral presentation.
-/

public section

namespace SphereCeti.E8

/-- The theta series of E8 is the normalized weight-four Eisenstein series `E₄`. -/
theorem theta_eq_E4 : ZLattice.thetaSeries lattice = ModularForm.E₄ :=
  (integralPresentation.isEven_real integralPresentation_even).thetaSeries_eq_E₄
    (integralPresentation.isUnimodular_real integralPresentation_unimodular)
    finrank_euclideanSpace_fin

end SphereCeti.E8
