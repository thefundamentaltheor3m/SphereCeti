/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum

/-!
# Rootless integral lattices

An integral lattice is rootless when it has no vector of norm two.  For an even lattice the
vectors of norm two are its roots, so an even lattice is rootless exactly when it has no roots.

The norm of a nonzero vector of an even positive definite lattice is an even integer, positive,
hence at least two (`TauCeti.IntegralLattice.IsPosDef.two_le_integralNorm`).  If the lattice is
rootless it is not two, so it is at least four.

## Main definitions

* `TauCeti.IntegralLattice.IsRootless`: an integral lattice is rootless when it has no vector of
  norm two.

## Main statements

* `TauCeti.IntegralLattice.isRootless_iff`: a lattice is rootless exactly when its set of vectors
  of norm two is empty.
* `TauCeti.IntegralLattice.isRootless_iff_forall_norm_ne`: a lattice is rootless exactly when no
  vector has norm two.
* `TauCeti.IntegralLattice.four_le_norm_of_isRootless`: every nonzero vector of a rootless even
  positive definite lattice has norm at least four.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer
  (1999), Chapter 18.
-/

public section

namespace TauCeti.IntegralLattice

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- An integral lattice is rootless when it has no vector of norm two. -/
def IsRootless (L : IntegralLattice W) : Prop :=
  L.vectorsOfNorm 2 = ∅

/-- An integral lattice is rootless if and only if its set of vectors of norm two is empty. -/
theorem isRootless_iff {L : IntegralLattice W} : L.IsRootless ↔ L.vectorsOfNorm 2 = ∅ :=
  Iff.rfl

/-- An integral lattice is rootless if and only if none of its vectors has norm two. -/
theorem isRootless_iff_forall_norm_ne {L : IntegralLattice W} :
    L.IsRootless ↔ ∀ x : L, L.norm x ≠ 2 := by
  simp [isRootless_iff, Set.eq_empty_iff_forall_notMem]

/-- Every nonzero vector of a rootless even positive definite lattice has norm at least four: its
norm is an even integer, at least two since the lattice is even and positive definite, and not two
since it is rootless. -/
theorem four_le_norm_of_isRootless (L : IntegralLattice W) (hpos : L.IsPosDef) (heven : L.IsEven)
    (hrootless : L.IsRootless) {x : L} (hx : x ≠ 0) : 4 ≤ L.norm x := by
  have h2 := hpos.two_le_integralNorm heven hx
  have hne : L.integralNorm x ≠ 2 := fun h ↦
    isRootless_iff_forall_norm_ne.mp hrootless x (by rw [← L.integralNorm_cast, h, Int.cast_ofNat])
  obtain ⟨r, hr⟩ := (L.even_integralNorm_iff x).mpr (heven.exists_norm_eq_two_mul x)
  rw [← L.integralNorm_cast]
  exact_mod_cast (by omega : (4 : ℤ) ≤ L.integralNorm x)

end TauCeti.IntegralLattice
