/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Leech.Lattice.Basic
public import SphereCeti.LinearAlgebra.IntegralLattice.Rootless
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Leech

/-!
# The shells of the Leech lattice

The Euclidean Leech lattice `SphereCeti.Leech.lattice ⊆ ℝ^24` has no vectors of squared norm `2`
(it is rootless) and exactly `196560` vectors of squared norm `4`.  Both counts are transported
from TauCeti's rational Leech lattice along `SphereCeti.Leech.representationNumber_lattice`, which
identifies the real shells of `lattice` with the shells of `TauCeti.leechLattice`.

Every rootless positive-definite even unimodular lattice of rank `24` has the same number of
vectors of norm `2m` as `TauCeti.leechLattice`, for every `m ≥ 1`.  The theta series of an even
unimodular lattice of rank `24` is `E₁₂ + (r(2) - 65520/691) Δ`, where `r(2)` is its number of
roots, so its representation numbers depend on the lattice only through `r(2)`, which is `0` for
both lattices.

## Main statements

* `SphereCeti.Leech.representationNumber_lattice_two`: the lattice has no vector of squared
  norm `2`.
* `SphereCeti.Leech.representationNumber_lattice_four`: the lattice has `196560` vectors of
  squared norm `4`.
* `SphereCeti.Leech.representationNumber_two_mul_eq_of_isRootless`: a rootless positive-definite
  even unimodular lattice of rank `24` has the representation numbers of `TauCeti.leechLattice`
  at every positive even norm.

## Source

The shell counts are TauCeti's (repository `TauCetiProject/TauCeti`, commit
`83769e442d55cda9d85b3927a93b286831c595ff`): `TauCeti.vectorsOfNorm_two_leechLattice` in
`TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Minimum.lean`, which follows from
`TauCeti.minimum_leechLattice`, and `TauCeti.ncard_vectorsOfNorm_four_leechLattice` in
`TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/MinimalVectors.lean`, proved by enumerating
the minimal vectors.  The rank-`24` representation numbers are TauCeti's
`ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four` in
`TauCeti/NumberTheory/ModularForms/ThetaSeries/RankTwentyFour.lean` and
`TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul` in
`TauCeti/NumberTheory/ModularForms/ThetaSeries/Leech.lean`, transferred between a rational lattice
and its real model by `TauCeti.IntegralLattice.representationNumber_realModel` in
`TauCeti/Algebra/Module/ZLattice/ModelShell.lean`, at the same commit.  See also Conway and
Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §11.
-/

public section

namespace SphereCeti.Leech

/-- **The Euclidean Leech lattice is rootless**: it has no vector of squared norm `2`. -/
theorem representationNumber_lattice_two : ZLattice.representationNumber lattice 2 = 0 := by
  simpa [TauCeti.IntegralLattice.representationNumber_def] using representationNumber_lattice 2

/-- **The Euclidean Leech lattice has `196560` vectors of squared norm `4`**, the kissing number
of the Leech lattice. -/
theorem representationNumber_lattice_four : ZLattice.representationNumber lattice 4 = 196560 := by
  simpa [TauCeti.IntegralLattice.representationNumber_def,
    TauCeti.ncard_vectorsOfNorm_four_leechLattice] using representationNumber_lattice 4

/-- **A rootless lattice has the representation numbers of the Leech lattice.**  A
positive-definite even unimodular lattice of rank `24` without vectors of norm `2` has, for every
`m ≥ 1`, as many vectors of norm `2m` as TauCeti's Leech lattice.  The rank-`24` formula
`ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four`, applied to the real
model `L.realModel hpos`, determines these counts from the number of roots alone, and that number
is `0` for both lattices. -/
theorem representationNumber_two_mul_eq_of_isRootless
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : L.IsRootless) {m : ℕ} (hm : m ≠ 0) :
    L.representationNumber (2 * m) = TauCeti.leechLattice.representationNumber (2 * m) := by
  have hr : Module.finrank ℝ (L.RealModelSpace hpos) = 24 := by
    rw [TauCeti.IntegralLattice.RealModelSpace.finrank_eq, L.finrank_carrier, hrank]
  have h := ZLattice.IsEven.representationNumber_two_mul_of_finrank_eq_twenty_four
    ((L.isEven_realModel_iff hpos).mpr heven) ((L.isUnimodular_realModel_iff hpos).mpr hunimodular)
    hr hm
  -- Transfer the counts of norm `2` and `2m` from the real model back to `L`.
  have h2 := L.representationNumber_realModel hpos 2
  rw [Rat.cast_ofNat, TauCeti.IntegralLattice.representationNumber_def,
    TauCeti.IntegralLattice.isRootless_iff.mp hrootless, Set.ncard_empty] at h2
  have hq := L.representationNumber_realModel hpos (2 * m)
  rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hq
  rw [h2, hq] at h
  have hC : (L.representationNumber (2 * m : ℚ) : ℂ) =
      TauCeti.leechLattice.representationNumber (2 * m : ℚ) := by
    rw [h, TauCeti.IntegralLattice.representationNumber_leechLattice_two_mul hm]
    push_cast
    ring
  exact_mod_cast hC

end SphereCeti.Leech
