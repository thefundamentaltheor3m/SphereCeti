/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Leech.Shells
import SphereCeti.LinearAlgebra.IntegralLattice.ModTwo
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.NormEightVectors.Count

/-!
# Frames of rootless lattices of rank 24

A frame of a lattice `L` of rank `24` is a family of `24` pairwise orthogonal vectors of norm `8`,
all in one class modulo `2L`. The vectors `4 eᵢ` of the Leech lattice are one
(`TauCeti.leechFrameVector`), and with their negatives they are the vectors of norm `8` in their
class (`TauCeti.mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff`).

Let `L` be a rootless positive-definite even unimodular lattice of rank `24`. It has as many
vectors of norm `8` as the Leech lattice, `398034000`
(`SphereCeti.Leech.representationNumber_two_mul_eq_of_isRootless`). They represent at most
`2 ^ 23 + 2 ^ 11 = 8390656` classes modulo `2L`
(`TauCeti.IntegralLattice.ncard_normClassesModTwo_eight_le`), and since every nonzero vector of
`L` has norm at least `4` (`TauCeti.IntegralLattice.four_le_norm_of_isRootless`), each class
contains at most `48` of them. As `47 · 8390656 = 394360832 < 398034000`, some class contains
exactly `48`. Any two of these `48` are equal, opposite or orthogonal, so they form `24` pairwise
orthogonal antipodal pairs, and one vector from each pair is a frame of `L`.

## Main statements

* `SphereCeti.Leech.exists_ncard_vectorsOfNorm_eight_mk_eq`: a rootless positive-definite even
  unimodular lattice of rank `24` has a class modulo `2L` containing exactly `48` vectors of
  norm `8`.
* `SphereCeti.Leech.exists_frame_of_isRootless`: such a lattice has a frame, `24` pairwise
  orthogonal vectors of norm `8` in one class modulo `2L`.

## Source

The count of the vectors of norm `8` of the Leech lattice and the bound of `48` such vectors in a
class are TauCeti's (repository `TauCetiProject/TauCeti`, commit
`e0c9948c9a026d0ec4127fb1b9869c43aac2c83c`): `TauCeti.ncard_vectorsOfNorm_eight_leechLattice` in
`TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/NormEightVectors/Count.lean`, and
`TauCeti.IntegralLattice.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le` in
`TauCeti/LinearAlgebra/IntegralLattice/AntipodalPairs/ModTwo.lean`.

## References

* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. **7** (1969), 137–142;
  Chapter 12 of J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*.
-/

public section

namespace SphereCeti.Leech

/-- **A class modulo two with `48` vectors of norm eight.** A rootless positive-definite even
unimodular lattice `L` of rank `24` has a class modulo `2L` containing exactly `48` vectors of
norm `8`. There are `398034000` vectors of norm `8`, as in the Leech lattice, in at most
`2 ^ 23 + 2 ^ 11 = 8390656` classes, and since `47 · 8390656 < 398034000`, some class contains
more than `47`. Every nonzero norm is at least `4`, so a class contains at most `2 · 24 = 48`. -/
theorem exists_ncard_vectorsOfNorm_eight_mk_eq
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : L.IsRootless) :
    ∃ c : QuotSMulTop (2 : ℤ) L,
      {x ∈ L.vectorsOfNorm 8 | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c}.ncard =
        48 := by
  have hrankL : Module.finrank ℤ L = 24 := L.finrank_carrier.trans hrank
  have hcount : (L.vectorsOfNorm 8).ncard = 398034000 := by
    have h := representationNumber_two_mul_eq_of_isRootless L hrank hpos heven hunimodular
      hrootless (m := 4) (by norm_num)
    rw [TauCeti.IntegralLattice.representationNumber_def,
      TauCeti.IntegralLattice.representationNumber_def] at h
    norm_num at h
    rw [h, TauCeti.ncard_vectorsOfNorm_eight_leechLattice]
  have hclasses := L.ncard_normClassesModTwo_eight_le hrank heven hunimodular
  simpa only [hrankL] using L.exists_ncard_setOf_mem_vectorsOfNorm_and_mk_eq_eq_two_mul_finrank
    (n := 8) (by norm_num)
    (fun z hz ↦ by linarith [L.four_le_norm_of_isRootless hpos heven hrootless hz])
    (by rw [hrankL, hcount]; omega)

/-- **A rootless lattice of rank 24 has a frame.** A rootless positive-definite even unimodular
lattice `L` of rank `24` contains `24` pairwise orthogonal vectors of norm `8`, all in one class
modulo `2L`. The `48` vectors of norm `8` in one class (`exists_ncard_vectorsOfNorm_eight_mk_eq`)
form `24` pairwise orthogonal antipodal pairs, and one vector from each pair is the frame. -/
theorem exists_frame_of_isRootless
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : TauCeti.IntegralLattice W) (hrank : Module.finrank ℚ W = 24)
    (hpos : L.IsPosDef) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (hrootless : L.IsRootless) :
    ∃ v : Fin 24 → L, (∀ i, L.norm (v i) = 8) ∧
      Pairwise (fun i j ↦ L.form (v i) (v j) = 0) ∧
      ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
        Submodule.Quotient.mk (v j) := by
  obtain ⟨c, hc⟩ := exists_ncard_vectorsOfNorm_eight_mk_eq L hrank hpos heven hunimodular hrootless
  obtain ⟨v, hnorm, horth, hvc⟩ := L.exists_frame_of_ncard_setOf_mem_vectorsOfNorm_and_mk_eq
    (k := 24) (by norm_num)
    (fun z hz ↦ by linarith [L.four_le_norm_of_isRootless hpos heven hrootless hz]) hc
  exact ⟨v, hnorm, horth, fun i j ↦ (hvc i).trans (hvc j).symm⟩

end SphereCeti.Leech
