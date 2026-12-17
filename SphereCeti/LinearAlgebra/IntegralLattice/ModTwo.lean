/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Norm shells of a lattice modulo two

An even integral lattice `L` carries the integral quadratic form `q(x) = B(x, x) / 2`
(`TauCeti.IntegralLattice.quadraticForm`). Its reduction `Q₂` modulo two is a quadratic form over
`ZMod 2` on `L / 2L`, and on a class containing a vector of norm `t` it takes the value `t / 2`
modulo two (`TauCeti.IntegralLattice.reduceModTwo_quadraticForm_of_mem_normClassesModTwo`). So the
classes met by one norm shell lie in a single level set of `Q₂`.

When `L` is unimodular of rank `2m`, `Q₂` is nonsingular on the `2m`-dimensional space `L / 2L`,
so it vanishes at `2 ^ (2m - 1) + (-1) ^ arf · 2 ^ (m - 1)` classes and takes the value `1` at the
other `2 ^ (2m - 1) - (-1) ^ arf · 2 ^ (m - 1)`
(`QuadraticMap.card_subtype_apply_eq_zero_of_pos_of_finrank_eq`). Whatever the Arf invariant,
each level set has at most `2 ^ (2m - 1) + 2 ^ (m - 1)` elements, and hence so does the set of
classes met by any norm shell. Positive definiteness is not needed.

In rank 24 the classes containing a vector of norm `8` are zeros of `Q₂`, and there are at most
`2 ^ 23 + 2 ^ 11 = 8390656` of them. For the Leech lattice there are exactly `8292375`
(`TauCeti.ncard_normClassesModTwo_eight_leechLattice`).

If every nonzero vector of `L` has norm at least `n / 2`, with `n ≠ 0`, then a class of `L / 2L`
contains at most `2 · rank L` vectors of norm `n`
(`TauCeti.IntegralLattice.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le`). So if the vectors of
norm `n` number more than `2 · rank L - 1` times the classes they represent, the pigeonhole
principle gives a class containing exactly `2 · rank L` of them. Neither evenness nor
unimodularity is needed for this.

## Main statements

* `TauCeti.IntegralLattice.ncard_normClassesModTwo_le`: the vectors of any one norm in an even
  unimodular lattice of rank `2m`, `m > 0`, represent at most `2 ^ (2m - 1) + 2 ^ (m - 1)` classes
  modulo `2L`.
* `TauCeti.IntegralLattice.ncard_normClassesModTwo_eight_le`: in an even unimodular lattice of
  rank 24, at most `2 ^ 23 + 2 ^ 11` classes modulo `2L` contain a vector of norm eight.
* `TauCeti.IntegralLattice.exists_ncard_setOf_mem_vectorsOfNorm_and_mk_eq_eq_two_mul_finrank`: if
  every nonzero norm is at least `n / 2` and the vectors of norm `n` number more than
  `2 · rank L - 1` times their classes modulo `2L`, then some class contains exactly `2 · rank L`
  vectors of norm `n`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3,
  for the classes of `L / 2L` in the Leech lattice.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Appendix 1, for the Arf invariant.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A nonsingular quadratic form over `ZMod 2` in dimension `2m`, `m > 0`, takes each value at
most `2 ^ (2m - 1) + 2 ^ (m - 1)` times: it takes the value `0` at
`2 ^ (2m - 1) + (-1) ^ arf · 2 ^ (m - 1)` vectors and the value `1` at the others. -/
private theorem natCard_subtype_apply_eq_le {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Finite U] {Q : QuadraticForm (ZMod 2) U} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ}
    (hm : 0 < m) (hdim : Module.finrank (ZMod 2) U = 2 * m) (a : ZMod 2) :
    Nat.card {u : U // Q u = a} ≤ 2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
  have := Fintype.ofFinite U
  have hpow : (0 : ℤ) < 2 ^ (m - 1) := by positivity
  rw [Nat.card_eq_fintype_card]
  zify
  rcases a.eq_zero_or_eq_one with rfl | rfl
  · rw [Q.card_subtype_apply_eq_zero_of_pos_of_finrank_eq hQ hm hdim]
    rcases neg_one_pow_eq_or ℤ Q.arf.val with h | h <;> rw [h] <;> linarith
  · rw [Q.card_subtype_apply_eq_one_of_pos_of_finrank_eq hQ hm hdim]
    rcases neg_one_pow_eq_or ℤ Q.arf.val with h | h <;> rw [h] <;> linarith

/-- **A norm shell of an even unimodular lattice meets few classes modulo two.** If `L` is even
and unimodular of rank `2m`, `m > 0`, then the vectors of any norm `n` represent at most
`2 ^ (2m - 1) + 2 ^ (m - 1)` classes of `L / 2L`. These classes lie in one level set of the
reduction `Q₂` modulo two of `B(x, x) / 2`, a nonsingular quadratic form on the `2m`-dimensional
`ZMod 2`-space `L / 2L`, and each level set of `Q₂` has at most that many elements, whatever the
Arf invariant of `Q₂`. -/
theorem ncard_normClassesModTwo_le (L : IntegralLattice V) {m : ℕ} (hm : 0 < m)
    (hrank : Module.finrank ℤ L = 2 * m) (heven : L.IsEven) (hunimodular : L.IsUnimodular)
    (n : ℚ) : (L.normClassesModTwo n).ncard ≤ 2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
  rcases (L.normClassesModTwo n).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · simp [h]
  obtain ⟨x, hx, rfl⟩ := L.mem_normClassesModTwo.mp hc
  obtain rfl : n = L.integralNorm x := by rw [L.integralNorm_cast, mem_vectorsOfNorm.mp hx]
  let Q₂ := (L.quadraticForm heven).reduceModTwo
  have hsub : L.normClassesModTwo (L.integralNorm x) ⊆
      {c | Q₂ c = Q₂ (Submodule.Quotient.mk x)} := fun c hc' ↦
    (reduceModTwo_quadraticForm_of_mem_normClassesModTwo heven hc').trans
      (reduceModTwo_quadraticForm_of_mem_normClassesModTwo heven hc).symm
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred]
  exact natCard_subtype_apply_eq_le
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm heven hunimodular) hm
    (by rw [finrank_zmod_quotSMulTop_two, hrank]) _

/-- **At most `2 ^ 23 + 2 ^ 11` classes of norm eight.** An even unimodular lattice of rank 24 has
at most `2 ^ 23 + 2 ^ 11 = 8390656` classes modulo `2L` containing a vector of norm `8`: they are
zeros of the nonsingular quadratic form `Q₂` on `L / 2L`, whatever its Arf invariant. For the
Leech lattice there are exactly `8292375` (`TauCeti.ncard_normClassesModTwo_eight_leechLattice`).
The rank is that of the ambient space, which `TauCeti.IntegralLattice.finrank_carrier` identifies
with the rank of `L`. -/
theorem ncard_normClassesModTwo_eight_le (L : IntegralLattice V)
    (hrank : Module.finrank ℚ V = 24) (heven : L.IsEven) (hunimodular : L.IsUnimodular) :
    (L.normClassesModTwo 8).ncard ≤ 2 ^ 23 + 2 ^ 11 :=
  L.ncard_normClassesModTwo_le (m := 12) (by norm_num) (L.finrank_carrier.trans hrank) heven
    hunimodular 8

/-- **A class modulo two with the most vectors.** Suppose every nonzero vector of `L` has norm at
least `n / 2`, with `n ≠ 0`, so that a class modulo `2L` contains at most `2 · rank L` vectors of
norm `n` (`TauCeti.IntegralLattice.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le`). If the vectors
of norm `n` number more than `2 · rank L - 1` times the classes they represent, then by the
pigeonhole principle some class contains exactly `2 · rank L` of them. -/
theorem exists_ncard_setOf_mem_vectorsOfNorm_and_mk_eq_eq_two_mul_finrank (L : IntegralLattice V)
    {n : ℚ} (hn : n ≠ 0) (hmin : ∀ z : L, z ≠ 0 → n ≤ 2 * L.norm z)
    (hcard : (2 * Module.finrank ℤ L - 1) * (L.normClassesModTwo n).ncard <
      (L.vectorsOfNorm n).ncard) :
    ∃ c : QuotSMulTop (2 : ℤ) L,
      {x ∈ L.vectorsOfNorm n | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c}.ncard =
        2 * Module.finrank ℤ L := by
  classical
  have hfin : (L.vectorsOfNorm n).Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := hfin.toFinset) (t := (L.finite_normClassesModTwo n).toFinset)
    (f := Submodule.Quotient.mk)
    (fun x hx ↦ (L.finite_normClassesModTwo n).mem_toFinset.mpr
      (L.mk_mem_normClassesModTwo (hfin.mem_toFinset.mp hx)))
    (by rwa [← Set.ncard_eq_toFinset_card _ hfin, ← Set.ncard_eq_toFinset_card, mul_comm])
  refine ⟨c, le_antisymm ?_ ?_⟩
  · exact (Set.encard_le_coe_iff_finite_ncard_le.mp
      (L.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le hn hmin c)).2
  · rw [← Set.ncard_coe_finset, Finset.coe_filter] at hc
    simp only [Set.Finite.mem_toFinset] at hc
    omega

end TauCeti.IntegralLattice
