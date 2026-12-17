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
principle gives a class containing exactly `2 · rank L` of them. Any two vectors of norm `n` in
one class are equal, opposite or orthogonal
(`TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq`), so a class containing `2k` of
them consists of `k` antipodal pairs, pairwise orthogonal, and one vector from each pair gives a
frame: `k` pairwise orthogonal vectors of norm `n` in that class. Neither evenness nor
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
* `TauCeti.IntegralLattice.exists_frame_of_ncard_setOf_mem_vectorsOfNorm_and_mk_eq`: if every
  nonzero norm is at least `n / 2` and a class modulo `2L` contains `2k` vectors of norm `n`, then
  it contains `k` pairwise orthogonal vectors of norm `n`.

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

/-- **A full class modulo two is a frame.** Suppose every nonzero vector of `L` has norm at least
`n / 2`, with `n ≠ 0`. If a class `c` modulo `2L` contains `2k` vectors of norm `n`, then it
contains `k` pairwise orthogonal vectors of norm `n`. Two vectors of norm `n` in `c` are equal,
opposite or orthogonal (`TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq`), so the
`2k` vectors form `k` antipodal pairs, pairwise orthogonal, and one vector from each pair gives
the frame. -/
theorem exists_frame_of_ncard_setOf_mem_vectorsOfNorm_and_mk_eq (L : IntegralLattice V) {n : ℚ}
    (hn : n ≠ 0) (hmin : ∀ z : L, z ≠ 0 → n ≤ 2 * L.norm z) {c : QuotSMulTop (2 : ℤ) L} {k : ℕ}
    (hc : {x ∈ L.vectorsOfNorm n | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c}.ncard =
      2 * k) :
    ∃ v : Fin k → L, (∀ i, L.norm (v i) = n) ∧ Pairwise (fun i j ↦ L.form (v i) (v j) = 0) ∧
      ∀ i, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) = c := by
  -- The vectors of norm `n` in `c` fall into the antipodal pairs of class `c`, two to a pair.
  let P := {p : L.antipodalPairs n // (L.antipodalPairsToModTwo n p : QuotSMulTop (2 : ℤ) L) = c}
  let f (x : L.vectorsOfNorm n) : L.antipodalPairs n :=
    ⟨s(x.val, -x.val), (mk_mem_antipodalPairs_iff x.val).mpr x.property⟩
  let e : (Σ p : P, {x // f x = p}) ≃
      {x ∈ L.vectorsOfNorm n | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c} :=
    (Equiv.sigmaSubtypeFiberEquivSubtype f fun x ↦ by rw [coe_antipodalPairsToModTwo_mk]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ L.vectorsOfNorm n) _)
  have hfiber (p : P) : Nat.card {x // f x = p} = 2 := by
    simpa only [f, Subtype.ext_iff] using card_antipodalPairs_fiber hn p.val.property
  have hfib (p : P) : Nonempty {x // f x = p} ∧ Finite {x // f x = p} :=
    Nat.card_pos_iff.mp (by rw [hfiber p]; norm_num)
  have (p : P) := (hfib p).2
  have := (Set.finite_of_encard_le_coe
    (L.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le hn hmin c)).to_subtype
  have := Finite.of_equiv _ e.symm
  have : Finite P := Finite.of_surjective Sigma.fst fun p ↦ ⟨⟨p, (hfib p).1.some⟩, rfl⟩
  -- So there are `k` of these pairs.
  have hP : Nat.card P = k := by
    have := Fintype.ofFinite P
    have h := (Nat.card_congr e).trans ((Nat.card_coe_set_eq _).trans hc)
    rw [Nat.card_sigma, Finset.sum_congr rfl fun p _ ↦ hfiber p, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h
    omega
  -- Choose one vector from each pair.
  let g := (Finite.equivFinOfCardEq hP).symm
  let v (i : Fin k) : L := (mem_antipodalPairs.mp (g i).val.property).choose
  have hv (i : Fin k) : v i ∈ L.vectorsOfNorm n ∧ s(v i, -v i) = (g i).val :=
    (mem_antipodalPairs.mp (g i).val.property).choose_spec
  have hvc (i : Fin k) : (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) = c := by
    have hgi : (g i).val = ⟨s(v i, -v i), (mk_mem_antipodalPairs_iff _).mpr (hv i).1⟩ :=
      Subtype.ext (hv i).2.symm
    rw [← (g i).property, hgi, coe_antipodalPairsToModTwo_mk]
  refine ⟨v, fun i ↦ mem_vectorsOfNorm.mp (hv i).1, fun i j hij ↦ ?_, hvc⟩
  -- Vectors from distinct pairs are neither equal nor opposite, so they are orthogonal.
  have hne : s(v i, -v i) ≠ s(v j, -v j) := by
    rw [(hv i).2, (hv j).2]
    exact fun h ↦ hij (g.injective (Subtype.ext (Subtype.ext h)))
  have hmin' (z : L) (hz : z ≠ 0) : L.norm (v i) + L.norm (v j) ≤ 4 * L.norm z := by
    rw [mem_vectorsOfNorm.mp (hv i).1, mem_vectorsOfNorm.mp (hv j).1]
    linarith [hmin z hz]
  rcases L.eq_or_eq_neg_or_form_eq_zero_of_mk_eq hmin' ((hvc i).trans (hvc j).symm) with
    h | h | h
  · exact (hne (by rw [h])).elim
  · exact (hne (by rw [h, neg_neg, Sym2.eq_swap])).elim
  · exact h

end TauCeti.IntegralLattice
