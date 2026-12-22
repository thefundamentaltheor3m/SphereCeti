/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Reindex

/-!
# First-order Reed–Muller codes

The first-order binary Reed–Muller code `RM(1, m)` has the `2 ^ m` points `v` of `(ZMod 2) ^ m`
as its coordinates, and its words are the affine functions `v ↦ a ⬝ᵥ v + b`.

A binary code `D` of length `2 ^ m` and dimension `m + 1` which contains the all-ones word, and
whose other nonzero words have weight `2 ^ (m - 1)`, is `RM(1, m)` up to a relabelling of the
coordinates.  Extend the all-ones word to a basis `1, d₀, …, d_{m-1}` of `D`, and send a coordinate
`t` to the point `p t = (d_k t)_k`.  The word `t ↦ a ⬝ᵥ p t` is `∑ a_k d_k`, which for `a ≠ 0` is
neither `0` nor `1`, so it has weight `2 ^ (m - 1)`.  Counting in two ways the pairs `(a, t)` with
`a ⬝ᵥ p t = a ⬝ᵥ y` shows that every point `y` is a value of `p`, so `p` is a bijection.  The words
of `D`, the combinations of `1` and the `d_k`, are then exactly the functions `t ↦ a ⬝ᵥ p t + b`.

For instance, shortening a self-dual binary code of length 24 with minimum weight 8 to the sixteen
coordinates outside an octad gives such a code with `m = 4`.

## Main definitions

* `TauCeti.firstOrderReedMuller m`: the first-order binary Reed–Muller code `RM(1, m)`.

## Main statements

* `TauCeti.mem_firstOrderReedMuller`, `TauCeti.mem_reindex_firstOrderReedMuller`: the words of
  `RM(1, m)`, and of `RM(1, m)` read along a coordinate equivalence, are the affine functions.
* `TauCeti.two_mul_card_filter_dotProduct_eq_zero`: a nonzero binary vector is orthogonal to
  exactly half of the vectors.
* `TauCeti.BinaryCode.exists_eq_reindex_firstOrderReedMuller`: a binary code of length `2 ^ m`
  and dimension `m + 1` which contains the all-ones word, and whose other nonzero words have
  weight `2 ^ (m - 1)`, is `RM(1, m)` read along an equivalence of its coordinates with
  `(ZMod 2) ^ m`.
* `TauCeti.BinaryCode.isPermutationEquivalent_firstOrderReedMuller`: such a code is permutation
  equivalent to `RM(1, m)`.
* `TauCeti.BinaryCode.isDoublyEven_firstOrderReedMuller`: for `m ≥ 3`, `RM(1, m)` is doubly even.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  (1977), Chapter 13.
-/

public section

namespace TauCeti

open Finset Matrix Module

/-- The first-order binary Reed–Muller code `RM(1, m)`, of length `2 ^ m`.  Its coordinates are
the points `v` of `(ZMod 2) ^ m`, and its words are the affine functions `v ↦ a ⬝ᵥ v + b`. -/
def firstOrderReedMuller (m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.range
    ({ toFun ab v := ab.1 ⬝ᵥ v + ab.2
       map_add' x y := by ext; simp [add_dotProduct, add_add_add_comm]
       map_smul' c x := by ext; simp [smul_dotProduct, mul_add] } :
      (Fin m → ZMod 2) × ZMod 2 →ₗ[ZMod 2] (Fin m → ZMod 2) → ZMod 2)

/-- The words of `RM(1, m)` are the affine functions. -/
@[simp]
theorem mem_firstOrderReedMuller {m : ℕ} {x : (Fin m → ZMod 2) → ZMod 2} :
    x ∈ firstOrderReedMuller m ↔ ∃ a b, (fun v ↦ a ⬝ᵥ v + b) = x := by
  simp [firstOrderReedMuller, LinearMap.mem_range]

/-- The words of `RM(1, m)` read along a coordinate equivalence `e` are the functions
`t ↦ a ⬝ᵥ e t + b`. -/
theorem mem_reindex_firstOrderReedMuller {κ : Type*} {m : ℕ} {e : κ ≃ (Fin m → ZMod 2)}
    {y : κ → ZMod 2} :
    y ∈ reindex (firstOrderReedMuller m) e ↔ ∃ a b, (fun t ↦ a ⬝ᵥ e t + b) = y := by
  simp only [mem_reindex, mem_firstOrderReedMuller]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, h⟩
    exact ⟨a, b, funext h⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a, b, rfl⟩, fun _ ↦ rfl⟩

/-- A nonzero binary vector is orthogonal to exactly half of the vectors. -/
theorem two_mul_card_filter_dotProduct_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w : σ → ZMod 2} (hw : w ≠ 0) :
    2 * (univ.filter fun a ↦ a ⬝ᵥ w = 0).card = 2 ^ Fintype.card σ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  have hone (c : ZMod 2) : c ≠ 0 → c = 1 := by decide +revert
  have hk1 : w k = 1 := hone _ hk
  -- Adding the `k`-th unit vector exchanges the vectors orthogonal to `w` with the others.
  have h := card_filter_add_card_filter_not (s := univ) fun a : σ → ZMod 2 ↦ a ⬝ᵥ w = 0
  rw [← card_equiv (Equiv.addRight (Pi.single k 1)) (t := univ.filter fun a ↦ ¬a ⬝ᵥ w = 0)
    fun a ↦ ?_] at h
  · simpa [two_mul] using h
  · simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, add_dotProduct,
      single_dotProduct, hk1, one_mul]
    generalize a ⬝ᵥ w = c
    decide +revert

/-- A binary word of weight half its length takes each value at half of the coordinates. -/
theorem two_mul_card_filter_eq_of_two_mul_hammingNorm_eq {κ : Type*} [Fintype κ]
    {x : κ → ZMod 2} (hx : 2 * hammingNorm x = Fintype.card κ) (c : ZMod 2) :
    2 * (univ.filter fun t ↦ x t = c).card = Fintype.card κ := by
  have h := card_filter_eq_zero_add_hammingNorm x
  have hc : c = 0 ∨ c = 1 := by decide +revert
  obtain rfl | rfl := hc
  · omega
  · have key (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by decide +revert
    simpa only [key, hammingNorm] using hx

namespace BinaryCode

variable {κ : Type*} [Fintype κ] {D : LinearCode (ZMod 2) κ} {m : ℕ}

/-- **Characterization of `RM(1, m)`.**  Let `D` be a binary code of length `2 ^ m` and dimension
`m + 1` which contains the all-ones word, and whose other nonzero words have weight `2 ^ (m - 1)`.
Then `D` is the first-order Reed–Muller code, read along a bijection `p` of its coordinates with
the points of `(ZMod 2) ^ m`.

Lift a basis of `D ⧸ span {1}` to words `d₀, …, d_{m-1}` of `D`, and let `p t = (d_k t)_k`.  The
word `t ↦ a ⬝ᵥ p t` is the combination `∑ a_k d_k`, so for `a ≠ 0` it has weight `2 ^ (m - 1)`.
To see that `p` hits a point `y`, count the pairs `(a, t)` with `a ⬝ᵥ p t = a ⬝ᵥ y`, doubled.  For
fixed `a`, the doubled count is `2 * 2 ^ m` if `a = 0` and `2 ^ m` otherwise, so the total is
`2 ^ m * (2 ^ m + 1)`.  For fixed `t` with `p t ≠ y`, it is `2 ^ m`: half of the vectors `a` are
orthogonal to `p t - y`.  So if no `t` had `p t = y`, the total would be `2 ^ m * 2 ^ m`.  Hence
`p` is onto, and so bijective, and `D`, spanned by `1` and the `d_k`, consists of the functions
`t ↦ a ⬝ᵥ p t + b`. -/
theorem exists_eq_reindex_firstOrderReedMuller (hcard : Fintype.card κ = 2 ^ m)
    (hdim : finrank (ZMod 2) D = m + 1) (h1 : (1 : κ → ZMod 2) ∈ D)
    (hw : ∀ d ∈ D, d ≠ 0 → d ≠ 1 → hammingNorm d = 2 ^ (m - 1)) :
    ∃ p : κ ≃ (Fin m → ZMod 2), D = reindex (firstOrderReedMuller m) p := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.mp (hcard ▸ Nat.two_pow_pos m)
  -- Lift a basis of `D ⧸ span {1}` to words `d k ∈ D`.
  set L : Submodule (ZMod 2) D := (ZMod 2) ∙ ⟨1, h1⟩
  have hL1 : finrank (ZMod 2) L = 1 :=
    finrank_span_singleton fun h ↦ one_ne_zero (congrArg Subtype.val h)
  have hq : finrank (ZMod 2) (D ⧸ L) = m := by
    have := Submodule.finrank_quotient_add_finrank L
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (D ⧸ L) hq
  choose d hd using fun k ↦ L.mkQ_surjective (b k)
  -- A combination of the `d k` which lies in `span {1}` is trivial.
  have hind (a : Fin m → ZMod 2) (ha : ∑ k, a k • d k ∈ L) : a = 0 := by
    have h0 : L.mkQ (∑ k, a k • d k) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr ha
    simp only [map_sum, map_smul, hd] at h0
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent a h0)
  -- Every word of `D` is a combination of the `d k` and `1`.
  have hspan (x : κ → ZMod 2) (hx : x ∈ D) :
      ∃ (a : Fin m → ZMod 2) (c : ZMod 2), x = ∑ k, a k • (d k : κ → ZMod 2) + c • 1 := by
    set a := b.repr (L.mkQ ⟨x, hx⟩)
    have hmem : ⟨x, hx⟩ - ∑ k, a k • d k ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero]
      simp only [← Submodule.mkQ_apply, map_sub, map_sum, map_smul, hd, a, b.sum_repr, sub_self]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨a, c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul, Submodule.coe_sub, Submodule.coe_sum] at this
    rw [this]
    abel
  set p : κ → Fin m → ZMod 2 := fun t k ↦ (d k : κ → ZMod 2) t
  have hword (a : Fin m → ZMod 2) :
      (fun t ↦ a ⬝ᵥ p t) = ((∑ k, a k • d k : D) : κ → ZMod 2) := by
    ext t
    simp [dotProduct, p]
  -- For `a ≠ 0` the word `t ↦ a ⬝ᵥ p t` is neither `0` nor `1`, so it has weight `2 ^ (m - 1)`.
  have hweight (a : Fin m → ZMod 2) (ha : a ≠ 0) :
      2 * hammingNorm (fun t ↦ a ⬝ᵥ p t) = Fintype.card κ := by
    have hm : m ≠ 0 := by
      rintro rfl
      exact ha (Subsingleton.elim _ _)
    rw [hword, hw _ (Submodule.coe_mem _), hcard, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
    · intro h
      refine ha (hind a ?_)
      rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero D).symm)]
      exact zero_mem _
    · intro h
      refine ha (hind a ?_)
      have h' : (∑ k, a k • d k : D) = ⟨1, h1⟩ := Subtype.ext h
      rw [h']
      exact Submodule.mem_span_singleton_self _
  -- Double counting: every point `y` is a value of `p`.
  have hsurj : Function.Surjective p := by
    intro y
    by_contra hy
    -- Twice the number of `t` with `a ⬝ᵥ p t = a ⬝ᵥ y`, for fixed `a`.
    have hA (a : Fin m → ZMod 2) : 2 * (univ.filter fun t ↦ a ⬝ᵥ p t = a ⬝ᵥ y).card =
        2 ^ m + if a = 0 then 2 ^ m else 0 := by
      obtain rfl | ha := eq_or_ne a 0
      · simp [hcard, two_mul]
      · rw [two_mul_card_filter_eq_of_two_mul_hammingNorm_eq (hweight a ha), hcard]
        simp [ha]
    -- Twice the number of `a` with `a ⬝ᵥ p t = a ⬝ᵥ y`, for fixed `t`, if `p t ≠ y`.
    have hT (t : κ) :
        2 * (univ.filter fun a : Fin m → ZMod 2 ↦ a ⬝ᵥ p t = a ⬝ᵥ y).card = 2 ^ m := by
      have h := two_mul_card_filter_dotProduct_eq_zero (sub_ne_zero.mpr fun h ↦ hy ⟨t, h⟩)
      simp only [dotProduct_sub, sub_eq_zero, Fintype.card_fin] at h
      exact h
    have hsum : ∑ a : Fin m → ZMod 2, 2 * (univ.filter fun t ↦ a ⬝ᵥ p t = a ⬝ᵥ y).card =
        ∑ t, 2 * (univ.filter fun a : Fin m → ZMod 2 ↦ a ⬝ᵥ p t = a ⬝ᵥ y).card := by
      simp only [card_filter, mul_sum]
      exact sum_comm
    simp only [hA, hT, sum_add_distrib, sum_const, sum_ite_eq', mem_univ, ↓reduceIte, card_univ,
      hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at hsum
    have := Nat.two_pow_pos m
    omega
  have hbij : Function.Bijective p :=
    (Fintype.bijective_iff_surjective_and_card p).mpr ⟨hsurj, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective p hbij, ?_⟩
  ext y
  rw [mem_reindex_firstOrderReedMuller]
  simp only [Equiv.ofBijective_apply]
  constructor
  · intro hy
    obtain ⟨a, c, rfl⟩ := hspan y hy
    refine ⟨a, c, ?_⟩
    ext t
    simp [dotProduct, p]
  · rintro ⟨a, c, rfl⟩
    have h : (fun t ↦ a ⬝ᵥ p t + c) = ((∑ k, a k • d k : D) : κ → ZMod 2) + c • 1 := by
      rw [← hword]
      ext t
      simp
    rw [h]
    exact add_mem (Submodule.coe_mem _) (D.smul_mem c h1)

/-- A binary code of length `2 ^ m` and dimension `m + 1` which contains the all-ones word, and
whose other nonzero words have weight `2 ^ (m - 1)`, is permutation equivalent to `RM(1, m)`. -/
theorem isPermutationEquivalent_firstOrderReedMuller (hcard : Fintype.card κ = 2 ^ m)
    (hdim : finrank (ZMod 2) D = m + 1) (h1 : (1 : κ → ZMod 2) ∈ D)
    (hw : ∀ d ∈ D, d ≠ 0 → d ≠ 1 → hammingNorm d = 2 ^ (m - 1)) :
    IsPermutationEquivalent D (firstOrderReedMuller m) := by
  obtain ⟨p, rfl⟩ := exists_eq_reindex_firstOrderReedMuller hcard hdim h1 hw
  exact isPermutationEquivalent_reindex _ p

/-- For `m ≥ 3`, the code `RM(1, m)` is doubly even.  An affine function `v ↦ a ⬝ᵥ v + b` with
`a ≠ 0` vanishes at exactly half of the `2 ^ m` points, so it has weight `2 ^ (m - 1)`; for
`a = 0` the weight is `0` or `2 ^ m`. -/
theorem isDoublyEven_firstOrderReedMuller (hm : 3 ≤ m) :
    IsDoublyEven (firstOrderReedMuller m) := by
  refine isDoublyEven_iff.mpr fun x hx ↦ ?_
  obtain ⟨a, b, rfl⟩ := mem_firstOrderReedMuller.mp hx
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hcard : Fintype.card (Fin (k + 3) → ZMod 2) = 2 ^ k * 8 := by
    simp [pow_add]
  obtain rfl | ha := eq_or_ne a 0
  · have hb : (fun v : Fin (k + 3) → ZMod 2 ↦ 0 ⬝ᵥ v + b) = Function.const _ b := by
      ext
      simp
    rw [hb, hammingNorm_const, hcard]
    split_ifs
    exacts [dvd_zero 4, ⟨2 ^ k * 2, by ring⟩]
  -- Half of the points are orthogonal to `a`, so `v ↦ a ⬝ᵥ v + b` vanishes at half of them.
  have h₀ := two_mul_card_filter_dotProduct_eq_zero ha
  rw [Fintype.card_fin, pow_add] at h₀
  have hz := card_filter_eq_zero_add_hammingNorm (fun v ↦ a ⬝ᵥ v + b)
  have hc := card_filter_add_card_filter_not (s := univ) fun v : Fin (k + 3) → ZMod 2 ↦
    v ⬝ᵥ a = 0
  rw [card_univ] at hc
  rw [hcard] at hc hz
  have hb : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  obtain rfl | rfl := hb b
  · have he : (univ.filter fun v ↦ a ⬝ᵥ v + 0 = 0) = univ.filter fun v ↦ v ⬝ᵥ a = 0 :=
      filter_congr fun v _ ↦ by rw [add_zero, dotProduct_comm]
    rw [he] at hz
    omega
  · have he : (univ.filter fun v ↦ a ⬝ᵥ v + 1 = 0) = univ.filter fun v ↦ ¬v ⬝ᵥ a = 0 :=
      filter_congr fun v _ ↦ by
        rw [dotProduct_comm]
        generalize v ⬝ᵥ a = c
        decide +revert
    rw [he] at hz
    omega

end BinaryCode

/-! ### Automation checks -/

/-- Check that `simp` proves that an affine function is a word of `RM(1, m)`. -/
example {m : ℕ} (a : Fin m → ZMod 2) (b : ZMod 2) :
    (fun v ↦ a ⬝ᵥ v + b) ∈ firstOrderReedMuller m := by
  simp

end TauCeti
