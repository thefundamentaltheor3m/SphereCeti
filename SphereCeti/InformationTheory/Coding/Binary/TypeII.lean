/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.InformationTheory.Coding.Binary.TypeII

/-!
# Octads in Type II codes of length 24

A Type II binary code of length 24 whose nonzero words have weight at least 8 contains a word of
weight exactly 8, an *octad*.  The proof shortens the code: since the code has dimension 12, the
words vanishing on ten fixed coordinates form a subspace of dimension at least 2.  Take two
distinct nonzero words `u` and `v` in it.  The weights of `u`, `v` and `u + v` add up to twice the
size of the union of the supports of `u` and `v`, which lies in the remaining fourteen
coordinates.  Each of the three weights is a multiple of four and at least 8, and their sum is at
most 28, so one of them is 8.

Besides the bound on the weights, the argument only uses that the code is doubly even, of length
`n ≥ 14` and of dimension at least `n - 12`.  It is stated in that generality; the Type II case
follows because a self-dual code of length 24 has dimension 12.  The bound `n ≥ 14` is sharp:
appending a zero coordinate to the repetition code of length 12 gives a code of length 13 that
satisfies the other hypotheses and has no word of weight 8.

Shortening and puncturing at an octad then describe the code near it.  Let `C` be a self-dual
binary code of length 24 whose nonzero words have weight at least 8, for instance a Type II code,
and let `o ∈ C` be an octad, with support `S` and complement `T = Sᶜ` of sixteen coordinates.
TauCeti's `shorten C s` and `puncture C s` both keep the coordinates in `s`.

* A nonzero word of `C` supported on `S` has weight at least `8 = #S`, so it is `o`: the
  shortening of `C` to `S` is the repetition code on `S`, spanned by the restriction of `o`.
* The puncturing of `C` to `S` is dual to the shortening of the dual of `C`, which is `C`.  So it
  is the dual of the repetition code, the even-weight code on `S`, of dimension 7.
* By rank–nullity, the shortening `D` of `C` to `T`, the words of `C` vanishing on `S`, read on
  `T`, has dimension `12 - 7 = 5`.

The all-ones word lies in the self-dual code `C`, so `D` contains the all-ones word on `T`, the
restriction of `o + 1`.  If `d ∈ D` is neither `0` nor the all-ones word, then `d` and its
complement `d + 1` both have weight at least 8 and their weights add up to 16, so both are 8.

## Main statements

* `TauCeti.hammingNorm_add_hammingNorm_add_hammingNorm_add`: the weights of binary words `x`, `y`
  and `x + y` add up to twice the size of the union of the supports of `x` and `y`.
* `TauCeti.BinaryCode.IsDoublyEven.exists_hammingNorm_eq_eight`: a doubly-even binary code of
  length `n ≥ 14` and dimension at least `n - 12` whose nonzero words have weight at least 8
  contains a word of weight 8.
* `TauCeti.BinaryCode.IsTypeII.exists_hammingNorm_eq_eight`: a Type II binary code of length 24
  whose nonzero words have weight at least 8 contains a word of weight 8.
* `TauCeti.BinaryCode.shorten_eq_and_puncture_eq_and_finrank_shorten_compl_of_hammingNorm_eq_eight`:
  for an octad `o` of a self-dual code of length 24 with minimum weight at least 8, the shortening
  to the support `S` of `o` is the repetition code, the puncturing to `S` is the even-weight code,
  and the shortening to `Sᶜ` has dimension 5.
* `TauCeti.BinaryCode.card_setOf_ne_zero_eq_eight`: the support `S` of an octad has eight
  coordinates.
* `TauCeti.BinaryCode.card_compl_setOf_ne_zero_eq_sixteen`: in length 24, the complement `Sᶜ`
  of the support of an octad has sixteen coordinates.
* `TauCeti.BinaryCode.one_mem_shorten_compl_and_hammingNorm_eq_eight`: the shortening to `Sᶜ`
  contains the all-ones word, and its other nonzero words have weight 8.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- For binary words, the weights of `x`, `y` and `x + y` add up to twice the size of the union of
the supports of `x` and `y`. -/
theorem hammingNorm_add_hammingNorm_add_hammingNorm_add (x y : ι → ZMod 2) :
    hammingNorm x + hammingNorm y + hammingNorm (x + y) =
      2 * (Finset.univ.filter fun i ↦ x i ≠ 0 ∨ y i ≠ 0).card := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (a b : ZMod 2) :
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) =
        2 * (if a ≠ 0 ∨ b ≠ 0 then 1 else 0 : ℕ) := by
    decide +revert
  exact h (x i) (y i)

namespace BinaryCode

variable {C : LinearCode (ZMod 2) ι}

/-- A doubly-even binary code of length `n ≥ 14` and dimension at least `n - 12` whose nonzero
words have weight at least 8 contains a word of weight 8.  The words vanishing on `n - 14` fixed
coordinates form a subspace of dimension at least 2, and of the three nonzero words in a
two-dimensional subspace of it, one has weight 8.

The bound `n ≥ 14` is sharp.  For `n ≤ 12` the zero code satisfies the other hypotheses.  For
`n = 13`, append a zero coordinate to the repetition code of length 12: the result is doubly even,
has dimension `1 = 13 - 12`, and its only nonzero word has weight 12. -/
theorem IsDoublyEven.exists_hammingNorm_eq_eight (hC : IsDoublyEven C)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : 14 ≤ Fintype.card ι)
    (hk : Fintype.card ι ≤ Module.finrank (ZMod 2) C + 12) :
    ∃ x ∈ C, hammingNorm x = 8 := by
  classical
  -- Fix `n - 14` coordinates `t`; the words of `C` vanishing on `t` form a subspace `W`.
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι - 14) (by simp)
  set W := C ⊓ Submodule.pi (t : Set ι) fun _ ↦ (⊥ : Submodule (ZMod 2) (ZMod 2)) with hW
  have hWC : W ≤ C := inf_le_left
  have hvanish {x : ι → ZMod 2} (hx : x ∈ W) (i : ι) (hi : i ∈ t) : x i = 0 :=
    (Submodule.mem_bot _).mp (Submodule.mem_pi.mp (Submodule.mem_inf.mp hx).2 i hi)
  -- Shortening deletes `n - 14` coordinates, so `W` has dimension at least 2.
  have hdim : 2 ≤ Module.finrank (ZMod 2) W := by
    have h := finrank_le_finrank_shorten_add_ncard_compl C (t : Set ι)ᶜ
    rw [finrank_shorten_eq, compl_compl, Set.ncard_coe_finset, ht, ← hW] at h
    omega
  -- Choose a nonzero `u ∈ W`, and `v ∈ W` outside the line spanned by `u`.
  obtain ⟨u, huW, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun h ↦ by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, hvW, hv⟩ := exists_mem_notMem_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank
    ((Submodule.span_singleton_le_iff_mem u W).mpr huW)
    (by rw [finrank_span_singleton hu]; omega))
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ zero_mem _)
  have huv : u + v ≠ 0 := fun h ↦
    hv (eq_neg_of_add_eq_zero_right h ▸ neg_mem (Submodule.mem_span_singleton_self u))
  -- The supports of `u` and `v` lie in the fourteen coordinates outside `t`.
  have hsupp : (Finset.univ.filter fun i ↦ u i ≠ 0 ∨ v i ≠ 0).card ≤ 14 := by
    calc (Finset.univ.filter fun i ↦ u i ≠ 0 ∨ v i ≠ 0).card ≤ tᶜ.card :=
          Finset.card_le_card fun i hi ↦ Finset.mem_compl.mpr fun hit ↦ by
            simp [hvanish huW i hit, hvanish hvW i hit] at hi
      _ = 14 := by rw [Finset.card_compl, ht]; omega
  have hsum := hammingNorm_add_hammingNorm_add_hammingNorm_add u v
  have huC := hWC huW
  have hvC := hWC hvW
  have huvC := C.add_mem huC hvC
  have h₁ := isDoublyEven_iff.mp hC u huC
  have h₂ := isDoublyEven_iff.mp hC v hvC
  have h₃ := isDoublyEven_iff.mp hC (u + v) huvC
  have h₄ := hmin u huC hu
  have h₅ := hmin v hvC hv0
  have h₆ := hmin (u + v) huvC huv
  -- Three multiples of four, each at least 8, with sum at most 28: one of them is 8.
  obtain h | h | h : hammingNorm u = 8 ∨ hammingNorm v = 8 ∨ hammingNorm (u + v) = 8 := by omega
  exacts [⟨u, huC, h⟩, ⟨v, hvC, h⟩, ⟨u + v, huvC, h⟩]

/-- Check that the bound `14 ≤ Fintype.card ι` in
`TauCeti.BinaryCode.IsDoublyEven.exists_hammingNorm_eq_eight` cannot be lowered to 13: the code of
length 13 spanned by the word with twelve ones followed by a zero meets the other hypotheses and
has no word of weight 8. -/
example : ∃ C : LinearCode (ZMod 2) (Fin 13), IsDoublyEven C ∧
    (∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) ∧
    Fintype.card (Fin 13) ≤ Module.finrank (ZMod 2) C + 12 ∧ ¬∃ x ∈ C, hammingNorm x = 8 := by
  let v : Fin 13 → ZMod 2 := fun i ↦ if i = 12 then 0 else 1
  have hv : ∀ x ∈ Submodule.span (ZMod 2) {v}, x = 0 ∨ x = v := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp
  have hv12 : hammingNorm v = 12 := by decide
  refine ⟨Submodule.span (ZMod 2) {v}, isDoublyEven_iff.mpr fun x hx ↦ ?_,
    fun x hx hx0 ↦ ?_, ?_, ?_⟩
  · rcases hv x hx with rfl | rfl <;> simp [hv12]
  · rcases hv x hx with rfl | rfl
    · exact absurd rfl hx0
    · simp [hv12]
  · rw [finrank_span_singleton (by decide : v ≠ 0)]
    simp
  · rintro ⟨x, hx, h8⟩
    rcases hv x hx with rfl | rfl <;> simp_all

/-- A Type II binary code of length 24 whose nonzero words have weight at least 8 contains a
word of weight 8.  Its dimension is 12, so this is
`TauCeti.BinaryCode.IsDoublyEven.exists_hammingNorm_eq_eight`. -/
theorem IsTypeII.exists_hammingNorm_eq_eight (hC : IsTypeII C)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : Fintype.card ι = 24) :
    ∃ x ∈ C, hammingNorm x = 8 := by
  have hdim := hC.isSelfDual.two_mul_finrank_eq_card
  exact hC.isDoublyEven.exists_hammingNorm_eq_eight hmin (by omega) (by omega)

/-! ### Shortening and puncturing at an octad -/

/-- Let `C` be a self-dual binary code of length 24 whose nonzero words have weight at least 8, and
let `o ∈ C` be an octad, with support `S = {i | o i ≠ 0}`.

* The words of `C` supported on `S` are `0` and `o`: the shortening of `C` to `S` is the
  repetition code on `S`.
* The puncturing of `C` to `S` is the even-weight code on `S`: by self-duality it is the dual of
  the repetition code.
* The shortening of `C` to `Sᶜ`, the words of `C` vanishing on `S`, read on `Sᶜ`, has dimension
  `12 - 7 = 5`. -/
theorem shorten_eq_and_puncture_eq_and_finrank_shorten_compl_of_hammingNorm_eq_eight
    (hC : C.IsSelfDual) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : Fintype.card ι = 24)
    {o : ι → ZMod 2} (ho : o ∈ C) (ho8 : hammingNorm o = 8) :
    shorten C {i | o i ≠ 0} = repetitionCode (ZMod 2) {i | o i ≠ 0} ∧
      puncture C {i | o i ≠ 0} = singleParityCheckCode (ZMod 2) {i | o i ≠ 0} ∧
      Module.finrank (ZMod 2) (shorten C {i | o i ≠ 0}ᶜ) = 5 := by
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hS : shorten C {i | o i ≠ 0} = repetitionCode (ZMod 2) {i | o i ≠ 0} := by
    ext y
    rw [mem_shorten, mem_repetitionCode]
    constructor
    · rintro ⟨x, hx, hx0, hxy⟩
      obtain rfl | hx' := eq_or_ne x 0
      · exact ⟨0, funext hxy⟩
      -- The support of `x` lies in `S` and has at least `8 = #S` elements, so it is `S`.
      have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0) = Finset.univ.filter fun i ↦ o i ≠ 0 :=
        Finset.eq_of_subset_of_card_le (fun i hi ↦ by simpa using mt (hx0 i) (by simpa using hi))
          (ho8.le.trans (hmin x hx hx'))
      refine ⟨1, funext fun j ↦ (hone _ ?_).symm.trans (hxy j)⟩
      simpa using (Finset.ext_iff.mp hsupp j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    · rintro ⟨a, rfl⟩
      refine ⟨a • o, C.smul_mem a ho, fun i hi ↦ ?_, fun j ↦ ?_⟩
      · have hi : o i = 0 := by simpa using hi
        simp [hi]
      · simp [hone _ j.2]
  have hE : puncture C {i | o i ≠ 0} = singleParityCheckCode (ZMod 2) {i | o i ≠ 0} := by
    rw [← Submodule.euclideanDual_euclideanDual (puncture C _), euclideanDual_puncture,
      hC.euclideanDual_eq, hS, euclideanDual_repetitionCode]
  have hcard : Fintype.card {i | o i ≠ 0} = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact (natCard_subtype_apply_ne_zero o).trans ho8
  have h := finrank_puncture_add_finrank_shorten_compl C {i | o i ≠ 0}
  rw [hE, finrank_singleParityCheckCode, hcard] at h
  have hdim := hC.two_mul_finrank_eq_card
  exact ⟨hS, hE, by omega⟩

/-- The support of a word of weight 8 has eight coordinates. -/
theorem card_setOf_ne_zero_eq_eight {o : ι → ZMod 2} (ho8 : hammingNorm o = 8) :
    Fintype.card ↥{i | o i ≠ 0} = 8 := by
  rw [← Nat.card_eq_fintype_card]
  exact (natCard_subtype_apply_ne_zero o).trans ho8

/-- In length 24, the complement of the support of a word of weight 8 has sixteen coordinates. -/
theorem card_compl_setOf_ne_zero_eq_sixteen (hn : Fintype.card ι = 24) {o : ι → ZMod 2}
    (ho8 : hammingNorm o = 8) : Fintype.card ↥{i | o i ≠ 0}ᶜ = 16 := by
  have h : Nat.card ↥{i | o i ≠ 0} = 8 := (natCard_subtype_apply_ne_zero o).trans ho8
  rw [Fintype.card_compl_set, ← Nat.card_eq_fintype_card (α := ↥{i | o i ≠ 0}), h, hn]

/-- Let `C` be a self-dual binary code of length 24 whose nonzero words have weight at least 8, and
let `o ∈ C` be an octad, with support `S = {i | o i ≠ 0}`.  The shortening `D` of `C` to the
sixteen coordinates of `Sᶜ` contains the all-ones word, the restriction of `o + 1`, and every
other nonzero word of `D` has weight 8: it and its complement have weight at least 8, and their
weights add up to 16.  The weights are those of the words of `C` vanishing on `S`. -/
theorem one_mem_shorten_compl_and_hammingNorm_eq_eight
    (hC : C.IsSelfDual) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : Fintype.card ι = 24)
    {o : ι → ZMod 2} (ho : o ∈ C) (ho8 : hammingNorm o = 8) :
    (1 : ↥{i | o i ≠ 0}ᶜ → ZMod 2) ∈ shorten C {i | o i ≠ 0}ᶜ ∧
      ∀ d ∈ shorten C {i | o i ≠ 0}ᶜ, d ≠ 0 → d ≠ 1 → hammingNorm d = 8 := by
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  -- A word of the shortened code has the weight of the codeword it comes from.
  have hminD : ∀ d ∈ shorten C {i | o i ≠ 0}ᶜ, d ≠ 0 → 8 ≤ hammingNorm d := by
    intro d hd hd0
    obtain ⟨x, hx, hx0, hxd⟩ := mem_shorten.mp hd
    have hxd' : ({i | o i ≠ 0}ᶜ : Set ι).domRestrict x = d := funext hxd
    have hx0' : ({i | o i ≠ 0}ᶜᶜ : Set ι).domRestrict x = 0 := funext fun i ↦ hx0 i i.2
    have h := hmin x hx fun h ↦ hd0 (by rw [← hxd', h]; rfl)
    rwa [hammingNorm_eq_domRestrict_add_domRestrict_compl {i | o i ≠ 0}ᶜ, hxd', hx0',
      hammingNorm_zero, add_zero] at h
  have h1 : (1 : ↥{i | o i ≠ 0}ᶜ → ZMod 2) ∈ shorten C {i | o i ≠ 0}ᶜ := by
    refine mem_shorten.mpr ⟨o + 1, C.add_mem ho (one_mem_of_isSelfDual hC), fun i hi ↦ ?_,
      fun j ↦ ?_⟩
    · have hi : o i ≠ 0 := by simpa using hi
      simp [hone _ hi, CharTwo.add_self_eq_zero]
    · simp [(not_not.mp j.2 : o j = 0)]
  have hcard := card_compl_setOf_ne_zero_eq_sixteen hn ho8
  refine ⟨h1, fun d hd hd0 hd1 ↦ ?_⟩
  have hd1' : d + 1 ≠ 0 := fun h ↦ hd1 <| by
    rw [eq_neg_of_add_eq_zero_left h]
    exact funext fun _ ↦ CharTwo.neg_eq _
  -- A binary word and its complement have weights adding up to the length.
  have hsum : hammingNorm d + hammingNorm (d + 1) = Fintype.card ↥{i | o i ≠ 0}ᶜ := by
    simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.card_eq_sum_ones _).symm
    have key (a : ZMod 2) : ((if a ≠ 0 then 1 else 0) + if a + 1 ≠ 0 then 1 else 0 : ℕ) = 1 := by
      decide +revert
    exact key (d i)
  have h₁ := hminD d hd hd0
  have h₂ := hminD (d + 1) (add_mem hd h1) hd1'
  omega

end BinaryCode

end TauCeti
