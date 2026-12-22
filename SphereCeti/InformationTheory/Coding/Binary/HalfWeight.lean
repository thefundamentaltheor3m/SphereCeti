/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.InformationTheory.Coding.Binary.Basic

import TauCeti.InformationTheory.Hamming

/-!
# Half the weight modulo two on a subquotient of binary codes

Let `A` and `B` be binary codes on the same coordinates, with `A` doubly even and orthogonal to
`B`.  For `y ∈ B` and `a ∈ A`, the weights satisfy

`wt (y + a) + 2 · #(supp y ∩ supp a) = wt y + wt a`,

where `wt a` is a multiple of four and `#(supp y ∩ supp a)` is even, since `y ⬝ a = 0`.  So
`wt (y + a) ≡ wt y` modulo four, and half the weight modulo two, `⌊wt / 2⌋ mod 2`, is a function
on the subquotient `B ⧸ A`: `TauCeti.BinaryCode.halfWeightParity`.

Cutting a Type II code of length 24 at an octad produces two such subquotients: the even-weight
code modulo the repetition code on the eight coordinates of the octad, and
`RM(1, 4)^⊥ ⧸ RM(1, 4)` on the remaining sixteen.  The repetition code on `κ` is doubly even when
`4` divides `#κ`, and it is the dual of the even-weight code.

## Main definitions

* `TauCeti.BinaryCode.halfWeightParity`: half the weight of a representative, modulo two, of a
  class in `B ⧸ A`.

## Main statements

* `TauCeti.BinaryCode.natCast_hammingNorm_div_two_eq_of_sub_mem`: if `A` is doubly even and
  orthogonal to `B`, then two words `x` and `y ∈ B` with `x - y ∈ A` have the same half weight
  modulo two.
* `TauCeti.BinaryCode.halfWeightParity_mk`: under the same hypotheses, the half-weight parity of
  the class of `u ∈ B` is `⌊wt u / 2⌋ mod 2`.
* `TauCeti.BinaryCode.isDoublyEven_repetitionCode`: the binary repetition code is doubly even when
  `4` divides the length.
-/

public section

namespace TauCeti.BinaryCode

open Submodule

variable {κ : Type*} [Fintype κ] {A B : LinearCode (ZMod 2) κ}

/-- If `A` is doubly even and orthogonal to `B`, then half the weight modulo two of a word `x`
equals that of `y ∈ B` whenever `x - y ∈ A`: the weight of `x = y + (x - y)` is congruent to that
of `y` modulo four. -/
theorem natCast_hammingNorm_div_two_eq_of_sub_mem (hA : IsDoublyEven A)
    (hAB : A ≤ euclideanDual B) {x y : κ → ZMod 2} (hy : y ∈ B) (hxy : x - y ∈ A) :
    ((hammingNorm x / 2 : ℕ) : ZMod 2) = (hammingNorm y / 2 : ℕ) := by
  have h := hammingNorm_add_add_two_mul_card_support_inter y (x - y)
  rw [add_sub_cancel] at h
  have h₄ := isDoublyEven_iff.mp hA _ hxy
  -- The supports of `y` and `x - y` meet in an even number of coordinates.
  have h₂ : 2 ∣ (Finset.univ.filter fun i ↦ y i ≠ 0 ∧ (x - y) i ≠ 0).card := by
    rw [← ZMod.natCast_eq_zero_iff, ← dotProduct_eq_card_support_inter]
    exact mem_euclideanDual.mp (hAB hxy) y hy
  rw [ZMod.natCast_eq_natCast_iff']
  omega

/-- Half the weight modulo two of a class in the subquotient `B ⧸ A`, computed from a chosen
representative.  When `A` is doubly even and orthogonal to `B`, it does not depend on the
representative (`TauCeti.BinaryCode.halfWeightParity_mk`). -/
noncomputable def halfWeightParity (x : B ⧸ A.submoduleOf B) : ZMod 2 :=
  (hammingNorm ((Quotient.out x : B) : κ → ZMod 2) / 2 : ℕ)

/-- If `A` is doubly even and orthogonal to `B`, the half-weight parity of the class of `u ∈ B`
in `B ⧸ A` is half the weight of `u`, modulo two. -/
theorem halfWeightParity_mk (hA : IsDoublyEven A) (hAB : A ≤ euclideanDual B) (u : B) :
    halfWeightParity (Submodule.Quotient.mk u : B ⧸ A.submoduleOf B) =
      (hammingNorm (u : κ → ZMod 2) / 2 : ℕ) := by
  -- The chosen representative differs from `u` by a word of `A`.
  have h := (Submodule.Quotient.eq (A.submoduleOf B)).mp
    (Submodule.Quotient.mk_out (Submodule.Quotient.mk u : B ⧸ A.submoduleOf B))
  rw [submoduleOf, mem_comap, subtype_apply, Submodule.coe_sub] at h
  exact natCast_hammingNorm_div_two_eq_of_sub_mem hA hAB u.2 h

/-- The binary repetition code is doubly even when `4` divides the length: its words are `0` and
the all-ones word. -/
theorem isDoublyEven_repetitionCode (h : 4 ∣ Fintype.card κ) :
    IsDoublyEven (repetitionCode (ZMod 2) κ) := by
  refine isDoublyEven_iff.mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := (mem_repetitionCode _ _).mp hx
  rw [hammingNorm_const]
  split_ifs
  exacts [dvd_zero 4, h]

end TauCeti.BinaryCode
