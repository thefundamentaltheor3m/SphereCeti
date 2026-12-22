/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.InformationTheory.Coding.Binary.HalfWeight
public import SphereCeti.InformationTheory.Coding.Gluing
public import TauCeti.InformationTheory.Coding.Elementary.SingleParityCheck

import Mathlib.Data.Sym.Card

/-!
# Equivalences of the even-weight code modulo the repetition code on eight points

Let `S` be a set of eight coordinates, `E` the binary even-weight code on `S` and `R = {0, 1}`
the repetition code.  Half the weight modulo two is a function on `E ⧸ R`
(`TauCeti.BinaryCode.halfWeightParity`).  A bijection `σ : S' ≃ S` induces a linear equivalence
`σ_*` of the quotients, sending `[u]` to `[u ∘ σ]`, and it preserves the half-weight parity.
Conversely, every linear equivalence `φ` between two such quotients that preserves the half-weight
parity is `σ_*` for a bijection `σ` of the coordinates.

* A class of half-weight parity `1` has representatives `u` and `u + 1` of weights `w` and `8 - w`
  with `w ≡ 2` modulo four, so it has exactly one representative of weight 2.  The classes of
  half-weight parity `1` are therefore the 28 classes `[e_a + e_b]` of the pairs `{a, b}`.
* For distinct pairs `P` and `Q`, the class `[P] + [Q] = [P + Q]` has half-weight parity `1`
  exactly when `P` and `Q` meet: `P + Q` has weight 2 if they meet and weight 4 otherwise.
* So `φ` induces a bijection of the pairs under which two pairs meet exactly when their images
  meet.  On at least five points, such a bijection is induced by a bijection of the points
  (`Sym2.exists_equiv_map_eq_of_forall_exists_mem_iff`).  The pairs through a point meet pairwise,
  and four or more pairwise-meeting pairs have a common point
  (`Sym2.exists_forall_mem_of_forall_exists_mem`): three pairwise-meeting pairs without a common
  point form a triangle, and no other pair meets all three of its sides.  So the pairs through `a`
  are carried to the pairs through a point `σ a`.
* The words `e_a + e_{a₀}` span `E`, so `φ` agrees with `σ_*` everywhere.

## Main definitions

* `TauCeti.singleParityCheckQuotientReindex R σ`: for `σ : κ ≃ ι`, the equivalence of the
  single-parity-check codes modulo the repetition codes sending `[u]` to `[u ∘ σ]`.

## Main statements

* `Sym2.exists_forall_mem_of_forall_exists_mem`: four or more distinct unordered pairs which meet
  pairwise have a common point.
* `Sym2.exists_equiv_map_eq_of_forall_exists_mem_iff`: on at least five points, a bijection of
  the non-diagonal pairs under which two pairs meet exactly when their images meet is induced by
  a bijection of the points.
* `TauCeti.map_funCongrLeft_repetitionCode`: a relabelling of the coordinates carries the
  repetition code onto the repetition code.
* `TauCeti.BinaryCode.halfWeightParity_singleParityCheckQuotientReindex`: on eight points, `σ_*`
  preserves the half-weight parity.
* `TauCeti.BinaryCode.exists_eq_singleParityCheckQuotientReindex`: on eight points, a linear
  equivalence of the even-weight codes modulo the repetition codes that preserves the half-weight
  parity is `σ_*` for a bijection `σ` of the coordinates.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932),
  150–168: `Sym2.exists_equiv_map_eq_of_forall_exists_mem_iff` is the case of complete graphs of
  his theorem on line graphs.
-/

public section

namespace Sym2

variable {α β ι : Type*}

/-- **Pairwise-meeting pairs have a common point.**  If `f` is an injective family of at least
four unordered pairs, any two of which meet, then all of them contain a common point.

Otherwise take `f i₁ = {x, y}`, a pair `f i₂` avoiding `x` and a pair `f i₃` avoiding `y`.  They
meet `f i₁` and each other, so they are `{y, z}` and `{x, z}`.  A fourth pair meets all three
sides of the triangle `x, y, z` and is none of them, which is impossible. -/
theorem exists_forall_mem_of_forall_exists_mem [Fintype ι] (hι : 4 ≤ Fintype.card ι)
    {f : ι → Sym2 α} (hf : Function.Injective f)
    (hmeet : ∀ i j, ∃ a ∈ f i, a ∈ f j) : ∃ a, ∀ i, a ∈ f i := by
  classical
  by_contra! h
  obtain ⟨i₁⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, y, h₁⟩ : ∃ x y, f i₁ = s(x, y) := Sym2.inductionOn (f i₁) fun x y ↦ ⟨x, y, rfl⟩
  obtain ⟨i₂, hx₂⟩ := h x
  obtain ⟨i₃, hy₃⟩ := h y
  obtain ⟨z, h₂⟩ : ∃ z, f i₂ = s(y, z) := by
    obtain ⟨a, ha₂, ha₁⟩ := hmeet i₂ i₁
    rw [h₁, mem_iff] at ha₁
    obtain rfl | rfl := ha₁
    · exact absurd ha₂ hx₂
    · exact mem_iff_exists.mp ha₂
  obtain ⟨w, h₃⟩ : ∃ w, f i₃ = s(x, w) := by
    obtain ⟨a, ha₃, ha₁⟩ := hmeet i₃ i₁
    rw [h₁, mem_iff] at ha₁
    obtain rfl | rfl := ha₁
    · exact mem_iff_exists.mp ha₃
    · exact absurd ha₃ hy₃
  -- A fourth index `i₄`.
  obtain ⟨i₄, -, hi₄⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i₁, i₂, i₃} : Finset ι)) (t := Finset.univ)
    (Finset.card_le_three.trans_lt (by rw [Finset.card_univ]; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₄
  obtain ⟨u, v, h₄⟩ : ∃ u v, f i₄ = s(u, v) := Sym2.inductionOn (f i₄) fun u v ↦ ⟨u, v, rfl⟩
  have h41 := hf.ne hi₄.1
  have h42 := hf.ne hi₄.2.1
  have h43 := hf.ne hi₄.2.2
  have m41 := hmeet i₄ i₁
  have m42 := hmeet i₄ i₂
  have m43 := hmeet i₄ i₃
  have m23 := hmeet i₂ i₃
  simp only [h₁, h₂, h₃, h₄] at h41 h42 h43 m41 m42 m43 m23 hx₂ hy₃
  clear h₁ h₂ h₃ h₄ h hmeet hf hi₄
  simp only [mem_iff, ne_eq, Sym2.eq, rel_iff, exists_eq_or_imp, exists_eq_left] at *
  grind

/-- Under a meeting-preserving injection of the non-diagonal pairs of at least five points, the
images of the pairs through a point `a` have a common point. -/
private theorem exists_forall_mem_apply_mk [Fintype α] (hα : 5 ≤ Fintype.card α)
    (f : {z : Sym2 α // ¬z.IsDiag} → {z : Sym2 β // ¬z.IsDiag}) (hinj : Function.Injective f)
    (hf : ∀ z w : {z : Sym2 α // ¬z.IsDiag}, (∃ a ∈ (z : Sym2 α), a ∈ (w : Sym2 α)) →
      ∃ b ∈ (f z : Sym2 β), b ∈ (f w : Sym2 β)) (a : α) :
    ∃ b, ∀ c (hc : a ≠ c), b ∈ (f ⟨s(a, c), hc⟩ : Sym2 β) := by
  classical
  have hcard : 4 ≤ Fintype.card {c // a ≠ c} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq']
    omega
  obtain ⟨b, hb⟩ := exists_forall_mem_of_forall_exists_mem hcard
    (f := fun c ↦ (f ⟨s(a, c), c.2⟩ : Sym2 β))
    (fun c c' h ↦ Subtype.ext (congr_right.mp (congrArg Subtype.val (hinj (Subtype.ext h)))))
    (fun c c' ↦ hf _ _ ⟨a, mem_mk_left a c, mem_mk_left a c'⟩)
  exact ⟨b, fun c hc ↦ hb ⟨c, hc⟩⟩

/-- If `g a` lies on the images of the pairs through `a`, and `h b` on the preimages of the pairs
through `b`, then `h (g a) = a`: it lies on two pairs through `a`. -/
private theorem apply_apply_eq {f : {z : Sym2 α // ¬z.IsDiag} ≃ {z : Sym2 β // ¬z.IsDiag}}
    {g : α → β} {h : β → α} (hg : ∀ a c (hc : a ≠ c), g a ∈ (f ⟨s(a, c), hc⟩ : Sym2 β))
    (hh : ∀ b d (hd : b ≠ d), h b ∈ (f.symm ⟨s(b, d), hd⟩ : Sym2 α)) {a c₁ c₂ : α}
    (h₁ : a ≠ c₁) (h₂ : a ≠ c₂) (h₁₂ : c₁ ≠ c₂) : h (g a) = a := by
  have key {c : α} (hc : a ≠ c) : h (g a) ∈ s(a, c) := by
    obtain ⟨d, hd⟩ := mem_iff_exists.mp (hg a c hc)
    have hd' : g a ≠ d := by
      have := (f ⟨s(a, c), hc⟩).2
      rwa [hd, mk_isDiag_iff] at this
    have he : (⟨s(g a, d), hd'⟩ : {z : Sym2 β // ¬z.IsDiag}) = f ⟨s(a, c), hc⟩ :=
      Subtype.ext hd.symm
    have := hh (g a) d hd'
    rwa [he, Equiv.symm_apply_apply] at this
  have k₁ := mem_iff.mp (key h₁)
  have k₂ := mem_iff.mp (key h₂)
  grind

/-- Two distinct points other than a given point, in a set of at least three points. -/
private theorem exists_ne_ne_ne {γ : Type*} [Fintype γ] (hγ : 3 ≤ Fintype.card γ) (a : γ) :
    ∃ c₁ c₂, a ≠ c₁ ∧ a ≠ c₂ ∧ c₁ ≠ c₂ := by
  classical
  obtain ⟨c₁, -, hc₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a} : Finset γ)) (t := Finset.univ) (by rw [Finset.card_univ]; simp; omega)
  obtain ⟨c₂, -, hc₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, c₁} : Finset γ)) (t := Finset.univ)
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₁ hc₂
  exact ⟨c₁, c₂, Ne.symm hc₁, Ne.symm hc₂.1, Ne.symm hc₂.2⟩

/-- **Meeting-preserving bijections of pairs come from bijections of points.**  Let `α` have at
least five points.  A bijection `f` between the non-diagonal unordered pairs of `α` and of `β`,
under which two pairs meet exactly when their images meet, is induced by a bijection
`σ : α ≃ β`: `f {a, c} = {σ a, σ c}`.

The pairs through `a` meet pairwise, and there are at least four of them, so their images have a
common point `σ a` (`Sym2.exists_forall_mem_of_forall_exists_mem`).  The same construction for
`f⁻¹` inverts `σ`, and `f {a, c}` contains the distinct points `σ a` and `σ c`.  On four points
the statement fails: exchanging each pair with its complement preserves meeting. -/
theorem exists_equiv_map_eq_of_forall_exists_mem_iff [Fintype α] [Fintype β]
    (hα : 5 ≤ Fintype.card α) (f : {z : Sym2 α // ¬z.IsDiag} ≃ {z : Sym2 β // ¬z.IsDiag})
    (hf : ∀ z w : {z : Sym2 α // ¬z.IsDiag}, (∃ a ∈ (z : Sym2 α), a ∈ (w : Sym2 α)) ↔
      ∃ b ∈ (f z : Sym2 β), b ∈ (f w : Sym2 β)) :
    ∃ σ : α ≃ β, ∀ z, (f z : Sym2 β) = (z : Sym2 α).map σ := by
  classical
  -- `β` has as many pairs as `α`, so it also has at least five points.
  have hβ : 5 ≤ Fintype.card β := by
    have h := Fintype.card_congr f
    rw [card_subtype_not_diag, card_subtype_not_diag] at h
    by_contra! hlt
    have h₁ : 10 ≤ (Fintype.card α).choose 2 := Nat.choose_le_choose 2 hα
    have h₂ : (Fintype.card β).choose 2 ≤ 6 := Nat.choose_le_choose 2 (Nat.le_of_lt_succ hlt)
    omega
  choose g hg using exists_forall_mem_apply_mk hα f f.injective fun z w ↦ (hf z w).mp
  choose h hh using exists_forall_mem_apply_mk hβ f.symm f.symm.injective fun z w hzw ↦ by
    rwa [hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let σ : α ≃ β :=
    { toFun := g
      invFun := h
      left_inv := fun a ↦ by
        obtain ⟨c₁, c₂, h₁, h₂, h₁₂⟩ := exists_ne_ne_ne (by omega) a
        exact apply_apply_eq hg hh h₁ h₂ h₁₂
      right_inv := fun b ↦ by
        obtain ⟨d₁, d₂, h₁, h₂, h₁₂⟩ := exists_ne_ne_ne (by omega) b
        exact apply_apply_eq (f := f.symm) hh hg h₁ h₂ h₁₂ }
  refine ⟨σ, ?_⟩
  rintro ⟨z, hz⟩
  induction z using Sym2.ind with
  | h a c =>
    have hac : a ≠ c := hz
    have hca : (⟨s(c, a), hac.symm⟩ : {z : Sym2 α // ¬z.IsDiag}) = ⟨s(a, c), hz⟩ :=
      Subtype.ext eq_swap
    have hgc := hg c a hac.symm
    rw [hca] at hgc
    exact (mem_and_mem_iff fun e ↦ hac (σ.injective e)).mp ⟨hg a c hac, hgc⟩

end Sym2

namespace TauCeti

open Submodule

variable (R : Type*) {ι κ : Type*}

/-- Relabelling the coordinates along a bijection `e : ι ≃ κ` carries the repetition code of
length `ι` onto the repetition code of length `κ`. -/
theorem map_funCongrLeft_repetitionCode [Semiring R] (e : ι ≃ κ) :
    (repetitionCode R ι).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] κ → R) =
      repetitionCode R κ := by
  ext y
  simp only [mem_map, mem_repetitionCode]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩

variable [Ring R] [Fintype ι] [Fintype κ]

/-- A bijection `σ : κ ≃ ι` of the coordinates induces an equivalence of the single-parity-check
codes modulo the repetition codes, sending `[u]` to `[u ∘ σ]`
(`TauCeti.singleParityCheckQuotientReindex_mk`). -/
noncomputable def singleParityCheckQuotientReindex (σ : κ ≃ ι) :
    (singleParityCheckCode R ι ⧸
        (repetitionCode R ι).submoduleOf (singleParityCheckCode R ι)) ≃ₗ[R]
      singleParityCheckCode R κ ⧸ (repetitionCode R κ).submoduleOf (singleParityCheckCode R κ) :=
  subquotientEquiv (LinearEquiv.funCongrLeft R R σ) (map_funCongrLeft_repetitionCode R σ.symm)
    (map_funCongrLeft_singleParityCheckCode R σ.symm)

variable {R}

/-- `TauCeti.singleParityCheckQuotientReindex R σ` sends `[u]` to `[v]` when `u ∘ σ = v`. -/
theorem singleParityCheckQuotientReindex_mk {σ : κ ≃ ι} {u : singleParityCheckCode R ι}
    {v : singleParityCheckCode R κ} (h : (u : ι → R) ∘ σ = v) :
    singleParityCheckQuotientReindex R σ (Submodule.Quotient.mk u) = Submodule.Quotient.mk v :=
  subquotientEquiv_mk _ _ _ h

end TauCeti

namespace TauCeti.BinaryCode

open Submodule

variable {S : Type*} [Fintype S]

/-- On a multiple of four coordinates, the half-weight parity of the class of an even-weight word
`u` modulo the repetition code is half the weight of `u`, modulo two. -/
private theorem halfWeightParity_mk_of_card (hS : 4 ∣ Fintype.card S)
    (u : singleParityCheckCode (ZMod 2) S) :
    halfWeightParity (Submodule.Quotient.mk u :
      singleParityCheckCode (ZMod 2) S ⧸
        (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S)) =
      (hammingNorm (u : S → ZMod 2) / 2 : ℕ) :=
  halfWeightParity_mk (isDoublyEven_repetitionCode hS)
    (euclideanDual_singleParityCheckCode (ZMod 2) S).ge u

/-- On eight coordinates, the equivalence `σ_*` induced by a bijection `σ` of the coordinates
preserves the half-weight parity. -/
theorem halfWeightParity_singleParityCheckQuotientReindex {S' : Type*} [Fintype S']
    (hS : Fintype.card S = 8) (hS' : Fintype.card S' = 8) (σ : S' ≃ S)
    (x : singleParityCheckCode (ZMod 2) S ⧸
      (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S)) :
    halfWeightParity (singleParityCheckQuotientReindex (ZMod 2) σ x) = halfWeightParity x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hu : (u : S → ZMod 2) ∘ σ ∈ singleParityCheckCode (ZMod 2) S' :=
    map_funCongrLeft_singleParityCheckCode (ZMod 2) σ.symm ▸ mem_map_of_mem u.2
  rw [singleParityCheckQuotientReindex_mk (v := ⟨_, hu⟩) rfl,
    halfWeightParity_mk_of_card (by rw [hS']; norm_num),
    halfWeightParity_mk_of_card (by rw [hS]; norm_num), σ.hammingNorm_comp]

/-! ### The classes of the pairs -/

section Pairs

variable [DecidableEq S]

/-- The word `e_a + e_b` of an unordered pair `{a, b}`; it is `0` when `a = b`. -/
private def pairWord : Sym2 S → S → ZMod 2 :=
  Sym2.lift ⟨fun a b ↦ Pi.single a 1 + Pi.single b 1, fun _ _ ↦ add_comm _ _⟩

omit [Fintype S] in
/-- The word of the pair `{a, b}` is `e_a + e_b`. -/
private theorem pairWord_mk (a b : S) : pairWord s(a, b) = Pi.single a 1 + Pi.single b 1 :=
  rfl

omit [Fintype S] in
/-- The word of a diagonal pair is `0`. -/
private theorem pairWord_diag (a : S) : pairWord s(a, a) = 0 := by
  ext i
  rw [pairWord_mk, Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- The word of a pair has even weight. -/
private theorem pairWord_mem (z : Sym2 S) : pairWord z ∈ singleParityCheckCode (ZMod 2) S := by
  induction z using Sym2.ind with
  | h a b =>
    rw [mem_singleParityCheckCode, pairWord_mk]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]
    decide

/-- The class of the word `e_a + e_b` of an unordered pair `{a, b}`. -/
private noncomputable def pairClass (z : Sym2 S) :
    singleParityCheckCode (ZMod 2) S ⧸
      (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S) :=
  Submodule.Quotient.mk ⟨pairWord z, pairWord_mem z⟩

omit [Fintype S] in
/-- The word of a non-diagonal pair `z` is nonzero exactly at the two points of `z`. -/
private theorem pairWord_apply_ne_zero_iff {z : Sym2 S} (hz : ¬z.IsDiag) (i : S) :
    pairWord z i ≠ 0 ↔ i ∈ z := by
  induction z using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := hz
    rw [pairWord_mk, Sym2.mem_iff, Pi.add_apply]
    rcases eq_or_ne i a with rfl | hia
    · simp [hab.symm]
    · rcases eq_or_ne i b with rfl | hib
      · simp [hia]
      · simp [hia, hib]

/-- The support of the word of a non-diagonal pair `z` is `z`. -/
private theorem filter_pairWord_ne_zero {z : Sym2 S} (hz : ¬z.IsDiag) :
    (Finset.univ.filter fun i ↦ pairWord z i ≠ 0) = z.toFinset := by
  ext i
  rw [Finset.mem_filter, pairWord_apply_ne_zero_iff hz, Sym2.mem_toFinset]
  simp

/-- The word of a non-diagonal pair has weight 2. -/
private theorem hammingNorm_pairWord {z : Sym2 S} (hz : ¬z.IsDiag) :
    hammingNorm (pairWord z) = 2 := by
  rw [hammingNorm, filter_pairWord_ne_zero hz, Sym2.card_toFinset_of_not_isDiag z hz]

/-- The class of a non-diagonal pair has half-weight parity `1`. -/
private theorem halfWeightParity_pairClass (hS : Fintype.card S = 8) {z : Sym2 S}
    (hz : ¬z.IsDiag) : halfWeightParity (pairClass z) = 1 := by
  rw [pairClass, halfWeightParity_mk_of_card (by rw [hS]; norm_num), Submodule.coe_mk,
    hammingNorm_pairWord hz]
  rfl

/-- For distinct non-diagonal pairs `z` and `w`, the class `[z] + [w]` has half-weight parity `1`
exactly when `z` and `w` meet: `z + w` has weight `4 - 2 · #(z ∩ w)`. -/
private theorem halfWeightParity_pairClass_add_eq_one_iff (hS : Fintype.card S = 8)
    {z w : Sym2 S} (hz : ¬z.IsDiag) (hw : ¬w.IsDiag) (hzw : z ≠ w) :
    halfWeightParity (pairClass z + pairClass w) = 1 ↔ ∃ a ∈ z, a ∈ w := by
  have hsum := hammingNorm_add_add_two_mul_card_support_inter (pairWord z) (pairWord w)
  have hinter : (Finset.univ.filter fun i ↦ pairWord z i ≠ 0 ∧ pairWord w i ≠ 0) =
      z.toFinset ∩ w.toFinset := by
    rw [← filter_pairWord_ne_zero hz, ← filter_pairWord_ne_zero hw, Finset.filter_and]
  rw [hinter, hammingNorm_pairWord hz, hammingNorm_pairWord hw] at hsum
  -- Two distinct pairs share at most one point.
  have hle : (z.toFinset ∩ w.toFinset).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab
    simp only [Finset.mem_inter, Sym2.mem_toFinset] at ha hb
    exact hzw (Sym2.eq_of_ne_mem hab ha.1 hb.1 ha.2 hb.2)
  have hmeet : (∃ a ∈ z, a ∈ w) ↔ 0 < (z.toFinset ∩ w.toFinset).card := by
    simp [Finset.card_pos, Finset.Nonempty]
  rw [hmeet, pairClass, pairClass, ← Submodule.Quotient.mk_add,
    halfWeightParity_mk_of_card (by rw [hS]; norm_num), Submodule.coe_add, Submodule.coe_mk,
    Submodule.coe_mk]
  obtain h | h : (z.toFinset ∩ w.toFinset).card = 0 ∨ (z.toFinset ∩ w.toFinset).card = 1 := by
    omega
  · have h4 : hammingNorm (pairWord z + pairWord w) = 4 := by omega
    rw [h, h4]
    decide
  · have h2 : hammingNorm (pairWord z + pairWord w) = 2 := by omega
    rw [h, h2]
    decide

/-- Distinct non-diagonal pairs have distinct classes: the difference of their words has weight
at most 4, so it is not the all-ones word of weight 8. -/
private theorem pairClass_injective (hS : Fintype.card S = 8) {z w : Sym2 S} (hz : ¬z.IsDiag)
    (hw : ¬w.IsDiag) (h : pairClass z = pairClass w) : z = w := by
  rw [pairClass, pairClass, Submodule.Quotient.eq', submoduleOf, mem_comap, subtype_apply,
    Submodule.coe_add, Submodule.coe_neg, Submodule.coe_mk, Submodule.coe_mk,
    mem_repetitionCode] at h
  obtain ⟨c, hc⟩ := h
  have hle : hammingNorm (Function.const S c) ≤ 4 := by
    rw [hc, ← hammingDist_eq_hammingNorm]
    calc hammingDist (pairWord z) (pairWord w)
        ≤ hammingDist (pairWord z) 0 + hammingDist 0 (pairWord w) := hammingDist_triangle _ _ _
      _ = 4 := by rw [hammingDist_zero_right, hammingDist_zero_left, hammingNorm_pairWord hz,
          hammingNorm_pairWord hw]
  have hc0 : c = 0 := by
    by_contra hc0
    rw [hammingNorm_const, ite_eq_right hc0, hS] at hle
    omega
  rw [hc0, Function.const_zero, eq_comm, neg_add_eq_zero] at hc
  refine Sym2.ext fun i ↦ ?_
  rw [← pairWord_apply_ne_zero_iff hz, ← pairWord_apply_ne_zero_iff hw, hc]

/-- A binary word of weight 2 is the word of a non-diagonal pair. -/
private theorem exists_pairWord_eq {x : S → ZMod 2} (hx : hammingNorm x = 2) :
    ∃ z : Sym2 S, ¬z.IsDiag ∧ pairWord z = x := by
  obtain ⟨a, b, hab, hfilter⟩ := Finset.card_eq_two.mp hx
  refine ⟨s(a, b), hab, funext fun i ↦ ?_⟩
  have hbin : ∀ c d : ZMod 2, (c ≠ 0 ↔ d ≠ 0) → c = d := by decide
  refine hbin _ _ ?_
  rw [pairWord_apply_ne_zero_iff (z := s(a, b)) hab, Sym2.mem_iff]
  have := Finset.ext_iff.mp hfilter i
  simpa using this.symm

/-- On eight coordinates, every class of half-weight parity `1` is the class of a non-diagonal
pair: its representatives have weights `w` and `8 - w` with `w ≡ 2` modulo four, so one of them
has weight 2. -/
private theorem exists_pairClass_eq (hS : Fintype.card S = 8)
    {x : singleParityCheckCode (ZMod 2) S ⧸
      (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S)}
    (hx : halfWeightParity x = 1) : ∃ z : Sym2 S, ¬z.IsDiag ∧ pairClass z = x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [halfWeightParity_mk_of_card (by rw [hS]; norm_num)] at hx
  have he : Even (hammingNorm (u : S → ZMod 2)) :=
    isEven_iff.mp (isEven_iff_le_singleParityCheckCode.mpr le_rfl) _ u.2
  have hle : hammingNorm (u : S → ZMod 2) ≤ 8 := hS ▸ hammingNorm_le_card_fintype
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hx
  -- The all-ones word is an even-weight word in the repetition code.
  have h1 : (1 : S → ZMod 2) ∈ singleParityCheckCode (ZMod 2) S := by
    rw [mem_singleParityCheckCode]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, hS, nsmul_eq_mul, mul_one]
    decide
  have hcls : (Submodule.Quotient.mk (u + ⟨1, h1⟩) :
      singleParityCheckCode (ZMod 2) S ⧸
        (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S)) =
      Submodule.Quotient.mk u := by
    rw [Submodule.Quotient.eq, add_sub_cancel_left, submoduleOf, mem_comap, subtype_apply,
      Submodule.coe_mk, mem_repetitionCode]
    exact ⟨1, rfl⟩
  -- A word and its complement have weights adding up to the length.
  have hcompl : hammingNorm (u : S → ZMod 2) + hammingNorm ((u : S → ZMod 2) + 1) = 8 := by
    rw [← hS]
    simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.card_eq_sum_ones _).symm
    have key (a : ZMod 2) : ((if a ≠ 0 then 1 else 0) + if a + 1 ≠ 0 then 1 else 0 : ℕ) = 1 := by
      decide +revert
    exact key _
  obtain ⟨k, hk⟩ := he
  obtain h2 | h6 : hammingNorm (u : S → ZMod 2) = 2 ∨ hammingNorm (u : S → ZMod 2) = 6 := by
    omega
  · obtain ⟨z, hz, hzu⟩ := exists_pairWord_eq h2
    exact ⟨z, hz, congrArg Submodule.Quotient.mk (Subtype.ext hzu)⟩
  · obtain ⟨z, hz, hzu⟩ := exists_pairWord_eq (x := (u : S → ZMod 2) + 1) (by omega)
    exact ⟨z, hz, (congrArg Submodule.Quotient.mk (Subtype.ext hzu)).trans hcls⟩

/-- On eight coordinates, the non-diagonal pairs correspond to the classes of half-weight
parity `1`. -/
private noncomputable def pairEquiv (hS : Fintype.card S = 8) :
    {z : Sym2 S // ¬z.IsDiag} ≃
      {x : singleParityCheckCode (ZMod 2) S ⧸
        (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S) //
          halfWeightParity x = 1} :=
  Equiv.ofBijective (fun z ↦ ⟨pairClass z, halfWeightParity_pairClass hS z.2⟩)
    ⟨fun z w h ↦ Subtype.ext (pairClass_injective hS z.2 w.2 (congrArg Subtype.val h)),
      fun x ↦
        have h := exists_pairClass_eq hS x.2
        ⟨⟨h.choose, h.choose_spec.1⟩, Subtype.ext h.choose_spec.2⟩⟩

/-- The pair `z` corresponds to its class. -/
private theorem coe_pairEquiv_apply (hS : Fintype.card S = 8) (z : {z : Sym2 S // ¬z.IsDiag}) :
    (pairEquiv hS z : singleParityCheckCode (ZMod 2) S ⧸
      (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S)) =
        pairClass (z : Sym2 S) :=
  rfl

omit [Fintype S] in
/-- The word of a pair, relabelled along `σ.symm`, is the word of the image pair. -/
private theorem pairWord_comp_symm {S' : Type*} [DecidableEq S'] (σ : S ≃ S') (z : Sym2 S) :
    pairWord z ∘ σ.symm = pairWord (z.map σ) := by
  induction z using Sym2.ind with
  | h a b =>
    ext j
    simp only [Function.comp_apply, pairWord_mk, Sym2.map_mk, Pi.add_apply, Pi.single_apply,
      Equiv.symm_apply_eq]

end Pairs

/-! ### Linear equivalences preserving the half-weight parity -/

/-- **Linear equivalences preserving the half-weight parity come from coordinate bijections.**
Let `S` and `S'` have eight points each.  A linear equivalence `φ` from the even-weight code
modulo the repetition code on `S` to that on `S'` which preserves the half-weight parity is
`σ_*` for a bijection `σ : S' ≃ S`: `φ [u] = [u ∘ σ]` for every even-weight word `u` on `S`.

The classes of half-weight parity `1` are the classes of the 28 pairs, two of which meet exactly
when their sum has half-weight parity `1`; so `φ` permutes the pairs preserving meeting, and is
induced on them by a bijection of the points
(`Sym2.exists_equiv_map_eq_of_forall_exists_mem_iff`).  The words of the pairs span the
even-weight code. -/
theorem exists_eq_singleParityCheckQuotientReindex {S' : Type*} [Fintype S']
    (hS : Fintype.card S = 8) (hS' : Fintype.card S' = 8)
    (φ : (singleParityCheckCode (ZMod 2) S ⧸
        (repetitionCode (ZMod 2) S).submoduleOf (singleParityCheckCode (ZMod 2) S)) ≃ₗ[ZMod 2]
      singleParityCheckCode (ZMod 2) S' ⧸
        (repetitionCode (ZMod 2) S').submoduleOf (singleParityCheckCode (ZMod 2) S'))
    (hφ : ∀ x, halfWeightParity (φ x) = halfWeightParity x) :
    ∃ σ : S' ≃ S, φ = singleParityCheckQuotientReindex (ZMod 2) σ := by
  classical
  -- The bijection of the pairs induced by `φ`.
  let f : {z : Sym2 S // ¬z.IsDiag} ≃ {z : Sym2 S' // ¬z.IsDiag} :=
    (pairEquiv hS).trans ((φ.toEquiv.subtypeEquiv fun x ↦
      iff_of_eq (congrArg (· = 1) (hφ x).symm)).trans (pairEquiv hS').symm)
  have hf (z : {z : Sym2 S // ¬z.IsDiag}) :
      pairClass (f z : Sym2 S') = φ (pairClass (z : Sym2 S)) := by
    rw [← coe_pairEquiv_apply hS', Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨σ, hσ⟩ := Sym2.exists_equiv_map_eq_of_forall_exists_mem_iff (by omega) f
    fun z w ↦ by
      by_cases hzw : z = w
      · subst hzw
        exact iff_of_true ⟨_, Sym2.out_fst_mem _, Sym2.out_fst_mem _⟩
          ⟨_, Sym2.out_fst_mem _, Sym2.out_fst_mem _⟩
      have hzw' : (z : Sym2 S) ≠ w := fun h ↦ hzw (Subtype.ext h)
      have hfzw : (f z : Sym2 S') ≠ f w := fun h ↦ hzw (f.injective (Subtype.ext h))
      rw [← halfWeightParity_pairClass_add_eq_one_iff hS z.2 w.2 hzw',
        ← halfWeightParity_pairClass_add_eq_one_iff hS' (f z).2 (f w).2 hfzw, hf, hf, ← map_add,
        hφ]
  refine ⟨σ.symm, ?_⟩
  -- `φ` and `σ_*` agree on the classes of the pairs.
  have hpair (z : Sym2 S) :
      φ (pairClass z) = singleParityCheckQuotientReindex (ZMod 2) σ.symm (pairClass z) := by
    rw [pairClass, singleParityCheckQuotientReindex_mk (v := ⟨_, pairWord_mem (z.map σ)⟩)
      (pairWord_comp_symm σ z)]
    by_cases hz : z.IsDiag
    · induction z using Sym2.ind with
      | h a b =>
        obtain rfl : a = b := hz
        have h0' : (⟨pairWord s(a, a), pairWord_mem _⟩ : singleParityCheckCode (ZMod 2) S) = 0 :=
          Subtype.ext (pairWord_diag a)
        have h0'' : (⟨pairWord (s(a, a).map σ), pairWord_mem _⟩ :
            singleParityCheckCode (ZMod 2) S') = 0 := Subtype.ext (pairWord_diag (σ a))
        rw [h0', h0'', Submodule.Quotient.mk_zero, Submodule.Quotient.mk_zero, map_zero]
    · have h := hf ⟨z, hz⟩
      rw [hσ] at h
      exact h.symm
  -- The words `e_i + e_{a₀}` span the even-weight code.
  obtain ⟨a₀⟩ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hu : u = ∑ i, (u : S → ZMod 2) i • ⟨pairWord s(i, a₀), pairWord_mem _⟩ := by
    have hsum := (mem_singleParityCheckCode _ _).mp u.2
    ext j
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, pairWord_mk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hsum, zero_mul, add_zero]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hu, ← Submodule.mkQ_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, map_smul, Submodule.mkQ_apply]
  exact congrArg _ (hpair s(i, a₀))

end TauCeti.BinaryCode
