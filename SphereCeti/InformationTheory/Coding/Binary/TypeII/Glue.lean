/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.InformationTheory.Coding.Binary.ReedMuller
public import SphereCeti.InformationTheory.Coding.Binary.TypeII
public import SphereCeti.InformationTheory.Coding.Gluing

/-!
# Gluing a self-dual code of length 24 at an octad

Let `C` be a self-dual binary code of length 24 whose nonzero words have weight at least 8, and let
`o ∈ C` be an octad, with support `S` and complement `T = Sᶜ`.  Shortening and puncturing `C` at
`S` give the repetition code and the even-weight code on `S`.  The shortening `D` of `C` to `T` has
length 16 and dimension 5, contains the all-ones word, and its other nonzero words have weight 8,
so it is the first-order Reed–Muller code `RM(1, 4)`, read along an equivalence
`p : T ≃ (ZMod 2) ^ 4`.  As `C` is self-dual, the puncturing of `C` to `T` is `D^⊥`, which is
`RM(1, 4)^⊥` read along `p`.

The gluing equivalence of `C` at `S` (`TauCeti.gluingEquiv`) therefore becomes an equivalence
between the even-weight code on `S` modulo the repetition code and `RM(1, 4)^⊥ ⧸ RM(1, 4)`.  The
target does not depend on `C`.  The equivalence recovers the code: a word `w` lies in `C` exactly
when its restriction `u` to `S` has even weight, its restriction to `T` is `v ∘ p` for some
`v ∈ RM(1, 4)^⊥`, and the equivalence sends `[u]` to `[v]`.

## Main definitions

* `TauCeti.BinaryCode.octadGluingEquiv`: the gluing equivalence of `C` at an octad, from the
  even-weight code modulo the repetition code on `S` to `RM(1, 4)^⊥ ⧸ RM(1, 4)`.

## Main statements

* `TauCeti.BinaryCode.exists_shorten_compl_eq_reindex_firstOrderReedMuller`: the shortening of
  `C` to `T` is `RM(1, 4)` read along an equivalence `p : T ≃ (ZMod 2) ^ 4`.
* `TauCeti.BinaryCode.mem_iff_octadGluingEquiv_mk_eq`: a word whose restrictions to `S` and `T`
  are `u` and `v ∘ p` lies in `C` exactly when the gluing equivalence sends `[u]` to `[v]`.
* `TauCeti.BinaryCode.octadGluingEquiv_mk`: the gluing equivalence sends `[x|_S]` to
  `[x|_T ∘ p⁻¹]` for every `x ∈ C`.
* `TauCeti.BinaryCode.mem_iff_exists_octadGluingEquiv_mk_eq`: the membership criterion, with the
  two restrictions quantified.
-/

public section

namespace TauCeti.BinaryCode

open Submodule

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι} {o : ι → ZMod 2}

/-- Let `C` be a self-dual binary code of length 24 whose nonzero words have weight at least 8, and
let `o ∈ C` be an octad, with support `S = {i | o i ≠ 0}`.  The shortening of `C` to the sixteen
coordinates of `Sᶜ` is the first-order Reed–Muller code `RM(1, 4)`, read along an equivalence of
`Sᶜ` with `(ZMod 2) ^ 4`. -/
theorem exists_shorten_compl_eq_reindex_firstOrderReedMuller (hC : C.IsSelfDual)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : Fintype.card ι = 24) (ho : o ∈ C)
    (ho8 : hammingNorm o = 8) :
    ∃ p : ↥{i | o i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2),
      shorten C {i | o i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p := by
  obtain ⟨h1, hw⟩ := one_mem_shorten_compl_and_hammingNorm_eq_eight hC hmin hn ho ho8
  exact exists_eq_reindex_firstOrderReedMuller (card_compl_setOf_ne_zero_eq_sixteen hn ho8)
    (shorten_eq_and_puncture_eq_and_finrank_shorten_compl_of_hammingNorm_eq_eight hC hmin hn ho
      ho8).2.2 h1 hw

/-- If the shortening of a self-dual code `C` to `Sᶜ` is `RM(1, 4)` read along `p`, then the
puncturing of `C` to `Sᶜ`, the dual of that shortening, is `RM(1, 4)^⊥` read along `p`. -/
private theorem map_euclideanDual_firstOrderReedMuller_eq (hC : C.IsSelfDual)
    {p : ↥{i | o i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
    (hp : shorten C {i | o i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p) :
    (euclideanDual (firstOrderReedMuller 4)).map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) p : _ →ₗ[ZMod 2] _) =
        puncture C {i | o i ≠ 0}ᶜ := by
  rw [← reindex_def, ← euclideanDual_reindex, ← hp, hC.puncture_eq_euclideanDual_shorten]

/-- **The gluing equivalence of `C` at an octad.**  Let `C` be a self-dual binary code of length 24
whose nonzero words have weight at least 8, let `o ∈ C` be an octad with support `S`, and let `p`
be an equivalence of `Sᶜ` with `(ZMod 2) ^ 4` along which the shortening of `C` to `Sᶜ` is
`RM(1, 4)`.  The gluing equivalence `TauCeti.gluingEquiv C S`, read along `p`, is an equivalence
from the even-weight code on `S` modulo the repetition code to `RM(1, 4)^⊥ ⧸ RM(1, 4)`.  It sends
`[x|_S]` to `[x|_Sᶜ ∘ p⁻¹]` for every codeword `x` (`TauCeti.BinaryCode.octadGluingEquiv_mk`) and
determines `C` (`TauCeti.BinaryCode.mem_iff_octadGluingEquiv_mk_eq`). -/
noncomputable def octadGluingEquiv (hC : C.IsSelfDual) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x)
    (hn : Fintype.card ι = 24) (ho : o ∈ C) (ho8 : hammingNorm o = 8)
    {p : ↥{i | o i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
    (hp : shorten C {i | o i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p) :
    (singleParityCheckCode (ZMod 2) {i | o i ≠ 0} ⧸
        (repetitionCode (ZMod 2) {i | o i ≠ 0}).submoduleOf
          (singleParityCheckCode (ZMod 2) {i | o i ≠ 0})) ≃ₗ[ZMod 2]
      euclideanDual (firstOrderReedMuller 4) ⧸
        (firstOrderReedMuller 4).submoduleOf (euclideanDual (firstOrderReedMuller 4)) :=
  have h := shorten_eq_and_puncture_eq_and_finrank_shorten_compl_of_hammingNorm_eq_eight hC hmin hn
    ho ho8
  subquotientEquiv (LinearEquiv.refl _ _) (by rw [LinearEquiv.refl_toLinearMap, map_id, h.1])
      (by rw [LinearEquiv.refl_toLinearMap, map_id, h.2.1]) ≪≫ₗ
    gluingEquiv C {i | o i ≠ 0} ≪≫ₗ
    (subquotientEquiv (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) p)
      ((reindex_def _ _).symm.trans hp.symm) (map_euclideanDual_firstOrderReedMuller_eq hC hp)).symm

variable (hC : C.IsSelfDual) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x)
  (hn : Fintype.card ι = 24) (ho : o ∈ C) (ho8 : hammingNorm o = 8)
  {p : ↥{i | o i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
  (hp : shorten C {i | o i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p)

/-- **Recovering `C` from its gluing equivalence at an octad.**  Let `w` be a word whose
restriction to `S` is `u`, of even weight, and whose restriction to `Sᶜ` is `v ∘ p` with
`v ∈ RM(1, 4)^⊥`.  Then `w ∈ C` exactly when the gluing equivalence sends `[u]` to `[v]`. -/
theorem mem_iff_octadGluingEquiv_mk_eq {w : ι → ZMod 2}
    {u : singleParityCheckCode (ZMod 2) {i | o i ≠ 0}} {v : euclideanDual (firstOrderReedMuller 4)}
    (hu : Set.domRestrict {i | o i ≠ 0} w = u)
    (hv : Set.domRestrict {i | o i ≠ 0}ᶜ w = (v : (Fin 4 → ZMod 2) → ZMod 2) ∘ p) :
    w ∈ C ↔ octadGluingEquiv hC hmin hn ho ho8 hp (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk v := by
  have h := shorten_eq_and_puncture_eq_and_finrank_shorten_compl_of_hammingNorm_eq_eight hC hmin hn
    ho ho8
  have hu' : (u : ↥{i | o i ≠ 0} → ZMod 2) ∈ puncture C {i | o i ≠ 0} := by
    rw [h.2.1]
    exact u.2
  have hv' : (v : (Fin 4 → ZMod 2) → ZMod 2) ∘ p ∈ puncture C {i | o i ≠ 0}ᶜ :=
    map_euclideanDual_firstOrderReedMuller_eq hC hp ▸ mem_map_of_mem v.2
  rw [mem_iff_gluingEquiv_mk_eq (u := ⟨u, hu'⟩) (v := ⟨_, hv'⟩) hu hv, octadGluingEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    subquotientEquiv_mk (LinearEquiv.refl _ (↥{i | o i ≠ 0} → ZMod 2)) _ _ (x := u)
      (y := ⟨u, hu'⟩) rfl]
  conv_rhs => rw [LinearEquiv.symm_apply_eq,
    subquotientEquiv_mk (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) p) _ _ (x := v)
      (y := ⟨_, hv'⟩) rfl]

/-- The gluing equivalence at an octad sends `[x|_S]` to `[x|_Sᶜ ∘ p⁻¹]` for every codeword `x`:
if the restrictions of `x` to `S` and `Sᶜ` are `u` and `v ∘ p`, it sends `[u]` to `[v]`. -/
theorem octadGluingEquiv_mk {x : ι → ZMod 2} (hx : x ∈ C)
    {u : singleParityCheckCode (ZMod 2) {i | o i ≠ 0}} {v : euclideanDual (firstOrderReedMuller 4)}
    (hu : Set.domRestrict {i | o i ≠ 0} x = u)
    (hv : Set.domRestrict {i | o i ≠ 0}ᶜ x = (v : (Fin 4 → ZMod 2) → ZMod 2) ∘ p) :
    octadGluingEquiv hC hmin hn ho ho8 hp (Submodule.Quotient.mk u) = Submodule.Quotient.mk v :=
  (mem_iff_octadGluingEquiv_mk_eq hC hmin hn ho ho8 hp hu hv).mp hx

/-- A word `w` lies in `C` exactly when its restriction to `S` is a word `u` of even weight, its
restriction to `Sᶜ` is `v ∘ p` for some `v ∈ RM(1, 4)^⊥`, and the gluing equivalence at the octad
sends `[u]` to `[v]`. -/
theorem mem_iff_exists_octadGluingEquiv_mk_eq {w : ι → ZMod 2} :
    w ∈ C ↔ ∃ (u : singleParityCheckCode (ZMod 2) {i | o i ≠ 0})
      (v : euclideanDual (firstOrderReedMuller 4)), Set.domRestrict {i | o i ≠ 0} w = u ∧
        Set.domRestrict {i | o i ≠ 0}ᶜ w = (v : (Fin 4 → ZMod 2) → ZMod 2) ∘ p ∧
          octadGluingEquiv hC hmin hn ho ho8 hp (Submodule.Quotient.mk u) =
            Submodule.Quotient.mk v := by
  have h := shorten_eq_and_puncture_eq_and_finrank_shorten_compl_of_hammingNorm_eq_eight hC hmin hn
    ho ho8
  constructor
  · intro hw
    -- The restriction of `w` to `S` has even weight.
    have hu : Set.domRestrict {i | o i ≠ 0} w ∈ singleParityCheckCode (ZMod 2) {i | o i ≠ 0} :=
      h.2.1 ▸ mem_puncture.mpr ⟨w, hw, fun _ ↦ rfl⟩
    -- The restriction of `w` to `Sᶜ` is `v ∘ p` with `v ∈ RM(1, 4)^⊥`.
    have hT : Set.domRestrict {i | o i ≠ 0}ᶜ w ∈ puncture C {i | o i ≠ 0}ᶜ :=
      mem_puncture.mpr ⟨w, hw, fun _ ↦ rfl⟩
    rw [← map_euclideanDual_firstOrderReedMuller_eq hC hp] at hT
    obtain ⟨v, hv, hvw⟩ := mem_map.mp hT
    refine ⟨⟨_, hu⟩, ⟨v, hv⟩, rfl, hvw.symm, ?_⟩
    exact octadGluingEquiv_mk hC hmin hn ho ho8 hp hw rfl hvw.symm
  · rintro ⟨u, v, hu, hv, hg⟩
    exact (mem_iff_octadGluingEquiv_mk_eq hC hmin hn ho ho8 hp hu hv).mpr hg

end TauCeti.BinaryCode
