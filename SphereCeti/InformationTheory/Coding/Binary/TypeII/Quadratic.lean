/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.InformationTheory.Coding.Binary.PairGraph
public import SphereCeti.InformationTheory.Coding.Binary.TypeII.Glue

/-!
# The gluing at an octad preserves half the weight modulo two

Let `C` be a Type II binary code of length 24 whose nonzero words have weight at least 8, let
`o ∈ C` be an octad with support `S`, and let `g` be the gluing equivalence of `C` at `o`
(`TauCeti.BinaryCode.octadGluingEquiv`), from the even-weight code modulo the repetition code on
`S` to `RM(1, 4)^⊥ ⧸ RM(1, 4)`, read along an equivalence `p` of `Sᶜ` with `(ZMod 2) ^ 4`.

On both sides, half the weight modulo two is a function of the class
(`TauCeti.BinaryCode.halfWeightParity`): the repetition code on the eight coordinates of `S` and
`RM(1, 4)` are doubly even, and each is orthogonal to the code it is divided out of.  If
`g [u] = [v]`, then the word `w` which is `u` on `S` and `v ∘ p` on `Sᶜ` lies in `C`, so
`4 ∣ wt w = wt u + wt v`.  Both weights are even, so `⌊wt u / 2⌋ ≡ ⌊wt v / 2⌋` modulo two: `g`
preserves the half-weight parity.

For a second such code `C'`, with octad `o'`, support `S'`, frame `p'` and gluing equivalence
`g'`, the composite `g'⁻¹ ∘ g` through `RM(1, 4)^⊥ ⧸ RM(1, 4)` is a linear equivalence that
preserves the half-weight parity.  So it is induced by a bijection `σ : S' ≃ S` of the octads
(`TauCeti.BinaryCode.exists_eq_singleParityCheckQuotientReindex`): `g'⁻¹ (g [u]) = [u ∘ σ]`.

## Main statements

* `TauCeti.BinaryCode.four_dvd_hammingNorm_add_hammingNorm_of_octadGluingEquiv_mk_eq`: if the
  gluing equivalence sends `[u]` to `[v]`, then `4 ∣ wt u + wt v`.
* `TauCeti.BinaryCode.halfWeightParity_octadGluingEquiv`: the gluing equivalence preserves the
  half-weight parity.
* `TauCeti.BinaryCode.exists_octadGluingEquiv_trans_symm_eq`: for two such codes, the gluing
  equivalence of the first followed by the inverse of that of the second is induced by a bijection
  of the octads.
-/

public section

namespace TauCeti.BinaryCode

open Submodule

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι} {o : ι → ZMod 2}
  (hC : IsTypeII C) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x)
  (hn : Fintype.card ι = 24) (ho : o ∈ C) (ho8 : hammingNorm o = 8)
  {p : ↥{i | o i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
  (hp : shorten C {i | o i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p)

/-- If the gluing equivalence at an octad sends `[u]` to `[v]`, then `4 ∣ wt u + wt v`: the word
which is `u` on the octad and `v ∘ p` off it lies in the doubly-even code `C`. -/
theorem four_dvd_hammingNorm_add_hammingNorm_of_octadGluingEquiv_mk_eq
    {u : singleParityCheckCode (ZMod 2) {i | o i ≠ 0}} {v : euclideanDual (firstOrderReedMuller 4)}
    (h : octadGluingEquiv hC.isSelfDual hmin hn ho ho8 hp (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk v) :
    4 ∣ hammingNorm (u : ↥{i | o i ≠ 0} → ZMod 2) +
      hammingNorm (v : (Fin 4 → ZMod 2) → ZMod 2) := by
  let w : ι → ZMod 2 := fun i ↦
    if hi : o i ≠ 0 then (u : ↥{i | o i ≠ 0} → ZMod 2) ⟨i, hi⟩
    else (v : (Fin 4 → ZMod 2) → ZMod 2) (p ⟨i, hi⟩)
  have hu : Set.domRestrict {i | o i ≠ 0} w = u := funext fun i ↦ dite_eq_left i.2
  have hv : Set.domRestrict {i | o i ≠ 0}ᶜ w = (v : (Fin 4 → ZMod 2) → ZMod 2) ∘ p :=
    funext fun i ↦ dite_eq_right i.2
  have hw := (mem_iff_octadGluingEquiv_mk_eq hC.isSelfDual hmin hn ho ho8 hp hu hv).mpr h
  have h4 := isDoublyEven_iff.mp hC.isDoublyEven w hw
  rwa [hammingNorm_eq_domRestrict_add_domRestrict_compl {i | o i ≠ 0}, hu, hv,
    p.hammingNorm_comp] at h4

/-- **The gluing equivalence at an octad preserves half the weight modulo two.**  For every class
`x` of the even-weight code modulo the repetition code on the octad, the half-weight parity of its
image in `RM(1, 4)^⊥ ⧸ RM(1, 4)` is that of `x`. -/
theorem halfWeightParity_octadGluingEquiv
    (x : singleParityCheckCode (ZMod 2) {i | o i ≠ 0} ⧸
      (repetitionCode (ZMod 2) {i | o i ≠ 0}).submoduleOf
        (singleParityCheckCode (ZMod 2) {i | o i ≠ 0})) :
    halfWeightParity (octadGluingEquiv hC.isSelfDual hmin hn ho ho8 hp x) =
      halfWeightParity x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    (octadGluingEquiv hC.isSelfDual hmin hn ho ho8 hp (Submodule.Quotient.mk u))
  have h4 := four_dvd_hammingNorm_add_hammingNorm_of_octadGluingEquiv_mk_eq hC hmin hn ho ho8 hp
    hv.symm
  -- A word of the even-weight code has even weight.
  have he : Even (hammingNorm (u : ↥{i | o i ≠ 0} → ZMod 2)) :=
    isEven_iff.mp (isEven_iff_le_singleParityCheckCode.mpr le_rfl) _ u.2
  have hS : 4 ∣ Fintype.card ↥{i | o i ≠ 0} := by
    rw [card_setOf_ne_zero_eq_eight ho8]
    norm_num
  rw [← hv, halfWeightParity_mk (isDoublyEven_firstOrderReedMuller (by norm_num))
      (le_euclideanDual_comm.mp le_rfl),
    halfWeightParity_mk (isDoublyEven_repetitionCode hS)
      (euclideanDual_singleParityCheckCode (ZMod 2) _).ge,
    ZMod.natCast_eq_natCast_iff']
  obtain ⟨k, hk⟩ := he
  omega

variable {ι' : Type*} [Fintype ι'] {C' : LinearCode (ZMod 2) ι'} {o' : ι' → ZMod 2}
  (hC' : IsTypeII C') (hmin' : ∀ x ∈ C', x ≠ 0 → 8 ≤ hammingNorm x)
  (hn' : Fintype.card ι' = 24) (ho' : o' ∈ C') (ho8' : hammingNorm o' = 8)
  {p' : ↥{i | o' i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
  (hp' : shorten C' {i | o' i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p')

/-- **Two gluings at octads differ by a bijection of the octads.**  Let `C` and `C'` be Type II
codes of length 24 with minimum weight at least 8, with octads of supports `S` and `S'` and
gluing equivalences `g` and `g'` into `RM(1, 4)^⊥ ⧸ RM(1, 4)`.  Then `g'⁻¹ ∘ g` is `σ_*` for a
bijection `σ : S' ≃ S`: it sends `[u]` to `[u ∘ σ]`.  Both gluing equivalences preserve the
half-weight parity, so `g'⁻¹ ∘ g` does, and
`TauCeti.BinaryCode.exists_eq_singleParityCheckQuotientReindex` applies. -/
theorem exists_octadGluingEquiv_trans_symm_eq :
    ∃ σ : ↥{i | o' i ≠ 0} ≃ ↥{i | o i ≠ 0},
      (octadGluingEquiv hC.isSelfDual hmin hn ho ho8 hp).trans
          (octadGluingEquiv hC'.isSelfDual hmin' hn' ho' ho8' hp').symm =
        singleParityCheckQuotientReindex (ZMod 2) σ :=
  exists_eq_singleParityCheckQuotientReindex (card_setOf_ne_zero_eq_eight ho8)
    (card_setOf_ne_zero_eq_eight ho8') _ fun x ↦ by
      rw [LinearEquiv.trans_apply,
        ← halfWeightParity_octadGluingEquiv hC' hmin' hn' ho' ho8' hp',
        LinearEquiv.apply_symm_apply, halfWeightParity_octadGluingEquiv hC hmin hn ho ho8 hp]

end TauCeti.BinaryCode
