/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.InformationTheory.Coding.Binary.TypeII.Quadratic

/-!
# Uniqueness of the Type II codes of length 24 with minimum weight 8

Let `C` and `C'` be self-dual binary codes of length 24 whose nonzero words have weight at least
8, with octads of supports `S` and `S'`, and let `p : Sᶜ ≃ (ZMod 2) ^ 4` and
`p' : S'ᶜ ≃ (ZMod 2) ^ 4` be equivalences along which their shortenings to the complements are
`RM(1, 4)`.  Write `g` and `g'` for their gluing equivalences into `RM(1, 4)^⊥ ⧸ RM(1, 4)`
(`TauCeti.BinaryCode.octadGluingEquiv`), and suppose that `g'⁻¹ ∘ g` is `σ_*` for a bijection
`σ : S' ≃ S`, that is, `g'⁻¹ (g [u]) = [u ∘ σ]`.

Let `τ : ι' ≃ ι` be `σ` on `S'` and `p⁻¹ ∘ p'` on `S'ᶜ`; reindexing `C` along `τ` turns each
word `x` into `x ∘ τ`.  A word `x ∈ C` is `u` on `S` and `v ∘ p` on `Sᶜ`, with `g [u] = [v]`.  The
word `x ∘ τ` is then `u ∘ σ` on `S'` and `v ∘ p ∘ p⁻¹ ∘ p' = v ∘ p'` on `S'ᶜ`: it has the same
Reed–Muller coordinates `v` as `x`.  Since `g' [u ∘ σ] = g [u] = [v]`, the membership criterion
`TauCeti.BinaryCode.mem_iff_octadGluingEquiv_mk_eq` puts `x ∘ τ` in `C'`.  So `C` reindexed along
`τ` lies in `C'`, and both have dimension 12, so they are equal.

For Type II codes such data always exist: an octad by
`TauCeti.BinaryCode.IsTypeII.exists_hammingNorm_eq_eight`, the frames by
`TauCeti.BinaryCode.exists_shorten_compl_eq_reindex_firstOrderReedMuller`, and `σ` by
`TauCeti.BinaryCode.exists_octadGluingEquiv_trans_symm_eq`.  Hence any two Type II codes of length
24 with minimum weight at least 8 are permutation equivalent.

## Main statements

* `TauCeti.BinaryCode.reindex_eq_of_octadGluingEquiv_trans_symm_eq`: if `g'⁻¹ ∘ g = σ_*`, then
  `C` reindexed along the bijection which is `σ` on `S'` and `p⁻¹ ∘ p'` on `S'ᶜ` is `C'`.
* `TauCeti.BinaryCode.isPermutationEquivalent_of_isTypeII`: any two Type II binary codes of length
  24 with minimum weight at least 8 are permutation equivalent.
-/

public section

namespace TauCeti.BinaryCode

open Submodule

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
  {ι' : Type*} [Fintype ι'] {C' : LinearCode (ZMod 2) ι'}

/-- **Relabelling one code onto another through the octad gluings.**  Let `C` and `C'` be
self-dual binary codes of length 24 with minimum weight at least 8, with octads `o` and `o'` of
supports `S` and `S'`, frames `p` and `p'`, and gluing equivalences `g` and `g'`.  If `g'⁻¹ ∘ g` is
`σ_*` for a bijection `σ : S' ≃ S`, then reindexing `C` along a bijection `τ : ι' ≃ ι` which is `σ`
on `S'` and `p⁻¹ ∘ p'` on `S'ᶜ` gives `C'`.  A word `x ∈ C` becomes `x ∘ τ`, which has the same
Reed–Muller coordinates as `x` on the complement of the octad. -/
theorem reindex_eq_of_octadGluingEquiv_trans_symm_eq {o : ι → ZMod 2} (hC : C.IsSelfDual)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : Fintype.card ι = 24) (ho : o ∈ C)
    (ho8 : hammingNorm o = 8) {p : ↥{i | o i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
    (hp : shorten C {i | o i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p)
    {o' : ι' → ZMod 2} (hC' : C'.IsSelfDual) (hmin' : ∀ x ∈ C', x ≠ 0 → 8 ≤ hammingNorm x)
    (hn' : Fintype.card ι' = 24) (ho' : o' ∈ C') (ho8' : hammingNorm o' = 8)
    {p' : ↥{i | o' i ≠ 0}ᶜ ≃ (Fin 4 → ZMod 2)}
    (hp' : shorten C' {i | o' i ≠ 0}ᶜ = reindex (firstOrderReedMuller 4) p')
    {σ : ↥{i | o' i ≠ 0} ≃ ↥{i | o i ≠ 0}}
    (hσ : (octadGluingEquiv hC hmin hn ho ho8 hp).trans
        (octadGluingEquiv hC' hmin' hn' ho' ho8' hp').symm =
      singleParityCheckQuotientReindex (ZMod 2) σ)
    {τ : ι' ≃ ι} (hτS : ∀ i : ↥{i | o' i ≠ 0}, τ i = σ i)
    (hτT : ∀ i : ↥{i | o' i ≠ 0}ᶜ, τ i = p.symm (p' i)) :
    reindex C τ = C' := by
  refine eq_of_le_of_finrank_eq (fun y hy ↦ ?_) ?_
  · obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy
    obtain ⟨u, v, hu, hv, hg⟩ :=
      (mem_iff_exists_octadGluingEquiv_mk_eq hC hmin hn ho ho8 hp).mp hx
    have huσ : (u : ↥{i | o i ≠ 0} → ZMod 2) ∘ σ ∈ singleParityCheckCode (ZMod 2) ↥{i | o' i ≠ 0} :=
      map_funCongrLeft_singleParityCheckCode (ZMod 2) σ.symm ▸ mem_map_of_mem u.2
    refine (mem_iff_octadGluingEquiv_mk_eq hC' hmin' hn' ho' ho8' hp' (u := ⟨_, huσ⟩) (v := v)
      (funext fun i ↦ ?_) (funext fun i ↦ ?_)).mpr ?_
    · -- On the octad, `y = x ∘ τ` is `u ∘ σ`.
      rw [Set.domRestrict_apply, ← hxy, hτS]
      exact congrFun hu (σ i)
    · -- Off the octad, `y = x ∘ τ` is `v ∘ p ∘ p⁻¹ ∘ p' = v ∘ p'`.
      rw [Set.domRestrict_apply, ← hxy, hτT]
      exact (congrFun hv _).trans
        (congrArg (v : (Fin 4 → ZMod 2) → ZMod 2) (p.apply_symm_apply _))
    · -- `g' [u ∘ σ] = g' (g'⁻¹ (g [u])) = g [u] = [v]`.
      have h := LinearEquiv.congr_fun hσ (Submodule.Quotient.mk u)
      rw [LinearEquiv.trans_apply, singleParityCheckQuotientReindex_mk (v := ⟨_, huσ⟩) rfl,
        LinearEquiv.symm_apply_eq] at h
      rw [← h, hg]
  · have h := hC.two_mul_finrank_eq_card
    have h' := hC'.two_mul_finrank_eq_card
    rw [finrank_reindex]
    omega

/-- **Uniqueness of the Type II codes of length 24 with minimum weight 8.**  Any two Type II binary
codes of length 24 whose nonzero words have weight at least 8 are permutation equivalent.  Each has
an octad, along whose complement it is glued to `RM(1, 4)`; the two gluings differ by a bijection
`σ` of the octads, and `σ`, together with the identification of the two complements through
`RM(1, 4)`, relabels one code onto the other. -/
theorem isPermutationEquivalent_of_isTypeII (hC : IsTypeII C)
    (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) (hn : Fintype.card ι = 24) (hC' : IsTypeII C')
    (hmin' : ∀ x ∈ C', x ≠ 0 → 8 ≤ hammingNorm x) (hn' : Fintype.card ι' = 24) :
    IsPermutationEquivalent C C' := by
  obtain ⟨o, ho, ho8⟩ := hC.exists_hammingNorm_eq_eight hmin hn
  obtain ⟨o', ho', ho8'⟩ := hC'.exists_hammingNorm_eq_eight hmin' hn'
  obtain ⟨p, hp⟩ :=
    exists_shorten_compl_eq_reindex_firstOrderReedMuller hC.isSelfDual hmin hn ho ho8
  obtain ⟨p', hp'⟩ :=
    exists_shorten_compl_eq_reindex_firstOrderReedMuller hC'.isSelfDual hmin' hn' ho' ho8'
  obtain ⟨σ, hσ⟩ :=
    exists_octadGluingEquiv_trans_symm_eq hC hmin hn ho ho8 hp hC' hmin' hn' ho' ho8' hp'
  -- The relabelling: `σ` on the octad of `C'`, and `p⁻¹ ∘ p'` off it.
  let τ : ι' ≃ ι := (Equiv.Set.sumCompl {i | o' i ≠ 0}).symm.trans
    ((σ.sumCongr (p'.trans p.symm)).trans (Equiv.Set.sumCompl {i | o i ≠ 0}))
  rw [← reindex_eq_of_octadGluingEquiv_trans_symm_eq hC.isSelfDual hmin hn ho ho8 hp
    hC'.isSelfDual hmin' hn' ho' ho8' hp' hσ (τ := τ) (fun i ↦ ?_) (fun i ↦ ?_)]
  · exact (isPermutationEquivalent_reindex C τ).symm
  · simp [τ]
  · simp [τ]

end TauCeti.BinaryCode
