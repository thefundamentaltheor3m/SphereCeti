/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.InformationTheory.Coding.Duality

/-!
# Gluing a linear code from its puncturings and shortenings

Let `C` be a linear code on the coordinates `ι` and let `s` be a set of coordinates.  Restricting
the codewords to `s` gives the punctured code `E = puncture C s`, which contains the shortened code
`R = shorten C s`, the restrictions of the codewords vanishing off `s`.  On the complement `sᶜ`
this gives `P = puncture C sᶜ` and `D = shorten C sᶜ`, with `D ≤ P`.

The maps `x ↦ [x|_s] ∈ E ⧸ R` and `x ↦ [x|_sᶜ] ∈ P ⧸ D` on `C` are surjective and have the same
kernel: if a codeword `y` vanishing off `s` agrees with `x` on `s`, then `x - y` is a codeword
vanishing on `s` which agrees with `x` on `sᶜ`, and conversely.  Both quotients are therefore `C`
modulo this kernel, which gives the *gluing equivalence* `E ⧸ R ≃ P ⧸ D`, sending `[x|_s]` to
`[x|_sᶜ]` for every codeword `x`.  It recovers the code: a word `w` lies in `C` exactly when
`w|_s ∈ E`, `w|_sᶜ ∈ P` and the gluing equivalence sends `[w|_s]` to `[w|_sᶜ]`.

When `C` is self-dual, `P` is the Euclidean dual of `D`, so the gluing equivalence identifies
`E ⧸ R` with `D^⊥ ⧸ D`.

A subquotient `B ⧸ A`, for codes `A ≤ B`, is written `B ⧸ A.submoduleOf B`.  Codes are compared
along linear equivalences of the word spaces, for instance a change of coordinates, by
`Submodule.subquotientEquiv`.

## Main definitions

* `Submodule.subquotientEquiv`: a linear equivalence carrying `A` onto `A'` and `B` onto `B'`
  induces an equivalence of the subquotients `B ⧸ A` and `B' ⧸ A'`.
* `TauCeti.gluingEquiv C s`: the gluing equivalence
  `puncture C s ⧸ shorten C s ≃ puncture C sᶜ ⧸ shorten C sᶜ`.
* `Submodule.IsSelfDual.gluingEquiv`: for a self-dual code, the gluing equivalence with target
  `(shorten C sᶜ)^⊥ ⧸ shorten C sᶜ`.

## Main statements

* `TauCeti.gluingEquiv_mk`: the gluing equivalence sends `[x|_s]` to `[x|_sᶜ]` for `x ∈ C`.
* `TauCeti.mem_iff_gluingEquiv_mk_eq`: a word whose restrictions to `s` and `sᶜ` are `u ∈ E` and
  `v ∈ P` lies in `C` exactly when the gluing equivalence sends `[u]` to `[v]`.
* `TauCeti.mem_iff_exists_gluingEquiv_mk_eq`: the same, with the restrictions quantified.
* `Submodule.IsSelfDual.puncture_eq_euclideanDual_shorten`: the puncturing of a self-dual code is
  the dual of its shortening.
* `Submodule.IsSelfDual.mem_iff_gluingEquiv_mk_eq`: the membership criterion for a self-dual code,
  with target `D^⊥ ⧸ D`.

-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (φ : M ≃ₗ[R] N) {A B : Submodule R M} {A' B' : Submodule R N}

/-- A linear equivalence `φ` carrying `A` onto `A'` and `B` onto `B'` induces a linear equivalence
of the subquotients `B ⧸ A` and `B' ⧸ A'`, sending `[x]` to `[φ x]`. -/
def subquotientEquiv (hA : A.map (φ : M →ₗ[R] N) = A') (hB : B.map (φ : M →ₗ[R] N) = B') :
    (B ⧸ A.submoduleOf B) ≃ₗ[R] B' ⧸ A'.submoduleOf B' :=
  Quotient.equiv _ _ ((φ.submoduleMap B).trans (LinearEquiv.ofEq _ _ hB)) <| by
    subst hA hB
    ext ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    simp only [submoduleOf, mem_map, mem_comap, subtype_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, Subtype.ext_iff, LinearEquiv.coe_ofEq_apply,
      LinearEquiv.submoduleMap_apply, Subtype.exists, φ.injective.eq_iff, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

variable (hA : A.map (φ : M →ₗ[R] N) = A') (hB : B.map (φ : M →ₗ[R] N) = B')

/-- `Submodule.subquotientEquiv φ hA hB` sends `[x]` to `[y]` when `φ x = y`. -/
theorem subquotientEquiv_mk {x : B} {y : B'} (h : φ x = y) :
    subquotientEquiv φ hA hB (Quotient.mk x) = Quotient.mk y :=
  congrArg Quotient.mk (Subtype.ext h)

/-- The inverse of `Submodule.subquotientEquiv φ hA hB` sends `[y]` to `[x]` when `φ x = y`. -/
theorem subquotientEquiv_symm_mk {x : B} {y : B'} (h : φ x = y) :
    (subquotientEquiv φ hA hB).symm (Quotient.mk y) = Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (subquotientEquiv_mk φ hA hB h).symm

end Submodule

namespace TauCeti

open Submodule

variable {K ι : Type*} [Field K] {C : LinearCode K ι} {s : Set ι}

/-- Restriction of the codewords of `C` to the coordinates in `s`, onto the punctured code. -/
noncomputable def restrictPuncture (C : LinearCode K ι) (s : Set ι) : C →ₗ[K] puncture C s :=
  (LinearMap.funLeft K K (Subtype.val : s → ι) ∘ₗ C.subtype).codRestrict (puncture C s)
    fun x ↦ mem_puncture.mpr ⟨x, x.2, fun _ ↦ rfl⟩

/-- `TauCeti.restrictPuncture C s` restricts a codeword to `s`. -/
theorem coe_restrictPuncture_apply (x : C) :
    (restrictPuncture C s x : s → K) = s.domRestrict (x : ι → K) :=
  (rfl)

/-- Every word of the punctured code is the restriction of a codeword. -/
theorem restrictPuncture_surjective (C : LinearCode K ι) (s : Set ι) :
    Function.Surjective (restrictPuncture C s) := fun y ↦ by
  obtain ⟨x, hx, hxy⟩ := mem_puncture.mp y.2
  exact ⟨⟨x, hx⟩, Subtype.ext (funext hxy)⟩

/-- Restriction of the codewords of `C` to `s`, followed by the quotient map
`puncture C s → puncture C s ⧸ shorten C s`. -/
noncomputable def restrictQuotient (C : LinearCode K ι) (s : Set ι) :
    C →ₗ[K] puncture C s ⧸ (shorten C s).submoduleOf (puncture C s) :=
  ((shorten C s).submoduleOf (puncture C s)).mkQ ∘ₗ restrictPuncture C s

/-- Every class in `puncture C s ⧸ shorten C s` is the class of the restriction of a codeword. -/
theorem restrictQuotient_surjective (C : LinearCode K ι) (s : Set ι) :
    Function.Surjective (restrictQuotient C s) :=
  (Submodule.mkQ_surjective _).comp (restrictPuncture_surjective C s)

/-- A codeword restricts on `s` to a word of the shortening at `s` exactly when it restricts on
`sᶜ` to a word of the shortening at `sᶜ`: either way it is the sum of a codeword vanishing off
`s` and a codeword vanishing on `s`. -/
theorem domRestrict_mem_shorten_iff {x : ι → K} (hx : x ∈ C) :
    s.domRestrict x ∈ shorten C s ↔ sᶜ.domRestrict x ∈ shorten C sᶜ := by
  simp only [mem_shorten, Set.mem_compl_iff, not_not, Set.domRestrict_apply]
  constructor
  · rintro ⟨y, hy, hy0, hyx⟩
    refine ⟨x - y, sub_mem hx hy, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · rw [Pi.sub_apply, hyx ⟨i, hi⟩, sub_self]
    · rw [Pi.sub_apply, hy0 j j.2, sub_zero]
  · rintro ⟨z, hz, hz0, hzx⟩
    refine ⟨x - z, sub_mem hx hz, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · rw [Pi.sub_apply, hzx ⟨i, hi⟩, sub_self]
    · rw [Pi.sub_apply, hz0 j j.2, sub_zero]

/-- The restrictions to `s` and to `sᶜ`, modulo the shortened codes, have the same kernel. -/
theorem ker_restrictQuotient_eq (C : LinearCode K ι) (s : Set ι) :
    LinearMap.ker (restrictQuotient C s) = LinearMap.ker (restrictQuotient C sᶜ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, restrictQuotient, restrictQuotient,
    LinearMap.comp_apply, LinearMap.comp_apply, mkQ_apply, mkQ_apply, Quotient.mk_eq_zero,
    Quotient.mk_eq_zero]
  -- A word lies in `(shorten C s).submoduleOf (puncture C s)` when its coercion lies in
  -- `shorten C s`, and the coercion of `restrictPuncture C s x` is `s.domRestrict x`.
  exact domRestrict_mem_shorten_iff x.2

/-- **The gluing equivalence** `puncture C s ⧸ shorten C s ≃ puncture C sᶜ ⧸ shorten C sᶜ`.  Both
sides are `C` modulo the codewords restricting into the shortened codes, by restriction to `s` and
to `sᶜ`, so the equivalence sends `[x|_s]` to `[x|_sᶜ]` for every codeword `x`
(`TauCeti.gluingEquiv_mk`). -/
noncomputable def gluingEquiv (C : LinearCode K ι) (s : Set ι) :
    (puncture C s ⧸ (shorten C s).submoduleOf (puncture C s)) ≃ₗ[K]
      puncture C sᶜ ⧸ (shorten C sᶜ).submoduleOf (puncture C sᶜ) :=
  ((restrictQuotient C s).quotKerEquivOfSurjective (restrictQuotient_surjective C s)).symm ≪≫ₗ
    quotEquivOfEq _ _ (ker_restrictQuotient_eq C s) ≪≫ₗ
    (restrictQuotient C sᶜ).quotKerEquivOfSurjective (restrictQuotient_surjective C sᶜ)

/-- `TauCeti.restrictQuotient C s` sends a codeword `x` to the class of its restriction to `s`. -/
theorem restrictQuotient_apply {x : C} {u : puncture C s} (hu : s.domRestrict (x : ι → K) = u) :
    restrictQuotient C s x = Submodule.Quotient.mk u := by
  rw [restrictQuotient, LinearMap.comp_apply, mkQ_apply]
  exact congrArg _ (Subtype.ext hu)

/-- The gluing equivalence on the class of the restriction of a codeword. -/
theorem gluingEquiv_restrictQuotient (C : LinearCode K ι) (s : Set ι) (x : C) :
    gluingEquiv C s (restrictQuotient C s x) = restrictQuotient C sᶜ x := by
  simp [gluingEquiv, quotEquivOfEq_mk]

/-- **Recovering a code from its gluing equivalence.**  Let `w` be a word whose restrictions to
`s` and `sᶜ` are `u ∈ puncture C s` and `v ∈ puncture C sᶜ`.  Then `w ∈ C` exactly when the gluing
equivalence sends `[u]` to `[v]`.

If `[v] = [x|_sᶜ]` for a codeword `x` with `x|_s = u`, then `v - x|_sᶜ` is the restriction of a
codeword `z` vanishing on `s`, and `w = x + z`. -/
theorem mem_iff_gluingEquiv_mk_eq {w : ι → K} {u : puncture C s} {v : puncture C sᶜ}
    (hu : s.domRestrict w = u) (hv : sᶜ.domRestrict w = v) :
    w ∈ C ↔ gluingEquiv C s (Submodule.Quotient.mk u) = Submodule.Quotient.mk v := by
  constructor
  · intro hw
    have h := gluingEquiv_restrictQuotient C s ⟨w, hw⟩
    rwa [restrictQuotient_apply hu, restrictQuotient_apply hv] at h
  · intro h
    obtain ⟨x, rfl⟩ := restrictPuncture_surjective C s u
    have hxv := gluingEquiv_restrictQuotient C s x
    rw [restrictQuotient_apply (coe_restrictPuncture_apply x).symm, h,
      restrictQuotient_apply (coe_restrictPuncture_apply x).symm, Submodule.Quotient.eq] at hxv
    -- `v - x|_sᶜ` lies in the shortening at `sᶜ`: membership in `submoduleOf` is membership of
    -- the coercion.  So it is the restriction of a codeword `z` vanishing on `s`.
    have hvx : ((v - restrictPuncture C sᶜ x : puncture C sᶜ) : ↥sᶜ → K) ∈ shorten C sᶜ := hxv
    obtain ⟨z, hz, hz0, hzv⟩ := mem_shorten.mp hvx
    have hw : w = x + z := funext fun i ↦ by
      by_cases hi : i ∈ s
      · rw [Pi.add_apply, hz0 i (not_not.mpr hi), add_zero]
        exact congrFun hu ⟨i, hi⟩
      · rw [Pi.add_apply, hzv ⟨i, hi⟩, AddSubgroupClass.coe_sub, coe_restrictPuncture_apply,
          ← hv]
        exact (add_sub_cancel _ _).symm
    exact hw ▸ add_mem x.2 hz

/-- The gluing equivalence sends `[x|_s]` to `[x|_sᶜ]` for every codeword `x`. -/
theorem gluingEquiv_mk {x : ι → K} (hx : x ∈ C) {u : puncture C s} {v : puncture C sᶜ}
    (hu : s.domRestrict x = u) (hv : sᶜ.domRestrict x = v) :
    gluingEquiv C s (Submodule.Quotient.mk u) = Submodule.Quotient.mk v :=
  (mem_iff_gluingEquiv_mk_eq hu hv).mp hx

/-- A word lies in `C` exactly when its restrictions `u` to `s` and `v` to `sᶜ` lie in the
punctured codes and the gluing equivalence sends `[u]` to `[v]`. -/
theorem mem_iff_exists_gluingEquiv_mk_eq {w : ι → K} :
    w ∈ C ↔ ∃ (u : puncture C s) (v : puncture C sᶜ), s.domRestrict w = u ∧
      sᶜ.domRestrict w = v ∧
        gluingEquiv C s (Submodule.Quotient.mk u) = Submodule.Quotient.mk v := by
  constructor
  · intro hw
    exact ⟨restrictPuncture C s ⟨w, hw⟩, restrictPuncture C sᶜ ⟨w, hw⟩, rfl, rfl,
      gluingEquiv_mk hw rfl rfl⟩
  · rintro ⟨u, v, hu, hv, h⟩
    exact (mem_iff_gluingEquiv_mk_eq hu hv).mpr h

end TauCeti

namespace Submodule.IsSelfDual

open TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] {C : LinearCode K ι}

/-- The puncturing of a self-dual code is the Euclidean dual of its shortening. -/
theorem puncture_eq_euclideanDual_shorten (hC : C.IsSelfDual) (s : Set ι) [Fintype s] :
    puncture C s = euclideanDual (shorten C s) := by
  rw [euclideanDual_shorten, hC.euclideanDual_eq]

variable (s : Set ι) [Fintype ↥sᶜ]

/-- The gluing equivalence of a self-dual code `C`, with target `D^⊥ ⧸ D` for the shortening
`D = shorten C sᶜ`. -/
noncomputable def gluingEquiv (hC : C.IsSelfDual) :
    (puncture C s ⧸ (shorten C s).submoduleOf (puncture C s)) ≃ₗ[K]
      euclideanDual (shorten C sᶜ) ⧸
        (shorten C sᶜ).submoduleOf (euclideanDual (shorten C sᶜ)) :=
  TauCeti.gluingEquiv C s ≪≫ₗ subquotientEquiv (LinearEquiv.refl K _)
    (by rw [LinearEquiv.refl_toLinearMap, map_id])
    (by rw [LinearEquiv.refl_toLinearMap, map_id, hC.puncture_eq_euclideanDual_shorten sᶜ])

variable {s}

/-- For a self-dual code `C`, a word whose restrictions to `s` and `sᶜ` are `u ∈ puncture C s`
and `v ∈ (shorten C sᶜ)^⊥` lies in `C` exactly when the gluing equivalence sends `[u]` to
`[v]`. -/
theorem mem_iff_gluingEquiv_mk_eq (hC : C.IsSelfDual) {w : ι → K} {u : puncture C s}
    {v : euclideanDual (shorten C sᶜ)} (hu : s.domRestrict w = u) (hv : sᶜ.domRestrict w = v) :
    w ∈ C ↔ hC.gluingEquiv s (Submodule.Quotient.mk u) = Submodule.Quotient.mk v := by
  have hv' : (v : ↥sᶜ → K) ∈ puncture C sᶜ := by
    rw [hC.puncture_eq_euclideanDual_shorten sᶜ]
    exact v.2
  rw [TauCeti.mem_iff_gluingEquiv_mk_eq (v := ⟨v, hv'⟩) hu hv, gluingEquiv,
    LinearEquiv.trans_apply]
  conv_rhs => rw [← LinearEquiv.eq_symm_apply,
    subquotientEquiv_symm_mk (LinearEquiv.refl K (↥sᶜ → K)) _ _ (x := ⟨v, hv'⟩) (y := v) rfl]

/-- For a self-dual code `C`, the gluing equivalence sends `[x|_s]` to `[x|_sᶜ]` for every
codeword `x`. -/
theorem gluingEquiv_mk (hC : C.IsSelfDual) {x : ι → K} (hx : x ∈ C) {u : puncture C s}
    {v : euclideanDual (shorten C sᶜ)} (hu : s.domRestrict x = u) (hv : sᶜ.domRestrict x = v) :
    hC.gluingEquiv s (Submodule.Quotient.mk u) = Submodule.Quotient.mk v :=
  (hC.mem_iff_gluingEquiv_mk_eq hu hv).mp hx

end Submodule.IsSelfDual
