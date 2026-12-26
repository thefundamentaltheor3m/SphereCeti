/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.LinearAlgebra.IntegralLattice.Frame
public import SphereCeti.LinearAlgebra.IntegralLattice.Rootless
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic

/-!
# The frame code of a lattice of rank 24

Let `L` be an integral lattice of rank `24` and `v : Fin 24 → L` a *frame*: `24` pairwise
orthogonal vectors of norm `8`, all in one class modulo `2L`. Write `a x i = (x, v i)` for the
integral coordinates of `x ∈ L` (`TauCeti.IntegralLattice.frameCoord`) and `Φ x = a x / 2` for the
scaled map (`SphereCeti.Leech.frameMap`), defined on the whole ambient space. Since the `v i` are
orthogonal of norm `8`,

`(x, y) = a x ⬝ᵥ a y / 8 = Φ x ⬝ᵥ Φ y / 2`,

so `Φ` carries the form of `L` to the form of TauCeti's Leech lattice, half the dot product.
Statements about parity and residues modulo `4` concern `a`; the map `Φ` takes half-integral values
on vectors with odd coordinates. For the frame `4 eᵢ` of the Leech lattice itself, `Φ` is the
identity (`TauCeti.leechLattice_form_leechFrameVector_right`).

The *frame code* `frameCode L v` is the binary code of the reductions modulo `2` of the integer
vectors `t` with `a x = 2 t` for some `x ∈ L`. These reductions already form a subspace
(`SphereCeti.Leech.mem_frameCode_iff`), and changing the signs of the `v i` does not change the
code.

If `L` is moreover unimodular and rootless, some `x₀ ∈ L` has odd coordinates: otherwise every
pairing with `v 0` would be even, so `v 0 = 2 z` with `z ∈ L` of norm `8 / 4 = 2`. All the
coordinates of such an `x₀` are then odd, and after changing the signs of some `v i` they are all
congruent to `1` modulo `4`.

## Main definitions

* `SphereCeti.Leech.frameCode`: the binary code of a family `v : Fin 24 → L`.
* `SphereCeti.Leech.frameMap`: the scaled map `Φ w = ((w, v i) / 2)ᵢ` on the ambient space.

## Main statements

* `SphereCeti.Leech.mem_frameCode_iff`: the words of the frame code are exactly the reductions of
  the integer vectors `t` with `a x = 2 t`.
* `SphereCeti.Leech.frameCode_units_smul`: changing the signs of the frame preserves its code.
* `SphereCeti.Leech.eight_mul_integralForm_eq_dotProduct_frameCoord`: for a frame,
  `8 (x, y) = a x ⬝ᵥ a y`.
* `SphereCeti.Leech.leechLattice_form_frameMap`: for a frame, `Φ` carries the form of `L` to the
  form of the Leech lattice.
* `SphereCeti.Leech.exists_odd_frameCoord`: a unimodular rootless lattice with a frame has a vector
  all of whose integral coordinates are odd.
* `SphereCeti.Leech.exists_frame_frameCoord_modEq_one`: the signs of a frame of a unimodular
  rootless lattice can be changed, without changing its code, so that some lattice vector has all
  its integral coordinates congruent to `1` modulo `4`.

## References

* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. **7** (1969), 137–142.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer
  (1999), Chapter 12.
-/

public section

open Module TauCeti TauCeti.IntegralLattice

namespace SphereCeti.Leech

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-! ### The frame code -/

/-- **The frame code** of `v : Fin 24 → L`: the binary code spanned by the reductions modulo `2`
of the integer vectors `t` with `(x, v i) = 2 tᵢ` for all `i`, for some `x ∈ L`. These reductions
already form a subspace (`SphereCeti.Leech.mem_frameCode_iff`). -/
@[expose] noncomputable def frameCode (L : IntegralLattice W) (v : Fin 24 → L) :
    LinearCode (ZMod 2) (Fin 24) :=
  Submodule.span (ZMod 2) {c | ∃ (x : L) (a : Fin 24 → ℤ),
    (∀ i, L.form x (v i) = 2 * a i) ∧ c = fun i => (a i : ZMod 2)}

variable {L : IntegralLattice W}

/-- A word lies in the frame code exactly when it is the reduction of an integer vector `t` with
`a x = 2 t` for some lattice vector `x`. -/
theorem mem_frameCode_iff {v : Fin 24 → L} {c : Fin 24 → ZMod 2} :
    c ∈ frameCode L v ↔ ∃ (x : L) (t : Fin 24 → ℤ),
      (∀ i, L.frameCoord v x i = 2 * t i) ∧ c = fun i ↦ (t i : ZMod 2) := by
  have hset : {c | ∃ (x : L) (a : Fin 24 → ℤ),
      (∀ i, L.form x (v i) = 2 * a i) ∧ c = fun i => (a i : ZMod 2)} =
      {c | ∃ (x : L) (t : Fin 24 → ℤ),
        (∀ i, L.frameCoord v x i = 2 * t i) ∧ c = fun i ↦ (t i : ZMod 2)} := by
    ext c
    refine exists_congr fun x ↦ exists_congr fun t ↦ and_congr_left' (forall_congr' fun i ↦ ?_)
    rw [← intCast_frameCoord]
    exact_mod_cast Iff.rfl
  rw [frameCode, hset]
  refine ⟨fun hc ↦ ?_, fun hc ↦ Submodule.subset_span hc⟩
  induction hc using Submodule.span_induction with
  | mem c hc => exact hc
  | zero => exact ⟨0, 0, fun i ↦ by simp, funext fun i ↦ by simp⟩
  | add c d _ _ hc hd =>
    obtain ⟨x, t, hx, rfl⟩ := hc
    obtain ⟨y, s, hy, rfl⟩ := hd
    refine ⟨x + y, t + s, fun i ↦ ?_, ?_⟩
    · rw [map_add, Pi.add_apply, hx, hy, Pi.add_apply, mul_add]
    · funext i
      simp
  | smul k c _ hc =>
    obtain ⟨x, t, hx, rfl⟩ := hc
    refine ⟨(k.val : ℤ) • x, (k.val : ℤ) • t, fun i ↦ ?_, ?_⟩
    · rw [map_zsmul, Pi.smul_apply, hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · funext i
      simp

/-- **Changing signs preserves the frame code**: `(x, -v i) = -(x, v i)`, and `-t ≡ t` modulo
`2`. -/
theorem frameCode_units_smul (v : Fin 24 → L) (ε : Fin 24 → ℤˣ) :
    frameCode L (fun i ↦ ε i • v i) = frameCode L v := by
  -- Coordinatewise, `u k = 2 t` gives `k = 2 (u t)`, and `u t ≡ t` modulo `2`.
  have hmul (u : ℤˣ) (k t : ℤ) (h : u * k = 2 * t) : k = 2 * (u * t) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp only [Units.val_neg, Units.val_one] at h ⊢ <;> omega
  have hcast (u : ℤˣ) (t : ℤ) : ((u * t : ℤ) : ZMod 2) = t := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [ZMod.neg_eq_self_mod_two]
  ext c
  simp only [mem_frameCode_iff, frameCoord_units_smul]
  constructor
  · rintro ⟨x, t, hx, rfl⟩
    exact ⟨x, fun i ↦ ε i * t i, fun i ↦ hmul _ _ _ (hx i), funext fun i ↦ (hcast _ _).symm⟩
  · rintro ⟨x, t, hx, rfl⟩
    refine ⟨x, fun i ↦ ε i * t i, fun i ↦ ?_, funext fun i ↦ (hcast _ _).symm⟩
    rw [hx i]
    ring

/-! ### The form in integral and scaled coordinates -/

/-- **The form in integral coordinates.** For a frame, `8 (x, y) = a x ⬝ᵥ a y`. -/
theorem eight_mul_integralForm_eq_dotProduct_frameCoord (hrank : finrank ℚ W = 24)
    {v : Fin 24 → L} (hnorm : ∀ i, L.norm (v i) = 8)
    (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0) (x y : L) :
    8 * L.integralForm x y = L.frameCoord v x ⬝ᵥ L.frameCoord v y :=
  mul_integralForm_eq_dotProduct_frameCoord horth (n := 8) (fun i ↦ by rw [hnorm i]; norm_num)
    (by norm_num) (by rw [Fintype.card_fin, hrank]) x y

/-- **The scaled map** `Φ w = ((w, v i) / 2)ᵢ` of the ambient space. On a lattice vector `x` it is
half the integral coordinates, `Φ x = a x / 2` (`SphereCeti.Leech.frameMap_coe`). -/
noncomputable def frameMap (L : IntegralLattice W) (v : Fin 24 → L) : W →ₗ[ℚ] Fin 24 → ℚ :=
  LinearMap.pi fun i ↦ (2⁻¹ : ℚ) • L.form.flip (v i)

/-- The coordinate `i` of the scaled map is `(w, v i) / 2`. -/
@[simp]
theorem frameMap_apply (v : Fin 24 → L) (w : W) (i : Fin 24) :
    frameMap L v w i = L.form w (v i) / 2 := by
  simp [frameMap, div_eq_inv_mul, L.isSymm.eq (v i) w]

/-- On a lattice vector, the scaled map is half the integral coordinates: `Φ x = a x / 2`. -/
theorem frameMap_coe (v : Fin 24 → L) (x : L) :
    frameMap L v x = fun i ↦ (L.frameCoord v x i : ℚ) / 2 := by
  funext i
  simp

/-- **The form in the scaled coordinates.** For a frame, `(w, w') = Φ w ⬝ᵥ Φ w' / 2`. -/
theorem form_eq_dotProduct_frameMap_div_two (hrank : finrank ℚ W = 24) {v : Fin 24 → L}
    (hnorm : ∀ i, L.norm (v i) = 8) (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (w w' : W) : L.form w w' = frameMap L v w ⬝ᵥ frameMap L v w' / 2 := by
  rw [form_eq_sum_mul_div horth hnorm (by norm_num) (by rw [Fintype.card_fin, hrank]),
    dotProduct, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameMap_apply, frameMap_apply]
  ring

/-- **The scaled map is isometric** onto the ambient space of the Leech lattice: for a frame,
`Φ` carries the form of `L` to the form of `TauCeti.leechLattice`, half the dot product. -/
theorem leechLattice_form_frameMap (hrank : finrank ℚ W = 24) {v : Fin 24 → L}
    (hnorm : ∀ i, L.norm (v i) = 8) (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (w w' : W) : leechLattice.form (frameMap L v w) (frameMap L v w') = L.form w w' := by
  rw [leechLattice_form, ConstructionA.form_apply, form_eq_dotProduct_frameMap_div_two hrank hnorm
    horth]
  norm_num

/-- For a frame, the scaled map is injective. -/
theorem frameMap_injective (hrank : finrank ℚ W = 24) {v : Fin 24 → L}
    (hnorm : ∀ i, L.norm (v i) = 8) (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0) :
    Function.Injective (frameMap L v) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_
  rw [← sum_form_div_smul_eq horth hnorm (by norm_num) (by rw [Fintype.card_fin, hrank]) w]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := congrFun hw i
  rw [frameMap_apply, Pi.zero_apply, div_eq_zero_iff] at h
  rw [h.resolve_right two_ne_zero, zero_div, zero_smul]

/-! ### An odd vector and the sign normalization -/

/-- **An odd vector.** If `L` is unimodular and rootless and `v` is a family of vectors of norm `8`
in one class modulo `2L`, some lattice vector has all its integral coordinates odd. Otherwise, by
common parity, every pairing with `v 0` is even, so `v 0 = 2 z` with `z ∈ L` of norm `2`. -/
theorem exists_odd_frameCoord (hunimodular : L.IsUnimodular) (hrootless : L.IsRootless)
    (v : Fin 24 → L) (hnorm : ∀ i, L.norm (v i) = 8)
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j)) :
    ∃ x₀ : L, ∀ i, Odd (L.frameCoord v x₀ i) := by
  by_contra! h
  have heven (x : L) : Even (L.integralForm x (v 0)) := by
    rw [← frameCoord_apply]
    obtain ⟨i, hi⟩ := h x
    by_contra h0
    exact Int.not_even_iff_odd.mpr (L.odd_frameCoord_of_odd hclass (Int.not_even_iff_odd.mp h0) i)
      hi
  obtain ⟨z, hz⟩ := hunimodular.exists_two_smul_eq heven
  refine isRootless_iff_forall_norm_ne.mp hrootless z ?_
  have h8 := hnorm 0
  rw [← hz, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ,
    IntegralLattice.norm_smul] at h8
  push_cast at h8
  linarith

/-- **Sign normalization of a frame.** Let `L` be unimodular and rootless, and `v` a frame of `L`:
`24` pairwise orthogonal vectors of norm `8` in one class modulo `2L`. Then the signs of the `v i`
can be changed so that the new family `v'` is again a frame with the same frame code, and some
`x₀ ∈ L` has integral coordinates `a x₀ i = (x₀, v' i) ≡ 1 (mod 4)` for all `i`. -/
theorem exists_frame_frameCoord_modEq_one (hunimodular : L.IsUnimodular)
    (hrootless : L.IsRootless) (v : Fin 24 → L) (hnorm : ∀ i, L.norm (v i) = 8)
    (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j)) :
    ∃ v' : Fin 24 → L, (∃ ε : Fin 24 → ℤˣ, v' = fun i ↦ ε i • v i) ∧
      (∀ i, L.norm (v' i) = 8) ∧ (Pairwise fun i j ↦ L.form (v' i) (v' j) = 0) ∧
      (∀ i j, (Submodule.Quotient.mk (v' i) : QuotSMulTop (2 : ℤ) L) =
        Submodule.Quotient.mk (v' j)) ∧
      frameCode L v' = frameCode L v ∧
      ∃ x₀ : L, ∀ i, L.frameCoord v' x₀ i ≡ 1 [ZMOD 4] := by
  obtain ⟨x₀, hx₀⟩ := exists_odd_frameCoord hunimodular hrootless v hnorm hclass
  obtain ⟨ε, hε⟩ := L.exists_frameCoord_units_smul_modEq_one hx₀
  refine ⟨fun i ↦ ε i • v i, ⟨ε, rfl⟩, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_,
    frameCode_units_smul v ε, x₀, hε⟩
  · dsimp only
    rw [norm_units_smul, hnorm]
  · dsimp only
    rw [form_units_smul_units_smul, horth hij, mul_zero]
  · dsimp only
    rw [mk_units_smul, mk_units_smul, hclass]

end SphereCeti.Leech
