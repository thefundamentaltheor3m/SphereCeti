/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.QuotSMulTop

/-!
# Orthogonal frames of integral lattices

Let `L` be an integral lattice in a rational vector space `W` and `v : ι → L` a family of lattice
vectors. The *integral coordinates* of `x ∈ L` are the pairings `a x i = (x, v i)`, integers since
`L` is integral (`TauCeti.IntegralLattice.frameCoord`).

Suppose that the `v i` are pairwise orthogonal of a common nonzero norm `n`, and that there are
`dim W` of them. They are linearly independent, so they form a basis of `W`, and every vector
expands as `x = ∑ i, ((x, v i) / n) • v i`. Hence `(x, y) = ∑ i, (x, v i) (y, v i) / n`; for
lattice vectors, `n (x, y) = a x ⬝ᵥ a y`.

If the `v i` all lie in one class of `L / 2L`, then `v i - v j = 2 z` with `z ∈ L`, so the integral
coordinates of a lattice vector all have the same parity. If `L` is unimodular, a lattice vector
all of whose pairings with `L` are even is twice a lattice vector, since half of it lies in the
dual lattice `L^* = L`.

Changing the signs of the `v i` changes the signs of the integral coordinates and preserves
norms, orthogonality and classes modulo `2L`. The signs can be chosen to make the coordinates of a
vector with odd coordinates all congruent to `1` modulo `4`.

## Main definitions

* `TauCeti.IntegralLattice.frameCoord`: the integral coordinates `x ↦ ((x, v i))ᵢ`.

## Main statements

* `TauCeti.IntegralLattice.sum_form_div_smul_eq`: the expansion `x = ∑ i, ((x, v i) / n) • v i`
  in an orthogonal family of `dim W` vectors of norm `n ≠ 0`.
* `TauCeti.IntegralLattice.form_eq_sum_mul_div`: in such a family,
  `(x, y) = ∑ i, (x, v i) (y, v i) / n`.
* `TauCeti.IntegralLattice.mul_integralForm_eq_dotProduct_frameCoord`: for lattice vectors,
  `n (x, y) = a x ⬝ᵥ a y`.
* `TauCeti.IntegralLattice.frameCoord_modEq_two`: the integral coordinates relative to a family in
  one class modulo `2L` are congruent modulo `2`.
* `TauCeti.IntegralLattice.IsUnimodular.exists_two_smul_eq`: in a unimodular lattice, a vector
  pairing evenly with the lattice is twice a lattice vector.
* `TauCeti.IntegralLattice.IsUnimodular.sum_div_smul_mem_carrier_iff`: in a unimodular lattice,
  `∑ i, (s i / n) • v i` is a lattice vector exactly when `n` divides every `s ⬝ᵥ a x`.
* `TauCeti.IntegralLattice.exists_frameCoord_units_smul_modEq_one`: the signs of a family can be
  chosen so that odd integral coordinates become congruent to `1` modulo `4`.

## References

* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. **7** (1969), 137–142.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer
  (1999), Chapter 12.
-/

public section

open Module

namespace TauCeti.IntegralLattice

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (L : IntegralLattice W) {ι : Type*}

/-! ### Integral coordinates -/

/-- **The integral coordinates** of a lattice vector `x` relative to a family `v` of lattice
vectors: the pairings `(x, v i)`, integers since `L` is integral. -/
noncomputable def frameCoord (v : ι → L) : L →ₗ[ℤ] ι → ℤ :=
  LinearMap.pi fun i ↦ L.integralForm.flip (v i)

/-- The integral coordinate `i` of `x` is the integral pairing `(x, v i)`. -/
@[simp]
theorem frameCoord_apply (v : ι → L) (x : L) (i : ι) :
    L.frameCoord v x i = L.integralForm x (v i) :=
  (rfl)

/-- The integral coordinates are the rational pairings `(x, v i)`. -/
theorem intCast_frameCoord (v : ι → L) (x : L) (i : ι) :
    (L.frameCoord v x i : ℚ) = L.form x (v i) :=
  L.integralForm_cast x (v i)

/-! ### Orthogonal families -/

section Orthogonal

variable {L} {v : ι → L} {n : ℚ}

/-- The pairing of a combination of pairwise orthogonal vectors of norm `n` with one of them:
`(∑ i, c i • v i, v j) = c j n`. -/
theorem form_sum_smul_left [Fintype ι] (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (hnorm : ∀ i, L.norm (v i) = n) (c : ι → ℚ) (j : ι) :
    L.form (∑ i, c i • (v i : W)) (v j) = c j * n := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
    rw [map_smul, LinearMap.smul_apply, horth hij, smul_zero]) (by simp),
    map_smul, LinearMap.smul_apply, smul_eq_mul, ← L.norm_apply, hnorm]

/-- **Expansion in an orthogonal family.** If `v` consists of `dim W` pairwise orthogonal vectors of
norm `n ≠ 0`, then every `x` is `∑ i, ((x, v i) / n) • v i`. -/
theorem sum_form_div_smul_eq [Fintype ι] (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (hnorm : ∀ i, L.norm (v i) = n) (hn : n ≠ 0) (hcard : Fintype.card ι = finrank ℚ W)
    (x : W) : ∑ i, (L.form x (v i) / n) • (v i : W) = x := by
  have hli : LinearIndependent ℚ fun i ↦ (v i : W) :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (fun i j hij ↦ horth hij) fun i ↦ by
      rw [← L.norm_apply, hnorm i]
      exact hn
  have := L.finiteDimensional
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli hcard
  have hx : ∑ i, b.repr x i • (v i : W) = x := by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using b.sum_repr x
  conv_rhs => rw [← hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := form_sum_smul_left horth hnorm (b.repr x) j
  rw [hx] at h
  rw [h, mul_div_cancel_right₀ _ hn]

/-- **The form in an orthogonal family.** If `v` consists of `dim W` pairwise orthogonal vectors
of norm `n ≠ 0`, then `(x, y) = ∑ i, (x, v i) (y, v i) / n`. -/
theorem form_eq_sum_mul_div [Fintype ι] (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (hnorm : ∀ i, L.norm (v i) = n) (hn : n ≠ 0) (hcard : Fintype.card ι = finrank ℚ W)
    (x y : W) : L.form x y = (∑ i, L.form x (v i) * L.form y (v i)) / n := by
  conv_lhs => rw [← sum_form_div_smul_eq horth hnorm hn hcard x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L.isSymm.eq (v i) y]
  ring

/-- **The form in integral coordinates.** If `v` consists of `dim W` pairwise orthogonal lattice
vectors of norm `n ≠ 0`, then `n (x, y) = a x ⬝ᵥ a y` for lattice vectors `x` and `y`. -/
theorem mul_integralForm_eq_dotProduct_frameCoord [Fintype ι]
    (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0) {n : ℤ} (hnorm : ∀ i, L.norm (v i) = n)
    (hn : n ≠ 0) (hcard : Fintype.card ι = finrank ℚ W) (x y : L) :
    n * L.integralForm x y = L.frameCoord v x ⬝ᵥ L.frameCoord v y := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, integralForm_cast, form_eq_sum_mul_div horth hnorm (by exact_mod_cast hn)
    hcard, mul_div_cancel₀ _ (by exact_mod_cast hn), dotProduct, Int.cast_sum]
  simp only [Int.cast_mul, intCast_frameCoord]

end Orthogonal

/-! ### Families in one class modulo twice the lattice -/

/-- Two lattice vectors in one class modulo `2L` have pairings with any lattice vector that are
congruent modulo `2`: if `u - u' = 2 z`, then `(x, u) - (x, u') = 2 (x, z)`. -/
theorem integralForm_modEq_two_of_mk_eq {u u' : L}
    (h : (Submodule.Quotient.mk u : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk u') (x : L) :
    L.integralForm x u ≡ L.integralForm x u' [ZMOD 2] := by
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists
    (u - u') (2 : ℤ) (⊤ : Submodule ℤ L)).mp ((Submodule.Quotient.eq _).mp h)
  refine (Int.modEq_iff_dvd.mpr ⟨-L.integralForm x z, ?_⟩)
  rw [show u = u' + (2 : ℤ) • z by rw [hz]; abel, map_add, map_zsmul, smul_eq_mul]
  ring

/-- **Common parity.** The integral coordinates relative to a family in one class modulo `2L` are
congruent modulo `2`. -/
theorem frameCoord_modEq_two {v : ι → L}
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j)) (x : L) (i j : ι) :
    L.frameCoord v x i ≡ L.frameCoord v x j [ZMOD 2] :=
  L.integralForm_modEq_two_of_mk_eq (hclass i j) x

/-- The integral coordinates relative to a family in one class modulo `2L` are all odd as soon as
one of them is. -/
theorem odd_frameCoord_of_odd {v : ι → L}
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j)) {x : L} {j : ι} (hx : Odd (L.frameCoord v x j)) (i : ι) :
    Odd (L.frameCoord v x i) := by
  have h := L.frameCoord_modEq_two hclass x i j
  rw [Int.odd_iff] at hx ⊢
  rw [Int.ModEq] at h
  omega

/-- **Halving in a unimodular lattice.** In a unimodular lattice, a vector `u` whose pairings with
all lattice vectors are even is `2 z` for a lattice vector `z`: the vector `u / 2` lies in the dual
lattice, which is `L`. -/
theorem IsUnimodular.exists_two_smul_eq {L : IntegralLattice W} (hL : L.IsUnimodular) {u : L}
    (hu : ∀ x : L, Even (L.integralForm x u)) : ∃ z : L, (2 : ℤ) • z = u := by
  have hmem : (2⁻¹ : ℚ) • (u : W) ∈ L.carrier := by
    refine (L.isUnimodular_iff_dualCarrier_le.mp hL) ?_
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨k, hk⟩ := hu ⟨y, hy⟩
    refine Submodule.mem_one.mpr ⟨k, ?_⟩
    have hk' := congrArg (Int.cast : ℤ → ℚ) hk
    rw [integralForm_cast, L.isSymm.eq] at hk'
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hk', Algebra.algebraMap_eq_smul_one,
      Int.cast_add, zsmul_eq_mul, mul_one]
    ring
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  norm_num

/-- **Membership in a unimodular lattice through integral coordinates.** For lattice vectors `v i`
and integers `s i` and `n ≠ 0`, the combination `∑ i, (s i / n) • v i` lies in a unimodular lattice
`L` exactly when `n` divides `s ⬝ᵥ a x` for every `x ∈ L`: these are `n` times its pairings
with `L`, and `L` is its own dual lattice. -/
theorem IsUnimodular.sum_div_smul_mem_carrier_iff [Fintype ι] {L : IntegralLattice W}
    (hL : L.IsUnimodular) (v : ι → L) (s : ι → ℤ) {n : ℤ} (hn : n ≠ 0) :
    ∑ i, ((s i : ℚ) / n) • (v i : W) ∈ L.carrier ↔ ∀ x : L, n ∣ s ⬝ᵥ L.frameCoord v x := by
  have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hpair (x : L) : L.form (∑ i, ((s i : ℚ) / n) • (v i : W)) x =
      ((s ⬝ᵥ L.frameCoord v x : ℤ) : ℚ) / n := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Int.cast_sum, Int.cast_mul, intCast_frameCoord, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L.isSymm.eq (v i : W) x]
    ring
  refine (SetLike.ext_iff.mp (L.isUnimodular_def.mp hL) _).trans ?_
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  refine ⟨fun h x ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Submodule.mem_one.mp (h x x.2)
    rw [hpair, eq_div_iff hn', eq_intCast] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk.symm⟩
  · obtain ⟨k, hk⟩ := h ⟨y, hy⟩
    refine Submodule.mem_one.mpr ⟨k, ?_⟩
    rw [hpair ⟨y, hy⟩, hk, eq_intCast, Int.cast_mul, mul_div_cancel_left₀ _ hn']

/-! ### Changing signs -/

/-- Changing the sign of `v i` changes the sign of the coordinate `i`. -/
theorem frameCoord_units_smul (ε : ι → ℤˣ) (v : ι → L) (x : L) (i : ι) :
    L.frameCoord (fun i ↦ ε i • v i) x i = ε i * L.frameCoord v x i := by
  rw [frameCoord_apply, frameCoord_apply, Units.smul_def, map_zsmul, smul_eq_mul]

/-- Changing the sign of a lattice vector does not change its norm. -/
theorem norm_units_smul (u : ℤˣ) (x : L) : L.norm ((u • x : L) : W) = L.norm x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, Submodule.coe_neg, norm_neg]

/-- Changing the signs of two lattice vectors changes their pairing by the product of the signs. -/
theorem form_units_smul_units_smul (u u' : ℤˣ) (x y : L) :
    L.form ((u • x : L) : W) ((u' • y : L) : W) = ((u * u' : ℤˣ) : ℤ) * L.form x y := by
  rw [← integralForm_cast, ← integralForm_cast, Units.smul_def, Units.smul_def, map_zsmul,
    map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Units.val_mul]
  push_cast
  ring

/-- Changing the sign of a lattice vector does not change its class modulo `2L`. -/
theorem mk_units_smul (u : ℤˣ) (x : L) :
    (Submodule.Quotient.mk (u • x) : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, Submodule.Quotient.mk_neg, QuotSMulTop.neg_eq_self]

/-- **Sign normalization.** If the integral coordinates of `x` are all odd, the signs of the family
can be chosen so that they are all congruent to `1` modulo `4`. -/
theorem exists_frameCoord_units_smul_modEq_one {v : ι → L} {x : L}
    (hx : ∀ i, Odd (L.frameCoord v x i)) :
    ∃ ε : ι → ℤˣ, ∀ i, L.frameCoord (fun i ↦ ε i • v i) x i ≡ 1 [ZMOD 4] := by
  classical
  refine ⟨fun i ↦ if L.frameCoord v x i % 4 = 1 then 1 else -1, fun i ↦ ?_⟩
  have hi := Int.odd_iff.mp (hx i)
  rw [frameCoord_units_smul, Int.ModEq]
  split_ifs with h
  · simpa using h
  · push_cast
    omega

end TauCeti.IntegralLattice
