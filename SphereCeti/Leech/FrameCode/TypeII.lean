/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Leech.FrameCode
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The frame code is a Type II code of minimum weight at least `8`

Let `L` be an even unimodular rootless lattice of rank `24`, `v : Fin 24 → L` a frame, and
`C = frameCode L v`. Write `a x i = (x, v i)`, so that `8 (x, y) = a x ⬝ᵥ a y`.

* `C` is doubly even: if `a x = 2 t`, then `t ⬝ᵥ t = 2 (x, x)` is divisible by `4`, and
  `t ⬝ᵥ t` is congruent modulo `4` to the number of odd `t i`. Hence `C ≤ C^⊥`.
* After a change of signs, which preserves `C`, some `x₀ ∈ L` has `a x₀ i ≡ 1 (mod 4)` for all `i`.
  Then every integer vector `t` reducing to a word of `C^⊥` with `4 ∣ ∑ i, t i` lifts to the
  lattice: `y = ∑ i, (t i / 4) • v i` lies in `L`, and `a y = 2 t`.
* `C^⊥ ≤ C`: the all-ones word lies in `C`, as the reduction of `a (2 x₀) / 2`, so a word of `C^⊥`
  has even weight. Its lift to `{0, 1}` has sum `0` or `2` modulo `4`; in the second case, adding
  `2` to one coordinate corrects the sum. The lifting lemma puts the word in `C`.
* `C` has no word of weight `4`: its lift to `{0, 1}` would give `y ∈ L` of norm
  `t ⬝ᵥ t / 2 = 2`.

## Main statements

* `SphereCeti.Leech.exists_frameCoord_eq_two_mul`: the lifting lemma.
* `SphereCeti.Leech.isTypeII_frameCode`: the frame code is a Type II code, and its nonzero words
  have weight at least `8`.

## References

* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. **7** (1969), 137–142.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer
  (1999), Chapter 12.
-/

public section

open Module TauCeti TauCeti.IntegralLattice

namespace SphereCeti.Leech

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {L : IntegralLattice W} {v : Fin 24 → L}

/-- The square norm of an integer vector is congruent modulo `4` to the weight of its reduction
modulo `2`: the square of an integer is `0` or `1` modulo `4`, according to its parity. -/
theorem natCast_hammingNorm_modEq_dotProduct_self {ι : Type*} [Fintype ι] (t : ι → ℤ) :
    (hammingNorm fun i ↦ (t i : ZMod 2) : ℤ) ≡ t ⬝ᵥ t [ZMOD 4] := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum, dotProduct]
  refine Int.ModEq.sum fun i _ ↦ ?_
  rcases Int.even_or_odd (t i) with h | h
  · rw [ite_eq_right (not_not.mpr ((ZMod.intCast_eq_zero_iff_even).mpr h))]
    obtain ⟨k, hk⟩ := h
    exact Int.modEq_iff_dvd.mpr ⟨k * k, by rw [hk]; push_cast; ring⟩
  · rw [ite_eq_left fun h0 ↦ Int.not_even_iff_odd.mpr h (ZMod.intCast_eq_zero_iff_even.mp h0)]
    obtain ⟨k, hk⟩ := h
    exact Int.modEq_iff_dvd.mpr ⟨k * k + k, by rw [hk]; push_cast; ring⟩

/-- For a frame of an even lattice, the frame code is doubly even: if `a x = 2 t`, then
`t ⬝ᵥ t = 2 (x, x)` is divisible by `4`. -/
theorem isDoublyEven_frameCode (hrank : finrank ℚ W = 24) (heven : L.IsEven)
    (hnorm : ∀ i, L.norm (v i) = 8) (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0) :
    BinaryCode.IsDoublyEven (frameCode L v) := by
  refine BinaryCode.isDoublyEven_iff.mpr fun c hc ↦ ?_
  obtain ⟨x, t, hx, rfl⟩ := mem_frameCode_iff.mp hc
  obtain ⟨k, hk⟩ := heven.exists_norm_eq_two_mul x
  replace hk : L.integralNorm x = 2 * k := by
    rw [← integralNorm_cast] at hk
    exact_mod_cast hk
  have h := eight_mul_integralForm_eq_dotProduct_frameCoord hrank hnorm horth x x
  rw [← integralNorm_apply, hk, show L.frameCoord v x = (2 : ℤ) • t from funext hx,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hmod := natCast_hammingNorm_modEq_dotProduct_self t
  rw [Int.ModEq] at hmod
  omega

/-- **The lifting lemma.** Let `v` be a family in one class modulo `2L` of a unimodular lattice
`L`, with some `x₀ ∈ L` whose integral coordinates are all `1` modulo `4`. If the integer vector `t`
reduces to a word of the dual of the frame code and `4 ∣ ∑ i, t i`, then `∑ i, (t i / 4) • v i` is a
lattice vector `y`; for a frame, its integral coordinates are `a y = 2 t`. -/
theorem exists_frameCoord_eq_two_mul (hunimodular : L.IsUnimodular)
    (hnorm : ∀ i, L.norm (v i) = 8) (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j))
    {x₀ : L} (hx₀ : ∀ i, L.frameCoord v x₀ i ≡ 1 [ZMOD 4]) {t : Fin 24 → ℤ}
    (ht : (fun i ↦ (t i : ZMod 2)) ∈ (frameCode L v).euclideanDual) (hsum : 4 ∣ ∑ i, t i) :
    ∃ y : L, (y : W) = ∑ i, ((t i : ℚ) / 4) • (v i : W) ∧ ∀ i, L.frameCoord v y i = 2 * t i := by
  -- Vectors with even coordinates pair with `t` as words of the frame code do.
  have heven (x : L) (hx : ∀ i, Even (L.frameCoord v x i)) : 4 ∣ t ⬝ᵥ L.frameCoord v x := by
    choose s hs using fun i ↦ (hx i).two_dvd
    have h0 := Submodule.mem_euclideanDual'.mp ht _ (mem_frameCode_iff.mpr ⟨x, s, hs, rfl⟩)
    have h2 : (2 : ℤ) ∣ t ⬝ᵥ s := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
      simpa [dotProduct] using h0
    rw [show L.frameCoord v x = (2 : ℤ) • s from funext hs, dotProduct_smul, smul_eq_mul]
    exact mul_dvd_mul_left 2 h2
  -- The vector `x₀` pairs with `t` as the all-ones vector does, modulo `4`.
  have hodd : 4 ∣ t ⬝ᵥ L.frameCoord v x₀ := by
    refine (Int.ModEq.dvd_iff (Int.ModEq.sum fun i _ ↦ ?_)).mpr hsum
    simpa using (hx₀ i).mul_left (t i)
  have hdvd (x : L) : 4 ∣ t ⬝ᵥ L.frameCoord v x := by
    by_cases hx : ∀ i, Even (L.frameCoord v x i)
    · exact heven x hx
    · obtain ⟨j, hj⟩ := not_forall.mp hx
      have hxodd := L.odd_frameCoord_of_odd hclass (Int.not_even_iff_odd.mp hj)
      have h := heven (x - x₀) fun i ↦ by
        have h1 := Int.odd_iff.mp (hxodd i)
        have h2 := hx₀ i
        rw [Int.ModEq] at h2
        rw [map_sub, Pi.sub_apply, Int.even_iff]
        omega
      rw [map_sub, dotProduct_sub] at h
      exact (dvd_sub_left hodd).mp h
  have hmem := (hunimodular.sum_div_smul_mem_carrier_iff v t four_ne_zero).mpr hdvd
  rw [Int.cast_ofNat] at hmem
  refine ⟨⟨_, hmem⟩, rfl, fun i ↦ ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [intCast_frameCoord, form_sum_smul_left horth hnorm]
  push_cast
  ring

/-- If some `x₀ ∈ L` has odd integral coordinates, the all-ones word lies in the frame code: it is
the reduction of `a (2 x₀) / 2 = a x₀`. -/
theorem one_mem_frameCode {x₀ : L} (hx₀ : ∀ i, Odd (L.frameCoord v x₀ i)) :
    (1 : Fin 24 → ZMod 2) ∈ frameCode L v :=
  mem_frameCode_iff.mpr ⟨(2 : ℤ) • x₀, L.frameCoord v x₀, fun i ↦ by
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul], funext fun i ↦
      ((ZMod.intCast_eq_one_iff_odd).mpr (hx₀ i)).symm⟩

/-- **The frame code is Type II of minimum weight at least `8`.** Let `L` be an even unimodular
rootless lattice of rank `24` and `v` a frame of `L`: `24` pairwise orthogonal vectors of norm `8`
in one class modulo `2L`. Then the frame code is doubly even and self-dual, and its nonzero words have
weight at least `8`. -/
theorem isTypeII_frameCode (hrank : finrank ℚ W = 24) (heven : L.IsEven)
    (hunimodular : L.IsUnimodular) (hrootless : L.IsRootless) (hnorm : ∀ i, L.norm (v i) = 8)
    (horth : Pairwise fun i j ↦ L.form (v i) (v j) = 0)
    (hclass : ∀ i j, (Submodule.Quotient.mk (v i) : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk (v j)) :
    BinaryCode.IsTypeII (frameCode L v) ∧ ∀ c ∈ frameCode L v, c ≠ 0 → 8 ≤ hammingNorm c := by
  -- Normalize the signs of the frame; this does not change the code.
  obtain ⟨v', -, hnorm', horth', hclass', hcode, x₀, hx₀⟩ :=
    exists_frame_frameCoord_modEq_one hunimodular hrootless v hnorm horth hclass
  rw [← hcode]
  clear hcode hnorm horth hclass
  have hDE := isDoublyEven_frameCode hrank heven hnorm' horth'
  have hle := hDE.isSelfOrthogonal.le_euclideanDual
  -- The lift of a word to `{0, 1}`.
  have hval (c : Fin 24 → ZMod 2) : (fun i ↦ (((c i).val : ℤ) : ZMod 2)) = c :=
    funext fun i ↦ by simp
  have hsum (c : Fin 24 → ZMod 2) : ∑ i, ((c i).val : ℤ) = hammingNorm c := by
    exact_mod_cast sum_val_eq_hammingNorm c
  refine ⟨hDE.isTypeII (Submodule.isSelfDual_iff.mpr (le_antisymm hle fun c hc ↦ ?_)),
    fun c hc hne ↦ ?_⟩
  · -- It suffices to find a lift `t` of `c` with `4 ∣ ∑ i, t i`.
    suffices ∃ t : Fin 24 → ℤ, (fun i ↦ (t i : ZMod 2)) = c ∧ 4 ∣ ∑ i, t i by
      obtain ⟨t, rfl, ht⟩ := this
      obtain ⟨y, -, hy⟩ :=
        exists_frameCoord_eq_two_mul hunimodular hnorm' horth' hclass' hx₀ hc ht
      exact mem_frameCode_iff.mpr ⟨y, t, hy, rfl⟩
    have h1 : (1 : Fin 24 → ZMod 2) ∈ frameCode L v' := one_mem_frameCode (x₀ := x₀) fun i ↦ by
      have h : L.frameCoord v' x₀ i % 4 = 1 := hx₀ i
      rw [Int.odd_iff]
      omega
    have hwt : 2 ∣ hammingNorm c := by
      rw [← ZMod.natCast_eq_zero_iff, ← dotProduct_one_eq_hammingNorm]
      exact Submodule.mem_euclideanDual'.mp hc 1 h1
    by_cases h4 : 4 ∣ hammingNorm c
    · exact ⟨fun i ↦ (c i).val, hval c, by rw [hsum]; exact_mod_cast h4⟩
    · refine ⟨(fun i ↦ ((c i).val : ℤ)) + Pi.single 0 2, funext fun i ↦ ?_, ?_⟩
      · have h2 : ((Pi.single 0 2 : Fin 24 → ℤ) i : ZMod 2) = 0 := by
          rcases eq_or_ne i 0 with rfl | hi
          · rw [Pi.single_eq_same]; rfl
          · rw [Pi.single_eq_of_ne hi, Int.cast_zero]
        rw [Pi.add_apply, Int.cast_add, h2, add_zero]
        exact congrFun (hval c) i
      · simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, Finset.sum_pi_single',
          Finset.mem_univ, ite_true]
        omega
  · -- A word of weight `4` would lift to a vector of norm `2`.
    by_contra! hlt
    have h4 := BinaryCode.isDoublyEven_iff.mp hDE c hc
    have hpos := hammingNorm_pos_iff.mpr hne
    have hwt : hammingNorm c = 4 := by omega
    obtain ⟨y, -, hy⟩ := exists_frameCoord_eq_two_mul (t := fun i ↦ ((c i).val : ℤ)) hunimodular
      hnorm' horth' hclass' hx₀ (by rw [hval]; exact hle hc) (by rw [hsum, hwt]; norm_num)
    have hself : (fun i ↦ ((c i).val : ℤ)) ⬝ᵥ (fun i ↦ ((c i).val : ℤ)) = 4 := by
      rw [show (4 : ℤ) = hammingNorm c by rw [hwt]; rfl, ← hsum, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      generalize c i = b
      fin_cases b <;> rfl
    have h := eight_mul_integralForm_eq_dotProduct_frameCoord hrank hnorm' horth' y y
    rw [show L.frameCoord v' y = (2 : ℤ) • fun i ↦ ((c i).val : ℤ) from funext hy,
      smul_dotProduct, dotProduct_smul, hself, ← integralNorm_apply] at h
    have h2 : L.integralNorm y = 2 := by
      simp only [smul_eq_mul] at h
      omega
    refine isRootless_iff_forall_norm_ne.mp hrootless y ?_
    rw [← integralNorm_cast, h2, Int.cast_ofNat]

end SphereCeti.Leech
