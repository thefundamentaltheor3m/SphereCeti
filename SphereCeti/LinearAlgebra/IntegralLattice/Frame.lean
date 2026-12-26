/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.LinearAlgebra.IntegralLattice.Norm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthogonal frames of integral lattices

Let `L` be an integral lattice in a rational vector space `W` and `v : ι → L` a family of lattice
vectors. The *integral coordinates* of `x ∈ L` are the pairings `a x i = (x, v i)`, integers since
`L` is integral (`TauCeti.IntegralLattice.frameCoord`).

Suppose that the `v i` are pairwise orthogonal of a common nonzero norm `n`, and that there are
`dim W` of them. They are linearly independent, so they form a basis of `W`, and every vector
expands as `x = ∑ i, ((x, v i) / n) • v i`. Hence `(x, y) = ∑ i, (x, v i) (y, v i) / n`; for
lattice vectors, `n (x, y) = a x ⬝ᵥ a y`.

## Main definitions

* `TauCeti.IntegralLattice.frameCoord`: the integral coordinates `x ↦ ((x, v i))ᵢ`.

## Main statements

* `TauCeti.IntegralLattice.sum_form_div_smul_eq`: the expansion `x = ∑ i, ((x, v i) / n) • v i`
  in an orthogonal family of `dim W` vectors of norm `n ≠ 0`.
* `TauCeti.IntegralLattice.form_eq_sum_mul_div`: in such a family,
  `(x, y) = ∑ i, (x, v i) (y, v i) / n`.
* `TauCeti.IntegralLattice.mul_integralForm_eq_dotProduct_frameCoord`: for lattice vectors,
  `n (x, y) = a x ⬝ᵥ a y`.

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

end TauCeti.IntegralLattice
