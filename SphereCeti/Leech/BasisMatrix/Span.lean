/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Leech.BasisMatrix
public import SphereCeti.Leech.Lattice.Basic
public import SphereCeti.Leech.ResidueCoordinates

import SphereCeti.InformationTheory.Coding.Binary.Golay.Basic

/-!
# The published basis of the Leech lattice

Conway and Sloane's standard generator matrix `M = basisCoordinateMatrix` of the Leech lattice is
an integer `24 × 24` matrix whose rows, divided by `√8`, are the vectors
`b₀, …, b₂₃ = basisVector 0, …, basisVector 23` of `ℝ^24`.  Its coordinates are those of the
Miracle Octad Generator, which realize the extended binary Golay code differently from TauCeti's
systematic code `TauCeti.BinaryGolay.code`.  This file proves that after the explicit coordinate
permutation `basisCoordPerm` these rows span exactly the Euclidean Leech lattice
`SphereCeti.Leech.lattice`: a vector `x` lies in the lattice if and only if its permuted copy
`coordPerm basisCoordPerm x` is an integer combination of the `bᵢ`.

The permutation `basisCoordPerm` sends TauCeti's coordinate `l` to the Conway–Sloane coordinate
`basisCoordPerm l`.  It carries the octads of `TauCeti.BinaryGolay.code` to the octads of the
Golay code of the Conway–Sloane coordinates; any permutation with this property would do.

## Main definitions and results

* `SphereCeti.Leech.coordPerm`: a permutation of the coordinates of `ℝ^24`, as a linear isometry.
* `SphereCeti.Leech.basisVector`: the `i`-th row of `basisCoordinateMatrix`, divided by `√8`.
* `SphereCeti.Leech.basisCoordPerm`: the coordinate permutation from TauCeti's Golay coordinates to
  Conway–Sloane's.
* `SphereCeti.Leech.coordPerm_symm_basisVector_mem_lattice`: each permuted basis vector lies in the
  Euclidean Leech lattice.
* `SphereCeti.Leech.mem_lattice_iff_coordPerm_mem_span`: `x` lies in the lattice if and only if
  `coordPerm basisCoordPerm x` lies in the `ℤ`-span of the basis vectors.
* `SphereCeti.Leech.exists_coordPerm_span_basisVectors`: the same statement with the permutation
  existentially quantified.

## Sources

The Leech lattice, the binary Golay code and the integrality of the Leech form are TauCeti's
(repository `TauCetiProject/TauCeti`, commit `83769e442d55cda9d85b3927a93b286831c595ff`, files
`TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Basic.lean`,
`TauCeti/InformationTheory/Coding/Binary/Golay/Basic.lean` and
`TauCeti/LinearAlgebra/IntegralLattice/Basic.lean`).  The certificates are new.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer
  (1999), Chapter 4, §11, Figure 4.12 (the generator matrix), and Chapter 11 (the Miracle Octad
  Generator).
-/

public section

open scoped InnerProductSpace Matrix

namespace SphereCeti.Leech

/-! ### Coordinate permutations and the basis vectors -/

/-- A permutation `σ` of the coordinates of `ℝ^24`, as a linear isometry: the `j`-th coordinate of
`coordPerm σ x` is `x (σ.symm j)`. -/
noncomputable def coordPerm (σ : Equiv.Perm (Fin 24)) :
    EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- The `j`-th coordinate of `coordPerm σ x` is the `σ.symm j`-th coordinate of `x`. -/
@[simp]
theorem coordPerm_apply (σ : Equiv.Perm (Fin 24)) (x : EuclideanSpace ℝ (Fin 24)) (j : Fin 24) :
    coordPerm σ x j = x (σ.symm j) :=
  (rfl)

example (x : EuclideanSpace ℝ (Fin 24)) (j : Fin 24) :
    coordPerm (Equiv.refl _) x j = x j := by
  simp

/-- The inverse of the coordinate permutation by `σ` is the coordinate permutation by `σ.symm`. -/
@[simp]
theorem coordPerm_symm (σ : Equiv.Perm (Fin 24)) : (coordPerm σ).symm = coordPerm σ.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm σ

example (σ : Equiv.Perm (Fin 24)) (x : EuclideanSpace ℝ (Fin 24)) (j : Fin 24) :
    (coordPerm σ).symm x j = x (σ j) := by
  simp

/-- Permuting the coordinates by `σ` and then by `σ.symm` returns the original vector. -/
@[simp]
theorem coordPerm_symm_coordPerm (σ : Equiv.Perm (Fin 24)) (x : EuclideanSpace ℝ (Fin 24)) :
    coordPerm σ.symm (coordPerm σ x) = x := by
  rw [← coordPerm_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Permuting the coordinates by `σ.symm` and then by `σ` returns the original vector. -/
@[simp]
theorem coordPerm_coordPerm_symm (σ : Equiv.Perm (Fin 24)) (x : EuclideanSpace ℝ (Fin 24)) :
    coordPerm σ (coordPerm σ.symm x) = x := by
  rw [← coordPerm_symm, LinearIsometryEquiv.apply_symm_apply]

example (σ : Equiv.Perm (Fin 24)) (x : EuclideanSpace ℝ (Fin 24)) :
    (coordPerm σ).symm (coordPerm σ x) = x ∧ coordPerm σ ((coordPerm σ).symm x) = x := by
  simp

/-- The `i`-th published basis vector of the Leech lattice: the `i`-th row of
`basisCoordinateMatrix`, divided by `√8`, in Conway–Sloane's coordinates. -/
noncomputable def basisVector (i : Fin 24) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 fun j => (basisCoordinateMatrix i j : ℝ) / Real.sqrt 8

/-- The `j`-th coordinate of `basisVector i` is `basisCoordinateMatrix i j / √8`. -/
@[simp]
theorem basisVector_apply (i j : Fin 24) :
    basisVector i j = (basisCoordinateMatrix i j : ℝ) / Real.sqrt 8 :=
  (rfl)

example : basisVector 23 0 = -3 / Real.sqrt 8 := by
  simp

/-- The coordinate permutation carrying TauCeti's Golay coordinates to Conway–Sloane's: the
TauCeti coordinate `l` becomes the Conway–Sloane coordinate `basisCoordPerm l`.  It maps
`TauCeti.BinaryGolay.code` onto the binary Golay code read off from `basisCoordinateMatrix`. -/
def basisCoordPerm : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 2, 3, 4, 8, 15, 16, 9, 17, 18, 23, 10, 21, 14, 12, 19, 5, 20, 11, 13, 7, 22, 6]
  invFun := ![0, 1, 2, 3, 4, 17, 23, 21, 5, 8, 12, 19, 15, 20, 14, 6, 7, 9, 10, 16, 18, 13, 22, 11]
  left_inv := by decide
  right_inv := by decide

/-- Evaluation of `basisCoordPerm` as a lookup in its table.  As a simp lemma, it lets `simp`
evaluate `basisCoordPerm` at any numeral. -/
@[simp]
theorem basisCoordPerm_apply (l : Fin 24) :
    basisCoordPerm l =
      ![0, 1, 2, 3, 4, 8, 15, 16, 9, 17, 18, 23, 10, 21, 14, 12, 19, 5, 20, 11, 13, 7, 22, 6] l :=
  (rfl)

example : basisCoordPerm 5 = 8 := by
  simp

/-- Evaluation of the inverse of `basisCoordPerm` as a lookup in its table.  As a simp lemma, it
lets `simp` evaluate `basisCoordPerm.symm` at any numeral. -/
@[simp]
theorem basisCoordPerm_symm_apply (j : Fin 24) :
    basisCoordPerm.symm j =
      ![0, 1, 2, 3, 4, 17, 23, 21, 5, 8, 12, 19, 15, 20, 14, 6, 7, 9, 10, 16, 18, 13, 22, 11] j :=
  (rfl)

example : basisCoordPerm.symm 8 = 5 := by
  simp

/-! ### The permuted rows lie in the Leech lattice -/

/-- Every row of `basisCoordinateMatrix`, read in TauCeti's coordinates, satisfies the Leech
residue-class condition for TauCeti's Golay code. -/
private theorem isLeechIntegralCoordinate_row (i : Fin 24) :
    IsLeechIntegralCoordinate TauCeti.BinaryGolay.code
      (fun l => basisCoordinateMatrix i (basisCoordPerm l)) := by
  rw [isLeechIntegralCoordinate_iff]
  -- `residueWord`, `block` and `basisCoordinateMatrix` are opaque outside their modules, so the
  -- kernel cannot evaluate them; replace each by its explicit entrywise formula before `decide`.
  simp only [TauCeti.BinaryGolay.mem_code_iff_append, funext (residueWord_apply _ _),
    funext₂ TauCeti.BinaryGolay.block_apply, basisCoordinateMatrix_apply]
  revert i
  decide +kernel

/-- The inverse coordinate permutation carries `basisVector i` to the embedded halved row
`a / 2` of TauCeti's coordinates, where `a l = basisCoordinateMatrix i (basisCoordPerm l)`. -/
theorem coordPerm_symm_basisVector (i : Fin 24) :
    (coordPerm basisCoordPerm).symm (basisVector i) =
      embedding (fun l => (basisCoordinateMatrix i (basisCoordPerm l) : ℚ) / 2) := by
  rw [embedding_div_two]
  ext l
  simp

-- `coordPerm_symm_basisVector_mem_lattice` has `high` priority so that `simp` closes the
-- membership of a permuted basis vector before the general `mem_lattice_iff` unfolds it.  It is
-- stated with `coordPerm basisCoordPerm.symm`, the simp-normal form of
-- `(coordPerm basisCoordPerm).symm` under `coordPerm_symm`, so it applies to both spellings.

/-- Each published basis vector, moved to TauCeti's coordinates, lies in the Euclidean Leech
lattice. -/
@[simp high]
theorem coordPerm_symm_basisVector_mem_lattice (i : Fin 24) :
    coordPerm basisCoordPerm.symm (basisVector i) ∈ lattice := by
  rw [← coordPerm_symm, coordPerm_symm_basisVector, mem_lattice_iff]
  exact ⟨_, (intCast_div_two_mem_leechLattice_carrier_iff _).mpr
    (isLeechIntegralCoordinate_row i), rfl⟩

example (i : Fin 24) : coordPerm basisCoordPerm.symm (basisVector i) ∈ lattice := by
  simp

example (i : Fin 24) : (coordPerm basisCoordPerm).symm (basisVector i) ∈ lattice := by
  simp

/-! ### The inverse Gram certificate -/

/-- The integer matrix `8 (M Mᵀ)⁻¹`, where `M = basisCoordinateMatrix`: the inverse of the Gram
matrix `M Mᵀ / 8` of the basis vectors, which is integral because that Gram matrix is
unimodular. -/
private def gramCertificate : Matrix (Fin 24) (Fin 24) ℤ :=
![
  ![72, -20, -26, -20, -20, -12, -6, 3, -14, -9, -12, 12, -5, 6, 9, -9, -5, 3, 9, -6, 19, -9, -12, 11],
  ![-20, 8, 8, 6, 4, 4, 2, -3, 2, 3, 3, -5, 0, -2, -1, 4, 0, 0, -1, 2, -5, 3, 3, -4],
  ![-26, 8, 12, 8, 5, 4, 2, -2, 3, 4, 5, -7, 0, -1, -3, 5, 0, -1, -2, 4, -7, 4, 5, -6],
  ![-20, 6, 8, 8, 4, 4, 2, -3, 2, 2, 4, -5, 0, 0, -2, 3, 0, 1, -3, 3, -5, 2, 4, -4],
  ![-20, 4, 5, 4, 10, 3, 2, 1, 7, 1, 2, 1, 4, -3, -4, 0, 4, -2, -4, -1, -6, 2, 3, 0],
  ![-12, 4, 4, 4, 3, 4, 2, -3, 1, 1, 2, -2, 0, -1, -1, 2, 0, 1, -2, 1, -2, 1, 2, -2],
  ![-6, 2, 2, 2, 2, 2, 4, -4, 0, -1, 1, 0, 0, 1, -2, 1, 0, 2, -1, -1, 0, -1, 1, 0],
  ![3, -3, -2, -3, 1, -3, -4, 8, 3, 1, -1, 2, 2, -2, 0, -2, 2, -4, 0, 0, -2, 2, 0, 0],
  ![-14, 2, 3, 2, 7, 1, 0, 3, 8, 2, 2, 0, 4, -3, -3, -1, 4, -3, -3, -1, -4, 1, 1, 2],
  ![-9, 3, 4, 2, 1, 1, -1, 1, 2, 4, 2, -4, 0, -2, 0, 2, 0, -2, 0, 2, -2, 2, 1, -2],
  ![-12, 3, 5, 4, 2, 2, 1, -1, 2, 2, 4, -4, 0, 0, -2, 2, 0, 0, -2, 2, -2, 1, 2, -2],
  ![12, -5, -7, -5, 1, -2, 0, 2, 0, -4, -4, 8, 2, 0, 0, -4, 2, 0, 0, -4, 2, -2, -2, 4],
  ![-5, 0, 0, 0, 4, 0, 0, 2, 4, 0, 0, 2, 4, -2, -2, -2, 2, -1, -1, -1, -2, 0, 0, 2],
  ![6, -2, -1, 0, -3, -1, 1, -2, -3, -2, 0, 0, -2, 4, 0, 0, -1, 2, 0, 0, 2, -2, 0, 0],
  ![9, -1, -3, -2, -4, -1, -2, 0, -3, 0, -2, 0, -2, 0, 4, 0, -1, 0, 2, 0, 2, 0, -2, 0],
  ![-9, 4, 5, 3, 0, 2, 1, -2, -1, 2, 2, -4, -2, 0, 0, 4, -1, 0, 0, 2, -2, 2, 2, -4],
  ![-5, 0, 0, 0, 4, 0, 0, 2, 4, 0, 0, 2, 2, -1, -1, -1, 4, -2, -2, -2, -2, 0, 0, 2],
  ![3, 0, -1, 1, -2, 1, 2, -4, -3, -2, 0, 0, -1, 2, 0, 0, -2, 4, 0, 0, 2, -2, 0, 0],
  ![9, -1, -2, -3, -4, -2, -1, 0, -3, 0, -2, 0, -1, 0, 2, 0, -2, 0, 4, 0, 2, 0, -2, 0],
  ![-6, 2, 4, 3, -1, 1, -1, 0, -1, 2, 2, -4, -1, 0, 0, 2, -2, 0, 0, 4, -2, 2, 2, -4],
  ![19, -5, -7, -5, -6, -2, 0, -2, -4, -2, -2, 2, -2, 2, 2, -2, -2, 2, 2, -2, 8, -4, -4, 4],
  ![-9, 3, 4, 2, 2, 1, -1, 2, 1, 2, 1, -2, 0, -2, 0, 2, 0, -2, 0, 2, -4, 4, 2, -4],
  ![-12, 3, 5, 4, 3, 2, 1, 0, 1, 1, 2, -2, 0, 0, -2, 2, 0, 0, -2, 2, -4, 2, 4, -4],
  ![11, -4, -6, -4, 0, -2, 0, 0, 2, -2, -2, 4, 2, 0, 0, -4, 2, 0, 0, -4, 4, -4, -4, 8]]

/-- The certificate identity `Mᵀ N M = 8` for `M = basisCoordinateMatrix` and
`N = gramCertificate`. -/
private theorem transpose_mul_gramCertificate_mul :
    basisCoordinateMatrix.transpose * gramCertificate * basisCoordinateMatrix = 8 := by
  -- Checked by evaluation.  `basisCoordinateMatrix` is opaque outside its module; replace it by
  -- its explicit rows so that the kernel can evaluate the product.
  rw [funext₂ basisCoordinateMatrix_apply]
  decide +kernel

/-- Expansion of an arbitrary vector of `ℝ^24` in the basis vectors, with coefficients given by
its inner products with the basis vectors and the certificate `gramCertificate`. -/
private theorem sum_inner_basisVector (z : EuclideanSpace ℝ (Fin 24)) :
    ∑ i, (∑ j, ⟪z, basisVector j⟫_ℝ * (gramCertificate j i : ℝ)) • basisVector i = z := by
  -- `B = M / √8` has the basis vectors as rows, and `N` is the certificate over `ℝ`.
  set B : Matrix (Fin 24) (Fin 24) ℝ := (Real.sqrt 8)⁻¹ • basisCoordinateMatrix.map (↑) with hB
  set N : Matrix (Fin 24) (Fin 24) ℝ := gramCertificate.map (↑) with hN
  -- The certificate `Mᵀ N M = 8`, normalized to `Bᵀ N B = 1`.
  have hBN : Bᵀ * N * B = 1 := by
    have h := congrArg (Int.castRingHom ℝ).mapMatrix transpose_mul_gramCertificate_mul
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map, map_ofNat,
      Int.coe_castRingHom, ← hN] at h
    -- Pull the scalars `(√8)⁻¹` out of `Bᵀ * N * B`, then apply the certificate.
    simp only [hB, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h]
    -- It remains to normalize the scalar: `(√8)⁻¹ * (√8)⁻¹ * 8 = 1`.
    have h8 : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ * 8 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i j
    simp [Matrix.ofNat_apply, Matrix.one_apply, h8]
  have hrow (i : Fin 24) : (basisVector i).ofLp = B i := by
    ext j
    simp [hB, div_eq_inv_mul, -basisCoordinateMatrix_apply]
  have hinner (j : Fin 24) : ⟪z, basisVector j⟫_ℝ = (B *ᵥ z.ofLp) j := by
    simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, ← hrow, mul_comm]
  apply WithLp.ofLp_injective
  calc (∑ i, (∑ j, ⟪z, basisVector j⟫_ℝ * (gramCertificate j i : ℝ)) • basisVector i).ofLp
      = (B *ᵥ z.ofLp) ᵥ* N ᵥ* B := by
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, hrow, hinner, Matrix.vecMul_eq_sum]
        rfl
    _ = z.ofLp ᵥ* (Bᵀ * N * B) := by
        rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
          Matrix.mul_assoc]
    _ = z.ofLp := by rw [hBN, Matrix.vecMul_one]

/-! ### The span of the basis vectors -/

/- Both inclusions rest on finite certificates checked by kernel evaluation.

* Each permuted row `(coordPerm basisCoordPerm).symm bᵢ` is `a / √8` for an integer vector `a`
  satisfying the residue-class condition `IsLeechIntegralCoordinate TauCeti.BinaryGolay.code a`
  (`isLeechIntegralCoordinate_row`), so it lies in the lattice; hence the span of the `bᵢ` is
  contained in the permuted lattice.
* Conversely, the Gram matrix `M Mᵀ / 8` of the `bᵢ` has the integral inverse
  `N = 8 (M Mᵀ)⁻¹ = gramCertificate`, and `Mᵀ N M = 8`.  This gives the expansion
  `z = ∑ᵢ (∑ⱼ ⟪z, bⱼ⟫ Nⱼᵢ) bᵢ` for every `z ∈ ℝ^24` (`sum_inner_basisVector`).  If `z` is a
  permuted lattice vector, every `⟪z, bⱼ⟫` is the Leech form of two lattice vectors and hence an
  integer, so the coefficients are integers. -/

/-- A vector `x` of `ℝ^24` lies in the Euclidean Leech lattice if and only if its permuted copy
`coordPerm basisCoordPerm x` is an integer combination of the published basis vectors. -/
theorem mem_lattice_iff_coordPerm_mem_span (x : EuclideanSpace ℝ (Fin 24)) :
    x ∈ lattice ↔
      coordPerm basisCoordPerm x ∈ Submodule.span ℤ (Set.range basisVector) := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (mem_lattice_iff x).mp hx
    -- The inner products with the basis vectors are values of the integral Leech form.
    have hρ (j : Fin 24) :
        (fun l => (basisCoordinateMatrix j (basisCoordPerm l) : ℚ) / 2) ∈
          TauCeti.leechLattice.carrier :=
      (intCast_div_two_mem_leechLattice_carrier_iff _).mpr (isLeechIntegralCoordinate_row j)
    have hq (j : Fin 24) :
        ⟪coordPerm basisCoordPerm (embedding y), basisVector j⟫_ℝ =
          (TauCeti.leechLattice.integralForm ⟨y, hy⟩ ⟨_, hρ j⟩ : ℤ) := by
      rw [LinearIsometryEquiv.inner_map_eq_flip, coordPerm_symm_basisVector, inner_embedding,
        ← Rat.cast_intCast, TauCeti.IntegralLattice.integralForm_cast]
    rw [← sum_inner_basisVector (coordPerm basisCoordPerm (embedding y))]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hcoef : ∑ j, ⟪coordPerm basisCoordPerm (embedding y), basisVector j⟫_ℝ *
        (gramCertificate j i : ℝ) = ((∑ j, TauCeti.leechLattice.integralForm ⟨y, hy⟩ ⟨_, hρ j⟩ *
          gramCertificate j i : ℤ) : ℝ) := by
      push_cast
      simp only [hq]
    rw [hcoef, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx
    -- Every vector of the span is carried into the lattice by the inverse permutation.
    have key := (Submodule.image_span_subset
      ((coordPerm basisCoordPerm.symm).toLinearEquiv.toLinearMap.restrictScalars ℤ)
      (Set.range basisVector) lattice).2
        (Set.forall_mem_range.2 coordPerm_symm_basisVector_mem_lattice)
    simpa using key ⟨_, hx, rfl⟩

/-- After a coordinate permutation, the published rows span exactly the Euclidean Leech
lattice. -/
theorem exists_coordPerm_span_basisVectors :
    ∃ σ : Equiv.Perm (Fin 24), ∀ x : EuclideanSpace ℝ (Fin 24),
      x ∈ lattice ↔ coordPerm σ x ∈ Submodule.span ℤ (Set.range basisVector) :=
  ⟨basisCoordPerm, mem_lattice_iff_coordPerm_mem_span⟩

end SphereCeti.Leech
