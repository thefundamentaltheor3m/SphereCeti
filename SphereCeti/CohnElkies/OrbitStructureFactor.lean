/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.CohnElkies.StructureFactor

/-!
# Structure factors on the quotient by a lattice

Let `L` be a subgroup of a real inner product space `E`, such as the period lattice of a periodic
sphere packing, and let `y` be a frequency in the dual lattice `L^∨`.  The phase
`exp (2πi ⟪y, s⟫)` depends only on the class of `s` in `E ⧸ L`, so it descends to a function
`ZLattice.orbitPhase L y` on the quotient.  For a finite set `Q` of classes, such as the orbits of the
centers of a periodic packing under its period lattice, the orbit structure factor at `y` is the
squared norm `‖∑ c ∈ Q, orbitPhase L y c‖²`.  It is defined without choosing representatives.

If a finite family of points `p : ι → E` contains exactly one representative of each class in
`Q`, then its structure factor `S_p(y)` at the dual frequency `y` equals the orbit structure factor
of `Q`.  The structure factor at a dual frequency therefore does not depend on which
representatives of the classes are chosen, and the dual side of Poisson summation over finitely
many lattice translates,
`SphereCeti.CohnElkies.tsum_sum_sum_eq_tsum_dual_fourier_mul_structureFactor`, depends only on the
classes of the points.

## Main definitions

* `SphereCeti.CohnElkies.orbitStructureFactor L y Q`: the squared norm of the sum of the phases
  of the classes in `Q`.

## Main statements

* `SphereCeti.CohnElkies.orbitStructureFactor_eq_zero_iff`: the orbit structure factor vanishes
  exactly when the sum of the phases of the classes does.
* `SphereCeti.CohnElkies.orbitStructureFactor_zero`: at the zero frequency, the orbit structure
  factor of `Q` is the square of the number of classes in `Q`.
* `SphereCeti.CohnElkies.orbitStructureFactor_empty`,
  `SphereCeti.CohnElkies.orbitStructureFactor_singleton`: at a dual frequency, the orbit structure
  factor of the empty set is `0` and that of a single class is `1`.
* `SphereCeti.CohnElkies.structureAmplitude_eq_sum_orbitPhase`: at a dual frequency, the
  structure amplitude of a family is the sum of the phases of the classes of its points.
* `SphereCeti.CohnElkies.structureFactor_eq_orbitStructureFactor`: the structure factor of a
  family with one representative in each class of `Q` is the orbit structure factor of `Q`.

## References

* H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157
  (2003), 689–714, proof of Theorem 3.2.
-/

public section

open Complex
open scoped Real RealInnerProductSpace

namespace SphereCeti.CohnElkies

open ZLattice (orbitPhase)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orbit structure factor of a finite set `Q` of classes in `E ⧸ L` at a dual frequency `y`:
the squared norm of the sum of the phases of the classes in `Q`. -/
noncomputable def orbitStructureFactor (L : Submodule ℤ E) (y : ZLattice.dual L)
    (Q : Finset (E ⧸ L.toAddSubgroup)) : ℝ :=
  ‖∑ c ∈ Q, orbitPhase L y c‖ ^ 2

/-- The orbit structure factor is the squared norm of the sum of the phases of the classes. -/
theorem orbitStructureFactor_def (L : Submodule ℤ E) (y : ZLattice.dual L)
    (Q : Finset (E ⧸ L.toAddSubgroup)) :
    orbitStructureFactor L y Q = ‖∑ c ∈ Q, orbitPhase L y c‖ ^ 2 :=
  (rfl)

/-- The orbit structure factor is nonnegative. -/
theorem orbitStructureFactor_nonneg (L : Submodule ℤ E) (y : ZLattice.dual L)
    (Q : Finset (E ⧸ L.toAddSubgroup)) : 0 ≤ orbitStructureFactor L y Q :=
  sq_nonneg _

/-- The orbit structure factor vanishes exactly when the sum of the phases of the classes does. -/
theorem orbitStructureFactor_eq_zero_iff (L : Submodule ℤ E) (y : ZLattice.dual L)
    (Q : Finset (E ⧸ L.toAddSubgroup)) :
    orbitStructureFactor L y Q = 0 ↔ ∑ c ∈ Q, orbitPhase L y c = 0 := by
  rw [orbitStructureFactor_def, sq_eq_zero_iff, norm_eq_zero]

/-- At the zero frequency the orbit structure factor is the square of the number of classes. -/
@[simp]
theorem orbitStructureFactor_zero (L : Submodule ℤ E) (Q : Finset (E ⧸ L.toAddSubgroup)) :
    orbitStructureFactor L 0 Q = (Q.card : ℝ) ^ 2 := by
  simp [orbitStructureFactor_def]

/-- Check that `simp` evaluates the orbit structure factor at the zero frequency. -/
example (L : Submodule ℤ E) (Q : Finset (E ⧸ L.toAddSubgroup)) (c : ℝ) :
    c * orbitStructureFactor L 0 Q = c * (Q.card : ℝ) ^ 2 := by
  simp

/-- The orbit structure factor of the empty set of classes is `0`. -/
@[simp]
theorem orbitStructureFactor_empty (L : Submodule ℤ E) (y : ZLattice.dual L) :
    orbitStructureFactor L y ∅ = 0 := by
  simp [orbitStructureFactor_def]

/-- Check that `simp` evaluates the orbit structure factor of the empty set. -/
example (L : Submodule ℤ E) (y : ZLattice.dual L) (z : ℝ) :
    z + orbitStructureFactor L y ∅ = z := by
  simp

/-- At a dual frequency, the orbit structure factor of a single class is `1`, since its phase has
norm `1`. -/
@[simp]
theorem orbitStructureFactor_singleton (L : Submodule ℤ E) (y : ZLattice.dual L)
    (c : E ⧸ L.toAddSubgroup) : orbitStructureFactor L y {c} = 1 := by
  simp [orbitStructureFactor_def]

/-- Check that `simp` evaluates the orbit structure factor of a single class. -/
example (L : Submodule ℤ E) (y : ZLattice.dual L) (c : E ⧸ L.toAddSubgroup) (z : ℝ) :
    z * orbitStructureFactor L y {c} = z := by
  simp

/-- At a dual frequency `y`, the structure amplitude of a family `p` is the sum of the phases of
the classes of its points. -/
theorem structureAmplitude_eq_sum_orbitPhase {ι : Type*} [Fintype ι] (L : Submodule ℤ E)
    (y : ZLattice.dual L) (p : ι → E) :
    structureAmplitude p (y : E) = ∑ q, orbitPhase L y (p q : E ⧸ L.toAddSubgroup) := by
  simp [structureAmplitude_def]

/-- **The structure factor depends only on the classes of the points.**  Let `p : ι → E` be a
finite family of points, pairwise incongruent modulo `L`, whose classes in `E ⧸ L` are exactly
the elements of the finite set `Q`.  At every dual frequency `y`, the structure factor of `p` is
the orbit structure factor of `Q`. -/
theorem structureFactor_eq_orbitStructureFactor {ι : Type*} [Fintype ι] (L : Submodule ℤ E)
    {p : ι → E} (hp : ∀ q q', p q - p q' ∈ L → q = q') {Q : Finset (E ⧸ L.toAddSubgroup)}
    (hQ : ∀ c, c ∈ Q ↔ ∃ q, (p q : E ⧸ L.toAddSubgroup) = c) (y : ZLattice.dual L) :
    structureFactor p (y : E) = orbitStructureFactor L y Q := by
  rw [structureFactor_def, orbitStructureFactor_def, structureAmplitude_eq_sum_orbitPhase L y p]
  congr 2
  -- Incongruent points have distinct classes, so `q ↦ [p q]` is a bijection from `ι` onto `Q`.
  refine Finset.sum_nbij (fun q ↦ (p q : E ⧸ L.toAddSubgroup)) (fun q _ ↦ (hQ _).mpr ⟨q, rfl⟩)
    (fun q _ q' _ h ↦ hp q q' ?_) (fun c hc ↦ ?_) fun _ _ ↦ rfl
  · rwa [QuotientAddGroup.eq_iff_sub_mem] at h
  · obtain ⟨q, rfl⟩ := (hQ c).mp hc
    exact ⟨q, Finset.mem_coe.mpr (Finset.mem_univ q), rfl⟩

end SphereCeti.CohnElkies
