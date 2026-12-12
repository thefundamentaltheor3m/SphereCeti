/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Phases at dual frequencies

For a subgroup `L` of a real inner product space and a frequency `y` in its dual lattice, the
phase `exp (2πi ⟪y, s⟫)` depends only on the class of `s` modulo `L`: two points that differ by a
vector of `L` have the same phase.  The phase therefore descends to a function `orbitPhase L y`
on the quotient `E ⧸ L`, which takes the value `1` at the zero class, is multiplicative in the
class, and has norm `1` on every class.  At the zero frequency it is `1` on every class.

## Main definitions

* `ZLattice.orbitPhase L y`: the phase `exp (2πi ⟪y, ·⟫)` on `E ⧸ L` at a dual frequency `y`.

## Main statements

* `ZLattice.phase_eq_of_sub_mem_lattice`: at a dual frequency, two points that differ by a lattice
  vector have the same phase.
* `ZLattice.orbitPhase_mk`: the phase of the class of `s` is `exp (2πi ⟪y, s⟫)`.
* `ZLattice.orbitPhase_zero`, `ZLattice.orbitPhase_add`: the phase of the zero class is `1`, and
  the phase of a sum of classes is the product of their phases.
* `ZLattice.orbitPhase_zero_left`: at the zero frequency, the phase of every class is `1`.
* `ZLattice.norm_orbitPhase`: at a dual frequency, the phase of every class has norm `1`.
-/

public section

open Complex
open scoped Real RealInnerProductSpace

namespace ZLattice

/-- At a frequency `y` in the dual of `L`, two points that differ by a vector of `L` have the same
phase `exp (2πi ⟪y, ·⟫)`. -/
theorem phase_eq_of_sub_mem_lattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {y : E} (hy : y ∈ ZLattice.dual L) {s t : E} (hst : s - t ∈ L) :
    cexp (2 * π * I * ⟪y, s⟫) = cexp (2 * π * I * ⟪y, t⟫) := by
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hy (s - t) hst
  -- The two inner products differ by the integer `m`, so the exponents differ by `2πi m`.
  have hexp : 2 * π * I * ⟪y, s⟫ = m * (2 * π * I) + 2 * π * I * ⟪y, t⟫ := by
    rw [inner_sub_right] at hm
    rw [show ⟪y, s⟫ = m + ⟪y, t⟫ by linarith]
    push_cast
    ring
  rw [hexp, exp_add, exp_int_mul_two_pi_mul_I, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The phase `exp (2πi ⟪y, s⟫)` at a frequency `y` of the dual lattice of `L`, as a function of
the class of `s` in `E ⧸ L`. -/
noncomputable def orbitPhase (L : Submodule ℤ E) (y : ZLattice.dual L) :
    E ⧸ L.toAddSubgroup → ℂ :=
  fun c ↦ Quotient.liftOn' c (fun s ↦ cexp (2 * π * I * ⟪(y : E), s⟫)) fun a b h ↦ by
    -- Two representatives of one class differ by a vector of `L`.
    rw [QuotientAddGroup.leftRel_apply] at h
    refine (phase_eq_of_sub_mem_lattice y.2 (s := b) (t := a) ?_).symm
    simpa [sub_eq_neg_add] using h

/-- The phase of the class of `s` in `E ⧸ L` at a dual frequency `y` is `exp (2πi ⟪y, s⟫)`. -/
@[simp]
theorem orbitPhase_mk (L : Submodule ℤ E) (y : ZLattice.dual L) (s : E) :
    orbitPhase L y (s : E ⧸ L.toAddSubgroup) = cexp (2 * π * I * ⟪(y : E), s⟫) :=
  (rfl)

/-- Check that `simp` evaluates the phase of a class at its representative. -/
example (L : Submodule ℤ E) (y : ZLattice.dual L) (s : E) (c : ℂ) :
    c * orbitPhase L y (QuotientAddGroup.mk s) = c * cexp (2 * π * I * ⟪(y : E), s⟫) := by
  simp

/-- The phase of the zero class of `E ⧸ L` at a dual frequency is `1`. -/
@[simp]
theorem orbitPhase_zero (L : Submodule ℤ E) (y : ZLattice.dual L) :
    orbitPhase L y 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, orbitPhase_mk]
  simp

/-- Check that `simp` evaluates the phase of the zero class. -/
example (L : Submodule ℤ E) (y : ZLattice.dual L) (c : ℂ) : c * orbitPhase L y 0 = c := by
  simp

/-- At a dual frequency, the phase of a sum of classes of `E ⧸ L` is the product of their
phases. -/
@[simp]
theorem orbitPhase_add (L : Submodule ℤ E) (y : ZLattice.dual L) (a b : E ⧸ L.toAddSubgroup) :
    orbitPhase L y (a + b) = orbitPhase L y a * orbitPhase L y b := by
  induction a using QuotientAddGroup.induction_on with | H s => ?_
  induction b using QuotientAddGroup.induction_on with | H t => ?_
  rw [← QuotientAddGroup.mk_add, orbitPhase_mk]
  simp [inner_add_right, mul_add, exp_add]

/-- Check that `simp` splits the phase of a sum of classes. -/
example (L : Submodule ℤ E) (y : ZLattice.dual L) (a b : E ⧸ L.toAddSubgroup) (c : ℂ) :
    c * orbitPhase L y (a + b) = c * (orbitPhase L y a * orbitPhase L y b) := by
  simp

/-- At the zero frequency, the phase of every class of `E ⧸ L` is `1`. -/
@[simp]
theorem orbitPhase_zero_left (L : Submodule ℤ E) (c : E ⧸ L.toAddSubgroup) :
    orbitPhase L 0 c = 1 := by
  induction c using QuotientAddGroup.induction_on with | H s => ?_
  simp

/-- Check that `simp` evaluates the phase of a class at the zero frequency. -/
example (L : Submodule ℤ E) (c : E ⧸ L.toAddSubgroup) (z : ℂ) : z * orbitPhase L 0 c = z := by
  simp

/-- At a dual frequency, the phase of every class of `E ⧸ L` has norm `1`. -/
@[simp]
theorem norm_orbitPhase (L : Submodule ℤ E) (y : ZLattice.dual L) (c : E ⧸ L.toAddSubgroup) :
    ‖orbitPhase L y c‖ = 1 := by
  induction c using QuotientAddGroup.induction_on with | H s => ?_
  -- The exponent `2πi ⟪y, s⟫` is purely imaginary.
  rw [orbitPhase_mk, show 2 * π * I * ⟪(y : E), s⟫ = ((2 * π * ⟪(y : E), s⟫ : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- Check that `simp` evaluates the norm of the phase of a class. -/
example (L : Submodule ℤ E) (y : ZLattice.dual L) (c : E ⧸ L.toAddSubgroup) (z : ℝ) :
    z * ‖orbitPhase L y c‖ = z := by
  simp

end ZLattice
