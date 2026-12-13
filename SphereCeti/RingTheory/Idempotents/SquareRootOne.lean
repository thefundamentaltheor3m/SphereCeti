/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The pair `½ (1 ± ω)` on the eigenvectors of `ω`

Let `A` be an algebra over a commutative ring `R` in which `2` is invertible, let `ω : A`, and let
`M` be an `A`-module. On the `1`- and `-1`-eigenvectors of `ω`, TauCeti's
`TauCeti.halfOneAdd R ω = ½ (1 + ω)` and its companion `TauCeti.halfOneAdd R (-ω) = ½ (1 - ω)`
act as the two eigenspace projections: `½ (1 + ω)` fixes the `1`-eigenvectors and kills the
`-1`-eigenvectors, and `½ (1 - ω)` does the reverse. Hence a splitting `m = g + h` into a
`1`-eigenvector `g` and a `-1`-eigenvector `h` is the splitting
`m = ½ (1 + ω) m + ½ (1 - ω) m` of `TauCeti.halfOneAdd_smul_add_halfOneAdd_neg_smul`.

TauCeti's eigenvector laws `TauCeti.mul_halfOneAdd` and `TauCeti.mul_halfOneAdd_neg` assume
`ω * ω = 1` in `A`. The statements here are about one vector at a time and assume nothing of `ω`,
so they also apply to an operator that squares to the identity only on part of its module, such as
the Fourier transform on even Schwartz functions. An endomorphism `T : Module.End R N`, or a
continuous linear map from a module to itself, acts on that module by `T • x = T x`, so the
statements apply to function application once `ω := T` is named.

## Main statements

* `TauCeti.halfOneAdd_smul_of_smul_eq_self`, `TauCeti.halfOneAdd_neg_smul_of_smul_eq_self`:
  `½ (1 + ω)` fixes and `½ (1 - ω)` kills a `1`-eigenvector of `ω`.
* `TauCeti.halfOneAdd_smul_of_smul_eq_neg`, `TauCeti.halfOneAdd_neg_smul_of_smul_eq_neg`:
  `½ (1 + ω)` kills and `½ (1 - ω)` fixes a `-1`-eigenvector of `ω`.
* `TauCeti.eq_halfOneAdd_smul_and_eq_halfOneAdd_neg_smul`: a splitting into a `1`- and a
  `-1`-eigenvector of `ω` is the splitting by the pair.
-/

public section

namespace TauCeti

variable (R : Type*) {A M : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
  [AddCommGroup M] [Module A M] {ω : A} {m : M}

/-- `½ (1 + ω)` kills a `-1`-eigenvector of `ω`. -/
@[simp]
theorem halfOneAdd_smul_of_smul_eq_neg (hm : ω • m = -m) : halfOneAdd R ω • m = 0 := by
  simp [halfOneAdd_def, Algebra.smul_def, mul_smul, add_smul, hm]

/-- `½ (1 - ω)` kills a `1`-eigenvector of `ω`. -/
theorem halfOneAdd_neg_smul_of_smul_eq_self (hm : ω • m = m) : halfOneAdd R (-ω) • m = 0 := by
  simp [halfOneAdd_def, Algebra.smul_def, mul_smul, add_smul, hm]

/-- `½ (1 + ω)` fixes a `1`-eigenvector of `ω`: the companion `½ (1 - ω)` kills it, and the two
add up to the identity. -/
@[simp]
theorem halfOneAdd_smul_of_smul_eq_self (hm : ω • m = m) : halfOneAdd R ω • m = m := by
  simpa [halfOneAdd_neg_smul_of_smul_eq_self R hm] using
    halfOneAdd_smul_add_halfOneAdd_neg_smul R ω m

/-- `½ (1 - ω)` fixes a `-1`-eigenvector of `ω`: the companion `½ (1 + ω)` kills it, and the two
add up to the identity. -/
theorem halfOneAdd_neg_smul_of_smul_eq_neg (hm : ω • m = -m) : halfOneAdd R (-ω) • m = m := by
  simpa [halfOneAdd_smul_of_smul_eq_neg R hm] using halfOneAdd_smul_add_halfOneAdd_neg_smul R ω m

/-- **The splitting into eigenvectors is unique**: if `m = g + h` with `ω • g = g` and
`ω • h = -h`, then `g = ½ (1 + ω) m` and `h = ½ (1 - ω) m`. -/
theorem eq_halfOneAdd_smul_and_eq_halfOneAdd_neg_smul {g h : M} (hsum : g + h = m)
    (hg : ω • g = g) (hh : ω • h = -h) :
    g = halfOneAdd R ω • m ∧ h = halfOneAdd R (-ω) • m := by
  subst hsum
  simp [hg, hh]

/-! ## Behavior checks -/

/-- `simp` applies the eigenvector laws, discharging the eigenvector hypothesis from the context.
Only the laws for `½ (1 + ω)` are simp lemmas: on `½ (1 - ω)` they fire with `-ω` in place of `ω`,
reducing the hypothesis to the given one by `neg_smul`. -/
example (hm : ω • m = m) : halfOneAdd R ω • m = m ∧ halfOneAdd R (-ω) • m = 0 := by
  simp [hm]

/-- The laws for a `-1`-eigenvector, by `simp`. -/
example (hm : ω • m = -m) : halfOneAdd R ω • m = 0 ∧ halfOneAdd R (-ω) • m = m := by
  simp [hm]

/-- For an endomorphism `T`, the statements apply to function application once `ω := T` is
named, since `T • x` unfolds to `T x`. -/
example {N : Type*} [AddCommGroup N] [Module R N] (T : Module.End R N) {x y : N} (hx : T x = x)
    (hy : T y = -y) : halfOneAdd R T x = x ∧ halfOneAdd R T y = 0 :=
  ⟨halfOneAdd_smul_of_smul_eq_self (ω := T) R hx, halfOneAdd_smul_of_smul_eq_neg (ω := T) R hy⟩

end TauCeti
