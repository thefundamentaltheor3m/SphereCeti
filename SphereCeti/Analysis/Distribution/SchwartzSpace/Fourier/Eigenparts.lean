/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Analysis.Distribution.SchwartzSpace.Fourier.Basic
public import SphereCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The positive and negative Fourier eigenparts of radial Schwartz functions

The positive and negative Fourier eigenparts of a Schwartz function `f` are `(f + 𝓕 f) / 2` and
`(f - 𝓕 f) / 2`. They are the images of `f` under the continuous linear maps
`TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E))` and `TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E))`,
the elements `½ (1 + ω)` and `½ (1 - ω)` of the algebra of continuous linear maps, for `ω` the
Fourier transform. The two parts reconstruct every Schwartz function by
`TauCeti.halfOneAdd_smul_add_halfOneAdd_neg_smul`.

The Fourier transform squares to the identity only on even Schwartz functions, so TauCeti's
idempotent and eigenvector laws for a square root of one do not apply to the whole Schwartz space.
This file proves them for even inputs: there the two maps are complementary projections onto the
Fourier eigenspaces with eigenvalues `+1` and `-1`. They also preserve radiality, and give the
unique such decomposition of a radial Schwartz function. The action on Fourier eigenfunctions and
the uniqueness of the decomposition hold for any element of any algebra acting on a module, and
are specializations of `TauCeti.halfOneAdd_smul_of_smul_eq_self`, its three companions, and
`TauCeti.eq_halfOneAdd_smul_and_eq_halfOneAdd_neg_smul`.

## Main statements

* `SchwartzMap.fourier_halfOneAdd_fourierCLM`, `SchwartzMap.fourier_halfOneAdd_neg_fourierCLM`:
  the Fourier eigenfunction identities for an even input.
* `SchwartzMap.isRadial_halfOneAdd_fourierCLM`, `SchwartzMap.isRadial_halfOneAdd_neg_fourierCLM`:
  both parts of a radial function are radial.
* `SchwartzMap.halfOneAdd_fourierCLM_idempotent`,
  `SchwartzMap.halfOneAdd_neg_fourierCLM_idempotent`: each projection fixes its own output for an
  even input; the two mixed compositions vanish.
* `SchwartzMap.fourier_eigenparts_unique`: any decomposition into `+1` and `-1` eigenfunctions
  agrees with these two parts.

## Provenance

The formulas are the Fourier eigenspace operations described by `selfAdjointPart_eq` and
`skewAdjointPart_eq` in `thefundamentaltheor3m/Sphere-Packing-Lean`, commit
`f8733f4c4ecb6bd6cd4d093746b30a22f675fa00`, file
`SpherePacking/ForMathlib/RadialSchwartz/Basic.lean` (Sidharth Hariharan and Seewoo Lee,
Apache-2.0). The operators are `TauCeti.halfOneAdd` from
`TauCeti/RingTheory/Idempotents/SquareRootOne.lean` at the pinned TauCeti commit
`83769e442d55cda9d85b3927a93b286831c595ff`, applied to Mathlib's Fourier transform with its
normalization.
-/

public section

open FourierTransform
open scoped SchwartzMap

namespace SchwartzMap

variable (𝕜 : Type*) [RCLike 𝕜]
  {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E]

/-- The positive part fixes a Fourier eigenfunction of eigenvalue `+1`. -/
@[simp]
theorem halfOneAdd_fourierCLM_of_fourier_eq {f : 𝓢(V, E)} (hf : 𝓕 f = f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f = f :=
  TauCeti.halfOneAdd_smul_of_smul_eq_self (ω := fourierCLM 𝕜 𝓢(V, E)) 𝕜 hf

/-- The negative part kills a Fourier eigenfunction of eigenvalue `+1`. -/
@[simp]
theorem halfOneAdd_neg_fourierCLM_of_fourier_eq {f : 𝓢(V, E)} (hf : 𝓕 f = f) :
    TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f = 0 :=
  TauCeti.halfOneAdd_neg_smul_of_smul_eq_self (ω := fourierCLM 𝕜 𝓢(V, E)) 𝕜 hf

/-- The positive part kills a Fourier eigenfunction of eigenvalue `-1`. -/
@[simp]
theorem halfOneAdd_fourierCLM_of_fourier_eq_neg {f : 𝓢(V, E)} (hf : 𝓕 f = -f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f = 0 :=
  TauCeti.halfOneAdd_smul_of_smul_eq_neg (ω := fourierCLM 𝕜 𝓢(V, E)) 𝕜 hf

/-- The negative part fixes a Fourier eigenfunction of eigenvalue `-1`. -/
@[simp]
theorem halfOneAdd_neg_fourierCLM_of_fourier_eq_neg {f : 𝓢(V, E)} (hf : 𝓕 f = -f) :
    TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f = f :=
  TauCeti.halfOneAdd_neg_smul_of_smul_eq_neg (ω := fourierCLM 𝕜 𝓢(V, E)) 𝕜 hf

/-- The positive Fourier eigenpart of a radial Schwartz function is radial. -/
theorem isRadial_halfOneAdd_fourierCLM {f : 𝓢(V, E)} (hf : (⇑f).IsRadial) :
    (⇑(TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f)).IsRadial := by
  rw [Function.isRadial_def]
  have h𝓕 : (⇑(𝓕 f : 𝓢(V, E))).IsRadial := hf.fourier
  intro x y hxy
  simp only [TauCeti.halfOneAdd_def, smul_apply, add_apply, one_apply_eq_self, fourierCLM_apply]
  rw [hf hxy, h𝓕 hxy]

/-- The negative Fourier eigenpart of a radial Schwartz function is radial. -/
theorem isRadial_halfOneAdd_neg_fourierCLM {f : 𝓢(V, E)} (hf : (⇑f).IsRadial) :
    (⇑(TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f)).IsRadial := by
  rw [Function.isRadial_def]
  have h𝓕 : (⇑(𝓕 f : 𝓢(V, E))).IsRadial := hf.fourier
  intro x y hxy
  simp only [TauCeti.halfOneAdd_def, smul_apply, add_apply, neg_apply, one_apply_eq_self,
    fourierCLM_apply]
  rw [hf hxy, h𝓕 hxy]

/-- Any splitting into Fourier eigenfunctions with eigenvalues `+1` and `-1` is the splitting
given by the two continuous linear maps. -/
theorem fourier_eigenparts_unique {f g h : 𝓢(V, E)} (hsum : g + h = f)
    (hg : 𝓕 g = g) (hh : 𝓕 h = -h) :
    g = TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f ∧
      h = TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f :=
  TauCeti.eq_halfOneAdd_smul_and_eq_halfOneAdd_neg_smul (ω := fourierCLM 𝕜 𝓢(V, E)) 𝕜 hsum hg hh

variable [CompleteSpace E]

/-- The positive Fourier eigenpart of an even Schwartz function has Fourier eigenvalue `+1`.
Radial inputs satisfy the hypothesis by `Function.IsRadial.even`. -/
@[simp]
theorem fourier_halfOneAdd_fourierCLM (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    𝓕 (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f) =
      TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f := by
  rw [TauCeti.halfOneAdd_def, smul_apply, add_apply, one_apply_eq_self, fourierCLM_apply,
    FourierTransform.fourier_smul, FourierTransform.fourier_add, fourier_fourier_of_even f hf]
  module

/-- The negative Fourier eigenpart of an even Schwartz function has Fourier eigenvalue `-1`.
Radial inputs satisfy the hypothesis by `Function.IsRadial.even`. -/
@[simp]
theorem fourier_halfOneAdd_neg_fourierCLM (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    𝓕 (TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
      -TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f := by
  rw [TauCeti.halfOneAdd_def, smul_apply, add_apply, neg_apply, one_apply_eq_self, fourierCLM_apply,
    FourierTransform.fourier_smul, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    fourier_fourier_of_even f hf]
  module

/-- The positive projection is idempotent on even Schwartz functions. -/
theorem halfOneAdd_fourierCLM_idempotent (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f) =
      TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f :=
  halfOneAdd_fourierCLM_of_fourier_eq 𝕜 (fourier_halfOneAdd_fourierCLM 𝕜 f hf)

/-- The negative projection kills the positive part of an even Schwartz function. -/
theorem halfOneAdd_neg_fourierCLM_halfOneAdd_fourierCLM (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f) =
      0 :=
  halfOneAdd_neg_fourierCLM_of_fourier_eq 𝕜 (fourier_halfOneAdd_fourierCLM 𝕜 f hf)

/-- The positive projection kills the negative part of an even Schwartz function. -/
theorem halfOneAdd_fourierCLM_halfOneAdd_neg_fourierCLM (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) (TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
      0 :=
  halfOneAdd_fourierCLM_of_fourier_eq_neg 𝕜 (fourier_halfOneAdd_neg_fourierCLM 𝕜 f hf)

/-- The negative projection is idempotent on even Schwartz functions. -/
theorem halfOneAdd_neg_fourierCLM_idempotent (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E))
        (TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
      TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f :=
  halfOneAdd_neg_fourierCLM_of_fourier_eq_neg 𝕜 (fourier_halfOneAdd_neg_fourierCLM 𝕜 f hf)

/-! ## Behavior checks -/

/-- The defining formula of `TauCeti.halfOneAdd` exposes the pointwise formulas. -/
example (f : 𝓢(V, E)) (x : V) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f x = (2⁻¹ : 𝕜) • (f x + 𝓕 f x) ∧
      TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f x = (2⁻¹ : 𝕜) • (f x - 𝓕 f x) := by
  simp [TauCeti.halfOneAdd_def, sub_eq_add_neg]

/-- The eigenfunction laws are simp lemmas: `simp` discharges the eigenfunction hypothesis from
the context. -/
example {f : 𝓢(V, E)} (hf : 𝓕 f = f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f = f ∧
      TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f = 0 := by
  simp [hf]

/-- The laws for a Fourier eigenfunction of eigenvalue `-1`, by `simp`. -/
example {f : 𝓢(V, E)} (hf : 𝓕 f = -f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f = 0 ∧
      TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f = f := by
  simp [hf]

/-- On an even input, `simp` evaluates the Fourier transforms of the two parts. -/
example (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    𝓕 (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f) =
        TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f ∧
      𝓕 (TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
        -TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f := by
  simp [hf]

/-- On an even input, `simp` applies each projection to the reconstruction of `f` by the two
parts. Idempotence and the vanishing of the mixed compositions are not simp lemmas: `simp` proves
them from the Fourier eigenfunction identities of the parts and the action on eigenfunctions. -/
example (f : 𝓢(V, E)) (hf : Function.Even ⇑f) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E))
        (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f +
          TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
        TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f ∧
      TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E))
          (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f +
            TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
        TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f := by
  simp [hf]

/-- The two parts reconstruct every Schwartz function, by TauCeti's complement law. -/
example (f : 𝓢(V, E)) :
    TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f +
      TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f = f :=
  TauCeti.halfOneAdd_smul_add_halfOneAdd_neg_smul 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f

/-- The decomposition can be used directly on a radial input. -/
example (f : 𝓢(V, E)) (hf : (⇑f).IsRadial) :
    𝓕 (TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f) =
        TauCeti.halfOneAdd 𝕜 (fourierCLM 𝕜 𝓢(V, E)) f ∧
      𝓕 (TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f) =
        -TauCeti.halfOneAdd 𝕜 (-fourierCLM 𝕜 𝓢(V, E)) f :=
  ⟨fourier_halfOneAdd_fourierCLM 𝕜 f hf.even, fourier_halfOneAdd_neg_fourierCLM 𝕜 f hf.even⟩

end SchwartzMap
