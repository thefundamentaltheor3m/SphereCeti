/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

import SphereCeti.InformationTheory.Coding.Matrix

/-!
# Systematic membership in the extended binary Golay code

TauCeti's extended binary Golay code `TauCeti.BinaryGolay.code` is the row space of the systematic
generator `[I₁₂ | B]`, so the first twelve coordinates of a codeword are its message.  A word
therefore lies in the code exactly when it equals the systematic encoding of its own first twelve
coordinates.  Unlike `TauCeti.BinaryGolay.mem_code_iff`, this criterion has no existential
quantifier: both sides are computed from the word itself, so membership of an explicit word
reduces to a coordinatewise check.  The criterion is the specialization to the Golay generator of
`Matrix.mem_generatedBy_one_fromCols_iff`, which holds for every systematic matrix `[I | A]`.

## Main statements

* `TauCeti.BinaryGolay.mem_code_iff_append`: a word lies in the code exactly when it is the
  systematic encoding of its first twelve coordinates.
-/

public section

namespace TauCeti.BinaryGolay

/-- A word lies in the extended binary Golay code exactly when it is the systematic encoding of
its first twelve coordinates.  This is `Matrix.mem_generatedBy_one_fromCols_iff` for the generator
`[I₁₂ | B]`, whose columns `Fin 12 ⊕ Fin 12` are arranged as `Fin 24` by `finSumFinEquiv`. -/
theorem mem_code_iff_append {x : Fin 24 → ZMod 2} :
    x ∈ code ↔
      Fin.append (fun i : Fin 12 => x (i.castAdd 12))
        (Matrix.vecMul (fun i : Fin 12 => x (i.castAdd 12)) block) = x := by
  -- TauCeti's generator is `[I₁₂ | B]` with its columns rearranged by `finSumFinEquiv`.
  have hgen : generator =
      (Matrix.fromCols 1 block).submatrix id (finSumFinEquiv (m := 12) (n := 12)).symm := by
    ext i j
    obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := 12) (n := 12)).surjective j <;>
      rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    · exact generator_castAdd i j
    · exact (congrArg (generator i) (Fin.natAdd_eq_addNat 12 j)).trans (generator_addNat i j)
  rw [code_def, hgen, Matrix.generatedBy_submatrix_equiv, Submodule.mem_map_equiv,
    LinearEquiv.funCongrLeft_symm, Equiv.symm_symm, LinearEquiv.funCongrLeft_apply]
  -- `LinearMap.funLeft` reindexes a word by precomposition.
  have hx : LinearMap.funLeft (ZMod 2) (ZMod 2) (finSumFinEquiv (m := 12) (n := 12)) x =
      x ∘ finSumFinEquiv :=
    funext fun _ => LinearMap.funLeft_apply _ _ _ _ _
  rw [hx]
  -- Apply the general criterion, then undo the rearrangement of coordinates.
  rw [Matrix.mem_generatedBy_one_fromCols_iff, ← Fin.append_comp_sumElim,
    ← finSumFinEquiv.surjective.injective_comp_right.eq_iff]
  rfl

end TauCeti.BinaryGolay
