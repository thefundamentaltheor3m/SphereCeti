/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

/-!
# Systematic membership in the extended binary Golay code

TauCeti's extended binary Golay code `TauCeti.BinaryGolay.code` is the row space of the systematic
generator `[I₁₂ | B]`, so the first twelve coordinates of a codeword are its message.  A word
therefore lies in the code exactly when it equals the systematic encoding of its own first twelve
coordinates.  Unlike `TauCeti.BinaryGolay.mem_code_iff`, this criterion has no existential
quantifier: both sides are computed from the word itself, so membership of an explicit word
reduces to a coordinatewise check.

## Main statements

* `TauCeti.BinaryGolay.mem_code_iff_append`: a word lies in the code exactly when it is the
  systematic encoding of its first twelve coordinates.
-/

public section

namespace TauCeti.BinaryGolay

/-- A word lies in the extended binary Golay code exactly when it is the systematic encoding of
its first twelve coordinates. -/
theorem mem_code_iff_append {x : Fin 24 → ZMod 2} :
    x ∈ code ↔
      Fin.append (fun i : Fin 12 => x (i.castAdd 12))
        (Matrix.vecMul (fun i : Fin 12 => x (i.castAdd 12)) block) = x := by
  rw [mem_code_iff]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨a, rfl⟩
  simp only [Fin.append_left]

end TauCeti.BinaryGolay
