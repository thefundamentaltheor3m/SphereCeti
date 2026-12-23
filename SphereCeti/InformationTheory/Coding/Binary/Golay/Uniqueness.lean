/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.InformationTheory.Coding.Binary.TypeII.Uniqueness
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

/-!
# Uniqueness of the extended binary Golay code

The extended binary Golay code `TauCeti.BinaryGolay.code` is a Type II code of length 24 with
minimum weight 8.  Any two Type II binary codes of length 24 with minimum weight at least 8 are
permutation equivalent (`TauCeti.BinaryCode.isPermutationEquivalent_of_isTypeII`), so every such
code on `Fin 24` is the Golay code up to a relabelling of the coordinates.

## Main statements

* `TauCeti.BinaryGolay.isPermutationEquivalent_code_of_isTypeII`: every Type II binary code of
  length 24 whose nonzero words have weight at least 8 is permutation equivalent to the extended
  binary Golay code.

## References

* V. Pless, *On the uniqueness of the Golay codes*, J. Combin. Theory 5 (1968), 215–228, for
  another proof.
-/

public section

namespace TauCeti.BinaryGolay

/-- **Uniqueness of the extended binary Golay code.**  Every Type II binary code of length 24 whose
nonzero words have weight at least 8 is permutation equivalent to the extended binary Golay
code. -/
theorem isPermutationEquivalent_code_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    IsPermutationEquivalent C code :=
  BinaryCode.isPermutationEquivalent_of_isTypeII hC hmin (Fintype.card_fin 24) isTypeII_code
    (fun _ ↦ eight_le_hammingNorm) (Fintype.card_fin 24)

end TauCeti.BinaryGolay
