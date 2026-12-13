/-
Copyright (c) 2026 SphereCeti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SphereCeti contributors
-/

module

public import SphereCeti.Analysis.Fourier.Exchange
public import SphereCeti.Contour.Legs
public import SphereCeti.Contour.VerticalRay

import SphereCeti.Analysis.Complex.Laplace.Transform

/-!
# The six-piece magic contour component

The magic contour of the E8 and Leech eigencomponents consists of the left legs
`-1 → -1 + i → i`, the right legs `1 → 1 + i → i`, the central leg `0 → i` and the vertical ray
from `i` to `i∞`.  For kernels `g_L, g_R, g_C, g_Ray : ℂ → ℂ`, the six-piece component at
`x ∈ E` integrates `g(z) exp(πi ‖x‖² z)` over these pieces, each with its own kernel.

Along a vertical segment `[a, a + i]` the exponential `exp(πirz)` is the phase `exp(πiar)` times
`exp(-πrt)`, so the integral of `g(z) exp(πirz) dz` there is `i exp(πiar)` times a Laplace-type
integral of `t ↦ g(a + ti)` over `(0, 1]`; along a horizontal segment at height one it is an
integral over `(0, 1]` in the affine parameter.

When each piece is integrable on `E` and the Fourier transform exchanges the left legs with the
right legs and the central leg with the vertical ray, up to a common scalar `s`, the six-piece
component is an eigenfunction of the Fourier transform with eigenvalue `s`.

## Main definitions

* `SphereCeti.Contour.expKernel g r`: the kernel `z ↦ g z * exp(π i r z)`.
* `SphereCeti.Contour.centralLeg Ψ`: the contour integral of `Ψ` along `[0, i]`.
* `SphereCeti.Contour.sixPieceComponent gL gR gC gRay`: the six-piece component, a function on a
  real inner product space `E`.

The left and right legs are `SphereCeti.Contour.leftLegs` and `SphereCeti.Contour.rightLegs`, and
the vertical ray is `SphereCeti.Contour.verticalRay`.

## Main statements

* `SphereCeti.Contour.curveIntegral_vertical_expKernel`,
  `SphereCeti.Contour.curveIntegral_horizontal_expKernel`: the integral of `g(z) exp(πirz)` along
  a vertical and along a horizontal segment, as an integral in one real variable.
* `SphereCeti.Contour.fourier_sixPieceComponent`: the six-piece assembly.

## References

* M. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017),
  991–1015, Section 4, where the eigenfunctions are integrals over the six pieces of this contour.
* The same decomposition appears in the six-piece assemblies of Sphere-Packing-Lean
  (`thefundamentaltheor3m/Sphere-Packing-Lean`, files
  `SpherePacking/MagicFunction/a/Eigenfunction.lean` and
  `SpherePacking/MagicFunction/b/Eigenfunction.lean` at commit
  `01f23eccf963c50250c9e48dd103e8cc88c36f85`), in its blueprint and in S. Hariharan's M4R thesis;
  `PROVENANCE.md` §4 records the commits of these sources.
* The assembly specializes `MeasureTheory.Integrable.fourier_add_add_add_eq_smul_add` of
  `SphereCeti/Analysis/Fourier/Exchange.lean` to the four pieces.
-/

public section

open Complex MeasureTheory Set
open scoped Real FourierTransform

namespace SphereCeti.Contour

/-- The exponential kernel `z ↦ g z * exp(π i r z)` of a contour component at the radial parameter
`r`. -/
noncomputable def expKernel (g : ℂ → ℂ) (r : ℝ) : ℂ → ℂ :=
  fun z ↦ g z * cexp (π * I * r * z)

/-- The exponential kernel is `z ↦ g z * exp(π i r z)`. -/
@[simp]
theorem expKernel_apply (g : ℂ → ℂ) (r : ℝ) (z : ℂ) :
    expKernel g r z = g z * cexp (π * I * r * z) :=
  (rfl)

-- `expKernel_apply` fires only on an applied kernel `expKernel g r z`, and its right-hand side
-- contains no `expKernel`, so it cannot loop.  The contour pieces `leftLegs`, `rightLegs`,
-- `centralLeg` and `verticalRay` take the kernel unapplied, so `simp` leaves them unchanged.
example (g : ℂ → ℂ) (z : ℂ) : expKernel g 0 z = g z := by simp

/-- Along the vertical segment `[a, a + i]`, the integral of `g(z) exp(πirz) dz` is
`i exp(πiar)` times the Laplace-type integral of `t ↦ g(a + ti)` over `(0, 1]`. -/
theorem curveIntegral_vertical_expKernel (g : ℂ → ℂ) (a r : ℝ) :
    (∫ᶜ z in Path.segment (a : ℂ) (a + I), scalarOneForm (expKernel g r) z) =
      I * cexp ((π * a * r : ℝ) * I) *
        ∫ t in Ioc (0 : ℝ) 1, g (a + t * I) * cexp (-((π : ℂ) * r) * t) := by
  rw [curveIntegral_segment_scalarOneForm, intervalIntegral.integral_of_le zero_le_one]
  simp only [expKernel_apply, add_sub_cancel_left]
  exact TauCeti.integral_vertical_mul_cexp_pi_mul_I g a r

/-- Along the horizontal segment `[a + i, b + i]`, the integral of `g(z) exp(πirz) dz` is an
integral over `(0, 1]` in the affine parameter `t ↦ a + t (b - a) + i`. -/
theorem curveIntegral_horizontal_expKernel (g : ℂ → ℂ) (a b r : ℝ) :
    (∫ᶜ z in Path.segment ((a : ℂ) + I) ((b : ℂ) + I), scalarOneForm (expKernel g r) z) =
      ∫ t in Ioc (0 : ℝ) 1, (g (a + t * (b - a) + I) * (b - a : ℝ)) *
        cexp ((r : ℂ) * ((π : ℂ) * I * (a + t * (b - a) + I))) := by
  rw [curveIntegral_segment_scalarOneForm, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  have hz : (a : ℂ) + I + t * ((b + I) - (a + I)) = a + t * (b - a) + I := by ring
  have hd : (b + I : ℂ) - (a + I) = ((b - a : ℝ) : ℂ) := by push_cast; ring
  rw [expKernel_apply, hz, hd]
  ring_nf

/-- The central leg of the magic contour: the contour integral of `Ψ` along `[0, i]`. -/
noncomputable def centralLeg (Ψ : ℂ → ℂ) : ℂ :=
  ∫ᶜ z in Path.segment 0 I, scalarOneForm Ψ z

/-- The central leg is the contour integral of `Ψ` along `[0, i]`. -/
theorem centralLeg_def (Ψ : ℂ → ℂ) : centralLeg Ψ = ∫ᶜ z in Path.segment 0 I, scalarOneForm Ψ z :=
  (rfl)

section Component

variable {E : Type*} [Norm E]

/-- The six-piece magic contour component at `x ∈ E`: the left legs, right legs, central leg and
vertical ray, with kernels `gL`, `gR`, `gC`, `gRay`, at the radial parameter `‖x‖²`. -/
noncomputable def sixPieceComponent (gL gR gC gRay : ℂ → ℂ) (x : E) : ℂ :=
  leftLegs (expKernel gL (‖x‖ ^ 2)) + rightLegs (expKernel gR (‖x‖ ^ 2))
    + centralLeg (expKernel gC (‖x‖ ^ 2)) + verticalRay (expKernel gRay (‖x‖ ^ 2))

/-- The six-piece component is the sum of its four pieces at `‖x‖²`. -/
theorem sixPieceComponent_def (gL gR gC gRay : ℂ → ℂ) (x : E) :
    sixPieceComponent gL gR gC gRay x =
      leftLegs (expKernel gL (‖x‖ ^ 2)) + rightLegs (expKernel gR (‖x‖ ^ 2))
        + centralLeg (expKernel gC (‖x‖ ^ 2)) + verticalRay (expKernel gRay (‖x‖ ^ 2)) :=
  (rfl)

end Component

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Six-piece assembly.** If the four pieces of the six-piece component are integrable on `E`,
and the Fourier transform carries the left legs to `s` times the right legs, the right legs to `s`
times the left legs, the central leg to `s` times the vertical ray and the vertical ray to `s`
times the central leg, then the six-piece component is an eigenfunction of the Fourier transform
with eigenvalue `s`. -/
theorem fourier_sixPieceComponent {s : ℂ} {gL gR gC gRay : ℂ → ℂ}
    (hintL : Integrable fun x : E ↦ leftLegs (expKernel gL (‖x‖ ^ 2)))
    (hintR : Integrable fun x : E ↦ rightLegs (expKernel gR (‖x‖ ^ 2)))
    (hintC : Integrable fun x : E ↦ centralLeg (expKernel gC (‖x‖ ^ 2)))
    (hintRay : Integrable fun x : E ↦ verticalRay (expKernel gRay (‖x‖ ^ 2)))
    (hLR : 𝓕 (fun x : E ↦ leftLegs (expKernel gL (‖x‖ ^ 2)))
      = fun ξ ↦ s * rightLegs (expKernel gR (‖ξ‖ ^ 2)))
    (hRL : 𝓕 (fun x : E ↦ rightLegs (expKernel gR (‖x‖ ^ 2)))
      = fun ξ ↦ s * leftLegs (expKernel gL (‖ξ‖ ^ 2)))
    (hCRay : 𝓕 (fun x : E ↦ centralLeg (expKernel gC (‖x‖ ^ 2)))
      = fun ξ ↦ s * verticalRay (expKernel gRay (‖ξ‖ ^ 2)))
    (hRayC : 𝓕 (fun x : E ↦ verticalRay (expKernel gRay (‖x‖ ^ 2)))
      = fun ξ ↦ s * centralLeg (expKernel gC (‖ξ‖ ^ 2))) :
    𝓕 (sixPieceComponent (E := E) gL gR gC gRay)
      = fun ξ ↦ s * sixPieceComponent gL gR gC gRay ξ := by
  -- Rewrite the component as the sum of its four pieces, then apply the generic assembly.
  rw [funext (sixPieceComponent_def (E := E) gL gR gC gRay)]
  exact (hintL.fourier_add_add_add_eq_smul_add hintR hintC hintRay hLR hRL hCRay hRayC).trans
    (funext fun ξ ↦ smul_eq_mul _ _)

end SphereCeti.Contour
