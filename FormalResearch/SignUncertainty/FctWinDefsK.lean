/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctNcBoundsK
public import FormalResearch.SignUncertainty.FctWarpSplitErrors

/-!
# Kind-indexed window multipliers and tail densities (`fct:Wtot-hankel`, `fct:split`)

The kind-indexed forms of the objects of the window and tail splitting: `ctWwarpK`, `ctWg1K`, `ctWtotK` (the multiplier
`W̃^{(H_0),ε}_c`, with `ctHG` replaced by `ctHGk kind`), `fctRightTailK`, `warpMainNoRightDensityK`, `warpMainDensityK`,
`warpLeftTailDensityK`, `warpRightTailDensityK`. Each is a definition: the star case is the star object (the `.star` case is
`rfl`: `ctWwarpK_star`, `ctWg1K_star`, `ctWtotK_star`, ...), and the kind-free objects (`ctWfl`, `ctWbump`, `normDensity`) are used directly.

Class: definitions only.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `W̃_c^{warp,(kind),ε}` (`(fct:Wwarp-hankel)`) for the splitting function `PhiHat` and the compensator `D`; the star case is
`ctWwarp`. -/
noncomputable def ctWwarpK (kind : StripKernelChoice) (PhiHat D : ℝ → ℝ → ℂ → ℂ) (ε c : ℝ) (ζ : ℂ) : ℂ :=
  ((uctCAi * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * (PhiHat ε c ζ * PhiHat ε c (1 - ζ) * D ε c ζ * ctHGk kind ε ζ)

/-- The `g̃_1` correction of `(fct:Wtot-hankel)` for the kernel `kind` (`ctZK kind ε` in place of `uctSeedZ ε`); the star case is
`ctWg1`. -/
noncomputable def ctWg1K (kind : StripKernelChoice) (ε c : ℝ) (ζ : ℂ) : ℂ :=
  (seedT 0 (seedScale c : ℂ))⁻¹ *
    (ctZK kind ε ζ * Complex.exp (-outerHbar ζ) *
      (ctTg1 ((seedScale c : ℂ) * ζ) * seedT 0 ((seedScale c : ℂ) * (1 - ζ)) +
        seedT 0 ((seedScale c : ℂ) * ζ) * ctTg1 ((seedScale c : ℂ) * (1 - ζ))))

/-- The total multiplier `W̃_c^{(kind),ε}` of `(fct:Wtot-hankel)` (`warp - d g₁ + η₀ fl + bump`); the star case is `ctWtot`. -/
noncomputable def ctWtotK (kind : StripKernelChoice) (PhiHat D : ℝ → ℝ → ℂ → ℂ) (B : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ε c Kfl K0 K1 Kd : ℝ) (ζ : ℂ) : ℂ :=
  ctWwarpK kind PhiHat D ε c ζ - ((Kd * c ^ (-(13 / 12 : ℝ)) : ℝ) : ℂ) * ctWg1K kind ε c ζ +
    ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWfl Kfl ε c ζ + ctWbump (B ε c K1) ε c ζ

/-- The kind-indexed `warpMainDensity` (star: `warpMainDensity`). -/
noncomputable def warpMainDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      ((c : ℂ) * fctPsiK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) /
        (fctNcK kind h ε c : ℂ) * fctPhiHatK kind h ε c (1 - (τ : ℂ) * Complex.I))).re

/-- The kind-indexed `warpLeftTailDensity` (star: `warpLeftTailDensity`). -/
noncomputable def warpLeftTailDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      (fctLeftTailK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) τ *
        fctPhiHatK kind h ε c (1 - (τ : ℂ) * Complex.I) *
        fctDcompAtK kind K4 c (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) *
        ctHGk kind ε ((τ : ℂ) * Complex.I))).re

/-- The kind-indexed `warpRightTailDensity` (star: `warpRightTailDensity`). -/
noncomputable def warpRightTailDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      ((c : ℂ) * fctPsiK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) /
        (fctNcK kind h ε c : ℂ) * fctRightTailK kind h ε c τ)).re

end FormalResearch.SignUncertainty
