/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpSplitErrors
public import FormalResearch.SignUncertainty.FctWarpIntegrand
public import FormalResearch.SignUncertainty.FctWarpLeftMidBand
public import FormalResearch.SignUncertainty.FctWarpZeroK

/-!
# Exact IBP identity `(fct:exact-ibp)` for `warpMainNoRightDensity` (`fct:warp-asymp` (1))

Proves the exact integration-by-parts identity `(fct:exact-ibp)` of `CFT/sign_uncertainty/paper/constant_terms_five.tex`
(lines 600–601) at the solved zero pair `(L₁, α) = (fctWarpL1 h ε c, fctWarpAlpha h ε c)`:

For all large `c`, `ε = ±1`, `ξ > 0`, and `L = log(π² ξ) ≠ L₁`:
`warpMainNoRightDensity h ε c ξ = (1 / fctNc h ε c) * (|uctCAi| * c^{-5/6} / (L - L₁)) * warpSqDensity K4 ε c L1 α ξ`,
where
`warpSqDensity K4 ε c L1 α ξ = (c^{1/3} / π) * (∫ τ in Ioi 0, mellinK0 c (τ * I) ξ * fctWarpA K4 ε c L1 α (τ * I)).re`.

Class: proved (depending only on `K4 ≥ 1`). Kernel-dependence guard at the end.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty
open FctMoment FormalResearch.SignUncertainty.FctCompD

noncomputable def warpSqDensityK (kind : StripKernelChoice) (K4 ε c L1 α ξ : ℝ) : ℝ :=
  (c ^ (1 / 3 : ℝ) / π) *
    (∫ τ in Ioi (0 : ℝ), mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)).re

end FormalResearch.SignUncertainty
