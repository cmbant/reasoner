/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctPhysSplit
public import FormalResearch.SignUncertainty.FctBumpRegimes

/-!
# Lower-bound form of `fct:warp-asymp` (3)-(4) (open inputs)

`FctWarpMacStmt h` and `FctWarpFarStmt h` state, for the concrete warp density `normDensity (ctWwarp ...)`, the
macroscopic and far-band lower bounds that the physical bump of `fct:physical-positive` (iii)-(iv) is designed to
compensate (`physBump_mac_lower`, `physBump_far_lower` are stated with the same data `γ`, `O = physOscDatum`,
`F = physF`, `n = 1/N_c`):

* macroscopic band `3δ_L ≤ L ≤ ¼ log c`: `h_warp ≥ c^{-1} n γ (F - O) - C (c^{-1} I_fl (c^{-1} + c^{-2} L^{-2}) + c^{-5/2})`;
* far band `L ≥ ¼ log c`: `h_warp ≥ c^{-1} n F - C c^{-2} L^{-2}`.

These are the one-sided consequences of `(fct:warp-mac)` (use `sin Θ_c ≥ -1`, `e^L I_osc^{DH₀}(L̃) ≲ I_fl(L)`, and
`γ = 1 + O(c^{-2} L^{-3})`) and `(fct:warp-far)` of the paper.  They are **not proved**: they require the stationary-phase
analysis of `warpSqDensity` at the saddle `τ̃₀(L)` (paper `fct:warp-asymp` (3)-(4)).  Class: open (named inputs).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `fct:warp-asymp` (3), lower-bound form on `3δ_L ≤ L ≤ ¼ log c` (open input). -/
def FctWarpMacStmt {K4 : ℝ} (h : FctWarpSolveStmt K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
    3 * physDelta c ≤ Real.log (π ^ 2 * ξ) → Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
    c⁻¹ * (1 / fctNc h ε c) * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
        (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) (Real.log (π ^ 2 * ξ)) -
          physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c (Real.log (π ^ 2 * ξ))) -
      C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) * (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ)) +
        c ^ (-(5 / 2 : ℝ))) ≤
      normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ

/-- `fct:warp-asymp` (4), lower-bound form on `L ≥ ¼ log c` (open input). -/
def FctWarpFarStmt {K4 : ℝ} (h : FctWarpSolveStmt K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
    1 / 4 * Real.log c ≤ Real.log (π ^ 2 * ξ) →
    c⁻¹ * (1 / fctNc h ε c) *
        physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) (Real.log (π ^ 2 * ξ)) -
      C * (c ^ 2)⁻¹ * ((Real.log (π ^ 2 * ξ)) ^ 2)⁻¹ ≤
      normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ

end FormalResearch.SignUncertainty
