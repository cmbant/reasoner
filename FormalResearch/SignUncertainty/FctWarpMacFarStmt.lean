/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctPhysSplit
public import FormalResearch.SignUncertainty.FctBumpRegimes
public import FormalResearch.SignUncertainty.FctWarpSplitErrors

/-!
# Lower-bound form of `fct:warp-asymp` (3)-(4)

`FctWarpMacStmt h` and `FctWarpFarStmt h` state, for the pure warp main density
`warpMainNoRightDensity h ε c ξ = h_warp(L) / N_c` (`h_warp := (c^{1/3}/2π) ∫ K₀ (-|C_Ai| c^{1/6} Ψ_c) dτ`, `L = log(π² ξ)`;
the left and right edge tails of `normDensity (ctWwarp ..)` are separate, proved terms, see `normDensity_ctWwarp_split`),
the one-sided consequences of `(fct:warp-mac)` and `(fct:warp-far)`, with the same data `γ`, `O = physOscDatum`, `F = physF`,
`n = 1/N_c` as the physical bump of `fct:physical-positive`:

* macroscopic band `3δ_L ≤ L ≤ ¼ log c`: `h_warp/N_c ≥ c^{-1} n γ (F - O) - C c^{-1} I_fl(L) (c^{-1} + c^{-2} L^{-2})`;
* far band `L ≥ ¼ log c`: `h_warp/N_c ≥ c^{-1} n F - C c^{-2} L^{-2}`.

Audit against the paper.  `(fct:warp-mac)` has main term `c^{-1} (L̃/(L-L₁)) I_fl(L̃) γ + c^{-1} I_osc^{warp} γ sin Θ_c` (`F`, `O` here) and
error `O(c^{-1} I_fl(L)(c^{-2}L^{-2} + c^{-1}) + c^{-1} I_osc^{DH₀}(L̃)(c^{-2}L^{-2} + c^{-1} e^L))`; with `sin Θ_c ≥ -1` and the
paper's `e^L I_osc^{DH₀}(L̃) ≲ I_fl(L)` the error is `O(c^{-1} I_fl(L)(c^{-2}L^{-2} + c^{-1}))`, which is the error used
here (`1/N_c ≤ 2` is absorbed in `C`).  `(fct:warp-far)` is `c^{-1} F + O(c^{-2}L^{-2})`.  Both are proved (stationary-phase analysis of `warpSqDensity` at the saddle `τ̃₀(L)`):
`fctWarpMacStmt_proved` (`FctWarpMacGlue`) and `fctWarpFar_proved` (`FctWarpFarFinal`).  Class: statements.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `fct:warp-asymp` (3), lower-bound form on `3δ_L ≤ L ≤ ¼ log c` (proved: `fctWarpMacStmt_proved`). -/
def FctWarpMacStmt {K4 : ℝ} (h : FctWarpSolveStmt K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
    3 * physDelta c ≤ Real.log (π ^ 2 * ξ) → Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
    c⁻¹ * (1 / fctNc h ε c) * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
        (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) (Real.log (π ^ 2 * ξ)) -
          physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c (Real.log (π ^ 2 * ξ))) -
      C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) * (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ))) ≤
      warpMainNoRightDensity h ε c ξ

/-- `fct:warp-asymp` (4), lower-bound form on `L ≥ ¼ log c` (proved: `fctWarpFar_proved`). -/
def FctWarpFarStmt {K4 : ℝ} (h : FctWarpSolveStmt K4) : Prop :=
  ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
    1 / 4 * Real.log c ≤ Real.log (π ^ 2 * ξ) →
    c⁻¹ * (1 / fctNc h ε c) *
        physF (physShift ε c) (physL1 (fctWarpT1 h) ε c) (Real.log (π ^ 2 * ξ)) -
      C * (c ^ 2)⁻¹ * ((Real.log (π ^ 2 * ξ)) ^ 2)⁻¹ ≤
      warpMainNoRightDensity h ε c ξ

end FormalResearch.SignUncertainty
