/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpSolveK

public import FormalResearch.SignUncertainty.FctWarpInnerDerivs
public import FormalResearch.SignUncertainty.FctWarpFJClass
public import FormalResearch.SignUncertainty.FctWarpContraction
public import FormalResearch.SignUncertainty.FctWarpZero

/-!
# Unconditional zero solve `fct:warp-asymp` (1) (`FctWarpSolveStmt`)

Proves `fctWarpSolve_uncond {K4 : ℝ} (hK4 : 1 ≤ K4) : FctWarpSolveStmt K4` (Paper I,
Proposition `fct:warp-asymp` (1)) via:
* Total differentiability of `fctWarpI K4 ε c` from continuous partial derivatives
  (`hasDerivAt_fctWarpI_L`, `hasDerivAt_fctWarpI_alpha` + `continuousAt_of_dominated`).
* Local inverse derivative of the chart `Ψ = fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ)))` on
  `W.I ×ˢ W.J` (`FctWarpFJCenter`, `FctPhaseBox.fctChart_injOn`, `ContDiffAt.localInverse`).
* Constant invertible leading Jacobian `M` in `(Re, Im)` matching
  `(I * deriv fctG0 (airyZero 1), -I * warpC2Star * iteratedDeriv 2 fctG0 (airyZero 1))`,
  and contraction via `fctWarpI_zero_residual`, `fctWarpI_derivL_at_a1_err`,
  `fctWarpI_derivAlpha_at_a1_err`, and `fct_zero_of_chart`.
* Classification via `fctWarpClass_of_chart` and `fctWarpFJ_of_class`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real ContDiff Interval
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- **Zero solve** `fct:warp-asymp` (1) for the star kernel: the star case of
`fctWarpSolve_uncondK` (`FctWarpSolveK.lean`), whose statement is `FctWarpSolveStmtK kind K4`. -/
theorem fctWarpSolve_uncond {K4 : ℝ} (hK4 : 1 ≤ K4) : FctWarpSolveStmt K4 :=
  fctWarpSolve_uncondK .star hK4

end FormalResearch.SignUncertainty
