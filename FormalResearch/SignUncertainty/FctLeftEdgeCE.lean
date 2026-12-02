/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.FctHhatFarWin
public import FormalResearch.SignUncertainty.FctKernelCEBand
public import FormalResearch.SignUncertainty.FctWarpSolveK

/-!
# The Cohn--Elkies left-edge bound (`fct:splitting` (2) for `H_CE`)

The kind-indexed left-edge bound `fctPhiC_left_edge_boundK .ce` (`FctLeftEdgeBound`) gives the uniform bound
`‖Φ_c^{CE}(iτ)‖ ≤ M` for every CE zero solve. This module states it in the two forms the CE Fourier-side
lane uses:

* `fctPhiC_left_edge_bound_ce`: the named input `FctHhatLeftEdgeStmt h` of the Airy window (`FctHhatFarWin`),
  for every `h : FctWarpSolveStmtK .ce K4`; so `FctHhatLeftEdgeStmt` is now a proved statement;
* `ce_left_edge_bound`: the same bound for the concrete CE zero solve `fctWarpSolveStmtK_ce`, without any hypothesis.

The CE imaginary-axis facts are the product rule with `ρ = rhoCE` (`ctHGk_ce_imag_eq`); the band is `ceBandFacts`.

Class: proved, no hypotheses.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

namespace FormalResearch.SignUncertainty

/-- **The CE left-edge bound** (`fct:splitting` (2), `H_CE`, `ε = -1`): the named input `FctHhatLeftEdgeStmt h` of the CE
Airy window holds for every CE zero solve `h`. -/
theorem fctPhiC_left_edge_bound_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    FctHhatLeftEdgeStmt h :=
  fctPhiC_left_edge_boundK .ce hK4 h

/-- **The CE left-edge bound for the concrete CE zero solve** (`fct:splitting` (2), `H_CE`): `‖Φ_c^{CE}(iτ)‖ ≤ M` uniformly
for `ε = -1`, `c ≥ c₀`, and `τ ∈ ℝ`, with no hypothesis. -/
theorem ce_left_edge_bound {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ c₀ M : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, kindEps .ce ε → c₀ ≤ c →
      ∀ τ : ℝ, ‖fctPhiCK .ce K4 ε c (fctWarpL1K .ce (fctWarpSolveStmtK_ce hK4) ε c)
        (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4) ε c) ((τ : ℂ) * Complex.I)‖ ≤ M :=
  fctPhiC_left_edge_boundK .ce hK4 (fctWarpSolveStmtK_ce hK4)

/-- info: 'FormalResearch.SignUncertainty.fctPhiC_left_edge_bound_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiC_left_edge_bound_ce

/-- info: 'FormalResearch.SignUncertainty.ce_left_edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ce_left_edge_bound

end FormalResearch.SignUncertainty
