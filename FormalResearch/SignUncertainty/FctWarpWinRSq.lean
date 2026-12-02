/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinLip
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete
public import FormalResearch.SignUncertainty.FctWarpWinRSqK

/-!
# Inner Abel-symbol remainder `winRSqIn` bounds on `[L₁, Sw c^{-2/3}]` (`fct:warp-win`)

Proves `win_RSqIn_bounds`:
* `|winRSqIn K4 ε c L1 α L| ≤ C_R * c^{-(7/6)}`;
* `|winRSqIn K4 ε c L1 α L - winRSqIn K4 ε c L1 α L1| ≤ C_R * c^{-(1/2)} * (L - L1)`
uniformly for `ε = ±1`, `c₀ ≤ c`, and `fctWarpL1 h ε c ≤ L ≤ Sw * c^{-(2/3)}`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

private lemma win_deltaS_sym_bounds {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ (C_pt C_lip M_u c₀ : ℝ), 0 ≤ C_pt ∧ 0 ≤ C_lip ∧ 4 ≤ M_u ∧ 15000 ≤ c₀ ∧
      ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        fctWarpL1 h ε c ≤ L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
        let L1 := fctWarpL1 h ε c
        let α := fctWarpAlpha h ε c
        let S := concreteBoxS K4 ε c
        let deltaS : ℝ → ℂ := fun x =>
          fctS (-fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (x, α))
            (extUc c (fun u => ((fctInnerChi outerChiIn c (concreteInnerV K4 ε c x α) u : ℝ) : ℂ) *
              winMuMix K4 ε c L1 x α u)) -
          fctS (-fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (x, α))
            (fun _ => (1 : ℂ))
        ‖deltaS L‖ ≤ C_pt * c ^ (-(4 / 3 : ℝ)) ∧
        ‖deltaS L1‖ ≤ C_pt * c ^ (-(4 / 3 : ℝ)) ∧
        ‖deltaS L - deltaS L1‖ ≤ C_lip * c ^ (-(2 / 3 : ℝ)) * (L - L1) :=
  win_deltaS_sym_boundsK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) hSw

/-- Uniform `c^{-7/6}` pointwise bound and `c^{-1/2} (L - L1)` Lipschitz bound for
`winRSqIn` on the Airy window `[fctWarpL1 h ε c, Sw * c^{-2/3}]` (`fct:warp-win`). -/
theorem win_RSqIn_bounds {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ (C_R c₀ : ℝ), 0 ≤ C_R ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → fctWarpL1 h ε c ≤ L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
      let L1 := fctWarpL1 h ε c
      let α := fctWarpAlpha h ε c
      |winRSqIn K4 ε c L1 α L| ≤ C_R * c ^ (-(7 / 6 : ℝ)) ∧
      |winRSqIn K4 ε c L1 α L - winRSqIn K4 ε c L1 α L1| ≤ C_R * c ^ (-(1 / 2 : ℝ)) * (L - L1) :=
  win_RSqIn_boundsK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) hSw

/-- info: 'FormalResearch.SignUncertainty.win_RSqIn_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_RSqIn_bounds

end FormalResearch.SignUncertainty
