/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFJSetup
public import FormalResearch.SignUncertainty.FctInnerConcreteSetup

/-!
# Chart centering and class correspondence (`fct:warp-asymp` (1))

Constructs the centered Langer chart `W : FctWarpChartData K4 ε c` (`fctWarpFJ_center`),
and proves the forward (`fctWarpFJ_of_class`) and converse (`fctWarpClass_of_chart`)
links between `FctWarpClass` and the chart ball around `(airyZero 1, 0)`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff
open FormalResearch.CohnElkies
open FormalResearch.Special
open FormalResearch.SignUncertainty.CtCfu
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment

public import FormalResearch.SignUncertainty.FctWarpFJCenterK

namespace FormalResearch.SignUncertainty


set_option maxHeartbeats 1600000 in
private lemma fctWarpFJ_center_eps {K4 ε : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) :
    ∃ C_ctr c₀ : ℝ, 0 ≤ C_ctr ∧ 3e6 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ∃ W : FctWarpChartData K4 ε c, W.C_ctr ≤ C_ctr ∧ W.S = concreteBoxS K4 ε c ∧ W.ellMin = pbellMin :=
  fctWarpFJ_center_epsK .star hK4 hε

/-- **`fct:warp-asymp` (1) chart centering**: uniform `C_ctr, c₀` over `ε = ±1`. -/
theorem fctWarpFJ_center {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C_ctr c₀ : ℝ, 0 ≤ C_ctr ∧ 3e6 ≤ c₀ ∧ ∀ {ε c : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      ∃ W : FctWarpChartData K4 ε c, W.C_ctr ≤ C_ctr ∧ W.S = concreteBoxS K4 ε c ∧ W.ellMin = pbellMin :=
  fctWarpFJ_centerK .star hK4


/-- info: 'FormalResearch.SignUncertainty.fctWarpFJ_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpFJ_center

end FormalResearch.SignUncertainty

