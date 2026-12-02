/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFJCenter
public import FormalResearch.SignUncertainty.FctInnerB1

/-!
# Chart–class equivalence for `FctWarpSolveStmt` (`fct:warp-asymp` (1))

Connects `FctWarpClass C ε c L₁ α` (`FctWarpZero.lean`) with the centered Langer chart
`W : FctWarpChartData K4 ε c` of `fctWarpFJ_center` (`FctWarpFJCenter.lean`):
* `fctWarpFJ_of_class`: for any `C : ℝ`, all `(L₁, α)` in `FctWarpClass C ε c` lie inside `W`'s
  rectangle `I ×ˢ J` and map into `closedBall (airyZero 1, 0) (c ^ (-(7 / 6 : ℝ)))` for `c` large.
* `fctWarpClass_of_chart`: any `(L₁, α) ∈ I ×ˢ J` whose chart image lies in
  `closedBall (airyZero 1, 0) (Cρ * c ^ (-(4 / 3 : ℝ)))` belongs to `FctWarpClass C_cls ε c`.
* `fctWarpChart_mem_adm`: any `(L₁, α) ∈ I ×ˢ J` mapping into `closedBall (airyZero 1, 0) (c ^ (-(7 / 6 : ℝ)))`
  satisfies `(concreteInnerFamily K4 ε).adm c L₁ α`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real
open FormalResearch.Special FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

public import FormalResearch.SignUncertainty.FctWarpFJClassK

namespace FormalResearch.SignUncertainty


lemma fctWarpChart_mem_adm {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1)
    (hc_box : c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim ∧ K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 ∧ 100 ≤ c)
    (W : FctWarpChartData K4 ε c) (hWS : W.S = concreteBoxS K4 ε c) (hWell : W.ellMin = pbellMin)
    {p : ℝ × ℝ}
    (hp : p ∈ Ioo (W.L_ctr / 2) (2 * W.L_ctr) ×ˢ
      Ioo (-(3 / 2 * c ^ (-(1 / 2 : ℝ)))) (3 / 2 * c ^ (-(1 / 2 : ℝ))))
    (hy : fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ))) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) p ∈
      closedBall (airyZero 1, (0 : ℝ)) (c ^ (-(7 / 6 : ℝ)))) :
    (concreteInnerFamily K4 ε).adm c p.1 p.2 :=
  fctWarpChart_mem_admK .star hK4 hε hc_box W hWS hWell hp hy

theorem fctWarpFJ_of_class {K4 : ℝ} (hK4 : 1 ≤ K4) (C : ℝ) :
    ∃ C_ctr c₁ : ℝ, 0 ≤ C_ctr ∧ 3e6 ≤ c₁ ∧
      ∀ {ε c : ℝ}, (ε = 1 ∨ ε = -1) → c₁ ≤ c →
        ∃ W : FctWarpChartData K4 ε c, W.C_ctr ≤ C_ctr ∧ W.S = concreteBoxS K4 ε c ∧ W.ellMin = pbellMin ∧
          ∀ {L1 α : ℝ}, FctWarpClass C ε c L1 α →
            L1 ∈ Ioo (W.L_ctr / 2) (2 * W.L_ctr) ∧
            α ∈ Ioo (-(3 / 2 * c ^ (-(1 / 2 : ℝ)))) (3 / 2 * c ^ (-(1 / 2 : ℝ))) ∧
            fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ))) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) (L1, α) ∈
              closedBall (airyZero 1, (0 : ℝ)) (c ^ (-(7 / 6 : ℝ))) :=
  fctWarpFJ_of_classK .star hK4 C

theorem fctWarpClass_of_chart {K4 : ℝ} (hK4 : 1 ≤ K4) {C_ctr Cρ : ℝ} (_hCctr : 0 ≤ C_ctr) (hCρ : 0 ≤ Cρ) :
    ∃ C_cls c₁ : ℝ, 0 ≤ C_cls ∧ 3e6 ≤ c₁ ∧
      ∀ {ε c : ℝ}, (ε = 1 ∨ ε = -1) → c₁ ≤ c →
        ∀ (W : FctWarpChartData K4 ε c), W.C_ctr ≤ C_ctr →
          ∀ {L1 α : ℝ},
            L1 ∈ Ioo (W.L_ctr / 2) (2 * W.L_ctr) →
            α ∈ Ioo (-(3 / 2 * c ^ (-(1 / 2 : ℝ)))) (3 / 2 * c ^ (-(1 / 2 : ℝ))) →
            fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ))) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) (L1, α) ∈
              closedBall (airyZero 1, (0 : ℝ)) (Cρ * c ^ (-(4 / 3 : ℝ))) →
            FctWarpClass C_cls ε c L1 α :=
  fctWarpClass_of_chartK .star hK4 _hCctr hCρ


/-- info: 'FormalResearch.SignUncertainty.fctWarpFJ_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpFJ_of_class
/-- info: 'FormalResearch.SignUncertainty.fctWarpClass_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpClass_of_chart

end FormalResearch.SignUncertainty

