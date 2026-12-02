/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpIntegrandDerivK

public import FormalResearch.SignUncertainty.FctWarpSqOuter
public import FormalResearch.SignUncertainty.FctWarpSolve

/-!
# Sharpened zero node error `O_{K4}(c^{-4/3})` on the Airy window (`fct:warp-win`)

Leaf helper module for `FctWarpWinJ0.lean`, `FctWarpWinInner.lean`, and `FctWarpAsympWin.lean`:
* `fctWarpPair_adm`: `(L₁, t)` belongs to `(concreteInnerFamily K4 ε).adm c` for all `t` between `0` and `α`.
* `win_zero_a1_err`: improves `|û₁ - a₁|` at `(L₁, α) = fctWarpPair h ε c` from `c^{-7/6}` to
  `O_{K4}(c^{-4/3})` and gives `Ai(û₁)² ≤ C c^{-8/3}`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA

public import FormalResearch.SignUncertainty.FctWarpWinNodeK

namespace FormalResearch.SignUncertainty


/-- `(L₁, t)` satisfies `(concreteInnerFamily K4 ε).adm c` for every `t` in `uIcc 0 α`. -/
lemma fctWarpPair_adm {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ c₀ : ℝ, 32 ^ 4 ≤ c₀ ∧ ∀ {ε c : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      let L1 := fctWarpL1 h ε c
      let α := fctWarpAlpha h ε c
      (concreteInnerFamily K4 ε).adm c L1 α ∧
        ∀ t ∈ Set.uIcc 0 α, (concreteInnerFamily K4 ε).adm c L1 t :=
  fctWarpPair_admK .star hK4 h

private lemma win_u_alpha_shift {K4 ε c L1 α Cα0 C_α : ℝ}
    (_hK4 : 1 ≤ K4) (hc100 : 100 ≤ c) (hCα0 : 0 ≤ Cα0) (hCα : 0 ≤ C_α)
    (_hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hc76_1 : c ^ (-(7 / 6 : ℝ)) ≤ 1) (hα_bd : |α| ≤ C_α * c ^ (-(2 / 3 : ℝ)))
    (hth_bd : ∀ τ : ℝ, |τ| ≤ 12 * c ^ (-(1 / 4 : ℝ)) →
      |fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ| ≤
        Cα0 * (c ^ (-(1 / 4 : ℝ))) ^ 2 * (|τ| / c ^ (-(1 / 4 : ℝ))) ^ 11)
    (hadm_t : ∀ t ∈ Set.uIcc 0 α, (concreteInnerFamily K4 ε).adm c L1 t)
    (W : FctWarpChartData K4 ε c) (hWS : W.S = concreteBoxS K4 ε c)
    (ht_dom : ∀ t ∈ Set.uIcc 0 α, (L1, t) ∈ concretePhaseDom W.ellMin ε c) :
    let S := concreteBoxS K4 ε c
    |-fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, α) -
      (-fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, 0))| ≤
        ((1 / 2 : ℝ) * Cα0 * 4 ^ 11 * C_α) * c ^ (-(4 / 3 : ℝ)) :=
  win_u_alpha_shiftK .star _hK4 hc100 hCα0 hCα _hτD hc76_1 hα_bd hth_bd hadm_t W hWS ht_dom

/-- **`win_zero_a1_err`**: at `(L₁, α) = fctWarpPair h ε c`, `|û₁ - a₁| = O_{K4}(c^{-4/3})` and `Ai(û₁)² = O_{K4}(c^{-8/3})`. -/
theorem win_zero_a1_err {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      let S := concreteBoxS K4 ε c
      let û1 := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (fctWarpL1 h ε c, fctWarpAlpha h ε c)
      |û1 - airyZero 1| ≤ C * c ^ (-(4 / 3 : ℝ)) ∧ (airyAi û1) ^ 2 ≤ C * c ^ (-(8 / 3 : ℝ)) :=
  win_zero_a1_errK .star hK4 h


/-- info: 'FormalResearch.SignUncertainty.win_zero_a1_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_zero_a1_err

end FormalResearch.SignUncertainty

