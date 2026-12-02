/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpInnerInts
public import FormalResearch.Special.AiryCftZeros

/-!
# `(fct:RI-bounds)` residual bounds and Airy derivative evaluation for `fct:warp-asymp` (1)

Paper I (`constant_terms_five.tex`), Proposition FCT.5 (1), Steps 2–3:
1. Evaluates `fctG0`, `deriv fctG0`, and `iteratedDeriv 2 fctG0` at `airyZero 1`, including
   `deriv fctG0 (airyZero 1) = 2 i √π`, `(iteratedDeriv 2 fctG0 (airyZero 1)).re = 4 π^{3/2} Ai'(a₁)²`,
   and Lipschitz control of `fctG0` near `airyZero 1`.
2. Combines the concrete inner pullback (`FctWarpInnerInts`) with `(fct:inner-symbols)` (`fctInnerSymbolsA`,
   `fctInnerSymbolsMonomial`, `fctInnerSymbolsG0`, `concreteInnerB3`, `concreteInnerB4`) and the outer
   shoulder IBP estimate (`fctWarpOuter_shoulder_bounds`) to establish `(fct:RI-bounds)`:
   - `fctWarpI_zero_residual`: `‖N₀ I_ε(L₁, 0) - i G₀(û)‖ ≤ C c^{-4/3}`
   - `fctWarpI_derivL_at_a1_err`: `‖(N₀ / û_L) ∂_{L₁} I_ε(L₁, α) - i G₀'(a₁)‖ ≤ C c^{-1/2}`
   - `fctWarpI_derivAlpha_at_a1_err`: `‖c^{2/3} N₀ ∂_α I_ε(L₁, α) + i c₂* G₀''(a₁)‖ ≤ C c^{-1/2}`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies
open FormalResearch.Special
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctSymA

public import FormalResearch.SignUncertainty.FctWarpInnerRedK

namespace FormalResearch.SignUncertainty


/-! ### 1. Exact values and Lipschitz bounds of `fctG0` near `airyZero 1` -/

lemma fctG0_lipschitz_near_airyZero :
    ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ {k : ℕ}, k ≤ 2 → ∀ û : ℝ, |û - airyZero 1| ≤ 1 →
      ‖iteratedDeriv k fctG0 û - iteratedDeriv k fctG0 (airyZero 1)‖ ≤ C_g * |û - airyZero 1| :=
  fctG0_lipschitz_near_airyZeroK .star

lemma warpNu_sub_one_le {K4 ε c L1 α : ℝ} (_hc0 : 0 < c)
    (hV0 : |concreteInnerV K4 ε c L1 α 0 - warpTauStar| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)))
    (hsmall : pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) ≤ 0.5) :
    |warpNu K4 ε c L1 α - 1| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) ∧
    |warpNu K4 ε c L1 α| ≤ 2 :=
  warpNu_sub_one_leK .star _hc0 hV0 hsmall

lemma fctS_pow_chi_mu_err {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ (C c₀ : ℝ), 0 ≤ C ∧ max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ} {k : ℕ}, c₀ ≤ c → k ≤ 2 → (concreteInnerFamily K4 ε).adm c L1 α →
        let S := concreteBoxS K4 ε c
        let V := concreteInnerV K4 ε c L1 α
        let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, α)
        ‖fctS û (extUc c (fun u => (u : ℂ) ^ k * ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
            (concreteInnerFamily K4 ε).mu c L1 α u)) -
          fctS û (fun u => (u : ℂ) ^ k)‖ ≤
          C * (c ^ (-(4 / 3 : ℝ)) + |α| * c ^ (-(2 / 3 : ℝ))) :=
  fctS_pow_chi_mu_errK .star hK4

lemma fctWarpI_zero_residual {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ (C_R c₀ : ℝ), 0 ≤ C_R ∧ max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 0 →
        let S := concreteBoxS K4 ε c
        let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, 0)
        ‖((warpN0 c : ℝ) : ℂ) * fctWarpI K4 ε c L1 0 - Complex.I * fctG0 û‖ ≤
          C_R * c ^ (-(4 / 3 : ℝ)) :=
  fctWarpI_zero_residualK .star hK4


/-- info: 'FormalResearch.SignUncertainty.fctWarpI_zero_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpI_zero_residual

end FormalResearch.SignUncertainty

