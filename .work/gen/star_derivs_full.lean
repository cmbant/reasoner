/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpInnerRed

/-!
# Derivative bounds of `(fct:RI-bounds)` for `fct:warp-asymp` (1)

Paper I (`constant_terms_five.tex`), Proposition FCT.5 (1), Step 3:
proves uniform `O(c^{-1/2})` error bounds for the normalized chart partial derivatives of `I_ε`
over admissible pairs `(L₁, α)`:
- `fctWarpI_derivL_at_a1_err`: `‖(N₀ / u_L) ∂_{L₁} I_ε(L₁, α) - i G₀'(a₁)‖ ≤ C_D c^{-1/2}`
- `fctWarpI_derivAlpha_at_a1_err`: `‖c^{2/3} N₀ ∂_α I_ε(L₁, α) + i c₂* G₀''(a₁)‖ ≤ C_D c^{-1/2}`.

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

public import FormalResearch.SignUncertainty.FctWarpInnerDerivsK

namespace FormalResearch.SignUncertainty


private lemma adm_mu_symCls {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ (C_μ c₀ : ℝ), 0 ≤ C_μ ∧ max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        FctSymClsOn (Icc 0 (fctUc c)) 8 10 C_μ ((concreteInnerFamily K4 ε).mu c L1 α) :=
  adm_mu_symClsK .star hK4

lemma fctWarpI_derivL_at_a1_err {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ (C_D c₀ : ℝ), 0 ≤ C_D ∧ max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        let S := concreteBoxS K4 ε c
        let uL := -fctKappa c * S.V ((concreteEll1 ε c L1, 1, α), S.A (concreteEll1 ε c L1, 1, α))
        ‖((warpN0 c / uL : ℝ) : ℂ) *
            (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivL K4 ε c L1 α τ) -
          Complex.I * deriv fctG0 (airyZero 1)‖ ≤
          C_D * c ^ (-(1 / 2 : ℝ)) :=
  fctWarpI_derivL_at_a1_errK .star hK4

lemma fctWarpI_derivAlpha_at_a1_err {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ (C_D c₀ : ℝ), 0 ≤ C_D ∧ max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        ‖((c ^ (2 / 3 : ℝ) * warpN0 c : ℝ) : ℂ) *
            (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivAlpha K4 ε c L1 α τ) -
          (-Complex.I * ((warpC2Star : ℝ) : ℂ) * iteratedDeriv 2 fctG0 (airyZero 1))‖ ≤
          C_D * c ^ (-(1 / 2 : ℝ)) :=
  fctWarpI_derivAlpha_at_a1_errK .star hK4


/-- info: 'FormalResearch.SignUncertainty.fctWarpI_derivL_at_a1_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpI_derivL_at_a1_err
/-- info: 'FormalResearch.SignUncertainty.fctWarpI_derivAlpha_at_a1_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpI_derivAlpha_at_a1_err

end FormalResearch.SignUncertainty

