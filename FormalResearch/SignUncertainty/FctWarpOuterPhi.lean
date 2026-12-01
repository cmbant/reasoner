/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpOuterPhiK

public import FormalResearch.SignUncertainty.FctWarpOuterPhase

/-!
# Outer shoulder phase `edgeW` bounds for `concretePhiTilde` (`fct:warp-asymp` (1))

Leaf module proving `outerPhi_shoulder_bounds`, which verifies all phase hypotheses of
`fct_edge_ibp_shoulder` for `outerPhi K4 ε c L1 α` on `{τ : ℝ | 1.85 * τ₁ < |τ|}`
whenever `(L1, α)` lies in the `concreteEll1 < 2.55`, `|α| ≤ 2 τ₁²` box (`FctPhaseBox`)
and `c` is sufficiently large.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym


namespace FormalResearch.SignUncertainty


/-- Even extension of `τ ↦ concretePhiTilde K4 ε c τ (L1, α)` (`τ ≥ 0`), equal to
`concretePhiTilde K4 ε c τ (L1, α)` on `τ > 0` and smooth on `{τ ≠ 0}`. -/
noncomputable def outerPhi (K4 ε c L1 α τ : ℝ) : ℝ :=
  outerPhiK .star K4 ε c L1 α τ

lemma outerPhi_eq_concretePhiTilde {K4 ε c L1 α τ : ℝ} (hτ : 0 < τ) :
    outerPhi K4 ε c L1 α τ = concretePhiTilde K4 ε c τ (L1, α) :=
  outerPhi_eq_concretePhiTildeK .star hτ

private lemma uctM_deriv_edgeW_small :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ k, 1 ≤ k → ∀ τ ∈ Ioc (0 : ℝ) (1 / 8),
      |iteratedDeriv k uctM τ| ≤ C k * τ ^ 2 * edgeW τ ^ (-(k : ℤ)) :=
  uctM_deriv_edgeW_smallK .star

lemma concretePhiTilde_contDiffOn {K4 ε c L1 α : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ_le : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) :
    ContDiffOn ℝ ∞ (fun t : ℝ => concretePhiTilde K4 ε c t (L1, α)) (Ioi 0) :=
  concretePhiTilde_contDiffOnK .star hK4 hc hτ_le

lemma concretePhiTilde_deriv_eq {K4 ε c L1 α τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ_le : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (hτ : 0 < τ) :
    deriv (fun t : ℝ => concretePhiTilde K4 ε c t (L1, α)) τ =
      (L1 - ctTheta1 ε / c - uctM τ) + c⁻¹ * (ctTheta1 ε - deriv (outerTheta ε) τ) +
        c⁻¹ * deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) τ :=
  concretePhiTilde_deriv_eqK .star hK4 hc hτ_le hτ

lemma concretePhiTilde_iteratedDeriv_succ_eq {K4 ε c L1 α τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ_le : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (hτ : 0 < τ)
    {k : ℕ} (hk1 : 1 ≤ k) :
    iteratedDeriv (k + 1) (fun t : ℝ => concretePhiTilde K4 ε c t (L1, α)) τ =
      -iteratedDeriv k uctM τ - c⁻¹ * iteratedDeriv (k + 1) (outerTheta ε) τ +
        c⁻¹ * iteratedDeriv (k + 1) (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) τ :=
  concretePhiTilde_iteratedDeriv_succ_eqK .star hK4 hc hτ_le hτ hk1

theorem outerPhi_shoulder_bounds (n : ℕ) (_hn : 1 ≤ n) :
    ∃ (κ c₀ : ℝ) (K : ℕ → ℝ),
      0 < κ ∧ 1 ≤ c₀ ∧ (∀ k, 0 ≤ K k) ∧
      ∀ {K4 ε c L1 α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        concreteEll1 ε c L1 < 2.55 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        let r := 1.85 * τ₁
        let Φ := outerPhi K4 ε c L1 α
        ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Φ {τ : ℝ | r < |τ|} ∧
        (∀ τ : ℝ, r < |τ| → κ * c ^ (-(1 / 2 : ℝ)) ≤ |deriv Φ τ|) ∧
        (∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, r < |τ| →
          |iteratedDeriv (k + 1) Φ τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) * |deriv Φ τ|) :=
  outerPhi_shoulder_boundsK .star n _hn


/-- info: 'FormalResearch.SignUncertainty.outerPhi_shoulder_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerPhi_shoulder_bounds

end FormalResearch.SignUncertainty

