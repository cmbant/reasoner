/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpRightTailIbp
public import FormalResearch.SignUncertainty.FctInnerEdgeK
public import FormalResearch.SignUncertainty.FctWarpDerivEdgeK
public import FormalResearch.SignUncertainty.FctWarpFarCusp

/-!
# Far band `fct:warp-asymp` (4): the exponentially small tail of the edge amplitude

`‖a(τ)‖ = ‖fctWarpIntegrand(τ)‖ = ‖warpAmpBase(τ)‖ ≤ C τ^{-1/2} (1+τ)^{12} e^{-πτ}` (`warpAmpBase_bounds`),
hence `∫_{T}^∞ ‖a‖ ≤ C' e^{-T}` for `T ≥ 1`, with `a = concreteEdgeAmp K4 c L₁ α` at the zero pair.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD

/-- `fct:warp-asymp` (4): `∫_T^∞ ‖a‖ ≤ C e^{-T}` for the edge amplitude `a` of the zero pair, `T ≥ 1`, `c ≥ c₀`. -/
lemma farTailK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ {ε c : ℝ}, kindEps kind ε → c₀ ≤ c → ∀ T : ℝ, 1 ≤ T →
      ∫ τ in Ioi T, ‖(concreteEdgeAmpK kind) K4 c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) τ‖ ≤ C * Real.exp (-T) := by
  obtain ⟨CB, c0B, hCB0, hc0B, hB⟩ := (warpAmpBase_boundsK kind) hK4 h
  refine ⟨CB * (Nat.factorial 12 * Real.exp 1), c0B, by positivity, by linarith only [hc0B, (by norm_num : (1 : ℝ) ≤ 32 ^ 4)],
    fun {ε c} hε hc T hT => ?_⟩
  have hc0 : 0 < c := by linarith only [hc0B, hc, (by norm_num : (0 : ℝ) < 32 ^ 4)]
  obtain ⟨-, hbd⟩ := hB hε hc
  have hT0 : 0 < T := by linarith only [hT]
  have hpt : ∀ τ ∈ Ioi T, ‖(concreteEdgeAmpK kind) K4 c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) τ‖ ≤
      (CB * (Nat.factorial 12 * Real.exp 1)) * Real.exp (-τ) := by
    intro τ (hτ : T < τ)
    have hτ0 : 0 < τ := lt_trans hT0 hτ
    have hτ1 : 1 ≤ τ := le_trans hT hτ.le
    set L1 := (fctWarpL1K kind) h ε c
    set α := (fctWarpAlphaK kind) h ε c
    have hI_eq : ‖(fctWarpIntegrandK kind) K4 ε c L1 α τ‖ = ‖(warpAmpBaseK kind) K4 ε c L1 α τ‖ := by
      rw [(fctWarpIntegrand_eq_edgePhiK kind), norm_mul, show ‖Complex.exp (Complex.I * ((c * edgePhi L1 τ : ℝ) : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], one_mul]
    have hI_eq2 : ‖(fctWarpIntegrandK kind) K4 ε c L1 α τ‖ = ‖(concreteEdgeAmpK kind) K4 c L1 α τ‖ := by
      rw [(fctWarpIntegrandK_eq_edge kind) hε hc0 hτ0, norm_mul, show ‖Complex.exp (Complex.I * ((c * (concretePhiTildeK kind) K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], one_mul]
    rw [← hI_eq2, hI_eq]
    refine (hbd hτ0).1.trans ?_
    have hq : τ ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by norm_num)
    have hfac : (1 + τ) ^ 12 ≤ (Nat.factorial 12 : ℝ) * Real.exp (1 + τ) := by
      have := Real.pow_div_factorial_le_exp (1 + τ) (by linarith) 12
      rw [div_le_iff₀ (by positivity)] at this
      linarith only [this]
    have hexp : Real.exp (1 + τ) * Real.exp (-(π * τ)) ≤ Real.exp 1 * Real.exp (-τ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [Real.pi_gt_three, hτ0]
    calc CB * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ 12 * Real.exp (-(π * τ)) ≤
          CB * 1 * ((Nat.factorial 12 : ℝ) * Real.exp (1 + τ)) * Real.exp (-(π * τ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hq hCB0) hfac (by positivity) (by positivity)
      _ = CB * (Nat.factorial 12 : ℝ) * (Real.exp (1 + τ) * Real.exp (-(π * τ))) := by ring
      _ ≤ CB * (Nat.factorial 12 : ℝ) * (Real.exp 1 * Real.exp (-τ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (CB * (Nat.factorial 12 * Real.exp 1)) * Real.exp (-τ) := by ring
  have hint : IntegrableOn (fun τ : ℝ => (CB * (Nat.factorial 12 * Real.exp 1)) * Real.exp (-τ)) (Ioi T) :=
    (integrableOn_exp_neg_Ioi T).const_mul _
  calc ∫ τ in Ioi T, ‖(concreteEdgeAmpK kind) K4 c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) τ‖
      ≤ ∫ τ in Ioi T, (CB * (Nat.factorial 12 * Real.exp 1)) * Real.exp (-τ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
    _ = (CB * (Nat.factorial 12 * Real.exp 1)) * Real.exp (-T) := by
        rw [integral_const_mul, integral_exp_neg_Ioi]



/-- `fct:warp-asymp` (4): `∫_T^∞ ‖a‖ ≤ C e^{-T}` for the edge amplitude `a` of the zero pair, `T ≥ 1`, `c ≥ c₀`. -/
lemma farTail {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ {ε c : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → ∀ T : ℝ, 1 ≤ T →
      ∫ τ in Ioi T, ‖concreteEdgeAmp K4 c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) τ‖ ≤ C * Real.exp (-T) :=
  farTailK StripKernelChoice.star hK4 h


/-- info: 'FormalResearch.SignUncertainty.farTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farTail
end FormalResearch.SignUncertainty
