/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarFinal
public import FormalResearch.SignUncertainty.FctWarpFarReduce
public import FormalResearch.SignUncertainty.FctWarpSplitErrors
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete

/-!
# Macroscopic band `fct:warp-asymp` (3): sizes of the zero pair and the reduction

`macPre`: for `K₄ ≥ 1` and `h : FctWarpSolveStmt K₄` there are `K_L`, `c₀` with, for `c ≥ c₀`,
`|L₁| ≤ K_L c^{-2/3}`, `|α| ≤ (c^{-1/4})²`, `physL1 = L₁`, `1/2 ≤ N_c`, `1/N_c ≤ 2`, and, for `L = log(π²ξ) ≠ L₁`, the reduction
`h_warp/N_c = (1/N_c)(|C_Ai| c^{-5/6}/(L - L₁)) (c^{1/3}/π) Re J_L`.

Class: proved.
-/

@[expose] public section

open Real Filter Set
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD

theorem macPre (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK kind K4)
    (hNcB : FctNcBoundsStmtK kind h) (hMain : FctWarpMainStmtK kind h) :
    ∃ KL c₀ : ℝ, 0 ≤ KL ∧ 16 ≤ c₀ ∧ ∀ {ε c ξ : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < ξ →
      |fctWarpL1K kind h ε c| ≤ KL * c ^ (-(2 / 3 : ℝ)) ∧ |fctWarpAlphaK kind h ε c| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 ∧
      FctSym.physL1 (fctWarpT1K kind h) ε c = fctWarpL1K kind h ε c ∧ 0 < fctNcK kind h ε c ∧ 1 / fctNcK kind h ε c ≤ 2 ∧
      (Real.log (π ^ 2 * ξ) ≠ fctWarpL1K kind h ε c →
        warpMainNoRightDensityK kind h ε c ξ =
          (1 / fctNcK kind h ε c) * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) / (Real.log (π ^ 2 * ξ) - fctWarpL1K kind h ε c)) *
            ((c ^ (1 / 3 : ℝ) / π) *
              (warpPhaseIntegralK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (Real.log (π ^ 2 * ξ))).re)) := by
  obtain ⟨c₂, hc₂8, hred⟩ := hMain
  obtain ⟨c₃, hc₃1, hNc⟩ := hNcB
  obtain ⟨Cz, cz, hz⟩ := fctWarpZeroK_of_solve kind h
  obtain ⟨KL, cL, -, hL1b⟩ := FctSym.physL1_leK kind (fctWarpT1K kind h) ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).1⟩
  have hSz : 0 < |Cz| + |KL| + 1 := by positivity
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 6 : ℝ)) (η := 1 / (|Cz| + |KL| + 1)) (by norm_num)
    (by positivity)
  refine ⟨|KL|, max (max c₂ c₃) (max (max cz cL) (max M1 16)), abs_nonneg _,
    ?_, fun {ε c ξ} hε hc hξ => ?_⟩
  · exact (le_max_right M1 16).trans ((le_max_right _ _).trans (le_max_right _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc2, hc3⟩, ⟨hcz, hcL⟩, hcM, hc16⟩ := hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hcq : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hc23 : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hτc2 : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL1eq : FctSym.physL1 (fctWarpT1K kind h) ε c = fctWarpL1K kind h ε c := by
    unfold FctSym.physL1
    exact physL1_fctWarpT1K kind h hc0
  have hF12 := hM1 c hcM
  have hL1b' : |fctWarpL1K kind h ε c| ≤ |KL| * c ^ (-(2 / 3 : ℝ)) := by
    have := hL1b ε c hε hcL
    rw [hL1eq] at this
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hc0.le _)
  have hα1 : |fctWarpAlphaK kind h ε c| ≤ c ^ (-(1 / 2 : ℝ)) := by
    have h1 := (hz ε c hε hcz).2
    refine h1.trans ?_
    rw [hc23]
    have h2 : Cz * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ))) ≤
        |Cz| * (c ^ (-(1 / 2 : ℝ)) * (1 / (|Cz| + |KL| + 1))) :=
      mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hF12 hcq) (by positivity) (abs_nonneg _)
    refine h2.trans ?_
    have h3 : |Cz| * (1 / (|Cz| + |KL| + 1)) ≤ 1 := by
      rw [← div_eq_mul_one_div, div_le_one hSz]; linarith only [abs_nonneg KL]
    nlinarith only [h3, hcq]
  obtain ⟨hNc1, hNc2⟩ := hNc ε c hε (by linarith only [hc3, hc₃1])
  have hNcpos : 0 < fctNcK kind h ε c := by linarith only [hNc1]
  refine ⟨hL1b', by rw [hτc2]; exact hα1, hL1eq, hNcpos, ?_, fun hne => ?_⟩
  · rw [div_le_iff₀ hNcpos]; linarith only [hNc1]
  · exact (hred ε c ξ hε (by linarith only [hc2, hc₂8]) hξ hne)

/-- info: 'FormalResearch.SignUncertainty.macPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macPre

end FormalResearch.SignUncertainty
