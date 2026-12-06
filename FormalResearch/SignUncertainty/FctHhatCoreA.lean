/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatSaddle
public import FormalResearch.SignUncertainty.FctHhatLeft
public import FormalResearch.SignUncertainty.FctHhatRight
public import FormalResearch.SignUncertainty.FctWarpMacCoreA

/-!
# The `ĥ` macroscopic band, regime A: the lower bound on `Re J_L` (`fct:hhat-mac`; component (D) of `main_ce`)

`hhatCoreA`: for `3 δ_L ≤ L ≤ R̃(s_m)` (`s_m` a small absolute constant, `R̃ = farRt .ce`) there is a saddle `s ∈ [τ₁, s_m]`, `R̃(s) = L`, and
`Re J_L ≥ √π (cu)^{-1/2} e^{-u} (1 - (5π²/96) c (cu)^{-3}) - M_saddle - C ((cu)^{-1/2}(c⁻¹ + (cu)^{-2}) + c^{-3/2})`,
`J_L = hhatPhaseInt`, `u = L - θ₁⁻ / c`, `M_saddle` the modulus bound of `hhatSaddle`.  The proof splits `J_L = I_ρ + I_L + I_R` by the partition of
unity `ρ + cutL + cutR = 1` and bounds the pieces by `hhatSaddle`, `hhatLeft`, `hhatRight` (the `ĥ` instance of `macCoreA`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 800000 in
theorem hhatCoreA {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) (KL : ℝ) (_hKL : 0 ≤ KL) :
    ∃ C sm c₀ K K' K'' : ℝ, 0 ≤ C ∧ 0 < sm ∧ sm ≤ 1 / 10 ∧ 1048576 ≤ c₀ ∧ 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ K'' ∧
      ∀ {c L1 α L u sa : ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) →
        |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 3 / 4 * physDelta c ≤ L → c ^ (-(1 / 4 : ℝ)) ≤ 2 * sa → sa ≤ sm →
        L ≤ farRt StripKernelChoice.ce K4 (-1) c α sa → u = L - ctTheta1 (-1) / c →
        ∃ s μ : ℝ, c ^ (-(1 / 4 : ℝ)) ≤ 2 * s ∧ s ≤ sa ∧ L = farRt StripKernelChoice.ce K4 (-1) c α s ∧
          μ = c * s ^ 2 * deriv (farRt StripKernelChoice.ce K4 (-1) c α) s ∧ π ^ 2 * c * s ^ 3 / 16 ≤ μ ∧
          π ^ 2 * s ^ 2 / 24 ≤ L ∧ L ≤ π ^ 2 * s ^ 2 / 8 ∧ |L - π ^ 2 * s ^ 2 / 12| ≤ 1 * s ^ 2 ∧
          Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) -
            s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / μ) *
              (1 - 5 / (2 * μ ^ 2) +
                K * ((s ^ 4 + (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 / s)) / L +
                    (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹)) / μ ^ 2 +
                K' / μ ^ 4 + K'' * (c⁻¹ * s ^ 2 + (c * s)⁻¹) / μ) -
            C * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ))) ≤
          (hhatPhaseInt K4 c L1 α L).re := by
  obtain ⟨sA, cA, w₁, K, K', K'', Kρ, hsA0, hsA1, hcA16, hw₁, hK0, hK'0, hK''0, hKρ0, hsad⟩ :=
    hhatSaddle hK4 h 1 one_pos
  set w : ℝ := min w₁ (1 / 48) with hw
  have hw0 : 0 < w := lt_min hw₁ (by norm_num)
  have hw1 : w ≤ 1 / 48 := min_le_right _ _
  have hww : w ≤ w₁ := min_le_left _ _
  obtain ⟨CL, sBL, cL, hCL0, hsBL0, hsBL1, hcL, hleft⟩ := hhatLeft hK4 h w hw0 hw1 Kρ hKρ0 KL
  obtain ⟨CR, sBR, cR, hCR0, hsBR0, hsBR1, hcR16, hright⟩ := hhatRight hK4 h w hw0 hw1 Kρ hKρ0 KL
  obtain ⟨cS, hcS16, hexist⟩ := saddle_exists StripKernelChoice.ce K4 hK4
  obtain ⟨cI, hcI16, hint⟩ := hhatPhaseInt_integrable hK4 h KL
  obtain ⟨cU, hcU, hupos⟩ := mac_u_pos
  have hsm0 : 0 < min sA (min sBL sBR) := lt_min hsA0 (lt_min hsBL0 hsBR0)
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := min sA (min sBL sBR)) (by norm_num) hsm0
  refine ⟨CL + CR, min sA (min sBL sBR), max (max (max cA cL) (max cR cS)) (max (max cI cU) M1), K, K', K'', by positivity, hsm0,
    (min_le_left _ _).trans hsA1, ?_, hK0, hK'0, hK''0, ?_⟩
  · exact hcL.trans ((le_max_right cA cL).trans ((le_max_left _ (max cR cS)).trans (le_max_left _ (max (max cI cU) M1))))
  intro c L1 α L u sa hc hadm hL1 hα hL3 hτsa hsasm hLs hu
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcAc, hcLc⟩, hcRc, hcSc⟩, ⟨hcIc, hcUc⟩, hM1c⟩ := hc
  have hc0 : 0 < c := by linarith only [hcA16, hcAc]
  set sm : ℝ := min sA (min sBL sBR) with hsmdef
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  obtain ⟨s, ⟨hτs', hssa⟩, hsL, -⟩ := hexist (Or.inr rfl) hcSc hα hτsa hLs hL3
  have hτs : c ^ (-(1 / 4 : ℝ)) ≤ 2 * s := by linarith only [hτs']
  have hssm : s ≤ sm := hssa.trans hsasm
  have hsA : s ≤ sA := hssm.trans (min_le_left _ _)
  have hsBL : s ≤ sBL := hssm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsBR : s ≤ sBR := hssm.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hL24, hL8, hL12, ρ, μ, hρcd, hρ01, hρ0, hρ1, hρb, hμ, hμ16, hbd⟩ :=
    hsad hcAc hadm hα hτs hsA
  have hL' : L = farRt StripKernelChoice.ce K4 (-1) c α s := hsL.symm
  rw [hsL] at hL24 hL8 hL12 hbd
  have hρw : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1 := by
    intro τ hτ
    apply hρ1
    have hs0 : 0 ≤ s := by have := Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ)); linarith only [hτs, this]
    exact hτ.trans (mul_le_mul_of_nonneg_right hww hs0)
  have hhL := hleft hadm hcLc hL1 hα hτs hsBL hL' hL3 hu hρcd hρ01 hρw hρ0 hρb
  have hhR := hright hcRc hadm hL1 hα hτs hsBR hL' hρcd hρ01 hρw hρ0 hρb
  have hs0 : 0 < s := by have := Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ)); linarith only [hτs, this]
  have hfint := hint (L := L) hcIc hadm hL1 hα
  have hcLc' := cutL_contDiff hρcd hw0 hs0 hρw
  have hcRc' := cutR_contDiff hρcd hw0 hs0 hρw
  have hLabs : ∀ τ, |cutL s ρ τ| ≤ 1 := fun τ => by
    unfold cutL
    split_ifs
    · rw [abs_le]; constructor <;> linarith [(hρ01 τ).1, (hρ01 τ).2]
    · simp
  have hRabs : ∀ τ, |cutR s ρ τ| ≤ 1 := fun τ => by
    unfold cutR
    split_ifs
    · simp
    · rw [abs_le]; constructor <;> linarith [(hρ01 τ).1, (hρ01 τ).2]
  have hρabs : ∀ τ, |ρ τ| ≤ 1 := fun τ => by
    rw [abs_le]; constructor <;> linarith [(hρ01 τ).1, (hρ01 τ).2]
  have hsplit := phaseInt_split hfint hρcd.continuous hcLc'.continuous hcRc'.continuous hρabs hLabs hRabs
    (cutL_add_cutR s ρ)
  -- real parts
  set X : ℝ := Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) with hX
  set Iρ : ℂ := ∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ) with hIρ
  set IL : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ) with hIL
  set IR : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ) with hIR
  have hJ : hhatPhaseInt K4 c L1 α L = Iρ + IL + IR := hsplit
  have hre : (hhatPhaseInt K4 c L1 α L).re = Iρ.re + IL.re + IR.re := by
    rw [hJ, Complex.add_re, Complex.add_re]
  have hρre : -‖Iρ‖ ≤ Iρ.re := by
    have := Complex.abs_re_le_norm Iρ
    linarith only [(abs_le.mp this).1]
  have hRre : -‖IR‖ ≤ IR.re := by
    have := Complex.abs_re_le_norm IR
    linarith only [(abs_le.mp this).1]
  have hLre : X - CL * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) ≤ IL.re := by
    have := (abs_le.mp hhL).1
    linarith only [this]
  have hRbd : ‖IR‖ ≤ CR * c ^ (-(3 / 2 : ℝ)) := hhR
  refine ⟨s, μ, hτs, hssa, hL', hμ, hμ16, hL24, hL8, ?_, ?_⟩
  · exact hL12
  · rw [hre]
    have hu0 : 0 < u := by rw [hu]; exact hupos (Or.inr rfl) hcUc hL3
    have h3 : (CL + CR) * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ))) =
        CL * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + CR * c ^ (-(3 / 2 : ℝ)) +
          (CR * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + CL * c ^ (-(3 / 2 : ℝ))) := by ring
    have h4 : 0 ≤ CR * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + CL * c ^ (-(3 / 2 : ℝ)) := by
      have hc1 : 0 ≤ c⁻¹ + ((c * u) ^ 2)⁻¹ := by positivity
      have : 0 ≤ (c * u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (mul_pos hc0 hu0).le _
      positivity
    linarith only [hρre, hRre, hLre, hRbd, hbd, h3, h4]


/-- info: 'FormalResearch.SignUncertainty.hhatCoreA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatCoreA

end FormalResearch.SignUncertainty
