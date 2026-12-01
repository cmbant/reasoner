/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctMainHankel
public import FormalResearch.SignUncertainty.FctWarpWinPos
public import FormalResearch.SignUncertainty.FctPhysMidPos
public import FormalResearch.SignUncertainty.FctPhysMacPos
public import FormalResearch.SignUncertainty.FctPhysFarPos
public import FormalResearch.SignUncertainty.FctPhysSplit
public import FormalResearch.SignUncertainty.FctTotSplit
public import FormalResearch.SignUncertainty.FctWarpFarFinal
public import FormalResearch.SignUncertainty.FctWarpMacGlue

/-!
# `fct:physical-positive`: assembly over the four bands

Paper I, `fct:physical-positive`.  For `K₄ = K4z` (the constant of `fct_physical_mid_pos`), `K_fl` from the floor of
`normDensity_ctWfl_floor`, and `K₀, K₁` large, the density of `W̃_c^ε` is nonnegative on
`Δ ≥ T₁ + (2K_d/β₁) c^{-3/4}`.  The four bands in `L = log(π² Δ / c)` are:

* Airy window `L ≤ S_w c^{-2/3}` (`fct_physical_win_pos`, proved);
* middle band `S_w c^{-2/3} ≤ L ≤ 3δ_L` (`fct_physical_mid_pos`, proved);
* macroscopic band `3δ_L ≤ L ≤ ¼ log c` (`fct_physical_mac_pos`) and far band `L ≥ ¼ log c` (`fct_physical_far_pos`),
  proved from the stationary-phase lower bounds `FctWarpMacStmt` (proved, `fctWarpMacStmt_proved`) and `FctWarpFarStmt` (proved,
  `fctWarpFar_proved`) of `fct:warp-asymp` (3)-(4) for the pure warp main density `h_warp / N_c = warpMainNoRightDensity`; the edge tails
  are the proved `warpRightTailDensity_large_bound`, `warpLeftTailDensity_far_bound`; `K₁` is taken above the far-band threshold, which
  absorbs the floor-scale left tail.

Class: proved (unconditional).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **`fct:physical-positive`**: there is a datum `K₄` for which the five-term density is positive
on `L ≥ L_T`. -/
theorem physical_positive_exists :
    ∃ I : FctMainHankelInputs, I.PhysicalPositive := by
  obtain ⟨K4z, hK4z1, hz⟩ := fct_physical_mid_pos fctChi_isCutoff
  let I : FctMainHankelInputs := ⟨K4z, hK4z1⟩
  refine ⟨I, ?_⟩
  have h : FctWarpSolveStmt K4z := fctWarpSolve_uncond hK4z1
  obtain ⟨Kfl, hKfl, hflU⟩ := normDensity_ctWfl_floor
  obtain ⟨cfl, c_fl, hcfl, hc8, hfl⟩ := hflU 1 le_rfl
  have hfl_floor : ∃ cfl c_fl : ℝ, 0 < cfl ∧ 8 ≤ c_fl ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c_fl ≤ c →
      ∀ ξ : ℝ, 0 < ξ → -(1 : ℝ) ≤ hbS c ξ →
        1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWfl Kfl ε c) c ξ :=
    ⟨cfl, c_fl, hcfl, hc8, fun ε c hε hc ξ hξ hU => (hfl ε c hε hc ξ hξ hU).1⟩
  obtain ⟨Sw_mid, hSwm, K0_mid, hK0m1, hmid⟩ := hz le_rfl h hKfl hfl_floor
  have Hmac : FctWarpMacStmt h := fctWarpMacStmt_proved hK4z1 h
  have Hfar : FctWarpFarStmt h := fctWarpFar_proved hK4z1 h
  obtain ⟨K1mac, hK1mac, hmac⟩ := fct_physical_mac_pos fctChi_isCutoff hK4z1 h Hmac hKfl hfl_floor
  obtain ⟨K0_win, hK0w, hwin⟩ := fct_physical_win_pos fctChi_isCutoff hK4z1 h
    (Sw := max 1000 Sw_mid) (le_max_left _ _) hKfl hfl_floor
  let K0 : ℝ := max (max K0_win K0_mid) 1
  obtain ⟨K1far, hK1far, hfar⟩ := fct_physical_far_pos fctChi_isCutoff hK4z1 h Hfar hKfl hfl_floor
  let K1 : ℝ := max (max K1mac K1far) 1
  have hK0pos : 0 < K0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK1pos : 0 < K1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Kfl, K0, K1, hKfl, hK0pos, hK1pos, fun Kd hKd => ?_⟩
  obtain ⟨c_win, hcw15, hwin'⟩ := hwin (K0 := K0) (K1 := K1) (Kd := Kd)
    ((le_max_left _ _).trans (le_max_left _ _)) hK1pos.le hKd
  obtain ⟨c_mid, hcm15, hmid'⟩ := hmid (K0 := K0) (K1 := K1) (Kd := Kd)
    ((le_max_right _ _).trans (le_max_left _ _)) hK1pos.le hKd
  obtain ⟨c_mac, hcmac15, hmac'⟩ := hmac (K0 := K0) (K1 := K1) (Kd := Kd) hK0pos.le
    ((le_max_left _ _).trans (le_max_left _ _)) hKd
  obtain ⟨c_far, hcf15, hfar'⟩ := hfar (K0 := K0) (K1 := K1) (Kd := Kd) hK0pos.le
    ((le_max_right _ _).trans (le_max_left _ _)) hKd
  obtain ⟨c_adm, hcadm15, hadm⟩ := phys_tot_adm fctChi_isCutoff hK4z1 h hKfl (K1 := K1) hK1pos.le
  refine ⟨max (max (max c_win c_mid) (max c_mac c_far)) c_adm, fun ε c hε hc Δ hΔ => ?_⟩
  have hc_win : c_win ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hc)
  have hc_mid : c_mid ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hc)
  have hc_mac : c_mac ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hc)
  have hc_far : c_far ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hc)
  have hc_adm : c_adm ≤ c := le_trans (le_max_right _ _) hc
  have hc0 : (0 : ℝ) < c := by linarith only [hcw15, hc_win]
  have hT1_pos : 0 < fctWarpT1 h ε c := by unfold fctWarpT1; positivity
  have hgap_pos : 0 < 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    have := hankelBeta1_pos
    positivity
  have hΔpos : 0 < Δ := by linarith only [hT1_pos, hgap_pos, hΔ]
  have hξ : 0 < Δ / c := div_pos hΔpos hc0
  have hnd : 0 ≤ normDensity (ctWtot (fctPhiHat h) (fctDcomp K4z (fctWarpAlpha h))
      (fctBphys fctChi K4z (fctWarpT1 h) (fctWarpAlpha h) (fctNc h)) ε c Kfl K0 K1 Kd) c (Δ / c) := by
    show 0 ≤ normDensity (ctWtot (fctPhiHat h) (fctDcomp K4z (fctWarpAlpha h))
      (fun ε c K1 => physBump fctChi (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4z
        (physOscDatum StripKernelChoice.star K4z (fctWarpT1 h) (fctWarpAlpha h) ε c)
        (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
      ε c Kfl K0 K1 Kd) c (Δ / c)
    set L := Real.log (π ^ 2 * Δ / c) with hL
    by_cases h1 : L ≤ (max 1000 Sw_mid) * c ^ (-(2 / 3 : ℝ))
    · exact hwin' hε hc_win hΔ h1
    replace h1 := not_le.mp h1
    have hSwle : Sw_mid * c ^ (-(2 / 3 : ℝ)) ≤ L := by
      have : Sw_mid * c ^ (-(2 / 3 : ℝ)) ≤ (max 1000 Sw_mid) * c ^ (-(2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith only [this, h1]
    by_cases h2 : L ≤ 3 * physDelta c
    · exact hmid' hε hc_mid hΔ hSwle h2
    replace h2 := not_le.mp h2
    by_cases h3 : L ≤ 1 / 4 * Real.log c
    · exact hmac' hε hc_mac hΔ h2.le h3
    replace h3 := not_le.mp h3
    exact hfar' hε hc_far hΔ h3.le
  have hadm' := hadm (K0 := K0) (Kd := Kd) (ε := ε) (c := c) hε (by linarith only [hcadm15, hc_adm])
  have := (nonneg_admissF_iff_normDensity (by linarith only [hcw15, hc_win]) hξ hadm').2 hnd
  rwa [mul_div_cancel₀ _ hc0.ne'] at this

/-- info: 'FormalResearch.SignUncertainty.physical_positive_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_positive_exists

/-- **`fct:main-hankel`** (Paper I, `constant_terms_five.tex`, Theorem FCT.1), unconditional: there are `C₊ > 0` and `c₀` with
`T_c^ε ≤ Δ₅^ε(c) + C₊ c^{-3/4}` for `ε = ±1` and every real `c ≥ c₀`.  Assembled from `physical_positive_exists`
(`fct:physical-positive`) and `fct_main_hankel_of_positive`. -/
theorem fct_main_hankel :
    ∃ Cp c₀ : ℝ, 0 < Cp ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      hankelT ε c ≤ ctDelta5 ε c + Cp * c ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨I, hI⟩ := physical_positive_exists
  exact fct_main_hankel_of_positive I hI

/-- info: 'FormalResearch.SignUncertainty.fct_main_hankel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_main_hankel

end FormalResearch.SignUncertainty
