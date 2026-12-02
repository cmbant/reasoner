/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarFinal
public import FormalResearch.SignUncertainty.FctWarpMacBAsm3
public import FormalResearch.SignUncertainty.FctWarpMacBId6
public import FormalResearch.SignUncertainty.FctWarpMacStmtA

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the lower bound in the statement's form

`macStmtB`: for every `τ_a ∈ (0, 1/8]` there are `C, c₀` such that for `R(τ_a) ≤ L ≤ ¼ log c` the conclusion of `FctWarpMacStmt`
holds (`L = log(π² ξ)`).  It combines the phase-integral bound `bCore`, the identification of the saddle modulus with
`physOscDatum` (`macB_ratio`), the decay of the datum (`macB_T`) and the assembly `mac_assembleB`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Real
open scoped Real
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 6400000 in
theorem macStmtBK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) (hNcB : FctNcBoundsStmtK kind h) (hMain : FctWarpMainStmtK kind h) {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧
      ∀ {ε c ξ : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < ξ →
        farRK kind K4 ε c (fctWarpAlphaK kind h ε c) τa ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
        c⁻¹ * (fctNinvK kind h ε c) * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
            (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c) (Real.log (π ^ 2 * ξ)) -
              physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c (Real.log (π ^ 2 * ξ))) -
          C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) *
            (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ))) ≤
          warpMainNoRightDensityK kind h ε c ξ := by
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre kind hK4 h hNcB hMain
  obtain ⟨cN, hNinv⟩ := fctNinvK_half_two kind (fctDescent_uncondK kind hK4 h)
  obtain ⟨Cb, cb, q, hCb, hcb64, hq, hbcore⟩ := bCore kind hK4 hτa hτa8
  obtain ⟨Kη, cr, hKη, hcr16, hratio⟩ := macB_ratio kind hK4 hτa
  obtain ⟨KT, cT, hKT, hcT16, hTb⟩ := macB_T kind hK4 hτa
  obtain ⟨C0, c1, hC0, hc116, hsub⟩ := uctM_sub_u kind hK4 hτa
  obtain ⟨cB, hcB16, hbasic⟩ := mac_basic kind K4 hK4 KL
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have hm0 : 0 < uctM τa := uctM_pos hτa
  set L0 : ℝ := uctM τa / 4 with hL0
  have hL00 : 0 < L0 := by positivity
  have hA : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  have hαA : uctAlphaFl = |uctCAi| * (π * Real.sqrt π) / 12 := farConst.symm
  have hα0 : 0 < uctAlphaFl := uctAlphaFl_pos
  set κ : ℝ := Real.sqrt L0 / (2 * π) with hκdef
  have hκ : 0 < κ := by have := Real.pi_pos; positivity
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := L0 / 6) (by norm_num) (by positivity)
  set Cp : ℝ := (4 * |uctCAi| * Cb / π * (3 + 8 / (Real.sqrt L0) ^ 2 + 3 + 1 / κ) + 8 * Kη * KT +
          10 * π ^ 2 / 3 * KT / (Real.sqrt L0) ^ 6) / uctAlphaFl with hCp
  have hCp0 : 0 ≤ Cp := by
    have := Real.pi_pos
    rw [hCp]; positivity
  refine ⟨Cp, max (max (max (max cP cb) (max cr cT)) (max (max c1 cB) (max M1 (4 * (|Kθ| + C0 + 1) / L0 + 1)))) cN, hCp0, ?_, ?_⟩
  · refine le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left ?_)))
    linarith only [hcP16]
  intro ε c ξ hε hc hξ hLa hLb
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcP, hcb⟩, ⟨hcr, hcT⟩⟩, ⟨⟨hc1', hcB⟩, ⟨hcM1, hcK⟩⟩⟩, hcN⟩ := hc
  have hc16 : 16 ≤ c := by linarith only [hcb64, hcb]
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  obtain ⟨hL1b, hαb, hphys, -, -, hred⟩ := hP hε hcP hξ
  obtain ⟨hNh, hn2⟩ := hNinv ε c hε hcN
  have hNpos : 0 < fctNinvK kind h ε c := by linarith only [hNh]
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  set L1 : ℝ := fctWarpL1K kind h ε c with hL1def
  set α : ℝ := fctWarpAlphaK kind h ε c with hαdef
  obtain ⟨hτD, hK4t, hL13, hα2⟩ := hbasic hcB hL1b hαb
  have hZ : Zp kind K4 ε c α := ⟨hK4, kindEps_disj kind hε, hc16, hτD, hK4t, hαb⟩
  obtain ⟨s, hτs, hs2c, hsL, -, -, -, hcore⟩ := hbcore hZ hcb hL13 hLa hLb
  set u : ℝ := L - ctTheta1 ε / c with hu
  obtain ⟨hu2, hs1, hs2, hQ⟩ := hratio hZ hcr hL13 hτs hs2c hsL
  have hs0 : 0 < s := lt_of_lt_of_le hτa hτs
  -- sizes
  have hcθ : |Kθ| / c ≤ L0 / 4 := by
    rw [div_le_iff₀ hc0]
    have : 4 * (|Kθ| + C0 + 1) / L0 < c := by linarith only [hcK]
    rw [div_lt_iff₀ hL00] at this
    nlinarith only [this, abs_nonneg Kθ, hC0]
  have hcC : C0 / c ≤ L0 / 4 := by
    rw [div_le_iff₀ hc0]
    have : 4 * (|Kθ| + C0 + 1) / L0 < c := by linarith only [hcK]
    rw [div_lt_iff₀ hL00] at this
    nlinarith only [this, abs_nonneg Kθ, hC0]
  have hθ : |ctTheta1 ε / c| ≤ |Kθ| / c := by
    rw [abs_div, abs_of_pos hc0]
    exact div_le_div_of_nonneg_right ((hKθ ε).trans (le_abs_self _)) hc0.le
  have hLu : L0 ≤ L := by
    have h1 := (abs_le.mp hθ).1
    have : uctM τa / 2 ≤ L - ctTheta1 ε / c := hu2
    have h2 : L = u + ctTheta1 ε / c := by rw [hu]; ring
    linarith only [h2, this, h1, hcθ, hL0, hm0]
  have hLpos : 0 < L := lt_of_lt_of_le hL00 hLu
  have hu_half : L / 2 ≤ u := by
    have h1 := (abs_le.mp hθ).2
    rw [hu]; linarith only [h1, hcθ, hLu, hL00]
  have hc12 : 3 * c ^ (-(1 / 2 : ℝ)) ≤ L0 / 2 := by
    have := hM1 c hcM1
    linarith only [this]
  have hm : L / 2 ≤ L - L1 := by
    have h1 := (abs_le.mp hL13).2
    linarith only [h1, hc12, hLu]
  have hwarp := hred (by intro hh; linarith only [hh, hm, hLpos])
  -- the lower bound of s
  have hs_lb : κ * Real.sqrt L ≤ s := by
    have hmd := hsub hZ hc1' hτs hsL
    have h3 := uctM_le_linear hs0
    have h4 := (abs_le.mp hmd).1
    -- u ≤ π s/2 + C0/c
    have hu_le : u ≤ π * s / 2 + C0 / c := by linarith only [h4, h3]
    have hu_L : L / 2 ≤ π * s / 2 + C0 / c := hu_half.trans hu_le
    have hLs : L0 / 2 ≤ L / 2 := by linarith only [hLu]
    have hpis : L / 4 ≤ π * s / 2 := by linarith only [hu_L, hcC, hLs]
    have hpi := Real.pi_pos
    have hsL' : L / (2 * π) ≤ s := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hpis]
    have hLL : Real.sqrt L0 * Real.sqrt L ≤ L := by
      rw [← Real.sqrt_mul hL00.le]
      calc Real.sqrt (L0 * L) ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith only [hLu, hL00])
        _ = L := Real.sqrt_mul_self hLpos.le
    calc κ * Real.sqrt L = Real.sqrt L0 * Real.sqrt L / (2 * π) := by rw [hκdef]; ring
      _ ≤ L / (2 * π) := div_le_div_of_nonneg_right hLL (by positivity)
      _ ≤ s := hsL'
  have hu0 : 0 < u := by linarith only [hu_half, hLpos]
  -- the datum
  have hτa2 : τa / 2 ≤ tau0 u := by linarith only [hs1, hτs, hτa]
  obtain ⟨hT0, hT⟩ := hTb hZ hcT hL13 hu0 hτa2
  set T : ℝ := FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
    ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ with hTdef
  have hT' : (1 + s) ^ 2 * Real.sqrt u * T ≤ KT := by
    refine le_trans ?_ hT
    have h1 : (1 + s) ^ 2 ≤ (1 + 2 * tau0 u) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hs1]) 2
    have h2 : 0 ≤ Real.sqrt u * T := mul_nonneg (Real.sqrt_nonneg _) hT0
    nlinarith only [mul_le_mul_of_nonneg_right h1 h2]
  have hass := mac_assembleB (c := c) (n := fctNinvK kind h ε c) (A := |uctCAi|) (α := uctAlphaFl) (L := L) (L1 := L1)
    (u := u) (s := s) (Cm := Cb) (η := Kη) (KT := KT) (κ := κ) (L0 := L0) (T := T)
    (Qs := Real.sqrt (2 * π / (c * deriv (farRK kind K4 ε c α) s)) * ‖concreteEdgeAmpK kind K4 c L1 α s‖)
    (R := (warpPhaseIntegralK kind K4 ε c L1 α L).re) (warp := warpMainNoRightDensityK kind h ε c ξ)
    hc16 hA hαA hα0 hNpos hn2 hL00 hLu hLb hm hu_half hwarp hcore hCb hKη hκ hs_lb hQ hT0 hT'
  have hu0' : 0 < u := hu0
  have eγ : physGamma c (physShift ε c) L = 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    unfold physGamma physShift
    change 1 - 5 * π ^ 2 / 96 * c⁻¹ ^ 2 * u ^ (-3 : ℝ) = _
    rw [Real.rpow_neg hu0'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have eF : physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c) L =
      u / (L - L1) * (uctAlphaFl * u ^ (-(3 / 2 : ℝ))) := by
    unfold physF physShift uctIfl
    rw [hphys]
  have eO : physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c L = T / (L - L1) := by
    unfold physOscDatum physOsc physShift
    rw [hphys]
  rw [eγ, eF, eO]
  unfold uctIfl
  exact hass

/-- info: 'FormalResearch.SignUncertainty.macStmtBK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macStmtBK

/-- **Regime B of the macroscopic band, star kernel** (`macStmtBK` at `.star`). -/
theorem macStmtB {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.star K4) {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧
      ∀ {ε c ξ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
        farRK StripKernelChoice.star K4 ε c (fctWarpAlphaK StripKernelChoice.star h ε c) τa ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ 1 / 4 * Real.log c →
        c⁻¹ * (1 / fctNcK StripKernelChoice.star h ε c) * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
            (physF (physShift ε c) (physL1 (fctWarpT1K StripKernelChoice.star h) ε c) (Real.log (π ^ 2 * ξ)) -
              physOscDatum StripKernelChoice.star K4 (fctWarpT1K StripKernelChoice.star h) (fctWarpAlphaK StripKernelChoice.star h) ε c (Real.log (π ^ 2 * ξ))) -
          C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) *
            (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ))) ≤
          warpMainNoRightDensityK StripKernelChoice.star h ε c ξ := by
  obtain ⟨C, c₀, h1, h2, hmain⟩ := macStmtBK .star hK4 h (fctNcBoundsK_star hK4 h) (warpMainK_star hK4 h) hτa hτa8
  refine ⟨C, c₀, h1, h2, fun {ε c ξ} hε hc hξ hL hLs => ?_⟩
  have := hmain (ε := ε) (c := c) (ξ := ξ) hε hc hξ hL hLs
  rw [fctNinvK_star h ε c] at this
  exact this

end FormalResearch.SignUncertainty
