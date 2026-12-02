/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarFinal
public import FormalResearch.SignUncertainty.FctWarpMacCoreA
public import FormalResearch.SignUncertainty.FctWarpMacIdRatio
public import FormalResearch.SignUncertainty.FctWarpMacPre
public import FormalResearch.SignUncertainty.FctWarpMacStmtA1
public import FormalResearch.SignUncertainty.FctWarpMacStmtA3
public import FormalResearch.SignUncertainty.FctWarpMacFarStmt
public import FormalResearch.SignUncertainty.FctVacuumCancelBounds
public import FormalResearch.SignUncertainty.FctRayShift

/-!
# Macroscopic band `fct:warp-asymp` (3), regime A: the lower bound in the statement's form

`macStmtA`: there are `C, c₀, s_a` such that for `3 δ_L ≤ L ≤ R̃(s_a)` the conclusion of `FctWarpMacStmt` holds,
`L = log(π² ξ)`.  It combines the saddle estimate `macCoreA`, the identification of the saddle modulus with
`physOscDatum` (`macRatioA`, `osc_datum_eq`), the bracket estimate `muB_bound` and the pure assembly `mac_assemble`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Real
open scoped Real
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

lemma sqrt2pi_eq {c : ℝ} (hc : 0 < c) :
    Real.sqrt (2 * π / c) = π * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 / π) := by
  have hpi := Real.pi_pos
  have h2 : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg_one]; norm_num
  have : 2 * π / c = (π * c ^ (-(1 / 2 : ℝ))) ^ 2 * (2 / π) := by
    rw [mul_pow, h2]; field_simp
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 6400000 in
theorem macStmtAK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) (hNcB : FctNcBoundsStmtK kind h) (hMain : FctWarpMainStmtK kind h) :
    ∃ C c₀ sa : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ 0 < sa ∧ sa ≤ 1 / 10 ∧
      ∀ {ε c ξ : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < ξ →
        3 * physDelta c ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ farRt kind K4 ε c (fctWarpAlphaK kind h ε c) sa →
        c⁻¹ * fctNinvK kind h ε c * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
            (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c) (Real.log (π ^ 2 * ξ)) -
              physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c (Real.log (π ^ 2 * ξ))) -
          C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) *
            (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ))) ≤
          warpMainNoRightDensityK kind h ε c ξ := by
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre kind hK4 h hNcB hMain
  obtain ⟨cN, hNinv⟩ := fctNinvK_half_two kind (fctDescent_uncondK kind hK4 h)
  obtain ⟨C1, sm, cC, Kk, Kk', Kk'', hC10, hsm0, hsm1, hcC, hKk0, hKk'0, hKk''0, hcore⟩ :=
    macCoreA kind K4 hK4 KL hKL0
  obtain ⟨Cr, sR, cR, hCr0, hsR0, hsR1, hcR16, hratio⟩ := macRatioA kind K4 hK4 KL hKL0
  obtain ⟨Kc, cK, hKc0, hcK16, hcancel⟩ := macCancel kind K4 hK4
  obtain ⟨sZ, Kz, cZ, hsZ0, hsZ1, hKz0, hcZ1, hzeta⟩ := zeta_ratio KL hKL0
  obtain ⟨Kq, hKq0, hquad⟩ := quad_rel
  obtain ⟨z0, Zmax, hz0, hzb⟩ := zBarK_bounds kind
  obtain ⟨τv, hτv0, hvb⟩ := vTotal_bounds kind
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  obtain ⟨cB, hcB16, hbasic⟩ := mac_basic kind K4 hK4 KL
  have hKq1 : 0 < Kq + 1 := by linarith only [hKq0]
  set sa : ℝ := min (min sm sR) (min sZ (1 / (160 * (Kq + 1)))) with hsadef
  have hsa0 : 0 < sa := lt_min (lt_min hsm0 hsR0) (lt_min hsZ0 (by positivity))
  have hsa_sm : sa ≤ sm := (min_le_left _ _).trans (min_le_left _ _)
  have hsa_sR : sa ≤ sR := (min_le_left _ _).trans (min_le_right _ _)
  have hsa_sZ : sa ≤ sZ := (min_le_right _ _).trans (min_le_left _ _)
  have hsa_q : sa ≤ 1 / (160 * (Kq + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsa10 : sa ≤ 1 / 10 := hsa_sm.trans hsm1
  obtain ⟨Cb, hCb0, hmuB⟩ := muB_bound Kk Kk' Kk'' K4 (KL + 1) (Kc + 2 * Kq) hKk0 hKk'0 hKk''0 hK4
    (by linarith only [hKL0]) (by positivity)
  have hA : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  have hα0 : 0 < uctAlphaFl := uctAlphaFl_pos
  have hαA : uctAlphaFl = |uctCAi| * (π * Real.sqrt π) / 12 := farConst.symm
  have hZ0 : 0 < Zmax := lt_of_lt_of_le hz0
    ((hzb (t := 1 / 8) ⟨by norm_num, le_refl _⟩).1.trans (hzb (t := 1 / 8) ⟨by norm_num, le_refl _⟩).2)
  have ev : ∀ {p η : ℝ}, 0 < p → 0 < η → ∃ M : ℝ, ∀ c : ℝ, M ≤ c → c ^ (-p) ≤ η := fun {p η} hp hη => by
    obtain ⟨M, -, hM⟩ := FctSym.exists_rpow_neg_le hp hη
    exact ⟨M, hM⟩
  obtain ⟨M1, hM1⟩ := ev (p := 1 / 4) (η := min τv (1 / 20)) (by norm_num) (lt_min hτv0 (by norm_num))
  obtain ⟨M2, hM2⟩ := ev (p := 1 / 4) (η := sa) (by norm_num) hsa0
  obtain ⟨M3, hM3⟩ := ev (p := 1 / 4) (η := 1 / (80 * (Kc + 1))) (by norm_num) (by positivity)
  obtain ⟨M4, hM4⟩ := ev (p := 1 / 2) (η := min (1 / 100) (3 / (16 * (|Kθ| + 1)))) (by norm_num)
    (lt_min (by norm_num) (by positivity))
  obtain ⟨M5, hM5⟩ := ev (p := 1 / 6) (η := 3 / (16 * (KL + 1))) (by norm_num) (by positivity)
  set Co : ℝ := |uctCAi| * Real.sqrt (2 / π) * Zmax * Real.exp Mv * (3 / 2) * (3 / 2) with hCo
  have hCo0 : 0 ≤ Co := by positivity
  refine ⟨(8 * Co * (Cr + (1 + Cr) * Cb) + 132 * |uctCAi| * C1 / π) / uctAlphaFl,
    max (max (max (max cP cC) (max cR cK)) (max (max cZ cB) (max (max M1 M2) (max M3 (max M4 (max M5 2)))))) cN, sa,
    by positivity, ?_, hsa0, hsa10, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right M5 2))))))
  intro ε c ξ hε hc hξ hL3 hLs
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcP, hcC'⟩, ⟨hcR', hcK'⟩⟩, ⟨⟨hcZ, hcB⟩, ⟨⟨hM1c, hM2c⟩, ⟨hM3c, hM4c, hM5c, hc2⟩⟩⟩⟩, hcN⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2]
  have hc1 : 1 ≤ c := by linarith only [hc2]
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  obtain ⟨hr2, hr6, hr8, hci, hr56⟩ := mac_rpow hc0 ht
  have hct : t ^ 4 * c = 1 := by rw [← hci, inv_mul_cancel₀ hc0.ne']
  obtain ⟨hL1b, hαb, hphys, -, -, hred⟩ := hP hε hcP hξ
  obtain ⟨hNh, hn2⟩ := hNinv ε c hε hcN
  have hNpos : 0 < fctNinvK kind h ε c := by linarith only [hNh]
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  set L1 : ℝ := fctWarpL1K kind h ε c with hL1def
  set α : ℝ := fctWarpAlphaK kind h ε c with hαdef
  obtain ⟨hτD, hK4t, hL13, hα2⟩ := hbasic hcB hL1b hαb
  have hτsa : t ≤ sa := hM2 c hM2c
  obtain ⟨s, μ, hτs, hssa, hLs', hμ, hμ16, hL24, hL8, hL12, hcore'⟩ :=
    hcore (u := L - ctTheta1 ε / c) hε hcC' hL1b hαb hL3 hτsa hsa_sm hLs rfl
  set u : ℝ := L - ctTheta1 ε / c with hu
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hτs
  have hs10 : s ≤ 1 / 10 := hssa.trans hsa10
  have hudef : u = farRt kind K4 ε c α s - ctTheta1 ε / c := by rw [hu, hLs']
  set R' : ℝ := deriv (farRt kind K4 ε c α) s with hR'
  set τ : ℝ := tau0 u with hτdef
  obtain ⟨⟨hτ1, hτ2, hd⟩, ⟨hu_half, hR_half, hpM, hqM, hΔ⟩, hcan⟩ :=
    hcancel hε hcK' hτD hK4t hαb (by linarith only [hτs, hs0]) hs10 hudef hτdef hR'
  obtain ⟨hu0, hR0, hratioA⟩ := hratio hε hcR' hL1b hτD hK4t hαb (by linarith only [hτs, hs0]) (hssa.trans hsa_sR) hudef hτdef hR'
  obtain ⟨hN1, hN3, -⟩ := hzeta hcZ hL1b hs0 (hssa.trans hsa_sZ) hτ1 hτ2
  have hMpos : 0 < uctM s := uctM_pos hs0
  have hM'pos : 0 < uctMderiv s := uctMderiv_pos hs0
  have hs160 : s ≤ 1 / 160 := by
    refine (hssa.trans hsa_q).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hKq0])
  have hs8 : s ≤ 1 / 8 := by linarith only [hs160]
  -- the closeness parameter `e`
  have hKt3 : Kc * t ^ 3 ≤ 1 / 80 := by
    have h1 : t ≤ 1 / (80 * (Kc + 1)) := hM3 c hM3c
    have h2 : t ^ 3 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
    have h3 : Kc * t ≤ 1 / 80 := by
      calc Kc * t ≤ Kc * (1 / (80 * (Kc + 1))) := mul_le_mul_of_nonneg_left h1 hKc0
        _ ≤ 1 / 80 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hKc0]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hKc0, h3]
  have hKs2 : 2 * Kq * s ^ 2 ≤ 1 / 80 := by
    have h1 : Kq * s ≤ 1 / 160 := by
      calc Kq * s ≤ Kq * (1 / (160 * (Kq + 1))) := mul_le_mul_of_nonneg_left (hssa.trans hsa_q) hKq0
        _ ≤ 1 / 160 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hKq0]
    nlinarith only [mul_le_mul h1 hs160 hs0.le (by norm_num : (0 : ℝ) ≤ 1 / 160), hKq0]
  set e : ℝ := Kc * t ^ 3 + 2 * Kq * s ^ 2 with hedef
  have hKt0 : 0 ≤ Kc * t ^ 3 := by positivity
  have hK20 : 0 ≤ 2 * Kq * s ^ 2 := by positivity
  have he0 : 0 ≤ e := by linarith only [hKt0, hK20]
  have he40 : e ≤ 1 / 40 := by linarith only [hKt3, hKs2]
  have hts2 : t ^ 3 ≤ s ^ 2 := by
    have h1 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    have h2 : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht0.le hτs 2
    linarith only [h1, h2]
  have heK : e ≤ (Kc + 2 * Kq) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hts2 hKc0
    nlinarith only [this]
  have hpi := Real.pi_pos
  have hpi9 : 9 < π ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hpi10 : π ^ 2 < 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have h1 : |u / uctM s - 1| ≤ e := by
    have : u / uctM s - 1 = (u - uctM s) / uctM s := by field_simp
    rw [this]; linarith only [hpM, hK20]
  have h3 : |R' / uctMderiv s - 1| ≤ e := by
    have : R' / uctMderiv s - 1 = (R' - uctMderiv s) / uctMderiv s := by field_simp
    rw [this]; linarith only [hqM, hK20]
  obtain ⟨hq1, hq2⟩ := hquad hs0 hs8
  have h2 : |uctM s / (π ^ 2 / 12 * s ^ 2) - 1| ≤ e := by
    have hq : 0 < π ^ 2 / 12 * s ^ 2 := by positivity
    have : uctM s / (π ^ 2 / 12 * s ^ 2) - 1 = (uctM s - π ^ 2 / 12 * s ^ 2) / (π ^ 2 / 12 * s ^ 2) := by
      field_simp
    rw [this, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have hs4 : 0 ≤ Kq * s ^ 4 := by positivity
    have : 2 * Kq * s ^ 2 * (π ^ 2 / 12 * s ^ 2) ≤ e * (π ^ 2 / 12 * s ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKt0]) hq.le
    nlinarith only [this, hq1, hs4, hpi9]
  have h4 : |uctMderiv s / (π ^ 2 / 6 * s) - 1| ≤ e := by
    have hq : 0 < π ^ 2 / 6 * s := by positivity
    have : uctMderiv s / (π ^ 2 / 6 * s) - 1 = (uctMderiv s - π ^ 2 / 6 * s) / (π ^ 2 / 6 * s) := by
      field_simp
    rw [this, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have hs3 : 0 ≤ Kq * s ^ 3 := by positivity
    have : 2 * Kq * s ^ 2 * (π ^ 2 / 6 * s) ≤ e * (π ^ 2 / 6 * s) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKt0]) hq.le
    nlinarith only [this, hq2, hs3, hpi9]
  have hBk := hmuB (c := c) (s := s) (t := t) (L := L) (u := u) (R' := R') (M := uctM s) (M' := uctMderiv s)
    (μ := μ) (e := e) (W := (KL + 1) * s ^ 6) hc0 ht0 hct (by linarith only [hτs, hs0]) hs10 hL24 hL8 hμ hμ16 hu0 hR0 hMpos hM'pos he0 he40 heK h1 h2 h3 h4
    (by positivity) (by
      have : 0 ≤ (KL + 1) * (t ^ 4 * s ^ 2 + t ^ 4 / s) := by positivity
      nlinarith only [this])
  -- sizes
  have hLpos : 0 < L := by nlinarith only [hL24, hpi9, sq_nonneg s, hs0, pow_pos hs0 2]
  have hs2 : 0 < s ^ 2 := pow_pos hs0 2
  have hL1le : L ≤ 1 := by nlinarith only [hL8, hpi10, hs160, hs0, hs2]
  have hLs38 : 3 / 8 * s ^ 2 ≤ L := by nlinarith only [hL24, hpi9, hs2]
  have ht2s : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht0.le hτs 2
  have hLt : 3 / 8 * t ^ 2 ≤ L := by nlinarith only [hLs38, ht2s]
  have ht2le : t ^ 2 ≤ min (1 / 100) (3 / (16 * (|Kθ| + 1))) := by rw [← hr2]; exact hM4 c hM4c
  have ht2a : t ^ 2 ≤ 1 / 100 := ht2le.trans (min_le_left _ _)
  have ht2b : t ^ 2 ≤ 3 / (16 * (|Kθ| + 1)) := ht2le.trans (min_le_right _ _)
  have hθc : |ctTheta1 ε / c| ≤ 3 / 16 * t ^ 2 := by
    rw [abs_div, abs_of_pos hc0, div_eq_mul_inv, hci]
    have h1 : |ctTheta1 ε| ≤ |Kθ| := (hKθ ε).trans (le_abs_self _)
    have h2 : |Kθ| * t ^ 2 ≤ 3 / 16 := by
      calc |Kθ| * t ^ 2 ≤ |Kθ| * (3 / (16 * (|Kθ| + 1))) := mul_le_mul_of_nonneg_left ht2b (abs_nonneg _)
        _ ≤ 3 / 16 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [abs_nonneg Kθ]
    have h3 : |ctTheta1 ε| * t ^ 4 ≤ |Kθ| * t ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : |Kθ| * t ^ 4 = (|Kθ| * t ^ 2) * t ^ 2 := by ring
    nlinarith only [h3, h4, mul_le_mul_of_nonneg_right h2 (sq_nonneg t)]
  have hu2 : L / 2 ≤ u := by
    have := (abs_le.mp hθc).2
    rw [hu]; linarith only [this, hLt]
  have hL1c : |L1| ≤ 3 / 16 * t ^ 2 := by
    have h5 : c ^ (-(1 / 6 : ℝ)) ≤ 3 / (16 * (KL + 1)) := hM5 c hM5c
    have hc23 : c ^ (-(2 / 3 : ℝ)) = t ^ 2 * c ^ (-(1 / 6 : ℝ)) := by
      rw [← hr2, ← Real.rpow_add hc0]; norm_num
    refine hL1b.trans ?_
    rw [hc23]
    have : KL * c ^ (-(1 / 6 : ℝ)) ≤ 3 / 16 := by
      calc KL * c ^ (-(1 / 6 : ℝ)) ≤ KL * (3 / (16 * (KL + 1))) := mul_le_mul_of_nonneg_left h5 hKL0
        _ ≤ 3 / 16 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hKL0]
    nlinarith only [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
  have hm : L / 2 ≤ L - L1 := by
    have := (abs_le.mp hL1c).2
    linarith only [this, hLt]
  have hu4 : 3 * t ^ 2 / 16 ≤ u := by linarith only [hu2, hLt]
  have hγ0 : 0 ≤ 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    have hu3 : 27 * t ^ 6 / 4096 ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hu4 3
      nlinarith only [this]
    have h5 : (u ^ 3)⁻¹ ≤ (27 * t ^ 6 / 4096)⁻¹ := inv_anti₀ (by positivity) hu3
    have h6 : (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ (4096 / 27) * t ^ 2 := by
      calc (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ (c⁻¹) ^ 2 * (27 * t ^ 6 / 4096)⁻¹ :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (4096 / 27) * t ^ 2 := by rw [hci]; field_simp
    have h7 : 5 * π ^ 2 / 96 * ((c⁻¹) ^ 2 * (u ^ 3)⁻¹) ≤ 5 * π ^ 2 / 96 * ((4096 / 27) * t ^ 2) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    nlinarith only [h7, hpi10, ht2a, sq_nonneg t]
  -- the saddle modulus against the datum
  have hτ0 : 0 < τ := by linarith only [hτ1, hs0]
  have hτ8 : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ0, by linarith only [hτ2, hs160]⟩
  have hτ4 : tau0 u < 1 / 4 := by rw [← hτdef]; linarith only [hτ2, hs160]
  have hsad := sad_mod_eq kind (K4 := K4) (c := c) (α := α) (L1 := L1) hs0 (by linarith only [hs160]) hR0 hc0
  have hosc := osc_datum_eq kind (K4 := K4) (c := c) (α := α) (L1 := L1) hu0 hτ4
  set T : ℝ := FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
    ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ with hTdef
  have hZt : 0 < zBarK kind τ := zBarK_pos kind hτ0 (by linarith only [hτ2, hs160])
  have hΔ' : |stripDeltaCurv c (fctThetaD (v0 kind K4 t)) τ| ≤ 1 / 80 :=
    hΔ.trans hKt3
  have hΔp : 0 < 1 + stripDeltaCurv c (fctThetaD (v0 kind K4 t)) τ := by
    linarith only [(abs_le.mp hΔ').1]
  have hΔu : 1 + stripDeltaCurv c (fctThetaD (v0 kind K4 t)) τ ≤ 3 / 2 := by
    linarith only [(abs_le.mp hΔ').2]
  have hosc' : T = |uctCAi| * Real.sqrt (2 / π) * zBarK kind τ * (Real.sqrt u)⁻¹ *
      Real.exp (vTotal kind K4 c α t τ) *
      (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 t)) τ) * ‖1 + zetaM c L1 τ‖ := hosc
  have hT0 : 0 ≤ T := by rw [hosc']; positivity
  have hQ0 : 0 ≤ s * ampE kind K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ) := by
    have hwG := warpG_pos hs0 (by linarith only [hs160] : s < 1 / 4)
    have hρ := kindRho_pos kind s
    rw [ampE_eq kind]
    unfold warpGK
    positivity
  have hQ : s * ampE kind K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ) ≤
      (1 + Cr * c⁻¹) * (π * c ^ (-(1 / 2 : ℝ)) / |uctCAi| * T) := by
    have e1 : s * ampE kind K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ) =
        Real.sqrt (2 * π / c) * zBarK kind s * (Real.sqrt (uctM s))⁻¹ * Real.sqrt (uctMderiv s / R') *
          Real.exp (ampXK kind K4 c α s) * ‖1 + zetaM c L1 s‖ := by rw [hμ]; exact hsad
    have e2 : π * c ^ (-(1 / 2 : ℝ)) / |uctCAi| * T = Real.sqrt (2 * π / c) * zBarK kind τ * (Real.sqrt u)⁻¹ *
        Real.exp (vTotal kind K4 c α t τ) *
        (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 t)) τ) * ‖1 + zetaM c L1 τ‖ := by
      rw [hosc', sqrt2pi_eq hc0]; field_simp
    rw [e1, e2]
    exact hratioA
  have hT : T ≤ Co * (Real.sqrt u)⁻¹ := by
    have hv : Real.exp (vTotal kind K4 c α t τ) ≤ Real.exp Mv := by
      refine Real.exp_le_exp.mpr ?_
      have := (abs_le.mp ((hvbd hc0 ht0 (hM1 c hM1c |>.trans (min_le_left _ _)) hct hαb).2.1 τ)).2
      nlinarith only [this, ht2a, hMv0, sq_nonneg t]
    have hZ : zBarK kind τ ≤ Zmax := (hzb hτ8).2
    have hNN : ‖1 + zetaM c L1 τ‖ ≤ 3 / 2 := hN3
    rw [hosc', hCo]
    have hsu : 0 ≤ (Real.sqrt u)⁻¹ := by positivity
    have hNn : 0 ≤ ‖1 + zetaM c L1 τ‖ := norm_nonneg _
    have hex : 0 < Real.exp (vTotal kind K4 c α t τ) := Real.exp_pos _
    calc |uctCAi| * Real.sqrt (2 / π) * zBarK kind τ * (Real.sqrt u)⁻¹ *
          Real.exp (vTotal kind K4 c α t τ) *
          (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 t)) τ) * ‖1 + zetaM c L1 τ‖
        ≤ |uctCAi| * Real.sqrt (2 / π) * Zmax * (Real.sqrt u)⁻¹ * Real.exp Mv * (3 / 2) * (3 / 2) := by
          gcongr
      _ = _ := by ring
  have hwarp := hred (by intro hh; linarith only [hh, hm, hLpos])
  have hRc : (π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) -
      (s * ampE kind K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ)) *
        (1 - 5 / (2 * μ ^ 2) +
          Kk * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) / μ ^ 2 +
          Kk' / μ ^ 4 + Kk'' * ((KL + 1) * s ^ 6) / μ) -
      C1 * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2) ⁻¹) + c ^ (-(3 / 2 : ℝ))) ≤
        (warpPhaseIntegralK kind K4 ε c L1 α L).re := hcore'
  have hass := mac_assemble (c := c) (t := t) (n := fctNinvK kind h ε c) (A := |uctCAi|) (α := uctAlphaFl) (L := L)
    (L1 := L1) (u := u) (Cm := C1) (Cr := Cr) (Cb := Cb) (Co := Co) (T := T)
    (Qs := s * ampE kind K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ))
    (Bk := 1 - 5 / (2 * μ ^ 2) +
          Kk * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) / μ ^ 2 +
          Kk' / μ ^ 4 + Kk'' * ((KL + 1) * s ^ 6) / μ)
    (R := (warpPhaseIntegralK kind K4 ε c L1 α L).re) (warp := warpMainNoRightDensityK kind h ε c ξ)
    hc0 hc1 ht hA hαA hα0 hNpos hn2 hLpos hL1le hm hu2 hwarp hRc hC10 hCr0 hCb0 hCo0
    hQ0 hQ hT0 hT hBk hγ0
  have eγ : physGamma c (physShift ε c) L = 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    unfold physGamma physShift
    change 1 - 5 * π ^ 2 / 96 * c⁻¹ ^ 2 * u ^ (-3 : ℝ) = _
    rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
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

/-- info: 'FormalResearch.SignUncertainty.macStmtAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macStmtAK

/-- **Regime A of the macroscopic band, star kernel** (`macStmtAK` at `.star`). -/
theorem macStmtA {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.star K4) :
    ∃ C c₀ sa : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ 0 < sa ∧ sa ≤ 1 / 10 ∧
      ∀ {ε c ξ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
        3 * physDelta c ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ farRt StripKernelChoice.star K4 ε c (fctWarpAlphaK StripKernelChoice.star h ε c) sa →
        c⁻¹ * (1 / fctNcK StripKernelChoice.star h ε c) * physGamma c (physShift ε c) (Real.log (π ^ 2 * ξ)) *
            (physF (physShift ε c) (physL1 (fctWarpT1K StripKernelChoice.star h) ε c) (Real.log (π ^ 2 * ξ)) -
              physOscDatum StripKernelChoice.star K4 (fctWarpT1K StripKernelChoice.star h) (fctWarpAlphaK StripKernelChoice.star h) ε c (Real.log (π ^ 2 * ξ))) -
          C * (c⁻¹ * uctIfl (Real.log (π ^ 2 * ξ)) *
            (c⁻¹ + c ^ (-2 : ℝ) * (Real.log (π ^ 2 * ξ)) ^ (-2 : ℝ))) ≤
          warpMainNoRightDensityK StripKernelChoice.star h ε c ξ :=
  by
  obtain ⟨C, c₀, sa, h1, h2, h3, h4, hmain⟩ := macStmtAK .star hK4 h (fctNcBoundsK_star hK4 h) (warpMainK_star hK4 h)
  refine ⟨C, c₀, sa, h1, h2, h3, h4, fun {ε c ξ} hε hc hξ hL hLs => ?_⟩
  have := hmain (ε := ε) (c := c) (ξ := ξ) hε hc hξ hL hLs
  rw [fctNinvK_star h ε c] at this
  exact this

/-- info: 'FormalResearch.SignUncertainty.sqrt2pi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt2pi_eq

end FormalResearch.SignUncertainty
