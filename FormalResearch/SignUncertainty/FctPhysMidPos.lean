/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidBound
public import FormalResearch.SignUncertainty.FctWarpMidArg
public import FormalResearch.SignUncertainty.FctMidG1
public import FormalResearch.SignUncertainty.FctPhysSplit
public import FormalResearch.SignUncertainty.FctPhysAux
public import FormalResearch.SignUncertainty.FctWg1Mid
public import FormalResearch.SignUncertainty.FctBumpMidRegime

/-!
# Middle-band physical positivity (`fct:physical-positive` (ii))

`fct_physical_mid_pos`: for `K₄ ≥ K₄^{(0)}` and the floor constant `K_fl`, there is `S_w ≥ 900` and `K₀^{mid}`
(independent of `K₁`, `K_d`) such that for `K₀ ≥ K₀^{mid}`, `K₁ ≥ 0`, `K_d > 0` and large `c` the total density is
nonnegative on `S_w c^{-2/3} ≤ L ≤ 3δ_L`.  Proof: the retained Airy square of `fct_warp_mid_bound` absorbs the main
part of `K_d c^{-13/12} h_{g₁}` (`g1_mid_square`, `mid_arg_g1_sub_uhat`); the weighted AM-GM (`young_absorb`) absorbs
the warp errors into the floor and `c_m K₄ L²`; the remaining errors are `o(c^{-7/3}L^{-3/2})`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `√v / v² ≤ w^{-3/2}` for `0 < w ≤ v`. -/
lemma sqrt_div_sq_le {v w : ℝ} (hw : 0 < w) (hv : w ≤ v) : Real.sqrt v / v ^ 2 ≤ w ^ (-(3 / 2 : ℝ)) := by
  have hv0 : 0 < v := lt_of_lt_of_le hw hv
  have e : Real.sqrt v / v ^ 2 = v ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, show v ^ 2 = v ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_sub hv0]
    congr 1; norm_num
  rw [e]; exact Real.rpow_le_rpow_of_nonpos hw hv (by norm_num)

/-- Floor lower bound on the middle band: `1 ≤ hbS` gives `½ cfl (1 + hbS)^{-3/2} ≥ ½ cfl 2^{-3/2} π³ c^{-1} L^{-3/2}`. -/
lemma floor_mid_lower {c L cfl : ℝ} (hc : 0 < c) (hL : 0 < L) (hcfl : 0 < cfl) {S : ℝ} (hS1 : 1 ≤ S)
    (hLS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * S) :
    1 / 2 * cfl * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * π ^ 3 * (c⁻¹ * L ^ (-(3 / 2 : ℝ))) ≤
      1 / 2 * cfl * (1 + max S 0) ^ (-(3 / 2 : ℝ)) := by
  have hS0 : 0 < S := by linarith only [hS1]
  have hmax : max S 0 = S := max_eq_left hS0.le
  rw [hmax]
  have h1 : (2 * S) ^ (-(3 / 2 : ℝ)) ≤ (1 + S) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith only [hS0]) (by linarith only [hS1]) (by norm_num)
  have h2 : (2 * S) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * S ^ (-(3 / 2 : ℝ)) :=
    Real.mul_rpow (by norm_num) hS0.le
  have h3 : S ^ (-(3 / 2 : ℝ)) = π ^ 3 * (c⁻¹ * L ^ (-(3 / 2 : ℝ))) := by
    have hq : 0 < π ^ 2 * c ^ (-(2 / 3 : ℝ)) := by positivity
    have hSeq : S = L / (π ^ 2 * c ^ (-(2 / 3 : ℝ))) := by
      rw [hLS]; field_simp
    rw [hSeq, Real.div_rpow hL.le hq.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg hc.le _)]
    have e1 : (π ^ 2) ^ (-(3 / 2 : ℝ)) = (π ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast π 2, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_natCast π 3,
        ← Real.rpow_neg Real.pi_pos.le]
      congr 1; norm_num
    have e2 : (c ^ (-(2 / 3 : ℝ))) ^ (-(3 / 2 : ℝ)) = c := by
      rw [← Real.rpow_mul hc.le]; norm_num
    rw [e1, e2]
    field_simp
  calc 1 / 2 * cfl * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * π ^ 3 * (c⁻¹ * L ^ (-(3 / 2 : ℝ)))
      = 1 / 2 * cfl * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * S ^ (-(3 / 2 : ℝ))) := by rw [h3]; ring
    _ = 1 / 2 * cfl * (2 * S) ^ (-(3 / 2 : ℝ)) := by rw [h2]
    _ ≤ 1 / 2 * cfl * (1 + S) ^ (-(3 / 2 : ℝ)) := by gcongr

/-- **`fct:physical-positive` (ii), middle band.** -/
theorem fct_physical_mid_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4z : ℝ, 1 ≤ K4z ∧ ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmt K4) {Kfl : ℝ}, 1 ≤ Kfl →
      (∃ cfl c_fl : ℝ, 0 < cfl ∧ 8 ≤ c_fl ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c_fl ≤ c →
        ∀ ξ : ℝ, 0 < ξ → -(1 : ℝ) ≤ hbS c ξ →
          1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWfl Kfl ε c) c ξ) →
      ∃ Sw : ℝ, 900 ≤ Sw ∧ ∃ K0_mid : ℝ, 1 ≤ K0_mid ∧ ∀ {K0 K1 Kd : ℝ}, K0_mid ≤ K0 → 0 ≤ K1 → 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c Δ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
          fctWarpT1 h ε c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
          Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * Δ / c) →
          Real.log (π ^ 2 * Δ / c) ≤ 3 * physDelta c →
          0 ≤ normDensity (ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
            (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
              (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
              (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
            ε c Kfl K0 K1 Kd) c (Δ / c) := by
  obtain ⟨K4z, hK4z1, hmid⟩ := fct_warp_mid_bound
  refine ⟨K4z, hK4z1, fun {K4} hK4z h {Kfl} hKfl hfl_floor => ?_⟩
  have hK41 : 1 ≤ K4 := hK4z1.trans hK4z
  obtain ⟨cfl, c_fl, hcfl_pos, hcfl8, hfl_bd⟩ := hfl_floor
  obtain ⟨Sw, cm, Cmid, c_mid, hSw900, hcm0, hCmid0, _, hmidb⟩ := hmid hK4z h
  obtain ⟨c_g, C_g1, hcg64, hCg1, hg1⟩ := ctWg1_mid_bound 1 le_rfl
  obtain ⟨C_Δ, c_Δ, hCΔ0, _, hΔarg⟩ := mid_arg_g1_sub_uhat hK41 h Sw
  obtain ⟨C_sq, hCsq0, hsq⟩ := g1_mid_square
  obtain ⟨C0, C1, hC0, hC1, hbm⟩ := physBump_mid_lower hχ hK41 (fctWarpZero_of_solve h)
    (fctSplittingNorm_of_descent (fctDescent_uncond hK41 h))
  have hαfl := uctAlphaFl_pos
  have hSw0 : 0 < Sw := by linarith only [hSw900]
  have hSw1 : 1 ≤ Sw := by linarith only [hSw900]
  set qfl : ℝ := (1 / 2 * cfl * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * π ^ 3) / uctAlphaFl with hqfl
  have hq : 0 < qfl := by positivity
  set c1 : ℝ := 1 / 2 * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) with hc1def
  have hc1pos : 0 < c1 := by positivity
  have hK4pos : 0 < K4 := by linarith only [hK41]
  obtain ⟨K0min, hK0min1, hyoung⟩ := young_absorb (A := Cmid) (B := Cmid) (C := Cmid / Sw) (q := qfl)
    (m := cm * K4) hCmid0 hCmid0 (by positivity) hq (by positivity)
  refine ⟨Sw, hSw900, K0min, hK0min1, fun {K0 K1 Kd} hK0 hK1 hKd => ?_⟩
  obtain ⟨c_split, hc_split15, hsplit⟩ := phys_tot_split hχ hK41 h hKfl hK1
  obtain ⟨c_pre, _, hpre⟩ := physBump_pretrans_bound hχ hK41 (fctWarpZero_of_solve h)
    (fctSplittingNorm_of_descent (fctDescent_uncond hK41 h)) K1 hK1
  obtain ⟨c_bm, _, hbm'⟩ := hbm K1 hK1
  have hce_pos : 0 < (ceK / ceCs) := div_pos ceK_pos ceCs_pos
  set δ0 : ℝ := qfl * uctAlphaFl / 8 with hδ0
  have hδ0pos : 0 < δ0 := by positivity
  -- the constant `K_g` of the `g₁` quadratic error
  set Kg : ℝ := 4 * Kd * (ceK / ceCs) * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) with hKg
  have hKg0 : 0 ≤ Kg := by positivity
  have ev1 : ∀ᶠ c : ℝ in atTop, Kd * c ^ (-(13 / 12 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le Kd (by norm_num : (0 : ℝ) < 13 / 12) zero_lt_one
  have ev2 : ∀ᶠ c : ℝ in atTop, (4 * C_Δ / c1) * c ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    eventually_const_mul_rpow_le (4 * C_Δ / c1) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have ev3 := err_small (K := Kg) (a := -(7 / 4 : ℝ)) (b := 1 / 2) (η := 5 / 12) (δ₀ := δ0) hKg0
    (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev4 := err_small (K := Kd * C_g1) (a := -(13 / 8 : ℝ)) (b := 0) (η := 1 / 24) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev5 := err_small (K := Kd * C_g1) (a := -(5 / 4 : ℝ)) (b := 3 / 4) (η := 1 / 24) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have ev6 := err_small (K := 1 + C0 + C1 * K1) (a := -(7 / 4 : ℝ)) (b := 0) (η := 1 / 6) (δ₀ := δ0)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hδ0pos
  have hEv := ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))
  obtain ⟨cE, hcE⟩ := eventually_atTop.mp hEv
  refine ⟨max 15000 (max c_mid (max c_g (max c_Δ (max c_split (max c_pre (max c_bm (max c_fl cE))))))),
    le_max_left _ _, fun {ε c Δ} hε hc hΔ hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcmid, hcg, hcΔ, hcsplit, hcpre, hcbm, hcfl, hcE'⟩ := hc
  obtain ⟨hE1, hE2, ⟨_, hEg⟩, ⟨_, hE3a⟩, ⟨_, hE3b⟩, ⟨_, hEb⟩⟩ := hcE c hcE'
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hT1_pos : 0 < fctWarpT1 h ε c := by unfold fctWarpT1; positivity
  have hgap_pos : 0 < 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    unfold hankelBeta1; positivity
  have hΔ_pos : 0 < Δ := by linarith only [hT1_pos, hgap_pos, hΔ]
  set ξ : ℝ := Δ / c with hξdef
  have hξ_pos : 0 < ξ := div_pos hΔ_pos hc0
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  have hL_eq_Δ : L = Real.log (π ^ 2 * Δ / c) := by
    dsimp only [L, ξ]; congr 1; ring
  have hL_lo' : Sw * c ^ (-(2 / 3 : ℝ)) ≤ L := by rw [hL_eq_Δ]; exact hL_lo
  have hL_hi' : L ≤ 3 * physDelta c := by rw [hL_eq_Δ]; exact hL_hi
  have hξ_eq : ξ = fctXi1 L := by
    unfold fctXi1
    dsimp only [L]
    rw [Real.exp_log (by positivity), show π ^ 2 * ξ / π ^ 2 = ξ by field_simp [Real.pi_pos.ne']]
  obtain ⟨hgeom, hwarp⟩ := hmidb hε hcmid hL_lo' hL_hi'
  rw [← hξ_eq] at hwarp
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo'
  have hLub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := hgeom.hL_ub
  -- hbS
  have hL_hbS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    unfold liftEps at he
    have hsq' : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hsq'] at he
    exact he
  have hc23pos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hpi2 : (9 : ℝ) ≤ π ^ 2 := by have := Real.pi_gt_three; nlinarith only [this]
  have hpi10 : π ^ 2 ≤ 16 := by
    have h4 := Real.pi_lt_four; have h0 := Real.pi_pos; nlinarith only [h4, h0]
  have hS_ge : 56 ≤ hbS c ξ := by
    have h1 : Sw * c ^ (-(2 / 3 : ℝ)) ≤ π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by rw [← hL_hbS]; exact hL_lo'
    have h2 : Sw ≤ π ^ 2 * hbS c ξ := by
      have : Sw * c ^ (-(2 / 3 : ℝ)) ≤ (π ^ 2 * hbS c ξ) * c ^ (-(2 / 3 : ℝ)) := by linarith only [h1]
      exact (mul_le_mul_iff_left₀ hc23pos).mp this
    have hSpos : 0 < hbS c ξ := by
      by_contra hneg
      have : π ^ 2 * hbS c ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
      linarith only [h2, this, hSw900]
    nlinarith only [h2, hSw900, hpi10, hSpos]
  have hS1 : 1 ≤ hbS c ξ := by linarith only [hS_ge]
  -- floor
  have hfl_c := hfl_bd ε c hε (by linarith only [hcfl8, hcfl]) ξ hξ_pos (by linarith only [hS1])
  have hfl_lower := floor_mid_lower hc0 hL_pos hcfl_pos hS1 hL_hbS
  set Ifl : ℝ := uctIfl L with hIfl
  have hIfl_pos : 0 < Ifl := by simp only [Ifl, uctIfl]; positivity
  set T : ℝ := c⁻¹ * Ifl with hT
  have hT_pos : 0 < T := by positivity
  have hfl_T : qfl * T ≤ normDensity (ctWfl Kfl ε c) c ξ := by
    refine le_trans (le_of_eq ?_) (hfl_lower.trans hfl_c)
    simp only [T, Ifl, uctIfl, qfl]
    field_simp
  -- scale `Φ`
  set Φ : ℝ := c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ)) with hΦ
  have hΦ_pos : 0 < Φ := by positivity
  have hcT : c ^ (-(4 / 3 : ℝ)) * T = uctAlphaFl * Φ := by
    simp only [T, Ifl, uctIfl, Φ]
    have e : c ^ (-(4 / 3 : ℝ)) * c⁻¹ = c ^ (-(7 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    calc c ^ (-(4 / 3 : ℝ)) * (c⁻¹ * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))))
        = (c ^ (-(4 / 3 : ℝ)) * c⁻¹) * (uctAlphaFl * L ^ (-(3 / 2 : ℝ))) := by ring
      _ = _ := by rw [e]; ring
  -- `g₁` comparison
  have hg1_c := hg1 hε hcg hξ_pos (by linarith only [hS1]) (by rw [← hLdef]; exact hL_hi')
  rw [← hLdef] at hg1_c
  have hΔ_c := hΔarg hε hcΔ hgeom hSw1
  rw [← hξ_eq] at hΔ_c
  set û := winUhat K4 ε c (fctWarpAlpha h ε c) L with hûdef
  set v : ℝ := -û with hvdef
  set arg_g1 := -(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c with harg
  set Δ' : ℝ := arg_g1 - û with hΔ'def
  have hv100 : 100 ≤ v := hgeom.hv_lo
  have hvlo := hgeom.hv_comp.1
  have hv_ge : c1 * c ^ (2 / 3 : ℝ) * L ≤ v := by
    have : c1 * c ^ (2 / 3 : ℝ) * L = 1 / 2 * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
      simp only [c1]
    rw [this]; exact hvlo
  have hΔv : |Δ'| ≤ v / 4 := by
    have h1 : |Δ'| ≤ C_Δ * c ^ (1 / 6 : ℝ) * L := hΔ_c
    have h2 : C_Δ * c ^ (1 / 6 : ℝ) ≤ c1 / 4 * c ^ (2 / 3 : ℝ) := by
      have e : c ^ (2 / 3 : ℝ) = c ^ (1 / 6 : ℝ) * c ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      have hcc : c ^ (1 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      have h3 : 4 * C_Δ / c1 * c ^ (-(1 / 2 : ℝ)) ≤ 1 := hE2
      have h4 : 4 * C_Δ ≤ c1 * c ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)).le
        have e2 : 4 * C_Δ / c1 * c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ) = 4 * C_Δ / c1 := by
          rw [mul_assoc, mul_comm (c ^ (-(1 / 2 : ℝ))), hcc, mul_one]
        rw [e2, one_mul] at this
        rw [div_le_iff₀ hc1pos] at this
        linarith only [this]
      rw [e]
      have hc16 : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
      nlinarith only [h4, hc16]
    calc |Δ'| ≤ C_Δ * c ^ (1 / 6 : ℝ) * L := h1
      _ ≤ c1 / 4 * c ^ (2 / 3 : ℝ) * L := mul_le_mul_of_nonneg_right h2 hL_pos.le
      _ = (c1 * c ^ (2 / 3 : ℝ) * L) / 4 := by ring
      _ ≤ v / 4 := by linarith only [hv_ge]
  have hsq_c := hsq hv100 hΔv
  have harg_eq : arg_g1 = -v + Δ' := by simp only [Δ', v]; ring
  have hnv : airyAi (-v) = airyAi û := by simp only [v, neg_neg]
  rw [← harg_eq, hnv] at hsq_c
  -- Airy quotient
  have ha1 := airyZero_one
  have ha1_abs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith only [ha1.2])
  have hva : 97 ≤ v - |airyZero 1| := by rw [ha1_abs]; linarith only [hv100, ha1.1]
  have hva_half : v / 2 ≤ v - |airyZero 1| := by rw [ha1_abs]; linarith only [hv100, ha1.1]
  have hq : winAiryQuot û = airyAi û ^ 2 / (v - |airyZero 1|) := by
    have hne : û ≠ airyZero 1 := by
      intro he; linarith only [hvdef, hv100, ha1.1, he]
    rw [winAiryQuot_eq_div hne, ha1_abs]
    congr 1; linarith only [hvdef]
  have hKdc : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
  -- absorption of the Airy part
  have habs : Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2)) ≤
      (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot û := by
    rw [hq]
    have hpos : 0 < v - |airyZero 1| := by linarith only [hva]
    have hr : Kd * c ^ (-(13 / 12 : ℝ)) * 8 / (v - |airyZero 1|) ≤ 1 / 3 := by
      rw [div_le_iff₀ hpos]
      nlinarith only [hE1, hva, hKdc]
    calc Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2))
        = ((ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|))) *
            (Kd * c ^ (-(13 / 12 : ℝ)) * 8 / (v - |airyZero 1|)) := by field_simp
      _ ≤ ((ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|))) * (1 / 3) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (1 / 3 : ℝ) * (ceK / ceCs) * (airyAi û ^ 2 / (v - |airyZero 1|)) := by ring
  -- the quadratic `g₁` error
  have hS2 : C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2 ≤
      4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(2 / 3 : ℝ)) * L ^ (1 / 2 : ℝ)) := by
    have hv0 : 0 < v := by linarith only [hv100]
    have hden : v ^ 2 / 4 ≤ (v - |airyZero 1|) ^ 2 := by
      have : (v / 2) ^ 2 ≤ (v - |airyZero 1|) ^ 2 := pow_le_pow_left₀ (by positivity) hva_half 2
      nlinarith only [this]
    have hw : 0 < c1 * c ^ (2 / 3 : ℝ) * L := by positivity
    have hsq1 := sqrt_div_sq_le hw hv_ge
    have h16 : (c ^ (1 / 6 : ℝ)) ^ 2 = c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have hΔ2 : Δ' ^ 2 ≤ C_Δ ^ 2 * c ^ (1 / 3 : ℝ) * L ^ 2 := by
      have h1 : |Δ'| ≤ C_Δ * c ^ (1 / 6 : ℝ) * L := hΔ_c
      calc Δ' ^ 2 = |Δ'| ^ 2 := (sq_abs _).symm
        _ ≤ (C_Δ * c ^ (1 / 6 : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = C_Δ ^ 2 * (c ^ (1 / 6 : ℝ)) ^ 2 * L ^ 2 := by ring
        _ = C_Δ ^ 2 * c ^ (1 / 3 : ℝ) * L ^ 2 := by rw [h16]
    have hw32 : (c1 * c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ)) = c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(1 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
      rw [Real.mul_rpow (by positivity) hL_pos.le, Real.mul_rpow hc1pos.le (Real.rpow_nonneg hc0.le _),
        ← Real.rpow_mul hc0.le]
      norm_num
      ring
    have hden_pos : 0 < (v - |airyZero 1|) ^ 2 := by positivity
    calc C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2
        ≤ C_sq * Real.sqrt v * Δ' ^ 2 / (v ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * C_sq * (Real.sqrt v / v ^ 2) * Δ' ^ 2 := by field_simp
      _ ≤ 4 * C_sq * ((c1 * c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ))) * (C_Δ ^ 2 * c ^ (1 / 3 : ℝ) * L ^ 2) := by
          gcongr
      _ = 4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) *
            (c ^ (-(1 : ℝ)) * c ^ (1 / 3 : ℝ) * (L ^ (-(3 / 2 : ℝ)) * L ^ 2)) := by rw [hw32]; ring
      _ = 4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(2 / 3 : ℝ)) * L ^ (1 / 2 : ℝ)) := by
          have e1 : c ^ (-(1 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_add hc0]; norm_num
          have e2 : L ^ (-(3 / 2 : ℝ)) * L ^ 2 = L ^ (1 / 2 : ℝ) := by
            rw [show L ^ 2 = L ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_add hL_pos]; norm_num
          rw [e1, e2]
  have hEg_bd : Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2)) ≤
      Kg * c ^ (-(7 / 4 : ℝ)) * L ^ (1 / 2 : ℝ) := by
    have e : c ^ (-(13 / 12 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2))
        ≤ Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) *
            (4 * C_sq * C_Δ ^ 2 * c1 ^ (-(3 / 2 : ℝ)) * (c ^ (-(2 / 3 : ℝ)) * L ^ (1 / 2 : ℝ)))) := by
          gcongr
      _ = Kg * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * L ^ (1 / 2 : ℝ) := by simp only [Kg]; ring
      _ = Kg * c ^ (-(7 / 4 : ℝ)) * L ^ (1 / 2 : ℝ) := by rw [e]
  -- the `g₁` density bound
  have hG_up : normDensity (ctWg1 ε c) c ξ ≤ (ceK / ceCs) * ceG1 (airyZero 1) arg_g1 +
      C_g1 * (c ^ (-(13 / 24 : ℝ)) + c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ)) := by
    have := (abs_le.mp hg1_c).2
    linarith only [this]
  have hG_scaled : Kd * c ^ (-(13 / 12 : ℝ)) * normDensity (ctWg1 ε c) c ξ ≤
      Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2)) +
      Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2)) +
      ((Kd * C_g1) * c ^ (-(13 / 8 : ℝ)) * L ^ (0 : ℝ) + (Kd * C_g1) * c ^ (-(5 / 4 : ℝ)) * L ^ (3 / 4 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hG_up hKdc
    have h2 : ceG1 (airyZero 1) arg_g1 ≤ 8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2 +
        C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2 := hsq_c
    have h3 := mul_le_mul_of_nonneg_left h2 hce_pos.le
    have h4 := mul_le_mul_of_nonneg_left h3 hKdc
    have e1 : c ^ (-(13 / 12 : ℝ)) * c ^ (-(13 / 24 : ℝ)) = c ^ (-(13 / 8 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have e2 : c ^ (-(13 / 12 : ℝ)) * c ^ (-(1 / 6 : ℝ)) = c ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have e3 : Kd * c ^ (-(13 / 12 : ℝ)) * (C_g1 * (c ^ (-(13 / 24 : ℝ)) + c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ))) =
        (Kd * C_g1) * c ^ (-(13 / 8 : ℝ)) * L ^ (0 : ℝ) + (Kd * C_g1) * c ^ (-(5 / 4 : ℝ)) * L ^ (3 / 4 : ℝ) := by
      rw [Real.rpow_zero, ← e1, ← e2]; ring
    have e4 : Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2 +
        C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2)) =
        Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (8 * airyAi û ^ 2 / (v - |airyZero 1|) ^ 2)) +
        Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * (C_sq * Real.sqrt v * Δ' ^ 2 / (v - |airyZero 1|) ^ 2)) := by ring
    have e5 : Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * ceG1 (airyZero 1) arg_g1 +
        C_g1 * (c ^ (-(13 / 24 : ℝ)) + c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ))) =
        Kd * c ^ (-(13 / 12 : ℝ)) * ((ceK / ceCs) * ceG1 (airyZero 1) arg_g1) +
        Kd * c ^ (-(13 / 12 : ℝ)) * (C_g1 * (c ^ (-(13 / 24 : ℝ)) + c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ))) := by ring
    rw [e5, e3] at h1
    rw [e4] at h4
    linarith only [h1, h4]
  -- bump
  have hbump : -((1 + C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) * L ^ (0 : ℝ)) ≤
      normDensity (ctWbump (physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
        (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
        (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L)) ε c) c ξ := by
    rw [Real.rpow_zero, mul_one]
    have hc274 : c ^ (-(2 : ℝ)) ≤ c ^ (-(7 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hc274_nn : 0 ≤ c ^ (-(7 / 4 : ℝ)) := by positivity
    by_cases hlow : L ≤ 3 / 4 * physDelta c
    · have := (abs_le.mp (hpre ε c ξ hε hcpre hξ_pos hlow)).1
      have h2 : (1 + C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) ≥ c ^ (-(7 / 4 : ℝ)) := by
        have : 0 ≤ (C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) := by positivity
        nlinarith only [this]
      linarith only [this, hc274, h2]
    · have := hbm' ε c ξ hε hcbm hξ_pos (not_le.mp hlow).le hL_hi'
      have h2 : (1 + C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) ≥ (C0 + C1 * K1) * c ^ (-(7 / 4 : ℝ)) := by
        nlinarith only [hc274_nn]
      linarith only [this, h2]
  -- Young absorption
  have hyoung_c := hyoung hK0 (show 0 ≤ c ^ (-(1 / 3 : ℝ)) by positivity) (show 0 ≤ L ^ (1 / 2 : ℝ) by positivity)
  have ht3 : (c ^ (-(1 / 3 : ℝ))) ^ 3 = c ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have ht2 : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have ht4 : (c ^ (-(1 / 3 : ℝ))) ^ 4 = c ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hr2 : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hr4 : (L ^ (1 / 2 : ℝ)) ^ 4 = L ^ 2 := by
    calc (L ^ (1 / 2 : ℝ)) ^ 4 = ((L ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
      _ = L ^ 2 := by rw [hr2]
  rw [ht3, ht2, ht4, hr2, hr4] at hyoung_c
  have hE3 : c ^ (-(2 : ℝ)) * L⁻¹ ≤ c ^ (-(4 / 3 : ℝ)) / Sw := by
    have hL1 : L⁻¹ ≤ (Sw * c ^ (-(2 / 3 : ℝ)))⁻¹ := inv_anti₀ (by positivity) hL_lo'
    have e : c ^ (-(2 : ℝ)) = c ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc c ^ (-(2 : ℝ)) * L⁻¹ ≤ c ^ (-(2 : ℝ)) * (Sw * c ^ (-(2 / 3 : ℝ)))⁻¹ := by gcongr
      _ = c ^ (-(4 / 3 : ℝ)) / Sw := by
          rw [e]; field_simp [hc23pos.ne', hSw0.ne']
  have hE_le : Cmid * (c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L + c ^ (-(2 : ℝ)) * L⁻¹) ≤
      qfl * K0 / 2 * c ^ (-(4 / 3 : ℝ)) + cm * K4 * L ^ 2 := by
    have h1 : Cmid * (c ^ (-(2 : ℝ)) * L⁻¹) ≤ Cmid * (c ^ (-(4 / 3 : ℝ)) / Sw) :=
      mul_le_mul_of_nonneg_left hE3 hCmid0
    have e : Cmid * (c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L + c ^ (-(2 : ℝ)) * L⁻¹) =
        Cmid * c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + Cmid * c ^ (-(2 / 3 : ℝ)) * L +
          Cmid * (c ^ (-(2 : ℝ)) * L⁻¹) := by ring
    have e2 : Cmid * (c ^ (-(4 / 3 : ℝ)) / Sw) = Cmid / Sw * c ^ (-(4 / 3 : ℝ)) := by ring
    rw [e]
    have := hyoung_c
    linarith only [h1, e2, this]
  -- final assembly
  have hwarp' : (1 / 3 : ℝ) * (ceK / ceCs) * winAiryQuot û - qfl * K0 / 2 * (uctAlphaFl * Φ) ≤
      normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ := by
    have h1 : T * (cm * K4 * L ^ 2 - Cmid * (c ^ (-(1 : ℝ)) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L +
        c ^ (-(2 : ℝ)) * L⁻¹)) ≥ -(T * (qfl * K0 / 2 * c ^ (-(4 / 3 : ℝ)))) := by
      have := mul_le_mul_of_nonneg_left hE_le hT_pos.le
      nlinarith only [this]
    have h2 : T * (qfl * K0 / 2 * c ^ (-(4 / 3 : ℝ))) = qfl * K0 / 2 * (uctAlphaFl * Φ) := by
      rw [← hcT]; ring
    linarith only [hwarp, h1, h2]
  have hfloor : K0 * qfl * (uctAlphaFl * Φ) ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ := by
    have hK0pos : 0 ≤ K0 := by linarith only [hK0, hK0min1]
    have h1 : K0 * c ^ (-(4 / 3 : ℝ)) * (qfl * T) ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ :=
      mul_le_mul_of_nonneg_left hfl_T (by positivity)
    have h2 : K0 * c ^ (-(4 / 3 : ℝ)) * (qfl * T) = K0 * qfl * (uctAlphaFl * Φ) := by
      rw [← hcT]; ring
    linarith only [h1, h2]
  have hEg' := hEg (L := L) hL_pos hLub
  have hE3a' := hE3a (L := L) hL_pos hLub
  have hE3b' := hE3b (L := L) hL_pos hLub
  have hEb' := hEb (L := L) hL_pos hLub
  have hK0one : 1 ≤ K0 := hK0min1.trans hK0
  have hX : 0 ≤ (K0 - 1) * (qfl * (uctAlphaFl * Φ)) := mul_nonneg (by linarith only [hK0one]) (by positivity)
  rw [hsplit hε hcsplit hξ_pos]
  have hδ0Φ : 8 * δ0 * Φ = qfl * (uctAlphaFl * Φ) := by simp only [δ0]; ring
  nlinarith only [hwarp', hfloor, hG_scaled, habs, hEg_bd, hEg', hE3a', hE3b', hEb', hbump, hX, hδ0Φ]

/-- info: 'FormalResearch.SignUncertainty.fct_physical_mid_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_physical_mid_pos

end FormalResearch.SignUncertainty
