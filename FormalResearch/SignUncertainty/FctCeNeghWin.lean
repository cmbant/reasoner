module

public import FormalResearch.SignUncertainty.FctBhatProfile
public import FormalResearch.SignUncertainty.FctCeNeghMid
public import FormalResearch.SignUncertainty.FctCEG1Win
public import FormalResearch.SignUncertainty.FctWarpWinPos

/-!
# The Cohn--Elkies `-h_c` Airy window

`fct_ce_negh_win_pos`: for the concrete objects `ceWnegh` (`ctWg1K .ce (-1)`, `cePhysBump`, `ceHhatBump`) the
density and `admissF` of `W̃_{-h_c}` (`(fct:Wce-negh)`) are positive on the Airy window
`T₁ + (2 K_d/β₁) c^{-3/4} ≤ Δ`, `log(π² Δ / c) ≤ S_w c^{-2/3}`, for every `d ∈ [0, K_d c^{-13/12}]`
(`fct:ce-band`, window).  The warp/`g₁` part is the kind-indexed `win_warp_g1_lowerK` (the star window headline
`fct_physical_win_pos` is its other instance); the floors, bump and reflected terms are as in the middle band.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **`-h_c` Airy-window strict positivity for the concrete objects** (`fct:ce-band`, window; proved). -/
theorem fct_ce_negh_win_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ Kst : ℝ, 1 ≤ Kst ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∀ {Sw : ℝ}, 1 ≤ Sw →
      ∃ K0_win : ℝ, 0 < K0_win ∧ ∀ {K0 K1 K2 K3 Kd : ℝ}, K0_win ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
          fctWarpT1K .ce h (-1) c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
          Real.log (π ^ 2 * Δ / c) ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
          0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) c (Δ / c) ∧
          0 < admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) Δ := by
  obtain ⟨Kst, hKst1, C_dual, hCdual0, hfloor_all⟩ := uct_pos_floor_main
  obtain ⟨cfl, CU, hcfl_pos, hCU_pos, hfloor_K⟩ := hfloor_all 1 le_rfl
  refine ⟨Kst, hKst1, fun {K4} hK4 h {Kfl} hKfl {Sw} hSw1 => ?_⟩
  have hKfl_pos : 0 < Kfl := by linarith only [hKst1, hKfl]
  obtain ⟨c_fl, hfl_bd⟩ := hfloor_K Kfl hKfl
  have h1Sw9 : (0 : ℝ) < 1 + Sw / 9 := by positivity
  set p_win : ℝ := 1 / 2 * cfl * (1 + Sw / 9) ^ (-(3 / 2 : ℝ)) with hpwin
  have hpwin_pos : 0 < p_win := by positivity
  obtain ⟨C_win, hCwin0, hcore⟩ := win_warp_g1_lowerK .ce hK4 h hSw1
    (by
      obtain ⟨c, C, h1, h2, h3⟩ := ctWg1K_ce_win_bound Sw
      exact ⟨c, C, h1, h2, fun {ε c ξ} hε hc hξ hS => by
        have : ε = -1 := hε
        subst this
        exact h3 hc hξ hS⟩)
  refine ⟨(C_win + 2) / p_win + 1, by positivity, fun {K0 K1 K2 K3 Kd} hK0 hK1 hK2 hKd => ?_⟩
  obtain ⟨c_core, hc_core15, hcore'⟩ := hcore hKd
  have hwz := fctWarpZeroK_of_solve .ce h
  have hD := fctDescent_uncondK .ce hK4 h
  have hnf := fctNinvK_half_two .ce hD
  obtain ⟨c_bp, _, hbp⟩ := physBump_pretrans_boundK .ce hχ hK4 (fctNinvK .ce h) hwz hnf K1 hK1
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, _, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ := physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  obtain ⟨ε₀, hε₀⟩ := kindEps_wit StripKernelChoice.ce
  have hδ_scales : ∀ {c : ℝ}, c_d ≤ c →
      a₀ ≤ Real.sqrt c * physDelta c ∧ 0 < physDelta c ∧ physDelta c ≤ 1 ∧ 3 / 2 * physDelta c ≤ 1 := by
    intro c hc
    have hsc := (hdec 0 ε₀ c le_rfl hε₀ hc).1
    exact ⟨hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1⟩
  have hBhat := ceHhatBump_reflBumpProfileHyp hχ hK4 h K1 K3
  obtain ⟨E_bh, c_bh, hEbh0, _, hbh⟩ := reflBump_seven_quarter hBhat ha₀ hδ_scales
  obtain ⟨c_hat, _, hhat_adm⟩ := ceHhatBump_stripAdmissFull hχ hK4 h K1 K3
  -- admissibility of the warped seed
  obtain ⟨cS, hS⟩ := fctSplitting_uncondK .ce hK4 h
  obtain ⟨cF, hF⟩ := fctWarp_far_of_restK .ce hK4 hD
  obtain ⟨Cz, cz, hCz⟩ := hwz
  obtain ⟨cD, hDc⟩ := fctDcomp_compDataK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨MD, cQ, hDq⟩ := fctDcomp_quadK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  set D0 : ℝ := max CU C_dual with hD0
  set E1 : ℝ := K2 * D0 * Kfl ^ (-(4 : ℝ)) with hE1
  have hE1_nn : 0 ≤ E1 := by
    have : 0 ≤ D0 := le_trans hCU_pos.le (le_max_left _ _)
    positivity
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ c_fl ≤ c ∧ c_core ≤ c ∧ c_d ≤ c ∧ c_bp ≤ c ∧ c_bh ≤ c ∧ c_hat ≤ c ∧
      cS ≤ c ∧ cF ≤ c ∧ cD ≤ c ∧ cQ ≤ c ∧
      Sw * c ^ (-(1 / 6 : ℝ)) ≤ 3 / 4 * a₀ ∧
      E1 * c ^ (-(1 / 2 : ℝ)) + E_bh * c ^ (-(5 / 12 : ℝ)) ≤ 1 / 2 := by
    simp only [eventually_and]
    refine ⟨eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
      eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
      eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _, ?_, ?_⟩
    · have ht0 : Tendsto (fun c : ℝ => Sw * c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul Sw
      exact ht0.eventually (Iic_mem_nhds (by positivity))
    · have t1 : Tendsto (fun c : ℝ => E1 * c ^ (-(1 / 2 : ℝ)) + E_bh * c ^ (-(5 / 12 : ℝ))) atTop
          (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ ?_
        · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul E1
        · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).const_mul E_bh
      rw [add_zero] at t1
      exact t1.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 15000 c₀, le_max_left _ _, fun {c Δ d} hc hd0 hd1 hΔ hL_Sw => ?_⟩
  obtain ⟨hc15, hcfl', hccore, hcd, hcbp, hcbh, hchat, hcS, hcF, hcD, hcQ, hSw_a0, hsmall⟩ :=
    hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hc2 : 2 ≤ c := by linarith only [hc15]
  have hc8 : 8 ≤ c := by linarith only [hc15]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨hΔ_pos, hL1_lt, hL_pos, hhbS_pos, hhbS_le, hL_hbS, hcore_ineq⟩ :=
    hcore' hε hccore hd0 hd1 hΔ hL_Sw
  have hξ_pos : 0 < Δ / c := div_pos hΔ_pos hc0
  have hL_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  have hL_Sw' : Real.log (π ^ 2 * (Δ / c)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) := by rw [hL_eq]; exact hL_Sw
  have hL_pre : Real.log (π ^ 2 * (Δ / c)) ≤ 3 / 4 * physDelta c := by
    have hdec_c := (hdec K1 (-1) c hK1 hε hcd).1.1
    have h23 : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc Real.log (π ^ 2 * (Δ / c)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) := hL_Sw'
      _ = (Sw * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [h23]; ring
      _ ≤ (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = 3 / 4 * (a₀ * c ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 3 / 4 * physDelta c := by gcongr
  have hL_hbS' : Real.log (π ^ 2 * (Δ / c)) = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c (Δ / c) := by
    rw [hL_eq]; exact hL_hbS
  have hL_pos' : 0 < Real.log (π ^ 2 * (Δ / c)) := by rw [hL_eq]; exact hL_pos
  have hm1 : -(1 : ℝ) ≤ hbS c (Δ / c) := by linarith only [hhbS_pos]
  obtain ⟨hfl_main_raw, hfl_near, hfl_far⟩ := hfl_bd c (Δ / c) hcfl' hξ_pos hm1
  -- main floor lower bound
  have hfl_main : p_win ≤ normDensity (ctWflMain Kfl c) c (Δ / c) := by
    rw [normDensity_ctWflMain hKfl_pos hc8 hξ_pos]
    have hmax_le : 1 + max (hbS c (Δ / c)) 0 ≤ 1 + Sw / 9 := by
      rw [max_eq_left hhbS_pos.le]; linarith only [hhbS_le]
    have hmax_pos : 0 < 1 + max (hbS c (Δ / c)) 0 := by
      have : 0 ≤ max (hbS c (Δ / c)) 0 := le_max_right _ _
      linarith only [this]
    have hrpow : (1 + Sw / 9) ^ (-(3 / 2 : ℝ)) ≤ (1 + max (hbS c (Δ / c)) 0) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hmax_pos hmax_le (by norm_num)
    have hnn : 0 ≤ (1 + max (hbS c (Δ / c)) 0) ^ (-(3 / 2 : ℝ)) := by positivity
    have h1 : p_win ≤ 1 / 2 * cfl * (1 + max (hbS c (Δ / c)) 0) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [p_win]; gcongr
    linarith only [h1, hfl_main_raw, mul_nonneg hcfl_pos.le hnn]
  have hfl_term : ((C_win + 2) / p_win + 1) * p_win ≤ K0 * p_win := mul_le_mul_of_nonneg_right hK0 hpwin_pos.le
  have hK0p : C_win + 2 ≤ K0 * p_win := by
    have : (C_win + 2) / p_win * p_win = C_win + 2 := by field_simp
    nlinarith only [hfl_term, this, hpwin_pos]
  have hc43_pos : 0 < c ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hfl_lower : (C_win + 2) * c ^ (-(4 / 3 : ℝ)) ≤
      K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c (Δ / c) := by
    calc (C_win + 2) * c ^ (-(4 / 3 : ℝ)) ≤ (K0 * p_win) * c ^ (-(4 / 3 : ℝ)) := by gcongr
      _ = K0 * c ^ (-(4 / 3 : ℝ)) * p_win := by ring
      _ ≤ _ := by
        have hK0n : 0 ≤ K0 * c ^ (-(4 / 3 : ℝ)) := by
          have h0 : 0 ≤ (C_win + 2) / p_win := by positivity
          have : 0 ≤ K0 := by linarith only [hK0, h0]
          positivity
        exact mul_le_mul_of_nonneg_left hfl_main hK0n
  -- reflected floor
  have hdual : ‖((Δ / c : ℝ) : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c (Δ / c)‖ ≤
      D0 * Kfl ^ (-(4 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
    have hKp : 0 ≤ Kfl ^ (-(4 : ℝ)) := by positivity
    by_cases hb : hbS c (Δ / c) ≤ 100
    · refine (hfl_near hb).trans ?_
      have : CU * Kfl ^ (-(4 : ℝ)) ≤ D0 * Kfl ^ (-(4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hKp
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hc0.le _)
    · have hb1 : 1 ≤ hbS c (Δ / c) := by linarith only [not_le.mp hb]
      refine (hfl_far hb1).trans ?_
      set L := Real.log (π ^ 2 * (Δ / c)) with hLd
      have hpi1 : 1 ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
      have hc23 : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
      have hLge : c ^ (-(2 / 3 : ℝ)) ≤ L := by
        rw [hL_hbS']
        calc c ^ (-(2 / 3 : ℝ)) = 1 * c ^ (-(2 / 3 : ℝ)) * 1 := by ring
          _ ≤ π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c (Δ / c) := by gcongr
      have hLm : L ^ (-(1 / 4 : ℝ)) ≤ c ^ (1 / 6 : ℝ) := by
        calc L ^ (-(1 / 4 : ℝ)) ≤ (c ^ (-(2 / 3 : ℝ))) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hc23 hLge (by norm_num)
          _ = c ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_mul hc0.le]; norm_num
      have hmin : min (L ^ (-(1 / 4 : ℝ))) (L ^ (-(3 / 2 : ℝ))) ≤ c ^ (1 / 6 : ℝ) :=
        (min_le_left _ _).trans hLm
      have hc16 : c⁻¹ * c ^ (1 / 6 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]
        exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      have hCd : C_dual * Kfl ^ (-(4 : ℝ)) ≤ D0 * Kfl ^ (-(4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hKp
      calc C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * min (L ^ (-(1 / 4 : ℝ))) (L ^ (-(3 / 2 : ℝ)))
          ≤ C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * c ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = (C_dual * Kfl ^ (-(4 : ℝ))) * (c⁻¹ * c ^ (1 / 6 : ℝ)) := by ring
        _ ≤ (D0 * Kfl ^ (-(4 : ℝ))) * c ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul hCd hc16 (by positivity) (by positivity)
  have hfl_refl : K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) ≤
      E1 * c ^ (-(1 / 2 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
    rw [normDensity_ctWflRefl hKfl_pos hc8 hξ_pos]
    have hre := (Complex.re_le_norm _).trans hdual
    calc K2 * c ^ (-(4 / 3 : ℝ)) * _ ≤ K2 * c ^ (-(4 / 3 : ℝ)) * (D0 * Kfl ^ (-(4 : ℝ)) * c ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ = E1 * c ^ (-(1 / 2 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by simp only [E1]; ring
  -- main and reflected bumps
  have hbump : -(c ^ (-2 : ℝ)) ≤ normDensity (bumpDW c (cePhysBump χ h c K1)) c (Δ / c) := by
    rw [normDensity_bumpDW]
    have hpre1 := (hbp (-1) c (Δ / c) hε hcbp hξ_pos hL_pre).1
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hpre1)).1
  have hbump_refl : normDensity (fun ζ => bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ζ)) c (Δ / c) ≤
      E_bh * c ^ (-(7 / 4 : ℝ)) := by
    rw [normDensity_bumpDW_refl]
    exact (Complex.re_le_norm _).trans (hbh hcbh hξ_pos)
  have hc74 : E_bh * c ^ (-(7 / 4 : ℝ)) = E_bh * c ^ (-(5 / 12 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add hc0]; congr 2; norm_num
  have hsmall' : (E1 * c ^ (-(1 / 2 : ℝ)) + E_bh * c ^ (-(5 / 12 : ℝ))) * c ^ (-(4 / 3 : ℝ)) ≤
      1 / 2 * c ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hsmall hc43_pos.le
  -- admissibility
  have hw_adm := ctWwarpK_ce_admissible hc1 (hS (-1) c hε hcS) (hDc (-1) c hε hcD)
    ⟨MD, fun ζ hζ => (hDq (-1) c hε hcQ ζ hζ).2⟩ (hF (-1) c hε hcF)
  have hg_adm := ctWg1K_ce_admissible (-1) hc0
  have hflM_adm := ctWflMain_stripAdmissFull hKfl_pos hc8
  have hflR_adm := ctWflRefl_stripAdmissFull hKfl_pos hc8
  have hdec_c := hdec K1 (-1) c hK1 hε hcd
  obtain ⟨_, _, _, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
  have hprof_m := hdec_c.2.2.2.2.2.2.2.2
  have hM_m : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by
    have := hMB0; have := hMBK; positivity
  have hbM_adm : StripAdmissFullData (1 / 2) (bumpDW c (cePhysBump χ h c K1)) :=
    bump_stripAdmissFull (b := 3 / 2) (by norm_num) le_rfl K_B hδ0 hδ1 hδ32 hM_m hc0 hprof_m
  have hbR_adm := (hhat_adm hchat).2
  have hsplit := normDensity_ceWnegh_split h (ctWg1K .ce (-1)) (cePhysBump χ h c K1)
    (ceHhatBump χ h K1 K3 c) (K0 := K0) (K2 := K2) (d := d) hc1 hξ_pos hw_adm hg_adm hflM_adm hflR_adm
    hbM_adm hbR_adm
  have hcore_ineq' : -((C_win + 1) * c ^ (-(4 / 3 : ℝ))) + c ^ (-2 : ℝ) ≤
      normDensity (ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c) c (Δ / c) -
        d * normDensity (ctWg1K .ce (-1) c) c (Δ / c) := hcore_ineq
  have hdens_pos : 0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1)
      (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    rw [hsplit]
    nlinarith only [hcore_ineq', hfl_lower, hfl_refl, hbump, hbump_refl, hc74, hsmall', hc43_pos]
  refine ⟨hdens_pos, ?_⟩
  have htot_adm : StripAdmissFullData (1 / 2)
      (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) := by
    have hcongr : ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d =
        fun ζ =>
        ((((ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c ζ +
            ((-d : ℝ) : ℂ) * ctWg1K .ce (-1) c ζ) +
          ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ) +
          ((-(K2 * c ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) * ctWflRefl Kfl c ζ) +
          bumpDW c (cePhysBump χ h c K1) ζ) +
          ((-1 : ℝ) : ℂ) * bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ζ) := by
      funext ζ; unfold ceWnegh; push_cast; ring
    rw [hcongr]
    exact ((((hw_adm.add (hg_adm.smul_real (-d))).add
      (hflM_adm.smul_real (K0 * c ^ (-(4 / 3 : ℝ))))).add
      (hflR_adm.smul_real (-(K2 * c ^ (-(4 / 3 : ℝ)))))).add hbM_adm).add (hbR_adm.smul_real (-1))
  have heq := normDensity_eq_admissF hc2 hξ_pos htot_adm.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne'] at heq
  rw [heq] at hdens_pos
  have hr : 0 < hankelRho0 c Δ := by
    unfold hankelRho0
    have := Real.Gamma_pos_of_pos hc0
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) c
    have := Real.rpow_pos_of_pos hΔ_pos (c - 1)
    positivity
  have hpref : 0 < c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ := by
    have := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)
    positivity
  have hmul : 0 < (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
      admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ := by
    linarith only [hdens_pos]
  exact pos_of_mul_pos_right hmul hpref.le

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_win_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_win_pos

end FormalResearch.SignUncertainty
