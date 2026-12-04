module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Eprime
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2GwWin
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedTrunc
public import FormalResearch.ModularBootstrap.FiveTerm.LowerPass2Main

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- General arithmetic of the two-circle assembly for any bound `|ω| ≤ M` with `10 * M ≤ c`. -/
lemma dual_assembly_arith_gen {Yall S1 S2 Bl Bw Bo Yw Yo X E ω M c a b d e f g' : ℝ}
    (_hM : 0 ≤ M) (hc : 10 * M ≤ c) (hc0 : 0 < c) (hω : |ω| ≤ M) (hY : Yall = Yw + Yo)
    (hS1 : S1 = (1 - ω / c) * Yall - c⁻¹ * E) (hS2 : S2 = Bl + Bw + Bo)
    (h1 : |S1 + S2| ≤ a) (h2 : |Bw + X| ≤ b) (h3 : |Yw + X| ≤ d) (h4 : |Bo - Yo| ≤ e)
    (h5 : |Bl| ≤ f) (h6 : |c⁻¹ * E| ≤ g') :
    |2 * Yall| ≤ 2 * (a + b + d + e + f + g') := by
  have hωc : |ω / c| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]; nlinarith only [hω, hc]
  have hk : 19 / 10 ≤ 2 - ω / c := by have := (abs_le.1 hωc).2; linarith only [this]
  have hkey : (2 - ω / c) * Yall = (S1 + S2) + c⁻¹ * E - Bl - (Bw + X) + (Yw + X) - (Bo - Yo) := by
    rw [hS1, hS2, hY]; ring
  have hT : |(2 - ω / c) * Yall| ≤ a + g' + f + b + d + e := by
    rw [hkey]
    obtain ⟨a1, a2⟩ := abs_le.1 h1; obtain ⟨b1, b2⟩ := abs_le.1 h2; obtain ⟨d1, d2⟩ := abs_le.1 h3
    obtain ⟨e1, e2⟩ := abs_le.1 h4; obtain ⟨f1, f2⟩ := abs_le.1 h5; obtain ⟨g1, g2⟩ := abs_le.1 h6
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, d1, d2, e1, e2, f1, f2, g1, g2]
  rw [abs_mul, abs_of_pos (by linarith only [hk] : 0 < 2 - ω / c)] at hT
  have hY' : (19 / 10) * |Yall| ≤ a + g' + f + b + d + e :=
    le_trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hT
  have hnn : 0 ≤ a + g' + f + b + d + e := le_trans (by positivity) hY'
  rw [abs_mul, abs_two]
  nlinarith only [hY', hnn]

/-- Pure arithmetic of the two-circle assembly (Virasoro specialisation `M = 100`). -/
lemma dual_assembly_arith {Yall S1 S2 Bl Bw Bo Yw Yo X E ω c a b d e f g' : ℝ}
    (hc : 10000 ≤ c) (hω : |ω| ≤ 100) (hY : Yall = Yw + Yo)
    (hS1 : S1 = (1 - ω / c) * Yall - c⁻¹ * E) (hS2 : S2 = Bl + Bw + Bo)
    (h1 : |S1 + S2| ≤ a) (h2 : |Bw + X| ≤ b) (h3 : |Yw + X| ≤ d) (h4 : |Bo - Yo| ≤ e)
    (h5 : |Bl| ≤ f) (h6 : |c⁻¹ * E| ≤ g') :
    |2 * Yall| ≤ 2 * (a + b + d + e + f + g') :=
  dual_assembly_arith_gen (M := 100) (by norm_num) (by linarith only [hc]) (by linarith only [hc])
    hω hY hS1 hS2 h1 h2 h3 h4 h5 h6

/-- **General-weight dual pairing bound** (`cts:rosc-uncond` (4), `ctu:five` lower half):
for arbitrary `(prob : FixedWeightProblem)` and `(Q : LemmaQData prob)` (no sign assumption on
`c0StarOf`), `|2 M⁻¹ ∫_{Δ_c(0)}^∞ g V s_c| ≤ C c^{-4/3}` for every weakly feasible violator
on `T ≤ Δ_c(-virasoroAThr)`. Discharges the `hdual` hypothesis of
`fixedWeight_lowerPhase_of_dual_pairing`. -/
theorem gw_dual_pairing_bound (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w prob.hw hA
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
          |2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in Ioi (virasoroDeltaChart c 0),
                g t * prob.cardyV (c / 12) t *
                  lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) := by
  intro hA phi
  let c1 : ℝ := gwJointC1 prob Q
  let GoutW : ℂ → ℂ := GoutWA prob.w (nullAmp prob)
  obtain ⟨rbar, hrbar, hwp⟩ := gw_dual_window_pairing prob Q
  have hc1 : 0 < c1 := gwJointC1_pos prob Q
  have hc1_gw : c1 ≤ gwC1 prob.w prob.hw hA := min_le_left _ _
  have hc1_q : 10 * c1 ≤ Q.bvChoice := by
    have h1 : c1 ≤ Q.bvChoice / 10 := min_le_right _ _
    linarith only [h1]
  let c₂ : ℝ := min (c1 / 4) (√rbar / 2)
  have hsqrt : 0 < √rbar := Real.sqrt_pos.2 hrbar
  have hc₂ : 0 < c₂ := lt_min (by positivity) (by positivity)
  have hc₂1 : 4 * c₂ ≤ c1 := by
    have := min_le_left (c1 / 4) (√rbar / 2); linarith only [this]
  have hc₂rbar : 4 * c₂ ^ 2 ≤ rbar := by
    have h1 : c₂ ≤ √rbar / 2 := min_le_right _ _
    have h2 : √rbar ^ 2 = rbar := Real.sq_sqrt hrbar.le
    nlinarith only [h1, h2, hc₂, hsqrt]
  have hc₂sq : 4 * c₂ ^ 2 ≤ c1 ^ 2 / 4 := by nlinarith only [hc₂, hc₂1]
  obtain ⟨cc_wp, C_wp, hcc_wp, hCwp, hWP⟩ := hwp (cl := c₂ ^ 2) (pow_pos hc₂ 2)
  obtain ⟨cc_sw, C_sw, hcc_sw, hCsw, hSW⟩ := gw_slit_phase_window_bound prob Q (cl := c₂ ^ 2) (pow_pos hc₂ 2)
  obtain ⟨cc_D, C_D, hcc_D, hCD, hD⟩ := fixedWeight_dual_id_eps_dm prob
  obtain ⟨cc_L, hcc_L, hLobe⟩ := gw_dual_lobe_bound prob Q hc₂ hc₂1
  obtain ⟨cc_m, K_m, hcc_m, hKm, hMass⟩ := gw_dual_mass prob Q hc₂ hc₂1
  obtain ⟨Ce, hCe, hEp⟩ := gw_dual_Eprime_bound prob
  obtain ⟨cc_pc, hcc_pc, hpc⟩ := gw_phi_re_close prob
  have hc10c : 10 * c₂ ≤ Q.bvChoice := by nlinarith only [hc1_q, hc₂1, hc₂]
  have hc₂_gw : c₂ ≤ gwC1 prob.w prob.hw hA := by linarith only [hc₂1, hc₂, hc1_gw]
  obtain ⟨cc_p, C_p, hP⟩ := fixedWeight_lowerPass2_of_chart prob Q hc₂ hc10c
    (lowerChart_mono_c1 hc₂ hc₂_gw (generalWeight_lowerChart_WA prob.w prob.hw hA))
  have hβ := betaTip_pos
  obtain ⟨δ_hi, hδ_hi, hδ⟩ := virasoro_outer_delta_lb (δ_τ := c₂ ^ 2 / (2 * betaTip)) (by positivity)
  obtain ⟨cc_o, D, hcc_o, hDo, hOut⟩ := fixedWeight_dual_outer_est prob hδ_hi
  obtain ⟨C_W, hCW_pos, hCW⟩ := fixedWeightDualW_bdd prob
  obtain ⟨Mω, hMω, hω_bdd⟩ := fixedWeight_omega_bdd prob
  let hcd := (gwBoasChartData prob).shrink hc1 hc1_gw
  let Cp : ℝ := max C_p 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  let C₀ : ℝ := C_D + Ce * K_m + 1 + C_wp * (Cp + 1) + C_sw * (Cp + 1) + D * K_m
  have hC₀ : 0 ≤ C₀ := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, cc_wp ≤ c ∧ cc_sw ≤ c ∧ cc_D ≤ c ∧ cc_L ≤ c ∧ cc_m ≤ c ∧ cc_pc ≤ c ∧
      cc_p ≤ c ∧ cc_o ≤ c ∧ 10000 ≤ c ∧ 10 * Mω ≤ c ∧ 2 / c₂ ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧
      1 / c1 ^ 2 ≤ c ^ (2 / 3 : ℝ) := by
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop cc_wp, eventually_ge_atTop cc_sw, eventually_ge_atTop cc_D,
      eventually_ge_atTop cc_L, eventually_ge_atTop cc_m, eventually_ge_atTop cc_pc,
      eventually_ge_atTop cc_p, eventually_ge_atTop cc_o, eventually_ge_atTop (10000 : ℝ),
      eventually_ge_atTop (10 * Mω), h23.eventually_ge_atTop (2 / c₂ ^ 2),
      h23.eventually_ge_atTop (1 / c1 ^ 2)]
      with c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.1 hev
  refine ⟨max cc Q.cQ, 2 * C₀, le_max_right _ _, by linarith only [hC₀], fun {c T g} hc hwf hviol hT => ?_⟩
  obtain ⟨hc_wp, hc_sw, hc_D, hc_L, hc_m, hc_pc, hc_p, hc_o, hc10000, h10M, hR2c, hR1c⟩ :=
    hcc c ((le_max_left _ _).trans hc)
  have hcQ : Q.cQ ≤ c := (le_max_right _ _).trans hc
  have hshift : prob.totalShift ≤ c / 12 := by
    have := Q.hcQ_shift; linarith only [this, hcQ]
  have hc0 : 0 < c := by linarith only [hc10000]
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  obtain ⟨N, R, hgood, ⟨hRlo, hRhi⟩, hη⟩ := hP c hc_p T g hwf hviol hT
  have hR_lo : c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R := hRlo
  have hR_hi : R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) := hRhi
  have hR2 : 2 ≤ R := by
    have := (div_le_iff₀ (by positivity : 0 < c₂ ^ 2)).1 hR2c
    linarith only [this, hR_lo]
  have hc2c1 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ c1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right hc₂sq hc23.le
  have hC1pos : 0 < c1 ^ 2 * c ^ (2 / 3 : ℝ) := mul_pos (pow_pos hc1 2) hc23
  have hRrm : R ≤ lowerRmax c1 c := by
    unfold lowerRmax; nlinarith only [hR_hi, hc2c1, hC1pos]
  have hRrm_gw : R ≤ lowerRmax (gwC1 prob.w prob.hw hA) c := by
    refine hRrm.trans ?_
    unfold lowerRmax
    have hsq : c1 ^ 2 ≤ gwC1 prob.w prob.hw hA ^ 2 := pow_le_pow_left₀ hc1.le hc1_gw 2
    nlinarith only [hsq, hc23]
  have hR_rbar : R ≤ rbar * c ^ (2 / 3 : ℝ) :=
    hR_hi.trans (mul_le_mul_of_nonneg_right hc₂rbar hc23.le)
  obtain ⟨⟨hρA, hρ0, ht0_tm⟩, hfar, hmom⟩ := hMass hc_m hwf hviol hT hR_lo hR_hi
  have hρ_close := hpc hc_pc (x := -R) (by rw [abs_neg, abs_of_pos (by linarith only [hR2])]; exact hRrm_gw)
  set ρ' : ℝ := (phi c ((-R : ℝ) : ℂ)).re with hρ'_def
  have hρ_hi : ρ' ≤ -R + 1 / 2 := by have := (abs_le.1 hρ_close).2; linarith only [this]
  have hρ_lo : -R - 1 / 2 ≤ ρ' := by have := (abs_le.1 hρ_close).1; linarith only [this]
  have hρ_neg : ρ' < 0 := by linarith only [hρ_hi, hR2]
  have hρ_R2 : R / 2 ≤ -ρ' := by linarith only [hρ_hi, hR2]
  have hC1_1 : 1 ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < c1 ^ 2)).1 hR1c
    linarith only [this]
  have hρ_band : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ρ' := by
    nlinarith only [hρ_lo, hR_hi, hc2c1, hC1_1, hR2]
  -- Langer phase at `ρ'`: the outer edge `x(t₋) ≥ ξ_* + δ_hi`
  obtain ⟨htau, _, hx_gt⟩ := lowerLangerPhase_band_gen hcd hc0 hρ_band hρ_neg
  have hτ_ge : c₂ ^ 2 / (2 * betaTip) ≤ tauPhase (√(3 * virasoroDeltaChart c ρ' / c)) := by
    rw [htau, div_le_div_iff₀ (by positivity) (by positivity)]
    have : c₂ ^ 2 * c ^ (2 / 3 : ℝ) / 2 ≤ -ρ' := by linarith only [hρ_R2, hR_lo]
    nlinarith only [this, hβ, hc23]
  have hxo : xiStar + δ_hi ≤ √(3 * virasoroDeltaChart c ρ' / c) := hδ hx_gt.le hτ_ge
  set M := prob.cardyNorm (c / 12) g with hM_def
  have hxi := xiStar_pos
  set t0 : ℝ := virasoroDeltaChart c 0 with ht0_def
  set tm : ℝ := virasoroDeltaChart c ρ' with htm_def
  set th : ℝ := c * (xiStar / 2) ^ 2 / 3 with hth_def
  set tp : ℝ := virasoroDeltaChart c (phi c (R : ℂ)).re with htp_def
  have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  have ht0_pos : 0 < t0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; exact hA2_nn)
  have hth_pos : 0 < th := by positivity
  obtain ⟨hth_tp, hBw⟩ := hWP hc_wp hwf hR_lo hR_rbar
  have hSW' := hSW hc_sw hwf hR_lo hRrm
  obtain ⟨htp_t0, hBl⟩ := hLobe hc_L hwf hR_lo hR_hi
  obtain ⟨hint_E, hE⟩ := hEp hc10000 hshift hwf hρA hρ0 hKm hfar hmom
  have hS := hD hc_D hwf
  have htp_tm : tp ≤ tm := htp_t0.trans ht0_tm
  have htm_pos : 0 < tm := ht0_pos.trans_le ht0_tm
  have hηP : c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ)) ≤
      (Cp + 1) * c ^ (-(4 / 3 : ℝ)) := by
    have hcm : c⁻¹ * c ^ (-(1 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have h1 : lowerEta prob phi c g R ≤ Cp * c ^ (-(1 / 3 : ℝ)) :=
      hη.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hc0.le _))
    calc c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))
        ≤ c⁻¹ * (Cp * c ^ (-(1 / 3 : ℝ))) + c ^ (-(4 / 3 : ℝ)) := by gcongr
      _ = (Cp + 1) * c ^ (-(4 / 3 : ℝ)) := by rw [← hcm]; ring
  have hcm2 : c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ))) = K_m * c ^ (-(4 / 3 : ℝ)) := by
    rw [← mul_assoc, mul_comm c⁻¹, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hsc_int : IntegrableOn (fun t => fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c))) (Ioi t0) :=
    fixedWeightDm_int_mul prob hshift hwf ht0_pos.le
      (continuousOn_lowerSc_Ioi_delta0_gen (gwBoasPhaseData prob) hc10000)
      (fun t ht => lowerSc_abs_le_one_gen GoutW hc10000 ht)
  have hW_int : IntegrableOn (fun t => fixedWeightDm prob c g t * fixedWeightDualW prob c t) (Ioi th) :=
    fixedWeightDm_int_mul prob hshift hwf hth_pos.le
      ((continuousOn_fixedWeightDualW prob hc0 hε).mono Ioi_subset_Ici_self)
      (fun t ht => hCW hc10000 (le_of_lt ht))
  have hY_split : ∫ t in Ioi t0, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c)) =
      (∫ t in Ioc t0 tm, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c))) +
        ∫ t in Ioi tm, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c)) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht0_tm]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsc_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
      (hsc_int.mono_set (Ioi_subset_Ioi ht0_tm))
  set ω0 : ℝ := gwOmega prob xiStar with hω0_def
  have hS1_eq : ∫ t in Ioi t0, fixedWeightDm prob c g t *
        ((1 - gwOmega prob (√(3 * t / c)) / c) * lowerSc GoutW c (√(3 * t / c))) =
      (1 - ω0 / c) * (∫ t in Ioi t0, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c))) -
        c⁻¹ * ∫ t in Ioi t0, fixedWeightDm prob c g t *
          ((gwOmega prob (√(3 * t / c)) - ω0) * lowerSc GoutW c (√(3 * t / c))) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_sub (hsc_int.const_mul _) (hint_E.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  have hS2_split : ∫ t in Ioi th, fixedWeightDm prob c g t * fixedWeightDualW prob c t =
      (∫ t in Ioc th tp, fixedWeightDm prob c g t * fixedWeightDualW prob c t) +
        (∫ t in Ioc tp tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t) +
          ∫ t in Ioi tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t := by
    have h1 : ∫ t in Ioi th, fixedWeightDm prob c g t * fixedWeightDualW prob c t =
        (∫ t in Ioc th tp, fixedWeightDm prob c g t * fixedWeightDualW prob c t) +
          ∫ t in Ioi tp, fixedWeightDm prob c g t * fixedWeightDualW prob c t := by
      rw [← Ioc_union_Ioi_eq_Ioi hth_tp]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hW_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
        (hW_int.mono_set (Ioi_subset_Ioi hth_tp))
    have h2 : ∫ t in Ioi tp, fixedWeightDm prob c g t * fixedWeightDualW prob c t =
        (∫ t in Ioc tp tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t) +
          ∫ t in Ioi tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t := by
      rw [← Ioc_union_Ioi_eq_Ioi htp_tm]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hW_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hth_tp)))
        (hW_int.mono_set (Ioi_subset_Ioi (hth_tp.trans htp_tm)))
    rw [h1, h2]; ring
  set X : ℝ := ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
    Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) with hX_def
  have hBw' : |(∫ t in Ioc tp tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t) + X| ≤
      C_wp * ((Cp + 1) * c ^ (-(4 / 3 : ℝ))) := by
    rw [← intervalIntegral.integral_of_le htp_tm]
    exact hBw.trans (mul_le_mul_of_nonneg_left hηP hCwp)
  have hYw_eq : ∫ t in Ioc t0 tm, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c)) =
      M⁻¹ * ∫ t in t0..tm, (g t * prob.cardyV (c / 12) t) *
        lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
        Real.sin (lowerThetaEps GoutW (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
          2 * π * c * cumulN (√(3 * t / c))) := by
    rw [intervalIntegral.integral_of_le ht0_tm, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    unfold fixedWeightDm lowerSc
    rw [← hM_def, div_eq_inv_mul]; ring
  have hYw' : |(∫ t in Ioc t0 tm, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c))) + X| ≤
      C_sw * ((Cp + 1) * c ^ (-(4 / 3 : ℝ))) := by
    rw [hYw_eq]
    exact hSW'.trans (mul_le_mul_of_nonneg_left hηP hCsw)
  have hBo_Yo : (∫ t in Ioi tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t) -
      (∫ t in Ioi tm, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c))) =
      ∫ t in Ioi tm, fixedWeightDm prob c g t * (fixedWeightDualW prob c t - lowerSc GoutW c (√(3 * t / c))) := by
    rw [← integral_sub (hW_int.mono_set (Ioi_subset_Ioi (hth_tp.trans htp_tm)))
      (hsc_int.mono_set (Ioi_subset_Ioi ht0_tm))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  have hO := hOut hc_o hxo ((fixedWeightDm_int prob hshift hwf).mono_set (Ioi_subset_Ioi htm_pos.le))
  have hO' : |(∫ t in Ioi tm, fixedWeightDm prob c g t * fixedWeightDualW prob c t) -
      (∫ t in Ioi tm, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c)))| ≤
      D * K_m * c ^ (-(4 / 3 : ℝ)) := by
    rw [hBo_Yo]
    refine hO.trans ?_
    have : D * c⁻¹ * ∫ t in Ioi tm, |fixedWeightDm prob c g t| ≤ D * c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hfar (by positivity)
    calc _ ≤ D * c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ))) := this
      _ = D * (c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ)))) := by ring
      _ = D * K_m * c ^ (-(4 / 3 : ℝ)) := by rw [hcm2]; ring
  have hE' : |c⁻¹ * ∫ t in Ioi t0, fixedWeightDm prob c g t *
      ((gwOmega prob (√(3 * t / c)) - ω0) * lowerSc GoutW c (√(3 * t / c)))| ≤
      Ce * K_m * c ^ (-(4 / 3 : ℝ)) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hc0)]
    calc c⁻¹ * |∫ t in Ioi t0, fixedWeightDm prob c g t *
          ((gwOmega prob (√(3 * t / c)) - ω0) * lowerSc GoutW c (√(3 * t / c)))|
        ≤ c⁻¹ * (Ce * K_m * c ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hc0.le)
      _ = Ce * (c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ)))) := by ring
      _ = Ce * K_m * c ^ (-(4 / 3 : ℝ)) := by rw [hcm2]; ring
  have hω0 : |ω0| ≤ Mω := hω_bdd (by linarith only [hxi])
  have hBl' : |∫ t in Ioc th tp, fixedWeightDm prob c g t * fixedWeightDualW prob c t| ≤ c ^ (-(4 / 3 : ℝ)) := hBl
  have hSa : |(∫ t in Ioi t0, fixedWeightDm prob c g t *
        ((1 - gwOmega prob (√(3 * t / c)) / c) * lowerSc GoutW c (√(3 * t / c)))) +
      ∫ t in Ioi th, fixedWeightDm prob c g t * fixedWeightDualW prob c t| ≤ C_D * c ^ (-(4 / 3 : ℝ)) := hS
  have key := dual_assembly_arith_gen hMω h10M hc0 hω0 hY_split hS1_eq hS2_split hSa hBw' hYw' hO' hBl' hE'
  have hYall : (prob.cardyNorm (c / 12) g)⁻¹ *
      (∫ t in Ioi t0, g t * prob.cardyV (c / 12) t * lowerSc GoutW c (√(3 * t / c))) =
      ∫ t in Ioi t0, fixedWeightDm prob c g t * lowerSc GoutW c (√(3 * t / c)) := by
    rw [← hM_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold fixedWeightDm; rw [← hM_def, div_eq_inv_mul]; ring
  rw [hYall]
  refine key.trans (le_of_eq ?_)
  show 2 * _ = 2 * C₀ * c ^ (-(4 / 3 : ℝ))
  dsimp only [C₀]
  ring

/-- **Dual pairing bound** (`cts:rosc-uncond` (4), the `Y_all` term):
`|2 M⁻¹ ∫_{Δ_c(0)}^∞ g V s_c| ≤ C c^{-4/3}` for every weakly feasible violator. -/
theorem virasoro_dual_pairing_bound :
    ∃ cc C : ℝ, virasoroCQEnv ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator virasoroPhi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
          |2 * ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in Ioi (virasoroDeltaChart c 0),
                g t * virasoroProblem.cardyV (c / 12) t * lowerSc Gout c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨rbar, hrbar, hwp⟩ := virasoro_dual_window_pairing
  have hc1 := virasoroC1_pos
  let c₂ : ℝ := min (virasoroC1 / 4) (√rbar / 2)
  have hsqrt : 0 < √rbar := Real.sqrt_pos.2 hrbar
  have hc₂ : 0 < c₂ := lt_min (by positivity) (by positivity)
  have hc₂1 : 4 * c₂ ≤ virasoroC1 := by
    have := min_le_left (virasoroC1 / 4) (√rbar / 2); linarith only [this]
  have hc₂rbar : 4 * c₂ ^ 2 ≤ rbar := by
    have h1 : c₂ ≤ √rbar / 2 := min_le_right _ _
    have h2 : √rbar ^ 2 = rbar := Real.sq_sqrt hrbar.le
    nlinarith only [h1, h2, hc₂, hsqrt]
  have hc₂sq : 4 * c₂ ^ 2 ≤ virasoroC1 ^ 2 / 4 := by nlinarith only [hc₂, hc₂1]
  obtain ⟨cc_wp, C_wp, hcc_wp, hCwp, hWP⟩ := hwp (cl := c₂ ^ 2) (pow_pos hc₂ 2)
  obtain ⟨cc_sw, C_sw, hcc_sw, hCsw, hSW⟩ := virasoro_slit_phase_window_bound (cl := c₂ ^ 2) (pow_pos hc₂ 2)
  obtain ⟨cc_D, C_D, hcc_D, hCD, hD⟩ := virasoro_dual_id_eps
  obtain ⟨cc_L, hcc_L, hLobe⟩ := dual_lobe_bound hc₂ hc₂1
  obtain ⟨cc_m, K_m, hcc_m, hKm, hMass⟩ := virasoro_dual_mass hc₂ hc₂1
  obtain ⟨Ce, hCe, hEp⟩ := dual_Eprime_bound
  obtain ⟨cc_pc, hcc_pc, hpc⟩ := virasoro_phi_re_close
  have hc10c : 10 * c₂ ≤ virasoroBVChoice := by
    have := virasoroC1_small
    nlinarith only [this, hc₂1, hc₂]
  obtain ⟨cc_p, C_p, hP⟩ := lowerPass2_of_chart c0Star_neg hc₂ hc10c
    (lowerChart_mono_c1 hc₂ (by linarith only [hc₂1, hc₂]) virasoroChart_holds)
  have hβ := betaTip_pos
  obtain ⟨δ_hi, hδ_hi, hδ⟩ := virasoro_outer_delta_lb (δ_τ := c₂ ^ 2 / (2 * betaTip)) (by positivity)
  obtain ⟨cc_o, D, hcc_o, hDo, hOut⟩ := dual_outer_est hδ_hi
  let Cp : ℝ := max C_p 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  let C₀ : ℝ := C_D + Ce * K_m + 1 + C_wp * (Cp + 1) + C_sw * (Cp + 1) + D * K_m
  have hC₀ : 0 ≤ C₀ := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, cc_wp ≤ c ∧ cc_sw ≤ c ∧ cc_D ≤ c ∧ cc_L ≤ c ∧ cc_m ≤ c ∧ cc_pc ≤ c ∧
      cc_p ≤ c ∧ cc_o ≤ c ∧ 10000 ≤ c ∧ 2 / c₂ ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧ 1 / virasoroC1 ^ 2 ≤ c ^ (2 / 3 : ℝ) := by
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop cc_wp, eventually_ge_atTop cc_sw, eventually_ge_atTop cc_D,
      eventually_ge_atTop cc_L, eventually_ge_atTop cc_m, eventually_ge_atTop cc_pc,
      eventually_ge_atTop cc_p, eventually_ge_atTop cc_o, eventually_ge_atTop (10000 : ℝ),
      h23.eventually_ge_atTop (2 / c₂ ^ 2), h23.eventually_ge_atTop (1 / virasoroC1 ^ 2)]
      with c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.1 hev
  refine ⟨max cc virasoroCQEnv, 2 * C₀, le_max_right _ _, by linarith only [hC₀], fun {c T g} hc hwf hviol hT => ?_⟩
  obtain ⟨hc_wp, hc_sw, hc_D, hc_L, hc_m, hc_pc, hc_p, hc_o, hc10000, hR2c, hR1c⟩ :=
    hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc10000]
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  obtain ⟨N, R, hgood, ⟨hRlo, hRhi⟩, hη⟩ := hP c hc_p T g hwf hviol hT
  have hR_lo : c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R := hRlo
  have hR_hi : R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) := hRhi
  have hR2 : 2 ≤ R := by
    have := (div_le_iff₀ (by positivity : 0 < c₂ ^ 2)).1 hR2c
    linarith only [this, hR_lo]
  have hc2c1 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ virasoroC1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right hc₂sq hc23.le
  have hC1pos : 0 < virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := mul_pos (pow_pos hc1 2) hc23
  have hRrm : R ≤ lowerRmax virasoroC1 c := by
    unfold lowerRmax; nlinarith only [hR_hi, hc2c1, hC1pos]
  have hR_rbar : R ≤ rbar * c ^ (2 / 3 : ℝ) :=
    hR_hi.trans (mul_le_mul_of_nonneg_right hc₂rbar hc23.le)
  obtain ⟨⟨hρA, hρ0, ht0_tm⟩, hfar, hmom⟩ := hMass hc_m hwf hviol hT hR_lo hR_hi
  have hρ_close := hpc hc_pc (x := -R) (by rw [abs_neg, abs_of_pos (by linarith only [hR2])]; exact hRrm)
  set ρ' : ℝ := (virasoroPhi c ((-R : ℝ) : ℂ)).re with hρ'_def
  have hρ_hi : ρ' ≤ -R + 1 / 2 := by have := (abs_le.1 hρ_close).2; linarith only [this]
  have hρ_lo : -R - 1 / 2 ≤ ρ' := by have := (abs_le.1 hρ_close).1; linarith only [this]
  have hρ_neg : ρ' < 0 := by linarith only [hρ_hi, hR2]
  have hρ_R2 : R / 2 ≤ -ρ' := by linarith only [hρ_hi, hR2]
  have hC1_1 : 1 ≤ virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < virasoroC1 ^ 2)).1 hR1c
    linarith only [this]
  have hρ_band : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ρ' := by
    nlinarith only [hρ_lo, hR_hi, hc2c1, hC1_1, hR2]
  -- Langer phase at `ρ'`: the outer edge `x(t₋) ≥ ξ_* + δ_hi`
  obtain ⟨htau, _, hx_gt⟩ := lowerLangerPhase_band hc0 hρ_band hρ_neg
  have hτ_ge : c₂ ^ 2 / (2 * betaTip) ≤ tauPhase (√(3 * virasoroDeltaChart c ρ' / c)) := by
    rw [htau, div_le_div_iff₀ (by positivity) (by positivity)]
    have : c₂ ^ 2 * c ^ (2 / 3 : ℝ) / 2 ≤ -ρ' := by linarith only [hρ_R2, hR_lo]
    nlinarith only [this, hβ, hc23]
  have hxo : xiStar + δ_hi ≤ √(3 * virasoroDeltaChart c ρ' / c) := hδ hx_gt.le hτ_ge
  set M := virasoroProblem.cardyNorm (c / 12) g with hM_def
  have hM_pos : 0 < M := virasoroDm_M_pos hc10000 hwf
  have hxi := xiStar_pos
  set t0 : ℝ := virasoroDeltaChart c 0 with ht0_def
  set tm : ℝ := virasoroDeltaChart c ρ' with htm_def
  set th : ℝ := c * (xiStar / 2) ^ 2 / 3 with hth_def
  set tp : ℝ := virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re with htp_def
  have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  have ht0_pos : 0 < t0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; exact hA2_nn)
  have hth_pos : 0 < th := by positivity
  obtain ⟨hth_tp, hBw⟩ := hWP hc_wp hwf hR_lo hR_rbar
  have hSW' := hSW hc_sw hwf hR_lo hRrm
  obtain ⟨htp_t0, hBl⟩ := hLobe hc_L hwf hR_lo hR_hi
  obtain ⟨hint_E, hE⟩ := hEp hc10000 hwf hρA hρ0 hKm hfar hmom
  have hS := hD hc_D hwf
  have htp_tm : tp ≤ tm := htp_t0.trans ht0_tm
  have htp_pos : 0 < tp := hth_pos.trans_le hth_tp
  have htm_pos : 0 < tm := ht0_pos.trans_le ht0_tm
  have hηP : c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ)) ≤
      (Cp + 1) * c ^ (-(4 / 3 : ℝ)) := by
    have hcm : c⁻¹ * c ^ (-(1 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    have h1 : lowerEta virasoroProblem virasoroPhi c g R ≤ Cp * c ^ (-(1 / 3 : ℝ)) :=
      hη.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hc0.le _))
    calc c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))
        ≤ c⁻¹ * (Cp * c ^ (-(1 / 3 : ℝ))) + c ^ (-(4 / 3 : ℝ)) := by
          gcongr
      _ = (Cp + 1) * c ^ (-(4 / 3 : ℝ)) := by rw [← hcm]; ring
  have hP0 : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hcm2 : c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ))) = K_m * c ^ (-(4 / 3 : ℝ)) := by
    rw [← mul_assoc, mul_comm c⁻¹, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hsc_int : IntegrableOn (fun t => virasoroDm c g t * lowerSc Gout c (√(3 * t / c))) (Ioi t0) :=
    virasoroDm_int_mul hc10000 hwf ht0_pos.le (continuousOn_lowerSc_Ioi_delta0 hc10000)
      (fun t ht => lowerSc_abs_le_one hc10000 ht)
  have hW_int : IntegrableOn (fun t => virasoroDm c g t * virasoroDualW c t) (Ioi th) :=
    virasoroDm_int_mul hc10000 hwf hth_pos.le
      ((continuousOn_virasoroDualW hc0 hε).mono Ioi_subset_Ici_self)
      (fun t ht => virasoroDualW_bdd hc10000 (le_of_lt ht))
  have hY_split : ∫ t in Ioi t0, virasoroDm c g t * lowerSc Gout c (√(3 * t / c)) =
      (∫ t in Ioc t0 tm, virasoroDm c g t * lowerSc Gout c (√(3 * t / c))) +
        ∫ t in Ioi tm, virasoroDm c g t * lowerSc Gout c (√(3 * t / c)) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht0_tm]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hsc_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
      (hsc_int.mono_set (Ioi_subset_Ioi ht0_tm))
  set ω0 : ℝ := virasoroOmega xiStar with hω0_def
  have hS1_eq : ∫ t in Ioi t0, virasoroDm c g t *
        ((1 - virasoroOmega (√(3 * t / c)) / c) * lowerSc Gout c (√(3 * t / c))) =
      (1 - ω0 / c) * (∫ t in Ioi t0, virasoroDm c g t * lowerSc Gout c (√(3 * t / c))) -
        c⁻¹ * ∫ t in Ioi t0, virasoroDm c g t *
          ((virasoroOmega (√(3 * t / c)) - ω0) * lowerSc Gout c (√(3 * t / c))) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_sub (hsc_int.const_mul _) (hint_E.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  have hS2_split : ∫ t in Ioi th, virasoroDm c g t * virasoroDualW c t =
      (∫ t in Ioc th tp, virasoroDm c g t * virasoroDualW c t) +
        (∫ t in Ioc tp tm, virasoroDm c g t * virasoroDualW c t) +
          ∫ t in Ioi tm, virasoroDm c g t * virasoroDualW c t := by
    have h1 : ∫ t in Ioi th, virasoroDm c g t * virasoroDualW c t =
        (∫ t in Ioc th tp, virasoroDm c g t * virasoroDualW c t) +
          ∫ t in Ioi tp, virasoroDm c g t * virasoroDualW c t := by
      rw [← Ioc_union_Ioi_eq_Ioi hth_tp]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hW_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
        (hW_int.mono_set (Ioi_subset_Ioi hth_tp))
    have h2 : ∫ t in Ioi tp, virasoroDm c g t * virasoroDualW c t =
        (∫ t in Ioc tp tm, virasoroDm c g t * virasoroDualW c t) +
          ∫ t in Ioi tm, virasoroDm c g t * virasoroDualW c t := by
      rw [← Ioc_union_Ioi_eq_Ioi htp_tm]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hW_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hth_tp)))
        (hW_int.mono_set (Ioi_subset_Ioi (hth_tp.trans htp_tm)))
    rw [h1, h2]; ring
  set X : ℝ := ∫ v in (0 : ℝ)..R, (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
    Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) with hX_def
  have hBw' : |(∫ t in Ioc tp tm, virasoroDm c g t * virasoroDualW c t) + X| ≤
      C_wp * ((Cp + 1) * c ^ (-(4 / 3 : ℝ))) := by
    rw [← intervalIntegral.integral_of_le htp_tm]
    exact hBw.trans (mul_le_mul_of_nonneg_left hηP hCwp)
  have hYw_eq : ∫ t in Ioc t0 tm, virasoroDm c g t * lowerSc Gout c (√(3 * t / c)) =
      M⁻¹ * ∫ t in t0..tm, (g t * virasoroProblem.cardyV (c / 12) t) *
        lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
        Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
          2 * π * c * cumulN (√(3 * t / c))) := by
    rw [intervalIntegral.integral_of_le ht0_tm, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    unfold virasoroDm lowerSc
    rw [← hM_def, div_eq_inv_mul]; ring
  have hYw' : |(∫ t in Ioc t0 tm, virasoroDm c g t * lowerSc Gout c (√(3 * t / c))) + X| ≤
      C_sw * ((Cp + 1) * c ^ (-(4 / 3 : ℝ))) := by
    rw [hYw_eq]
    exact hSW'.trans (mul_le_mul_of_nonneg_left hηP hCsw)
  have hBo_Yo : (∫ t in Ioi tm, virasoroDm c g t * virasoroDualW c t) -
      (∫ t in Ioi tm, virasoroDm c g t * lowerSc Gout c (√(3 * t / c))) =
      ∫ t in Ioi tm, virasoroDm c g t * (virasoroDualW c t - lowerSc Gout c (√(3 * t / c))) := by
    rw [← integral_sub (hW_int.mono_set (Ioi_subset_Ioi (hth_tp.trans htp_tm)))
      (hsc_int.mono_set (Ioi_subset_Ioi ht0_tm))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  have hO := hOut hc_o hxo ((virasoroDm_int hc10000 hwf).mono_set (Ioi_subset_Ioi htm_pos.le))
  have hO' : |(∫ t in Ioi tm, virasoroDm c g t * virasoroDualW c t) -
      (∫ t in Ioi tm, virasoroDm c g t * lowerSc Gout c (√(3 * t / c)))| ≤
      D * K_m * c ^ (-(4 / 3 : ℝ)) := by
    rw [hBo_Yo]
    refine hO.trans ?_
    have : D * c⁻¹ * ∫ t in Ioi tm, |virasoroDm c g t| ≤ D * c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hfar (by positivity)
    calc _ ≤ D * c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ))) := this
      _ = D * (c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ)))) := by ring
      _ = D * K_m * c ^ (-(4 / 3 : ℝ)) := by rw [hcm2]; ring
  have hE' : |c⁻¹ * ∫ t in Ioi t0, virasoroDm c g t *
      ((virasoroOmega (√(3 * t / c)) - ω0) * lowerSc Gout c (√(3 * t / c)))| ≤
      Ce * K_m * c ^ (-(4 / 3 : ℝ)) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hc0)]
    calc c⁻¹ * |∫ t in Ioi t0, virasoroDm c g t *
          ((virasoroOmega (√(3 * t / c)) - ω0) * lowerSc Gout c (√(3 * t / c)))|
        ≤ c⁻¹ * (Ce * K_m * c ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hc0.le)
      _ = Ce * (c⁻¹ * (K_m * c ^ (-(1 / 3 : ℝ)))) := by ring
      _ = Ce * K_m * c ^ (-(4 / 3 : ℝ)) := by rw [hcm2]; ring
  have hω0 : |ω0| ≤ 100 := virasoroOmega_bdd (by linarith only [hxi])
  have hBl' : |∫ t in Ioc th tp, virasoroDm c g t * virasoroDualW c t| ≤ c ^ (-(4 / 3 : ℝ)) := hBl
  have hSa : |(∫ t in Ioi t0, virasoroDm c g t *
        ((1 - virasoroOmega (√(3 * t / c)) / c) * lowerSc Gout c (√(3 * t / c)))) +
      ∫ t in Ioi th, virasoroDm c g t * virasoroDualW c t| ≤ C_D * c ^ (-(4 / 3 : ℝ)) := hS
  have key := dual_assembly_arith hc10000 hω0 hY_split hS1_eq hS2_split hSa hBw' hYw' hO' hBl' hE'
  have hYall : (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
      (∫ t in Ioi t0, g t * virasoroProblem.cardyV (c / 12) t * lowerSc Gout c (√(3 * t / c))) =
      ∫ t in Ioi t0, virasoroDm c g t * lowerSc Gout c (√(3 * t / c)) := by
    rw [← hM_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold virasoroDm; rw [← hM_def, div_eq_inv_mul]; ring
  rw [hYall]
  refine key.trans (le_of_eq ?_)
  show 2 * _ = 2 * C₀ * c ^ (-(4 / 3 : ℝ))
  dsimp only [C₀]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_dual_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_dual_pairing_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_dual_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoro_dual_pairing_bound

end
end FormalResearch.ModularBootstrap.FiveTerm
