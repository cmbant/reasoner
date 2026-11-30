module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBWeakInstance
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQUniform
public import FormalResearch.ModularBootstrap.Mixtures.SourceO1Lower
public import FormalResearch.ModularBootstrap.Mixtures.SourceYVUniform
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBQuantC1
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBArc
public import FormalResearch.ModularBootstrap.FoldTip.TwoEdgeSubUniform

/-!
# Theorem `FT-L.FW` (`wone:ftlfw`) at a general strict Hermite--Biehler level with vacuum slack, for `CommonSource`

Slack port of `Mixtures/SourceHBMain` (`wone:slack`): the feasible set is `HBFeasibleSlackSrc` (vacuum error
`C_vac c'^{-1/3}`), the two-edge data are `SubViolators` over the weak HB instances (`bootstrapWeakHB_of_YVForHBSrc`,
`Υ ≡ 1`), and the lower bound is `ft_sub_uniform` (Proposition FT-Sub with the explicit remainder).

* `twoEdgeInstance_of_YVForHBSrc`: `ChartCoverage` and `SubViolators` for `HBFeasibleSlackSrc` on the chart
  `foldChartOfLemmaQSrc Q` (`u_* = t_{m₀}`, `θ = hbThetaW D`, `a_N = hbANW D`, `W_top = hbTopWeights D`).
* `ftlfw_hb_commonSource_slack`: the lower bound `T ≥ ξ̄ c' + c_* |t_{m₀}| c'^{1/3} - D_-` for every slack-feasible test
  `g` of `C.src` (`D.Q ≠ 0`, and `D.Q = 0` through `ft_commonSource_twoEdge_slack`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart FormalResearch.SignUncertainty FoldTip TwoLevel

/-- The slack-feasible set of `wone:ftlfw` for `C.src` at the HB level `D` with vacuum error `C_vac c'^{-1/3}` and
offset bound `R_off`: `T` is the threshold of a test `g` with `IsSlackFeasible (c'/12) T (C_vac c'^{-1/3}) g` and
`g(t s) ≥ 0` at points `t s`, `|t s - (ξ̄ c' - c_* c'^{1/3} s)| ≤ R_off`, for the prescribed sites `s = t_j`, `1 ≤ j < m₀`. -/
def HBFeasibleSlackSrc (C : CommonSource) (D : ShellHBData) (C_vac R_off c' T : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (t : ℝ → ℝ), (∀ s ∈ D.S.erase D.tm,
      |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) ∧
    C.src.IsSlackFeasible (c' / 12) T (C_vac * c' ^ (-(1 / 3 : ℝ))) g

/-- **Violator family and chart coverage of the slack `CommonSource` HB problem** (Steps 0-4 of `wone:ftlfw` at a strict
level `D` with `D.Q ≠ 0`, with vacuum slack `C_vac ≥ 0`; the input of Theorem FT-2E with `Υ ≡ 1`).  At scale `0 < b ≤ Q.bV`
with `2 b² ≤ Q.scaleThresh`, for `R_off ≥ 0` there are bootstrap parameters `P` and `C₁ ≥ Q.cQ` with
`max C₀ (tebC2 P) ≤ C₁` such that `|t_{m₀}| ≤ U_C` for `C ≥ C₁`, `ChartCoverage` holds for `HBFeasibleSlackSrc C D C_vac R_off`
on the chart `foldChartOfLemmaQSrc Q`, and `SubViolators` holds with `u_* = t_{m₀}`, `θ = hbThetaW D`, `a_N = hbANW D`,
`W_top = hbTopWeights D`, `C_N = tebLambdaN P W_top`, `Υ ≡ 1`. -/
theorem twoEdgeInstance_of_YVForHBSrc_slack {C : CommonSource} (Q : LemmaQSrcData C) (D : ShellHBData)
    (hQ : D.Q ≠ 0) {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ Q.bV) (hScale : 2 * b ^ 2 ≤ Q.scaleThresh)
    {R_off : ℝ} (hR_off : 0 ≤ R_off) {C_vac : ℝ} (hC_vac : 0 ≤ C_vac) :
    ∃ (P : BootstrapParams) (C₁ : ℝ), Q.cQ ≤ C₁ ∧
      max (foldChartOfLemmaQSrc Q).C0 (tebC2 P) ≤ C₁ ∧
      (∀ C_c : ℝ, C₁ ≤ C_c → |D.tm| ≤ (foldChartOfLemmaQSrc Q).U C_c) ∧
      (foldChartOfLemmaQSrc Q).ChartCoverage (HBFeasibleSlackSrc C D C_vac R_off) D.tm C₁ ∧
      SubViolators (foldChartOfLemmaQSrc Q) P (hbThetaW D) (hbANW D) C_vac (tebLambdaN P (hbTopWeights D))
        (fun _ => 1) (HBFeasibleSlackSrc C D C_vac R_off) D.tm C₁ := by
  obtain ⟨C_fb, c_YV, hC_fb, hc_YV, hYVat⟩ :=
    yvInputForSrc_of_scaleCompat_thr Q (A_thr := |D.tm| + 1) (by positivity) hb_pos hb_le hScale
  obtain ⟨c_Q1, C_gap, κ_gap, hC_gap, hκ_gap, hQ1⟩ := lemmaQSrc_part1_slack Q
  set D₁ : ℝ := (R_off + 1) / cStar with hD₁_def
  have hD₁ : 0 < D₁ := by rw [hD₁_def]; exact div_pos (by linarith) cStar_pos
  have hR_lim : Tendsto (fun c' : ℝ => Q.AC c' ^ 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos two_pos (pow_pos Q.bV_pos 2))).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with c' hc'; rw [Q.AC_sq c' hc'])
  have hexp_lim : Tendsto (fun c' : ℝ => C_gap * Real.exp (-κ_gap * c')) atTop (𝓝 0) := by
    have ht : Tendsto (fun c' : ℝ => -κ_gap * c') atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa only [mul_zero, Function.comp] using (Real.tendsto_exp_atBot.comp ht).const_mul C_gap
  have hς_nn : ∀ᶠ c' : ℝ in atTop, 0 ≤ Q.sigma c' := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c' hc'; exact Q.sigma_nonneg hc'
  have hδ_lim : Tendsto (fun c' : ℝ => C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    have hη_lim : Tendsto (fun c' : ℝ => C_vac * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul C_vac
    simpa only [add_zero] using hexp_lim.add hη_lim
  have hδ_nn : ∀ᶠ c' : ℝ in atTop, 0 ≤ C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c' hc'
    exact add_nonneg (mul_nonneg hC_gap.le (Real.exp_pos _).le) (mul_nonneg hC_vac (Real.rpow_nonneg hc' _))
  obtain ⟨c_1, hc_1, hQuant⟩ :=
    teb_quant_c1_hb_typeII D Q.hC0 hD₁.le (hbZeroGapBelow_pos D) (fun c' => Q.AC c' ^ 2) Q.sigma
      (fun c' => C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ))) hR_lim hς_nn Q.sigma_tendsto_zero hδ_nn hδ_lim
  obtain ⟨T₀, hT₀_100, hcirc⟩ := airyPQ_good_circle_real D.P D.Q hQ
  set M_S : ℝ := D.S.sup' D.S_nonempty (fun s => |s|) with hM_S_def
  have htm_M : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
  have hM_S_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) htm_M
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  let P := bootstrapParamsForHBSrcW Q D b hb_pos C_fb hC_fb C_gap κ_gap hκ_gap (lineCaW (|D.tm| + 1)) D₁ hD₁
  have h_asymp := sigma_arc_eventuallyFor_src Q hb_pos
  set L₀ : ℝ := T₀ + M_S + D₁ + 14 * |D.tm| + 20 with hL₀_def
  have h_rp : ∀ᶠ c' : ℝ in atTop, L₀ ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by
    have ht : Tendsto (fun c' : ℝ => b ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (pow_pos hb_pos 2)
    exact ht.eventually_ge_atTop _
  have h_xi : ∀ᶠ c' : ℝ in atTop, chartParams.C_xi * (M_S + D₁) ^ 2 ≤ c' ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
  have h_d1 : ∀ᶠ c' : ℝ in atTop, D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul D₁
    rw [mul_zero] at h
    exact h (Iic_mem_nhds (by norm_num))
  have h_all := h_asymp.and (h_rp.and (h_xi.and (h_d1.and (eventually_ge_atTop
    (max Q.cQ (max c_YV (max c_Q1 (max c_1 (max 1 (max (tebC2 P) ((4 * C_vac) ^ 3)))))))))))
  obtain ⟨C₀', hC₀'⟩ := eventually_atTop.mp h_all
  set Mx : ℝ := max Q.cQ (max c_YV (max c_Q1 (max c_1 (max 1 (max (tebC2 P) ((4 * C_vac) ^ 3)))))) with hMx_def
  set C₁ : ℝ := max C₀' Mx with hC₁_def
  have hMx : Mx ≤ C₁ := le_max_right _ _
  have hC1_Q : Q.cQ ≤ C₁ := (le_max_left _ _).trans hMx
  have hC1_teb : tebC2 P ≤ C₁ := by
    refine le_trans ?_ hMx
    simp only [hMx_def, le_max_iff, le_refl, true_or, or_true]
  have hbig : ∀ {c' : ℝ}, C₁ ≤ c' →
      ((3 * π) ^ (12 : ℕ) ≤ c' ∧ 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) ∧ Q.sigma c' ≤ 1 / 2 ∧
        Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1) ∧
      (L₀ ≤ b ^ 2 * c' ^ (2 / 3 : ℝ)) ∧
      (chartParams.C_xi * (M_S + D₁) ^ 2 ≤ c' ^ (1 / 3 : ℝ)) ∧
      (D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4) ∧
      (Mx ≤ c') := by
    intro c' hc'
    exact hC₀' c' ((le_max_left _ _).trans hc')
  have hMx_parts : ∀ {c' : ℝ}, Mx ≤ c' → Q.cQ ≤ c' ∧ c_YV ≤ c' ∧ c_Q1 ≤ c' ∧ c_1 ≤ c' ∧ 1 ≤ c' ∧
      tebC2 P ≤ c' ∧ (4 * C_vac) ^ 3 ≤ c' := by
    intro c' h
    simpa only [hMx_def, max_le_iff, and_assoc] using h
  -- the data at scale `c' ≥ C₁`
  have core : ∀ {c' T : ℝ}, C₁ ≤ c' → ∀ {g : ℝ → ℝ} {t : ℝ → ℝ},
      (∀ s ∈ D.S.erase D.tm, |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧
        0 ≤ g (t s)) →
      C.src.IsSlackFeasible (c' / 12) T (C_vac * c' ^ (-(1 / 3 : ℝ))) g →
      T < virasoroDeltaChart c' D.tm →
      D.tm < virasoroUT c' T ∧ |virasoroUT c' T| ≤ Q.AC c' ^ 2 ∧
      virasoroDeltaChart c' (virasoroUT c' T) = T ∧
      ∃ I : BootstrapWeakCore P,
        I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
        I.c = c' ∧ I.x_tilde = virasoroUT c' T - D.tm ∧ I.C_N = tebLambdaN P (hbTopWeights D) ∧
        I.θ = hbThetaW D ∧ I.a_N = hbANW D ∧ I.C_vac = C_vac := by
    intro c' T hc' g t ht hg hT_lt
    obtain ⟨⟨h_c12, h_b48, hς_half, hς_arc⟩, h_L0, h_xi', h_d1', hMx'⟩ := hbig hc'
    obtain ⟨hc'_Qenv, hc'_YV, hc'_Q1, hc'_1, hc'_one, hc'_teb, hc'_vac⟩ := hMx_parts hMx'
    have hη_le : C_vac * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := vac_eta_le_quarter hC_vac hc'_vac
    have hη_nn : 0 ≤ C_vac * c' ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hC_vac (Real.rpow_nonneg (by linarith [Q.hcQ_10000]) _)
    have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
    have hc'_pos : 0 < c' := by linarith
    have hA2_le : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le
    have hA2b_eq : chartACAt b c' ^ 2 = 2 * (b ^ 2 * c' ^ (2 / 3 : ℝ)) := by
      rw [chartACAt_sq b c' hc'_pos.le]; ring
    obtain ⟨hM_pos, hdl_bd, hdl_half, hT_A2⟩ := hQ1 hc'_Q1 hη_le hg
    have hQ2 := Q.part2 hc'_Qenv hg.1 hM_pos
    have hQ3 := Q.part3 hc'_Qenv hg
    have h0 : 0 ≤ C_gap * Real.exp (-κ_gap * c') := mul_nonneg hC_gap.le (Real.exp_pos _).le
    have hz_abs : |D.tm| ≤ Q.AC c' ^ 2 := by
      linarith [abs_nonneg D.tm, hT₀_100, hM_S_nn, hD₁, hL₀_def, hA2_le, hA2b_eq, h_L0]
    have hz_lo : -(Q.AC c' ^ 2) ≤ D.tm := by linarith [neg_abs_le D.tm]
    have hz_hi : D.tm ≤ Q.AC c' ^ 2 := by linarith [le_abs_self D.tm]
    obtain ⟨huT_gt, huT_AC, huT_Δ⟩ := uT_facts_src Q (z := D.tm) hc'_Qenv hz_lo hz_hi hT_A2.le hT_lt
    set u_T := virasoroUT c' T with hu_T
    have huT_abs : |u_T| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨by linarith [neg_abs_le D.tm], huT_AC⟩
    have hanti := Q.deltaChart_strictAnti hc'_pos
    have hA2_nn : 0 ≤ Q.AC c' ^ 2 := sq_nonneg _
    have hT_lt_A : T < virasoroDeltaChart c' (-(Q.AC c' ^ 2)) :=
      hT_lt.trans_le (hanti.antitoneOn ⟨le_rfl, by linarith⟩ ⟨hz_lo, hz_hi⟩ hz_lo)
    -- sign of `psiTildeSrc` on `[-A², u_T]`
    have hsign : ∀ x ∈ Icc (-(Q.AC c' ^ 2)) u_T, 0 ≤ (psiTildeSrc C.src c' g (x : ℂ)).re := by
      intro x hx
      have hxA : |x| ≤ Q.AC c' ^ 2 := abs_le.mpr ⟨hx.1, hx.2.trans huT_AC⟩
      have hT_le : T ≤ virasoroDeltaChart c' x := by
        rw [← huT_Δ]
        exact hanti.antitoneOn (abs_le.mp hxA) (abs_le.mp huT_abs) hx.2
      exact hQ3.1 x hxA hT_le
    -- the prescribed points
    have hd_nn : 0 ≤ D₁ * c' ^ (-(1 / 3 : ℝ)) := by positivity
    have hc13 : 1 ≤ c' ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hcm_le : c' ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hc'_pos.le]; exact inv_le_one_of_one_le₀ hc13
    have hex : ∀ s ∈ D.S.erase D.tm, ∃ ũ : ℝ, |ũ - s| ≤ D₁ * c' ^ (-(1 / 3 : ℝ)) ∧
        |ũ| ≤ Q.AC c' ^ 2 ∧ 0 ≤ (psiTildeSrc C.src c' g (ũ : ℂ)).re := by
      intro s hs
      have hsS : s ∈ D.S := (Finset.mem_erase.mp hs).2
      have hs_M : |s| ≤ M_S := Finset.le_sup' (fun s => |s|) hsS
      have hwin : |s| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ M_S + D₁ := by
        linarith [mul_le_of_le_one_right hD₁.le hcm_le]
      have hwin_AC : |s| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Q.AC c' ^ 2 := by
        linarith [abs_nonneg D.tm, hwin, hA2_le, hA2b_eq, h_L0, hL₀_def, hT₀_100, hM_S_nn, hD₁]
      have hwin_err : chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) *
          (|s| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
        have hCξ := chartParams.hCxi_nn
        have hp : 0 < c' ^ (1 / 3 : ℝ) := by linarith
        have h1 : (|s| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ (M_S + D₁) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hwin 2
        have h2 : c' ^ (-(1 / 3 : ℝ)) * (c' ^ (1 / 3 : ℝ)) = 1 := by
          rw [mul_comm]; exact rpow_third_mul_rpow_neg_third hc'_pos
        calc chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (|s| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2
            ≤ chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (M_S + D₁) ^ 2 := by gcongr
          _ = c' ^ (-(1 / 3 : ℝ)) * (chartParams.C_xi * (M_S + D₁) ^ 2) := by ring
          _ ≤ c' ^ (-(1 / 3 : ℝ)) * c' ^ (1 / 3 : ℝ) := by gcongr
          _ = 1 := h2
      obtain ⟨ũ, hũ_near, hũ_Δ⟩ := Q.exists_chartPoint_near hc'_pos hR_off hD₁_def hwin_AC hwin_err
        (ht s hs).1
      have hũ_abs' : |ũ| ≤ |s| + D₁ * c' ^ (-(1 / 3 : ℝ)) := by
        calc |ũ| = |(ũ - s) + s| := by ring_nf
          _ ≤ |ũ - s| + |s| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hũ_abs : |ũ| ≤ Q.AC c' ^ 2 := hũ_abs'.trans hwin_AC
      refine ⟨ũ, hũ_near, hũ_abs, ?_⟩
      exact (hQ2.2.1 ũ hũ_abs).2.mp (by rw [hũ_Δ]; exact (ht s hs).2)
    choose! u_site hu_site using hex
    have hsites : ∀ s ∈ D.S.erase D.tm, |u_site s - s| ≤ D₁ * c' ^ (-(1 / 3 : ℝ)) ∧
        |u_site s| ≤ Q.AC c' ^ 2 ∧ 0 ≤ (psiTildeSrc C.src c' g (u_site s : ℂ)).re := hu_site
    have hD1_small : D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := h_d1'
    -- `TE.0'` at the envelope `Q.AC`
    have hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
        (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) (psiTildeSrc C.src c' g) u_T := by
      refine hQuant c' hc'_1 (psiTildeSrc C.src c' g) u_T u_site ?_ ?_ ?_ huT_gt ?_ ?_ ?_ ?_ ?_ ?_
      · exact (hQ2.1).mono fun z hz => Q.closedBall_subset_psiDom hc'_pos hz
      · intro x hx
        exact (hQ2.2.1 x (abs_le.mpr hx)).1
      · intro u hu hcut
        exact hQ2.2.2 u hu hcut
      · exact huT_AC
      · intro s hs
        obtain ⟨h1, h2, h3⟩ := hsites s hs
        exact ⟨h1, h2, by linarith⟩
      · intro x hx
        linarith [hsign x hx]
      · linarith [hQ3.2.1, h0, hη_nn]
      · have hlob := (hQ3.2.2.2.1 hT_lt_A hT_A2.le).2.2
        change (1 - C_vac * c' ^ (-(1 / 3 : ℝ))) / 2 - deltaLobeSrc C.src Q.r_1 c' g ≤
          ∫ (u : ℝ) in virasoroUT c' T..(Q.AC c' ^ 2), max 0 (-(psiTildeSrc C.src c' g ↑u).re) at hlob
        linarith [hlob, hdl_bd, h0, hη_nn]
      · intro R' hR'_mem hR'_uT
        have hT_le_R' : T ≤ virasoroDeltaChart c' (-R') := by
          rw [← huT_Δ]
          exact hanti.antitoneOn ⟨by linarith [hR'_mem.2], by linarith [hR'_mem.1]⟩
            (abs_le.mp huT_abs) hR'_uT
        exact le_trans (hQ3.2.2.2.2 R' hR'_mem.1 hR'_mem.2 hT_le_R').2 (by linarith [hdl_bd])
    -- good circle of `N`
    obtain ⟨R, hR1, hR2, hR_low⟩ := hcirc (b ^ 2 * c' ^ (2 / 3 : ℝ)) (by linarith [abs_nonneg D.tm])
    have hη_1 : C_vac * c' ^ (-(1 / 3 : ℝ)) ≤ 1 := by linarith [hη_le]
    obtain ⟨I, hI⟩ := bootstrapWeakHB_of_YVForHBSrc Q D hQ (b := b) (C_fb := C_fb) (c_YV := c_YV)
      (C_gap := C_gap) (κ_gap := κ_gap) (C_line := lineCaW (|D.tm| + 1)) (D_1 := D₁) (le_refl _)
      hb_pos hb_le hC_fb hC_gap hκ_gap hD₁ hYVat (c' := c') (T := T) (R := R) (g := g) (u_site := u_site)
      hc'_Qenv hc'_YV h_c12 h_b48 hς_half hς_arc hR1 hR2
      (max_le (by linarith [abs_nonneg D.tm]) (by linarith [abs_nonneg D.tm]))
      (by linarith [abs_nonneg D.tm]) (by linarith [abs_nonneg D.tm, abs_of_neg htm_neg]) hR_low
      hg hC_vac hη_nn le_rfl hη_1
      hdl_bd hdl_half hT_A2 hT_lt hB2 hsign hsites hD1_small
    exact ⟨huT_gt, huT_abs, huT_Δ, I, hI⟩
  have hU : ∀ C_c : ℝ, C₁ ≤ C_c → |D.tm| ≤ Q.AC C_c ^ 2 := by
    intro C_c hC
    have hC_pos : 0 < C_c := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) (hC1_Q.trans hC)
    have hA2_le : chartACAt b C_c ^ 2 ≤ Q.AC C_c ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hC_pos.le
    have hA2b_eq : chartACAt b C_c ^ 2 = 2 * (b ^ 2 * C_c ^ (2 / 3 : ℝ)) := by
      rw [chartACAt_sq b C_c hC_pos.le]; ring
    obtain ⟨⟨-, -, -, -⟩, h_L0, -, -, -⟩ := hbig hC
    linarith [abs_nonneg D.tm, hT₀_100, hM_S_nn, hD₁, hL₀_def, hA2_le, hA2b_eq, h_L0]
  have hone : (1 : ℝ) ≤ C₁ := (hMx_parts (le_refl Mx)).2.2.2.2.1.trans hMx
  refine ⟨P, C₁, hC1_Q, max_le hone hC1_teb, hU, ?_, ?_⟩
  · intro C_c hC T hfeas hT
    obtain ⟨g, t, ht, hg⟩ := hfeas
    obtain ⟨h1, h2, h3, -⟩ := core hC ht hg hT
    exact ⟨virasoroUT C_c T, ⟨g, t, ht, hg⟩, h2, h1, h3⟩
  · intro C_c hC T u hv
    obtain ⟨⟨g, t, ht, hg⟩, huU, hlt, hΔ⟩ := hv
    have hc_pos : 0 < C_c := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) (hC1_Q.trans hC)
    have hIcc : ∀ x : ℝ, |x| ≤ Q.AC C_c ^ 2 → x ∈ Icc (-(Q.AC C_c ^ 2)) (Q.AC C_c ^ 2) :=
      fun x h => abs_le.mp h
    have hT_lt : T < virasoroDeltaChart C_c D.tm := by
      rw [← hΔ]
      exact (Q.deltaChart_strictAnti hc_pos) (hIcc _ (hU C_c hC)) (hIcc _ huU) hlt
    obtain ⟨h1, h2, h3, I, hIL, hIc, hIx, hCN, hθI, haNI, hCvI⟩ := core hC ht hg hT_lt
    have hu_eq : u = virasoroUT C_c T :=
      (Q.deltaChart_strictAnti hc_pos).injOn (hIcc _ huU) (hIcc _ h2) (hΔ.trans h3.symm)
    exact ⟨I, hIc, by rw [hIx, hu_eq], hθI, haNI, hCvI, hCN, hIL⟩

/-- **`ftlfw_hb_commonSource` with vacuum slack `C_vac ≥ 0`, for `CommonSource`** (`wone:ftlfw` at every strict level,
`wone:slack`): for `R_off ≥ 0` there are `C_*`, `D_-` such that for `c' ≥ C_*` every test `g` of `C.src` that is slack-feasible
at `(c'/12, T)` with vacuum error `C_vac c'^{-1/3}`, and nonnegative at the points `t s` of the prescribed sites, satisfies
`T ≥ ξ̄ c' + c_* |t_{m₀}| c'^{1/3} - D_-`.  For `D.Q = 0` this is `ft_commonSource_twoEdge_slack`. -/
theorem ftlfw_hb_commonSource_slack (C : CommonSource) (D : ShellHBData) {C_vac : ℝ} (hC_vac : 0 ≤ C_vac)
    {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      C.src.IsSlackFeasible (c' / 12) T (C_vac * c' ^ (-(1 / 3 : ℝ))) g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  by_cases hQ : D.Q = 0
  · obtain ⟨K, C₁, hC1_Q, -, hft⟩ := ft_commonSource_twoEdge_slack Q (C_vac := C_vac) hC_vac
    have htm : D.tm = airyZero 1 := shellHBData_tm_eq_a1_of_Q_eq_zero D hQ
    have hA : Aopt = cStar * |D.tm| := by rw [htm]; rfl
    refine ⟨C₁, K, fun c' hc' T g t _ hg => ?_⟩
    have := hft c' hc' T ⟨g, hg⟩
    rw [hA] at this
    exact this
  · obtain ⟨P, C₁, hC1_Q, hC1, hU, hcov, hviol⟩ :=
      twoEdgeInstance_of_YVForHBSrc_slack Q D hQ Q.bvChoice_pos Q.bvChoice_le Q.bvChoice_scaleCompat hR_off hC_vac
    have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
    have h := ft_sub_uniform (foldChartOfLemmaQSrc Q) P (hbThetaW_pos D) (hbANW_pos D) hC_vac
      (htm_neg) hC1 (fun C_c hC => hU C_c hC) hcov hviol
    refine ⟨C₁, twoEdgeKminus (foldChartOfLemmaQSrc Q) D.tm
      (subK P (hbThetaW D) (hbANW D) C_vac (tebLambdaN P (hbTopWeights D))) (min P.δ_star (min P.η_0 1)),
      fun c' hc' T g t ht hg => ?_⟩
    have h1 := h c' hc' T ⟨g, t, ht, hg⟩
    have hβ : (foldChartOfLemmaQSrc Q).β = 1 / cStar := rfl
    have hξ : (foldChartOfLemmaQSrc Q).ξs = xiBar := rfl
    have hslope : |D.tm| / (foldChartOfLemmaQSrc Q).β = cStar * |D.tm| := by
      rw [hβ]; field_simp
    rw [hξ, hslope] at h1
    exact h1


/-- info: 'FormalResearch.ModularBootstrap.Mixtures.twoEdgeInstance_of_YVForHBSrc_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.twoEdgeInstance_of_YVForHBSrc_slack

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ftlfw_hb_commonSource_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ftlfw_hb_commonSource_slack

end FormalResearch.ModularBootstrap.Mixtures
