module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkWeakInstance
public import FormalResearch.ModularBootstrap.Mixtures.SourceYVUniform
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQGap
public import FormalResearch.ModularBootstrap.Mixtures.SourceO1Lower
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQUniform
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBAux
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapClarkHBAux
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWLine
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuantC1Clark
public import FormalResearch.ModularBootstrap.FoldTip.TwoEdgeSubUniform

/-!
# The uniform two-edge instance for `CommonSource` with vacuum slack (`wone:genlower`(2) with slack)

Slack port of `twoEdgeInstance_of_YVForClassSrc` (`FixedWeightBand.twoEdgeInstance_of_YVForClark` with the source
feasibility `CommonSource`): the test `g` is slack-feasible with vacuum error `η = C_vac c'^{-1/3}`
(`TwoLevelFeasibleSlackSrc`), the violators are `SubViolators` (weak Clark instances, `Υ ≡ 1`), and the bound is
`ft_sub_uniform`.

* `lemmaQSrc_part1_slack`: Lemma Q part (1) for slack tests with `η ≤ 1/4`.
* `twoEdgeInstance_of_YVForClassSrc`: the slack instance, with the shared `(P, W_top)`.
* `genlower_two_src_slack`: `wone:genlower`(2) with vacuum slack.  `genlower_two_src` (zero slack) is its `C_vac = 0`
  case in `Mixtures/SourceClarkUniform`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing PoissonJensen TipFront
  ConcreteBootstrap FixedWeightTip FormalResearch.SignUncertainty TwoLevel FixedWeightBand FoldTip
  FormalResearch.ModularBootstrap.Chart FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Chart

/-- The slack-feasible set of the source two-level problem with vacuum error `C_vac c'^{-1/3}`: `T` is the threshold of
a test `g` with `IsSlackFeasible (c'/12) T (C_vac c'^{-1/3}) g`, `g(t₁) ≥ 0` at some `t₁` with
`|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off`. -/
def TwoLevelFeasibleSlackSrc (C : CommonSource) (C_vac A₁ R_off c' T : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (t₁ : ℝ), |t₁ - (xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ))| ≤ R_off ∧ 0 ≤ g t₁ ∧
    C.src.IsSlackFeasible (c' / 12) T (C_vac * c' ^ (-(1 / 3 : ℝ))) g

/-- **Lemma Q part (1) with vacuum slack**: for `c' ≥ c_gap` and slack tests with `η ≤ 1/4`, the same bounds as
`lemmaQSrc_part1_uniform` (`δ_lobe ≤ C_gap e^{-κ c'}`, `δ_lobe < 1/2`, `Δ(A_{c'}²) < T`). -/
theorem lemmaQSrc_part1_slack {C : CommonSource} (Q : LemmaQSrcData C) :
    ∃ c_gap C_gap κ_gap : ℝ, 0 < C_gap ∧ 0 < κ_gap ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ}, c_gap ≤ c' → η ≤ 1 / 4 →
        C.src.IsSlackFeasible (c' / 12) T η g →
          0 < C.src.cardyNorm (c' / 12) g ∧
          deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c') ∧
          deltaLobeSrc C.src Q.r_1 c' g < 1 / 2 ∧
          virasoroDeltaChart c' (Q.AC c' ^ 2) < T := by
  obtain ⟨c_gap, C_gap, κ_gap, -, -, -, -, hC, hκ, h⟩ :=
    deltaLobeSrc_gap_of_common_slack C Q.D Q.hr1_pos Q.hr1_le
  exact ⟨c_gap, C_gap, κ_gap, hC, hκ, fun {c' T η g} hc' hη hwf => h hc' hη hwf⟩

set_option maxHeartbeats 400000 in
/-- **The uniform two-edge instance for `CommonSource`** (`wone:genlower`(2) at the Clark pairs, `m₀ = 2`): for every compact
`K ⊂ (a₁, ∞)`, `R_off ≥ 0` and `C_vac ≥ 0` there are bootstrap parameters `P`, `W_top ≥ 0`, `C₁ ≥ Q.cQ` with `max C₀ (tebC2 P) ≤ C₁` such
that the chart `foldChartOfLemmaQSrc Q` satisfies, for every `u₁ ∈ K` (`u_* = z₂(α(u₁))`, `A₁ = -c_* u₁`), `ChartCoverage` and
`SubViolators` (the weak Clark instances, `Υ ≡ 1`) for `TwoLevelFeasibleSlackSrc C C_vac (-c_* u₁) R_off`. -/
theorem twoEdgeInstance_of_YVForClassSrc {C : CommonSource} (Q : LemmaQSrcData C)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Ioi (airyZero 1)) {R_off : ℝ} (hR_off : 0 ≤ R_off)
    {C_vac : ℝ} (hC_vac : 0 ≤ C_vac) :
    ∃ (P : BootstrapParams) (W_top C₁ : ℝ), 0 ≤ W_top ∧ Q.cQ ≤ C₁ ∧
      max (foldChartOfLemmaQSrc Q).C0 (tebC2 P) ≤ C₁ ∧
      (∀ C' : ℝ, C₁ ≤ C' → ∀ u₁ ∈ K, |clarkNode (clarkAngle u₁) 2| ≤ (foldChartOfLemmaQSrc Q).U C') ∧
      ∀ u₁ ∈ K,
        (foldChartOfLemmaQSrc Q).ChartCoverage (TwoLevelFeasibleSlackSrc C C_vac (-cStar * u₁) R_off)
          (clarkNode (clarkAngle u₁) 2) C₁ ∧
        SubViolators (foldChartOfLemmaQSrc Q) P (tebThetaHB P W_top) (P.κ_star / (512 * P.w_star)) C_vac
          (tebLambdaN P W_top) (fun _ => 1) (TwoLevelFeasibleSlackSrc C C_vac (-cStar * u₁) R_off)
          (clarkNode (clarkAngle u₁) 2) C₁ := by
  have hcS := cStar_pos
  have hA_cap : 0 < secondLevelAThr := by unfold secondLevelAThr; positivity
  obtain ⟨C_fb, c_YV, hC_fb, hc_YV, hYVall⟩ :=
    yvInputForSrc_uniform Q (A_cap := secondLevelAThr) hA_cap Q.bvChoice_pos Q.bvChoice_le
      Q.bvChoice_scaleCompat
  set b : ℝ := Q.bvChoice with hb_def
  have hb_pos : 0 < b := Q.bvChoice_pos
  have hb_le : b ≤ Q.bV := Q.bvChoice_le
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
  have hδ_lim : Tendsto (fun c' : ℝ => C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    have hη_lim : Tendsto (fun c' : ℝ => C_vac * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul C_vac
    simpa only [add_zero] using hexp_lim.add hη_lim
  have hρ_lim : Tendsto (fun c' : ℝ => D₁ * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul D₁
  have hς_nn : ∀ᶠ c' : ℝ in atTop, 0 ≤ Q.sigma c' := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c' hc'; exact Q.sigma_nonneg hc'
  have hδ_nn : ∀ᶠ c' : ℝ in atTop, 0 ≤ C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c' hc'
    exact add_nonneg (mul_nonneg hC_gap.le (Real.exp_pos _).le) (mul_nonneg hC_vac (Real.rpow_nonneg hc' _))
  obtain ⟨δ, κ, C₁', hδ, hδ_half, hκ, hC₁', c_1, hc_1, hQuant⟩ :=
    teb_quant_c1_clark_typeII_firstLevel Q.hC0 (fun c' => Q.AC c' ^ 2) Q.sigma
      (fun c' => C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)))
      (fun c' => D₁ * c' ^ (-(1 / 3 : ℝ)))
      hR_lim hς_nn Q.sigma_tendsto_zero hδ_nn hδ_lim hρ_lim hK hKsub
  obtain ⟨Cs, ws, κs, ηs, Ws, Rs, hCs, hws, hκs, hηs, hWs, hnodes⟩ :=
    pnodes_clark_constants_uniform hK hKsub hκ hC₁'
  obtain ⟨c_η, hc_η, hclose⟩ := clark_uT_close_firstLevel Q.hC0 (fun c' => Q.AC c' ^ 2) Q.sigma
    (fun c' => C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)))
      (fun c' => D₁ * c' ^ (-(1 / 3 : ℝ)))
    hR_lim hς_nn Q.sigma_tendsto_zero hδ_nn hδ_lim hρ_lim hK hKsub hηs
  obtain ⟨σ, hσ, hsin⟩ := exists_sin_lower_clarkAngle hK hKsub
  obtain ⟨μ₀, hμ₀, k₀, hk₀, hArcAll⟩ := quad_arc_boundClarkSrc Q hσ
  let P := bootstrapParamsClarkSrcW Q b hb_pos C_fb hC_fb C_gap κ_gap hκ_gap
    (lineCaW secondLevelAThr) μ₀ hμ₀ D₁ δ Cs ws κs ηs hD₁ hδ hCs hws hκs hηs
  have h_asymp := sigma_arc_eventuallyFor_src Q hb_pos
  have h_rp : ∀ᶠ c' : ℝ in atTop, (k₀ : ℝ) + Rs + D₁ + 3 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by
    have ht : Tendsto (fun c' : ℝ => b ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (pow_pos hb_pos 2)
    exact ht.eventually_ge_atTop _
  have h_xi : ∀ᶠ c' : ℝ in atTop, chartParams.C_xi * (Rs + D₁) ^ 2 ≤ c' ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
  set Mx : ℝ := max Q.cQ (max c_YV (max c_Q1 (max c_1 (max c_η (max 1 (max (tebC2 P) ((4 * C_vac) ^ 3))))))) with hMx_def
  have h_all := h_asymp.and (h_rp.and (h_xi.and (eventually_ge_atTop Mx)))
  obtain ⟨C₀', hC₀'⟩ := eventually_atTop.mp h_all
  set C₁ : ℝ := max C₀' Mx with hC₁_def
  have hMx : Mx ≤ C₁ := le_max_right _ _
  have hC1_Q : Q.cQ ≤ C₁ := (le_max_left _ _).trans hMx
  have hC1_teb : tebC2 P ≤ C₁ := by
    refine le_trans ?_ hMx
    simp only [hMx_def, le_max_iff, le_refl, true_or, or_true]
  have hbig : ∀ {c' : ℝ}, C₁ ≤ c' →
      ((3 * π) ^ (12 : ℕ) ≤ c' ∧ 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) ∧ Q.sigma c' ≤ 1 / 2 ∧
        Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1) ∧
      ((k₀ : ℝ) + Rs + D₁ + 3 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ)) ∧
      (chartParams.C_xi * (Rs + D₁) ^ 2 ≤ c' ^ (1 / 3 : ℝ)) ∧ (Mx ≤ c') := by
    intro c' hc'
    exact hC₀' c' ((le_max_left _ _).trans hc')
  have hMx_parts : ∀ {c' : ℝ}, Mx ≤ c' → Q.cQ ≤ c' ∧ c_YV ≤ c' ∧ c_Q1 ≤ c' ∧ c_1 ≤ c' ∧ c_η ≤ c' ∧
      1 ≤ c' ∧ tebC2 P ≤ c' ∧ (4 * C_vac) ^ 3 ≤ c' := by
    intro c' h
    simpa only [hMx_def, max_le_iff, and_assoc] using h
  have hAC_big : ∀ {c' : ℝ}, C₁ ≤ c' → 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) →
      2 * (b ^ 2 * c' ^ (2 / 3 : ℝ)) ≤ Q.AC c' ^ 2 := by
    intro c' hc' h48
    have hc'_pos : 0 < c' := by
      have := Q.hcQ_10000
      linarith [hC1_Q.trans hc']
    have hA2 : chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 := Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le
    rw [chartACAt_sq b c' hc'_pos.le] at hA2
    linarith [hA2]
  -- the data at scale `c' ≥ C₁`
  have core : ∀ {c' T : ℝ}, C₁ ≤ c' → ∀ u₁ ∈ K, ∀ {g : ℝ → ℝ} {t₁ : ℝ},
      |t₁ - (xiBar * c' + (-cStar * u₁) * c' ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      C.src.IsSlackFeasible (c' / 12) T (C_vac * c' ^ (-(1 / 3 : ℝ))) g →
      T < virasoroDeltaChart c' (clarkNode (clarkAngle u₁) 2) →
      clarkNode (clarkAngle u₁) 2 < virasoroUT c' T ∧ |virasoroUT c' T| ≤ Q.AC c' ^ 2 ∧
      virasoroDeltaChart c' (virasoroUT c' T) = T ∧
      ∃ I : BootstrapWeakCore P, I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
        I.c = c' ∧ I.x_tilde = virasoroUT c' T - clarkNode (clarkAngle u₁) 2 ∧
        I.C_N = tebLambdaN P Ws ∧ I.θ = tebThetaHB P Ws ∧ I.a_N = P.κ_star / (512 * P.w_star) ∧
        I.C_vac = C_vac := by
    intro c' T hc' u₁ hu₁K g t₁ ht₁ hgt₁ hg hT_lt
    obtain ⟨⟨h_c12, h_b48, hς_half, hς_arc⟩, h_rp', h_xi', hMx'⟩ := hbig hc'
    obtain ⟨hc'_Qenv, hc'_YV, hc'_Q1, hc'_1, hc'_η, hc'_one, hc'_teb, hc'_vac⟩ := hMx_parts hMx'
    have hη_le : C_vac * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := vac_eta_le_quarter hC_vac hc'_vac
    have hη_nn : 0 ≤ C_vac * c' ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hC_vac (Real.rpow_nonneg (by linarith [Q.hcQ_10000]) _)
    have hu₁ : airyZero 1 < u₁ := hKsub hu₁K
    obtain ⟨hCs₁, hws₁, hκs₁, hηs₁, hW₁, hRs₁⟩ := hnodes u₁ hu₁K
    have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
    have hc'_pos : 0 < c' := by linarith
    obtain ⟨hz2_lo, hz2_hi⟩ := airyZero_two_lt_clarkNode_two hu₁
    obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
    obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
    have hz1 : clarkNode (clarkAngle u₁) 1 = u₁ := (clarkAngle_spec hu₁).2
    have hu1_le : |u₁| + 1 ≤ Rs := by rw [← hz1]; exact hRs₁
    have hz2_neg : clarkNode (clarkAngle u₁) 2 < 0 := by linarith
    have hAC_lb := hAC_big hc' h_b48
    have hAC0 : 0 ≤ Q.AC c' ^ 2 := sq_nonneg _
    have hbc_nn : 0 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by positivity
    have hRs_nn : 0 ≤ Rs := by linarith [abs_nonneg (clarkNode (clarkAngle u₁) 1)]
    have hk₀_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg _
    have hRs_bd : Rs ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by linarith
    have hk₀_le : (k₀ : ℝ) ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by linarith
    have hz1_b : |clarkNode (clarkAngle u₁) 1| + 1 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by
      linarith [hRs₁, hRs_bd]
    -- Lemma Q at full scale
    obtain ⟨hM_pos, hdl_bd, hdl_half, hT_A2⟩ := hQ1 hc'_Q1 hη_le hg
    have hQ3 := Q.part3 hc'_Qenv hg
    have hz2_a2 : -(Q.AC c' ^ 2) < clarkNode (clarkAngle u₁) 2 := by linarith
    have hm1 : -(Q.AC c' ^ 2) ∈ Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) := ⟨le_rfl, by linarith⟩
    have hm2 : clarkNode (clarkAngle u₁) 2 ∈ Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) :=
      ⟨hz2_a2.le, by linarith⟩
    have hT_lt' : T < virasoroDeltaChart c' (-(Q.AC c' ^ 2)) :=
      lt_of_lt_of_le hT_lt ((Q.deltaChart_strictAnti hc'_pos).antitoneOn hm1 hm2 hz2_a2.le)
    have huT_Ioo : virasoroUT c' T ∈ Ioo (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) :=
      hQ3.2.2.1 hT_lt' hT_A2
    have hu_mem := Q.UT_between hc'_pos (a := -(Q.AC c' ^ 2)) (b := Q.AC c' ^ 2) (by linarith)
      le_rfl (by linarith) hT_A2.le
      (hT_lt.le.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hz2_a2.le))
    set u_T := virasoroUT c' T with hu_T
    have hz2_lt_uT : clarkNode (clarkAngle u₁) 2 < u_T := by
      by_contra hle
      have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
        ⟨by linarith [huT_Ioo.1], huT_Ioo.2.le⟩
        ⟨by linarith, by linarith⟩ (not_lt.mp hle)
      linarith [hu_mem.2]
    have hQ2 := Q.part2 hc'_Qenv hg.1 hM_pos
    -- the prescribed point
    have hc13 : 1 ≤ c' ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hcm_le : c' ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hc'_pos.le]; exact inv_le_one_of_one_le₀ hc13
    have hwin : |u₁| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Rs + D₁ := by
      have hs_le : D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ D₁ := by
        calc D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ D₁ * 1 := by gcongr
          _ = D₁ := mul_one _
      linarith
    have hwin_AC : |u₁| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Q.AC c' ^ 2 := by
      have := abs_nonneg u₁
      have h2 : Rs + D₁ ≤ Q.AC c' ^ 2 := by linarith [h_rp', hAC_lb, hk₀_nn, hD₁]
      linarith
    have hwin_err : chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) *
        (|u₁| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
      have hCξ := chartParams.hCxi_nn
      have hp : 0 < c' ^ (1 / 3 : ℝ) := by linarith
      have hs_le : D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ D₁ := by
        calc D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ D₁ * 1 := by gcongr
          _ = D₁ := mul_one _
      have hwin' : |u₁| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Rs + D₁ := by
        have : |u₁| ≤ Rs := by linarith
        linarith
      have h1 : (|u₁| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ (Rs + D₁) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hwin' 2
      have h2 : c' ^ (-(1 / 3 : ℝ)) * (c' ^ (1 / 3 : ℝ)) = 1 := by
        rw [mul_comm]; exact rpow_third_mul_rpow_neg_third hc'_pos
      calc chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (|u₁| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2
          ≤ chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (Rs + D₁) ^ 2 := by gcongr
        _ = c' ^ (-(1 / 3 : ℝ)) * (chartParams.C_xi * (Rs + D₁) ^ 2) := by ring
        _ ≤ c' ^ (-(1 / 3 : ℝ)) * c' ^ (1 / 3 : ℝ) := by gcongr
        _ = 1 := h2
    have ht₁' : |t₁ - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * u₁)| ≤ R_off := by
      have e : xiBar * c' + (-cStar * u₁) * c' ^ (1 / 3 : ℝ) =
          xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * u₁ := by ring
      rwa [e] at ht₁
    obtain ⟨ũ, hũ_near, hũ_Δ⟩ := Q.exists_chartPoint_near hc'_pos hR_off hD₁_def hwin_AC hwin_err ht₁'
    have hũ_abs : |ũ| ≤ Q.AC c' ^ 2 := by
      have : |ũ| ≤ |u₁| + D₁ * c' ^ (-(1 / 3 : ℝ)) := by
        calc |ũ| = |(ũ - u₁) + u₁| := by ring_nf
          _ ≤ |ũ - u₁| + |u₁| := abs_add_le _ _
          _ ≤ _ := by linarith
      exact this.trans hwin_AC
    have hũ_nn : 0 ≤ (psiTildeSrc C.src c' g (ũ : ℂ)).re := by
      have := (hQ2.2.1 ũ hũ_abs).2
      exact this.mp (by rw [hũ_Δ]; exact hgt₁)
    -- the `TE.0'` hypotheses
    have hnode1 : airyClarkNode (airyRatio u₁) 1 = u₁ := airyClarkNode_airyRatio_one hu₁
    have hnode2 : airyClarkNode (airyRatio u₁) 2 = clarkNode (clarkAngle u₁) 2 :=
      airyClarkNode_airyRatio_two hu₁
    have hh_half := hQ3.2.2.2.1 hT_lt' hT_A2.le
    rw [chartUT_eq_virasoroUT] at hh_half
    have hyp : QuantC1ClarkHyp Q.C0 (Q.AC c' ^ 2) (Q.sigma c')
        (C_gap * Real.exp (-κ_gap * c') + C_vac * c' ^ (-(1 / 3 : ℝ)))
        (D₁ * c' ^ (-(1 / 3 : ℝ))) (airyRatio u₁) (psiTildeSrc C.src c' g) u_T ũ := by
      refine ⟨?_, ?_, ?_, ?_, huT_Ioo.2.le, ?_, ?_, ?_, ?_, ?_, hũ_nn⟩
      · exact hQ2.1.mono fun z hz => Q.closedBall_subset_psiDom hc'_pos hz
      · intro x hx
        exact (hQ2.2.1 x (abs_le.mpr hx)).1
      · intro u hu hcut
        exact hQ2.2.2 u hu hcut
      · rw [hnode2]; exact hz2_lt_uT
      · intro x hx
        have hT_le : T ≤ virasoroDeltaChart c' x := by
          rw [← hu_mem.2]
          exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
            ⟨by linarith [hx.1], hx.2.trans huT_Ioo.2.le⟩
            ⟨by linarith [huT_Ioo.1], huT_Ioo.2.le⟩ hx.2
        exact hQ3.1 x (abs_le.mpr ⟨hx.1, hx.2.trans huT_Ioo.2.le⟩) hT_le
      · have h0 : 0 ≤ C_gap * Real.exp (-κ_gap * c') := mul_nonneg hC_gap.le (Real.exp_pos _).le
        linarith [hQ3.2.1, h0, hη_nn]
      · linarith [hh_half.2.2, hdl_bd]
      · intro R' hR'_mem hR'_uT
        have hT_le_R' : T ≤ virasoroDeltaChart c' (-R') := by
          rw [← hu_mem.2]
          exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
            ⟨by linarith [hR'_mem.2], by linarith [hR'_mem.1, hR'_mem.2]⟩
            ⟨by linarith [huT_Ioo.1], huT_Ioo.2.le⟩ hR'_uT
        exact le_trans (hQ3.2.2.2.2 R' hR'_mem.1 hR'_mem.2 hT_le_R').2 (by linarith [hdl_bd])
      · rw [hnode1]; exact hũ_near
    have hB2 : QuantC1B2HoldsClark (airyRatio u₁) δ κ C₁' (psiTildeSrc C.src c' g) u_T :=
      hQuant c' hc'_1 u₁ hu₁K _ u_T ũ hyp
    have hB2' : QuantC1B2HoldsClark (Real.cos (clarkAngle u₁) / Real.sin (clarkAngle u₁)) δ κ C₁'
        (psiTildeSrc C.src c' g) u_T := by
      rw [cot_clarkAngle hu₁]; exact hB2
    have hx_eta : u_T - clarkNode (clarkAngle u₁) 2 ≤ ηs := by
      have := hclose c' hc'_η u₁ hu₁K _ u_T ũ hyp
      rwa [hnode2] at this
    have hA_le : |clarkNode (clarkAngle u₁) 2| + 1 ≤ secondLevelAThr := by
      unfold secondLevelAThr
      rw [abs_of_neg hz2_neg, abs_of_neg (by linarith only [airyZero_two.2] : airyZero 2 < 0)]
      linarith only [hz2_lo]
    have hYVat := hYVall (by positivity : 0 < |clarkNode (clarkAngle u₁) 2| + 1) hA_le
    have hC_line : lineCaW (|clarkNode (clarkAngle u₁) 2| + 1) ≤ lineCaW secondLevelAThr :=
      lineCaW_mono (by positivity) hA_le
    have hσα : σ ≤ |Real.sin (clarkAngle u₁)| := hsin u₁ hu₁K
    have hsin_ne : Real.sin (clarkAngle u₁) ≠ 0 := sin_clarkAngle_ne_zero hu₁
    have hη_1 : C_vac * c' ^ (-(1 / 3 : ℝ)) ≤ 1 := by linarith [hη_le]
    obtain ⟨I, hIL, hIc, hIx, hCN, hθI, haNI, hCvI⟩ :=
      bootstrapWeakHB_of_YVForClassSrc Q hsin_ne hσα hArcAll hμ₀ hb_pos hb_le
      hC_fb hC_gap hκ_gap hD₁ hδ hδ_half hκ hC₁' hCs hws hκs hηs hC_line hYVat hCs₁ hws₁ hκs₁ hηs₁ hW₁
      hc'_Qenv hc'_YV h_c12 h_b48 hk₀_le hz1_b hς_half hς_arc hg hC_vac hη_nn le_rfl hη_1
      hdl_bd hdl_half hT_A2 hT_lt hB2' hx_eta
      (by rw [hz1]; exact hũ_near) hũ_nn
    exact ⟨hz2_lt_uT, abs_le.mpr ⟨by linarith [huT_Ioo.1], huT_Ioo.2.le⟩, hu_mem.2, I, hIL, hIc, hIx,
      hCN, hθI, haNI, hCvI⟩
  have hU : ∀ C' : ℝ, C₁ ≤ C' → ∀ u₁ ∈ K,
      |clarkNode (clarkAngle u₁) 2| ≤ (foldChartOfLemmaQSrc Q).U C' := by
    intro C' hC u₁ hu₁K
    obtain ⟨⟨-, h_b48, -, -⟩, -, -, -⟩ := hbig hC
    have hAC_lb := hAC_big hC h_b48
    obtain ⟨hz2_lo, hz2_hi⟩ := airyZero_two_lt_clarkNode_two (hKsub hu₁K)
    obtain ⟨ha1_lo, ha1_hi⟩ := airyZero_one
    obtain ⟨ha2_lo, ha2_hi⟩ := airyZero_two
    have hAC0 : 0 ≤ Q.AC C' ^ 2 := sq_nonneg _
    have hbC : 0 ≤ b ^ 2 * C' ^ (2 / 3 : ℝ) := by positivity
    show |clarkNode (clarkAngle u₁) 2| ≤ Q.AC C' ^ 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hone : (1 : ℝ) ≤ C₁ := (hMx_parts hMx).2.2.2.2.2.1
  refine ⟨P, Ws, C₁, hWs, hC1_Q, max_le hone hC1_teb, hU, fun u₁ hu₁K => ⟨?_, ?_⟩⟩
  · intro C' hC T hfeas hT
    obtain ⟨g, t₁, ht₁, hgt₁, hg⟩ := hfeas
    obtain ⟨h1, h2, h3, -⟩ := core hC u₁ hu₁K ht₁ hgt₁ hg hT
    exact ⟨virasoroUT C' T, ⟨g, t₁, ht₁, hgt₁, hg⟩, h2, h1, h3⟩
  · intro C' hC T u hv
    obtain ⟨⟨g, t₁, ht₁, hgt₁, hg⟩, huU, hlt, hΔ⟩ := hv
    have hc_pos : 0 < C' := by
      have := Q.hcQ_10000
      linarith [hC1_Q.trans hC]
    have hIcc : ∀ x : ℝ, |x| ≤ Q.AC C' ^ 2 → x ∈ Icc (-(Q.AC C' ^ 2)) (Q.AC C' ^ 2) :=
      fun x h => abs_le.mp h
    have hT_lt : T < virasoroDeltaChart C' (clarkNode (clarkAngle u₁) 2) := by
      rw [← hΔ]
      exact (Q.deltaChart_strictAnti hc_pos) (hIcc _ (hU C' hC u₁ hu₁K)) (hIcc _ huU) hlt
    obtain ⟨h1, h2, h3, I, hIL, hIc, hIx, hCN, hθI, haNI, hCvI⟩ := core hC u₁ hu₁K ht₁ hgt₁ hg hT_lt
    have hu_eq : u = virasoroUT C' T :=
      (Q.deltaChart_strictAnti hc_pos).injOn (hIcc _ huU) (hIcc _ h2) (hΔ.trans h3.symm)
    exact ⟨I, hIc, by rw [hIx, hu_eq], hθI, haNI, hCvI, hCN, hIL⟩

/-- **`wone:genlower`(2)` with vacuum slack, for a `CommonSource`** (`genlower_two_src_slack`): for `C_vac ≥ 0`, uniform
for `A₁` in a compact `J ⊂ (-∞, A_opt)`, there are `c₂, D₂` such that for `A₁ ∈ J`, `c' ≥ c₂`, every `t₁` with
`|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off`, `g(t₁) ≥ 0`, and every test `g` with `IsSlackFeasible (c'/12) T₂ (C_vac c'^{-1/3}) g`:
`T₂ ≥ ξ̄ c' + A_2^*(A₁) c'^{1/3} - D₂`.  Proof: `ft_sub_uniform` (Proposition FT-Sub with `Υ ≡ 1`) at the slack Clark
instance; the remainder is bounded uniformly for `u_* = -c_* ... ` in the compact set. -/
theorem genlower_two_src_slack (C : CommonSource) {C_vac : ℝ} (hC_vac : 0 ≤ C_vac) {R_off : ℝ} (hR_off : 0 ≤ R_off)
    {J : Set ℝ} (hJ : IsCompact J) (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c' : ℝ, c₂ ≤ c' → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      C.src.IsSlackFeasible (c' / 12) T₂ (C_vac * c' ^ (-(1 / 3 : ℝ))) g →
      xiBar * c' + A2star A₁ * c' ^ (1 / 3 : ℝ) - D₂ ≤ T₂ := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hcS := cStar_pos
  set K : Set ℝ := (fun A : ℝ => -A / cStar) '' J with hK_def
  have hKc : IsCompact K := hJ.image (by fun_prop)
  have hKsub : K ⊆ Ioi (airyZero 1) := by
    rintro _ ⟨A, hA, rfl⟩
    exact mem_gap_one_of_lt_Aopt (hJsub hA)
  obtain ⟨P, W_top, C₁, hW, hC1_Q, hC1, hU, hinst⟩ :=
    twoEdgeInstance_of_YVForClassSrc Q hKc hKsub hR_off hC_vac
  set m : ℝ := min P.δ_star (min P.η_0 1) with hm_def
  set D₂ : ℝ := subK P (tebThetaHB P W_top) (P.κ_star / (512 * P.w_star)) C_vac (tebLambdaN P W_top) /
      (foldChartOfLemmaQSrc Q).β + (foldChartOfLemmaQSrc Q).Cξ * (|airyZero 2| + m) ^ 2 with hD₂_def
  refine ⟨C₁, D₂, fun A₁ hA₁ c' hc' T₂ g t₁ ht₁ hgt₁ hg => ?_⟩
  have hu₁K : -A₁ / cStar ∈ K := ⟨A₁, hA₁, rfl⟩
  obtain ⟨hcov, hviol⟩ := hinst _ hu₁K
  have hA₁_lt : A₁ < Aopt := hJsub hA₁
  have hu₁ : airyZero 1 < -A₁ / cStar := mem_gap_one_of_lt_Aopt hA₁_lt
  obtain ⟨hz2_lo, hz2_hi⟩ := airyZero_two_lt_clarkNode_two hu₁
  have hz2_neg : clarkNode (clarkAngle (-A₁ / cStar)) 2 < 0 := by
    linarith [airyZero_one.2]
  have hA_eq : -cStar * (-A₁ / cStar) = A₁ := by field_simp
  have hfeas : TwoLevelFeasibleSlackSrc C C_vac (-cStar * (-A₁ / cStar)) R_off c' T₂ := by
    rw [hA_eq]; exact ⟨g, t₁, ht₁, hgt₁, hg⟩
  have h := ft_sub_uniform (foldChartOfLemmaQSrc Q) P (tebThetaHB_pos P hW)
    (div_pos P.hκ_star (mul_pos (by norm_num) P.hw_star)) hC_vac hz2_neg hC1
    (fun C' hC' => hU C' hC' _ hu₁K) hcov hviol c' hc' T₂ hfeas
  have hβ : (foldChartOfLemmaQSrc Q).β = 1 / cStar := rfl
  have hslope : (|clarkNode (clarkAngle (-A₁ / cStar)) 2| / (foldChartOfLemmaQSrc Q).β) =
      A2star A₁ := by
    rw [hβ]; unfold A2star; field_simp
  have hKm : twoEdgeKminus (foldChartOfLemmaQSrc Q) (clarkNode (clarkAngle (-A₁ / cStar)) 2)
      (subK P (tebThetaHB P W_top) (P.κ_star / (512 * P.w_star)) C_vac (tebLambdaN P W_top)) m ≤ D₂ := by
    unfold twoEdgeKminus
    have habs : |clarkNode (clarkAngle (-A₁ / cStar)) 2| ≤ |airyZero 2| := by
      rw [abs_of_neg hz2_neg, abs_of_neg (by linarith [airyZero_two.2] : airyZero 2 < 0)]
      linarith
    have hm_nn : 0 ≤ m := le_min P.hδ_star.le (le_min P.hη0.le zero_le_one)
    have hCξ := (foldChartOfLemmaQSrc Q).hCξ
    have : (|clarkNode (clarkAngle (-A₁ / cStar)) 2| + m) ^ 2 ≤ (|airyZero 2| + m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hD₂_def]
    gcongr
  have hξ : (foldChartOfLemmaQSrc Q).ξs = xiBar := rfl
  rw [hξ, hslope] at h
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.lemmaQSrc_part1_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.lemmaQSrc_part1_slack

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.twoEdgeInstance_of_YVForClassSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.twoEdgeInstance_of_YVForClassSrc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.genlower_two_src_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.genlower_two_src_slack

end FormalResearch.ModularBootstrap.Mixtures
