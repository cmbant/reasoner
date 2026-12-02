module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveWindow

/-!
# The ray integral `P = ∫_T^∞ g V / M[g]` tends to `p_N` (`int:hb-reserve`, (b) and the matching upper bounds)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), proof of (b): "the `L^1` convergence in `bl:norm`(b), with
`u_n(T) → z_{m_0}`, gives `P → p_N`", and "`∫_{B_n}^∞ g_* V dt = p_N + o(1)`".

* `hb_tail_integral_tendsto`: if `ψ_n → G_N/‖G_N‖₁` in `L¹` (truncated to `[-A_n, A_n]`) and `u_n → t_m`,
  then `∫_{u_n}^{A_n} Re ψ_n → -p_N`.
* `P_decomp`: for a slack-feasible source test, `M⁻¹ ∫_T^∞ g V = M⁻¹ ∫_0^∞ g V - lobe - ∫_{u_T}^{A²} Re Ψ̃`.
* `hb_P_limit`: `M[g_n]⁻¹ ∫_{T_n}^∞ g_n V → p_N`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight

/-- The real part of the normalised profile on the real line is `normG`. -/
lemma normProfile_re_ofReal (D : ShellHBData) (x : ℝ) :
    (normProfile D.G (x : ℂ)).re = D.normG x := by
  unfold normProfile ShellHBData.normG profileMass
  rw [Complex.re_ofReal_mul, div_eq_inv_mul]

lemma integrable_normProfile (D : ShellHBData) :
    Integrable (fun x : ℝ => normProfile D.G (x : ℂ)) := by
  unfold normProfile
  exact D.G_int.const_mul _

/-- **Tail integral of the limit profile**: if `ψ_n → G_N/‖G_N‖₁` in truncated `L¹` and `u_n → t_m`, then
`∫_{u_n}^{A_n} Re ψ_n → -p_N`. -/
lemma hb_tail_integral_tendsto (D : ShellHBData) {A u : ℕ → ℝ} {ψ : ℕ → ℂ → ℂ}
    (hA : Tendsto A atTop atTop) (hu : Tendsto u atTop (𝓝 D.tm))
    (huA : ∀ᶠ n in atTop, -A n ≤ u n ∧ u n ≤ A n)
    (hint : ∀ᶠ n in atTop, IntegrableOn (fun x : ℝ => ψ n (x : ℂ)) (Icc (-A n) (A n)))
    (hL1 : Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-A n) (A n)).indicator (fun x : ℝ => ψ n (x : ℂ)) x -
      normProfile D.G (x : ℂ)‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in (u n)..(A n), (ψ n (x : ℂ)).re) atTop (𝓝 (-hbPN D)) := by
  have hcont := D.normG_continuous
  have hint_nG := D.normG_integrable
  -- the limit of `∫_{u_n}^{A_n} normG`
  have hlim1 : Tendsto (fun n => ∫ x in D.tm..(A n), D.normG x) atTop (𝓝 (-hbPN D)) := by
    have h := intervalIntegral_tendsto_integral_Ioi D.tm hint_nG.integrableOn hA
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (f := D.normG) (b := D.tm) hint_nG.integrableOn hint_nG.integrableOn
    rw [D.normG_integral] at hsplit
    have : ∫ x in Ioi D.tm, D.normG x = -hbPN D := by unfold hbPN; linarith
    rwa [this] at h
  have hlim2 : Tendsto (fun n => ∫ x in D.tm..(u n), D.normG x) atTop (𝓝 0) := by
    have hc := (intervalIntegral.continuous_primitive (μ := volume) (fun a b => hcont.intervalIntegrable a b) D.tm).tendsto D.tm
    have h0 : (∫ x in D.tm..D.tm, D.normG x) = 0 := intervalIntegral.integral_same
    rw [h0] at hc
    exact hc.comp hu
  have hlim : Tendsto (fun n => ∫ x in (u n)..(A n), D.normG x) atTop (𝓝 (-hbPN D)) := by
    have := hlim1.sub hlim2
    simp only [sub_zero] at this
    refine this.congr fun n => ?_
    rw [intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  -- the error
  have herr : Tendsto (fun n => (∫ x in (u n)..(A n), (ψ n (x : ℂ)).re) - ∫ x in (u n)..(A n), D.normG x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hL1
    filter_upwards [huA, hint] with n hun hin
    obtain ⟨h1, h2⟩ := hun
    have hle : u n ≤ A n := h2
    have hsub : Ioc (u n) (A n) ⊆ Icc (-A n) (A n) := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hint_ψre : IntegrableOn (fun x : ℝ => (ψ n (x : ℂ)).re) (Ioc (u n) (A n)) :=
      ((hin.mono_set hsub).re)
    have hE : Integrable (fun x : ℝ => (Icc (-A n) (A n)).indicator (fun x : ℝ => ψ n (x : ℂ)) x -
        normProfile D.G (x : ℂ)) :=
      ((integrable_indicator_iff measurableSet_Icc).2 hin).sub (integrable_normProfile D)
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← integral_sub hint_ψre (hint_nG.integrableOn)]
    rw [Real.norm_eq_abs]
    calc |∫ x in Ioc (u n) (A n), ((ψ n (x : ℂ)).re - D.normG x)|
        ≤ ∫ x in Ioc (u n) (A n), ‖(Icc (-A n) (A n)).indicator (fun x : ℝ => ψ n (x : ℂ)) x -
            normProfile D.G (x : ℂ)‖ := by
          refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx => ?_)
          · exact (hint_ψre.sub hint_nG.integrableOn).abs
          · exact hE.norm.integrableOn
          · have hx' : x ∈ Icc (-A n) (A n) := hsub hx
            rw [indicator_of_mem hx']
            have : (ψ n (x : ℂ)).re - D.normG x = (ψ n (x : ℂ) - normProfile D.G (x : ℂ)).re := by
              rw [Complex.sub_re, normProfile_re_ofReal]
            rw [this]
            exact Complex.abs_re_le_norm _
      _ ≤ ∫ x : ℝ, ‖(Icc (-A n) (A n)).indicator (fun x : ℝ => ψ n (x : ℂ)) x -
            normProfile D.G (x : ℂ)‖ := setIntegral_le_integral hE.norm (Eventually.of_forall fun _ => norm_nonneg _)
  have := herr.add hlim
  simp only [zero_add] at this
  refine this.congr' ?_
  filter_upwards with n
  ring

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_tail_integral_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_tail_integral_tendsto


/-- **Decomposition of the ray integral**: for a slack-feasible source test with `Δ(A²) < T ≤ Δ(-A²)`,
`M⁻¹ ∫_T^∞ g V = M⁻¹ ∫_0^∞ g V - M⁻¹ ∫_0^{Δ(A²)} g V - ∫_{u_T}^{A²} Re Ψ̃`. -/
lemma P_decomp (C : CommonSource) (Q : LemmaQSrcData C) {c' T η : ℝ} {g : ℝ → ℝ}
    (hc' : 0 < c') (hsf : C.src.IsSlackFeasible (c' / 12) T η g)
    (hlo : virasoroDeltaChart c' (chartAC Q.r_1 c' ^ 2) < T)
    (hhi : T ≤ virasoroDeltaChart c' (-(chartAC Q.r_1 c' ^ 2))) :
    (C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi T, g t * C.src.cardyV (c' / 12) t =
      (C.src.cardyNorm (c' / 12) g)⁻¹ * (∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t) -
      (C.src.cardyNorm (c' / 12) g)⁻¹ *
        (∫ t in (0 : ℝ)..(virasoroDeltaChart c' (chartAC Q.r_1 c' ^ 2)), g t * C.src.cardyV (c' / 12) t) -
      ∫ x in (chartUT c' T)..(chartAC Q.r_1 c' ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re := by
  have hA2 := chartAC_sq_le_virasoroAC_sq Q.hr1_pos hc'.le
  have hA2_nn : 0 ≤ chartAC Q.r_1 c' ^ 2 := sq_nonneg _
  obtain ⟨hmem, hΔu⟩ := FixedWeightTip.chartUT_mem_Icc_of_between Q.hr1_pos hc' hlo.le hhi
  set tlo := virasoroDeltaChart c' (chartAC Q.r_1 c' ^ 2) with htlo
  have htlo_pos : 0 < tlo := virasoroDeltaChart_pos hc' (by rw [abs_of_nonneg hA2_nn]; exact hA2)
  have hT_nn : 0 ≤ T := (htlo_pos.trans hlo).le
  have hre := psiTildeSrc_re_integral_eq C.src hc' hsf.1 (a := chartUT c' T) (b := chartAC Q.r_1 c' ^ 2)
    (by linarith [hmem.1]) hA2 hmem.2
  rw [hΔu] at hre
  have hgv_int : IntegrableOn (fun t => g t * C.src.cardyV (c' / 12) t) (Ioi 0) :=
    hsf.1.int_cardy.norm.mono'
      (((hsf.1.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
  have hcont : ContinuousOn (fun t => g t * C.src.cardyV (c' / 12) t) (Ici 0) :=
    hsf.1.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn
  have hsplit1 : ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t =
      (∫ t in (0 : ℝ)..T, g t * C.src.cardyV (c' / 12) t) +
      ∫ t in Ioi T, g t * C.src.cardyV (c' / 12) t := by
    rw [intervalIntegral.integral_of_le hT_nn, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hgv_int.mono_set Ioc_subset_Ioi_self)
      (hgv_int.mono_set (Ioi_subset_Ioi hT_nn)), Ioc_union_Ioi_eq_Ioi hT_nn]
  have hsplit2 : ∫ t in (0 : ℝ)..T, g t * C.src.cardyV (c' / 12) t =
      (∫ t in (0 : ℝ)..tlo, g t * C.src.cardyV (c' / 12) t) +
      ∫ t in tlo..T, g t * C.src.cardyV (c' / 12) t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc htlo_pos.le)
      ((hcont.mono (fun t (ht : t ∈ Set.Icc tlo T) => htlo_pos.le.trans ht.1)).intervalIntegrable_of_Icc
        hlo.le)).symm
  rw [hre, hsplit1, hsplit2]
  ring

/-- Integrability of `Re`-parts on the chart disc: `Ψ̃_n` is continuous on the real segment. -/
lemma continuousOn_psiTildeSrc_real (C : CommonSource) {c₀ : ℝ}
    (han : ∀ {c' : ℝ}, c₀ ≤ c' → ∀ {g : ℝ → ℝ}, TestClass C.src (c' / 12) g →
      AnalyticOnNhd ℂ (psiTildeSrc C.src c' g) (psiDom c'))
    {c' : ℝ} (hc' : c₀ ≤ c') (hc0 : 0 < c') {g : ℝ → ℝ} (hg : TestClass C.src (c' / 12) g) {R : ℝ}
    (hR : R ≤ virasoroAC c' ^ 2) :
    ContinuousOn (fun x : ℝ => psiTildeSrc C.src c' g (x : ℂ)) (Icc (-R) R) := by
  intro x hx
  have hx' : |x| ≤ virasoroAC c' ^ 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h_an := han hc' hg _ (ofReal_mem_psiDom hc0 hx')
  exact (h_an.continuousAt.comp (Complex.continuous_ofReal.continuousAt)).continuousWithinAt

/-- **`P → p_N`** (`int:hb-reserve`(b); the second line of (int:hb-shell)): for slack-feasible source tests at
`T_n` with bounded `s`-threshold, `limsup (T_n - ξ̄ c_n)/c_n^{1/3} ≤ -c_* t_m` and prescribed sites,
`M[g_n]⁻¹ ∫_{T_n}^∞ g_n V → p_N`. -/
theorem hb_P_limit (C : CommonSource) (Q : LemmaQSrcData C) (D : ShellHBData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i, Tendsto (fun n => uAiry (c' n) (s i n)) atTop (𝓝 i.1))
    (hg : ∀ i, ∀ᶠ n in atTop, 0 ≤ g n (s i n))
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * D.tm + ε) :
    Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
      ∫ t in Ioi (T n), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 (hbPN D)) := by
  set H := shellHBToHermiteBiehlerData D with hH
  obtain ⟨-, hl2⟩ := hb_blnorm_s_src_sites C Q H hc' hη hη0 hsf hS hs hg
  obtain ⟨-, huT, -, -, -, hvac, -⟩ := hl2 hup
  have hpos : ∀ᶠ n in atTop, 0 < T n := eventually_pos_of_uAiry_tendsto hc' huT
  have huTc : Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 D.tm) :=
    chartUT_tendsto_of_uAiry hc' hpos huT
  obtain ⟨S_hi, hS'⟩ := hS
  obtain ⟨K, hK0, hK⟩ := sThresh_le_delta_of_eventually hc' hS'
  obtain ⟨-, hu2⟩ := hb_blnorm_src_sites C Q H hc' hη hη0 hsf ⟨K, hK0, hK⟩ hs hg
  obtain ⟨-, -, hL1, -⟩ := hu2 (fun x hx => huTc.eventually (eventually_ge_nhds hx))
  obtain ⟨c_S, C₀, C_gap, κ_gap, hcS, hC₀, hCg, hκ, key⟩ := (slackDensityHyp_src C Q).key
  obtain ⟨c₀, hc₀_pos, -, han⟩ := psiTildeSrc_analyticOnNhd C
  have hA : Tendsto (fun n => chartAC Q.r_1 (c' n) ^ 2) atTop atTop :=
    (tendsto_chartAC_sq Q.hr1_pos).comp hc'
  have hKA : ∀ᶠ n in atTop, K < chartAC Q.r_1 (c' n) ^ 2 := hA.eventually (eventually_gt_atTop K)
  have hdl0 : Tendsto (fun n => C_gap * Real.exp (-κ_gap * c' n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => -κ_gap * c' n) atTop atBot := hc'.const_mul_atTop_of_neg (by linarith)
    simpa only [mul_zero, Function.comp] using (Real.tendsto_exp_atBot.comp h1).const_mul C_gap
  -- the three pieces
  have hmain : ∀ᶠ n in atTop,
      (C.src.cardyNorm (c' n / 12) (g n))⁻¹ * ∫ t in Ioi (T n), g n t * C.src.cardyV (c' n / 12) t =
        (C.src.cardyNorm (c' n / 12) (g n))⁻¹ * (∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) -
        ((C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
          (∫ t in (0 : ℝ)..(virasoroDeltaChart (c' n) (chartAC Q.r_1 (c' n) ^ 2)),
            g n t * C.src.cardyV (c' n / 12) t)) -
        ∫ x in (chartUT (c' n) (T n))..(chartAC Q.r_1 (c' n) ^ 2),
          (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re := by
    filter_upwards [hc'.eventually_ge_atTop (max c_S c₀), hc'.eventually_gt_atTop 0,
      hη.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)), hη0, hsf, hK, hKA]
      with n hcn hc0 hη4 hη0n hsfn hKn hKAn
    have hint := interior_of_le_neg Q.hr1_pos hc0 hK0 hKAn hKn
    obtain ⟨-, -, -, hlo, -⟩ := key (le_trans (le_max_left _ _) hcn) hη0n hη4 hsfn hint
    exact P_decomp C Q hc0 hsfn hlo hint.le
  have hlobe : Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
      ∫ t in (0 : ℝ)..(virasoroDeltaChart (c' n) (chartAC Q.r_1 (c' n) ^ 2)),
        g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdl0
    filter_upwards [hc'.eventually_ge_atTop (max c_S c₀), hc'.eventually_gt_atTop 0,
      hη.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)), hη0, hsf, hK, hKA,
      hc'.eventually_ge_atTop (12 * C.a₀)]
      with n hcn hc0 hη4 hη0n hsfn hKn hKAn ha0
    have hint := interior_of_le_neg Q.hr1_pos hc0 hK0 hKAn hKn
    obtain ⟨-, hlobe_le, -, hlo, -⟩ := key (le_trans (le_max_left _ _) hcn) hη0n hη4 hsfn hint
    have hA2 := chartAC_sq_le_virasoroAC_sq Q.hr1_pos hc0.le
    have htlo_pos : 0 < virasoroDeltaChart (c' n) (chartAC Q.r_1 (c' n) ^ 2) :=
      virasoroDeltaChart_pos hc0 (by rw [abs_of_nonneg (sq_nonneg _)]; exact hA2)
    have hM := hsfn.2.1
    have hcont : ContinuousOn (fun t => |g n t| * C.src.cardyV (c' n / 12) t) (Ici 0) :=
      hsfn.1.cont.abs.mul (C.src.continuous_cardyV (c' n / 12)).continuousOn
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hM)]
    refine le_trans ?_ hlobe_le
    unfold deltaLobeSrc
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hM.le)
    refine (intervalIntegral.abs_integral_le_integral_abs htlo_pos.le).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le htlo_pos.le] at ht
    have hV := ((C.at_ (show C.a₀ ≤ c' n / 12 by linarith)).nonneg_V ht.1)
    simp only [abs_mul, abs_of_nonneg hV]
  have htail : Tendsto (fun n => ∫ x in (chartUT (c' n) (T n))..(chartAC Q.r_1 (c' n) ^ 2),
      (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 (-hbPN D)) := by
    refine hb_tail_integral_tendsto D (ψ := fun n => psiTildeSrc C.src (c' n) (g n)) hA huTc ?_ ?_ hL1
    · filter_upwards [hc'.eventually_ge_atTop (max c_S c₀), hc'.eventually_gt_atTop 0,
        hη.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)), hη0, hsf, hK, hKA]
        with n hcn hc0 hη4 hη0n hsfn hKn hKAn
      have hint := interior_of_le_neg Q.hr1_pos hc0 hK0 hKAn hKn
      obtain ⟨-, -, -, hlo, -⟩ := key (le_trans (le_max_left _ _) hcn) hη0n hη4 hsfn hint
      obtain ⟨hmem, -⟩ := FixedWeightTip.chartUT_mem_Icc_of_between Q.hr1_pos hc0 hlo.le hint.le
      exact hmem
    · filter_upwards [hc'.eventually_ge_atTop (max c_S c₀), hc'.eventually_gt_atTop 0, hsf]
        with n hcn hc0 hsfn
      exact (continuousOn_psiTildeSrc_real C han (le_trans (le_max_right _ _) hcn) hc0 hsfn.1
        (chartAC_sq_le_virasoroAC_sq Q.hr1_pos hc0.le)).integrableOn_Icc
  have hfin := (hvac.sub hlobe).sub htail
  simp only [sub_zero, zero_sub, neg_neg] at hfin
  exact hfin.congr' (hmain.mono fun n h => h.symm)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_P_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_P_limit

end FormalResearch.ModularBootstrap.Integrality
