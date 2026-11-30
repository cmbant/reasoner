module

public import FormalResearch.ModularBootstrap.Mixtures.HbSrcMassWindow

/-!
# Off-node mass bound for common sources (`dsl:hb-mass`)

Source analogue of `hb_mass_off_node`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.Special FormalResearch.SignUncertainty
  FormalResearch.Hadamard FormalResearch.ArgPrinciple

private instance (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- Off-node compact normalised mass bound (`dsl:hb-mass`, third clause):
for any compact set `K_off ⊆ [CD.a, CD.b]` avoiding all limit nodes `{CD.z k}`,
near-optimal crossing measures `ν_n` satisfy
`spectralMeasureSrc C.src c_n ν_n K_off ≤ C_K η_n / c_n^{1/3}`. Scope: every `C : CommonSource` (the fixed-weight form is the case `CommonSource.ofProblem prob`, `Mixtures/HbSrcBridge`); any strict Hermite-Biehler datum `H`, prescribed sites `s`, window datum `CD`; hypotheses `hs_pos`, `hs_tend`, `hB_tend`, `hvag` are supplied by `hbSites_pos`, `hbSites_tend`, `hbSitesSrc_B_tend`, `hbSitesSrc_vague` (`Mixtures/HBClustersInputs`, `HBClustersVague`) for `H = shellHBToHermiteBiehlerData D`. -/
theorem hb_mass_off_node_src (C : CommonSource) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasureSrc C.src (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))))
    {K_off : Set ℝ} (hK_comp : IsCompact K_off) (hK_sub : K_off ⊆ Icc CD.a CD.b)
    (hK_disj : ∀ k : Fin CD.K, CD.z k ∉ K_off) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        spectralMeasureSrc C.src (c n) meas.ν K_off < ⊤ ∧
        (spectralMeasureSrc C.src (c n) meas.ν K_off).toReal ≤ C_K * η n / (c n) ^ ((1 : ℝ) / 3) := by
  classical
  let B : ℕ → ℝ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n)
  let F : ℕ → Set ℝ := hbPrescribedSet s
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K_off, ∀ k : Fin CD.K, δ ≤ |u - CD.z k| := by
    by_cases hne : K_off.Nonempty
    · have hk_ex : ∀ k : Fin CD.K, ∃ δk : ℝ, 0 < δk ∧ ∀ u ∈ K_off, δk ≤ |u - CD.z k| := fun k => by
        obtain ⟨u0, hu0, hmin⟩ := hK_comp.exists_isMinOn hne (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
        refine ⟨|u0 - CD.z k|, abs_pos.mpr (sub_ne_zero.mpr fun heq => hK_disj k (heq ▸ hu0)), fun u hu => hmin hu⟩
      choose δk hδk_pos hδk_lb using hk_ex
      have hne_fin : (Finset.univ : Finset (Fin CD.K)).Nonempty := ⟨⟨0, CD.hK⟩, Finset.mem_univ _⟩
      let S_d := (Finset.univ : Finset (Fin CD.K)).image δk
      refine ⟨S_d.min' (hne_fin.image _), ?_, fun u hu k => ?_⟩
      · obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_d _)
        rw [← hk_eq]; exact hδk_pos k
      · exact (Finset.min'_le S_d _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).trans (hδk_lb k u hu)
    · exact ⟨1, zero_lt_one, fun u hu => absurd ⟨u, hu⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hδ_ex
  let K_left : Set ℝ := K_off ∩ Iic (H.tm - δ / 2)
  have hKl_comp : IsCompact K_left := hK_comp.inter_right isClosed_Iic
  have hKl_pos : ∀ u ∈ K_left, 0 < (normProfile H.G (u : ℂ)).re := fun u hu =>
    normProfile_re_pos_of_mem_Icc H CD (hK_sub hu.1) (by linarith [mem_Iic.mp hu.2])
      fun k h_eq => hK_disj k (h_eq ▸ hu.1)
  obtain ⟨δ_G, hδG_pos, hδG_lb⟩ := compact_pos_lower_bound H hKl_comp hKl_pos
  let M_K : ℝ := max |CD.a| |CD.b|
  let R_c : ℝ := M_K + 2
  have hM_K : 0 ≤ M_K := by positivity
  let f_re : ℝ → ℝ := fun u => (normProfile H.G (u : ℂ)).re
  have hf_uc : UniformContinuousOn f_re (Icc (-R_c) R_c) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Complex.continuous_re.comp ((normProfile_differentiable (hbExtremalProfile H)).continuous.comp Complex.continuous_ofReal)).continuousOn
  obtain ⟨η_uc, hηuc_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (δ_G / 2) (half_pos hδG_pos)
  let pad : ℝ := min 1 (min (η_uc / 2) (δ / 4))
  have hpad_pos : 0 < pad := by positivity
  obtain ⟨gs0, hgs0_we, hgs0_B, hDiff, hUnif0, _, _⟩ :=
    canonical_psiTilde_converges_src C H hc hs_pos hs_tend hB_tend (R := R_c) (by positivity)
  obtain ⟨C_pos, _, h_near⟩ :=
    near_opt_extremal_le_src C H CD hc hs_pos hs_tend hB_tend hη_nn hη_o hvag_near hgs0_we hgs0_B
  obtain ⟨jac_c0, jac_lo, _, _, hjac_lo_pos, _, hjac_bds⟩ := jacRatio_bounds hM_K
  obtain ⟨C_ut, c_ut, _, _, hC_ut⟩ := chartUT_sub_uAiry_err hM_K
  obtain ⟨t_c0, _, ht_bds⟩ := uAiry_window_t_bounds hM_K
  let c_off : ℝ := δ_G / 4
  have hcoff_pos : 0 < c_off := by positivity
  let C_K : ℝ := C_pos / (jac_lo * c_off) + 1
  refine ⟨C_K, by positivity, ?_⟩
  obtain ⟨hu_shift, hBη_tend_pos⟩ := uAiry_sub_shift_tendsto hc hB_tend hη_nn hη_o
  have hs_close : ∀ᶠ n in atTop, ∀ i : HbNodes H, |uAiry (c n) (s i n) - i.1| < δ / 2 := by
    rw [eventually_all]
    exact fun i => (hs_tend i).eventually (Metric.ball_mem_nhds i.1 (half_pos hδ_pos))
  have hCerr : ∀ᶠ n in atTop, C_ut * (c n) ^ (-(2 / 3 : ℝ)) < pad := by
    have h0 : Tendsto (fun n => C_ut * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul C_ut
    exact h0.eventually (gt_mem_nhds hpad_pos)
  rw [Metric.tendstoUniformlyOn_iff] at hUnif0
  filter_upwards [h_near, hgs0_we, hDiff, hUnif0 (δ_G / 4) (by positivity),
    hs_close, hBη_tend_pos, hu_shift.eventually (Metric.ball_mem_nhds H.tm (half_pos hδ_pos)),
    hB_tend.eventually (Metric.ball_mem_nhds H.tm (div_pos hδ_pos (by norm_num : (0 : ℝ) < 4))),
    eventually_pos_of_uAiry_tendsto hc hB_tend,
    hCerr, hc.eventually_ge_atTop (max jac_c0 (max c_ut (max t_c0 (max 1 (12 * C.a₀))))),
    virasoroAC_sq_eventually_ge hc R_c, hη_nn]
    with n hnear hwe hDiffn hU0 hsc hBη_pos hBηu hBu hB_pos hCut hc_ge hVac hnn meas hν
  have hc_pos : 0 < c n := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))))
  have hsh12 : C.a₀ ≤ c n / 12 := by
    have := (le_max_right 1 _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))); linarith
  have hjac_c : jac_c0 ≤ c n := (le_max_left _ _).trans hc_ge
  have hcut : c_ut ≤ c n := (le_max_left _ _).trans ((le_max_right _ _).trans hc_ge)
  have htc : t_c0 ≤ c n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))
  obtain ⟨hint_IciB, _, h_gs_int⟩ := hnear meas hν
  let t_lo := c n * (xiStar / 2) ^ 2 / 3
  let t_hi := c n * (3 * xiStar / 2) ^ 2 / 3
  have ht_lo_pos : 0 < t_lo := by have := xiStar_pos; positivity
  let PreK : Set ℝ := uAiry (c n) ⁻¹' K_off ∩ Ioi (0 : ℝ)
  have hPreK_meas : MeasurableSet PreK :=
    ((continuous_uAiry (c n)).measurable hK_comp.isClosed.measurableSet).inter measurableSet_Ioi
  have hPreK_sub : PreK ⊆ Icc t_lo t_hi := fun t ⟨htK, htpos⟩ => by
    have hu_ab := hK_sub htK
    have hu_win : |uAiry (c n) t| ≤ M_K := abs_le.mpr
      ⟨by linarith [neg_abs_le CD.a, le_max_left |CD.a| |CD.b|, hu_ab.1],
       by linarith [le_abs_self CD.b, le_max_right |CD.a| |CD.b|, hu_ab.2]⟩
    exact ht_bds htc htpos hu_win
  have ht_le : t_lo ≤ t_hi := by
    have hxi := xiStar_pos
    dsimp [t_lo, t_hi]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith) (by linarith)) hc_pos.le) (by norm_num)
  have hint_PreK : IntegrableOn (spectralWeightSrc C.src (c n)) PreK meas.ν := by
    simpa using integrableOn_spectralWeightSrc_mul_of_continuousOn C hc_pos hsh12 ht_lo_pos ht_le meas
      hPreK_meas hPreK_sub (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) _)
  have hsm_eq : spectralMeasureSrc C.src (c n) meas.ν K_off =
      ENNReal.ofReal (∫ t in PreK, spectralWeightSrc C.src (c n) t ∂meas.ν) := by
    unfold spectralMeasureSrc
    rw [Measure.map_apply (continuous_uAiry (c n)).measurable hK_comp.isClosed.measurableSet,
      withDensity_apply _ ((continuous_uAiry (c n)).measurable hK_comp.isClosed.measurableSet),
      Measure.restrict_restrict ((continuous_uAiry (c n)).measurable hK_comp.isClosed.measurableSet)]
    refine (ofReal_integral_eq_lintegral_ofReal hint_PreK ?_).symm
    filter_upwards [ae_restrict_mem hPreK_meas] with t ht
    exact (spectralWeightSrc_pos hc_pos (by linarith only [hsh12]) ht.2).le
  have hsm_lt : spectralMeasureSrc C.src (c n) meas.ν K_off < ⊤ := by
    rw [hsm_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hsm_lt, ?_⟩
  rw [hsm_eq, ENNReal.toReal_ofReal (setIntegral_nonneg hPreK_meas fun t ht =>
    (spectralWeightSrc_pos hc_pos (by linarith only [hsh12]) ht.2).le)]
  have hsupp_ae : ∀ᵐ t ∂meas.ν, t ∈ F n ∪ Ici (B n - η n) := by
    have := measure_eq_zero_iff_ae_notMem.1 hν
    filter_upwards [this] with t ht using notMem_compl_iff.1 ht
  have h_ae : ∀ᵐ t ∂meas.ν, t ∈ PreK →
      t ∈ Ici (B n) ∧
      spectralWeightSrc C.src (c n) t ≤ (1 / (jac_lo * c_off)) * (gs0 n t / (2 * Real.pi)) := by
    filter_upwards [hsupp_ae] with t ht_supp ⟨htK, ht_pos⟩
    have ht_notF : t ∉ F n := by
      rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := CD.hS_sub i.1 i.2.1
      have h1 := hδ_sep (uAiry (c n) (s i n)) htK k
      have h2 := hsc i
      rw [← hk] at h1
      linarith [abs_lt.mp h2]
    have ht_geBη : B n - η n ≤ t := by
      rcases ht_supp with hF | hIci
      · exact absurd hF ht_notF
      · exact hIci
    have hu_le_Bη : uAiry (c n) t ≤ uAiry (c n) (B n - η n) :=
      uAiry_antitoneOn hc_pos hBη_pos.le ht_pos.le ht_geBη
    have hBη_lt : uAiry (c n) (B n - η n) < H.tm + δ / 2 := by
      have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hBηu :
        |uAiry (c n) (B n - η n) - H.tm| < δ / 2)
      linarith
    obtain ⟨m_tm, hm_tm⟩ := CD.hS_sub H.tm H.tm_mem
    have hu_sep_tm : δ ≤ |uAiry (c n) t - H.tm| := by rw [hm_tm]; exact hδ_sep _ htK m_tm
    have hu_le_tm : uAiry (c n) t ≤ H.tm - δ := by
      rcases le_or_gt (uAiry (c n) t) H.tm with hle | hgt
      · rw [abs_of_nonpos (by linarith)] at hu_sep_tm; linarith
      · rw [abs_of_pos (by linarith)] at hu_sep_tm; linarith
    have hu_Kl : uAiry (c n) t ∈ K_left := ⟨htK, show uAiry (c n) t ≤ H.tm - δ / 2 by linarith⟩
    have hu_lt_B : B n < t := by
      have hBu_ge : H.tm - δ / 4 < uAiry (c n) (B n) := by
        have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hBu : |uAiry (c n) (B n) - H.tm| < δ / 4)
        linarith
      by_contra hle; push Not at hle
      have := uAiry_antitoneOn hc_pos ht_pos.le hB_pos.le hle
      linarith
    have hu_win : |uAiry (c n) t| ≤ M_K := abs_le.mpr
      ⟨by linarith [neg_abs_le CD.a, le_max_left |CD.a| |CD.b|, (hK_sub htK).1],
       by linarith [le_abs_self CD.b, le_max_right |CD.a| |CD.b|, (hK_sub htK).2]⟩
    obtain ⟨_, hΔt, herrt⟩ := hC_ut hcut ht_pos hu_win
    let u := chartUT (c n) t
    have hu_err : |u - uAiry (c n) t| < pad := by rw [abs_sub_comm]; exact herrt.trans_lt hCut
    have hu_Icc : u ∈ Icc (-R_c) R_c := by
      have h1 := abs_le.mp hu_win; have h2 := abs_lt.mp hu_err
      exact ⟨by dsimp [R_c]; linarith [min_le_left 1 (min (η_uc / 2) (δ / 4))],
        by dsimp [R_c]; linarith [min_le_left 1 (min (η_uc / 2) (δ / 4))]⟩
    have hu0_Icc : uAiry (c n) t ∈ Icc (-R_c) R_c := by
      have h1 := abs_le.mp hu_win
      exact ⟨by dsimp [R_c]; linarith, by dsimp [R_c]; linarith⟩
    have hdist_uc : dist u (uAiry (c n) t) < η_uc := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hu_err.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (half_lt_self hηuc_pos)
    have hf_diff := hη_uc u hu_Icc (uAiry (c n) t) hu0_Icc hdist_uc
    rw [Real.dist_eq] at hf_diff
    have hG_u : δ_G / 2 ≤ (normProfile H.G (u : ℂ)).re := by
      have h1 := hδG_lb _ hu_Kl
      have h2 := (abs_lt.mp hf_diff).1
      dsimp [f_re] at h2; linarith
    have hu_cb : (u : ℂ) ∈ closedBall (0 : ℂ) R_c := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hu_Icc
    have hdist : dist (normProfile H.G (u : ℂ)) (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)) < δ_G / 4 :=
      hU0 (u : ℂ) hu_cb
    rw [dist_eq_norm] at hdist
    have hre := (Complex.abs_re_le_norm _).trans hdist.le
    rw [Complex.sub_re] at hre
    have hψ_ge : c_off ≤ (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re := by
      dsimp [c_off]; linarith [(abs_le.mp hre).2]
    have hu_vac : |u| ≤ virasoroAC (c n) ^ 2 := (abs_le.mpr hu_Icc).trans hVac
    have hgs_eq := gs_div_two_pi_eq_jacRatio_src C hc_pos hsh12 ht_pos hwe.1 hwe.2.1 hu_vac hΔt
    have hjac := (hjac_bds hjac_c ht_pos hu_win hu_vac).1
    have hsw_pos : 0 < spectralWeightSrc C.src (c n) t := spectralWeightSrc_pos hc_pos (by linarith only [hsh12]) ht_pos
    refine ⟨hu_lt_B.le, ?_⟩
    rw [hgs_eq]
    have hprod : jac_lo * c_off ≤ jacRatio (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re :=
      mul_le_mul hjac hψ_ge hcoff_pos.le (lt_of_lt_of_le hjac_lo_pos hjac).le
    calc spectralWeightSrc C.src (c n) t
        = (jac_lo * c_off) * spectralWeightSrc C.src (c n) t / (jac_lo * c_off) := by
          field_simp [hjac_lo_pos.ne', hcoff_pos.ne']
      _ ≤ (jacRatio (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re) *
            spectralWeightSrc C.src (c n) t / (jac_lo * c_off) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hsw_pos.le) (by positivity)
      _ = (1 / (jac_lo * c_off)) *
            (jacRatio (c n) t * spectralWeightSrc C.src (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re) := by ring
  have hint_PreK_Ici : IntegrableOn (spectralWeightSrc C.src (c n)) (PreK ∩ Ici (B n)) meas.ν :=
    hint_PreK.mono_set Set.inter_subset_left
  have hint_gs_div : IntegrableOn (fun t => gs0 n t / (2 * Real.pi)) (Ici (B n)) meas.ν :=
    hint_IciB.div_const _
  have h_eq_inter : ∫ t in PreK, spectralWeightSrc C.src (c n) t ∂meas.ν =
      ∫ t in PreK ∩ Ici (B n), spectralWeightSrc C.src (c n) t ∂meas.ν := by
    have hunion : PreK = (PreK ∩ Ici (B n)) ∪ (PreK ∩ (Ici (B n))ᶜ) :=
      (Set.inter_union_compl PreK (Ici (B n))).symm
    have hdisj : Disjoint (PreK ∩ Ici (B n)) (PreK ∩ (Ici (B n))ᶜ) :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    have hint2 : IntegrableOn (spectralWeightSrc C.src (c n)) (PreK ∩ (Ici (B n))ᶜ) meas.ν :=
      hint_PreK.mono_set Set.inter_subset_left
    have hzero : ∫ t in PreK ∩ (Ici (B n))ᶜ, spectralWeightSrc C.src (c n) t ∂meas.ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      change ∀ᵐ t ∂(meas.ν.restrict (PreK ∩ (Ici (B n))ᶜ)), spectralWeightSrc C.src (c n) t = 0
      rw [ae_restrict_iff' (hPreK_meas.inter measurableSet_Ici.compl)]
      filter_upwards [h_ae] with t ht ⟨htP, htNot⟩
      exact absurd (ht htP).1 htNot
    conv_lhs => rw [hunion]
    rw [setIntegral_union hdisj (hPreK_meas.inter measurableSet_Ici.compl) hint_PreK_Ici hint2, hzero, add_zero]
  rw [h_eq_inter]
  have hle_PI : ∫ t in PreK ∩ Ici (B n), spectralWeightSrc C.src (c n) t ∂meas.ν ≤
      (1 / (jac_lo * c_off)) * ∫ t in PreK ∩ Ici (B n), gs0 n t / (2 * Real.pi) ∂meas.ν := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hint_PreK_Ici ((hint_gs_div.mono_set Set.inter_subset_right).const_mul _) ?_
    change ∀ᵐ t ∂(meas.ν.restrict (PreK ∩ Ici (B n))),
      spectralWeightSrc C.src (c n) t ≤ (1 / (jac_lo * c_off)) * (gs0 n t / (2 * Real.pi))
    rw [ae_restrict_iff' (hPreK_meas.inter measurableSet_Ici)]
    filter_upwards [h_ae] with t ht ⟨htP, _⟩
    exact (ht htP).2
  have hc13_pos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
  have hηc_nn : 0 ≤ η n / (c n) ^ ((1 : ℝ) / 3) := div_nonneg hnn hc13_pos.le
  calc ∫ t in PreK ∩ Ici (B n), spectralWeightSrc C.src (c n) t ∂meas.ν
      ≤ (1 / (jac_lo * c_off)) * ∫ t in PreK ∩ Ici (B n), gs0 n t / (2 * Real.pi) ∂meas.ν := hle_PI
    _ ≤ (1 / (jac_lo * c_off)) * ∫ t in Ici (B n), gs0 n t / (2 * Real.pi) ∂meas.ν := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_gs_div ?_
          (Eventually.of_forall Set.inter_subset_right)) (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact div_nonneg (hwe.2.2.2 t (Or.inr ht)) Real.two_pi_pos.le
    _ ≤ (1 / (jac_lo * c_off)) * (C_pos * η n / (c n) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left h_gs_int (by positivity)
    _ = (C_pos / (jac_lo * c_off)) * (η n / (c n) ^ ((1 : ℝ) / 3)) := by ring
    _ ≤ C_K * η n / (c n) ^ ((1 : ℝ) / 3) := by
        rw [show C_K * η n / (c n) ^ ((1 : ℝ) / 3) = C_K * (η n / (c n) ^ ((1 : ℝ) / 3)) by ring]
        dsimp [C_K]; nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_mass_off_node_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_mass_off_node_src

end FormalResearch.ModularBootstrap.Mixtures
