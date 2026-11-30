module

public import FormalResearch.ModularBootstrap.Duality.Primal.HbMassMoments

/-!
# Window pairing lemma for near-optimal masses (`dsl:hb-mass`)

Problem-independent inputs of the first-moment clause of `Proposition E'-HB-M` (`dsl:hb-mass`):
the local positivity and padded-isolation lemmas of an `HbClusterData` window, and
`hb_mass_first_moment_of_pairing` (`∫_{W_{m0,n}(r)} (t - B_n)_+ dμ_n ≤ C_r η_n` from the positive-pairing
bound of the attaining extremal).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.Hadamard
  FormalResearch.ArgPrinciple

private instance (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

lemma normProfile_re_pos_of_mem_Icc (H : HermiteBiehlerData) (CD : HbClusterData H)
    {u : ℝ} (hu_ab : u ∈ Icc CD.a CD.b) (hu_tm : u ≤ H.tm) (hu_ne : ∀ k : Fin CD.K, u ≠ CD.z k) :
    0 < (normProfile H.G (u : ℂ)).re := by
  have him : (normProfile H.G (u : ℂ)).im = 0 := by
    unfold normProfile
    have h1 : H.G (u : ℂ) = ((H.G (u : ℂ)).re : ℂ) := Complex.ext rfl (H.G_real u)
    rw [h1]; simp
  have hnn : 0 ≤ (normProfile H.G (u : ℂ)).re := by
    unfold normProfile
    have h1 : H.G (u : ℂ) = ((H.G (u : ℂ)).re : ℂ) := Complex.ext rfl (H.G_real u)
    rw [h1]; simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr (hbExtremalProfile H).mass_pos.le) (H.G_nonneg_left u hu_tm)
  have hne : (normProfile H.G (u : ℂ)).re ≠ 0 := by
    intro h0
    have hzero : normProfile H.G (u : ℂ) = 0 := Complex.ext h0 him
    obtain ⟨k, hk⟩ := (CD.hzero_win (u : ℂ) (by simpa using hu_ab)).1 hzero
    exact hu_ne k (by exact_mod_cast hk)
  exact lt_of_le_of_ne hnn hne.symm

lemma eq_zero_and_deriv_eq_zero_of_analyticOrderNatAt_two {f : ℂ → ℂ} {z0 : ℂ}
    (han : AnalyticAt ℂ f z0) (hord2 : analyticOrderNatAt f z0 = 2) :
    f z0 = 0 ∧ deriv f z0 = 0 := by
  have h_ord_eq : analyticOrderAt f z0 = (2 : ℕ∞) := by
    have hne : analyticOrderAt f z0 ≠ ⊤ := by
      intro htop
      have : analyticOrderNatAt f z0 = 0 := by unfold analyticOrderNatAt; rw [htop]; rfl
      omega
    have h1 := ENat.natCast_toNat hne
    change (analyticOrderNatAt f z0 : ℕ∞) = _ at h1
    rw [← h1, hord2]; rfl
  obtain ⟨g, hg_an, _, hg_eq⟩ := han.analyticOrderAt_eq_natCast.mp h_ord_eq
  have hmul : f =ᶠ[𝓝 z0] fun z => (z - z0) ^ 2 * g z := by
    filter_upwards [hg_eq] with z hz; simpa [pow_two] using hz
  have hf0 : f z0 = 0 := by rw [hmul.eq_of_nhds]; simp
  have hd_mul : HasDerivAt (fun z : ℂ => (z - z0) ^ 2 * g z) 0 z0 := by
    have ha : HasDerivAt (fun z : ℂ => (z - z0) ^ 2) 0 z0 := by
      convert (((hasDerivAt_id z0).sub_const z0).fun_pow 2) using 1
      dsimp [id]; simp
    simpa using ha.fun_mul hg_an.differentiableAt.hasDerivAt
  have hdf0 : deriv f z0 = 0 := by rw [hmul.deriv_eq]; exact hd_mul.deriv
  exact ⟨hf0, hdf0⟩

lemma compact_pos_lower_bound (H : HermiteBiehlerData) {K : Set ℝ} (hK : IsCompact K)
    (hpos : ∀ u ∈ K, 0 < (normProfile H.G (u : ℂ)).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K, δ ≤ (normProfile H.G (u : ℂ)).re := by
  let f_re : ℝ → ℝ := fun u => (normProfile H.G (u : ℂ)).re
  have hf_cont : Continuous f_re :=
    Complex.continuous_re.comp ((normProfile_differentiable (hbExtremalProfile H)).continuous.comp Complex.continuous_ofReal)
  by_cases hne : K.Nonempty
  · obtain ⟨u0, hu0, hmin⟩ := hK.exists_isMinOn hne hf_cont.continuousOn
    exact ⟨f_re u0, hpos u0 hu0, fun u hu => hmin hu⟩
  · exact ⟨1, zero_lt_one, fun u hu => absurd ⟨u, hu⟩ hne⟩

lemma exists_pad_isolating {K : ℕ} (z : Fin K → ℝ) {a b z0 r : ℝ}
    (ha : a < z0 - r) (hb : z0 + r < b)
    (hsep : ∀ j : Fin K, z j ≠ z0 → r < |z j - z0|) :
    ∃ pad : ℝ, 0 < pad ∧ pad ≤ 1 ∧ a < z0 - r - pad ∧ z0 + r + pad < b ∧
      ∀ j : Fin K, z j ≠ z0 → r + pad < |z j - z0| := by
  classical
  let S_ne := Finset.univ.filter fun j : Fin K => z j ≠ z0
  have hS_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin K, z j ≠ z0 → δ < |z j - z0| - r := by
    by_cases hne : S_ne.Nonempty
    · let S_d := S_ne.image fun j => (|z j - z0| - r) / 2
      have hSd_ne : S_d.Nonempty := hne.image _
      refine ⟨S_d.min' hSd_ne, ?_, fun j hj => ?_⟩
      · obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_d hSd_ne)
        rw [← hj_eq]
        exact half_pos (sub_pos.mpr (hsep j (Finset.mem_filter.mp hj_mem).2))
      · have hj_mem : (|z j - z0| - r) / 2 ∈ S_d :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have hle := Finset.min'_le S_d _ hj_mem
        have hpos : 0 < |z j - z0| - r := sub_pos.mpr (hsep j hj)
        linarith
    · refine ⟨1, zero_lt_one, fun j hj => absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hS_pos
  let pad := min 1 (min ((z0 - r - a) / 2) (min ((b - (z0 + r)) / 2) δ))
  refine ⟨pad, by positivity, min_le_left _ _, ?_, ?_, fun j hj => ?_⟩
  · have : pad ≤ (z0 - r - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · have : pad ≤ (b - (z0 + r)) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have : pad ≤ δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hδ_lt j hj]

/-- Terminal Airy/HB first moment from the local holomorphic limit and the crossing
bound on the positive ray. The functions `weight` and `F` are linked by the
real chart change of variables `hrepr`. -/
lemma hb_mass_first_moment_of_pairing (H : HermiteBiehlerData) (CD : HbClusterData H)
    {c B η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hB_tend : Tendsto (fun n => uAiry (c n) (B n)) atTop (𝓝 H.tm))
    (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < H.tm - r) (hr_b : H.tm + r < CD.b)
    (hr_sep : ∀ k : Fin CD.K, CD.z k ≠ H.tm → r < |CD.z k - H.tm|)
    (adm : ℕ → Measure ℝ → Prop) (g weight : ℕ → ℝ → ℝ) (F : ℕ → ℂ → ℂ)
    (hsign : ∀ᶠ n in atTop, ∀ t ≥ B n, 0 ≤ g n t)
    (hgsB : ∀ᶠ n in atTop, g n (B n) = 0)
    (hweight : ∀ᶠ n in atTop, ∀ t > 0, 0 < weight n t)
    (hrepr : ∀ᶠ n in atTop, ∀ t > 0, |chartUT (c n) t| ≤ virasoroAC (c n) ^ 2 →
      virasoroDeltaChart (c n) (chartUT (c n) t) = t →
      g n t / (2 * Real.pi) = jacRatio (c n) t * weight n t * (F n (chartUT (c n) t : ℂ)).re)
    (hbl : ∀ R > (0 : ℝ),
      (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball (0 : ℂ) (R + 2))) ∧
      TendstoUniformlyOn F (normProfile H.G) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (F n)) (deriv (normProfile H.G)) atTop (closedBall (0 : ℂ) R))
    (hpair : ∃ C_pos > (0 : ℝ), ∀ᶠ n in atTop, ∀ ν, adm n ν →
      IntegrableOn (g n) (Ici (B n)) ν ∧
      (∫ t in Ici (B n), g n t / (2 * Real.pi) ∂ν) ≤ C_pos * η n / (c n) ^ ((1 : ℝ) / 3) ∧
      IntegrableOn (fun t => max (t - B n) 0 * weight n t)
        {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r} ν) :
    ∃ C_r > (0 : ℝ), ∀ᶠ n in atTop, ∀ ν, adm n ν →
      IntegrableOn (fun t => max (t - B n) 0 * weight n t)
        {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r} ν ∧
      ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r},
        max (t - B n) 0 * weight n t ∂ν ≤ C_r * η n := by
  classical
  let W : ℕ → Set ℝ := fun n => {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r}
  obtain ⟨pad, hpad_pos, _, hpad_a, hpad_b, hpad_sep⟩ :=
    exists_pad_isolating CD.z hr_a hr_b hr_sep
  let M_win : ℝ := |H.tm| + r + pad + 1
  let R_c : ℝ := M_win + 1
  obtain ⟨C_pos, hCpos_pos, h_near⟩ := hpair
  obtain ⟨hDiff, hUnif0, hUnif1⟩ := hbl R_c (by positivity)
  let c1 : ℝ := -(deriv (normProfile H.G) (H.tm : ℂ)).re / 2
  have hc1_pos : 0 < c1 := by dsimp [c1]; linarith [deriv_normProfile_tm_neg H]
  have hGder_cont : Continuous (fun u : ℝ => (deriv (normProfile H.G) (u : ℂ)).re) :=
    Complex.continuous_re.comp ((normProfile_deriv_differentiable H).continuous.comp Complex.continuous_ofReal)
  have hGder_nhds : ∀ᶠ (u : ℝ) in 𝓝 H.tm, (deriv (normProfile H.G) (u : ℂ)).re < -(3 / 2 : ℝ) * c1 := by
    refine hGder_cont.continuousAt.tendsto.eventually (gt_mem_nhds ?_)
    dsimp [c1]; linarith [deriv_normProfile_tm_neg H]
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.eventually_nhds_iff.mp hGder_nhds
  let r_loc : ℝ := min (r1 / 2) (min (r / 2) (pad / 2))
  have hr_loc_pos : 0 < r_loc := by positivity
  let K_ann : Set ℝ := Icc (H.tm - r - pad) (H.tm - r_loc)
  have hK_pos : ∀ u ∈ K_ann, 0 < (normProfile H.G (u : ℂ)).re := fun u hu => by
    refine normProfile_re_pos_of_mem_Icc H CD ⟨by linarith [hu.1, hpad_a], by linarith [hu.2, hpad_b]⟩
      (by linarith [hu.2]) fun k => ?_
    by_cases hkm : CD.z k = H.tm
    · linarith [hu.2, hkm]
    · have hk_sep := hpad_sep k hkm
      rcases le_or_gt (CD.z k) H.tm with hle | hgt
      · have : CD.z k < H.tm - r - pad := by rw [abs_of_nonpos (by linarith)] at hk_sep; linarith
        linarith [hu.1]
      · linarith [hu.2]
  obtain ⟨δ_K, hδK_pos, hδK_lb⟩ := compact_pos_lower_bound H isCompact_Icc hK_pos
  let c_low : ℝ := min c1 (δ_K / (2 * (r + r_loc + pad)))
  have hclow_pos : 0 < c_low := by positivity
  obtain ⟨C_d, hCd, hmv_bds⟩ := virasoroDeltaChart_mvt_bounds
  have hCd_pos : 0 < C_d := lt_of_lt_of_le (half_pos cStar_pos) hCd
  obtain ⟨jac_c0, jac_lo, _, _, hjac_lo_pos, _, hjac_bds⟩ := jacRatio_bounds (show 0 ≤ M_win by positivity)
  obtain ⟨C_ut, c_ut, _, _, hC_ut⟩ := chartUT_sub_uAiry_err (show 0 ≤ M_win by positivity)
  let C_r : ℝ := (C_d / (jac_lo * c_low)) * C_pos + 1
  refine ⟨C_r, by positivity, ?_⟩
  have hB_chart := chartUT_tendsto_of_uAiry hc (eventually_pos_of_uAiry_tendsto hc hB_tend) hB_tend
  have hCerr : ∀ᶠ n in atTop, C_ut * (c n) ^ (-(2 / 3 : ℝ)) < pad / 2 := by
    have h0 : Tendsto (fun n => C_ut * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul C_ut
    exact h0.eventually (gt_mem_nhds (by positivity))
  rw [Metric.tendstoUniformlyOn_iff] at hUnif0 hUnif1
  filter_upwards [h_near, hsign, hgsB, hrepr, hweight, hDiff, hUnif0 (δ_K / 2) (half_pos hδK_pos),
    hUnif1 (c1 / 2) (half_pos hc1_pos),
    hB_chart.eventually (Metric.ball_mem_nhds H.tm (lt_min (half_pos hr_loc_pos) (half_pos hpad_pos))),
    eventually_pos_of_uAiry_tendsto hc hB_tend,
    hB_tend.eventually (Metric.ball_mem_nhds H.tm (half_pos hpad_pos)),
    hCerr, hc.eventually_ge_atTop (max jac_c0 (max c_ut 1)),
    virasoroAC_sq_eventually_ge hc R_c, hη_nn]
    with n hnear hsign hzero hrepr hwt hDiffn hU0 hU1 hBc hB_pos hBu hCut hc_ge hVac hnn ν hν
  have hc_pos : 0 < c n := zero_lt_one.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))
  have hjac_c : jac_c0 ≤ c n := (le_max_left _ _).trans hc_ge
  have hcut : c_ut ≤ c n := (le_max_left _ _).trans ((le_max_right _ _).trans hc_ge)
  obtain ⟨hint_IciB, h_gs_int, hint_W⟩ := hnear ν hν
  have hW_meas : MeasurableSet (W n) :=
    measurableSet_Ioi.inter ((continuous_abs.comp ((continuous_uAiry (c n)).sub continuous_const)).measurable measurableSet_Iic)
  refine ⟨hint_W, ?_⟩
  let uB := chartUT (c n) (B n)
  have huB_ball : |uB - H.tm| < min (r_loc / 2) (pad / 2) := by simpa [uB, Metric.mem_ball, Real.dist_eq] using hBc
  have huB_loc : |uB - H.tm| < r_loc / 2 := by
    have h := abs_lt.mp huB_ball
    exact abs_lt.mpr ⟨by linarith [min_le_left (r_loc / 2) (pad / 2)],
      by linarith [min_le_left (r_loc / 2) (pad / 2)]⟩
  have huB_pad : |uB - H.tm| < pad / 2 := abs_lt.mpr
    ⟨by linarith [(abs_lt.mp huB_ball).1, min_le_right (r_loc / 2) (pad / 2)],
     by linarith [(abs_lt.mp huB_ball).2, min_le_right (r_loc / 2) (pad / 2)]⟩
  have hBu_win : |uAiry (c n) (B n)| ≤ M_win := by
    have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hBu : |uAiry (c n) (B n) - H.tm| < pad / 2)
    dsimp [M_win]; exact abs_le.mpr ⟨by linarith [neg_abs_le H.tm], by linarith [le_abs_self H.tm]⟩
  obtain ⟨_, hΔB, _⟩ := hC_ut hcut hB_pos hBu_win
  have huB_vac : |uB| ≤ virasoroAC (c n) ^ 2 := by
    have := abs_lt.mp huB_pad
    exact (abs_le.mpr ⟨by linarith [neg_abs_le H.tm], by linarith [le_abs_self H.tm]⟩).trans
      ((show |H.tm| + pad / 2 ≤ R_c by dsimp [R_c, M_win]; linarith).trans hVac)
  have hψB : (F n (uB : ℂ)).re = 0 := by
    have heq := hrepr (B n) hB_pos huB_vac hΔB
    rw [hzero, zero_div] at heq
    have hjac := (hjac_bds hjac_c hB_pos hBu_win huB_vac).1
    exact (mul_eq_zero.mp heq.symm).resolve_left
      (mul_ne_zero (hjac_lo_pos.trans_le hjac).ne' (hwt _ hB_pos).ne')
  have hlin_loc : ∀ u ∈ Icc (H.tm - r_loc) uB,
      c1 * (uB - u) ≤ (F n (u : ℂ)).re := by
    have hr_loc_le : r_loc ≤ r :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hr_pos.le))
    refine lin_lower_bound_of_holo hDiffn (by linarith [(abs_lt.mp huB_loc).1]) (fun u hu => ?_) hψB (fun u hu => ?_)
    · simp only [Metric.mem_ball, Complex.dist_eq, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      have hpad := abs_lt.mp huB_pad
      have : |u| ≤ R_c := by
        dsimp [R_c, M_win]
        exact abs_le.mpr ⟨by linarith [neg_abs_le H.tm, hu.1, hpad_pos, hr_loc_le],
          by linarith [le_abs_self H.tm, hu.2, hpad.2, hr_pos, hpad_pos]⟩
      linarith
    · have hu_cb : (u : ℂ) ∈ closedBall (0 : ℂ) R_c := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        have hpad := abs_lt.mp huB_pad
        dsimp [R_c, M_win]
        exact abs_le.mpr ⟨by linarith [neg_abs_le H.tm, hu.1, hpad_pos, hr_loc_le],
          by linarith [le_abs_self H.tm, hu.2, hpad.2, hr_pos, hpad_pos]⟩
      have hu_ball : u ∈ ball H.tm r1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 := (abs_lt.mp huB_loc).2
        have h2 : r_loc ≤ r1 / 2 := min_le_left _ _
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hdG := (hr1_sub hu_ball).le
      have hdist : dist (deriv (normProfile H.G) (u : ℂ)) (deriv (F n) (u : ℂ)) < c1 / 2 :=
        hU1 (u : ℂ) hu_cb
      rw [dist_eq_norm] at hdist
      have hre := (Complex.abs_re_le_norm _).trans hdist.le
      rw [Complex.sub_re] at hre
      linarith [abs_le.mp hre]
  have h_pt : ∀ t ∈ W n ∩ Ici (B n),
      max (t - B n) 0 * (weight n) t ≤
        (C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3) * (g n t / (2 * Real.pi)) := by
    intro t ⟨htW, htB⟩
    have ht_pos : 0 < t := htW.1
    have hu_win : |uAiry (c n) t| ≤ M_win := by
      have := abs_le.mp htW.2
      dsimp [M_win]; exact abs_le.mpr ⟨by linarith [neg_abs_le H.tm], by linarith [le_abs_self H.tm]⟩
    obtain ⟨_, hΔt, herrt⟩ := hC_ut hcut ht_pos hu_win
    let u := chartUT (c n) t
    have hu_close : |u - H.tm| ≤ r + pad / 2 := by
      have h1 := abs_le.mp htW.2
      have h2 := abs_lt.mp (herrt.trans_lt hCut)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu_vac : |u| ≤ virasoroAC (c n) ^ 2 := by
      have h1 := abs_le.mp hu_close
      exact (abs_le.mpr ⟨by linarith [neg_abs_le H.tm], by linarith [le_abs_self H.tm]⟩).trans
        ((show |H.tm| + (r + pad / 2) ≤ R_c by dsimp [R_c, M_win]; linarith).trans hVac)
    have hu_le_uB : u ≤ uB := by
      by_contra hlt; push Not at hlt
      have := (virasoroDeltaChart_strictAnti hc_pos) (abs_le.mp huB_vac) (abs_le.mp hu_vac) hlt
      rw [hΔB, hΔt] at this; linarith [mem_Ici.mp htB]
    have hmvt := (hmv_bds hc_pos hu_vac huB_vac hu_le_uB).2
    rw [hΔt, hΔB] at hmvt
    have hψ_lb : c_low * (uB - u) ≤ (F n (u : ℂ)).re := by
      by_cases hloc : H.tm - r_loc ≤ u
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hu_le_uB)).trans
          (hlin_loc u ⟨hloc, hu_le_uB⟩)
      · push Not at hloc
        have hu_K : u ∈ K_ann := ⟨by linarith [(abs_le.mp hu_close).1], hloc.le⟩
        have hG_lb := hδK_lb u hu_K
        have hu_cb : (u : ℂ) ∈ closedBall (0 : ℂ) R_c := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          have h1 := abs_le.mp hu_close
          exact abs_le.mpr ⟨by linarith [neg_abs_le H.tm], by linarith [le_abs_self H.tm]⟩
        have hdist : dist (normProfile H.G (u : ℂ)) (F n (u : ℂ)) < δ_K / 2 :=
          hU0 (u : ℂ) hu_cb
        rw [dist_eq_norm] at hdist
        have hre := (Complex.abs_re_le_norm _).trans hdist.le
        rw [Complex.sub_re] at hre
        have hψ_ge : δ_K / 2 ≤ (F n (u : ℂ)).re := by linarith [(abs_le.mp hre).2]
        have hu_diff_bd : uB - u ≤ r + r_loc + pad := by
          have h1 := (abs_lt.mp huB_loc).2
          have h2 := (abs_le.mp hu_close).1
          linarith
        have hmul_le : (δ_K / (2 * (r + r_loc + pad))) * (uB - u) ≤ δ_K / 2 := by
          have hr_den : 0 < 2 * (r + r_loc + pad) := by positivity
          calc (δ_K / (2 * (r + r_loc + pad))) * (uB - u)
              ≤ (δ_K / (2 * (r + r_loc + pad))) * (r + r_loc + pad) :=
                mul_le_mul_of_nonneg_left hu_diff_bd (by positivity)
            _ = δ_K / 2 := by field_simp [(by positivity : r + r_loc + pad ≠ 0)]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hu_le_uB)).trans (hmul_le.trans hψ_ge)
    have hgs_eq := hrepr t ht_pos hu_vac hΔt
    have hjac := (hjac_bds hjac_c ht_pos hu_win hu_vac).1
    have hsw_pos : 0 < (weight n) t := hwt t ht_pos
    have ht_max : max (t - B n) 0 = t - B n := max_eq_left (sub_nonneg.mpr (mem_Ici.mp htB))
    rw [ht_max, hgs_eq]
    have hc13_pos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
    have hprod_le : (t - B n) * (weight n) t ≤
        (C_d * (c n) ^ ((1 : ℝ) / 3) * (uB - u)) * (weight n) t :=
      mul_le_mul_of_nonneg_right hmvt hsw_pos.le
    have hprod_le2 : (C_d * (c n) ^ ((1 : ℝ) / 3) * (uB - u)) * (weight n) t ≤
        (C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3) *
          (jacRatio (c n) t * (weight n) t * (F n (u : ℂ)).re) := by
      have h1 : (uB - u) ≤ (1 / (jac_lo * c_low)) * (jacRatio (c n) t * (F n (u : ℂ)).re) := by
        have hψ_nn : 0 ≤ (F n (u : ℂ)).re :=
          (mul_nonneg hclow_pos.le (sub_nonneg.mpr hu_le_uB)).trans hψ_lb
        have hstep1 : c_low * (uB - u) * jac_lo ≤ (F n (u : ℂ)).re * jacRatio (c n) t :=
          mul_le_mul hψ_lb hjac hjac_lo_pos.le hψ_nn
        calc uB - u = (c_low * (uB - u) * jac_lo) / (jac_lo * c_low) := by
              field_simp [hjac_lo_pos.ne', hclow_pos.ne']
          _ ≤ ((F n (u : ℂ)).re * jacRatio (c n) t) / (jac_lo * c_low) :=
              div_le_div_of_nonneg_right hstep1 (mul_pos hjac_lo_pos hclow_pos).le
          _ = (1 / (jac_lo * c_low)) * (jacRatio (c n) t * (F n (u : ℂ)).re) := by ring
      calc (C_d * (c n) ^ ((1 : ℝ) / 3) * (uB - u)) * (weight n) t
          = C_d * (c n) ^ ((1 : ℝ) / 3) * (weight n) t * (uB - u) := by ring
        _ ≤ C_d * (c n) ^ ((1 : ℝ) / 3) * (weight n) t *
              ((1 / (jac_lo * c_low)) * (jacRatio (c n) t * (F n (u : ℂ)).re)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3) *
              (jacRatio (c n) t * (weight n) t * (F n (u : ℂ)).re) := by ring
    exact hprod_le.trans hprod_le2
  have hsplit_W : ∫ t in W n, max (t - B n) 0 * (weight n) t ∂ν =
      ∫ t in W n ∩ Ici (B n), max (t - B n) 0 * (weight n) t ∂ν := by
    have hunion : W n = (W n ∩ Ici (B n)) ∪ (W n ∩ (Ici (B n))ᶜ) := (Set.inter_union_compl (W n) (Ici (B n))).symm
    have hdisj : Disjoint (W n ∩ Ici (B n)) (W n ∩ (Ici (B n))ᶜ) :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    have hint1 : IntegrableOn (fun t => max (t - B n) 0 * (weight n) t)
        (W n ∩ Ici (B n)) ν := hint_W.mono_set Set.inter_subset_left
    have hint2 : IntegrableOn (fun t => max (t - B n) 0 * (weight n) t)
        (W n ∩ (Ici (B n))ᶜ) ν := hint_W.mono_set Set.inter_subset_left
    have hzero : ∫ t in W n ∩ (Ici (B n))ᶜ, max (t - B n) 0 * (weight n) t ∂ν = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hlt : t < B n := not_le.mp ht.2
      rw [max_eq_right (sub_nonpos.mpr hlt.le), zero_mul]
    conv_lhs => rw [hunion]
    rw [setIntegral_union hdisj (hW_meas.inter measurableSet_Ici.compl) hint1 hint2, hzero, add_zero]
  have hint_WI : IntegrableOn (fun t => max (t - B n) 0 * (weight n) t) (W n ∩ Ici (B n)) ν :=
    hint_W.mono_set Set.inter_subset_left
  have hint_gs_div : IntegrableOn (fun t => g n t / (2 * Real.pi)) (Ici (B n)) ν :=
    hint_IciB.div_const _
  have hc13_pos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
  rw [hsplit_W]
  calc ∫ t in W n ∩ Ici (B n), max (t - B n) 0 * (weight n) t ∂ν
      ≤ ∫ t in W n ∩ Ici (B n),
          ((C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3)) * (g n t / (2 * Real.pi)) ∂ν := by
          refine setIntegral_mono_on hint_WI ((hint_gs_div.mono_set Set.inter_subset_right).const_mul _)
            (hW_meas.inter measurableSet_Ici) (fun t ht => by simpa [mul_assoc] using h_pt t ht)
    _ = ((C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3)) *
          ∫ t in W n ∩ Ici (B n), g n t / (2 * Real.pi) ∂ν := integral_const_mul _ _
    _ ≤ ((C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3)) *
          ∫ t in Ici (B n), g n t / (2 * Real.pi) ∂ν := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_gs_div ?_
            (Eventually.of_forall Set.inter_subset_right)) (by positivity)
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          exact div_nonneg (hsign t ht) Real.two_pi_pos.le
    _ ≤ ((C_d / (jac_lo * c_low)) * (c n) ^ ((1 : ℝ) / 3)) * (C_pos * η n / (c n) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left h_gs_int (by positivity)
    _ = ((C_d / (jac_lo * c_low)) * C_pos) * η n := by field_simp [hc13_pos.ne']
    _ ≤ C_r * η n := mul_le_mul_of_nonneg_right (by dsimp [C_r]; linarith) hnn

end FormalResearch.ModularBootstrap.FixedWeight
