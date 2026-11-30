module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClusterGeometry
public import FormalResearch.ModularBootstrap.Duality.Primal.HbMassPairing
public import FormalResearch.ModularBootstrap.Duality.Primal.OneLevelClusters

/-!
# First-cluster moment for near-optimal common sources

The source crossing inequality bounds the positive pairing by the short interval
below the attained threshold. The common terminal-profile estimate then yields
the first-moment bound in `dsl:hb-mass` at the one-level Airy node.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open Blowup ConcreteBootstrap FixedWeight FixedWeightTip Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

private lemma source_gs_div_two_pi (C : CommonSource) {c t : ℝ} (hc : 0 < c)
    (hca : 12 * C.a₀ ≤ c) (ht : 0 < t) {g : ℝ → ℝ} (hg : IsSourceWeakExtremal C.src c g)
    (hu : |chartUT c t| ≤ virasoroAC c ^ 2) (hΔ : virasoroDeltaChart c (chartUT c t) = t) :
    g t / (2 * Real.pi) = jacRatio c t * spectralWeightSrc C.src c t *
      (psiTildeSrc C.src c g (chartUT c t : ℂ)).re := by
  obtain ⟨_, _, hder⟩ := virasoroDeltaChart_deriv_abs_bounds
  have hJ₀ := (mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc (1 / 3 : ℝ))).trans_le (hder hc hu).1
  have hJ := jAiry_pos hc ht
  have hV := (C.at_ (show C.a₀ ≤ c / 12 by linarith only [hca])).pos_V ht
  rw [psiTildeSrc_re_ofReal C.src hc hg.1 hu, hg.2.1, inv_one, one_mul, hΔ]
  unfold jacRatio spectralWeightSrc
  field_simp [neg_ne_zero.mp hJ₀.ne', hJ.ne', hV.ne', Real.pi_ne_zero]

private lemma continuousOn_spectralWeightSrc (C : CommonSource) {c : ℝ}
    (hc : 0 < c) (hca : 12 * C.a₀ ≤ c) : ContinuousOn (spectralWeightSrc C.src c) (Ioi 0) := by
  unfold spectralWeightSrc
  refine continuousOn_const.div (((continuous_const.mul (C.src.continuous_cardyV _)).mul
    (continuous_jAiry c)).continuousOn) fun t ht => ?_
  exact (mul_pos (mul_pos Real.two_pi_pos
    ((C.at_ (show C.a₀ ≤ c / 12 by linarith only [hca])).pos_V ht)) (jAiry_pos hc ht)).ne'

private lemma source_window_integrable (C : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ (m : SourceCrossingMeasure C.src (c n / 12)) (f : ℝ → ℝ), Continuous f →
      IntegrableOn (fun t => f t * spectralWeightSrc C.src (c n) t)
        {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - airyZero 1| ≤ r} m.ν := by
  obtain ⟨c₀, _, hband⟩ := uAiry_window_t_bounds (show 0 ≤ |airyZero 1| + r by positivity)
  filter_upwards [hc.eventually_ge_atTop c₀, hc.eventually_gt_atTop 0,
    hc.eventually_ge_atTop (12 * C.a₀)] with n hn hcn hca m f hf
  let W := {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - airyZero 1| ≤ r}
  let l := c n * (xiStar / 2) ^ 2 / 3
  let h := c n * (3 * xiStar / 2) ^ 2 / 3
  have hl : 0 < l := by dsimp only [l]; have := xiStar_pos; positivity
  have hsub : W ⊆ Icc l h := by
    intro t ht
    apply hband hn ht.1
    have htri := abs_add_le (uAiry (c n) t - airyZero 1) (airyZero 1)
    rw [sub_add_cancel] at htri
    linarith only [htri, ht.2]
  have hmes : MeasurableSet W := measurableSet_Ioi.inter
    ((continuous_abs.comp ((continuous_uAiry (c n)).sub continuous_const)).measurable measurableSet_Iic)
  have hfin : m.ν W ≠ ∞ := (lt_of_le_of_lt
    (measure_mono (hsub.trans (Icc_subset_Icc hl.le le_rfl))) (measure_Icc_lt_top_src m h)).ne
  have hw := (continuousOn_spectralWeightSrc C hcn hca).mono (fun t ht => hl.trans_le ht.1 : Icc l h ⊆ Ioi 0)
  exact (hf.continuousOn.mul hw).integrableOn_of_subset_isCompact isCompact_Icc hmes hsub hfin

private lemma source_spectral_closed_window (C : CommonSource) {c r : ℝ} (hc : 0 < c)
    (hca : 12 * C.a₀ ≤ c) (ν : Measure ℝ)
    (hint : IntegrableOn (spectralWeightSrc C.src c)
      {t ∈ Ioi (0 : ℝ) | |uAiry c t - airyZero 1| ≤ r} ν) :
    (spectralMeasureSrc C.src c ν (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal =
      ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry c t - airyZero 1| ≤ r}, spectralWeightSrc C.src c t ∂ν := by
  let S := uAiry c ⁻¹' Icc (airyZero 1 - r) (airyZero 1 + r)
  have hS : MeasurableSet S := (continuous_uAiry c).measurable measurableSet_Icc
  have heq : S ∩ Ioi 0 = {t ∈ Ioi (0 : ℝ) | |uAiry c t - airyZero 1| ≤ r} := by
    ext t
    change ((airyZero 1 - r ≤ uAiry c t ∧ uAiry c t ≤ airyZero 1 + r) ∧ 0 < t) ↔
      0 < t ∧ |uAiry c t - airyZero 1| ≤ r
    rw [abs_le]
    refine ⟨fun h => ⟨h.2, by linarith only [h.1.1], by linarith only [h.1.2]⟩,
      fun h => ⟨⟨by linarith only [h.2.1], by linarith only [h.2.2]⟩, h.1⟩⟩
  unfold spectralMeasureSrc spectralDensitySrc
  rw [Measure.map_apply (continuous_uAiry c).measurable measurableSet_Icc,
    withDensity_apply _ hS, Measure.restrict_restrict hS, heq]
  have hnn : 0 ≤ᵐ[ν.restrict {t ∈ Ioi (0 : ℝ) | |uAiry c t - airyZero 1| ≤ r}]
      spectralWeightSrc C.src c := by
    rw [← heq]
    filter_upwards [ae_restrict_mem (hS.inter measurableSet_Ioi)] with t ht
    exact (spectralWeightSrc_pos hc hca ht.2).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

private lemma source_extremal_pairing (C : CommonSource) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n) (hηo : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hsep : r < |airyZero 1 - airyZero 2|)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure C.src (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0)
    {g : ℕ → ℝ → ℝ} (hg : ∀ᶠ n in atTop, IsSourceWeakExtremal C.src (c n) (g n))
    (hzero : ∀ᶠ n in atTop, g n (C.src.T_V (c n)) = 0) :
    ∃ D > (0 : ℝ), ∀ᶠ n in atTop,
      IntegrableOn (g n) (Ici (C.src.T_V (c n))) (ν n) ∧
      (∫ t in Ici (C.src.T_V (c n)), g n t / (2 * Real.pi) ∂(ν n)) ≤ D * η n / (c n) ^ ((1 : ℝ) / 3) := by
  let B n := C.src.T_V (c n)
  let x := airyZero 1
  let M := |x| + r
  let W n := {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - x| ≤ r}
  let F n := psiTildeSrc C.src (c n) (g n)
  let R := (Nat.ceil (M + 2) : ℝ) + 1
  have hR : M + 2 ≤ R := (Nat.le_ceil (M + 2)).trans (le_add_of_nonneg_right zero_le_one)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hB := src_uAiry_T_V_tendsto C hc
  obtain ⟨hA, hpos⟩ := uAiry_sub_shift_tendsto hc hB hη hηo
  obtain ⟨c₀, jlo, A, _, hjlo, hle, hjac⟩ := jacRatio_bounds hM
  have hApos := hjlo.trans_le hle
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (normProfile_deriv_differentiable HermiteBiehlerData.airy).continuous.continuousOn
  have hDpos : 0 < max D 0 + 1 := by positivity
  have hCauchy := (src_weakExtremal_blnorm C hc hg).2 (Nat.ceil (M + 2))
  have hder : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (F n) z‖ ≤ max D 0 + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hCauchy.2.2.1 1 zero_lt_one] with n hn z hz
    have h := hn z hz
    rw [dist_eq_norm, norm_sub_rev] at h
    change ‖deriv (F n) z - deriv airyProfile z‖ < 1 at h
    have hDz : ‖deriv airyProfile z‖ ≤ D := hD z hz
    calc ‖deriv (F n) z‖ ≤ ‖deriv (F n) z - deriv airyProfile z‖ + ‖deriv airyProfile z‖ := norm_le_norm_sub_add _ _
      _ ≤ max D 0 + 1 := by linarith only [h, hDz, le_max_left D 0]
  let w := airyNodeWeight 0 + 1
  have hw : 0 < w := by dsimp only [w]; have := airyNodeWeight_pos 0; positivity
  let L := A * (max D 0 + 1) * (2 / cStar)
  have hL : 0 < L := by dsimp only [L]; have := cStar_pos; positivity
  refine ⟨L * w, mul_pos hL hw, ?_⟩
  obtain ⟨_, _, hmvt⟩ := virasoroDeltaChart_mvt_bounds
  have hcloseB := hB.eventually (ball_mem_nhds x hr)
  have hcloseA := hA.eventually (ball_mem_nhds x hr)
  have hMass := (src_near_opt_first_node_mass C hc hηo hν hr hsep).2.eventually
    (gt_mem_nhds (show airyNodeWeight 0 < w by dsimp only [w]; linarith only))
  filter_upwards [hc.eventually_ge_atTop c₀, hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀),
    hcloseA, hcloseB, hpos, hη, hg, hzero, hν, hder, hCauchy.1, hMass,
    source_chartUT_window hc hM zero_lt_one, source_window_integrable C hc hr]
    with n hcn hcp hca hA hB hpos hη hg hzero hν hder han hMass hchart hintW
  obtain ⟨m, hνm, hsupp⟩ := hν
  rw [hνm] at hMass ⊢
  let A₀ := B n - η n
  let J := Ico A₀ (B n)
  have hAB : A₀ ≤ B n := sub_le_self _ hη
  have hBpos : 0 < B n := hpos.trans_le hAB
  have hBw : |uAiry (c n) (B n) - x| ≤ r := (by simpa only [mem_ball, Real.dist_eq] using hB :
    |uAiry (c n) (B n) - x| < r).le
  have hAw : |uAiry (c n) A₀ - x| ≤ r := (by simpa only [A₀, B, mem_ball, Real.dist_eq] using hA :
    |uAiry (c n) A₀ - x| < r).le
  have hsub : J ⊆ W n := by
    intro t ht
    have htA := uAiry_antitone hcp ht.1
    have htB := uAiry_antitone hcp ht.2.le
    exact ⟨hpos.trans_le ht.1, abs_le.mpr ⟨by linarith only [(abs_le.mp hBw).1, htB],
      by linarith only [(abs_le.mp hAw).2, htA]⟩⟩
  have hMw {t : ℝ} (ht : |uAiry (c n) t - x| ≤ r) : |uAiry (c n) t| ≤ M := by
    have htri := abs_add_le (uAiry (c n) t - x) x
    rw [sub_add_cancel] at htri
    exact htri.trans (by dsimp only [M]; linarith only [ht])
  have hchart' {t : ℝ} (ht : 0 < t) (htw : |uAiry (c n) t - x| ≤ r) :
      let u := chartUT (c n) t
      virasoroDeltaChart (c n) u = t ∧ |u| ≤ virasoroAC (c n) ^ 2 ∧ (u : ℂ) ∈ closedBall 0 R := by
    obtain ⟨heq, hAc, herr⟩ := hchart ht (hMw htw)
    refine ⟨heq, hAc, ?_⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have htri := abs_add_le (chartUT (c n) t - uAiry (c n) t) (uAiry (c n) t)
    rw [sub_add_cancel] at htri
    linarith only [htri, hMw htw, herr, hR]
  let uB := chartUT (c n) (B n)
  obtain ⟨hΔB, hAcB, hballB⟩ := hchart' hBpos hBw
  have hfloor : C.a₀ ≤ c n / 12 := by linarith only [hca]
  have hMpos : 0 < C.src.cardyNorm (c n / 12) (g n) := hg.2.1 ▸ zero_lt_one
  have hFB : F n (uB : ℂ) = 0 := by
    apply (psiTildeSrc_zero_iff hcp hfloor hg.1 hMpos hAcB).2
    rwa [hΔB]
  let hcoef := L * η n / (c n) ^ ((1 : ℝ) / 3)
  have hc13 := Real.rpow_pos_of_pos hcp (1 / 3 : ℝ)
  have hcoef_nn : 0 ≤ hcoef := div_nonneg (mul_nonneg hL.le hη) hc13.le
  have hpt (t : ℝ) (ht : t ∈ J) :
      -(g n t / (2 * Real.pi)) ≤ hcoef * spectralWeightSrc C.src (c n) t := by
    have htw := hsub ht
    obtain ⟨hΔ, hAc, hball⟩ := hchart' htw.1 htw.2
    let u := chartUT (c n) t
    have hu : uB ≤ u := ((virasoroDeltaChart_strictAnti hcp).le_iff_ge
      (abs_le.mp hAc) (abs_le.mp hAcB)).mp (by rw [hΔ, hΔB]; exact ht.2.le)
    have hdist := (hmvt hcp hAcB hAc hu).1
    rw [hΔB, hΔ] at hdist
    have hdu : u - uB ≤ (2 / cStar) * η n / (c n) ^ ((1 : ℝ) / 3) := by
      apply (le_div_iff₀ hc13).2
      have hηt : B n - t ≤ η n := by have := ht.1; dsimp only [A₀] at this; linarith only [this]
      change cStar / 2 * (c n) ^ ((1 : ℝ) / 3) * (u - uB) ≤ B n - t at hdist
      have h := mul_le_mul_of_nonneg_left (hdist.trans hηt) (div_nonneg two_pos.le cStar_pos.le)
      have hcancel : (2 / cStar) * (cStar / 2 * (c n) ^ ((1 : ℝ) / 3) * (u - uB)) =
          (u - uB) * (c n) ^ ((1 : ℝ) / 3) := by field_simp [cStar_pos.ne']
      rwa [hcancel] at h
    have hdiff := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (han z hz).differentiableAt) hder hballB hball
    change ‖F n (u : ℂ) - F n (uB : ℂ)‖ ≤ (max D 0 + 1) * ‖(u : ℂ) - (uB : ℂ)‖ at hdiff
    rw [hFB, sub_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu)] at hdiff
    have hj := hjac hcn htw.1 (hMw htw.2) hAc
    have hj0 : 0 ≤ jacRatio (c n) t := hjlo.le.trans hj.1
    have hwt := spectralWeightSrc_pos hcp hca htw.1
    have hFn := (Complex.abs_re_le_norm (F n (u : ℂ))).trans hdiff
    have hrhs := mul_le_mul hj.2 (hFn.trans (mul_le_mul_of_nonneg_left hdu hDpos.le))
      (abs_nonneg _) hApos.le
    rw [source_gs_div_two_pi C hcp hca htw.1 hg hAc hΔ]
    calc -(jacRatio (c n) t * spectralWeightSrc C.src (c n) t * (F n (u : ℂ)).re)
        = jacRatio (c n) t * (-(F n (u : ℂ)).re) * spectralWeightSrc C.src (c n) t := by ring
      _ ≤ jacRatio (c n) t * |(F n (u : ℂ)).re| * spectralWeightSrc C.src (c n) t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_abs _) hj0) hwt.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrhs.trans_eq (by dsimp only [hcoef, L]; ring)) hwt.le
  obtain ⟨hint, hsum⟩ := lemma_fwX_one_sided_src C.src (C.at_ hfloor).crossingBounds (C.at_ hfloor).pos
    m hg.1 hg.2.2.2
  rw [hg.2.2.1, zero_add, restrict_Ici_eq_self_src m] at hsum
  rw [IntegrableOn, restrict_Ici_eq_self_src m] at hint
  refine ⟨hint.integrableOn, ?_⟩
  have hcut : m.ν.restrict (Ici A₀) = m.ν := Measure.restrict_eq_self_of_ae_mem
    ((measure_eq_zero_iff_ae_notMem.mp hsupp).mono fun _ ht => not_not.mp ht)
  have htotal : (∫ t, g n t / (2 * Real.pi) ∂m.ν) ≤ 0 := by
    rw [integral_div]
    exact div_nonpos_of_nonpos_of_nonneg hsum Real.two_pi_pos.le
  have hsplit : (∫ t in J, g n t / (2 * Real.pi) ∂m.ν) +
      (∫ t in Ici (B n), g n t / (2 * Real.pi) ∂m.ν) = ∫ t, g n t / (2 * Real.pi) ∂m.ν := by
    have hdisj : Disjoint J (Ici (B n)) := disjoint_left.2 fun _ ht hB => ht.2.not_ge hB
    rw [← setIntegral_union hdisj measurableSet_Ici (hint.div_const _).integrableOn
      (hint.div_const _).integrableOn, show J ∪ Ici (B n) = Ici A₀ from Ico_union_Ici_eq_Ici hAB, hcut]
  have hintWt : IntegrableOn (spectralWeightSrc C.src (c n)) (W n) m.ν := by
    simpa only [one_mul] using hintW m (fun _ => 1) continuous_const
  have hmeasW : MeasurableSet (W n) := measurableSet_Ioi.inter
    ((continuous_abs.comp ((continuous_uAiry (c n)).sub continuous_const)).measurable measurableSet_Iic)
  have hwtW := source_spectral_closed_window C hcp hca m.ν hintWt
  have hmono : (∫ t in J, spectralWeightSrc C.src (c n) t ∂m.ν) ≤
      ∫ t in W n, spectralWeightSrc C.src (c n) t ∂m.ν := by
    refine setIntegral_mono_set hintWt ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem hmeasW] with t ht
    exact (spectralWeightSrc_pos hcp hca ht.1).le
  calc (∫ t in Ici (B n), g n t / (2 * Real.pi) ∂m.ν)
      ≤ ∫ t in J, -(g n t / (2 * Real.pi)) ∂m.ν := by rw [integral_neg]; linarith only [hsplit, htotal]
    _ ≤ ∫ t in J, hcoef * spectralWeightSrc C.src (c n) t ∂m.ν :=
      setIntegral_mono_on (hint.div_const _).neg.integrableOn ((hintWt.mono_set hsub).const_mul _)
        measurableSet_Ico hpt
    _ ≤ hcoef * w := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hmono.trans (hwtW.symm.trans_le hMass.le)) hcoef_nn
    _ = L * w * η n / (c n) ^ ((1 : ℝ) / 3) := by dsimp only [hcoef]; ring

/-- The one-level `dsl:hb-mass` first-moment bound for an arbitrary near-optimal
sequence of `CommonSource` crossing measures. The window may use the full Airy
isolating radius. The positive displacement is measured from the attained gap. -/
theorem src_one_level_near_opt_first_moment (C : CommonSource) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hηo : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hsep : r < |airyZero 1 - airyZero 2|) {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure C.src (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0) :
    ∃ C_r > (0 : ℝ), ∀ᶠ n in atTop,
      let W := {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - airyZero 1| ≤ r}
      let f := fun t => max (t - C.src.T_V (c n)) 0 * spectralWeightSrc C.src (c n) t
      IntegrableOn f W (ν n) ∧ ∫ t in W, f t ∂(ν n) ≤ C_r * η n := by
  classical
  let B n := C.src.T_V (c n)
  have he : ∀ᶠ n in atTop, ∃ g, IsSourceWeakExtremal C.src (c n) g ∧ g (B n) = 0 := by
    filter_upwards [hc.eventually_ge_atTop (12 * C.a₀)] with n hn
    obtain ⟨⟨g, hg⟩, ⟨m, hm⟩, h⟩ := source_weakExtremal_primal C hn
    have ⟨hatom, hae⟩ := h m hm
    refine ⟨g, hg, ?_⟩
    by_contra hne
    have hnull := ae_iff.mp ((hae hg).mono fun t ht => ht.2)
    exact hatom.ne' (measure_mono_null (fun t ht => (mem_singleton_iff.mp ht).symm ▸ hne) hnull)
  let g n := if h : ∃ g, IsSourceWeakExtremal C.src (c n) g ∧ g (B n) = 0 then h.choose else fun _ => 0
  have hg : ∀ᶠ n in atTop, IsSourceWeakExtremal C.src (c n) (g n) ∧ g n (B n) = 0 := by
    filter_upwards [he] with n hn
    simpa only [g, dite_eq_left hn] using hn.choose_spec
  let a := (airyZero 2 + (airyZero 1 - r)) / 2
  let b := airyZero 1 + r + 1
  have h12 : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hsep' : r < airyZero 1 - airyZero 2 := by rwa [abs_of_pos (sub_pos.mpr h12)] at hsep
  have ha : airyNode 1 < a := by change airyZero 2 < _; dsimp only [a]; linarith only [hsep']
  have hax : a < airyNode 0 := by change a < airyZero 1; dsimp only [a]; linarith only [hr, hsep']
  have hbx : airyNode 0 < b := by change airyZero 1 < b; dsimp only [b]; linarith only [hr]
  let H := HermiteBiehlerData.airy
  let CD := airyHbClusterData 1 le_rfl ha hax hbx
  let wt n := spectralWeightSrc C.src (c n)
  let F n := psiTildeSrc C.src (c n) (g n)
  have hs : ∀ᶠ n in atTop, ∀ t ≥ B n, 0 ≤ g n t := hg.mono fun _ h => h.1.2.2.2
  have hz := hg.mono fun _ h => h.2
  have hp := hg.mono fun _ h => h.1
  have hcharge := (hc.eventually_gt_atTop 0).and (hc.eventually_ge_atTop (12 * C.a₀))
  have hw : ∀ᶠ n in atTop, ∀ t > 0, 0 < wt n t :=
    hcharge.mono fun _ h _ ht => spectralWeightSrc_pos h.1 h.2 ht
  have hrepr : ∀ᶠ n in atTop, ∀ t > 0, |chartUT (c n) t| ≤ virasoroAC (c n) ^ 2 →
      virasoroDeltaChart (c n) (chartUT (c n) t) = t →
      g n t / (2 * Real.pi) = jacRatio (c n) t * wt n t * (F n (chartUT (c n) t : ℂ)).re := by
    filter_upwards [hcharge, hp] with n hn hg t ht hu hΔ
    exact source_gs_div_two_pi C hn.1 hn.2 ht hg hu hΔ
  have hbl (R : ℝ) (_ : 0 < R) :
      (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball (0 : ℂ) (R + 2))) ∧
      TendstoUniformlyOn F airyProfile atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (F n)) (deriv airyProfile) atTop (closedBall (0 : ℂ) R) := by
    let m := Nat.ceil (R + 2)
    have hR : R + 2 ≤ (m : ℝ) + 1 := (Nat.le_ceil (R + 2)).trans (le_add_of_nonneg_right zero_le_one)
    have hsub : closedBall (0 : ℂ) R ⊆ closedBall 0 ((m : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith only [hR])
    obtain ⟨ha, h0, h1, _⟩ := (src_weakExtremal_blnorm C hc hp).2 m
    exact ⟨ha.mono (fun _ h => h.differentiableOn.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hR))), h0.mono hsub, h1.mono hsub⟩
  obtain ⟨D, hD, hpair⟩ := source_extremal_pairing C hc hη hηo hr hsep hν hp hz
  have hW := source_window_integrable C hc hr
  have hpairs : ∃ D > (0 : ℝ), ∀ᶠ n in atTop, ∀ μ, μ = ν n →
      IntegrableOn (g n) (Ici (B n)) μ ∧
      (∫ t in Ici (B n), g n t / (2 * Real.pi) ∂μ) ≤ D * η n / (c n) ^ ((1 : ℝ) / 3) ∧
      IntegrableOn (fun t => max (t - B n) 0 * wt n t)
        {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - airyZero 1| ≤ r} μ := by
    refine ⟨D, hD, ?_⟩
    filter_upwards [hpair, hW, hν] with n hn hW hν μ hμ
    obtain ⟨m, hm, _⟩ := hν
    refine ⟨hμ ▸ hn.1, hμ ▸ hn.2, ?_⟩
    rw [hμ, hm]
    exact hW m _ ((continuous_id.sub continuous_const).max continuous_const)
  obtain ⟨D, hD, hres⟩ := hb_mass_first_moment_of_pairing H CD hc (src_uAiry_T_V_tendsto C hc) hη hr
    (by change a < airyZero 1 - r; dsimp only [a]; linarith only [hsep'])
    (by change airyZero 1 + r < b; dsimp only [b]; linarith only)
    (fun k hk => False.elim (hk (by fin_cases k; rfl))) (fun n μ => μ = ν n) g wt F hs hz hw hrepr hbl hpairs
  exact ⟨D, hD, hres.mono fun n h => h (ν n) rfl⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_one_level_near_opt_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_one_level_near_opt_first_moment

end FormalResearch.ModularBootstrap.Mixtures
