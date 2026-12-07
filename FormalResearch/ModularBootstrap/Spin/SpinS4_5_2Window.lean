module

public import FormalResearch.ModularBootstrap.Spin.SpinS4_5_2Diameter
public import FormalResearch.ModularBootstrap.Spin.SpinS4_5_1_Helpers

/-!
# Section 5.2, the good-circle window (`s4:5.2`, `spinning_s4.tex`, Proposition 5.2)

The last sentence of Proposition 5.2 and the last paragraph of its proof: for a real window
`[-R', R'']` inside `U_n` (the inverse image of the full real Langer diameter `|u| ≤ (cA n^{1/3})²`
of `s4:5.1`, `cA = b_V`), with `R'` beyond the bounded Airy-coordinate threshold of the gap edge
`x_{1,n}` and `R'' ≥ 1`, the window integral of `Re P̃` is at most the `U_n` bound of
`SpinS4_5_2Diameter` plus an exponentially small deep-lobe tail.  The part `u < -R'` is the band
`b > x_{1,n}` where `Q_n ≥ 0` and is discarded; the part `u > R''` is bounded in `L¹` by the
envelope of `s4:5.1`.

* `spinS4_5_2_bandThreshold`: `R' ≥ K ξ_* C₀` puts `u = -R'` in the band `b ≥ x₁`.
* `SpinS4_5_2Window`, `spinS4_5_2_window`: the statement and its proof.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Spin

open Real Complex MeasureTheory Filter Topology Set Metric
open scoped Real ENNReal Interval
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.Special

private lemma spinPtilde_analytic_on_chart {c : ℝ} (hc40 : 40 ≤ c) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass ((c - 1) / 12) Φ) :
    AnalyticOnNhd ℂ (spinPtilde c Φ) (ball (0 : ℂ) (2 * virasoroBV ^ 2 * (c - 1) ^ (2 / 3 : ℝ))) := by
  set n : ℝ := c - 1
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hac_eq : 2 * virasoroBV ^ 2 * n ^ (2 / 3 : ℝ) = virasoroAC n ^ 2 := by
    rw [virasoroAC_sq n hn_pos.le]
  have hdom : ball (0 : ℂ) (2 * virasoroBV ^ 2 * n ^ (2 / 3 : ℝ)) ⊆
      ball (0 : ℂ) (virasoroRUInf * n ^ (2 / 3 : ℝ)) := by
    rw [hac_eq]; exact ball_subset_ball (virasoroAC_sq_lt_domain hn_pos).le
  have hb_an : AnalyticOnNhd ℂ (virasoroBChart n) (ball (0 : ℂ) (virasoroRUInf * n ^ (2 / 3 : ℝ))) :=
    virasoroBChart_analyticOnNhd hn_pos
  have hg_an : AnalyticOnNhd ℂ (spinGcal (n / 12) Φ) {w : ℂ | |w.im| < 1 / 2} :=
    (spinGcal_differentiableOn_strip hc40 hΦ).analyticOnNhd
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  intro u hu
  have hu_ac : u ∈ closedBall (0 : ℂ) (virasoroAC n ^ 2) := by
    rw [mem_closedBall_zero_iff]; exact (hac_eq ▸ mem_ball_zero_iff.mp hu).le
  have hu_dom : u ∈ ball (0 : ℂ) (virasoroRUInf * n ^ (2 / 3 : ℝ)) := hdom hu
  have hb_im : |(virasoroBChart n u).im| < 1 / 2 := by
    have hmin := virasoro_deltaChart_b_min hn_pos hu_ac
    have him : |(virasoroBChart n u).im| ≤ ‖virasoroBChart n u - (xiStar : ℂ)‖ := by
      have heq : (virasoroBChart n u).im = (virasoroBChart n u - (xiStar : ℂ)).im := by simp
      rw [heq]; exact Complex.abs_im_le_norm _
    have h05 : ‖virasoroBChart n u - (xiStar : ℂ)‖ ≤ 0.05 :=
      hmin.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h1 : AnalyticAt ℂ (fun z => ((n / 12 : ℝ) : ℂ) *
      Complex.exp (((n * (2 * π / 3) : ℝ) : ℂ) * virasoroBChart n z)) u :=
    analyticAt_const.mul ((analyticAt_const.mul (hb_an u hu_dom)).cexp)
  have h2 : AnalyticAt ℂ (fun z => -deriv (virasoroBChart n) z) u := (hb_an.deriv u hu_dom).neg
  have h3 : AnalyticAt ℂ (fun z => spinGcal (n / 12) Φ (virasoroBChart n z)) u :=
    (hg_an _ hb_im).comp_of_eq (hb_an u hu_dom) rfl
  exact ((h1.mul h2).mul h3).mul analyticAt_const |>.congr (Eventually.of_forall fun z => by
    unfold spinPtilde
    change _ * (spinCalNorm c Φ : ℂ)⁻¹ = _ / (spinCalNorm c Φ : ℂ)
    rw [← div_eq_mul_inv]; congr 1; simp [n])

private lemma rpow_neg_third_log_le_half {C₂ n : ℝ} (hC₂ : 0 ≤ C₂)
    (hn1 : 1 ≤ n) (hn_bd : (12 * C₂) ^ 6 ≤ n) :
    C₂ * n ^ (-(1 / 3 : ℝ)) * Real.log n ≤ 1 / 2 := by
  have hn_pos : 0 < n := by linarith
  have hn16_pos : 0 < n ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hlog : Real.log n ≤ 6 * n ^ (1 / 6 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hn16_pos
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have h16_ge : 12 * C₂ ≤ n ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_bd (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hcomb : n ^ (-(1 / 3 : ℝ)) * n ^ (1 / 6 : ℝ) = (n ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  have h_le : C₂ * n ^ (-(1 / 3 : ℝ)) * Real.log n ≤ (6 * C₂) / n ^ (1 / 6 : ℝ) := by
    calc C₂ * n ^ (-(1 / 3 : ℝ)) * Real.log n
        ≤ C₂ * n ^ (-(1 / 3 : ℝ)) * (6 * n ^ (1 / 6 : ℝ)) := by gcongr
      _ = 6 * C₂ * (n ^ (-(1 / 3 : ℝ)) * n ^ (1 / 6 : ℝ)) := by ring
      _ = (6 * C₂) / n ^ (1 / 6 : ℝ) := by rw [hcomb, ← div_eq_mul_inv]
  have h_div : (6 * C₂) / n ^ (1 / 6 : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn16_pos]; linarith
  exact h_le.trans h_div

/-- `|Re u_∞(ξ)| ≤ K |ξ - ξ̄|` on the real chart interval (`u_∞` is analytic with `u_∞(ξ̄) = 0`). -/
lemma virasoroUChart_one_lipschitz :
    ∃ K : ℝ, 0 < K ∧ ∀ ξ ∈ Icc (xiBar - virasoroChartR0) (xiBar + virasoroChartR0),
      |virasoroUChart 1 ξ| ≤ K * |ξ - xiBar| := by
  have hR0lt : virasoroChartR0 < virasoroRXiInf :=
    chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos)
  have hsub : closedBall (xiBar : ℂ) virasoroChartR0 ⊆ ball (xiBar : ℂ) virasoroRXiInf :=
    closedBall_subset_ball hR0lt
  have hdcont : ContinuousOn (deriv virasoroUInf) (closedBall (xiBar : ℂ) virasoroChartR0) :=
    (virasoroUInf_an.deriv.continuousOn).mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall (xiBar : ℂ) virasoroChartR0).exists_bound_of_continuousOn
    hdcont
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun ξ hξ => ?_⟩
  have hξc : (ξ : ℂ) ∈ closedBall (xiBar : ℂ) virasoroChartR0 := by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hx0 : (xiBar : ℂ) ∈ closedBall (xiBar : ℂ) virasoroChartR0 :=
    mem_closedBall_self virasoroChartR0_pos.le
  have hdiff : ∀ z ∈ closedBall (xiBar : ℂ) virasoroChartR0, DifferentiableAt ℂ virasoroUInf z :=
    fun z hz => (virasoroUInf_an z (hsub hz)).differentiableAt
  have hmv := (convex_closedBall (xiBar : ℂ) virasoroChartR0).norm_image_sub_le_of_norm_deriv_le
    hdiff hM hx0 hξc
  rw [virasoroUInf_xiBar, sub_zero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hmv
  unfold virasoroUChart
  rw [Real.one_rpow, one_mul]
  calc |(virasoroUInf (ξ : ℂ)).re| ≤ ‖virasoroUInf (ξ : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ M * |ξ - xiBar| := hmv
    _ ≤ max M 1 * |ξ - xiBar| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)

private lemma eps_scale_le {C₀ s₀ n : ℝ} (hC₀ : 0 < C₀) (hs₀ : 0 < s₀)
    (hn : (C₀ / s₀) ^ (3 / 2 : ℝ) ≤ n) : C₀ * n ^ (-(2 / 3 : ℝ)) ≤ s₀ := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hn
  have h2 : C₀ / s₀ ≤ n ^ (2 / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpow
    exact hpow
  calc C₀ * n ^ (-(2 / 3 : ℝ)) = s₀ * ((C₀ / s₀) * n ^ (-(2 / 3 : ℝ))) := by
        field_simp [hs₀.ne']
    _ ≤ s₀ * (n ^ (2 / 3 : ℝ) * n ^ (-(2 / 3 : ℝ))) := by gcongr
    _ = s₀ := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Band threshold.**  There are `R_thr, c₁` (depending on `C₀` only) such that for every
`R' ≥ R_thr` inside the chart, the point `u = -R'` lies in the band `b(u) ≥ x₁`, for every `x₁`
within `C₀ n^{-2/3}` of `ξ_*`.  (`R_thr = K ξ_* C₀`, `K` a Lipschitz constant of `ũ` at `ξ̄`.) -/
theorem spinS4_5_2_bandThreshold {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (R_thr c₁ : ℝ), 0 ≤ R_thr ∧ 40 ≤ c₁ ∧
      ∀ {c x₁ R' : ℝ}, c₁ ≤ c →
        |x₁ - xiStar| ≤ C₀ * (c - 1) ^ (-(2 / 3 : ℝ)) → R_thr ≤ R' →
        R' ≤ virasoroAC (c - 1) ^ 2 →
        x₁ ≤ (virasoroBChart (c - 1) ((-R' : ℝ) : ℂ)).re := by
  obtain ⟨K, hK, hKb⟩ := virasoroUChart_one_lipschitz
  have hxs := xiStar_pos
  have hR0 := virasoroChartR0_pos
  set s₀ : ℝ := min xiStar (virasoroChartR0 / xiStar) with hs₀
  have hs₀_pos : 0 < s₀ := lt_min hxs (by positivity)
  refine ⟨K * xiStar * C₀, max 40 (1 + (C₀ / s₀) ^ (3 / 2 : ℝ)), by positivity,
    le_max_left _ _, ?_⟩
  intro c x₁ R' hc hx₁ hR' hRac
  set n : ℝ := c - 1 with hn_def
  have hc40 : 40 ≤ c := (le_max_left _ _).trans hc
  have hn : 0 < n := by rw [hn_def]; linarith
  have hnbd : (C₀ / s₀) ^ (3 / 2 : ℝ) ≤ n := by
    have := (le_max_right _ _).trans hc; rw [hn_def]; linarith
  set s : ℝ := C₀ * n ^ (-(2 / 3 : ℝ)) with hs_def
  have hs_pos : 0 < s := by rw [hs_def]; positivity
  have hs_le : s ≤ s₀ := eps_scale_le hC₀ hs₀_pos hnbd
  have hs_xs : s ≤ xiStar := hs_le.trans (min_le_left _ _)
  have hs_R0 : s * xiStar ≤ virasoroChartR0 := by
    have h1 : s ≤ virasoroChartR0 / xiStar := hs_le.trans (min_le_right _ _)
    calc s * xiStar ≤ virasoroChartR0 / xiStar * xiStar :=
          mul_le_mul_of_nonneg_right h1 hxs.le
      _ = virasoroChartR0 := by field_simp
  set ξs : ℝ := (xiStar + s) ^ 2 / 3 with hξs
  have hξs_sub : ξs - xiBar = (2 * xiStar * s + s ^ 2) / 3 := by
    rw [hξs]; unfold xiBar; ring
  have hξs_ge : xiBar ≤ ξs := by
    have : 0 ≤ (2 * xiStar * s + s ^ 2) / 3 := by positivity
    linarith
  have hξs_le : ξs - xiBar ≤ xiStar * s := by
    rw [hξs_sub]; nlinarith only [hs_xs, hs_pos, hxs]
  have hξs_mem : ξs ∈ Icc (xiBar - virasoroChartR0) (xiBar + virasoroChartR0) :=
    ⟨by linarith, by nlinarith only [hξs_le, hs_R0]⟩
  have hU1 := hKb ξs hξs_mem
  rw [abs_of_nonneg (by linarith : 0 ≤ ξs - xiBar)] at hU1
  have hU1' : -(K * (xiStar * s)) ≤ virasoroUChart 1 ξs := by
    have := (abs_le.mp hU1).1
    nlinarith only [this, hξs_le, hK]
  have hUn : -(K * xiStar * C₀) ≤ virasoroUChart n ξs := by
    rw [virasoroUChart_scale_eq' hn]
    have h2 : n ^ (2 / 3 : ℝ) * (-(K * (xiStar * s))) = -(K * xiStar * C₀) := by
      rw [hs_def]
      have : n ^ (2 / 3 : ℝ) * n ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
      linear_combination (-(K * xiStar * C₀)) * this
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hU1' (Real.rpow_nonneg hn.le _)
  have hR'_nn : 0 ≤ R' := by
    have : 0 ≤ K * xiStar * C₀ := by positivity
    linarith
  have hR'abs : |-R'| ≤ virasoroAC n ^ 2 := by rw [abs_neg, abs_of_nonneg hR'_nn]; exact hRac
  have hξ'mem := virasoroDeltaChart_div_mem hn hR'abs
  have hU' := virasoroUChart_deltaChart hn hR'abs
  have hle : ξs ≤ virasoroDeltaChart n (-R') / n := by
    by_contra hcon
    rw [not_le] at hcon
    have := virasoroUChart_strictAnti hn hξ'mem hξs_mem hcon
    rw [hU'] at this
    linarith
  have hb := (virasoroBChart_ofReal_eq_sqrt hn hR'abs).2.1
  rw [hb]
  have h3 : 3 * virasoroDeltaChart n (-R') / n = 3 * (virasoroDeltaChart n (-R') / n) := by ring
  rw [h3]
  have hsq : Real.sqrt (3 * ξs) = xiStar + s := by
    rw [hξs, show 3 * ((xiStar + s) ^ 2 / 3) = (xiStar + s) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have h4 : xiStar + s ≤ Real.sqrt (3 * (virasoroDeltaChart n (-R') / n)) := by
    rw [← hsq]; exact Real.sqrt_le_sqrt (by linarith)
  have h5 : x₁ ≤ xiStar + s := by
    have := (abs_le.mp hx₁).2
    linarith
  exact h5.trans h4


/-- **`s4:5.2` (Proposition 5.2), good-circle window.**  `U_n` is the inverse image of the full real
Langer diameter of `s4:5.1`, `|u| ≤ (cA n^{1/3})² = b_V² n^{2/3}`.  For a real window `[-R', R'']`
inside `U_n` with `R'` beyond the bounded Airy-coordinate threshold `R_thr` of the gap edge
(`R_thr = K ξ_* C₀`) and `R'' ≥ 1`, the window integral of `Re P̃` is at most the `U_n` bound
`n^{-2/3} log n` plus the deep-lobe tail `e^{-5R''/6}`. -/
def SpinS4_5_2Window : Prop :=
  ∀ {C₀ κ : ℝ}, 0 < C₀ → 0 < κ →
    ∃ (C c₀ R_thr : ℝ), 0 < C ∧ 40 ≤ c₀ ∧ 0 ≤ R_thr ∧
      ∀ {c x₁ : ℝ}, c₀ ≤ c →
        let n := c - 1
        |x₁ - xiStar| ≤ C₀ * n ^ (-(2 / 3 : ℝ)) →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinSlackHyp c x₁ Φ → κ ≤ spinCalNorm c Φ →
          ∀ {R' R'' : ℝ}, R_thr ≤ R' → R' ≤ virasoroBV ^ 2 * n ^ (2 / 3 : ℝ) →
            1 ≤ R'' → R'' ≤ virasoroBV ^ 2 * n ^ (2 / 3 : ℝ) →
            ∫ u in Icc (-R') R'', (spinPtilde c Φ (u : ℂ)).re ≤
              C * (n ^ (-(2 / 3 : ℝ)) * Real.log n + Real.exp (-(5 / 6 : ℝ) * R''))

/-- **`s4:5.2` (`spinning_s4.tex`, Proposition 5.2), the good-circle window sentence.** -/
theorem spinS4_5_2_window : SpinS4_5_2Window := by
  intro C₀ κ hC₀ hκ
  have hBV := virasoroBV_pos
  have hL : 0 < virasoroBV ^ 2 := by positivity
  have hAC1 : virasoroAC 1 ^ 2 = 2 * virasoroBV ^ 2 := by
    rw [virasoroAC_sq 1 zero_le_one, Real.one_rpow, mul_one]
  obtain ⟨C_κ, c₀d, hC, hc₀d, hd⟩ :=
    spinS4_5_2_diameter hC₀ hκ hL (by rw [hAC1]; linarith)
  obtain ⟨R_thr, c₁, hRthr, hc₁, hthr⟩ := spinS4_5_2_bandThreshold hC₀
  obtain ⟨C_strip, hCstrip, hStrip_bd⟩ := spinGcalCl_closed_strip_bound
  obtain ⟨C_slit, hCslit, hSlit_bd⟩ := spinGcal_slit_L1_bound
  have hC51 : 0 < spinPtildeCκ C_strip C_slit κ := spinPtildeCκ_pos hκ
  have hC2 : 0 < spinPtildeC2 := spinPtildeC2_pos
  set C51 : ℝ := spinPtildeCκ C_strip C_slit κ with hC51def
  set C₂ : ℝ := spinPtildeC2 with hC₂def
  refine ⟨max C_κ ((6 / 5) * C51),
    max (max 49 c₀d) (max c₁ ((12 * C₂) ^ 6 + 1)),
    R_thr, lt_max_of_lt_left hC, (by norm_num : (40 : ℝ) ≤ 49).trans
      ((le_max_left _ _).trans (le_max_left _ _)), hRthr, ?_⟩
  intro c x₁ hc n hx₁ Φ hS hB R' R'' hR' hR'T h1 hR''T
  have hc49 : 49 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc40 : 40 ≤ c := by linarith
  have hcd : c₀d ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc1 : c₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hn_12C₂ : (12 * C₂) ^ 6 ≤ n := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
    dsimp only [n]; linarith
  have hn : 0 < n := by dsimp only [n]; linarith
  have hn1 : 1 ≤ n := by dsimp only [n]; linarith
  have hn23 : 0 < n ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  set T : ℝ := virasoroBV ^ 2 * n ^ (2 / 3 : ℝ) with hTdef
  have hT_pos : 0 < T := by positivity
  have hACn : virasoroAC n ^ 2 = 2 * T := by
    rw [virasoroAC_sq n hn.le, hTdef]; ring
  have hT_lt : T < virasoroAC n ^ 2 := by rw [hACn]; linarith
  have hB_pos : 0 < spinCalNorm c Φ := hκ.trans_le hB
  -- the `U_n` bound
  obtain ⟨_, hdb⟩ := hd hcd hx₁ hS hB
  have hdb' : ∫ u in Icc (-T) T, (spinPtilde c Φ (u : ℂ)).re ≤
      C_κ * n ^ (-(2 / 3 : ℝ)) * Real.log n := hdb
  -- analyticity and continuity on the real diameter
  have han : AnalyticOnNhd ℂ (spinPtilde c Φ) (ball (0 : ℂ) (2 * virasoroBV ^ 2 * n ^ (2 / 3 : ℝ))) :=
    spinPtilde_analytic_on_chart hc40 hS.2.1
  have hmemball : ∀ u : ℝ, |u| ≤ T → (u : ℂ) ∈ ball (0 : ℂ) (2 * virasoroBV ^ 2 * n ^ (2 / 3 : ℝ)) :=
    fun u hu => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have : 2 * virasoroBV ^ 2 * n ^ (2 / 3 : ℝ) = 2 * T := by rw [hTdef]; ring
      rw [this]; linarith
  have hP_cont : ContinuousOn (fun u : ℝ => spinPtilde c Φ (u : ℂ)) (Icc (-T) T) :=
    han.continuousOn.comp continuous_ofReal.continuousOn fun u hu =>
      hmemball u (abs_le.mpr hu)
  have hf_cont : ContinuousOn (fun u : ℝ => (spinPtilde c Φ (u : ℂ)).re) (Icc (-T) T) :=
    Complex.continuous_re.comp_continuousOn hP_cont
  have hf_int : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun u : ℝ => (spinPtilde c Φ (u : ℂ)).re) volume a b :=
    fun a b ha hab hb => (hf_cont.mono (by
      rw [Set.uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hR'_nn : 0 ≤ R' := hRthr.trans hR'
  have hR'_ac : R' ≤ virasoroAC n ^ 2 := hR'T.trans hT_lt.le
  have hR''_pos : 0 < R'' := by linarith
  have hT_le_ac : T ≤ virasoroAC n ^ 2 := hT_lt.le
  have hI_Icc : ∀ a b : ℝ, a ≤ b → ∫ u in Icc a b, (spinPtilde c Φ (u : ℂ)).re =
      ∫ u in a..b, (spinPtilde c Φ (u : ℂ)).re := fun a b hab => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  -- split `[-T, T] = [-T, -R'] ∪ [-R', R''] ∪ [R'', T]`
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-T) (-R') le_rfl (by linarith) (by linarith))
    (hf_int (-R') R'' (by linarith) (by linarith) hR''T)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_int (-T) R'' le_rfl (by linarith) hR''T)
    (hf_int R'' T (by linarith) hR''T le_rfl)
  -- band part is nonnegative
  have hband : 0 ≤ ∫ u in (-T)..(-R'), (spinPtilde c Φ (u : ℂ)).re := by
    have hx₁le := hthr hc1 hx₁ hR' hR'_ac
    set x₁' : ℝ := (virasoroBChart n ((-R' : ℝ) : ℂ)).re with hx₁'
    have hx₁'_nn : 0 ≤ x₁' := hS.1.trans hx₁le
    have hgap' : ∀ ξ d : ℝ, x₁' ^ 2 ≤ ξ ^ 2 + d ^ 2 →
        0 ≤ spinG ((c - 1) / 12) Φ (ξ + d) (ξ - d) := fun ξ d h =>
      hS.2.2.2.2 ξ d ((pow_le_pow_left₀ hS.1 hx₁le 2).trans h)
    refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
    refine spinPtilde_re_nonneg_of_le hc40 hx₁'_nn hS.2.1 hgap' hB_pos.le
      (by rw [abs_neg, abs_of_nonneg hR'_nn]; exact hR'_ac) rfl ?_ hu.2
    exact abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- deep-lobe tail
  have hcA_sq : (virasoroBV * n ^ (1 / 3 : ℝ)) ^ 2 = T := by
    rw [hTdef, mul_pow, ← Real.rpow_natCast (n ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn.le]
    norm_num
  have hc49' : 49 ≤ c := hc49
  have hn_pos := hn
  have hς : C₂ * n ^ (-(1 / 3 : ℝ)) * Real.log n ≤ 1 / 2 :=
    rpow_neg_third_log_le_half hC2.le hn1 hn_12C₂
  have henv : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ (virasoroBV * n ^ (1 / 3 : ℝ)) ^ 2 →
      0 < (u ^ (1 / 2 : ℂ)).re →
      ‖spinPtilde c Φ u‖ ≤ C51 * spinAiryEnv u *
        Real.exp (C₂ * n ^ (-(1 / 3 : ℝ)) * Real.log n * (u ^ (1 / 2 : ℂ)).re) /
          (Real.sqrt ‖u‖ * (u ^ (1 / 2 : ℂ)).re) := by
    intro u hu_ne hu_le hu_re
    have hac_le : (virasoroBV * n ^ (1 / 3 : ℝ)) ^ 2 ≤ virasoroAC n ^ 2 := by
      rw [hcA_sq]; exact hT_le_ac
    have hu_ac : u ∈ closedBall (0 : ℂ) (virasoroAC n ^ 2) :=
      mem_closedBall_zero_iff.mpr (hu_le.trans hac_le)
    have hcut : ¬ (u.im = 0 ∧ u.re ≤ 0) := fun ⟨him0, hre0⟩ => by
      have hre : (u ^ (1 / 2 : ℂ)).re = 0 := by
        rw [Complex.cpow_def_of_ne_zero hu_ne]
        have harg : u.arg = π := Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hre0 (fun h0 =>
          hu_ne (Complex.ext h0 him0)), him0⟩
        rw [Complex.exp_re]
        have him' : (Complex.log u * (1 / 2 : ℂ)).im = π / 2 := by
          simp [Complex.log_im, harg]; ring
        rw [him', Real.cos_pi_div_two, mul_zero]
      linarith
    have hB_lo' : κ * spinM2 (n / 12) Φ ≤ spinCalNorm c Φ := by rwa [hS.2.2.1, mul_one]
    exact spinPtilde_pj_bound hCstrip hStrip_bd hCslit hSlit_bd hκ hc49 hS.2.1 hB_lo' hu_ac hu_ne
      hcut
  have htail := spinPtilde_tail_le_of_env (c := c) (C_κ := C51) (C₂ := C₂)
    (r_d := 2 * virasoroBV ^ 2) (cA := virasoroBV) (A := R'') (B := T) hc40 hC51
    (by positivity) hBV h1 hR''T
    (by rw [hTdef]; nlinarith only [mul_pos hL hn23]) hcA_sq.ge hς han henv
  have hnorm_cont : ContinuousOn (fun u : ℝ => ‖spinPtilde c Φ (u : ℂ)‖) (Icc (-T) T) :=
    continuous_norm.comp_continuousOn hP_cont
  have hnorm_int : IntervalIntegrable (fun u : ℝ => ‖spinPtilde c Φ (u : ℂ)‖) volume R'' T :=
    (hnorm_cont.mono (by
      rw [Set.uIcc_of_le hR''T]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have habs_int : IntervalIntegrable (fun u : ℝ => |(spinPtilde c Φ (u : ℂ)).re|) volume R'' T :=
    ((hf_int R'' T (by linarith) hR''T le_rfl).norm)
  have htail_abs : |∫ u in R''..T, (spinPtilde c Φ (u : ℂ)).re| ≤
      (6 / 5 : ℝ) * C51 * Real.exp (-(5 / 6 : ℝ) * R'') := by
    refine (intervalIntegral.abs_integral_le_integral_abs hR''T).trans ?_
    refine (intervalIntegral.integral_mono_on hR''T habs_int hnorm_int fun u _ =>
      Complex.abs_re_le_norm _).trans htail
  -- assemble
  have hwin : ∫ u in Icc (-R') R'', (spinPtilde c Φ (u : ℂ)).re =
      ∫ u in (-R')..R'', (spinPtilde c Φ (u : ℂ)).re := hI_Icc _ _ (by linarith)
  have hU : ∫ u in Icc (-T) T, (spinPtilde c Φ (u : ℂ)).re =
      ∫ u in (-T)..T, (spinPtilde c Φ (u : ℂ)).re := hI_Icc _ _ (by linarith)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hnl_nn : 0 ≤ n ^ (-(2 / 3 : ℝ)) * Real.log n :=
    mul_nonneg (Real.rpow_nonneg hn.le _) hlog_nn
  have hexp_nn : 0 ≤ Real.exp (-(5 / 6 : ℝ) * R'') := (Real.exp_pos _).le
  have hCκ_le : C_κ * n ^ (-(2 / 3 : ℝ)) * Real.log n ≤
      max C_κ ((6 / 5) * C51) * (n ^ (-(2 / 3 : ℝ)) * Real.log n) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnl_nn
  have hC51_le : (6 / 5 : ℝ) * C51 * Real.exp (-(5 / 6 : ℝ) * R'') ≤
      max C_κ ((6 / 5) * C51) * Real.exp (-(5 / 6 : ℝ) * R'') :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_nn
  have hab := (abs_le.mp htail_abs).2
  have hab' := (abs_le.mp htail_abs).1
  rw [hwin]
  rw [mul_add]
  linarith only [hsplit1, hsplit2, hband, hdb', hU, hab', hCκ_le, hC51_le]

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinS4_5_2_bandThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinS4_5_2_bandThreshold

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinS4_5_2_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinS4_5_2_window

end FormalResearch.ModularBootstrap.Spin
