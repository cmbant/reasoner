module

public import FormalResearch.ModularBootstrap.GeneralWeight.GwKedgeSaddle

/-!
# Coarse CFU and Matched Outer Kernel for General Weight (`cts:Kedge-signed`, `cts:Kedge-outer`, `cts:theta-cfu-match`, Steps A6.2–A6.3)

Combines the general-weight half-cubic approximation (`GwHalfCubic.gwHalfCubic_fsOpCh_approx`),
the saddle equivalence (`GwKedgeSaddle.gw_kedge_saddle`), Airy asymptotics (`CtAiryHplus.calD_im_real`,
`CtAiryHplus.calD_bound`), exact outer-phase matching (`OuterPhaseChart.gwUhat_phase_match`), and
the fixed-`δ_0` stationary-phase estimate (`KedgeOuter.generalWeight_kedge_outer_of_delta`) to prove:

* **Step A6.2 (`generalWeight_kedge_coarse_cfu`, `generalWeight_kedge_coarse_cfu_phi`)**:
  on a macroscopic band `|ut| ≤ c_band * c^{2/3}` (`0 < c_band ≤ 4 (gwC1)^2`),
  `gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2)) (√(3 * virasoroDeltaChart c ut / c)) = fsK (gwUhat ... c ut) + O(c ^ (-2/3))`
  (in particular `O(c ^ (-1/2))`, and `= fsK x + O(c ^ (-1/2))` at `ut = (gwPhi ... c x).re`).
* **Step A6.3 (`generalWeight_kedge_matched_window`, `generalWeight_kedge_outer_matched`)**:
  for every `c_lo > 0`, on the matched window `[√(3 * virasoroDeltaChart c (-(c_lo * c^{1/2})) / c), ξ_* + δ_0]`
  and hence on the entire outer ray `x' ≥ √(3 * virasoroDeltaChart c (-(c_lo * c^{1/2})) / c)`,
  `gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2)) x' = lowerSc (GoutWA prob.w (nullAmp prob)) c x' + O(c ^ (-1/2))`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned
open FormalResearch.SignUncertainty.FineOrderSigned.HalfCubicInternal

noncomputable section

/-! ### 1. Coordinate match `virXPrime (2^{2/3} c^{-2/3} ut) = √(3 Δ_c(ut) / c)` -/

private lemma virXPrime_of_ut :
    ∃ r_x : ℝ, 0 < r_x ∧
      ∀ {c ut : ℝ}, 2 ≤ c → |((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ut)| < r_x →
        let a : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ut
        xiStar / 2 ≤ (virXPrime (a : ℂ)).re ∧
        (virXPrime (a : ℂ)).im = 0 ∧
        (virXPrime (a : ℂ)).re = √(3 * virasoroDeltaChart c ut / c) := by
  have hev_re : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), xiStar / 2 ≤ (virXPrime a).re := by
    have hc := Complex.continuous_re.continuousAt.comp contDiffAt_virXPrime.continuousAt
    have h0 : xiStar / 2 < (virXPrime 0).re := by
      rw [virXPrime_zero, Complex.ofReal_re]; linarith [xiStar_pos]
    exact (hc.eventually (isOpen_Ioi.mem_nhds h0)).mono fun _ h => h.le
  obtain ⟨r_x, hr_x, hspec⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev_re.and (virXPrime_conj.and virXPrime_eq_virasoroXiInf))
  refine ⟨r_x, hr_x, fun {c ut} hc ha_lt => ?_⟩
  intro a
  have hc0 : 0 < c := by linarith
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) r_x := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ha_lt
  obtain ⟨hre_ge, hconj, hxi⟩ := hspec (a : ℂ) ha_ball
  have hx_im : (virXPrime (a : ℂ)).im = 0 := by
    rw [Complex.conj_ofReal] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm
  have hx_pos : 0 < (virXPrime (a : ℂ)).re := lt_of_lt_of_le (half_pos xiStar_pos) hre_ge
  refine ⟨hre_ge, hx_im, ?_⟩
  have hmul : (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (a : ℂ) =
      (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
    dsimp [a]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; simp
    push_cast
    calc (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (ut : ℂ))
        = ((((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) : ℝ)) : ℂ) *
            ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (ut : ℂ) := by push_cast; ring
      _ = (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by rw [h2, Complex.ofReal_one, one_mul]; ring
  have hxi_re : ((virXPrime (a : ℂ)).re) ^ 2 / 3 = (virasoroXiChartC c (ut : ℂ)).re := by
    have hsq : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx_im
    have hre := congrArg Complex.re hxi
    rw [hmul] at hre
    change (virXPrime (a : ℂ) ^ 2 / 3).re = (virasoroXiChartC c (ut : ℂ)).re at hre
    rw [hsq, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re] at hre
    exact hre
  have hdelta_eq : 3 * virasoroDeltaChart c ut / c = ((virXPrime (a : ℂ)).re) ^ 2 := by
    unfold virasoroDeltaChart
    have hc_ne : c ≠ 0 := hc0.ne'
    calc 3 * (c * (virasoroXiChartC c (ut : ℂ)).re) / c
        = 3 * (virasoroXiChartC c (ut : ℂ)).re := by field_simp
      _ = 3 * (((virXPrime (a : ℂ)).re) ^ 2 / 3) := by rw [← hxi_re]
      _ = ((virXPrime (a : ℂ)).re) ^ 2 := by ring
  rw [hdelta_eq, Real.sqrt_sq hx_pos.le]

/-! ### 2. Step A6.2: Coarse CFU on the macroscopic band -/

/-- **Step A6.2 (`generalWeight_kedge_coarse_cfu`, `cts:Kedge-signed`)**:
on a macroscopic band `|ut| ≤ c_band * c^{2/3}` (`0 < c_band ≤ 4 * gwC1^2`),
`gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) (√(3 * virasoroDeltaChart c ut / c))`
agrees with `fsK (gwUhat ... c ut) = -π (Ai Bi)'(gwUhat ... c ut)` up to `O(c^{-2/3})`. -/
theorem generalWeight_kedge_coarse_cfu (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ c_band c₀ C : ℝ,
      0 < c_band ∧ c_band ≤ 4 * (gwC1 prob.w hw (jetAmplitude_nullAmp prob)) ^ 2 ∧
      2 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c ut : ℝ}, c₀ ≤ c → |ut| ≤ c_band * c ^ (2 / 3 : ℝ) →
        xiStar / 2 ≤ √(3 * virasoroDeltaChart c ut / c) ∧
        |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * virasoroDeltaChart c ut / c)) -
          fsK (gwUhat prob.w hw (jetAmplitude_nullAmp prob) c ut)| ≤ C * c ^ (-(2 / 3 : ℝ)) := by
  let d := gwHalfCubic prob hw
  let hA := jetAmplitude_nullAmp prob
  obtain ⟨a_cut, c_sad, C_ext, ha_cut_pos, ha_cut_shrunk, hc_sad2, hc_sad_n0, hCext, hsad⟩ :=
    gw_kedge_saddle prob hw
  obtain ⟨C_cfu, hCcfu, hcfu⟩ := gwHalfCubic_fsOpCh_approx prob hw
  obtain ⟨r_x, hr_x, hx_match⟩ := virXPrime_of_ut
  set a_lim : ℝ := min a_cut r_x
  have ha_lim_pos : 0 < a_lim := lt_min ha_cut_pos hr_x
  set c_band : ℝ := min (4 * (gwC1 prob.w hw hA) ^ 2) ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (a_lim / 2))
  have hc_band_pos : 0 < c_band :=
    lt_min (mul_pos (by norm_num) (sq_pos_of_pos (gwC1_pos prob.w hw hA))) (by positivity)
  have hc_band_le : c_band ≤ 4 * (gwC1 prob.w hw hA) ^ 2 := min_le_left _ _
  refine ⟨c_band, c_sad, C_ext + C_cfu, hc_band_pos, hc_band_le, hc_sad2, add_nonneg hCext hCcfu,
    fun {c ut} hc hut => ?_⟩
  have hc2 : 2 ≤ c := hc_sad2.trans hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hcn0 : d.n₀ ≤ c := hc_sad_n0.trans hc
  set a : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ut
  have ha_abs : |a| < a_lim := by
    have h2pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hc23 : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    have h2eq : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    have hcb2 : c_band ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (a_lim / 2) := min_le_right _ _
    dsimp [a]
    rw [abs_mul, abs_mul, abs_of_pos h2pos, abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * |ut|
        ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * (c_band * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c_band * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c_band := by rw [hc23, mul_one]
      _ ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (a_lim / 2)) := by gcongr
      _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (a_lim / 2) := by ring
      _ = a_lim / 2 := by rw [h2eq, one_mul]
      _ < a_lim := half_lt_self ha_lim_pos
  have ha_cut : |a| < a_cut := ha_abs.trans_le (min_le_left _ _)
  have ha_rx : |a| < r_x := ha_abs.trans_le (min_le_right _ _)
  have ha_shrunk : |a| < d.rAShrunk := ha_cut.trans_le ha_cut_shrunk
  obtain ⟨hx_ge, _, hx_eq⟩ := hx_match hc2 ha_rx
  refine ⟨by rwa [← hx_eq], ?_⟩
  -- Verify `hR1`, `hRR`, `hUR` for `d = gwHalfCubic prob hw`
  set lam : ℝ := c ^ (-(1 / 3 : ℝ))
  set R_c : ℝ := d.s₁ / lam
  set R₀ : ℝ := Rs d / lam
  set u : ℝ := d.uReal c a
  obtain ⟨hlam_pos, _, hlam2, _, _, _, _⟩ := rpow_lam_rels hc1
  have hR1 : 1 ≤ R_c := by
    dsimp [R_c, lam]
    rw [le_div_iff₀ hlam_pos, one_mul]
    have hcs1 : d.s₁⁻¹ ^ 3 ≤ c := (le_max_left _ _).trans ((le_max_right (1 : ℝ) _).trans hcn0)
    have h1 : lam ^ 3 ≤ d.s₁ ^ 3 := by
      have h3 : lam ^ 3 = c⁻¹ := by
        dsimp [lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num; exact Real.rpow_neg_one c
      rw [h3]
      have hinv := (inv_le_inv₀ hc0 (pow_pos (inv_pos.mpr d.hs₁) 3)).mpr hcs1
      simpa [inv_pow] using hinv
    exact (pow_le_pow_iff_left₀ hlam_pos.le d.hs₁.le (by norm_num : 3 ≠ 0)).mp h1
  have hRR : R_c < R₀ :=
    div_lt_div_of_pos_right (radii_chain d).2.2.2.2.2.2.2.2.2.1 hlam_pos
  have hUR : CtSd.kap * |u| ≤ R_c ^ 2 / 16 := by
    have ha_ra : (a : ℂ) ∈ ball (0 : ℂ) d.r_a := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ha_shrunk.trans d.rAShrunk_lt
    have hψ_bd : ‖d.ψ c (a : ℂ)‖ ≤ d.M_ψ := d.hψ_bd c (a : ℂ) hc1 ha_ra
    have hMψ_le : c⁻¹ * d.M_ψ ≤ d.s₁ ^ 2 / 32 := by
      have h1 : 32 * d.M_ψ / d.s₁ ^ 2 + 1 ≤ c :=
        (le_max_right _ _).trans ((le_max_right (1 : ℝ) _).trans hcn0)
      have h2 : 32 * d.M_ψ / d.s₁ ^ 2 ≤ c := by linarith
      rw [div_le_iff₀ (sq_pos_of_pos d.hs₁)] at h2
      rw [inv_mul_eq_div, div_le_div_iff₀ hc0 (by norm_num : (0 : ℝ) < 32)]
      nlinarith
    have hu_rel : CtSd.kap * u * lam ^ 2 = a + c⁻¹ * (d.ψ c (a : ℂ)).re := by
      dsimp [u, HalfCubicData.uReal, HalfCubicData.aHat]
      rw [hlam2]
      simp only [CtSd.kap, CtAiry.kap, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have h2eq : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      have hceq : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hc0]; norm_num
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
            (a + c⁻¹ * (d.ψ c (a : ℂ)).re)) * c ^ (-(2 / 3 : ℝ))
          = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) *
              (a + c⁻¹ * (d.ψ c (a : ℂ)).re) := by ring
        _ = a + c⁻¹ * (d.ψ c (a : ℂ)).re := by rw [h2eq, hceq, one_mul, one_mul]
    have h1 : CtSd.kap * |u| * lam ^ 2 = |a + c⁻¹ * (d.ψ c (a : ℂ)).re| := by
      have h2 := congrArg abs hu_rel
      rw [abs_mul, abs_mul, abs_of_pos CtSd.kap_pos, abs_of_pos (sq_pos_of_pos hlam_pos)] at h2
      exact h2
    have h2 : |a + c⁻¹ * (d.ψ c (a : ℂ)).re| ≤ d.s₁ ^ 2 / 16 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (c⁻¹), abs_of_pos (inv_pos.mpr hc0)]
      have hre : |(d.ψ c (a : ℂ)).re| ≤ d.M_ψ := (Complex.abs_re_le_norm _).trans hψ_bd
      have ha32 : |a| ≤ d.s₁ ^ 2 / 32 := ha_shrunk.le.trans (min_le_right _ _)
      have hpm : c⁻¹ * |(d.ψ c (a : ℂ)).re| ≤ d.s₁ ^ 2 / 32 :=
        (mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr hc0.le)).trans hMψ_le
      linarith
    have h3 : (CtSd.kap * |u|) * lam ^ 2 ≤ (R_c ^ 2 / 16) * lam ^ 2 := by
      rw [h1]; dsimp [R_c]
      rw [div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hlam_pos.ne')]
      exact h2
    exact le_of_mul_le_mul_right h3 (pow_pos hlam_pos 2)
  have h1 := hsad hc ha_cut hR1 hRR hUR
  have h2 := hcfu hcn0 ha_shrunk hR1 hRR hUR
  have hu_eq : u = gwUhat prob.w hw hA c ut := gwHalfCubic_uReal_eq_gwUhat prob hw hc2
  have hc_pow : c ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  rw [← hx_eq, ← hu_eq]
  have htri := abs_sub_le (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (virXPrime (a : ℂ)).re)
    (fsOpCh (fsChain hR1 hRR hUR) u (fun w => d.B c (a : ℂ) ((lam : ℂ) * w))) (fsK u)
  calc |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (virXPrime (a : ℂ)).re - fsK u|
      ≤ C_ext * c ^ (-(3 / 2 : ℝ)) + C_cfu * c ^ (-(2 / 3 : ℝ)) := by linarith
    _ ≤ C_ext * c ^ (-(2 / 3 : ℝ)) + C_cfu * c ^ (-(2 / 3 : ℝ)) := by gcongr
    _ = (C_ext + C_cfu) * c ^ (-(2 / 3 : ℝ)) := by ring

/-- **Step A6.2 pullback in the `gwPhi` chart (`generalWeight_kedge_coarse_cfu_phi`)**:
on `|x| ≤ (c_band / 2) * c^{2/3}` (in particular on `[-R, R]` for any `R ∈ MesoscopicRadiusRange c`),
`gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) (√(3 * virasoroDeltaChart c (gwPhi ... c x).re / c))`
agrees with `fsK x = -π (Ai Bi)'(x)` up to `O(c^{-1/2})` (in fact `O(c^{-2/3})`). -/
theorem generalWeight_kedge_coarse_cfu_phi (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ c_win c₀ C : ℝ,
      0 < c_win ∧ c_win ≤ 2 * (gwC1 prob.w hw (jetAmplitude_nullAmp prob)) ^ 2 ∧
      2 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c x : ℝ}, c₀ ≤ c → |x| ≤ c_win * c ^ (2 / 3 : ℝ) →
        let phi := gwPhi prob.w hw (jetAmplitude_nullAmp prob)
        xiStar / 2 ≤ √(3 * virasoroDeltaChart c (phi c (x : ℂ)).re / c) ∧
        |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ))
            (√(3 * virasoroDeltaChart c (phi c (x : ℂ)).re / c)) - fsK x| ≤
          C * c ^ (-(1 / 2 : ℝ)) := by
  let hA := jetAmplitude_nullAmp prob
  obtain ⟨c_band, c_cfu, C, hc_band_pos, hc_band_le, hc_cfu2, hC, hcfu⟩ :=
    generalWeight_kedge_coarse_cfu prob hw
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  set c_win : ℝ := min (c_band / 2) ((9 / 4 : ℝ) * (gwC1 prob.w hw hA) ^ 2)
  have hc_win_pos : 0 < c_win := lt_min (half_pos hc_band_pos)
    (mul_pos (by norm_num) (sq_pos_of_pos (gwC1_pos prob.w hw hA)))
  have hc_win_le : c_win ≤ 2 * (gwC1 prob.w hw hA) ^ 2 :=
    (min_le_left _ _).trans (by linarith)
  -- Choose `c₀` large enough so `Cφ * c^{-1/3} ≤ (c_band / 2) * c^{2/3}` (i.e. `Cφ / (c_band / 2) ≤ c`)
  set c₀ : ℝ := max (max c_cfu cc_ch) (max 2 (Cφ / (c_band / 2) + 1))
  refine ⟨c_win, c₀, C, hc_win_pos, hc_win_le, (le_max_left 2 _).trans (le_max_right _ _), hC, ?_⟩
  intro c x hc hx phi
  have hc_cfu' : c_cfu ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_ch' : cc_ch ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc2 : 2 ≤ c := ((le_max_left 2 _).trans (le_max_right _ _)).trans hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hc_big : Cφ / (c_band / 2) ≤ c := by
    have := ((le_max_right 2 _).trans (le_max_right _ _)).trans hc; linarith
  have hch_c := hch c hc_ch'
  have hx_rmax : |x| ≤ lowerRmax (gwC1 prob.w hw hA) c := by
    unfold lowerRmax
    have hcwin4 : c_win ≤ 4 * (gwC1 prob.w hw hA) ^ 2 := by
      linarith [hc_win_le, sq_nonneg (gwC1 prob.w hw hA)]
    exact hx.trans (mul_le_mul_of_nonneg_right hcwin4 (Real.rpow_nonneg hc0.le _))
  have hx_norm : ‖(x : ℂ)‖ ≤ lowerRmax (gwC1 prob.w hw hA) c := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx_rmax
  have hphi_close : ‖phi c (x : ℂ) - (x : ℂ)‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) :=
    (hch_c.2.2.1 (x : ℂ) hx_norm).1
  have hut_bd : |(phi c (x : ℂ)).re| ≤ c_band * c ^ (2 / 3 : ℝ) := by
    have hdiff : |(phi c (x : ℂ)).re - x| ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by
      have : (phi c (x : ℂ)).re - x = (phi c (x : ℂ) - (x : ℂ)).re := by simp
      rw [this]; exact (Complex.abs_re_le_norm _).trans hphi_close
    have hCφ_c : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ (c_band / 2) * c ^ (2 / 3 : ℝ) := by
      have h1 : Cφ ≤ (c_band / 2) * c := by
        linarith [(div_le_iff₀ (half_pos hc_band_pos)).mp hc_big]
      have hc_mul : c * c ^ (-(1 / 3 : ℝ)) = c ^ (2 / 3 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc0]; norm_num
      calc Cφ * c ^ (-(1 / 3 : ℝ)) ≤ ((c_band / 2) * c) * c ^ (-(1 / 3 : ℝ)) := by gcongr
        _ = (c_band / 2) * (c * c ^ (-(1 / 3 : ℝ))) := by ring
        _ = (c_band / 2) * c ^ (2 / 3 : ℝ) := by rw [hc_mul]
    have hx_half : |x| ≤ (c_band / 2) * c ^ (2 / 3 : ℝ) :=
      hx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hc0.le _))
    have htri : |(phi c (x : ℂ)).re| ≤ |x| + |(phi c (x : ℂ)).re - x| := by
      calc |(phi c (x : ℂ)).re| = |x + ((phi c (x : ℂ)).re - x)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  obtain ⟨hx_ge, hbd⟩ := hcfu hc_cfu' hut_bd
  have huhat_eq : gwUhat prob.w hw hA c (phi c (x : ℂ)).re = x := hch_c.2.2.2.1 x hx_rmax
  rw [huhat_eq] at hbd
  have hpow : c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  exact ⟨hx_ge, hbd.trans (mul_le_mul_of_nonneg_left hpow hC)⟩

/-! ### 3. Airy phase asymptotic and `v^{3/2}` Taylor bound for Step A6.3 -/

/-- For `v ≥ 1`, `|fsK (-v) - (-sin(4/3 v^{3/2}))| ≤ 11 v^{-3/2}` (from `CtAiryHplus`). -/
lemma fsK_neg_sub_neg_sin_le {v : ℝ} (hv : 1 ≤ v) :
    |fsK (-v) - (-Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤ 11 * v ^ (-(3 / 2 : ℝ)) := by
  have hv0 : 0 < v := by linarith
  have hnv : -v < 0 := by linarith
  have him := CtAiryHplus.calD_im_real (-v)
  simp only [hnv, ↓reduceIte, neg_neg] at him
  have heq : fsK (-v) - (-Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) = (CtAiryHplus.calD ((-v : ℝ) : ℂ)).im := by
    unfold fsK; linarith
  rw [heq]
  have hnorm : ‖((-v : ℝ) : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hv0]
  have hne : ((-v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hcb := CtAiryHplus.calD_bound (u := ((-v : ℝ) : ℂ)) (by simp) hne (by rw [hnorm]; exact hv)
  have hre0 : (((-v : ℝ) : ℂ) ^ (3 / 2 : ℂ)).re = 0 := by
    rw [CtAiryHplus.cpow_three_halves_neg hv0]; simp
  rw [hnorm, hre0, mul_zero, Real.exp_zero, mul_one] at hcb
  exact (Complex.abs_im_le_norm _).trans hcb

/-- Second-order Taylor bound for `(4/3) t^{3/2}`: for `v' > 0` and `|δ| ≤ v' / 2`,
`|(4/3) (v' + δ)^{3/2} - (4/3) v'^{3/2} - 2 √v' δ| ≤ 2 v'^{-1/2} δ^2`. -/
lemma rpow_three_halves_taylor_err {v' δ : ℝ} (hv' : 0 < v') (hδ : |δ| ≤ v' / 2) :
    |(4 / 3 : ℝ) * (v' + δ) ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * v' ^ (3 / 2 : ℝ) - 2 * √v' * δ| ≤
      2 * v' ^ (-(1 / 2 : ℝ)) * δ ^ 2 := by
  -- Use `g(t) = (4/3)(v' + t)^{3/2} - (4/3)v'^{3/2} - 2√v' t`, `g(0) = 0`, `g'(t) = 2(√(v' + t) - √v')`
  let g : ℝ → ℝ := fun t => (4 / 3 : ℝ) * (v' + t) ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * v' ^ (3 / 2 : ℝ) - 2 * √v' * t
  have hlo : ∀ t ∈ Icc (-|δ|) |δ|, v' / 2 ≤ v' + t := fun t ht => by
    have := (abs_le.mp hδ).1; linarith [ht.1, ht.2]
  have hpos : ∀ t ∈ Icc (-|δ|) |δ|, 0 < v' + t := fun t ht => lt_of_lt_of_le (half_pos hv') (hlo t ht)
  have hd : ∀ t ∈ Icc (-|δ|) |δ|, HasDerivAt g (2 * (√(v' + t) - √v')) t := fun t ht => by
    have hvt : 0 < v' + t := hpos t ht
    have h1 : HasDerivAt (fun s : ℝ => (v' + s) ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * (v' + t) ^ ((3 / 2 : ℝ) - 1)) t := by
      have ha : HasDerivAt (fun s : ℝ => v' + s) 1 t := (hasDerivAt_id t).const_add v'
      simpa using ha.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hvt.ne')
    have h2 : HasDerivAt (fun s : ℝ => (4 / 3 : ℝ) * (v' + s) ^ (3 / 2 : ℝ)) (2 * √(v' + t)) t := by
      have hpow : (v' + t) ^ ((3 / 2 : ℝ) - 1) = √(v' + t) := by
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      refine (h1.const_mul (4 / 3 : ℝ)).congr_deriv ?_; rw [hpow]; ring
    have h3 : HasDerivAt (fun s : ℝ => 2 * √v' * s) (2 * √v') t := by
      simpa using (hasDerivAt_id t).const_mul (2 * √v')
    exact ((h2.sub_const _).sub h3).congr_deriv (by ring)
  have hd_bd : ∀ t ∈ Icc (-|δ|) |δ|, |2 * (√(v' + t) - √v')| ≤ 2 * v' ^ (-(1 / 2 : ℝ)) * |δ| := fun t ht => by
    have hvt : 0 < v' + t := hpos t ht
    have hsum_pos : 0 < √(v' + t) + √v' := add_pos (Real.sqrt_pos.mpr hvt) (Real.sqrt_pos.mpr hv')
    have hrat : √(v' + t) - √v' = t / (√(v' + t) + √v') := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith [Real.sq_sqrt hvt.le, Real.sq_sqrt hv'.le]
    rw [hrat, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hsum_pos]
    have hsum_ge : √v' ≤ √(v' + t) + √v' := by linarith [Real.sqrt_nonneg (v' + t)]
    have ht_le : |t| ≤ |δ| := abs_le.mpr ht
    have hinv : (√(v' + t) + √v')⁻¹ ≤ v' ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hv'.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hv') hsum_ge
    calc 2 * (|t| / (√(v' + t) + √v')) = 2 * (√(v' + t) + √v')⁻¹ * |t| := by ring
      _ ≤ 2 * v' ^ (-(1 / 2 : ℝ)) * |δ| := by
          have := Real.rpow_nonneg hv'.le (-(1 / 2 : ℝ)); gcongr
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hmem0 : (0 : ℝ) ∈ Icc (-|δ|) |δ| := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hmemδ : δ ∈ Icc (-|δ|) |δ| := abs_le.mp le_rfl
  have hmvt := (convex_Icc (-|δ|) |δ|).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv, Real.norm_eq_abs]; exact hd_bd t ht) hmem0 hmemδ
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |g δ| ≤ 2 * v' ^ (-(1 / 2 : ℝ)) * |δ| * |δ| := hmvt
    _ = 2 * v' ^ (-(1 / 2 : ℝ)) * δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Exact cumulative-phase identity `4 / 3 * (-ut)^{3/2} = 2 π c cumulN (√(3 Δ_c(ut) / c))`
for `-δ_band c^{2/3} ≤ ut < 0`. -/
lemma cumulN_eq_four_thirds_ut {c ut : ℝ} (hc : 0 < c)
    (hu1 : -(chartParams.δ_band * c ^ (2 / 3 : ℝ)) ≤ ut) (hu2 : ut < 0)
    (hx_gt : xiStar < √(3 * virasoroDeltaChart c ut / c)) :
    let x := √(3 * virasoroDeltaChart c ut / c)
    4 / 3 * (-ut) ^ (3 / 2 : ℝ) = 2 * π * c * cumulN x := by
  intro x
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hβ := betaTip_pos
  have htau : tauPhase x = -ut / (betaTip * c ^ (2 / 3 : ℝ)) := chartParams.hband hc hu1 hu2
  have hneg : 0 < -ut := by linarith
  have htau_nn : 0 ≤ tauPhase x := by rw [htau]; positivity
  have hcum_nn : 0 ≤ cumulN x := by
    have h1 := cumulN_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx_gt.le) hx_gt
    rw [cumulN_xiStar] at h1; exact h1.le
  have htau_pow : tauPhase x ^ (3 / 2 : ℝ) = cumulN x / kTip := by
    unfold tauPhase
    rw [← Real.rpow_mul (div_nonneg hcum_nn kTip_pos.le)]
    norm_num
  have hneg_eq : -ut = (betaTip * c ^ (2 / 3 : ℝ)) * tauPhase x := by
    rw [htau]; field_simp [hβ.ne', hc23.ne']
  rw [hneg_eq, Real.mul_rpow (mul_pos hβ hc23).le htau_nn,
    Real.mul_rpow hβ.le hc23.le, ← Real.rpow_mul hc.le,
    show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    htau_pow]
  have hbt : (4 / 3 : ℝ) * betaTip ^ (3 / 2 : ℝ) = 2 * π * kTip := by
    have h1 := four_thirds_betaTip_rpow
    change (4 / 3 : ℝ) * betaTip ^ (3 / 2 : ℝ) = KTip at h1
    exact h1
  calc (4 / 3 : ℝ) * (betaTip ^ (3 / 2 : ℝ) * c * (cumulN x / kTip))
      = ((4 / 3 : ℝ) * betaTip ^ (3 / 2 : ℝ)) * c * (cumulN x / kTip) := by ring
    _ = (2 * π * kTip) * c * (cumulN x / kTip) := by rw [hbt]
    _ = 2 * π * c * cumulN x := by field_simp [kTip_pos.ne']

/-! ### 4. Step A6.3: Matched window and full outer ray -/

/-- **Step A6.3a (`generalWeight_kedge_matched_window`, `cts:theta-cfu-match`)**:
for every `c_lo > 0`, there exist a fixed `δ₀ > 0`, `c₀ ≥ 2`, and `C ≥ 0` such that
on the matched window `√(3 * virasoroDeltaChart c (-(c_lo * c^{1/2})) / c) ≤ x' ≤ xiStar + δ₀`,
`gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) x'` agrees with
`lowerSc (GoutWA prob.w (nullAmp prob)) c x'` up to `C * c^{-1/2}`. -/
theorem generalWeight_kedge_matched_window (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) :
    ∃ δ₀ c₀ C : ℝ, 0 < δ₀ ∧ 2 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c x' : ℝ}, c₀ ≤ c →
        √(3 * virasoroDeltaChart c (-(c_lo * c ^ (1 / 2 : ℝ))) / c) ≤ x' →
        x' ≤ xiStar + δ₀ →
          |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x' -
            lowerSc (GoutWA prob.w (nullAmp prob)) c x'| ≤ C * c ^ (-(1 / 2 : ℝ)) := by
  let hA := jetAmplitude_nullAmp prob
  obtain ⟨c_band, c_cfu, C_cfu, hc_band_pos, hc_band_le, hc_cfu2, hCcfu, hcfu⟩ :=
    generalWeight_kedge_coarse_cfu prob hw
  obtain ⟨r_x, hr_x, hx_match⟩ := virXPrime_of_ut
  -- Also ensure `lowerY x ≤ 1/4` on the matched window by shrinking `a_win`
  have hy_small_ev : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), lowerY (virXPrime a).re ≤ 1 / 4 := by
    have hcont_x : ContinuousAt (fun a : ℂ => (virXPrime a).re) 0 :=
      Complex.continuous_re.continuousAt.comp contDiffAt_virXPrime.continuousAt
    have hcont_y : ContinuousAt lowerY xiStar := by
      unfold lowerY
      have harg1 : Real.cosh (π * xiStar) = √2 := FiveTerm.cosh_pi_xiStar
      have hc1 : ContinuousAt (fun x : ℝ => Real.cosh (π * x)) xiStar :=
        Real.continuous_cosh.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
      have hc2 : ContinuousAt (fun s : ℝ => (s - √2) / (s + √2)) (√2) :=
        (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
          (by positivity)
      have hc3 : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      exact hc3.comp_of_eq (hc2.comp_of_eq hc1 harg1) (by rw [harg1, sub_self, zero_div])
    have h0 : lowerY (virXPrime 0).re < 1 / 4 := by
      rw [virXPrime_zero, Complex.ofReal_re]
      unfold lowerY
      rw [FiveTerm.cosh_pi_xiStar]; norm_num
    exact ((hcont_y.comp_of_eq hcont_x (by rw [virXPrime_zero, Complex.ofReal_re])).eventually
      (isOpen_Iio.mem_nhds h0)).mono fun _ h => h.le
  obtain ⟨r_y, hr_y, hy_ball⟩ := Metric.eventually_nhds_iff_ball.mp hy_small_ev
  -- Pick `c_win ≤ min c_band ...` so `|a_win| < min r_x r_y`, and `δ₀ := (virXPrime (-a_win)).re - xiStar > 0`
  set c_win : ℝ := min c_band ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (min r_x r_y / 2))
  have hc_win_pos : 0 < c_win := lt_min hc_band_pos (by positivity)
  have hc_win_le_band : c_win ≤ c_band := min_le_left _ _
  have hc_win_le_4c1 : c_win ≤ 4 * (gwC1 prob.w hw hA) ^ 2 := hc_win_le_band.trans hc_band_le
  set a_win : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c_win
  have ha_win_pos : 0 < a_win := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hc_win_pos
  have ha_win_lt : a_win < min r_x r_y := by
    have h1 : c_win ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (min r_x r_y / 2) := min_le_right _ _
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    dsimp [a_win]
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c_win
        ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (min r_x r_y / 2)) := by gcongr
      _ = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (min r_x r_y / 2) := by ring
      _ = min r_x r_y / 2 := by rw [h2, one_mul]
      _ < min r_x r_y := half_lt_self (lt_min hr_x hr_y)
  -- At `c = 2`, `ut = -c_win * 2^{2/3}` gives `a = -a_win`, so `(virXPrime (-a_win)).re = √(3 Δ_2(-c_win 2^{2/3}) / 2) > xiStar`!
  have hδ₀_pos : 0 < (virXPrime ((-a_win : ℝ) : ℂ)).re - xiStar := by
    set ut2 : ℝ := -(c_win * (2 : ℝ) ^ (2 / 3 : ℝ))
    have ha2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ut2 = -a_win := by
      have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      dsimp [ut2, a_win]; rw [h2, one_mul]; ring
    have ha2_rx : |(2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ut2| < r_x := by
      rw [ha2, abs_neg, abs_of_pos ha_win_pos]; exact ha_win_lt.trans_le (min_le_left _ _)
    obtain ⟨_, _, hx2_eq⟩ := hx_match (le_rfl : (2 : ℝ) ≤ 2) ha2_rx
    rw [ha2] at hx2_eq
    have hgt := (gwUhat_phase_match prob.w hw hA (c := 2) (u := ut2) (le_rfl : (2 : ℝ) ≤ 2)
      (by
        have h1 : -(5 * (gwC1 prob.w hw hA) ^ 2) ≤ -c_win := by
          linarith [hc_win_le_4c1, sq_nonneg (gwC1 prob.w hw hA)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos zero_lt_two (2 / 3 : ℝ)).le
        change -(5 * (gwC1 prob.w hw hA) ^ 2 * (2 : ℝ) ^ (2 / 3 : ℝ)) ≤ -(c_win * (2 : ℝ) ^ (2 / 3 : ℝ))
        linarith)
      (neg_lt_zero.mpr (mul_pos hc_win_pos (Real.rpow_pos_of_pos zero_lt_two _)))).1
    linarith [hx2_eq, hgt]
  set δ₀ : ℝ := (virXPrime ((-a_win : ℝ) : ℂ)).re - xiStar
  -- Bound on `|gwUhat c ut - ut| ≤ M_u * c^{-1/3}` on `[-c_win * c^{2/3}, 0]`
  let cp := gwChartParams prob.w hw hA
  set M_u : ℝ := betaTip * cp.M_ψ
  have hMu_nn : 0 ≤ M_u := mul_nonneg betaTip_pos.le cp.hMψ_nn
  -- Choose `c₀` large enough so:
  -- (1) `c_cfu ≤ c`, `2 ≤ c`
  -- (2) `c_lo * c^{1/2} ≤ c_win * c^{2/3}` (i.e. `(c_lo / c_win)^6 ≤ c`)
  -- (3) `2 ≤ c_lo * c^{1/2}` (i.e. `(2 / c_lo)^2 ≤ c`)
  -- (4) `M_u * c^{-1/3} ≤ (c_lo / 2) * c^{1/2}` (i.e. `2 * M_u / c_lo ≤ c`)
  set c₀ : ℝ := max (max c_cfu 2) (max (max ((c_lo / c_win) ^ 6) ((2 / c_lo) ^ 2)) ((2 * M_u / c_lo) ^ 2 + 1))
  set C_tot : ℝ := C_cfu + 11 * (c_lo / 2) ^ (-(3 / 2 : ℝ)) + 2 * c_lo ^ (-(1 / 2 : ℝ)) * M_u ^ 2 + 3 / 2
  refine ⟨δ₀, c₀, C_tot, hδ₀_pos, (le_max_right c_cfu 2).trans (le_max_left _ _),
    by positivity, fun {c x'} hc hx'_lo hx'_hi => ?_⟩
  have hc_cfu' : c_cfu ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc2 : 2 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hc12_pos : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  -- Show `c_lo * c^{1/2} ≤ c_win * c^{2/3}`
  have hlo_le_win : c_lo * c ^ (1 / 2 : ℝ) ≤ c_win * c ^ (2 / 3 : ℝ) := by
    have hc6 : (c_lo / c_win) ^ 6 ≤ c :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
    have h1 : c_lo / c_win ≤ c ^ (1 / 6 : ℝ) := by
      have hpow : (c_lo / c_win) ^ (6 : ℕ) ≤ (c ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast (c ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hc0.le]
        simpa using hc6
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp hpow
    have h2 : c_lo ≤ c_win * c ^ (1 / 6 : ℝ) := by
      linarith [(div_le_iff₀ hc_win_pos).mp h1]
    calc c_lo * c ^ (1 / 2 : ℝ) ≤ (c_win * c ^ (1 / 6 : ℝ)) * c ^ (1 / 2 : ℝ) := by gcongr
      _ = c_win * (c ^ (1 / 6 : ℝ) * c ^ (1 / 2 : ℝ)) := by ring
      _ = c_win * c ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
  have hclo_ge2 : 2 ≤ c_lo * c ^ (1 / 2 : ℝ) := by
    have hc_2 : (2 / c_lo) ^ 2 ≤ c :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
    have h1 : 2 / c_lo ≤ c ^ (1 / 2 : ℝ) := by
      have hpow : (2 / c_lo) ^ (2 : ℕ) ≤ (c ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hc0.le]
        simpa using hc_2
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hpow
    linarith [(div_le_iff₀ hc_lo).mp h1]
  -- Show `√(3 Δ_c(-c_win c^{2/3}) / c) = xiStar + δ₀`
  have hx_win_eq : √(3 * virasoroDeltaChart c (-(c_win * c ^ (2 / 3 : ℝ))) / c) = xiStar + δ₀ := by
    have ha_eq : (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * (-(c_win * c ^ (2 / 3 : ℝ))) = -a_win := by
      have hceq : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
      dsimp [a_win]
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * -(c_win * c ^ (2 / 3 : ℝ))
          = -((2 : ℝ) ^ (2 / 3 : ℝ) * c_win * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ))) := by ring
        _ = -((2 : ℝ) ^ (2 / 3 : ℝ) * c_win) := by rw [hceq, mul_one]
    have ha_rx : |(2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * (-(c_win * c ^ (2 / 3 : ℝ)))| < r_x := by
      rw [ha_eq, abs_neg, abs_of_pos ha_win_pos]; exact ha_win_lt.trans_le (min_le_left _ _)
    obtain ⟨_, _, hx_eq⟩ := hx_match hc2 ha_rx
    rw [ha_eq] at hx_eq
    dsimp [δ₀]; linarith
  -- By IVT on `ut ↦ √(3 Δ_c(ut) / c)` over `[-c_win c^{2/3}, -(c_lo c^{1/2})]`, pick `ut` mapping to `x'`
  let fX : ℝ → ℝ := fun ut => √(3 * virasoroDeltaChart c ut / c)
  have hfX_cont : ContinuousOn fX (Icc (-(c_win * c ^ (2 / 3 : ℝ))) (-(c_lo * c ^ (1 / 2 : ℝ)))) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).div_const c
    -- `virasoroDeltaChart c` is continuous on `[-virasoroAC c ^ 2, virasoroAC c ^ 2]`
    have hA2 : virasoroAC c ^ 2 = 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ) := virasoroAC_sq c hc0.le
    have h4bv : 4 * (gwC1 prob.w hw hA) ^ 2 ≤ 2 * virasoroBV ^ 2 := by
      have hbv : 10 * gwC1 prob.w hw hA ≤ virasoroBV := by
        have h1 : gwC1 prob.w hw hA ≤ Contour.virasoroBVChoice / 10 := min_le_left _ _
        linarith [Contour.virasoroBVChoice_le]
      have hsq : (10 * gwC1 prob.w hw hA) ^ 2 ≤ virasoroBV ^ 2 :=
        pow_le_pow_left₀ (by linarith [gwC1_pos prob.w hw hA]) hbv 2
      nlinarith [hsq, virasoroBV_pos]
    have hsub : Icc (-(c_win * c ^ (2 / 3 : ℝ))) (-(c_lo * c ^ (1 / 2 : ℝ))) ⊆
        Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun u hu => by
      rw [hA2]
      refine ⟨by nlinarith [hu.1, hc_win_le_4c1, h4bv, hc23_pos],
              by nlinarith [hu.2, hc_lo, hc12_pos, sq_nonneg virasoroBV, hc23_pos]⟩
    exact fun u hu =>
      (virasoroDeltaChart_hasDerivAt hc0 (abs_le.mpr (hsub hu))).continuousAt.continuousWithinAt
  have hab_le : -(c_win * c ^ (2 / 3 : ℝ)) ≤ -(c_lo * c ^ (1 / 2 : ℝ)) := by linarith
  have hx'_mem : x' ∈ Icc (fX (-(c_lo * c ^ (1 / 2 : ℝ)))) (fX (-(c_win * c ^ (2 / 3 : ℝ)))) :=
    ⟨hx'_lo, by dsimp [fX]; rw [hx_win_eq]; exact hx'_hi⟩
  obtain ⟨ut, hut_mem, hut_eq⟩ := intermediate_value_Icc' hab_le hfX_cont hx'_mem
  have hut_neg : ut < 0 := lt_of_le_of_lt hut_mem.2 (neg_lt_zero.mpr (mul_pos hc_lo hc12_pos))
  have hut_abs : |ut| ≤ c_band * c ^ (2 / 3 : ℝ) := by
    rw [abs_of_neg hut_neg]
    have h1 : -ut ≤ c_win * c ^ (2 / 3 : ℝ) := by linarith [hut_mem.1]
    exact h1.trans (mul_le_mul_of_nonneg_right hc_win_le_band hc23_pos.le)
  -- Step 1: Coarse CFU `|gwKedgeEps - fsK (gwUhat c ut)| ≤ C_cfu * c^{-2/3}`
  have hstep1 := (hcfu hc_cfu' hut_abs).2
  change |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (fX ut) -
      fsK (gwUhat prob.w hw hA c ut)| ≤ C_cfu * c ^ (-(2 / 3 : ℝ)) at hstep1
  rw [hut_eq] at hstep1
  -- Set `v' = -ut ≥ c_lo c^{1/2} ≥ 2` and `v = -gwUhat c ut`, `δ = v - v' = ut - gwUhat c ut`
  set v' : ℝ := -ut
  have hv'_ge : c_lo * c ^ (1 / 2 : ℝ) ≤ v' := by dsimp [v']; linarith [hut_mem.2]
  have hv'_pos : 0 < v' := lt_of_lt_of_le (by linarith) hv'_ge
  set v : ℝ := -(gwUhat prob.w hw hA c ut)
  set δ : ℝ := v - v'
  -- Bound `|δ| = |gwUhat c ut - ut| ≤ M_u * c^{-1/3}`
  have hδ_bd : |δ| ≤ M_u * c ^ (-(1 / 3 : ℝ)) := by
    have hδ_eq : δ = -(gwUhat prob.w hw hA c ut - ut) := by dsimp [δ, v, v']; ring
    rw [hδ_eq, abs_neg]
    have hdiff : gwUhat prob.w hw hA c ut - ut =
        betaTip * c ^ (-(1 / 3 : ℝ)) *
          (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re := by
      unfold gwUhat fjUhat gwPsiChart virasoroLam; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos betaTip_pos, abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
    have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
    have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast,
        one_div, inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith only [hc2]
    have hmu_in : ((virasoroMu c * ut : ℝ) : ℂ) ∈ closedBall (0 : ℂ) cp.r_ψ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      dsimp [virasoroMu]
      have hβ := betaTip_pos
      rw [abs_of_pos (mul_pos (inv_pos.mpr hβ) (Real.rpow_pos_of_pos hc0 _)), abs_of_neg hut_neg]
      have h1 : -ut ≤ 4 * (gwC1 prob.w hw hA) ^ 2 * c ^ (2 / 3 : ℝ) := by
        have : -ut ≤ c_win * c ^ (2 / 3 : ℝ) := by linarith [hut_mem.1]
        exact this.trans (mul_le_mul_of_nonneg_right hc_win_le_4c1 hc23_pos.le)
      have hc_cancel : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
      have hc1_rψ : 4 * (gwC1 prob.w hw hA) ^ 2 * betaTip⁻¹ ≤ cp.r_ψ := by
        have hsq : (gwC1 prob.w hw hA) ^ 2 ≤ cp.r_ψ * betaTip / 16 := by
          have hle : gwC1 prob.w hw hA ≤ √(cp.r_ψ * betaTip / 16) :=
            (min_le_right _ _).trans (min_le_left _ _)
          calc (gwC1 prob.w hw hA) ^ 2 ≤ (√(cp.r_ψ * betaTip / 16)) ^ 2 :=
                pow_le_pow_left₀ (gwC1_pos prob.w hw hA).le hle 2
            _ = cp.r_ψ * betaTip / 16 := Real.sq_sqrt (by have := cp.hrψ_pos; positivity)
        have h4 : 4 * (gwC1 prob.w hw hA) ^ 2 ≤ cp.r_ψ * betaTip / 4 := by linarith
        calc 4 * (gwC1 prob.w hw hA) ^ 2 * betaTip⁻¹
            ≤ (cp.r_ψ * betaTip / 4) * betaTip⁻¹ := by gcongr
          _ = cp.r_ψ / 4 := by field_simp [hβ.ne']
          _ ≤ cp.r_ψ := by linarith [cp.hrψ_pos]
      calc betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * (-ut)
          ≤ betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * (4 * (gwC1 prob.w hw hA) ^ 2 * c ^ (2 / 3 : ℝ)) := by gcongr
        _ = 4 * (gwC1 prob.w hw hA) ^ 2 * betaTip⁻¹ * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
        _ = 4 * (gwC1 prob.w hw hA) ^ 2 * betaTip⁻¹ := by rw [hc_cancel, mul_one]
        _ ≤ cp.r_ψ := hc1_rψ
    have hpsi_bd := ((cp.hψ_spec (c ^ (-2 : ℝ)) hε0 hε1).2.2.1 _ hmu_in).1
    have hre_bd : |(gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re| ≤ cp.M_ψ :=
      (Complex.abs_re_le_norm _).trans hpsi_bd
    dsimp [M_u]
    calc betaTip * c ^ (-(1 / 3 : ℝ)) * |(gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re|
        ≤ betaTip * c ^ (-(1 / 3 : ℝ)) * cp.M_ψ :=
          mul_le_mul_of_nonneg_left hre_bd (mul_nonneg betaTip_pos.le (Real.rpow_nonneg hc0.le _))
      _ = betaTip * cp.M_ψ * c ^ (-(1 / 3 : ℝ)) := by ring
  have hδ_half : |δ| ≤ v' / 2 := by
    have hc_mu : (2 * M_u / c_lo) ^ 2 ≤ c := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hc; linarith
    have h1 : 2 * M_u / c_lo ≤ c ^ (1 / 2 : ℝ) := by
      have hpow : (2 * M_u / c_lo) ^ (2 : ℕ) ≤ (c ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hc0.le]
        simpa using hc_mu
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hpow
    have h2 : M_u ≤ (c_lo / 2) * c ^ (1 / 2 : ℝ) := by
      have := (div_le_iff₀ hc_lo).mp h1; linarith
    have hc_m13 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h3 : M_u * c ^ (-(1 / 3 : ℝ)) ≤ M_u := by
      calc M_u * c ^ (-(1 / 3 : ℝ)) ≤ M_u * 1 := mul_le_mul_of_nonneg_left hc_m13 hMu_nn
        _ = M_u := mul_one _
    linarith [hδ_bd, h2, h3, hv'_ge]
  -- Step 2: Airy asymptotic `|fsK (-v) - (-sin(4/3 v^{3/2}))| ≤ 11 (c_lo/2)^{-3/2} c^{-3/4}`
  have hv_ge : (c_lo / 2) * c ^ (1 / 2 : ℝ) ≤ v := by
    have : -δ ≤ |δ| := neg_le_abs δ
    dsimp [δ] at this; linarith [hδ_half, hv'_ge]
  have hv_ge1 : 1 ≤ v := by linarith [hv_ge, hclo_ge2]
  have hstep2 : |fsK (gwUhat prob.w hw hA c ut) - (-Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
      11 * (c_lo / 2) ^ (-(3 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
    have hgu : gwUhat prob.w hw hA c ut = -v := by dsimp [v]; ring
    rw [hgu]
    have h1 := fsK_neg_sub_neg_sin_le hv_ge1
    have hv_pow : v ^ (-(3 / 2 : ℝ)) ≤ ((c_lo / 2) * c ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hv_ge (by norm_num)
    have hmul_pow : ((c_lo / 2) * c ^ (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) =
        (c_lo / 2) ^ (-(3 / 2 : ℝ)) * c ^ (-(3 / 4 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hc12_pos.le, ← Real.rpow_mul hc0.le]; norm_num
    have hc34 : c ^ (-(3 / 4 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc |fsK (-v) - -Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))|
        ≤ 11 * v ^ (-(3 / 2 : ℝ)) := h1
      _ ≤ 11 * ((c_lo / 2) ^ (-(3 / 2 : ℝ)) * c ^ (-(3 / 4 : ℝ))) := by rw [← hmul_pow]; gcongr
      _ ≤ 11 * ((c_lo / 2) ^ (-(3 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 11 * (c_lo / 2) ^ (-(3 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by ring
  -- Step 3: Phase match `|-sin(4/3 v^{3/2}) - sin(lowerThetaEps - 2π c cumulN x')| ≤ 2 c_lo^{-1/2} M_u^2 c^{-1/2}`
  have hut_5c1 : -(5 * (gwC1 prob.w hw hA) ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut := by
    nlinarith only [hut_mem.1, hc_win_le_4c1, hc23_pos, sq_nonneg (gwC1 prob.w hw hA)]
  obtain ⟨hx'_gt, _, hph_match⟩ := gwUhat_phase_match prob.w hw hA hc2 hut_5c1 hut_neg
  change xiStar < fX ut at hx'_gt
  rw [hut_eq] at hx'_gt
  have hph_match' : 2 * √v' * (-δ) = lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') := by
    have h1 : -δ = gwUhat prob.w hw hA c ut - ut := by dsimp [δ, v, v']; ring
    rw [h1]
    have harg : ∀ t : ℝ,
        Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerYVal t : ℂ))) +
          2 * Complex.arg ((1 + ((c ^ (-2 : ℝ) : ℝ) : ℂ)) * (1 + (Complex.I * (lowerYVal t : ℂ)) ^ 2) /
            (1 + (Complex.I * (lowerYVal t : ℂ)) ^ 2 +
              ((c ^ (-2 : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (lowerYVal t : ℂ)))) =
        lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY t) := fun _ => rfl
    rw [← hut_eq]
    exact hph_match.trans (harg (fX ut))
  have hband_ut : -(chartParams.δ_band * c ^ (2 / 3 : ℝ)) ≤ ut := by
    have h5le : 5 * (gwC1 prob.w hw hA) ^ 2 ≤ chartParams.δ_band := by
      have h1 : gwC1 prob.w hw hA ≤ √(chartParams.δ_band / 10) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq : (gwC1 prob.w hw hA) ^ 2 ≤ chartParams.δ_band / 10 := by
        calc (gwC1 prob.w hw hA) ^ 2 ≤ (√(chartParams.δ_band / 10)) ^ 2 :=
              pow_le_pow_left₀ (gwC1_pos prob.w hw hA).le h1 2
          _ = chartParams.δ_band / 10 := Real.sq_sqrt (by have := chartParams.hδ_band_pos; positivity)
      linarith [chartParams.hδ_band_pos]
    nlinarith only [hut_5c1, h5le, hc23_pos]
  have hcum : 4 / 3 * v' ^ (3 / 2 : ℝ) = 2 * π * c * cumulN x' := by
    have hx_gt : xiStar < √(3 * virasoroDeltaChart c ut / c) := by
      change xiStar < fX ut; rw [hut_eq]; exact hx'_gt
    have := cumulN_eq_four_thirds_ut hc0 hband_ut hut_neg hx_gt
    simpa only [fX, hut_eq, v'] using this
  have hstep3 : |-Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) -
      Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x')| ≤
      2 * c_lo ^ (-(1 / 2 : ℝ)) * M_u ^ 2 * c ^ (-(1 / 2 : ℝ)) := by
    have hsin_neg : Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x') =
        -Real.sin (2 * π * c * cumulN x' - lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x')) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hsin_neg, show -Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) -
        -Real.sin (2 * π * c * cumulN x' - lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x')) =
        -(Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) -
          Real.sin (2 * π * c * cumulN x' - lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x'))) by ring,
      abs_neg]
    have hlip := Real.abs_sin_sub_sin_le (4 / 3 * v ^ (3 / 2 : ℝ))
      (2 * π * c * cumulN x' - lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x'))
    have hdiff_ang : 4 / 3 * v ^ (3 / 2 : ℝ) -
        (2 * π * c * cumulN x' - lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x')) =
        4 / 3 * (v' + δ) ^ (3 / 2 : ℝ) - 4 / 3 * v' ^ (3 / 2 : ℝ) - 2 * √v' * δ := by
      have hv_eq : v = v' + δ := by dsimp [δ]; ring
      rw [hv_eq, ← hcum, ← hph_match']; ring
    rw [hdiff_ang] at hlip
    have htay := rpow_three_halves_taylor_err hv'_pos hδ_half
    have hv'_pow : v' ^ (-(1 / 2 : ℝ)) ≤ c_lo ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc_lo hc12_pos) hv'_ge (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow hc_lo.le hc12_pos.le, ← Real.rpow_mul hc0.le] at h1
      rw [show (1 / 2 : ℝ) * -(1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num] at h1
      exact h1
    have hδ_sq : δ ^ 2 ≤ M_u ^ 2 * c ^ (-(2 / 3 : ℝ)) := by
      have h1 : |δ| ^ 2 ≤ (M_u * c ^ (-(1 / 3 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_bd 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc0.le] at h1
      rw [show -(1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -(2 / 3 : ℝ) by norm_num] at h1
      exact h1
    have hc_exp : c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc |Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) -
            Real.sin (2 * π * c * cumulN x' - lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x'))|
        ≤ 2 * v' ^ (-(1 / 2 : ℝ)) * δ ^ 2 := hlip.trans htay
      _ ≤ 2 * (c_lo ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ))) * (M_u ^ 2 * c ^ (-(2 / 3 : ℝ))) := by gcongr
      _ = 2 * c_lo ^ (-(1 / 2 : ℝ)) * M_u ^ 2 * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ ≤ 2 * c_lo ^ (-(1 / 2 : ℝ)) * M_u ^ 2 * c ^ (-(1 / 2 : ℝ)) := by gcongr
  -- Step 4: Modulus `|lowerWeps (c^{-2}) (lowerY x') - 1| ≤ (3/2) c^{-2} ≤ (3/2) c^{-1/2}`
  have hstep4 : |Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x') -
      lowerSc (GoutWA prob.w (nullAmp prob)) c x'| ≤ (3 / 2 : ℝ) * c ^ (-(1 / 2 : ℝ)) := by
    set a_ut : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ut
    have ha_ut_lt : |a_ut| < min r_x r_y := by
      have h2pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
      have hc_cancel : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
      dsimp [a_ut]
      rw [abs_mul, abs_mul, abs_of_pos h2pos, abs_of_pos (Real.rpow_pos_of_pos hc0 _), abs_of_neg hut_neg]
      have h1 : -ut ≤ c_win * c ^ (2 / 3 : ℝ) := by linarith [hut_mem.1]
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * (-ut)
          ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * (c_win * c ^ (2 / 3 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c_win * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
        _ = a_win := by rw [hc_cancel, mul_one]
        _ < min r_x r_y := ha_win_lt
    obtain ⟨_, _, hx_ut_eq⟩ := hx_match hc2 (ha_ut_lt.trans_le (min_le_left _ _))
    have hx_ut_eq' : (virXPrime (a_ut : ℂ)).re = x' := hx_ut_eq.trans hut_eq
    have hy_le : lowerY x' ≤ 1 / 4 := by
      rw [← hx_ut_eq']
      exact hy_ball (a_ut : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact ha_ut_lt.trans_le (min_le_right _ _))
    have hy_nn : 0 ≤ lowerY x' := (yOfX_mem hx'_gt).1.le
    have hwy : ‖Complex.I * (lowerY x' : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy_nn]
      exact hy_le
    have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
    have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast,
        one_div, inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith only [hc2]
    have hmt := lowerMt_sq_sub_one_bound hε0 hε1 hwy
    have hW_sub : |1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY x')| ≤ 3 / 2 * c ^ (-2 : ℝ) := by
      unfold lowerWeps
      rw [abs_sub_comm]
      have h1 : |‖lowerMt (c ^ (-2 : ℝ)) (Complex.I * (lowerY x' : ℂ))‖ ^ 2 - 1| =
          |‖lowerMt (c ^ (-2 : ℝ)) (Complex.I * (lowerY x' : ℂ)) ^ 2‖ - ‖(1 : ℂ)‖| := by
        rw [norm_pow, norm_one]
      rw [h1]
      exact (abs_norm_sub_norm_le _ _).trans hmt
    unfold lowerSc
    rw [show Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x') -
        lowerWeps (c ^ (-2 : ℝ)) (lowerY x') *
          Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x') =
        (1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY x')) *
          Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x') by ring,
      abs_mul]
    have hsin1 := Real.abs_sin_le_one (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x')
    have hc_m2 : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc |1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY x')| * |Real.sin _|
        ≤ (3 / 2 * c ^ (-2 : ℝ)) * 1 := mul_le_mul hW_sub hsin1 (abs_nonneg _) (by positivity)
      _ = 3 / 2 * c ^ (-2 : ℝ) := mul_one _
      _ ≤ 3 / 2 * c ^ (-(1 / 2 : ℝ)) := by gcongr
  -- Combine Steps 1–4
  have hc23_le : c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have h1' : |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x' -
      fsK (gwUhat prob.w hw hA c ut)| ≤ C_cfu * c ^ (-(1 / 2 : ℝ)) :=
    hstep1.trans (mul_le_mul_of_nonneg_left hc23_le hCcfu)
  have htri1 := abs_sub_le (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x')
    (fsK (gwUhat prob.w hw hA c ut)) (lowerSc (GoutWA prob.w (nullAmp prob)) c x')
  have htri2 := abs_sub_le (fsK (gwUhat prob.w hw hA c ut))
    (-Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) (lowerSc (GoutWA prob.w (nullAmp prob)) c x')
  have htri3 := abs_sub_le (-Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))
    (Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY x') - 2 * π * c * cumulN x'))
    (lowerSc (GoutWA prob.w (nullAmp prob)) c x')
  dsimp [C_tot]; linarith

/-- **Step A6.3b (`generalWeight_kedge_outer_matched`, `cts:Kedge-outer` + `cts:theta-cfu-match`)**:
for every `c_lo > 0`, combining `generalWeight_kedge_matched_window` and
`generalWeight_kedge_outer_of_delta` covers ALL `x' ≥ √(3 * virasoroDeltaChart c (-(c_lo * c^{1/2})) / c)`
with `|gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) x' - lowerSc (GoutWA prob.w (nullAmp prob)) c x'| ≤ C * c^{-1/2}`. -/
theorem generalWeight_kedge_outer_matched (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) :
    ∃ c₀ C : ℝ, 2 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c x' : ℝ}, c₀ ≤ c →
        √(3 * virasoroDeltaChart c (-(c_lo * c ^ (1 / 2 : ℝ))) / c) ≤ x' →
          |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x' -
            lowerSc (GoutWA prob.w (nullAmp prob)) c x'| ≤ C * c ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δ₀, c₁, C₁, hδ₀, hc₁2, hC₁, hwin⟩ := generalWeight_kedge_matched_window prob hw hc_lo
  obtain ⟨c₂, C₂, hc₂1, hC₂, hout⟩ := generalWeight_kedge_outer_of_delta prob hδ₀
  refine ⟨max c₁ (max c₂ 2), max C₁ C₂, (le_max_right c₂ 2).trans (le_max_right _ _),
    hC₁.trans (le_max_left _ _), fun {c x'} hc hx'_lo => ?_⟩
  have hc_1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc_2 : c₂ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc2 : 2 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  rcases le_or_gt x' (xiStar + δ₀) with hle | hgt
  · exact (hwin hc_1 hx'_lo hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg hc0.le _))
  · have hε : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨Real.rpow_pos_of_pos hc0 _, ?_⟩
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast,
        one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
      nlinarith
    have hbd := hout hc_2 hε hgt.le
    change |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x' -
        lowerSc (GoutWA prob.w (nullAmp prob)) c x'| ≤ C₂ / c at hbd
    have hc_inv : c⁻¹ ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one c]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x' -
            lowerSc (GoutWA prob.w (nullAmp prob)) c x'|
        ≤ C₂ * c⁻¹ := by rwa [div_eq_mul_inv] at hbd
      _ ≤ C₂ * c ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ max C₁ C₂ * c ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg hc0.le _)

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_coarse_cfu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_coarse_cfu

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_coarse_cfu_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_coarse_cfu_phi

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_matched_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_matched_window

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_outer_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_kedge_outer_matched
