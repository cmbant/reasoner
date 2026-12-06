module

public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicRosc
public import FormalResearch.ModularBootstrap.GeneralWeight.CoarseCfuOuter
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasFreezeWeps

/-!
# General-Weight Mesoscopic Slit-Phase Window Cancellation (`cts:combined`, Step A7b)

Uses `lowerEc` (`FiveTerm/LowerCombinedEc.lean`), `gwUhat_phase_match` (`GeneralWeight/OuterPhaseChart.lean`),
and `cumulN_eq_four_thirds_ut` (`GeneralWeight/CoarseCfuOuter.lean`) to prove:

* `gw_mesoscopic_slit_window`: for any `prob : FixedWeightProblem` (`hw : 1 ≤ prob.w`) and
  `R ∈ MesoscopicRadiusRange c`,
  `|∫_{Δ_c(0)}^{Δ_c(φ_c(-R))} dm * lowerSc + ∫_0^R Re f(-v) sin(4/3 v^{3/2}) dv| ≤ C (c^{-11/12} η_R + c^{-2})`.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set intervalIntegral Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.SignUncertainty FormalResearch.HalfDiscCauchy

noncomputable section

private lemma gw_lowerEc_ofReal_nonneg_im {phi : ℝ → ℂ → ℂ} {c x : ℝ}
    (him : (phi c (x : ℂ)).im = 0) (hre : 0 ≤ (phi c (x : ℂ)).re) :
    (Complex.exp (lowerEc phi c (x : ℂ))).im = 0 := by
  set ut : ℝ := (phi c (x : ℂ)).re
  have hφ : phi c (x : ℂ) = (ut : ℂ) := Complex.ext rfl him
  have hec : lowerEc phi c (x : ℂ) = (((4 / 3 * ut * √ut + 2 * √ut * (x - ut) : ℝ)) : ℂ) := by
    unfold lowerEc; rw [hφ, airyUpSqrt_ofReal_nonneg hre]; push_cast; ring
  rw [hec, ← Complex.ofReal_exp, Complex.ofReal_im]

private lemma gw_lowerEc_ofReal_neg_sin (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {c u ut : ℝ} (hc2 : 2 ≤ c)
    (hut_lo : -(5 * (gwC1 prob.w hw (jetAmplitude_nullAmp prob)) ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut)
    (hut_neg : ut < 0)
    (hu_eq : gwUhat prob.w hw (jetAmplitude_nullAmp prob) c ut = u) :
    let _hA := jetAmplitude_nullAmp prob
    let Gout := GoutWA prob.w (nullAmp prob)
    let x := √(3 * virasoroDeltaChart c ut / c)
    (Complex.exp ((4 / 3 : ℂ) * (ut : ℂ) * airyUpSqrt (ut : ℂ) +
      2 * airyUpSqrt (ut : ℂ) * ((u : ℂ) - (ut : ℂ)))).im =
      Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) - 2 * π * c * cumulN x) := by
  intro hA Gout x
  have hc0 : 0 < c := by linarith only [hc2]
  have hv_pos : 0 < -ut := by linarith only [hut_neg]
  have hsqrt : airyUpSqrt (ut : ℂ) = ((√(-ut) : ℝ) : ℂ) * I := by
    simpa only [neg_neg] using airyUpSqrt_ofReal_neg hv_pos
  rw [hsqrt]
  have hexp_eq : (4 / 3 : ℂ) * (ut : ℂ) * (((√(-ut) : ℝ) : ℂ) * I) +
      2 * (((√(-ut) : ℝ) : ℂ) * I) * ((u : ℂ) - (ut : ℂ)) =
      (((2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * I) := by
    have hpow : -ut * √(-ut) = (-ut) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc -ut * (-ut) ^ (1 / 2 : ℝ) = (-ut) ^ (1 : ℝ) * (-ut) ^ (1 / 2 : ℝ) := by simp
        _ = (-ut) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hv_pos 1 (1 / 2)).symm
        _ = (-ut) ^ (3 / 2 : ℝ) := by norm_num
    have hpowC : ((ut : ℂ) * ((√(-ut) : ℝ) : ℂ)) = -(((-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show ut * √(-ut) = -(-ut * √(-ut)) by ring, hpow, Complex.ofReal_neg]
    calc (4 / 3 : ℂ) * (ut : ℂ) * (((√(-ut) : ℝ) : ℂ) * I) +
          2 * (((√(-ut) : ℝ) : ℂ) * I) * ((u : ℂ) - (ut : ℂ))
        = (4 / 3 : ℂ) * ((ut : ℂ) * ((√(-ut) : ℝ) : ℂ)) * I +
            2 * ((√(-ut) : ℝ) : ℂ) * ((u : ℂ) - (ut : ℂ)) * I := by ring
      _ = (-(4 / 3 : ℂ) * (((-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) +
            2 * ((√(-ut) : ℝ) : ℂ) * ((u : ℂ) - (ut : ℂ))) * I := by rw [hpowC]; ring
      _ = (((2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * I) := by
          push_cast; ring
  have him : (Complex.exp (((2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * I)).im =
      Real.sin (2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hexp_eq, him]
  have hpm := gwUhat_phase_match prob.w hw hA hc2 hut_lo hut_neg
  have hth_eq : 2 * √(-ut) * (u - ut) = lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) := by
    rw [← hu_eq]
    unfold lowerThetaEps lowerMt lowerY
    exact hpm.2.2
  have hu_band : -(FiveTerm.chartParams.δ_band * c ^ (2 / 3 : ℝ)) ≤ ut := by
    have h1 : 5 * (gwC1 prob.w hw hA) ^ 2 ≤ FiveTerm.chartParams.δ_band := by
      have h2 : gwC1 prob.w hw hA ≤ √(FiveTerm.chartParams.δ_band / 10) := by
        unfold gwC1
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hsq : (gwC1 prob.w hw hA) ^ 2 ≤ FiveTerm.chartParams.δ_band / 10 :=
        (pow_le_pow_left₀ (gwC1_pos prob.w hw hA).le h2 2).trans_eq
          (Real.sq_sqrt (div_nonneg FiveTerm.chartParams.hδ_band_pos.le (by norm_num)))
      linarith [FiveTerm.chartParams.hδ_band_pos]
    have hc23 : 0 ≤ c ^ (2 / 3 : ℝ) := Real.rpow_nonneg hc0.le _
    nlinarith
  have hcum_eq : 4 / 3 * (-ut) ^ (3 / 2 : ℝ) = 2 * π * c * cumulN x :=
    cumulN_eq_four_thirds_ut hc0 hu_band hut_neg hpm.1
  rw [hth_eq, hcum_eq]

/-- Continuity of `lowerSc (GoutWA w A) c` on `[xiStar, X_hi]` when `lowerY X_hi` is small enough
that `GoutWA (I * y)` stays in the open right half-plane. -/
lemma continuousOn_lowerSc_near_xiStar (prob : FixedWeightProblem) :
    ∃ δ_x > 0, ∀ {c : ℝ}, 2 ≤ c →
      ContinuousOn (lowerSc (GoutWA prob.w (nullAmp prob)) c) (Icc xiStar (xiStar + δ_x)) := by
  have hA := jetAmplitude_nullAmp prob
  have hG_Ioo : ContinuousOn (fun y : ℝ => GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) (Ioo (-1) 1) :=
    (goutWA_cont prob.w hA).comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun y hy => slit_I_mul_mem_diff hy
  have hG0 : GoutWA prob.w (nullAmp prob) 0 = 1 := goutWA_zero prob.w hA
  have hcont_y : ContinuousOn lowerY (Ici xiStar) := by
    unfold lowerY
    refine Real.continuous_sqrt.comp_continuousOn ?_
    refine ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const).continuousOn
      fun x _ => by positivity [Real.cosh_pos (π * x)]
  have hy_at : ContinuousAt lowerY xiStar := by
    unfold lowerY
    exact Real.continuous_sqrt.continuousAt.comp
      (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousAt.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const).continuousAt
        (by positivity [Real.cosh_pos (π * xiStar)]))
  have hy0 : lowerY xiStar = 0 := by
    unfold lowerY; rw [FiveTerm.cosh_pi_xiStar, sub_self, zero_div, Real.sqrt_zero]
  have hG_at0 : ContinuousAt (fun y : ℝ => GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) 0 :=
    hG_Ioo.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hcont_re : ContinuousAt (fun x : ℝ => (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))).re) xiStar :=
    Complex.continuous_re.continuousAt.comp (hG_at0.comp_of_eq hy_at hy0)
  have hre0 : 0 < (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY xiStar : ℂ))).re := by
    simp [hy0, hG0]
  have hy_lt_half : ∀ᶠ x : ℝ in 𝓝 xiStar, lowerY x < 1 / 2 :=
    hy_at.eventually (isOpen_Iio.mem_nhds (by rw [hy0]; norm_num))
  have hev : ∀ᶠ x : ℝ in 𝓝 xiStar,
      0 < (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))).re ∧ lowerY x < 1 / 2 :=
    (hcont_re.eventually (isOpen_Ioi.mem_nhds hre0)).and hy_lt_half
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r / 2, half_pos hr_pos, fun {c} hc2 => ?_⟩
  have hc0 : 0 < c := by linarith
  set ε : ℝ := c ^ (-2 : ℝ)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hc0 _
  have hsub_ball : ∀ x ∈ Icc xiStar (xiStar + r / 2),
      0 < (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))).re ∧ lowerY x < 1 / 2 := fun x hx =>
    hr x (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
  have hy_c : ContinuousOn lowerY (Icc xiStar (xiStar + r / 2)) := hcont_y.mono fun _ hx => hx.1
  have hmt_c : ContinuousOn (fun x : ℝ => lowerMt ε (Complex.I * (lowerY x : ℂ))) (Icc xiStar (xiStar + r / 2)) := by
    unfold lowerMt
    refine (continuousOn_const.mul (continuousOn_const.add ((continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hy_c)).pow 2))).div
      ((continuousOn_const.add ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hy_c)).pow 2)).add
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn hy_c))))) fun x hx => ?_
    intro h0
    have hy_lt : lowerY x < 1 / 2 := (hsub_ball x hx).2
    have hy_nn : 0 ≤ lowerY x := Real.sqrt_nonneg _
    have h2 : (1 : ℂ) + (Complex.I * (lowerY x : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (lowerY x : ℂ)) =
        ((1 - lowerY x ^ 2 + ε : ℝ) : ℂ) + ((ε * lowerY x : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [h2] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
    have hysq : lowerY x ^ 2 < 1 / 4 := by nlinarith
    linarith
  have hmt_re_pos : ∀ x ∈ Icc xiStar (xiStar + r / 2), 0 < (lowerMt ε (Complex.I * (lowerY x : ℂ))).re := fun x hx => by
    have hy_lt : lowerY x < 1 / 2 := (hsub_ball x hx).2
    have hy_nn : 0 ≤ lowerY x := Real.sqrt_nonneg _
    unfold lowerMt
    set y := lowerY x
    have h1 : (1 + (ε : ℂ)) * (1 + (Complex.I * (y : ℂ)) ^ 2) = (((1 + ε) * (1 - y ^ 2) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have h2 : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
        ((1 - y ^ 2 + ε : ℝ) : ℂ) + ((ε * y : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [h1, h2, Complex.div_re]
    have hysq : y ^ 2 < 1 / 4 := by nlinarith
    have hnum_pos : 0 < (1 + ε) * (1 - y ^ 2) := mul_pos (by linarith) (by linarith)
    have hden_re : 0 < 1 - y ^ 2 + ε := by linarith
    have hns_pos : 0 < Complex.normSq (((1 - y ^ 2 + ε : ℝ) : ℂ) + ((ε * y : ℝ) : ℂ) * Complex.I) :=
      Complex.normSq_pos.mpr fun h => by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
        linarith
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_div]
    exact div_pos (mul_pos hnum_pos hden_re) hns_pos
  have hG_c : ContinuousOn (fun x : ℝ => GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ)))
      (Icc xiStar (xiStar + r / 2)) :=
    hG_Ioo.comp hy_c fun x hx => ⟨by have : 0 ≤ lowerY x := Real.sqrt_nonneg _; linarith,
      by linarith [(hsub_ball x hx).2]⟩
  have hW_c : ContinuousOn (fun x : ℝ => lowerWeps ε (lowerY x)) (Icc xiStar (xiStar + r / 2)) :=
    (hmt_c.norm).pow 2
  have hth_c : ContinuousOn (fun x : ℝ => lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x))
      (Icc xiStar (xiStar + r / 2)) := by
    unfold lowerThetaEps
    have h1 : ContinuousOn (fun x : ℝ => Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))))
        (Icc xiStar (xiStar + r / 2)) := fun x hx =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hsub_ball x hx).1))) (hG_c x hx)
    have h2 : ContinuousOn (fun x : ℝ => Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))))
        (Icc xiStar (xiStar + r / 2)) := fun x hx =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hmt_re_pos x hx)))) (hmt_c x hx)
    exact h1.add (continuousOn_const.mul h2)
  have hcum_c : ContinuousOn cumulN (Icc xiStar (xiStar + r / 2)) :=
    continuousOn_cumulN.mono fun _ hx => hx.1
  unfold lowerSc
  exact hW_c.mul (Real.continuous_sin.comp_continuousOn (hth_c.sub (continuousOn_const.mul hcum_c)))

set_option maxHeartbeats 800000 in
/-- **Step A7b (`gw_mesoscopic_slit_window`, `cts:combined` window cancellation)**:
for `prob : FixedWeightProblem` (`hw : 1 ≤ prob.w`) and `R ∈ MesoscopicRadiusRange c`,
`|∫_{Δ_c(0)}^{Δ_c(φ_c(-R))} dm * lowerSc + ∫_0^R Re f(-v) sin(4/3 v^{3/2}) dv| ≤ C (c^{-11/12} η_R + c^{-2})`. -/
theorem gw_mesoscopic_slit_window (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let Gout := GoutWA prob.w (nullAmp prob)
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |(∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
              (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                lowerSc Gout c (√(3 * t / c))) +
            ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
            C * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R + c ^ (-2 : ℝ)) := by
  intro Gout hA phi
  obtain ⟨cc_h, Cφ, hcc10, hCφ, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_cov, _, hCov⟩ := gw_window_cov prob hw
  obtain ⟨cc_ch, C_ch, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  obtain ⟨δ_x, hδx_pos, hSc_cont⟩ := continuousOn_lowerSc_near_xiStar prob
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  let c1 := gwC1 prob.w hw hA
  have hc1_pos : 0 < c1 := gwC1_pos prob.w hw hA
  set δ_win : ℝ := min δ_x 1
  have hδw_pos : 0 < δ_win := lt_min hδx_pos zero_lt_one
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ cc_cov ≤ c ∧ cc_ch ≤ c ∧ Q.cQ ≤ c ∧ 10000 ≤ c ∧
      4 ≤ c ^ (1 / 2 : ℝ) / 100 ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 ∧
      4 * (c ^ (1 / 2 : ℝ) / 100) ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ 5 * c1 ^ 2 * c ^ (2 / 3 : ℝ) ∧
      3 * virasoroDeltaChart c (-((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)) / c ≤ (xiStar + δ_win) ^ 2 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hΔ_lim : Tendsto (fun c : ℝ =>
        3 * virasoroDeltaChart c (-((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)) / c) atTop (𝓝 (xiStar ^ 2)) := by
      have hm16 : Tendsto (fun c : ℝ => c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      have hlim0 : Tendsto (fun c : ℝ =>
          3 * (cStar * (c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1)) +
            ConcreteBootstrap.chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun c : ℝ => c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [zero_mul] using hm16.mul_const _
        have h2 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).mul_const _
        have h1' : Tendsto (fun c : ℝ => cStar * (c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1))) atTop (𝓝 0) := by
          simpa only [mul_zero] using h1.const_mul cStar
        have h2' : Tendsto (fun c : ℝ => ConcreteBootstrap.chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
          simpa only [mul_zero] using h2.const_mul ConcreteBootstrap.chartParams.C_xi
        have h12' : Tendsto (fun c : ℝ => cStar * (c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1)) +
            ConcreteBootstrap.chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
          simpa only [add_zero] using h1'.add h2'
        simpa only [mul_zero] using h12'.const_mul 3
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨c_e, hc_e⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
      obtain ⟨c_a, hc_a⟩ := (h16.eventually_ge_atTop (1 / virasoroBV ^ 2)).exists_forall_of_atTop
      refine ⟨max (max c_e c_a) 10000, fun c hc => ?_⟩
      have hc10 : 10000 ≤ c := (le_max_right _ _).trans hc
      have hc0 : 0 < c := by linarith
      have hc1 : 1 ≤ c := by linarith
      set u : ℝ := -((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)
      have hu_abs : |u| ≤ virasoroAC c ^ 2 := by
        rw [abs_neg, abs_of_pos (by positivity), virasoroAC_sq c hc0.le]
        have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add hc0]; norm_num
        rw [hrp23]
        have h1 : 1 / virasoroBV ^ 2 ≤ c ^ (1 / 6 : ℝ) := hc_a c ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
        have hbv : 0 < virasoroBV ^ 2 := sq_pos_of_pos virasoroBV_pos
        have h2 : 1 ≤ virasoroBV ^ 2 * c ^ (1 / 6 : ℝ) := by have := (div_le_iff₀ hbv).mp h1; linarith
        have hc12 : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
        nlinarith
      have herr := virasoro_deltaChart_err hc0 hu_abs
      have hxi : 3 * xiBar = xiStar ^ 2 := by unfold xiBar; ring
      have hdist : |3 * virasoroDeltaChart c u / c - xiStar ^ 2| ≤
          3 * (cStar * (c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1)) +
            ConcreteBootstrap.chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2)) := by
        have hdiv : 3 * virasoroDeltaChart c u / c - xiStar ^ 2 =
            3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)) +
            3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u) := by
          have hrp : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
          rw [← hxi, ← hrp]; field_simp [hc0.ne']; ring
        rw [hdiv]
        have h1 : |3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u))| ≤
            3 * ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2 := by
          rw [abs_mul, abs_of_pos (by positivity)]
          have hu_le : -u ≤ ((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ) := by
            dsimp [u]; have : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num); linarith
          have hneg_u_nn : 0 ≤ -u := by dsimp [u]; linarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
          have hu2 : u ^ 2 ≤ ((9 / 400 : ℝ) + 1) ^ 2 * c := by
            have hsq : (-u) ^ 2 ≤ (((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hneg_u_nn hu_le 2
            have hc12sq : (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
            rw [neg_sq, mul_pow, hc12sq] at hsq; exact hsq
          have h3 : (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u ^ 2) ≤
              (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) ^ 2 * c)) := by
            gcongr; exact mul_nonneg ConcreteBootstrap.chartParams.hCxi_nn (Real.rpow_nonneg hc0.le _)
          have h4 : (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) ^ 2 * c)) =
              3 * ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2 := by
            field_simp [hc0.ne']
          exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans (h3.trans_eq h4)
        have h2 : |3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u)| ≤
            3 * cStar * c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1) := by
          have hu_le : -u ≤ ((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ) := by
            dsimp [u]; have : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num); linarith
          have hneg_u_nn : 0 ≤ -u := by dsimp [u]; linarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
          rw [abs_of_nonneg (by have := cStar_pos; positivity)]
          have hrp : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 2 : ℝ) = c ^ (-(1 / 6 : ℝ)) := by
            rw [← Real.rpow_add hc0]; norm_num
          calc 3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u)
              ≤ 3 * cStar * c ^ (-(2 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ)) := by
                have := cStar_pos; gcongr
            _ = 3 * cStar * (c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 2 : ℝ)) * ((9 / 400 : ℝ) + 1) := by ring
            _ = 3 * cStar * c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1) := by rw [hrp]
        have htri := abs_add_le
          (3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)))
          (3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u))
        linarith
      have hce_lt := hc_e c ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := cStar_pos; have := ConcreteBootstrap.chartParams.hCxi_nn; positivity)] at hce_lt
      rw [Real.dist_eq]; linarith
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop cc_cov, eventually_ge_atTop cc_ch,
      eventually_ge_atTop Q.cQ, eventually_ge_atTop (10000 : ℝ),
      h12.eventually_ge_atTop 4,
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h16.eventually_ge_atTop (max (1 / Q.bV ^ 2) (1 / (2 * c1 ^ 2))),
      hΔ_lim.eventually (Iic_mem_nhds (show xiStar ^ 2 < (xiStar + δ_win) ^ 2 by nlinarith [xiStar_pos, hδw_pos]))] with
        c h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hQA : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have hb : 0 < Q.bV ^ 2 := sq_pos_of_pos Q.bV_pos
      have h10 : 1 ≤ Q.bV ^ 2 * c ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_left _ _).trans h8); linarith
      have hc12 : 400 ≤ c ^ (1 / 2 : ℝ) := by linarith
      nlinarith
    have h5c1 : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ 5 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      rw [hrp23]
      have hb : 0 < 2 * c1 ^ 2 := by positivity
      have h10 : 1 ≤ 2 * c1 ^ 2 * c ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h8); linarith
      have hc12 : 400 ≤ c ^ (1 / 2 : ℝ) := by linarith
      nlinarith
    have hsq1 : 4 * (c ^ (1 / 2 : ℝ) / 100) ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
      have hp1 : (c ^ (1 / 2 : ℝ) / 100) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hp2 : (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 / 4 := by
        nlinarith [h7, mul_nonneg hCφ (Real.rpow_nonneg hc0.le (-(1 / 3 : ℝ)))]
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ c ^ (1 / 2 : ℝ) / 100) (-(1 / 2 : ℝ))]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hsq1, hQA, h5c1, h9⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_tot : ℝ := max (80 * Cφ ^ 2) (4 / slitA (xiStar + δ_win) ^ 2)
  refine ⟨max cc 10000, C_tot, le_max_right _ _, by dsimp [C_tot]; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hc_cov, hc_ch, hcQ, hc10, hR4_bd, hCφ_half, hsq_bd, hQA_bd, h5c1_bd, hXhi_bd⟩ :=
    hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc2 : 2 ≤ c := by linarith
  have hR4 : 4 ≤ R := hR4_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨_, ⟨R', hRR', hR'_rmax, _, hf_diff, _, hf_real, hφ_cl_R, hφ_R⟩, hL1⟩ :=
    hHolo hc_h hwf hR
  obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, hφ_im, -, hφ_uhat, -⟩ := hch c hc_ch
  have hR_rho : R < ρ := hRR'.trans (hR'_rmax.trans_lt hρ_gt)
  -- Step 1: Half-disc Cauchy bound for `K(u) = exp(lowerEc phi c u) - airyUpE u`
  have hEc_hc := lowerEc_holo_cont hR0.le hR_rho hφ_diff
    (fun x hx => (hφ_R x hx).1) (fun z hz => (hφ_cl_R z hz).2)
  have hK_cont : ContinuousOn (fun u => Complex.exp (lowerEc phi c u) - airyUpE u) (closedHalfDisc R) :=
    (Complex.continuous_exp.comp_continuousOn hEc_hc.1).sub
      (continuousOn_airyUpE.mono fun _ hu => hu.2)
  have hK_diff : DifferentiableOn ℂ (fun u => Complex.exp (lowerEc phi c u) - airyUpE u) (openHalfDisc R) :=
    hEc_hc.2.cexp.sub fun _ hu => (differentiableAt_airyUpE hu.2).differentiableWithinAt
  have hstep : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ R / 4 := by linarith
  have hsq : 4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
    have h1 : R ^ (-(1 / 2 : ℝ)) ≤ (c ^ (1 / 2 : ℝ) / 100) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR.1 (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg _)).trans hsq_bd
  have hcirc := exp_lowerEc_sub_airyUpE_circle_bound hR4 hR_rho hφ_diff
    (fun x hx => (hφ_R x hx).1) (fun z hz => (hφ_cl_R z hz).1) (fun z hz => (hφ_cl_R z hz).2) hstep hsq
  have h_hd := halfDisc_im_bound hR0 hRR' (by positivity) hf_diff
    (fun x hx => hf_real x (hx.trans hRR'.le)) hK_cont hK_diff hcirc
  have hF_re_c : ContinuousOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hEc_im_c : ContinuousOn (fun x : ℝ => (Complex.exp (lowerEc phi c (x : ℂ))).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_exp.comp_continuousOn hEc_hc.1).comp Complex.continuous_ofReal.continuousOn
        fun x hx => ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx, by simp⟩)
  have hE_im_c : ContinuousOn (fun x : ℝ => (airyUpE (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn
      fun _ _ => by simp)
  have hK_split : (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re *
      (Complex.exp (lowerEc phi c (x : ℂ)) - airyUpE (x : ℂ)).im) =
      (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im) +
      (∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
    have h1 : (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re *
          (Complex.exp (lowerEc phi c (x : ℂ)) - airyUpE (x : ℂ)).im) =
        (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im) -
        (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * (airyUpE (x : ℂ)).im) := by
      have hiEc : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im) volume (-R) R :=
        (hF_re_c.mul hEc_im_c).intervalIntegrable_of_Icc (by linarith)
      have hiE : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * (airyUpE (x : ℂ)).im) volume (-R) R :=
        (hF_re_c.mul hE_im_c).intervalIntegrable_of_Icc (by linarith)
      rw [← intervalIntegral.integral_sub hiEc hiE]
      refine intervalIntegral.integral_congr fun x _ => by simp [Complex.sub_im]; ring
    rw [h1, airyUpE_pairing_eq hR0 hF_re_c]; ring
  rw [hK_split] at h_hd
  -- Step 2: Find the unique zero `x₀ ∈ (-R, R)` of `phiR x = (phi c x).re`
  let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
  have hphiR_cont : ContinuousOn phiR (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
  have hphiR_neg : phiR (-R) < 0 := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
    dsimp [phiR]; linarith
  have hphiR_pos : 0 < phiR R := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1
    dsimp [phiR]; linarith
  obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ :=
    intermediate_value_Icc (by linarith : -R ≤ R) hphiR_cont ⟨hphiR_neg.le, hphiR_pos.le⟩
  have hphiR_mono : StrictMonoOn phiR (Icc (-R) R) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_cont fun x hx => ?_
    have hx_in : x ∈ Icc (-R) R := interior_subset hx
    have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx_in).trans_lt hR_rho)))).hasDerivAt
    have hdR : HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
    rw [hdR.deriv]
    linarith [(hφ_R x (abs_le.mpr hx_in)).2.2.2.1]
  have hi_tot : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re *
      (Complex.exp (lowerEc phi c (x : ℂ))).im) volume (-R) R :=
    (hF_re_c.mul hEc_im_c).intervalIntegrable_of_Icc (by linarith)
  have hx₀_uIcc : x₀ ∈ uIcc (-R) R := by rwa [uIcc_of_le (by linarith)]
  have hEc_split := intervalIntegral.integral_add_adjacent_intervals
    (hi_tot.mono_set (uIcc_subset_uIcc_left hx₀_uIcc))
    (hi_tot.mono_set (uIcc_subset_uIcc_right hx₀_uIcc))
  have hEc_right : ∫ x in x₀..R, (lowerF prob phi c g (x : ℂ)).re *
      (Complex.exp (lowerEc phi c (x : ℂ))).im = 0 := by
    have h0 : EqOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im)
        (fun _ => 0) (uIcc x₀ R) := fun x hx => by
      rw [uIcc_of_le hx₀_Icc.2] at hx
      have hx_R : |x| ≤ R := abs_le.mpr ⟨hx₀_Icc.1.trans hx.1, hx.2⟩
      have hre_nn : 0 ≤ phiR x := by
        rw [← hx₀_zero]
        exact hphiR_mono.monotoneOn hx₀_Icc ⟨hx₀_Icc.1.trans hx.1, hx.2⟩ hx.1
      dsimp only
      rw [gw_lowerEc_ofReal_nonneg_im (hφ_R x hx_R).1 hre_nn, mul_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hEc_eq_left : (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re *
      (Complex.exp (lowerEc phi c (x : ℂ))).im) =
      ∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im := by
    rw [← hEc_split, hEc_right, add_zero]
  -- Step 3: Change of variables on `[-R, x₀]` for `Y_win` and compare with `exp(lowerEc).im`
  have hphiR_mR_lo : -((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) ≤ phiR (-R) := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).1
    change -((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) ≤ (phi c ((-R : ℝ) : ℂ)).re
    linarith [hR.2, hCφ_half]
  have hx_map_Icc : ∀ t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))),
      √(3 * t / c) ∈ Icc xiStar (xiStar + δ_win) := fun t ht => by
    have hΔ0 : virasoroDeltaChart c 0 = xiBar * c := virasoroDeltaChart_zero
    have hxiBar : xiBar = xiStar ^ 2 / 3 := rfl
    have hlo : xiStar ≤ √(3 * t / c) := by
      have ht_nn : 0 ≤ t := by have := ht.1; rw [hΔ0, hxiBar] at this; nlinarith [sq_nonneg xiStar]
      rw [Real.le_sqrt xiStar_pos.le (by positivity), le_div_iff₀ hc0]
      rw [hΔ0, hxiBar] at ht; linarith [ht.1]
    have hA2_lo : -((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
      have hQA_le : Q.AC c ^ 2 ≤ virasoroAC c ^ 2 := Q.AC_sq_le_virasoro hc0.le
      constructor <;> linarith [hQA_bd, hQA_le, hR4_bd, hR.2]
    have hA2_mR : phiR (-R) ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
      have h1 := (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.2.1
      have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
      exact abs_le.mp (by linarith)
    have hΔ_le : virasoroDeltaChart c (phiR (-R)) ≤
        virasoroDeltaChart c (-((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)) :=
      (virasoroDeltaChart_strictAnti hc0).antitoneOn hA2_lo hA2_mR hphiR_mR_lo
    have hhi : √(3 * t / c) ≤ xiStar + δ_win := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith [xiStar_pos, hδw_pos], ?_⟩
      calc 3 * t / c ≤ 3 * virasoroDeltaChart c (phiR (-R)) / c := by gcongr; exact ht.2
        _ ≤ 3 * virasoroDeltaChart c (-((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)) / c := by gcongr
        _ ≤ (xiStar + δ_win) ^ 2 := hXhi_bd
    exact ⟨hlo, hhi⟩
  have hSc_t_cont : ContinuousOn (fun t : ℝ => lowerSc Gout c (√(3 * t / c)))
      (Icc (virasoroDeltaChart c (phiR x₀)) (virasoroDeltaChart c (phiR (-R)))) := by
    rw [hx₀_zero]
    refine (hSc_cont hc2).mono (Icc_subset_Icc_right (by linarith [min_le_left δ_x 1])) |>.comp
      (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun t ht => hx_map_Icc t ht
  have hcov_win := hCov hc_cov hwf hR le_rfl hx₀_Icc.1 hx₀_Icc.2 hSc_t_cont
  change ∫ t in (virasoroDeltaChart c (phiR x₀))..(virasoroDeltaChart c (phiR (-R))),
      (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * lowerSc Gout c (√(3 * t / c)) =
    ∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re *
      lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c)) at hcov_win
  rw [hx₀_zero] at hcov_win
  -- Compare `lowerSc (√(3 Δ_c(phiR x) / c))` with `(exp(lowerEc phi c x)).im` on `[-R, x₀]`
  have hpt_diff : ∀ x ∈ Icc (-R) x₀,
      |lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c)) -
        (Complex.exp (lowerEc phi c (x : ℂ))).im| ≤
        (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) := fun x hx => by
    have hx_R : |x| ≤ R := abs_le.mpr ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · -- At `x = x₀`, `phiR x₀ = 0`, both terms vanish!
      rw [hx₀_zero, virasoroDeltaChart_zero]
      have hx_eq : √(3 * (xiBar * c) / c) = xiStar := by
        have : 3 * (xiBar * c) / c = xiStar ^ 2 := by unfold xiBar; field_simp [hc0.ne']
        rw [this, Real.sqrt_sq xiStar_pos.le]
      have hy0 : lowerY xiStar = 0 := by
        unfold lowerY; rw [FiveTerm.cosh_pi_xiStar, sub_self, zero_div, Real.sqrt_zero]
      have hsc0 : lowerSc Gout c xiStar = 0 := by
        unfold lowerSc lowerThetaEps lowerMt
        rw [hy0, cumulN_xiStar]
        simp only [Complex.ofReal_zero, mul_zero, zero_pow two_ne_zero, add_zero, mul_one, sub_zero]
        have hne : (1 : ℂ) + ((c ^ (-2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
          rw [show (1 : ℂ) + ((c ^ (-2 : ℝ) : ℝ) : ℂ) = ((1 + c ^ (-2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
          exact Complex.ofReal_ne_zero.mpr (by positivity)
        dsimp only [Gout]
        rw [goutWA_zero prob.w hA, Complex.arg_one, div_self hne, Complex.arg_one, mul_zero,
          add_zero, Real.sin_zero, mul_zero]
      rw [hx_eq, hsc0, gw_lowerEc_ofReal_nonneg_im (hφ_R x hx_R).1 (by dsimp [phiR] at hx₀_zero; linarith),
        sub_zero, abs_zero]
      have := slitA_pos (xiStar + δ_win); positivity
    · have hut_neg : phiR x < 0 := by
        rw [← hx₀_zero]; exact hphiR_mono ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx_lt
      have hut_lo : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ phiR x := by
        have h1 : phiR (-R) ≤ phiR x :=
          hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1
        linarith [hphiR_mR_lo, h5c1_bd]
      have hu_eq : gwUhat prob.w hw hA c (phiR x) = x :=
        hφ_uhat x (hx_R.trans (hRR'.le.trans hR'_rmax))
      have hφ_eq : phi c (x : ℂ) = ((phiR x : ℝ) : ℂ) := Complex.ext rfl (hφ_R x hx_R).1
      have hec_eq : (Complex.exp (lowerEc phi c (x : ℂ))).im =
          Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c))) -
            2 * π * c * cumulN (√(3 * virasoroDeltaChart c (phiR x) / c))) := by
        unfold lowerEc
        rw [hφ_eq]
        exact gw_lowerEc_ofReal_neg_sin prob hw hc2 hut_lo hut_neg hu_eq
      rw [hec_eq]
      unfold lowerSc
      have hfac : lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c))) *
            Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c))) -
              2 * π * c * cumulN (√(3 * virasoroDeltaChart c (phiR x) / c))) -
          Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c))) -
            2 * π * c * cumulN (√(3 * virasoroDeltaChart c (phiR x) / c))) =
          -(1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c)))) *
            Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c))) -
              2 * π * c * cumulN (√(3 * virasoroDeltaChart c (phiR x) / c))) := by ring
      rw [hfac, abs_mul, abs_neg]
      have hx_mem : √(3 * virasoroDeltaChart c (phiR x) / c) ∈ Icc xiStar (xiStar + δ_win) := by
        refine hx_map_Icc (virasoroDeltaChart c (phiR x)) ?_
        have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy => by
          have := (hφ_R y (abs_le.mpr hy)).2.2.1
          exact abs_le.mp (by linarith [sq_nonneg (virasoroAC c)])
        refine ⟨?_, ?_⟩
        · rw [← hx₀_zero]
          exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
            (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hA2_mem x₀ hx₀_Icc)
            (hphiR_mono.monotoneOn ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx.2)
        · exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩)
            (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩
              ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1)
      calc |1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * virasoroDeltaChart c (phiR x) / c)))| *
            |Real.sin _|
          ≤ ((4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ)) * 1 :=
            mul_le_mul (one_sub_lowerWeps_le hc2 hx_mem.1 hx_mem.2) (Real.abs_sin_le_one _)
              (abs_nonneg _) (by have := slitA_pos (xiStar + δ_win); positivity)
        _ = (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) := mul_one _
  have hSc_x_cont : ContinuousOn (fun x : ℝ => lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c)))
      (Icc (-R) x₀) := by
    have hΔ_c : ContinuousOn (fun x : ℝ => virasoroDeltaChart c (phiR x)) (Icc (-R) x₀) := by
      have hdom := virasoroAC_sq_lt_domain hc0
      have hΔC_c : ContinuousOn (fun u : ℝ => (virasoroDeltaChartC c (u : ℂ)).re)
          (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
        Complex.continuous_re.comp_continuousOn ((virasoroDeltaChartC_analyticOnNhd hc0).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun u hu => mem_ball_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hdom))
      have hΔR_c : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
        hΔC_c.congr fun u hu => by dsimp only; rw [virasoroDeltaChartC_ofReal hc0 (abs_le.mpr hu), Complex.ofReal_re]
      exact hΔR_c.comp (hphiR_cont.mono (Icc_subset_Icc_right hx₀_Icc.2)) fun x hx =>
        abs_le.mp (by have := (hφ_R x (abs_le.mpr ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
    refine hSc_t_cont.comp hΔ_c fun x hx => ?_
    rw [hx₀_zero]
    have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
      abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
    refine ⟨?_, ?_⟩
    · rw [← hx₀_zero]
      exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
        (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hA2_mem x₀ hx₀_Icc)
        (hphiR_mono.monotoneOn ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx.2)
    · exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩)
        (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩
          ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1)
  have hWeps_err : |(∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re *
      lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c))) -
      (∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im)| ≤
      (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) := by
    have hi1 : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re *
        lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c))) volume (-R) x₀ :=
      ((hF_re_c.mono (Icc_subset_Icc_right hx₀_Icc.2)).mul hSc_x_cont).intervalIntegrable_of_Icc hx₀_Icc.1
    have hi2 : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re *
        (Complex.exp (lowerEc phi c (x : ℂ))).im) volume (-R) x₀ :=
      ((hF_re_c.mono (Icc_subset_Icc_right hx₀_Icc.2)).mul
        (hEc_im_c.mono (Icc_subset_Icc_right hx₀_Icc.2))).intervalIntegrable_of_Icc hx₀_Icc.1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs hx₀_Icc.1).trans ?_
    have hcont_norm : ContinuousOn (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) (Icc (-R) R) :=
      continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
    have hmono := intervalIntegral.integral_mono_on hx₀_Icc.1 (hi1.sub hi2).abs
      ((continuousOn_const.mul (hcont_norm.mono (Icc_subset_Icc_right hx₀_Icc.2))).intervalIntegrable_of_Icc hx₀_Icc.1)
      (fun x hx => by
        rw [show (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c)) -
            (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im =
          (lowerF prob phi c g (x : ℂ)).re * (lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c)) -
            (Complex.exp (lowerEc phi c (x : ℂ))).im) by ring, abs_mul, mul_comm]
        exact mul_le_mul (hpt_diff x hx) (Complex.abs_re_le_norm _) (abs_nonneg _)
          (by have := slitA_pos (xiStar + δ_win); positivity))
    dsimp only [Pi.mul_apply] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    have hL1_sub : ∫ x in (-R)..x₀, ‖lowerF prob phi c g (x : ℂ)‖ ≤ 1 := by
      have hi_all : IntervalIntegrable (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) volume (-R) R :=
        hcont_norm.intervalIntegrable_of_Icc (by linarith : -R ≤ R)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hi_all.mono_set (uIcc_subset_uIcc_left hx₀_uIcc))
        (hi_all.mono_set (uIcc_subset_uIcc_right hx₀_uIcc))
      have hnn_r : 0 ≤ ∫ x in x₀..R, ‖lowerF prob phi c g (x : ℂ)‖ :=
        intervalIntegral.integral_nonneg hx₀_Icc.2 fun _ _ => norm_nonneg _
      linarith
    calc _ ≤ (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) * ∫ x in (-R)..x₀, ‖lowerF prob phi c g (x : ℂ)‖ := hmono
      _ ≤ (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hL1_sub (by have := slitA_pos (xiStar + δ_win); positivity)
      _ = (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) := mul_one _
  -- Combine Step 1 and Step 3
  have hψ_sph : ContinuousOn (psiTilde prob c g) (sphere 0 R) := by
    have han := Q.analytic hcQ ((ofProblem_testClass_iff prob).mpr hwf.1)
    change AnalyticOnNhd ℂ (psiTildeSrc (ShiftSource.ofProblem prob) c g) (psiDom c) at han
    rw [psiTildeSrc_ofProblem] at han
    exact han.continuousOn.mono fun z hz => Q.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; linarith [hR.2, hQA_bd]))
  have hF_sph : ContinuousOn (lowerF prob phi c g) (sphere 0 R) :=
    hf_diff.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRR'])
  have heta_half : (∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ *
      ‖airyUpE (circleMap 0 R θ)‖) ≤ lowerEta prob phi c g R := ctEta_ge_half hR0 hψ_sph hF_sph
  have h_eta_nn : 0 ≤ lowerEta prob phi c g R :=
    le_trans (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity) heta_half
  have hR12 : R ^ (-(1 / 2 : ℝ)) ≤ 10 * c ^ (-(1 / 4 : ℝ)) := by
    have h1 : R ^ (-(1 / 2 : ℝ)) ≤ (c ^ (1 / 2 : ℝ) / 100) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR.1 (by norm_num)
    have h2 : (c ^ (1 / 2 : ℝ) / 100) ^ (-(1 / 2 : ℝ)) = 10 * c ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hc0.le _) (by positivity),
        ← Real.rpow_mul hc0.le, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num; ring
    exact h1.trans_eq h2
  have hcoef : 8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 80 * Cφ ^ 2 * c ^ (-(11 / 12 : ℝ)) := by
    have h1 : (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 = Cφ ^ 2 * c ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc0.le]; norm_num
    have h2 : c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(11 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [h1]
    calc 8 * R ^ (-(1 / 2 : ℝ)) * (Cφ ^ 2 * c ^ (-(2 / 3 : ℝ)))
        ≤ 8 * (10 * c ^ (-(1 / 4 : ℝ))) * (Cφ ^ 2 * c ^ (-(2 / 3 : ℝ))) := by gcongr
      _ = 80 * Cφ ^ 2 * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = 80 * Cφ ^ 2 * c ^ (-(11 / 12 : ℝ)) := by rw [h2]
  have h_hd' : |(∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im) +
      ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      80 * Cφ ^ 2 * c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R := by
    rw [← hEc_eq_left]
    calc _ ≤ (8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2) * lowerEta prob phi c g R :=
          h_hd.trans (mul_le_mul_of_nonneg_left heta_half (by positivity))
      _ ≤ (80 * Cφ ^ 2 * c ^ (-(11 / 12 : ℝ))) * lowerEta prob phi c g R :=
          mul_le_mul_of_nonneg_right hcoef h_eta_nn
  rw [hcov_win]
  have htri : |(∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re *
          lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c))) +
        ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      |(∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re *
          lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c))) -
        (∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im)| +
      |(∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im) +
        ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| := by
    have heq : (∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re *
          lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c))) +
        ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) =
        ((∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re *
          lowerSc Gout c (√(3 * virasoroDeltaChart c (phiR x) / c))) -
        (∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im)) +
        ((∫ x in (-R)..x₀, (lowerF prob phi c g (x : ℂ)).re * (Complex.exp (lowerEc phi c (x : ℂ))).im) +
        ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by ring
    rw [heq]; exact abs_add_le _ _
  have h1 : 80 * Cφ ^ 2 * c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R ≤
      C_tot * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R) := by
    have : 0 ≤ c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R := mul_nonneg (Real.rpow_nonneg hc0.le _) h_eta_nn
    calc 80 * Cφ ^ 2 * c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R
        = (80 * Cφ ^ 2) * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R) := by ring
      _ ≤ C_tot * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have h2 : (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ) ≤ C_tot * c ^ (-2 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hc0.le _)
  linarith [htri, hWeps_err, h_hd', h1, h2]

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_slit_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_slit_window
