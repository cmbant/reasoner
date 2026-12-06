module

public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicTails
public import FormalResearch.ModularBootstrap.GeneralWeight.LeadingDualId

/-!
# General-Weight Mesoscopic Combined Dual Identity (`cts:combined`, `cts:rosc-uncond` (4), Step A7)

Combines Steps A5 (`LeadingDualId.lean`), A6 (`CoarseCfuOuter.lean`), and A7a–A7c
(`MesoscopicRosc.lean`, `MesoscopicWindow.lean`, `MesoscopicTails.lean`) to prove:

* `gw_kedgeEps_uniform_bound`: `|gwKedgeEps prob.w (nullAmp prob) c (c^{-2}) x'| ≤ C c^{1/2} log c`
  uniformly for `x' ≥ ξ_*/2` and `c ≥ 4`.
* `gw_mesoscopic_dual_pairing`:
  `|2 ∫_{Δ_c(0)}^∞ dm * lowerSc| ≤ C (c^{-1/2} log c + c^{-3/4} η_R)` at `R ∈ MesoscopicRadiusRange c`.
* `generalWeight_mesoscopicCombined`: discharges `MesoscopicCombinedInput` for
  `GoutWA prob.w (nullAmp prob)` and `(gwPhi, gwUhat)` (`GeneralWeight/AssemblyChart.lean`).
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set intervalIntegral Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.SignUncertainty FormalResearch.SignUncertainty.FineOrderSigned
open FormalResearch.HalfDiscCauchy

noncomputable section

/-- Uniform `O(c^{1/2} log c)` bound on `gwKedgeEps` at `ε = c^{-2}` for all `x' ≥ ξ_*/2`. -/
lemma gw_kedgeEps_uniform_bound (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x' : ℝ}, 4 ≤ c → xiStar / 2 ≤ x' →
      |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x'| ≤ C * c ^ (1 / 2 : ℝ) * Real.log c := by
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  refine ⟨21 / q₀, by positivity, fun {c x'} hc4 hx' => ?_⟩
  have hc0 : 0 < c := by linarith
  set ε : ℝ := c ^ (-2 : ℝ)
  have hε : ε ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨Real.rpow_pos_of_pos hc0 _, ?_⟩
    dsimp [ε]; rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (4 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      _ < 1 / 2 := by norm_num
  obtain ⟨hW_int, hW_le⟩ := lowerWeps_tanh_Ioi_bound hε
  obtain ⟨hV_int, hcov⟩ := gwKedgeEps_integrable_and_tau_eq prob c hε hx'
  have hτ_bd : ∀ τ ∈ Ioi (0 : ℝ),
      ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ ≤
        (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) := fun τ hτ => by
    have hτ_nn : 0 ≤ τ := (mem_Ioi.mp hτ).le
    have hv_nn : 0 ≤ vT τ := vT_nonneg hτ_nn
    have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
      unfold edgeF'
      exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
    have hAxT_bds := hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos] : xiStar / 2 ≤ xT τ)
    have hAx'_bds := hq_bds hx'
    have hAxT_nn : 0 ≤ nullAmp prob (xT τ) := (lt_of_lt_of_le hq0_pos hAxT_bds.1).le
    have hAx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos hAx'_bds.1
    have hmt : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
        lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
    rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) hτ_nn, norm_mul, norm_mul, norm_mul, norm_mul, hmt,
      show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) =
        ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [edgeF'_nonneg hv_nn]),
      Complex.norm_real, Real.norm_of_nonneg (vD_pos τ).le]
    have hrat : nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) * vD τ ≤ 1 / q₀ := by
      have h1 : nullAmp prob (xT τ) / nullAmp prob x' ≤ 1 / q₀ :=
        div_le_div₀ zero_le_one hAxT_bds.2 hq0_pos hAx'_bds.1
      have h2 : √(edgeF' (vT τ)) ≤ 1 := Real.sqrt_le_one.mpr hF'_le1
      have h3 : vD τ ≤ 1 := vD_le_one τ
      calc nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) * vD τ
          ≤ (1 / q₀) * 1 * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)) h3 (vD_pos τ).le (by positivity)
        _ = 1 / q₀ := by ring
    have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
    nlinarith
  have hτ_int : IntegrableOn (fun τ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) (Ioi 0) := by
    have hcont := continuousOn_gwKedgeEpsIntegrand prob.w (jetAmplitude_nullAmp prob) c hε.1 x'
    have hmeas : AEStronglyMeasurable
        (fun τ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) (volume.restrict (Ioi 0)) :=
      ((hcont.comp continuous_vT.continuousOn fun τ hτ => vT_nonneg (mem_Ioi.mp hτ).le).mul
        (Complex.continuous_ofReal.comp continuous_vD).continuousOn).aestronglyMeasurable measurableSet_Ioi
    exact (hW_int.const_mul (1 / q₀)).mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hτ_bd)
  have hint_norm : ‖∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v‖ ≤
      (7 / q₀) * Real.log (2 / ε) := by
    rw [hcov]
    calc ‖∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖
        ≤ ∫ τ in Ioi (0 : ℝ), ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
          setIntegral_mono_on hτ_int.norm (hW_int.const_mul (1 / q₀)) measurableSet_Ioi hτ_bd
      _ = (1 / q₀) * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4)) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (1 / q₀) * (7 * Real.log (2 / ε)) := mul_le_mul_of_nonneg_left hW_le (by positivity)
      _ = (7 / q₀) * Real.log (2 / ε) := by ring
  have hlog2 : Real.log (2 / ε) ≤ 3 * Real.log c := by
    dsimp [ε]; rw [Real.rpow_neg hc0.le, div_inv_eq_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc Real.log (2 * c ^ 2) ≤ Real.log (c ^ 3) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 3 * Real.log c := by rw [Real.log_pow]; norm_num
  have hsqrt : √(2 * c / 3) ≤ c ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  unfold gwKedgeEps
  rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hexp_n : ‖Complex.exp (Complex.I * (π : ℂ) / 4)‖ = 1 := by
    rw [show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  calc √(2 * c / 3) * |(Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v).re|
      ≤ √(2 * c / 3) * ‖Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.sqrt_nonneg _)
    _ = √(2 * c / 3) * ‖∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v‖ := by
        rw [norm_mul, hexp_n, one_mul]
    _ ≤ c ^ (1 / 2 : ℝ) * ((7 / q₀) * (3 * Real.log c)) :=
        mul_le_mul hsqrt (hint_norm.trans (mul_le_mul_of_nonneg_left hlog2 (by positivity)))
          (norm_nonneg _) (Real.rpow_nonneg hc0.le _)
    _ = (21 / q₀) * c ^ (1 / 2 : ℝ) * Real.log c := by ring

/-- `t ↦ lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))` is `AEStronglyMeasurable` on
`Ioi (c * xiStar ^ 2 / 3)` for `c ≥ 2`. -/
lemma aestronglyMeasurable_lowerSc_Ioi (prob : FixedWeightProblem) {c : ℝ} (hc2 : 2 ≤ c) :
    AEStronglyMeasurable
      (fun t : ℝ => lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))
      (volume.restrict (Ioi (c * xiStar ^ 2 / 3))) := by
  have hc0 : 0 < c := by linarith
  have hA := jetAmplitude_nullAmp prob
  set t0 : ℝ := c * xiStar ^ 2 / 3
  set ε : ℝ := c ^ (-2 : ℝ)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hc0 _
  have hx_gt : ∀ t ∈ Ioi t0, xiStar < √(3 * t / c) := fun t ht => by
    rw [Real.lt_sqrt xiStar_pos.le, lt_div_iff₀ hc0]
    dsimp [t0] at ht; linarith [mem_Ioi.mp ht]
  have hy_cont : ContinuousOn (fun t : ℝ => lowerY (√(3 * t / c))) (Ioi t0) := by
    unfold lowerY
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have hxc : Continuous (fun t : ℝ => √(3 * t / c)) := Real.continuous_sqrt.comp (by fun_prop)
    exact (((Real.continuous_cosh.comp (continuous_const.mul hxc)).sub continuous_const).continuousOn).div
      (((Real.continuous_cosh.comp (continuous_const.mul hxc)).add continuous_const).continuousOn)
      fun t _ => by positivity [Real.cosh_pos (π * √(3 * t / c))]
  have hy_lt1 : ∀ t ∈ Ioi t0, lowerY (√(3 * t / c)) < 1 := fun t _ => by
    unfold lowerY
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity [Real.cosh_pos (π * √(3 * t / c))])]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hy_nn : ∀ t ∈ Ioi t0, 0 ≤ lowerY (√(3 * t / c)) := fun _ _ => Real.sqrt_nonneg _
  have hG_cont : ContinuousOn (fun t : ℝ => GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (√(3 * t / c)) : ℂ))) (Ioi t0) := by
    refine (goutWA_cont prob.w hA).comp
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hy_cont)) fun t ht =>
      slit_I_mul_mem_diff ⟨by linarith [hy_nn t ht], hy_lt1 t ht⟩
  have hmt_cont : ContinuousOn (fun t : ℝ => lowerMt ε (Complex.I * (lowerY (√(3 * t / c)) : ℂ))) (Ioi t0) := by
    unfold lowerMt
    refine (continuousOn_const.mul (continuousOn_const.add ((continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hy_cont)).pow 2))).div
      ((continuousOn_const.add ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hy_cont)).pow 2)).add
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn hy_cont))))) fun t ht => ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp only [sq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, mul_one,
      Complex.zero_re] at hre
    have h1 := hy_lt1 t ht
    have h2 := hy_nn t ht
    have hsq : lowerY (√(3 * t / c)) * lowerY (√(3 * t / c)) < 1 := by nlinarith
    nlinarith [hε0]
  have hW_m : AEMeasurable (fun t : ℝ => lowerWeps ε (lowerY (√(3 * t / c)))) (volume.restrict (Ioi t0)) :=
    ((hmt_cont.norm).pow 2).aemeasurable measurableSet_Ioi
  have hth_m : AEMeasurable (fun t : ℝ => lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))))
      (volume.restrict (Ioi t0)) := by
    unfold lowerThetaEps
    exact (Complex.measurable_arg.comp_aemeasurable (hG_cont.aemeasurable measurableSet_Ioi)).add
      ((Complex.measurable_arg.comp_aemeasurable (hmt_cont.aemeasurable measurableSet_Ioi)).const_mul 2)
  have hcum_m : AEMeasurable (fun t : ℝ => 2 * π * c * cumulN (√(3 * t / c))) (volume.restrict (Ioi t0)) :=
    (continuousOn_const.mul (continuousOn_cumulN.comp (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
      fun t ht => (hx_gt t ht).le)).aemeasurable measurableSet_Ioi
  unfold lowerSc
  exact (hW_m.mul (Real.continuous_sin.measurable.comp_aemeasurable (hth_m.sub hcum_m))).aestronglyMeasurable

set_option maxHeartbeats 800000 in
/-- **Mesoscopic dual pairing bound (`2 * Y_all`)**:
`|2 ∫_{Δ_c(0)}^∞ dm * lowerSc| ≤ C (c^{-1/2} log c + c^{-3/4} η_R)` at `R ∈ MesoscopicRadiusRange c`. -/
theorem gw_mesoscopic_dual_pairing (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let Gout := GoutWA prob.w (nullAmp prob)
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |2 * ∫ t in Ioi (virasoroDeltaChart c 0),
              (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                lowerSc Gout c (√(3 * t / c))| ≤
            C * (c ^ (-(1 / 2 : ℝ)) * Real.log c + c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R) := by
  intro Gout hA phi
  obtain ⟨c_dual, C_dual, _, hCdual, hDual⟩ := generalWeight_leading_dual_id_eps prob
  obtain ⟨C_K, hCK, hK_unif⟩ := gw_kedgeEps_uniform_bound prob
  obtain ⟨c_win_cfu, c_cfu, C_cfu, hc_win_pos, _, _, hCcfu, hCfu⟩ := generalWeight_kedge_coarse_cfu_phi prob hw
  obtain ⟨c_out, C_out, _, hCout, hOut⟩ := generalWeight_kedge_outer_matched prob hw (c_lo := 1 / 200) (by norm_num)
  obtain ⟨cc_h, Cφ, _, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_ch, _, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  obtain ⟨cc_cov, _, hCov⟩ := gw_window_cov prob hw
  obtain ⟨cc_D, C_D, _, hCD, hD_orth⟩ := gw_mesoscopic_D_orth prob hw
  obtain ⟨cc_w, C_w, _, hCw, hWin⟩ := gw_mesoscopic_slit_window prob hw
  obtain ⟨cc_t, C_t, _, hCt, hTail⟩ := gw_mesoscopic_tail_bound prob hw
  have hev : ∀ᶠ c : ℝ in atTop,
      c_dual ≤ c ∧ c_cfu ≤ c ∧ c_out ≤ c ∧ cc_h ≤ c ∧ cc_ch ≤ c ∧ cc_cov ≤ c ∧ cc_D ≤ c ∧ cc_w ≤ c ∧ cc_t ≤ c ∧
      10000 ≤ c ∧ 24 * prob.totalShift ≤ c ∧
      2 ≤ c ^ (1 / 2 : ℝ) / 100 ∧ Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ c_win_cfu * c ^ (2 / 3 : ℝ) ∧
      c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c ((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hΔ_lim : Tendsto (fun c : ℝ =>
        3 * virasoroDeltaChart c ((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) / c) atTop (𝓝 (xiStar ^ 2)) := by
      have hm16 : Tendsto (fun c : ℝ => c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      have hlim0 : Tendsto (fun c : ℝ =>
          3 * (cStar * (c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1)) +
            ConcreteBootstrap.chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun c : ℝ => c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [zero_mul] using hm16.mul_const _
        have h2 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).mul_const _
        simpa only [mul_zero, add_zero] using ((h1.const_mul cStar).add (h2.const_mul ConcreteBootstrap.chartParams.C_xi)).const_mul 3
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨c_e, hc_e⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
      obtain ⟨c_a, hc_a⟩ := (h16.eventually_ge_atTop (1 / virasoroBV ^ 2)).exists_forall_of_atTop
      refine ⟨max (max c_e c_a) 10000, fun c hc => ?_⟩
      have hc10 : 10000 ≤ c := (le_max_right _ _).trans hc
      have hc0 : 0 < c := by linarith
      have hc1 : 1 ≤ c := by linarith
      set u : ℝ := (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1
      have hu_abs : |u| ≤ virasoroAC c ^ 2 := by
        rw [abs_of_pos (by positivity), virasoroAC_sq c hc0.le]
        have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add hc0]; norm_num
        rw [hrp23]
        have h1 : 1 / virasoroBV ^ 2 ≤ c ^ (1 / 6 : ℝ) := hc_a c ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
        have hbv : 0 < virasoroBV ^ 2 := sq_pos_of_pos virasoroBV_pos
        have h2 : 1 ≤ virasoroBV ^ 2 * c ^ (1 / 6 : ℝ) := by have := (div_le_iff₀ hbv).mp h1; linarith
        have hc12 : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
        dsimp only [u]; nlinarith
      have herr := virasoro_deltaChart_err hc0 hu_abs
      have hxi : 3 * xiBar = xiStar ^ 2 := by unfold xiBar; ring
      have hdiv : 3 * virasoroDeltaChart c u / c - xiStar ^ 2 =
          3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)) -
          3 * cStar * c ^ (-(2 / 3 : ℝ)) * u := by
        have hrp : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
        rw [← hxi, ← hrp]; field_simp [hc0.ne']; ring
      have hu_le : u ≤ ((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ) := by
        dsimp [u]; have : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num); linarith
      have h1 : |3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u))| ≤
          3 * ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hu2 : u ^ 2 ≤ ((9 / 400 : ℝ) + 1) ^ 2 * c := by
          have hsq : u ^ 2 ≤ (((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by dsimp [u]; positivity) hu_le 2
          rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hc0.le,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
          exact hsq
        have h3 : (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u ^ 2) ≤
            (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) ^ 2 * c)) := by
          have := ConcreteBootstrap.chartParams.hCxi_nn; gcongr
        have h4 : (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) ^ 2 * c)) =
            3 * ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2 := by
          field_simp [hc0.ne']
        exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans (h3.trans_eq h4)
      have h2 : |3 * cStar * c ^ (-(2 / 3 : ℝ)) * u| ≤
          3 * cStar * c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1) := by
        rw [abs_of_nonneg (by dsimp [u]; have := cStar_pos; positivity)]
        have hrp : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 2 : ℝ) = c ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add hc0]; norm_num
        calc 3 * cStar * c ^ (-(2 / 3 : ℝ)) * u
            ≤ 3 * cStar * c ^ (-(2 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ)) := by
              have := cStar_pos; gcongr
          _ = 3 * cStar * (c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 2 : ℝ)) * ((9 / 400 : ℝ) + 1) := by ring
          _ = 3 * cStar * c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1) := by rw [hrp]
      have hce_lt := hc_e c ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := cStar_pos; have := ConcreteBootstrap.chartParams.hCxi_nn; positivity)] at hce_lt
      rw [Real.dist_eq, hdiv]
      linarith [abs_sub (3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)))
        (3 * cStar * c ^ (-(2 / 3 : ℝ)) * u)]
    filter_upwards [eventually_ge_atTop c_dual, eventually_ge_atTop c_cfu, eventually_ge_atTop c_out,
      eventually_ge_atTop cc_h, eventually_ge_atTop cc_ch, eventually_ge_atTop cc_cov, eventually_ge_atTop cc_D,
      eventually_ge_atTop cc_w, eventually_ge_atTop cc_t, eventually_ge_atTop (10000 : ℝ),
      eventually_ge_atTop (24 * prob.totalShift), h12.eventually_ge_atTop 2,
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h16.eventually_ge_atTop ((9 / 400 : ℝ) / c_win_cfu),
      hΔ_lim.eventually (Ici_mem_nhds (show (xiStar / 2) ^ 2 < xiStar ^ 2 by nlinarith [xiStar_pos]))] with
        c h1 h2 h3 h4 h4b h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hcfu_r : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ c_win_cfu * c ^ (2 / 3 : ℝ) := by
      rw [hrp23]
      have hle : (9 / 400 : ℝ) ≤ c_win_cfu * c ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hc_win_pos).mp h13; linarith
      nlinarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    have hhalf_le : c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c ((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) := by
      rw [le_div_iff₀ hc0] at h14; linarith
    exact ⟨h1, h2, h3, h4, h4b, h5, h6, h7, h8, h9, h10, h11, h12, hcfu_r, hhalf_le⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_tot : ℝ := max (C_dual + C_K * C_t + C_cfu + C_w + C_out) (C_D + C_w)
  refine ⟨max cc 10000, C_tot, le_max_right _ _, by dsimp [C_tot]; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_dual, hc_cfu, hc_out, hc_h, hc_ch, hc_cov, hc_D, hc_w, hc_t, hc10, hc_sh, hR2_bd, hCφ_half,
    hcfu_r, hhalf_le⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hc2 : 2 ≤ c := by linarith
  have hc4 : 4 ≤ c := by linarith
  have hlog1 : 1 ≤ Real.log c := by
    have he4 : Real.exp 1 < c := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hc4
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) he4).le
  have hR_ge2 : 2 ≤ R := hR2_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨hM_pos, ⟨R', hRR', _, _, _, _, _, _, hφ_R⟩, hL1⟩ := hHolo hc_h hwf hR
  set dm : ℝ → ℝ := fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  set sc : ℝ → ℝ := fun t => lowerSc Gout c (√(3 * t / c))
  set ke : ℝ → ℝ := fun t => gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))
  set tHalf : ℝ := c * (xiStar / 2) ^ 2 / 3
  set t0 : ℝ := virasoroDeltaChart c 0
  set tR : ℝ := virasoroDeltaChart c (phi c (R : ℂ)).re
  set tL : ℝ := virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re
  have ht0_eq : t0 = c * xiStar ^ 2 / 3 := by
    dsimp [t0]; rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have hA2_R : |(phi c (R : ℂ)).re| ≤ virasoroAC c ^ 2 := by
    have := (hφ_R R (by rw [abs_of_pos hR0])).2.2.1; linarith [sq_nonneg (virasoroAC c)]
  have hA2_L : |(phi c ((-R : ℝ) : ℂ)).re| ≤ virasoroAC c ^ 2 := by
    have := (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.2.1; linarith [sq_nonneg (virasoroAC c)]
  have htHalf_pos : 0 < tHalf := by dsimp [tHalf]; positivity [xiStar_pos]
  have htHalf_le_tR : tHalf ≤ tR := by
    have hx_ge := (hCfu hc_cfu (by rw [abs_of_pos hR0]; exact hR.2.trans hcfu_r)).1
    rw [Real.le_sqrt (by positivity [xiStar_pos]) (by have := virasoroDeltaChart_pos hc0 hA2_R; positivity),
      le_div_iff₀ hc0] at hx_ge
    dsimp [tHalf, tR]; linarith
  have htR_le_t0 : tR ≤ t0 := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
      ⟨by linarith [sq_nonneg (virasoroAC c)], by positivity⟩ (abs_le.mp hA2_R) (by linarith)
  have ht0_le_tL : t0 ≤ tL := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2_L)
      ⟨by linarith [sq_nonneg (virasoroAC c)], by positivity⟩ (by linarith)
  have htR_le_tL : tR ≤ tL := htR_le_t0.trans ht0_le_tL
  have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c / 12) t := fun {t} ht => by
    have h1 : 0 ≤ prob.totalShift := by
      unfold FixedWeightProblem.totalShift; exact Finset.sum_nonneg fun l _ => (prob.hμ l).le
    exact FixedWeightProblem.cardyV_nonneg prob (by linarith) ht
  let dm_abs : ℝ → ℝ := fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  have hint_abs : IntegrableOn dm_abs (Ioi 0) := hwf.1.int_cardy.div_const _
  have hdm_meas_Ioi : AEStronglyMeasurable dm (volume.restrict (Ioi 0)) :=
    (((hwf.1.cont.mono Ioi_subset_Ici_self).mul
      (continuous_cardyV prob (c / 12)).continuousOn).div_const _).aestronglyMeasurable measurableSet_Ioi
  have hM_eq1 : ∫ t in Ioi (0 : ℝ), dm_abs t = 1 := by
    dsimp [dm_abs]; rw [MeasureTheory.integral_div]; exact div_self hM_pos.ne'
  -- Integrability of `dm * sc` on `Ioi t0` and `dm * ke` on `Ioi tHalf`
  have hsc_int : IntegrableOn (fun t => dm t * sc t) (Ioi t0) := by
    have hsc_m : AEStronglyMeasurable sc (volume.restrict (Ioi t0)) := by
      rw [ht0_eq]; exact aestronglyMeasurable_lowerSc_Ioi prob hc2
    refine (hint_abs.mono_set (Ioi_subset_Ioi (htHalf_pos.le.trans (htHalf_le_tR.trans htR_le_t0)))).mono'
      ((hdm_meas_Ioi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (htHalf_pos.le.trans (htHalf_le_tR.trans htR_le_t0))) le_rfl)).mul hsc_m)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have hx_ge : xiStar ≤ √(3 * t / c) := by
      have ht_nn : 0 ≤ t := htHalf_pos.le.trans ((htHalf_le_tR.trans htR_le_t0).trans (mem_Ioi.mp ht).le)
      rw [Real.le_sqrt xiStar_pos.le (by positivity), le_div_iff₀ hc0]
      have := mem_Ioi.mp ht; rw [ht0_eq] at this; linarith
    rw [Real.norm_eq_abs, abs_mul]
    have hdm_a : |dm t| = dm_abs t := by
      dsimp [dm, dm_abs]
      rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (htHalf_pos.le.trans ((htHalf_le_tR.trans htR_le_t0).trans (mem_Ioi.mp ht).le)))]
    rw [hdm_a]
    calc dm_abs t * |sc t| ≤ dm_abs t * 1 := mul_le_mul_of_nonneg_left (abs_lowerSc_le_one Gout hc2 hx_ge)
          (by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (htHalf_pos.le.trans ((htHalf_le_tR.trans htR_le_t0).trans (mem_Ioi.mp ht).le)))) hM_pos.le)
      _ = dm_abs t := mul_one _
  have hke_int : IntegrableOn (fun t => dm t * ke t) (Ioi tHalf) := by
    have hε : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨Real.rpow_pos_of_pos hc0 _, ?_⟩
      rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (c ^ 2)⁻¹ ≤ (4 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
        _ < 1 / 2 := by norm_num
    have hke_c : ContinuousOn ke (Ici tHalf) :=
      (continuousOn_gwKedgeEps prob hε).comp (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun t ht => by
        have ht_nn : 0 ≤ t := htHalf_pos.le.trans ht
        rw [mem_Ici, Real.le_sqrt (by positivity [xiStar_pos]) (by positivity), le_div_iff₀ hc0]
        have hth : c * (xiStar / 2) ^ 2 / 3 ≤ t := ht
        linarith only [hth]
    refine ((hint_abs.mono_set (Ioi_subset_Ioi htHalf_pos.le)).const_mul (C_K * c ^ (1 / 2 : ℝ) * Real.log c)).mono'
      ((hdm_meas_Ioi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi htHalf_pos.le) le_rfl)).mul
        ((hke_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have hx_ge : xiStar / 2 ≤ √(3 * t / c) := by
      have ht_nn : 0 ≤ t := htHalf_pos.le.trans (mem_Ioi.mp ht).le
      rw [Real.le_sqrt (by positivity [xiStar_pos]) (by positivity), le_div_iff₀ hc0]
      have := mem_Ioi.mp ht; dsimp [tHalf] at this; linarith
    rw [Real.norm_eq_abs, abs_mul]
    have hdm_a : |dm t| = dm_abs t := by
      dsimp [dm, dm_abs]
      rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (htHalf_pos.le.trans (mem_Ioi.mp ht).le))]
    rw [hdm_a, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK_unif hc4 hx_ge)
      (by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (htHalf_pos.le.trans (mem_Ioi.mp ht).le))) hM_pos.le)
  -- Split `Y_all = Y_win + Y_out` and `S2 = B_lo + B_win + B_out`
  set Y_all := ∫ t in Ioi t0, dm t * sc t
  set Y_win := ∫ t in t0..tL, dm t * sc t
  set Y_out := ∫ t in Ioi tL, dm t * sc t
  set S2 := ∫ t in Ioi tHalf, dm t * ke t
  set B_lo := ∫ t in Ioc tHalf tR, dm t * ke t
  set B_win := ∫ t in tR..tL, dm t * ke t
  set B_out := ∫ t in Ioi tL, dm t * ke t
  set X := ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))
  have hY_split : Y_all = Y_win + Y_out := by
    dsimp [Y_all, Y_win, Y_out]
    rw [intervalIntegral.integral_of_le ht0_le_tL,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hsc_int.mono_set Ioc_subset_Ioi_self) (hsc_int.mono_set (Ioi_subset_Ioi ht0_le_tL)),
      Ioc_union_Ioi_eq_Ioi ht0_le_tL]
  have hS2_split : S2 = B_lo + B_win + B_out := by
    dsimp [S2, B_lo, B_win, B_out]
    have h1 : ∫ t in Ioi tHalf, dm t * ke t =
        (∫ t in Ioc tHalf tR, dm t * ke t) + ∫ t in Ioi tR, dm t * ke t := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hke_int.mono_set Ioc_subset_Ioi_self) (hke_int.mono_set (Ioi_subset_Ioi htHalf_le_tR)),
        Ioc_union_Ioi_eq_Ioi htHalf_le_tR]
    have h2 : ∫ t in Ioi tR, dm t * ke t =
        (∫ t in Ioc tR tL, dm t * ke t) + ∫ t in Ioi tL, dm t * ke t := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hke_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi htHalf_le_tR)))
        (hke_int.mono_set (Ioi_subset_Ioi (htHalf_le_tR.trans htR_le_tL))),
        Ioc_union_Ioi_eq_Ioi htR_le_tL]
    rw [h1, h2, intervalIntegral.integral_of_le htR_le_tL]; ring
  -- Bound each of the 5 pieces:
  -- (1) `|Y_all + S2| ≤ C_dual * c^{-1/2} * log c` (Step A5)
  have h1_bd : |Y_all + S2| ≤ C_dual * c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have hd := hDual hc_dual hwf
    dsimp only [Y_all, S2, dm, sc, ke, tHalf]
    rw [ht0_eq]
    exact hd
  -- (2) `|B_lo| ≤ (C_K * C_t) * c^{-1/2} * log c`
  have h2_bd : |B_lo| ≤ C_K * C_t * c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    dsimp [B_lo]
    have hni := MeasureTheory.norm_integral_le_integral_norm (f := fun t => dm t * ke t)
      (μ := volume.restrict (Ioc tHalf tR))
    rw [Real.norm_eq_abs] at hni
    have hmono : ∫ t in Ioc tHalf tR, ‖dm t * ke t‖ ≤
        ∫ t in Ioc tHalf tR, (C_K * c ^ (1 / 2 : ℝ) * Real.log c) * dm_abs t := by
      refine setIntegral_mono_on (hke_int.mono_set Ioc_subset_Ioi_self).norm
        ((hint_abs.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi htHalf_pos.le))).const_mul _)
        measurableSet_Ioc fun t ht => ?_
      have hx_ge : xiStar / 2 ≤ √(3 * t / c) := by
        have ht_nn : 0 ≤ t := htHalf_pos.le.trans ht.1.le
        rw [Real.le_sqrt (by positivity [xiStar_pos]) (by positivity), le_div_iff₀ hc0]
        have hth : c * (xiStar / 2) ^ 2 / 3 < t := ht.1
        linarith only [hth]
      rw [Real.norm_eq_abs, abs_mul]
      have hdm_a : |dm t| = dm_abs t := by
        dsimp [dm, dm_abs]
        rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (htHalf_pos.le.trans ht.1.le))]
      rw [hdm_a, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK_unif hc4 hx_ge)
        (by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (htHalf_pos.le.trans ht.1.le))) hM_pos.le)
    have hsub : ∫ t in Ioc tHalf tR, dm_abs t ≤ ∫ t in Ioc (0 : ℝ) tR, dm_abs t :=
      setIntegral_mono_set (hint_abs.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn ht.1.le)) hM_pos.le)
        (Ioc_subset_Ioc_left htHalf_pos.le).eventuallySubset
    have hpow : c ^ (1 / 2 : ℝ) * c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc _ ≤ (C_K * c ^ (1 / 2 : ℝ) * Real.log c) * ∫ t in Ioc tHalf tR, dm_abs t := by
          rw [← MeasureTheory.integral_const_mul]; exact hni.trans hmono
      _ ≤ (C_K * c ^ (1 / 2 : ℝ) * Real.log c) * (C_t * c ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsub.trans (hTail hc_t hwf hR)) (by positivity)
      _ = C_K * C_t * (c ^ (1 / 2 : ℝ) * c ^ (-2 : ℝ)) * Real.log c := by ring
      _ ≤ C_K * C_t * c ^ (-(1 / 2 : ℝ)) * Real.log c := by gcongr
  -- (3) `|B_win + X| ≤ C_cfu * c^{-1/2} * log c + C_D * c^{-3/4} * lowerEta`
  have h3_bd : |B_win + X| ≤ C_cfu * c ^ (-(1 / 2 : ℝ)) * Real.log c +
      C_D * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by
    have hε : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨Real.rpow_pos_of_pos hc0 _, ?_⟩
      rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (c ^ 2)⁻¹ ≤ (4 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
        _ < 1 / 2 := by norm_num
    have hke_c : ContinuousOn ke (Icc tR tL) :=
      ((continuousOn_gwKedgeEps prob hε).comp (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
        fun t ht => by
          have ht_nn : 0 ≤ t := htHalf_pos.le.trans (htHalf_le_tR.trans ht.1)
          change xiStar / 2 ≤ √(3 * t / c)
          rw [Real.le_sqrt (by positivity [xiStar_pos]) (by positivity), le_div_iff₀ hc0]
          have hth : c * (xiStar / 2) ^ 2 / 3 ≤ t := htHalf_le_tR.trans ht.1
          linarith only [hth]).mono fun _ ht => ht
    have hcov_B := hCov hc_cov hwf hR le_rfl (by linarith) le_rfl hke_c
    have hF_re_c : ContinuousOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re) (Icc (-R) R) := by
      obtain ⟨_, ⟨R'', hRR'', _, _, hf_diff, _, _, _, _⟩, _⟩ := hHolo hc_h hwf hR
      exact Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR''))
    have hF_norm_c : ContinuousOn (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) (Icc (-R) R) := by
      obtain ⟨_, ⟨R'', hRR'', _, _, hf_diff, _, _, _, _⟩, _⟩ := hHolo hc_h hwf hR
      exact continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR''))
    have hke_x_c : ContinuousOn (fun x : ℝ => ke (virasoroDeltaChart c (phi c (x : ℂ)).re)) (Icc (-R) R) := by
      obtain ⟨_, ⟨R'', hRR'', hR''_rmax, _, _, _, _, _, _⟩, _⟩ := hHolo hc_h hwf hR
      obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, -, -, -, -⟩ := hch c hc_ch
      have hR_rho : R < ρ := hRR''.trans (hR''_rmax.trans_lt hρ_gt)
      have hphiR_c : ContinuousOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R) :=
        Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
      have hΔ_c : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
        have hdom := virasoroAC_sq_lt_domain hc0
        have h1 : ContinuousOn (fun u : ℝ => (virasoroDeltaChartC c (u : ℂ)).re)
            (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
          Complex.continuous_re.comp_continuousOn ((virasoroDeltaChartC_analyticOnNhd hc0).continuousOn.comp
            Complex.continuous_ofReal.continuousOn fun u hu => mem_ball_zero_iff.mpr (by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hdom))
        exact h1.congr fun u hu => by dsimp only; rw [virasoroDeltaChartC_ofReal hc0 (abs_le.mpr hu), Complex.ofReal_re]
      have hphiR_mono : MonotoneOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R) := by
        refine (strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_c fun x hx => ?_).monotoneOn
        have hx_in := interior_subset hx
        have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx_in).trans_lt hR_rho)))).hasDerivAt
        have hdR : HasDerivAt (fun y : ℝ => (phi c (y : ℂ)).re) (deriv (phi c) (x : ℂ)).re x :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
        rw [hdR.deriv]
        linarith only [(hφ_R x (abs_le.mpr hx_in)).2.2.2.1]
      have hA2_mem : ∀ y ∈ Icc (-R) R, (phi c (y : ℂ)).re ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
        abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
      exact hke_c.comp (hΔ_c.comp hphiR_c hA2_mem) fun x hx =>
        ⟨(virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem x hx) (hA2_mem R ⟨by linarith, le_rfl⟩)
            (hphiR_mono hx ⟨by linarith, le_rfl⟩ hx.2),
          (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩) (hA2_mem x hx)
            (hphiR_mono ⟨le_rfl, by linarith⟩ hx hx.1)⟩
    have hfsK_c : ContinuousOn fsK (Icc (-R) R) := by
      have h1 : ContinuousOn (fun x : ℝ => (calD_up (x : ℂ)).im + (airyUpE (x : ℂ)).im) (Icc (-R) R) :=
        (Complex.continuous_im.comp_continuousOn (continuousOn_calD_up.comp Complex.continuous_ofReal.continuousOn
          fun x hx => ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx, by simp⟩)).add
        (Complex.continuous_im.comp_continuousOn (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn
          fun _ _ => by simp))
      exact h1.congr fun x _ => (calD_up_im_add_airyUpE_im_eq_fsK x).symm
    have hB_diff : |B_win - ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x| ≤
        C_cfu * c ^ (-(1 / 2 : ℝ)) := by
      dsimp only [B_win]
      have hi1 : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re *
          ke (virasoroDeltaChart c (phi c (x : ℂ)).re)) volume (-R) R :=
        (hF_re_c.mul hke_x_c).intervalIntegrable_of_Icc (by linarith)
      have hi2 : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * fsK x) volume (-R) R :=
        (hF_re_c.mul hfsK_c).intervalIntegrable_of_Icc (by linarith)
      rw [hcov_B, ← intervalIntegral.integral_sub hi1 hi2]
      have hni := intervalIntegral.abs_integral_le_integral_abs
        (f := fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * ke (virasoroDeltaChart c (phi c (x : ℂ)).re) -
          (lowerF prob phi c g (x : ℂ)).re * fsK x) (μ := volume) (by linarith : -R ≤ R)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
        (hi1.sub hi2).abs
        ((continuousOn_const.mul hF_norm_c).intervalIntegrable_of_Icc (by linarith))
        (fun x hx => by
          have hx_cfu : |x| ≤ c_win_cfu * c ^ (2 / 3 : ℝ) := (abs_le.mpr hx).trans (hR.2.trans hcfu_r)
          have hbd := (hCfu hc_cfu hx_cfu).2
          dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.abs_apply]
          rw [show (lowerF prob phi c g (x : ℂ)).re * ke (virasoroDeltaChart c (phi c (x : ℂ)).re) -
              (lowerF prob phi c g (x : ℂ)).re * fsK x =
            (lowerF prob phi c g (x : ℂ)).re * (ke (virasoroDeltaChart c (phi c (x : ℂ)).re) - fsK x) by ring,
            abs_mul, mul_comm]
          exact mul_le_mul hbd (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity))
      dsimp only [Pi.mul_apply] at hmono
      rw [intervalIntegral.integral_const_mul] at hmono
      calc _ ≤ C_cfu * c ^ (-(1 / 2 : ℝ)) * ∫ x in (-R)..R, ‖lowerF prob phi c g (x : ℂ)‖ := hni.trans hmono
        _ ≤ C_cfu * c ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = C_cfu * c ^ (-(1 / 2 : ℝ)) := mul_one _
    have hD_bd := hD_orth hc_D hwf hR
    have htri : |B_win + X| ≤ |B_win - ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x| +
        |(∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x) + X| := by
      have : B_win + X = (B_win - ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x) +
          ((∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x) + X) := by ring
      rw [this]; exact abs_add_le _ _
    have hcfu_log : C_cfu * c ^ (-(1 / 2 : ℝ)) ≤ C_cfu * c ^ (-(1 / 2 : ℝ)) * Real.log c := by
      have h0 : 0 ≤ C_cfu * c ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [h0, hlog1]
    linarith only [htri, hB_diff, hD_bd, hcfu_log]
  -- (4) `|Y_win + X| ≤ C_w * (c^{-3/4} * lowerEta + c^{-1/2} * log c)`
  have h4_bd : |Y_win + X| ≤ C_w * c ^ (-(1 / 2 : ℝ)) * Real.log c +
      C_w * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by
    have hw_bd := hWin hc_w hwf hR
    have h_eta_nn : 0 ≤ lowerEta prob phi c g R :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
        div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
    have hp1 : c ^ (-(11 / 12 : ℝ)) ≤ c ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hp2 : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
      have h1 : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      have h2 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
      nlinarith only [h1, h2, hlog1]
    calc |Y_win + X| ≤ C_w * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R + c ^ (-2 : ℝ)) := hw_bd
      _ ≤ C_w * (c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R + c ^ (-(1 / 2 : ℝ)) * Real.log c) := by gcongr
      _ = C_w * c ^ (-(1 / 2 : ℝ)) * Real.log c + C_w * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by ring
  -- (5) `|B_out - Y_out| ≤ C_out * c^{-1/2} * log c` (Step A6.3)
  have h5_bd : |B_out - Y_out| ≤ C_out * c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    dsimp [B_out, Y_out]
    rw [← MeasureTheory.integral_sub (hke_int.mono_set (Ioi_subset_Ioi (htHalf_le_tR.trans htR_le_tL)))
      (hsc_int.mono_set (Ioi_subset_Ioi ht0_le_tL))]
    have hni := MeasureTheory.norm_integral_le_integral_norm
      (f := fun t => dm t * ke t - dm t * sc t) (μ := volume.restrict (Ioi tL))
    rw [Real.norm_eq_abs] at hni
    have hmono : ∫ t in Ioi tL, ‖dm t * ke t - dm t * sc t‖ ≤
        ∫ t in Ioi tL, (C_out * c ^ (-(1 / 2 : ℝ))) * dm_abs t := by
      refine setIntegral_mono_on
        ((hke_int.mono_set (Ioi_subset_Ioi (htHalf_le_tR.trans htR_le_tL))).sub
          (hsc_int.mono_set (Ioi_subset_Ioi ht0_le_tL))).norm
        ((hint_abs.mono_set (Ioi_subset_Ioi (htHalf_pos.le.trans (htHalf_le_tR.trans htR_le_tL)))).const_mul _)
        measurableSet_Ioi fun t ht => ?_
      have hx_lo : √(3 * virasoroDeltaChart c (-(1 / 200 * c ^ (1 / 2 : ℝ))) / c) ≤ √(3 * t / c) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hc0.le)
        have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
        have hphi_le : (phi c ((-R : ℝ) : ℂ)).re ≤ -(1 / 200 * c ^ (1 / 2 : ℝ)) := by
          linarith [hR.1, hCφ_half, hR2_bd]
        have hA2_lo : -(1 / 200 * c ^ (1 / 2 : ℝ)) ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
          ⟨by linarith [(abs_le.mp hA2_L).1], by linarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ), sq_nonneg (virasoroAC c)]⟩
        have hΔ_le : virasoroDeltaChart c (-(1 / 200 * c ^ (1 / 2 : ℝ))) ≤ tL :=
          (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2_L) hA2_lo hphi_le
        exact hΔ_le.trans (mem_Ioi.mp ht).le
      have hbd := hOut hc_out hx_lo
      rw [Real.norm_eq_abs, show dm t * ke t - dm t * sc t = dm t * (ke t - sc t) by ring, abs_mul]
      have hdm_a : |dm t| = dm_abs t := by
        dsimp [dm, dm_abs]
        rw [abs_div, abs_mul, abs_of_pos hM_pos,
          abs_of_nonneg (hV_nn (htHalf_pos.le.trans ((htHalf_le_tR.trans htR_le_tL).trans (mem_Ioi.mp ht).le)))]
      rw [hdm_a, mul_comm]
      exact mul_le_mul_of_nonneg_right hbd
        (by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (htHalf_pos.le.trans ((htHalf_le_tR.trans htR_le_tL).trans (mem_Ioi.mp ht).le)))) hM_pos.le)
    have hsub_le1 : ∫ t in Ioi tL, dm_abs t ≤ 1 := by
      rw [← hM_eq1]
      exact setIntegral_mono_set hint_abs
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (mem_Ioi.mp ht).le)) hM_pos.le)
        (Ioi_subset_Ioi (htHalf_pos.le.trans (htHalf_le_tR.trans htR_le_tL))).eventuallySubset
    have hout_log : C_out * c ^ (-(1 / 2 : ℝ)) ≤ C_out * c ^ (-(1 / 2 : ℝ)) * Real.log c := by
      have h0 : 0 ≤ C_out * c ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [h0, hlog1]
    calc _ ≤ (C_out * c ^ (-(1 / 2 : ℝ))) * ∫ t in Ioi tL, dm_abs t := by
          rw [← MeasureTheory.integral_const_mul]; exact hni.trans hmono
      _ ≤ (C_out * c ^ (-(1 / 2 : ℝ))) * 1 := mul_le_mul_of_nonneg_left hsub_le1 (by positivity)
      _ = C_out * c ^ (-(1 / 2 : ℝ)) := mul_one _
      _ ≤ C_out * c ^ (-(1 / 2 : ℝ)) * Real.log c := hout_log
  -- Combine via exact algebraic identity `2 * Y_all = (Y_all + S2) - B_lo - (B_win + X) + (Y_win + X) - (B_out - Y_out)`
  have hkey : 2 * Y_all = (Y_all + S2) - B_lo - (B_win + X) + (Y_win + X) - (B_out - Y_out) := by
    rw [hS2_split]; conv_lhs => rw [show (2 : ℝ) * Y_all = Y_all + Y_all by ring]; rhs; rw [hY_split]
    ring
  change |2 * Y_all| ≤ _
  rw [hkey]
  have htri : |((Y_all + S2) - B_lo - (B_win + X) + (Y_win + X)) - (B_out - Y_out)| ≤
      |Y_all + S2| + |B_lo| + |B_win + X| + |Y_win + X| + |B_out - Y_out| := by
    linarith only [
      abs_sub ((Y_all + S2) - B_lo - (B_win + X) + (Y_win + X)) (B_out - Y_out),
      abs_add_le ((Y_all + S2) - B_lo - (B_win + X)) (Y_win + X),
      abs_sub ((Y_all + S2) - B_lo) (B_win + X),
      abs_sub (Y_all + S2) B_lo]
  have h_eta_nn : 0 ≤ lowerEta prob phi c g R :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
      div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
  have ht1 : (C_dual + C_K * C_t + C_cfu + C_w + C_out) * (c ^ (-(1 / 2 : ℝ)) * Real.log c) ≤
      C_tot * (c ^ (-(1 / 2 : ℝ)) * Real.log c) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have ht2 : (C_D + C_w) * (c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R) ≤
      C_tot * (c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith only [htri, h1_bd, h2_bd, h3_bd, h4_bd, h5_bd, ht1, ht2]

set_option maxHeartbeats 800000 in
/-- **Step A7 (`generalWeight_mesoscopicCombined`, `cts:combined`, `cts:rosc-uncond` (4))**:
discharges `MesoscopicCombinedInput` for `GoutWA prob.w (nullAmp prob)` and
`(gwPhi, gwUhat)` (`GeneralWeight/AssemblyChart.lean`). -/
theorem generalWeight_mesoscopicCombined (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    MesoscopicCombinedInput prob (GoutWA prob.w (nullAmp prob))
      (gwPhi prob.w hw (jetAmplitude_nullAmp prob)) (gwUhat prob.w hw (jetAmplitude_nullAmp prob)) := by
  let Gout := GoutWA prob.w (nullAmp prob)
  let hA := jetAmplitude_nullAmp prob
  let phi := gwPhi prob.w hw hA
  let uhat := gwUhat prob.w hw hA
  obtain ⟨cc_r, C_r, _, hCr, hRosc⟩ := gw_mesoscopic_rosc prob hw
  obtain ⟨cc_d, C_d, _, hCd, hDiag⟩ := gw_mesoscopic_diag_mass prob hw
  obtain ⟨cc_p, C_p, _, hCp, hPos⟩ := gw_mesoscopic_pos_lobe_taper prob hw
  obtain ⟨cc_n, C_n, _, hCn, hNeg⟩ := gw_mesoscopic_neg_taper prob hw
  obtain ⟨cc_o, C_o, _, hCo, hOsc⟩ := gw_mesoscopic_taper_osc prob hw
  obtain ⟨cc_w, C_w, _, hCw, hWin⟩ := gw_mesoscopic_slit_window prob hw
  obtain ⟨cc_tr, C_tr, _, hCtr, hTrunc⟩ := gw_mesoscopic_taper_trunc prob hw
  obtain ⟨cc_dp, C_dp, _, hCdp, hDualP⟩ := gw_mesoscopic_dual_pairing prob hw
  obtain ⟨cc_h, Cφ, _, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_ch, _, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  intro C_η hCη η hη
  let K : ℝ := C_r * C_η + C_d + C_p + C_n + 2 * C_o + 2 * C_w * (C_η + 1) + C_tr + C_dp * (1 + C_η)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  -- `K * c^{-1/6} * log c → 0` as `c → ∞`, so eventually `K * c^{-1/2} * log c ≤ η * c^{-1/3}`
  have hlim : Tendsto (fun c : ℝ => (K + 1) * (Real.log c / c ^ (1 / 6 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => Real.log c / c ^ (1 / 6 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero
    simpa only [mul_zero] using h1.const_mul (K + 1)
  have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
  have h13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
  filter_upwards [eventually_ge_atTop cc_r, eventually_ge_atTop cc_d, eventually_ge_atTop cc_p,
    eventually_ge_atTop cc_n, eventually_ge_atTop cc_o, eventually_ge_atTop cc_w,
    eventually_ge_atTop cc_tr, eventually_ge_atTop cc_dp, eventually_ge_atTop cc_h, eventually_ge_atTop cc_ch,
    eventually_ge_atTop (10000 : ℝ), eventually_ge_atTop (24 * prob.totalShift),
    h16.eventually_ge_atTop 300, h13.eventually_ge_atTop (max 1 (1 / (2 * virasoroBV ^ 2))),
    hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim.eventually (Iic_mem_nhds hη)] with
      c hc_r hc_d hc_p hc_n hc_o hc_w hc_tr hc_dp hc_h hc_ch hc10 hc_sh h16_ge h13_ge hCφ_half hlim_le
  intro T g hwf _hT N R hgood hR heta_le
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hc4 : 4 ≤ c := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR.1
  have hlog1 : 1 ≤ Real.log c := by
    have he4 : Real.exp 1 < c := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hc4
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) he4).le
  obtain ⟨hM_pos, ⟨R', hRR', hR'_rmax, _, hf_diff, _, _, _, hφ_R⟩, _⟩ := hHolo hc_h hwf hR
  -- Define shorthand for all terms in the telescoping identity
  set dm : ℝ → ℝ := fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  set sc : ℝ → ℝ := fun t => lowerSc Gout c (√(3 * t / c))
  set tap : ℝ → ℝ := fun t => lowerTaper phi uhat c R t
  set F_re : ℝ → ℝ := fun x => (lowerF prob phi c g (x : ℂ)).re
  set t0 : ℝ := virasoroDeltaChart c 0
  set t1 : ℝ := virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ)))
  set tL : ℝ := virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re
  have ht0_le_t1 : t0 ≤ t1 := by
    have hA2 : c ^ (1 / 3 : ℝ) ≤ virasoroAC c ^ 2 := by
      rw [virasoroAC_sq c hc0.le]
      have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hc0]; norm_num
      rw [hrp23]
      have hb : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
      have h8 : 1 ≤ 2 * virasoroBV ^ 2 * c ^ (1 / 3 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h13_ge); linarith
      nlinarith [Real.rpow_nonneg hc0.le (1 / 3 : ℝ)]
    have hc13_nn : 0 ≤ c ^ (1 / 3 : ℝ) := by positivity
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
      ⟨by linarith, by linarith [sq_nonneg (virasoroAC c)]⟩
      ⟨by linarith [sq_nonneg (virasoroAC c)], sq_nonneg _⟩ (by linarith)
  have ht1_le_tL : t1 ≤ tL := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
    have hA2_L : |(phi c ((-R : ℝ) : ℂ)).re| ≤ virasoroAC c ^ 2 := by
      have := (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.2.1; linarith [sq_nonneg (virasoroAC c)]
    have hA2_1 : c ^ (1 / 3 : ℝ) ≤ virasoroAC c ^ 2 := by
      rw [virasoroAC_sq c hc0.le]
      have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hc0]; norm_num
      rw [hrp23]
      have hb : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
      have h8 : 1 ≤ 2 * virasoroBV ^ 2 * c ^ (1 / 3 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h13_ge); linarith
      nlinarith [Real.rpow_nonneg hc0.le (1 / 3 : ℝ)]
    have hrp12 : c ^ (1 / 2 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc13_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) := (le_max_left _ _).trans h13_ge
    have h2c : 2 * c ^ (1 / 3 : ℝ) + 1 ≤ c ^ (1 / 2 : ℝ) / 100 := by rw [hrp12]; nlinarith
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2_L)
      ⟨by linarith, by linarith [sq_nonneg (virasoroAC c)]⟩ (by linarith [hR.1])
  have ht0_le_tL : t0 ≤ tL := ht0_le_t1.trans ht1_le_tL
  -- Split `mesoscopicBand`, `Y_all`, `∫_{-R}^R lowerH`, and `∫_0^R lowerH(-v) sin`
  have hF_re_c : ContinuousOn F_re (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hWR_c : Continuous (fun v : ℝ => lowerWR R v) := by unfold lowerWR lowerW6; fun_prop
  have hIR_eq : ∫ x in (-R)..R, lowerH prob phi c g R x =
      (∫ x in (-R)..R, F_re x) - (∫ v in (0 : ℝ)..R, lowerWR R v * F_re v) -
        (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v)) := by
    have hH_eq : ∀ x : ℝ, lowerH prob phi c g R x = F_re x - lowerWR R |x| * F_re x := fun x => by
      unfold lowerH lowerWR lowerW6
      have hpow : (-|x| / R) ^ 12 = (x / R) ^ 12 := by
        rw [div_pow, div_pow, show (-|x|) ^ 12 = ((-|x|) ^ 2) ^ 6 by ring,
          show x ^ 12 = (x ^ 2) ^ 6 by ring, neg_sq, sq_abs]
      rw [hpow]; ring
    have hiF : IntervalIntegrable F_re volume (-R) R := hF_re_c.intervalIntegrable_of_Icc (by linarith)
    have hiWF : IntervalIntegrable (fun x : ℝ => lowerWR R |x| * F_re x) volume (-R) R :=
      ((hWR_c.comp continuous_abs).continuousOn.mul hF_re_c).intervalIntegrable_of_Icc (by linarith)
    have h1 : ∫ x in (-R)..R, lowerH prob phi c g R x =
        (∫ x in (-R)..R, F_re x) - ∫ x in (-R)..R, lowerWR R |x| * F_re x := by
      rw [← intervalIntegral.integral_sub hiF hiWF]
      exact intervalIntegral.integral_congr fun x _ => hH_eq x
    have h0m : (0 : ℝ) ∈ uIcc (-R) R := by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR0.le⟩
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hiWF.mono_set (uIcc_subset_uIcc_left h0m)) (hiWF.mono_set (uIcc_subset_uIcc_right h0m))
    have hpos : ∫ x in (0 : ℝ)..R, lowerWR R |x| * F_re x = ∫ v in (0 : ℝ)..R, lowerWR R v * F_re v :=
      intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le hR0.le] at hv; rw [abs_of_nonneg hv.1]
    have hneg : ∫ x in (-R)..0, lowerWR R |x| * F_re x = ∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (fun x => lowerWR R |x| * F_re x)
      simp only [neg_zero, abs_neg] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le hR0.le] at hv; rw [abs_of_nonneg hv.1]
    rw [h1, ← hsp, hpos, hneg]; ring
  have hOsc_eq : ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) =
      (∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) -
        ∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) := by
    have hsin_c : ContinuousOn (fun v : ℝ => Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) (Icc 0 R) :=
      Real.continuous_sin.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)))
    have hFn_c : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc 0 R) :=
      hF_re_c.comp continuous_neg.continuousOn fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hi1 : IntervalIntegrable (fun v : ℝ => F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) volume 0 R :=
      (hFn_c.mul hsin_c).intervalIntegrable_of_Icc hR0.le
    have hi2 : IntervalIntegrable (fun v : ℝ => lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) volume 0 R :=
      ((hWR_c.continuousOn.mul hFn_c).mul hsin_c).intervalIntegrable_of_Icc hR0.le
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold lowerH lowerWR lowerW6; ring
  -- Split `mesoscopicBand` and `Y_all` (integrability on `Ioi t0`)
  have h_band_split :
      mesoscopicBand prob Gout phi uhat c R g - 2 * ∫ t in Ioi t0, dm t * sc t =
      (∫ t in Ioi tL, dm t) +
      (∫ t in t0..tL, tap t * dm t) +
      2 * (∫ t in t0..tL, tap t * dm t * sc t) -
      2 * (∫ t in t0..tL, dm t * sc t) -
      (∫ t in t0..t1, tap t * dm t * (1 + 2 * sc t)) := by
    have hc2 : 2 ≤ c := by linarith
    have ht0_eq : t0 = c * xiStar ^ 2 / 3 := by dsimp [t0]; rw [virasoroDeltaChart_zero]; unfold xiBar; ring
    have ht0_pos : 0 < t0 := by rw [ht0_eq]; positivity [xiStar_pos]
    have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c / 12) t := fun {t} ht => by
      have h1 : 0 ≤ prob.totalShift := by
        unfold FixedWeightProblem.totalShift; exact Finset.sum_nonneg fun l _ => (prob.hμ l).le
      exact FixedWeightProblem.cardyV_nonneg prob (by linarith) ht
    let dm_abs : ℝ → ℝ := fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
    have hint_abs : IntegrableOn dm_abs (Ioi t0) :=
      (hwf.1.int_cardy.mono_set (Ioi_subset_Ioi ht0_pos.le)).div_const _
    have hdm_int : IntegrableOn dm (Ioi t0) := by
      have hmeas : AEStronglyMeasurable dm (volume.restrict (Ioi t0)) :=
        (((hwf.1.cont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_pos.le))).mul
          (continuous_cardyV prob (c / 12)).continuousOn).div_const _).aestronglyMeasurable measurableSet_Ioi
      exact hint_abs.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_eq (by
        rw [Real.norm_eq_abs]
        dsimp only [dm, dm_abs]
        rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (ht0_pos.le.trans (mem_Ioi.mp ht).le))]))
    have hsc_m : AEStronglyMeasurable sc (volume.restrict (Ioi t0)) := by
      rw [ht0_eq]; exact aestronglyMeasurable_lowerSc_Ioi prob hc2
    have hsc_bd : ∀ t ∈ Ioi t0, |sc t| ≤ 1 := fun t ht => by
      have ht_nn : 0 ≤ t := ht0_pos.le.trans (mem_Ioi.mp ht).le
      refine abs_lowerSc_le_one Gout hc2 ?_
      rw [Real.le_sqrt xiStar_pos.le (by positivity), le_div_iff₀ hc0]
      have := mem_Ioi.mp ht; rw [ht0_eq] at this; linarith
    have hdm_sc_int : IntegrableOn (fun t => dm t * sc t) (Ioi t0) := by
      refine hint_abs.mono' (hdm_int.aestronglyMeasurable.mul hsc_m)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hdm_a : |dm t| = dm_abs t := by
        dsimp [dm, dm_abs]; rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (ht0_pos.le.trans (mem_Ioi.mp ht).le))]
      rw [hdm_a]
      calc dm_abs t * |sc t| ≤ dm_abs t * 1 := mul_le_mul_of_nonneg_left (hsc_bd t ht)
            (by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (ht0_pos.le.trans (mem_Ioi.mp ht).le))) hM_pos.le)
        _ = dm_abs t := mul_one _
    -- Continuity and `[0, 1]` bound for `tap` on `Icc t0 tL`
    obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, -, -, hφ_uhat, -⟩ := hch c hc_ch
    let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
    have hR_rho : R < ρ := hRR'.trans (hR'_rmax.trans_lt hρ_gt)
    have hphiR_cont : ContinuousOn phiR (Icc (-R) R) :=
      Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
    have hphiR_mono : StrictMonoOn phiR (Icc (-R) R) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_cont fun x hx => ?_
      have hx_in := interior_subset hx
      have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx_in).trans_lt hR_rho)))).hasDerivAt
      have hdR : HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
      rw [hdR.deriv]
      linarith [(hφ_R x (abs_le.mpr hx_in)).2.2.2.1]
    have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
      abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
    have hΔC_c : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
      have hdom := virasoroAC_sq_lt_domain hc0
      have h1 : ContinuousOn (fun u : ℝ => (virasoroDeltaChartC c (u : ℂ)).re)
          (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
        Complex.continuous_re.comp_continuousOn ((virasoroDeltaChartC_analyticOnNhd hc0).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun u hu => mem_ball_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hdom))
      exact h1.congr fun u hu => by dsimp only; rw [virasoroDeltaChartC_ofReal hc0 (abs_le.mpr hu), Complex.ofReal_re]
    have hrp12 : c ^ (1 / 2 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc13_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) := (le_max_left _ _).trans h13_ge
    have hR_ge3 : 3 ≤ R := by
      have h3 : 3 ≤ c ^ (1 / 2 : ℝ) / 100 := by rw [hrp12]; nlinarith only [hc13_ge1, h16_ge]
      exact h3.trans hR.1
    have hphiR_neg : phiR (-R) < 0 := by
      have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2; dsimp [phiR]; linarith only [h1, hR_ge3, hCφ_half]
    have hphiR_pos : 0 < phiR R := by
      have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1; dsimp [phiR]; linarith only [h1, hR_ge3, hCφ_half]
    obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ :=
      intermediate_value_Icc (by linarith : -R ≤ R) hphiR_cont ⟨hphiR_neg.le, hphiR_pos.le⟩
    dsimp only [phiR] at hx₀_zero
    let tMap : ℝ → ℝ := fun x => virasoroDeltaChart c (phiR x)
    have ht_cont : ContinuousOn tMap (Icc (-R) x₀) :=
      hΔC_c.comp (hphiR_cont.mono (Icc_subset_Icc_right hx₀_Icc.2)) fun x hx =>
        hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
    have ht_anti : StrictAntiOn tMap (Icc (-R) x₀) := fun x hx y hy hxy =>
      (virasoroDeltaChart_strictAnti hc0) (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)
        (hA2_mem y ⟨hy.1, hy.2.trans hx₀_Icc.2⟩)
        (hphiR_mono ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ ⟨hy.1, hy.2.trans hx₀_Icc.2⟩ hxy)
    have ht_maps : ∀ x ∈ Icc (-R) x₀, tMap x ∈ Icc t0 tL := fun x hx => ⟨by
      have hle := ht_anti.antitoneOn hx ⟨hx₀_Icc.1, le_rfl⟩ hx.2
      dsimp only [tMap, phiR, t0] at hle ⊢; rwa [hx₀_zero] at hle,
      ht_anti.antitoneOn ⟨le_rfl, hx₀_Icc.1⟩ hx hx.1⟩
    let fSub : Icc (-R) x₀ → Icc t0 tL := fun x => ⟨tMap x.1, ht_maps x.1 x.2⟩
    have hfSub_cont : Continuous fSub := (continuousOn_iff_continuous_domRestrict.mp ht_cont).subtype_mk _
    have hfSub_bij : Function.Bijective fSub := by
      refine ⟨fun x y hxy => Subtype.ext (ht_anti.injOn x.2 y.2 (congrArg Subtype.val hxy)), fun y => ?_⟩
      have hy_in : y.1 ∈ Icc (tMap x₀) (tMap (-R)) := by
        have hy := y.2; dsimp only [tMap, phiR, t0, tL] at hy ⊢; rwa [hx₀_zero]
      obtain ⟨x, hx, htx⟩ := intermediate_value_Icc' hx₀_Icc.1 ht_cont hy_in
      exact ⟨⟨x, hx⟩, Subtype.ext htx⟩
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fSub hfSub_bij) hfSub_cont
    have htap_c : ContinuousOn tap (Icc t0 tL) := by
      have hWR_c' : Continuous (fun x : ℝ => lowerWR R (-x)) := by unfold lowerWR lowerW6; fun_prop
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have heq : (fun y : Icc t0 tL => tap y.1) = fun y => lowerWR R (-(e.symm y).1) := by
        funext y
        have hy : tMap (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
        have hx := (e.symm y).2
        have hx_R : |(e.symm y).1| ≤ R := abs_le.mpr ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
        rw [← hy]; dsimp only [tap]; unfold lowerTaper
        rw [ite_eq_left (mem_Icc.mp (by rw [hy]; exact y.2))]
        dsimp only [tMap, phiR, uhat, phi]
        rw [virasoroUChart_deltaChart hc0 (abs_le.mpr (hA2_mem _ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)),
          hφ_uhat _ (hx_R.trans (hRR'.le.trans hR'_rmax))]
      change Continuous (fun y : Icc t0 tL => tap y.1)
      rw [heq]; exact hWR_c'.comp (continuous_subtype_val.comp e.symm.continuous)
    have htap_bd : ∀ t ∈ Ioc t0 tL, |tap t| ≤ 1 := fun t ht => by
      have ht_mem : t ∈ Icc t0 tL := ⟨ht.1.le, ht.2⟩
      obtain ⟨⟨x, hx⟩, htx⟩ := hfSub_bij.2 ⟨t, ht_mem⟩
      have htx' : tMap x = t := congrArg Subtype.val htx
      have hx_R : |x| ≤ R := abs_le.mpr ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
      rw [← htx']; dsimp only [tap]; unfold lowerTaper
      rw [ite_eq_left (mem_Icc.mp (by rw [htx']; exact ht_mem))]
      dsimp only [tMap, phiR, uhat, phi]
      rw [virasoroUChart_deltaChart hc0 (abs_le.mpr (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)),
        hφ_uhat x (hx_R.trans (hRR'.le.trans hR'_rmax))]
      obtain ⟨h0, h1, _⟩ := lowerWR_bounds hR0 (by rwa [abs_neg])
      rw [abs_of_nonneg h0]; exact h1
    have htap_dm_int : IntegrableOn (fun t => tap t * dm t) (Ioc t0 tL) := by
      refine (hint_abs.mono_set Ioc_subset_Ioi_self).mono'
        ((htap_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul
          (hdm_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hdm_a : |dm t| = dm_abs t := by
        dsimp [dm, dm_abs]; rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (ht0_pos.le.trans ht.1.le))]
      rw [hdm_a]
      calc |tap t| * dm_abs t ≤ 1 * dm_abs t := mul_le_mul_of_nonneg_right (htap_bd t ht)
            (by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (ht0_pos.le.trans ht.1.le))) hM_pos.le)
        _ = dm_abs t := one_mul _
    have htap_dm_sc_int : IntegrableOn (fun t => tap t * dm t * sc t) (Ioc t0 tL) := by
      refine (hint_abs.mono_set Ioc_subset_Ioi_self).mono'
        (htap_dm_int.aestronglyMeasurable.mul (hsc_m.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hdm_a : |dm t| = dm_abs t := by
        dsimp [dm, dm_abs]; rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (ht0_pos.le.trans ht.1.le))]
      rw [hdm_a]
      have hd_nn : 0 ≤ dm_abs t := by dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (ht0_pos.le.trans ht.1.le))) hM_pos.le
      calc |tap t| * dm_abs t * |sc t| ≤ (1 * dm_abs t) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (htap_bd t ht) hd_nn) (hsc_bd t ht.1) (abs_nonneg _) (by positivity)
        _ = dm_abs t := by ring
    have hband_Ioc_int : IntegrableOn (fun t => tap t * dm t * (1 + 2 * sc t)) (Ioc t0 tL) := by
      have h1 : (fun t => tap t * dm t * (1 + 2 * sc t)) = fun t => tap t * dm t + 2 * (tap t * dm t * sc t) := by
        funext t; ring
      rw [h1]; exact htap_dm_int.add (htap_dm_sc_int.const_mul 2)
    have htap_one_Ioi : EqOn (fun t => tap t * dm t * (1 + 2 * sc t)) (fun t => dm t + 2 * (dm t * sc t)) (Ioi tL) := by
      intro t ht
      have hnot : ¬(t0 ≤ t ∧ t ≤ tL) := fun h => not_le.mpr (mem_Ioi.mp ht) h.2
      dsimp [tap]; unfold lowerTaper; rw [ite_eq_right hnot]; ring
    have hband_Ioi_L_int : IntegrableOn (fun t => tap t * dm t * (1 + 2 * sc t)) (Ioi tL) :=
      ((hdm_int.mono_set (Ioi_subset_Ioi ht0_le_tL)).add
        ((hdm_sc_int.mono_set (Ioi_subset_Ioi ht0_le_tL)).const_mul 2)).congr_fun htap_one_Ioi.symm measurableSet_Ioi
    have hband_Ioi_0_int : IntegrableOn (fun t => tap t * dm t * (1 + 2 * sc t)) (Ioi t0) := by
      rw [← Ioc_union_Ioi_eq_Ioi ht0_le_tL]
      exact hband_Ioc_int.union hband_Ioi_L_int
    -- Now split `Ioi t0` at `t1` and at `tL`, and split `Y_all` at `tL`
    have hsp_t1 : ∫ t in Ioi t0, tap t * dm t * (1 + 2 * sc t) =
        (∫ t in t0..t1, tap t * dm t * (1 + 2 * sc t)) + mesoscopicBand prob Gout phi uhat c R g := by
      unfold mesoscopicBand
      rw [intervalIntegral.integral_of_le ht0_le_t1,
        ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hband_Ioi_0_int.mono_set Ioc_subset_Ioi_self) (hband_Ioi_0_int.mono_set (Ioi_subset_Ioi ht0_le_t1)),
        Ioc_union_Ioi_eq_Ioi ht0_le_t1]
    have hsp_tL : ∫ t in Ioi t0, tap t * dm t * (1 + 2 * sc t) =
        (∫ t in t0..tL, tap t * dm t) + 2 * (∫ t in t0..tL, tap t * dm t * sc t) +
        (∫ t in Ioi tL, dm t) + 2 * (∫ t in Ioi tL, dm t * sc t) := by
      rw [← Ioc_union_Ioi_eq_Ioi ht0_le_tL, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hband_Ioc_int hband_Ioi_L_int]
      have h1 : ∫ t in Ioc t0 tL, tap t * dm t * (1 + 2 * sc t) =
          (∫ t in t0..tL, tap t * dm t) + 2 * (∫ t in t0..tL, tap t * dm t * sc t) := by
        rw [intervalIntegral.integral_of_le ht0_le_tL, intervalIntegral.integral_of_le ht0_le_tL,
          ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add htap_dm_int (htap_dm_sc_int.const_mul 2)]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
      have h2 : ∫ t in Ioi tL, tap t * dm t * (1 + 2 * sc t) =
          (∫ t in Ioi tL, dm t) + 2 * (∫ t in Ioi tL, dm t * sc t) := by
        rw [setIntegral_congr_fun measurableSet_Ioi htap_one_Ioi,
          MeasureTheory.integral_add (hdm_int.mono_set (Ioi_subset_Ioi ht0_le_tL))
            ((hdm_sc_int.mono_set (Ioi_subset_Ioi ht0_le_tL)).const_mul 2),
          MeasureTheory.integral_const_mul]
      rw [h1, h2]; ring
    have hY_sp : ∫ t in Ioi t0, dm t * sc t =
        (∫ t in t0..tL, dm t * sc t) + ∫ t in Ioi tL, dm t * sc t := by
      rw [intervalIntegral.integral_of_le ht0_le_tL,
        ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hdm_sc_int.mono_set Ioc_subset_Ioi_self) (hdm_sc_int.mono_set (Ioi_subset_Ioi ht0_le_tL)),
        Ioc_union_Ioi_eq_Ioi ht0_le_tL]
    linarith only [hsp_t1, hsp_tL, hY_sp]
  -- Exact algebraic telescoping identity for `A`
  have h_comb_id :
      lowerPNodes N (lowerH prob phi c g R) +
        prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
        mesoscopicBand prob Gout phi uhat c R g =
      (lowerPNodes N (lowerH prob phi c g R) - (∫ x in (-R)..R, lowerH prob phi c g R x) +
          2 * ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        ((∫ x in (-R)..R, F_re x) + prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
          ∫ t in Ioi tL, dm t) -
        (∫ v in (0 : ℝ)..R, lowerWR R v * F_re v) -
        ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v)) - ∫ t in t0..tL, tap t * dm t) +
        2 * ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
          ∫ t in t0..tL, tap t * dm t * sc t) -
        2 * ((∫ t in t0..tL, dm t * sc t) +
          ∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) -
        (∫ t in t0..t1, tap t * dm t * (1 + 2 * sc t)) +
        (2 * ∫ t in Ioi t0, dm t * sc t) := by
    linarith only [h_band_split, hIR_eq, hOsc_eq]
  rw [h_comb_id]
  have b1 := hRosc hc_r hwf hgood hR
  have b2 := hDiag hc_d hwf hR
  have b3 := hPos hc_p hwf hR
  have b4 := hNeg hc_n hwf hR
  have b5 := hOsc hc_o hwf hR
  have b6 := hWin hc_w hwf hR
  have b7 := hTrunc hc_tr hwf hR
  have b8 := hDualP hc_dp hwf hR
  -- Every error exponent is `≤ c^{-1/2} * log c`
  have hp34 : c ^ (-(3 / 4 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : -(3 / 4 : ℝ) ≤ -(1 / 2 : ℝ))
    have h2 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _; nlinarith only [h1, h2, hlog1]
  have hp23 : c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : -(2 / 3 : ℝ) ≤ -(1 / 2 : ℝ))
    have h2 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _; nlinarith only [h1, h2, hlog1]
  have hp1112 : c ^ (-(11 / 12 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : -(11 / 12 : ℝ) ≤ -(1 / 2 : ℝ))
    have h2 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _; nlinarith only [h1, h2, hlog1]
  have hp2 : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (-2 : ℝ) ≤ -(1 / 2 : ℝ))
    have h2 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _; nlinarith only [h1, h2, hlog1]
  set E := c ^ (-(1 / 2 : ℝ)) * Real.log c
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have h1' : C_r * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R ≤ C_r * C_η * E := by
    have hη_nn : 0 ≤ lowerEta prob phi c g R :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
        div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
    calc C_r * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R
        ≤ C_r * E * C_η := mul_le_mul (mul_le_mul_of_nonneg_left hp34 hCr) heta_le hη_nn (by positivity)
      _ = C_r * C_η * E := by ring
  have h2' : C_d * c ^ (-2 : ℝ) ≤ C_d * E := mul_le_mul_of_nonneg_left hp2 hCd
  have h3' : C_p * c ^ (-2 : ℝ) ≤ C_p * E := mul_le_mul_of_nonneg_left hp2 hCp
  have h4' : C_n * c ^ (-2 : ℝ) ≤ C_n * E := mul_le_mul_of_nonneg_left hp2 hCn
  have h5' : C_o * c ^ (-(2 / 3 : ℝ)) ≤ C_o * E := mul_le_mul_of_nonneg_left hp23 hCo
  have h6' : C_w * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R + c ^ (-2 : ℝ)) ≤ C_w * (C_η + 1) * E := by
    have hη_nn : 0 ≤ lowerEta prob phi c g R :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
        div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
    have ha : c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R ≤ E * C_η :=
      mul_le_mul hp1112 heta_le hη_nn hE_nn
    nlinarith only [hCw, ha, hp2]
  have h7' : C_tr * c ^ (-2 : ℝ) ≤ C_tr * E := mul_le_mul_of_nonneg_left hp2 hCtr
  have h8' : C_dp * (c ^ (-(1 / 2 : ℝ)) * Real.log c + c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R) ≤
      C_dp * (1 + C_η) * E := by
    have hη_nn : 0 ≤ lowerEta prob phi c g R :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
        div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
    have ha : c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R ≤ E * C_η :=
      mul_le_mul hp34 heta_le hη_nn hE_nn
    nlinarith only [hCdp, ha]
  have htri : |(((((((lowerPNodes N (lowerH prob phi c g R) - (∫ x in (-R)..R, lowerH prob phi c g R x) +
          2 * ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        ((∫ x in (-R)..R, F_re x) + prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
          ∫ t in Ioi tL, dm t)) -
        (∫ v in (0 : ℝ)..R, lowerWR R v * F_re v)) -
        ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v)) - ∫ t in t0..tL, tap t * dm t)) +
        2 * ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
          ∫ t in t0..tL, tap t * dm t * sc t)) -
        2 * ((∫ t in t0..tL, dm t * sc t) +
          ∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))) -
        (∫ t in t0..t1, tap t * dm t * (1 + 2 * sc t))) +
        (2 * ∫ t in Ioi t0, dm t * sc t)| ≤ K * E := by
    have hb5' : |2 * ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        ∫ t in t0..tL, tap t * dm t * sc t)| ≤ 2 * (C_o * c ^ (-(2 / 3 : ℝ))) := by
      rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left b5 zero_le_two
    have hb6' : |2 * ((∫ t in t0..tL, dm t * sc t) +
        ∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
        2 * (C_w * (c ^ (-(11 / 12 : ℝ)) * lowerEta prob phi c g R + c ^ (-2 : ℝ))) := by
      rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left b6 zero_le_two
    have hstep := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)) hb5')) hb6')) b7)) b8)
    dsimp only [K]; linarith only [hstep, h1', h2', h3', h4', h5', h6', h7', h8']
  have hKE : K * E ≤ η * c ^ (-(1 / 3 : ℝ)) := by
    have hE_eq : E = (Real.log c / c ^ (1 / 6 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      dsimp only [E]
      have hpow : c ^ (-(1 / 2 : ℝ)) = (c ^ (1 / 6 : ℝ))⁻¹ * c ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      rw [hpow, div_eq_mul_inv]; ring
    rw [hE_eq, ← mul_assoc]
    have hle : K * (Real.log c / c ^ (1 / 6 : ℝ)) ≤ η := by
      have hlog_div : 0 ≤ Real.log c / c ^ (1 / 6 : ℝ) := by positivity
      linarith only [hlim_le, hlog_div]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hc0.le _)
  exact htri.trans hKE

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_dual_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_dual_pairing

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_mesoscopicCombined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_mesoscopicCombined
