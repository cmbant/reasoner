module

public import FormalResearch.ModularBootstrap.GeneralWeight.AssemblyChart
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedEc
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Win

/-!
# General-Weight Mesoscopic Half-Disc Oscillation and Pairing (`cts:rosc-uncond` (3), Step A7a)

For any `prob : FixedWeightProblem` (`hw : 1 ≤ prob.w`) and canonical shifted chart
`phi := gwPhi prob.w hw (jetAmplitude_nullAmp prob)` at a mesoscopic radius
`R ∈ MesoscopicRadiusRange c` (`c^{1/2} / 100 ≤ R ≤ (9 / 400) c^{1/2}`):

* `gw_lowerF_holo_real`: holomorphy, conjugate symmetry, real-axis properties, and `L¹([-R, R]) ≤ 1`
  for `lowerF prob phi c g` on `ball 0 R'` (`R < R'`).
* `gw_window_cov`: exact change of variables `t = Δ_c(φ_c(x))` on any subinterval `[a, b] ⊆ [-R, R]`.
* `gw_mesoscopic_rosc`: Airy half-disc oscillation identity `P_R(H) - I_R(H) + 2 ∫_0^R H(-v) sin(4/3 v^{3/2}) dv = O(c^{-3/4} η_R)`.
* `gw_mesoscopic_D_orth`: `calD_up` / `fsK` pairing
  `∫_{-R}^R Re f(x) fsK(x) dx + ∫_0^R Re f(-v) sin(4/3 v^{3/2}) dv = O(c^{-3/4} η_R)`.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set intervalIntegral Metric
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.SignUncertainty FormalResearch.SignUncertainty.FineOrderSigned
open FormalResearch.HalfDiscCauchy

noncomputable section

/-- **Holomorphy, conjugate symmetry, real-axis bounds, and `L¹` mass for `lowerF prob phi c g`**
at mesoscopic radii `R ∈ MesoscopicRadiusRange c`. -/
theorem gw_lowerF_holo_real (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    let c1 := gwC1 prob.w hw hA
    ∃ cc Cφ : ℝ, 10000 ≤ cc ∧ 0 ≤ Cφ ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          0 < prob.cardyNorm (c / 12) g ∧
          (∃ R' : ℝ, R < R' ∧ R' ≤ lowerRmax c1 c ∧ R' ≤ virasoroAC c ^ 2 / 2 ∧
            DifferentiableOn ℂ (lowerF prob phi c g) (ball 0 R') ∧
            (∀ z ∈ ball (0 : ℂ) R',
              lowerF prob phi c g (starRingEnd ℂ z) = starRingEnd ℂ (lowerF prob phi c g z)) ∧
            (∀ x : ℝ, |x| ≤ R' → (lowerF prob phi c g (x : ℂ)).im = 0) ∧
            (∀ z ∈ closedBall (0 : ℂ) R,
              ‖phi c z - z‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧ ‖deriv (phi c) z - 1‖ ≤ 1 / 2) ∧
            (∀ x : ℝ, |x| ≤ R →
              (phi c (x : ℂ)).im = 0 ∧
              |(phi c (x : ℂ)).re - x| ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧
              |(phi c (x : ℂ)).re| ≤ virasoroAC c ^ 2 / 2 ∧
              1 / 2 ≤ (deriv (phi c) (x : ℂ)).re ∧
              (deriv (phi c) (x : ℂ)).re ≤ 3 / 2 ∧
              (deriv (phi c) (x : ℂ)).im = 0)) ∧
          ∫ x in (-R)..R, ‖lowerF prob phi c g (x : ℂ)‖ ≤ 1 := by
  intro hA phi c1
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  have hc1_pos : 0 < c1 := gwC1_pos prob.w hw hA
  have hev : ∀ᶠ c : ℝ in atTop,
      10000 ≤ c ∧ Q.cQ ≤ c ∧ cc_ch ≤ c ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ lowerRmax c1 c ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 / 4 ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 ∧
      Cφ * c ^ (-1 : ℝ) ≤ 1 / 2 ∧
      1 ≤ c ^ (1 / 2 : ℝ) / 100 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hm1 : Tendsto (fun c : ℝ => Cφ * c ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul Cφ
    filter_upwards [eventually_ge_atTop (10000 : ℝ), eventually_ge_atTop Q.cQ,
      eventually_ge_atTop cc_ch, h12.eventually_ge_atTop 1,
      h16.eventually_ge_atTop (max ((1 / (4 * c1 ^ 2)) * 2) (4 / Q.bV ^ 2)),
      hm13.eventually (Iic_mem_nhds zero_lt_one),
      hm1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        c hc10 hQ hch_c h12_ge h16_ge hm13_le hm1_le
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc12_ge100 : 100 ≤ c ^ (1 / 2 : ℝ) := by linarith
    have hRmax : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ lowerRmax c1 c := by
      unfold lowerRmax; rw [hrp23]
      have h1 : (1 / (4 * c1 ^ 2)) * 2 ≤ c ^ (1 / 6 : ℝ) := (le_max_left _ _).trans h16_ge
      have hb : 0 < 4 * c1 ^ 2 := by positivity
      have h2 : 2 ≤ 4 * c1 ^ 2 * c ^ (1 / 6 : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hb.le
        field_simp [hb.ne'] at this; linarith
      nlinarith
    have hQAC : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 / 4 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have h1 : 4 / Q.bV ^ 2 ≤ c ^ (1 / 6 : ℝ) := (le_max_right _ _).trans h16_ge
      have hb : 0 < Q.bV ^ 2 := sq_pos_of_pos Q.bV_pos
      have h2 : 4 ≤ Q.bV ^ 2 * c ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hb).mp h1; linarith
      nlinarith
    exact ⟨hc10, hQ, hch_c, hRmax, hQAC, hm13_le, hm1_le, h12_ge⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  refine ⟨max cc 10000, Cφ, le_max_right _ _, hCφ, fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc10, hcQ, hc_ch, hRmax_bd, hQAC_bd, hm13_le, hm1_le, h12_ge⟩ :=
    hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hR_ge1 : 1 ≤ R := h12_ge.trans hR.1
  have hR0 : 0 < R := by linarith
  have hg_src : Csrc.src.IsWeaklyFeasible (c / 12) T g := (ofProblem_isWeaklyFeasible_iff prob).mpr hwf
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := by
    have h := Q.cardyNorm_pos hcQ hg_src
    change 0 < (ShiftSource.ofProblem prob).cardyNorm (c / 12) g at h
    rwa [ofProblem_cardyNorm] at h
  obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, hφ_im, hφ_cl, -, -⟩ := hch c hc_ch
  set R' : ℝ := R + 1 / 2
  have hRR' : R < R' := by dsimp [R']; linarith
  have hR'_rmax : R' ≤ lowerRmax c1 c := by dsimp [R']; linarith [hR.2, hRmax_bd]
  have hR'_Q4 : R' ≤ Q.AC c ^ 2 / 4 := by dsimp [R']; linarith [hR.2, hQAC_bd]
  have hQ_le_vir : Q.AC c ^ 2 ≤ virasoroAC c ^ 2 := Q.AC_sq_le_virasoro hc0.le
  have hQ_pos : 0 < Q.AC c ^ 2 := by rw [Q.AC_sq c hc0.le]; have := Q.bV_pos; positivity
  have hR'_vir2 : R' ≤ virasoroAC c ^ 2 / 2 := by linarith
  have hR'_rho : R' < ρ := hR'_rmax.trans_lt hρ_gt
  have hψ_an : AnalyticOnNhd ℂ (psiTilde prob c g) (psiDom c) := by
    have h := Q.analytic hcQ hg_src.1
    change AnalyticOnNhd ℂ (psiTildeSrc (ShiftSource.ofProblem prob) c g) (psiDom c) at h
    rwa [psiTildeSrc_ofProblem] at h
  have hφ_in_Q : ∀ z ∈ ball (0 : ℂ) R', phi c z ∈ closedBall (0 : ℂ) (Q.AC c ^ 2) := fun z hz => by
    have hz_rm : ‖z‖ ≤ lowerRmax c1 c := (mem_ball_zero_iff.mp hz).le.trans hR'_rmax
    have hcl := (hφ_cl z hz_rm).1.trans hm13_le
    rw [mem_closedBall_zero_iff]
    have htri : ‖phi c z‖ ≤ ‖z‖ + ‖phi c z - z‖ := by
      calc ‖phi c z‖ = ‖z + (phi c z - z)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h1 : ‖z‖ ≤ R' := (mem_ball_zero_iff.mp hz).le
    have hR'_ge1 : 1 ≤ R' := by linarith
    linarith
  have hf_diff : DifferentiableOn ℂ (lowerF prob phi c g) (ball 0 R') := by
    intro z hz
    have hφ_at : DifferentiableAt ℂ (phi c) z :=
      hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hR'_rho)))
    have hdφ_at : DifferentiableAt ℂ (deriv (phi c)) z :=
      ((hφ_diff.analyticOnNhd isOpen_ball).deriv z (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hR'_rho))).differentiableAt
    have hψ_at : DifferentiableAt ℂ (psiTilde prob c g) (phi c z) :=
      (hψ_an (phi c z) (Q.closedBall_subset_psiDom hc0 (hφ_in_Q z hz))).differentiableAt
    exact ((hψ_at.comp z hφ_at).mul hdφ_at).differentiableWithinAt
  have hφ_deriv_im : ∀ x : ℝ, |x| ≤ R' → (deriv (phi c) (x : ℂ)).im = 0 := fun x hx => by
    have hx_lt : |x| < ρ := hx.trans_lt hR'_rho
    have hδ : 0 < min (ρ - |x|) (ρ - lowerRmax c1 c) := lt_min (by linarith) (by linarith)
    refine (deriv_ofReal_eq_re isOpen_ball hφ_diff
      (mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_lt)) ?_).2
    refine ⟨min (ρ - |x|) (lowerRmax c1 c - R'), ?_, fun y hy => ?_⟩
    · refine lt_min (by linarith) ?_; dsimp [R']; linarith [hR.2, hRmax_bd]
    · have hy_abs : |y| ≤ lowerRmax c1 c := by
        have h1 : |y - x| < lowerRmax c1 c - R' := lt_of_lt_of_le hy (min_le_right _ _)
        have h2 : |y| ≤ |x| + |y - x| := by
          calc |y| = |x + (y - x)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      exact ⟨mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy_abs.trans_lt hρ_gt),
        hφ_im y hy_abs⟩
  have hf_real : ∀ x : ℝ, |x| ≤ R' → (lowerF prob phi c g (x : ℂ)).im = 0 := fun x hx => by
    have hx_rm : |x| ≤ lowerRmax c1 c := hx.trans hR'_rmax
    have himφ : (phi c (x : ℂ)).im = 0 := hφ_im x hx_rm
    have himd : (deriv (phi c) (x : ℂ)).im = 0 := hφ_deriv_im x hx
    have hφ_eq : phi c (x : ℂ) = (((phi c (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl himφ
    have hφ_abs : |(phi c (x : ℂ)).re| ≤ virasoroAC c ^ 2 := by
      have hcl := (hφ_cl (x : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_rm)).1.trans hm13_le
      have hd : |(phi c (x : ℂ)).re - x| ≤ 1 := by
        have : (phi c (x : ℂ)).re - x = (phi c (x : ℂ) - (x : ℂ)).re := by simp
        rw [this]; exact (Complex.abs_re_le_norm _).trans hcl
      have h1 : |(phi c (x : ℂ)).re| ≤ |x| + |(phi c (x : ℂ)).re - x| := by
        calc |(phi c (x : ℂ)).re| = |x + ((phi c (x : ℂ)).re - x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hR'_ge1 : 1 ≤ R' := by linarith
      linarith [hR'_Q4, hQ_le_vir]
    have hψ_im : (psiTilde prob c g (phi c (x : ℂ))).im = 0 := by
      rw [hφ_eq]; exact psiTilde_im_ofReal prob hc0 hwf.1 hφ_abs
    unfold lowerF
    rw [Complex.mul_im, hψ_im, himd]; ring
  have hf_conj : ∀ z ∈ ball (0 : ℂ) R',
      lowerF prob phi c g (starRingEnd ℂ z) = starRingEnd ℂ (lowerF prob phi c g z) :=
    conj_symm_ofReal_ball (by linarith) hf_diff fun x hx => hf_real x hx.le
  have hφ_cl_R : ∀ z ∈ closedBall (0 : ℂ) R,
      ‖phi c z - z‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧ ‖deriv (phi c) z - 1‖ ≤ 1 / 2 := fun z hz => by
    have hz_rm : ‖z‖ ≤ lowerRmax c1 c := (mem_closedBall_zero_iff.mp hz).trans (hRR'.le.trans hR'_rmax)
    exact ⟨(hφ_cl z hz_rm).1, (hφ_cl z hz_rm).2.trans hm1_le⟩
  have hφ_real_R : ∀ x : ℝ, |x| ≤ R →
      (phi c (x : ℂ)).im = 0 ∧
      |(phi c (x : ℂ)).re - x| ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧
      |(phi c (x : ℂ)).re| ≤ virasoroAC c ^ 2 / 2 ∧
      1 / 2 ≤ (deriv (phi c) (x : ℂ)).re ∧
      (deriv (phi c) (x : ℂ)).re ≤ 3 / 2 ∧
      (deriv (phi c) (x : ℂ)).im = 0 := fun x hx => by
    have hx_rm : |x| ≤ lowerRmax c1 c := hx.trans (hRR'.le.trans hR'_rmax)
    have hcl := hφ_cl_R (x : ℂ) (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx))
    have hre_diff : |(phi c (x : ℂ)).re - x| ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by
      have : (phi c (x : ℂ)).re - x = (phi c (x : ℂ) - (x : ℂ)).re := by simp
      rw [this]; exact (Complex.abs_re_le_norm _).trans hcl.1
    have hd_re : |(deriv (phi c) (x : ℂ)).re - 1| ≤ 1 / 2 := by
      have : (deriv (phi c) (x : ℂ)).re - 1 = (deriv (phi c) (x : ℂ) - 1).re := by simp
      rw [this]; exact (Complex.abs_re_le_norm _).trans hcl.2
    have hφ_abs : |(phi c (x : ℂ)).re| ≤ virasoroAC c ^ 2 / 2 := by
      have h1 : |(phi c (x : ℂ)).re| ≤ |x| + |(phi c (x : ℂ)).re - x| := by
        calc |(phi c (x : ℂ)).re| = |x + ((phi c (x : ℂ)).re - x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith [hre_diff, hm13_le, hR'_Q4, hQ_le_vir]
    exact ⟨hφ_im x hx_rm, hre_diff, hφ_abs, (abs_le.mp hd_re).1 |> fun h => by linarith,
      (abs_le.mp hd_re).2 |> fun h => by linarith, hφ_deriv_im x (hx.trans hRR'.le)⟩
  -- `L¹([-R, R]) ≤ 1` by change of variables `ut = (phi c x).re` and `Q.part3`
  have hL1 : ∫ x in (-R)..R, ‖lowerF prob phi c g (x : ℂ)‖ ≤ 1 := by
    let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
    have hderiv_pos : ∀ x ∈ Icc (-R) R,
        HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x ∧ 0 < (deriv (phi c) (x : ℂ)).re := fun x hx => by
      have hx_rm : |x| ≤ lowerRmax c1 c := (abs_le.mpr hx).trans (hRR'.le.trans hR'_rmax)
      have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_rm.trans_lt hρ_gt)))).hasDerivAt
      exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal,
        by linarith [(hφ_real_R x (abs_le.mpr hx)).2.2.2.1]⟩
    have hderiv_cont : ContinuousOn (fun x : ℝ => (deriv (phi c) (x : ℂ)).re) (Icc (-R) R) :=
      Complex.continuous_re.comp_continuousOn
        (((hφ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn).comp Complex.continuous_ofReal.continuousOn
          fun x hx => mem_ball_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact (abs_le.mpr hx).trans_lt (hRR'.trans hR'_rho)))
    have hphiR_in_Q : ∀ x ∈ Icc (-R) R, |phiR x| ≤ Q.AC c ^ 2 := fun x hx => by
      have h1 := (hφ_real_R x (abs_le.mpr hx)).2.1.trans hm13_le
      have h2 : |phiR x| ≤ |x| + |phiR x - x| := by
        calc |phiR x| = |x + (phiR x - x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith [abs_le.mpr hx, hR'_Q4]
    have hcont_psi_norm : ContinuousOn (fun ut : ℝ => ‖psiTilde prob c g (ut : ℂ)‖)
        (phiR '' uIcc (-R) R) := by
      refine continuous_norm.comp_continuousOn (hψ_an.continuousOn.comp Complex.continuous_ofReal.continuousOn ?_)
      rintro ut ⟨x, hx, rfl⟩
      rw [uIcc_of_le (by linarith)] at hx
      exact Q.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hphiR_in_Q x hx))
    have hnorm_eq : ∀ x ∈ uIcc (-R) R,
        ‖lowerF prob phi c g (x : ℂ)‖ =
          ‖psiTilde prob c g ((phiR x : ℝ) : ℂ)‖ * (deriv (phi c) (x : ℂ)).re := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      obtain ⟨him, _, _, hge, _, himd⟩ := hφ_real_R x (abs_le.mpr hx)
      have heq_phi : phi c (x : ℂ) = ((phiR x : ℝ) : ℂ) := Complex.ext rfl him
      have heq_d : deriv (phi c) (x : ℂ) = (((deriv (phi c) (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl himd
      unfold lowerF
      conv_lhs => rw [heq_phi, heq_d]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hcov : ∫ x in (-R)..R, ‖lowerF prob phi c g (x : ℂ)‖ =
        ∫ ut in (phiR (-R))..(phiR R), ‖psiTilde prob c g (ut : ℂ)‖ := by
      rw [intervalIntegral.integral_congr hnorm_eq]
      refine intervalIntegral.integral_comp_mul_deriv' (fun x hx => ?_)
        (by rwa [uIcc_of_le (by linarith)]) hcont_psi_norm
      rw [uIcc_of_le (by linarith)] at hx
      exact (hderiv_pos x hx).1
    have hphi_le : phiR (-R) ≤ phiR R := by
      have hmono : MonotoneOn phiR (Icc (-R) R) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-R) R)
          (fun x hx => (hderiv_pos x hx).1.continuousAt.continuousWithinAt)
          (fun x hx => (hderiv_pos x (interior_subset hx)).1.hasDerivWithinAt)
          (fun x hx => (hderiv_pos x (interior_subset hx)).2.le)
      exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hlo_Q : -(Q.AC c ^ 2) ≤ phiR (-R) :=
      (abs_le.mp (hphiR_in_Q (-R) ⟨le_rfl, by linarith⟩)).1
    have hhi_Q : phiR R ≤ Q.AC c ^ 2 :=
      (abs_le.mp (hphiR_in_Q R ⟨by linarith, le_rfl⟩)).2
    have hcont_all : ContinuousOn (fun ut : ℝ => ‖psiTilde prob c g (ut : ℂ)‖)
        (Icc (-(Q.AC c ^ 2)) (Q.AC c ^ 2)) :=
      continuous_norm.comp_continuousOn (hψ_an.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun ut hut => Q.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hut)))
    have hQ3_L1 : ∫ ut in (-(Q.AC c ^ 2))..(Q.AC c ^ 2), ‖psiTilde prob c g (ut : ℂ)‖ ≤ 1 := by
      have hsf := Q.isSlackZero hcQ hg_src
      have h := (Q.part3 hcQ hsf).2.1
      change ∫ ut in (-(Q.AC c ^ 2))..(Q.AC c ^ 2), ‖psiTildeSrc (ShiftSource.ofProblem prob) c g (ut : ℂ)‖ ≤ 1 at h
      rwa [psiTildeSrc_ofProblem] at h
    have hi1 : IntervalIntegrable (fun ut : ℝ => ‖psiTilde prob c g (ut : ℂ)‖) volume (-(Q.AC c ^ 2)) (phiR (-R)) :=
      (hcont_all.mono (Icc_subset_Icc le_rfl (hphi_le.trans hhi_Q))).intervalIntegrable_of_Icc hlo_Q
    have hi2 : IntervalIntegrable (fun ut : ℝ => ‖psiTilde prob c g (ut : ℂ)‖) volume (phiR (-R)) (phiR R) :=
      (hcont_all.mono (Icc_subset_Icc hlo_Q hhi_Q)).intervalIntegrable_of_Icc hphi_le
    have hi3 : IntervalIntegrable (fun ut : ℝ => ‖psiTilde prob c g (ut : ℂ)‖) volume (phiR R) (Q.AC c ^ 2) :=
      (hcont_all.mono (Icc_subset_Icc (hlo_Q.trans hphi_le) le_rfl)).intervalIntegrable_of_Icc hhi_Q
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hnn1 : 0 ≤ ∫ ut in (-(Q.AC c ^ 2))..(phiR (-R)), ‖psiTilde prob c g (ut : ℂ)‖ :=
      intervalIntegral.integral_nonneg hlo_Q fun _ _ => norm_nonneg _
    have hnn3 : 0 ≤ ∫ ut in (phiR R)..(Q.AC c ^ 2), ‖psiTilde prob c g (ut : ℂ)‖ :=
      intervalIntegral.integral_nonneg hhi_Q fun _ _ => norm_nonneg _
    rw [hcov]; linarith
  exact ⟨hM_pos, ⟨R', hRR', hR'_rmax, hR'_vir2, hf_diff, hf_conj, hf_real, hφ_cl_R, hφ_real_R⟩, hL1⟩

/-- **Exact change of variables `t = Δ_c(φ_c(x))`** on any subinterval `[a, b] ⊆ [-R, R]`
for `R ∈ MesoscopicRadiusRange c`. -/
theorem gw_window_cov (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc : ℝ, 10000 ≤ cc ∧
      ∀ {c T R a b : ℝ} {g W_t : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
        -R ≤ a → a ≤ b → b ≤ R →
        ContinuousOn W_t (Icc (virasoroDeltaChart c (phi c (b : ℂ)).re)
          (virasoroDeltaChart c (phi c (a : ℂ)).re)) →
        ∫ t in (virasoroDeltaChart c (phi c (b : ℂ)).re)..
            (virasoroDeltaChart c (phi c (a : ℂ)).re),
            (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t =
          ∫ x in a..b, (lowerF prob phi c g (x : ℂ)).re *
            W_t (virasoroDeltaChart c (phi c (x : ℂ)).re) := by
  intro hA phi
  obtain ⟨cc_h, Cφ, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_ch, _, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  refine ⟨max cc_h cc_ch, hcc10.trans (le_max_left _ _),
    fun {c T R a b g W_t} hc hwf hR ha hab hb hWt => ?_⟩
  have hc_h : cc_h ≤ c := (le_max_left _ _).trans hc
  have hc_ch : cc_ch ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hcc10, hc_h]
  obtain ⟨_, ⟨R', hRR', hR'_rmax, _, _, _, _, _, hφ_R⟩, _⟩ := hHolo hc_h hwf hR
  obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, -, -, -, -⟩ := hch c hc_ch
  let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
  let tMap : ℝ → ℝ := fun x => virasoroDeltaChart c (phiR x)
  have hR'_rho : R' < ρ := hR'_rmax.trans_lt hρ_gt
  have hsub_Icc : Icc a b ⊆ Icc (-R) R := Icc_subset_Icc ha hb
  have hphiR_diff : ∀ x ∈ Icc a b, HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x := fun x hx => by
    have hx_R : |x| ≤ R := abs_le.mpr (hsub_Icc hx)
    have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_R.trans_lt (hRR'.trans hR'_rho))))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  have hphiR_A2 : ∀ x ∈ Icc a b, |phiR x| ≤ virasoroAC c ^ 2 := fun x hx => by
    have h1 := (hφ_R x (abs_le.mpr (hsub_Icc hx))).2.2.1
    have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
    linarith
  have htMap_diff : ∀ x ∈ uIcc a b,
      HasDerivAt tMap (deriv (virasoroDeltaChart c) (phiR x) * (deriv (phi c) (x : ℂ)).re) x := fun x hx => by
    rw [uIcc_of_le hab] at hx
    have hΔ_d : HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) (phiR x)) (phiR x) := by
      have hd := virasoroDeltaChart_hasDerivAt hc0 (hphiR_A2 x hx)
      exact hd.deriv ▸ hd
    exact hΔ_d.comp x (hphiR_diff x hx)
  have hphiR_cont : ContinuousOn phiR (Icc a b) := fun x hx => (hphiR_diff x hx).continuousAt.continuousWithinAt
  have hphiR_mono : MonotoneOn phiR (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hphiR_cont
      (fun x hx => (hphiR_diff x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by linarith [(hφ_R x (abs_le.mpr (hsub_Icc (interior_subset hx)))).2.2.2.1])
  have htMap_img : tMap '' uIcc a b ⊆ Icc (tMap b) (tMap a) := by
    rintro t ⟨x, hx, rfl⟩
    rw [uIcc_of_le hab] at hx
    have hA2_mem : ∀ y ∈ Icc a b, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
      fun y hy => abs_le.mp (hphiR_A2 y hy)
    exact ⟨(virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem x hx) (hA2_mem b ⟨hab, le_rfl⟩)
        (hphiR_mono hx ⟨hab, le_rfl⟩ hx.2),
      (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem a ⟨le_rfl, hab⟩) (hA2_mem x hx)
        (hphiR_mono ⟨le_rfl, hab⟩ hx hx.1)⟩
  have hΔ_deriv_cont : ContinuousOn (deriv (virasoroDeltaChart c))
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
    (continuousOn_deriv_virasoroDeltaChart hc0 le_rfl le_rfl (by linarith [sq_nonneg (virasoroAC c)])).mono
      (by rw [uIcc_of_le (by linarith [sq_nonneg (virasoroAC c)])])
  have hd_cont : ContinuousOn (fun x : ℝ => deriv (virasoroDeltaChart c) (phiR x) * (deriv (phi c) (x : ℂ)).re)
      (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine (hΔ_deriv_cont.comp hphiR_cont fun x hx => abs_le.mp (hphiR_A2 x hx)).mul ?_
    exact Complex.continuous_re.comp_continuousOn
      (((hφ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn).comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_le.mpr (hsub_Icc hx)).trans_lt (hRR'.trans hR'_rho)))
  have hdm_cont : ContinuousOn (fun t : ℝ => (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t)
      (tMap '' uIcc a b) := by
    have hsub : tMap '' uIcc a b ⊆ Icc (tMap b) (tMap a) := htMap_img
    have ht_pos : ∀ t ∈ Icc (tMap b) (tMap a), 0 ≤ t := fun t ht =>
      le_trans (virasoroDeltaChart_pos hc0 (hphiR_A2 b ⟨hab, le_rfl⟩)).le ht.1
    have hg_c : ContinuousOn g (Icc (tMap b) (tMap a)) := hwf.1.cont.mono fun t ht => ht_pos t ht
    have hV_c : ContinuousOn (prob.cardyV (c / 12)) (Icc (tMap b) (tMap a)) :=
      (continuous_cardyV prob (c / 12)).continuousOn
    exact (((hg_c.mul hV_c).div_const _).mul hWt).mono hsub
  have hcov := intervalIntegral.integral_comp_mul_deriv' htMap_diff hd_cont hdm_cont
  change ∫ t in (tMap b)..(tMap a), (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t =
    ∫ x in a..b, (lowerF prob phi c g (x : ℂ)).re * W_t (tMap x)
  rw [intervalIntegral.integral_symm (tMap a) (tMap b)]
  rw [← hcov, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  obtain ⟨himφ, _, _, _, _, himd⟩ := hφ_R x (abs_le.mpr (hsub_Icc hx))
  have hφ_eq : phi c (x : ℂ) = ((phiR x : ℝ) : ℂ) := Complex.ext rfl himφ
  have hψ_im : (psiTilde prob c g ((phiR x : ℝ) : ℂ)).im = 0 :=
    psiTilde_im_ofReal prob hc0 hwf.1 (hphiR_A2 x hx)
  have hψ_re : (psiTilde prob c g ((phiR x : ℝ) : ℂ)).re =
      (prob.cardyNorm (c / 12) g)⁻¹ * (-(deriv (virasoroDeltaChart c) (phiR x))) *
        (g (tMap x) * prob.cardyV (c / 12) (tMap x)) :=
    psiTilde_re_ofReal prob hc0 hwf.1 (hphiR_A2 x hx)
  have hF_re : (lowerF prob phi c g (x : ℂ)).re =
      (psiTilde prob c g ((phiR x : ℝ) : ℂ)).re * (deriv (phi c) (x : ℂ)).re := by
    unfold lowerF
    rw [hφ_eq, Complex.mul_re, hψ_im, zero_mul, sub_zero]
  simp only [Function.comp_apply]
  rw [hF_re, hψ_re]; ring

/-- **Step A7a (`gw_mesoscopic_rosc`, `cts:rosc` at mesoscopic `R ~ c^{1/2}`)**:
`|P_R(H) - I_R(H) + 2 ∫_0^R H(-v) sin(4/3 v^{3/2}) dv| ≤ C c^{-3/4} η_R`. -/
theorem gw_mesoscopic_rosc (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {N : ℕ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerGoodCircle N R → MesoscopicRadiusRange c R →
          |lowerPNodes N (lowerH prob phi c g R) -
              (∫ x in (-R)..R, lowerH prob phi c g R x) +
              2 * ∫ v in (0 : ℝ)..R,
                lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
            C * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by
  intro hA phi
  obtain ⟨cc_h, Cφ, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨Ccmp, R₀, hCcmp, hcmp⟩ := airyRplusComparison
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ Q.cQ ≤ c ∧ 10000 ≤ c ∧
      max R₀ 4 ≤ c ^ (1 / 2 : ℝ) / 100 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ Q.AC c ^ 2 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop Q.cQ,
      eventually_ge_atTop (10000 : ℝ), h12.eventually_ge_atTop (max R₀ 4),
      h16.eventually_ge_atTop (1 / Q.bV ^ 2)] with c h1 h2 h3 h4 h5
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hQA : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have hb : 0 < Q.bV ^ 2 := sq_pos_of_pos Q.bV_pos
      have h6 : 1 ≤ Q.bV ^ 2 * c ^ (1 / 6 : ℝ) := by have := (div_le_iff₀ hb).mp h5; linarith
      nlinarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    exact ⟨h1, h2, h3, h4, hQA⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_rosc : ℝ := Ccmp * (100 : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨max cc 10000, C_rosc, le_max_right _ _, by dsimp [C_rosc]; positivity,
    fun {c T R N g} hc hwf hgood hR => ?_⟩
  obtain ⟨hc_h, hcQ, hc10, hR_lo_bd, hQA_bd⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hR_lo : R₀ ≤ R ∧ 4 ≤ R := ⟨(le_max_left _ _).trans (hR_lo_bd.trans hR.1),
    (le_max_right _ _).trans (hR_lo_bd.trans hR.1)⟩
  have hR0 : 0 < R := by linarith only [hR_lo.2]
  obtain ⟨_, ⟨R', hRR', _, _, hf_diff, hf_conj, hf_real, _, _⟩, _⟩ := hHolo hc_h hwf hR
  have hAi_ne : ∀ u : ℂ, ‖u‖ = R → airyAiC u ≠ 0 := fun u hu h0 => by
    have hlb := hgood.1 u hu
    rw [h0, norm_zero, zero_pow two_ne_zero] at hlb
    have hpos : 0 < 1 / (25 * π) * (1 + R) ^ (-(1 / 2 : ℝ)) * airyEnv u := by
      have := airyEnv_pos u; positivity
    linarith only [hlb, hpos]
  obtain ⟨N', hN', hD'⟩ := airy_circleData hR0 hAi_ne
  have hNN' : N' = N := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hgood.2 (N' + 1) (by omega)).mp (by omega)
      rw [abs_of_neg (airyZero_neg (N' + 1))] at h1
      have h2 := (hN' (N' + 1) (by omega)).mpr h1; omega
    · have h1 := (hN' (N + 1) (by omega)).mp (by omega)
      rw [← abs_of_neg (airyZero_neg (N + 1))] at h1
      have h2 := (hgood.2 (N + 1) (by omega)).mpr h1; omega
  have hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R := hNN' ▸ hD'
  have hcmpR : ∀ θ ∈ Icc (0 : ℝ) π, ‖ctW6 R (circleMap 0 R θ)‖ *
      ‖airyRplus (circleMap 0 R θ) - 2 * airyUpE (circleMap 0 R θ)‖ ≤
        (Ccmp * R ^ (-(3 / 2 : ℝ))) * ‖airyUpE (circleMap 0 R θ)‖ := fun θ hθ =>
    hcmp R hR_lo.1 hgood.1 θ hθ
  have hrosc := airy_halfdisc_rosc hD hRR' (ctW6_diff R).differentiableOn hf_diff
    (fun z hz => by rw [ctW6_conj, hf_conj z hz, ← map_mul]) hcmpR
  have hlhs_eq : ((∑ n ∈ Finset.Icc 1 N, (ctW6 R (airyZero n : ℂ) *
        lowerF prob phi c g (airyZero n : ℂ)) / (deriv airyAiC (airyZero n : ℂ)) ^ 2) -
        (∫ x in (-R)..R, ctW6 R (x : ℂ) * lowerF prob phi c g (x : ℂ))) +
        2 * ((∫ v in (0 : ℝ)..R,
          (ctW6 R (-(v : ℂ)) * lowerF prob phi c g (-(v : ℂ))).re *
            Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) : ℝ) : ℂ) =
      (((lowerPNodes N (lowerH prob phi c g R) -
          (∫ x in (-R)..R, lowerH prob phi c g R x)) +
          2 * ∫ v in (0 : ℝ)..R,
            lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
    have hW_real : ∀ x : ℝ, ctW6 R (x : ℂ) = ((lowerW6 R x : ℝ) : ℂ) := fun x => by
      unfold ctW6 lowerW6; push_cast; ring
    have hnode : ∑ n ∈ Finset.Icc 1 N, (ctW6 R (airyZero n : ℂ) *
          lowerF prob phi c g (airyZero n : ℂ)) / (deriv airyAiC (airyZero n : ℂ)) ^ 2 =
        ((lowerPNodes N (lowerH prob phi c g R) : ℝ) : ℂ) := by
      unfold lowerPNodes lowerH; push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have han_lt : |airyZero n| < R := (hgood.2 n (Finset.mem_Icc.mp hn).1).mp (Finset.mem_Icc.mp hn).2
      have hfn_eq : lowerF prob phi c g (airyZero n : ℂ) =
          (((lowerF prob phi c g (airyZero n : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (hf_real (airyZero n) (han_lt.le.trans hRR'.le))
      rw [hW_real, deriv_airyAiC_ofReal]
      conv_lhs => rw [hfn_eq]
    have hintR : ∫ x in (-R)..R, ctW6 R (x : ℂ) * lowerF prob phi c g (x : ℂ) =
        ((∫ x in (-R)..R, lowerH prob phi c g R x : ℝ) : ℂ) := by
      have hfun : EqOn (fun x : ℝ => ctW6 R (x : ℂ) * lowerF prob phi c g (x : ℂ))
          (fun x : ℝ => ((lowerH prob phi c g R x : ℝ) : ℂ)) (uIcc (-R) R) := by
        intro x hx
        rw [uIcc_of_le (by linarith only [hR0])] at hx
        have hfeq : lowerF prob phi c g (x : ℂ) = (((lowerF prob phi c g (x : ℂ)).re : ℝ) : ℂ) :=
          Complex.ext rfl (hf_real x ((abs_le.mpr hx).trans hRR'.le))
        dsimp only; unfold lowerH; rw [hW_real]; conv_lhs => rw [hfeq]
        push_cast; rfl
      rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_ofReal]
    have hosc : ∫ v in (0 : ℝ)..R,
          (ctW6 R (-(v : ℂ)) * lowerF prob phi c g (-(v : ℂ))).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) =
        ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hR0.le] at hv
      have hnv : -(v : ℂ) = ((-v : ℝ) : ℂ) := by push_cast; rfl
      rw [hnv, hW_real]
      have hfeq : lowerF prob phi c g ((-v : ℝ) : ℂ) =
          (((lowerF prob phi c g ((-v : ℝ) : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (hf_real (-v) (by rw [abs_neg, abs_of_nonneg hv.1]; exact hv.2.trans hRR'.le))
      unfold lowerH; conv_lhs => rw [hfeq]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hnode, hintR, hosc]; push_cast; ring
  rw [hlhs_eq, Complex.norm_real, Real.norm_eq_abs] at hrosc
  have hψ_sph : ContinuousOn (psiTilde prob c g) (sphere 0 R) := by
    have han := Q.analytic hcQ ((ofProblem_testClass_iff prob).mpr hwf.1)
    change AnalyticOnNhd ℂ (psiTildeSrc (ShiftSource.ofProblem prob) c g) (psiDom c) at han
    rw [psiTildeSrc_ofProblem] at han
    exact han.continuousOn.mono fun z hz => Q.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans (hR.2.trans hQA_bd)))
  have hF_sph : ContinuousOn (lowerF prob phi c g) (sphere 0 R) :=
    hf_diff.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRR'])
  have heta_half := ctEta_ge_half hR0 hψ_sph hF_sph
  have heta_eq : (∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ *
      ‖airyUpE (circleMap 0 R θ)‖) ≤ lowerEta prob phi c g R := heta_half
  have hR32 : R ^ (-(3 / 2 : ℝ)) ≤ (100 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)) := by
    have h1 : R ^ (-(3 / 2 : ℝ)) ≤ (c ^ (1 / 2 : ℝ) / 100) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR.1 (by norm_num)
    have h2 : (c ^ (1 / 2 : ℝ) / 100) ^ (-(3 / 2 : ℝ)) = (100 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hc0.le _) (by positivity),
        ← Real.rpow_mul hc0.le, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      norm_num; ring
    exact h1.trans_eq h2
  have h_eta_nn : 0 ≤ lowerEta prob phi c g R :=
    le_trans (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity) heta_eq
  have hrosc' : |lowerPNodes N (lowerH prob phi c g R) - (∫ x in (-R)..R, lowerH prob phi c g R x) +
        2 * ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      (Ccmp * R ^ (-(3 / 2 : ℝ))) *
        ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ := by
    refine hrosc.trans_eq ?_
    have hmul : ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ =
        R * ∫ θ in (0 : ℝ)..π, ‖lowerF prob phi c g (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hmul]; ring
  calc |lowerPNodes N (lowerH prob phi c g R) - (∫ x in (-R)..R, lowerH prob phi c g R x) +
          2 * ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))|
      ≤ (Ccmp * R ^ (-(3 / 2 : ℝ))) *
          ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ := hrosc'
    _ ≤ (Ccmp * R ^ (-(3 / 2 : ℝ))) * lowerEta prob phi c g R :=
          mul_le_mul_of_nonneg_left heta_eq (by positivity)
    _ ≤ (Ccmp * ((100 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)))) * lowerEta prob phi c g R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR32 hCcmp) h_eta_nn
    _ = C_rosc * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by dsimp [C_rosc]; ring

/-- **Step A7a (`gw_mesoscopic_D_orth`, `cts:D-orth` / `fs_pairing` at mesoscopic `R ~ c^{1/2}`)**:
`|∫_{-R}^R Re f(x) fsK(x) dx + ∫_0^R Re f(-v) sin(4/3 v^{3/2}) dv| ≤ C c^{-3/4} η_R`. -/
theorem gw_mesoscopic_D_orth (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |(∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x) +
            ∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
            C * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by
  intro hA phi
  obtain ⟨cc_h, _, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ Q.cQ ≤ c ∧ 10000 ≤ c ∧
      1 ≤ c ^ (1 / 2 : ℝ) / 100 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ Q.AC c ^ 2 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop Q.cQ,
      eventually_ge_atTop (10000 : ℝ), h12.eventually_ge_atTop 1,
      h16.eventually_ge_atTop (1 / Q.bV ^ 2)] with c h1 h2 h3 h4 h5
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hQA : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have hb : 0 < Q.bV ^ 2 := sq_pos_of_pos Q.bV_pos
      have h6 : 1 ≤ Q.bV ^ 2 * c ^ (1 / 6 : ℝ) := by have := (div_le_iff₀ hb).mp h5; linarith
      nlinarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    exact ⟨h1, h2, h3, h4, hQA⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_D : ℝ := 11 * (100 : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨max cc 10000, C_D, le_max_right _ _, by dsimp [C_D]; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hcQ, hc10, hR1_bd, hQA_bd⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hR1 : 1 ≤ R := hR1_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨_, ⟨R', hRR', _, _, hf_diff, _, hf_real, _, _⟩, _⟩ := hHolo hc_h hwf hR
  have hD_orth := virasoro_D_orth_of_holo hR1 hRR' hf_diff (fun x hx => hf_real x (hx.trans hRR'.le))
  have hF_re_c : ContinuousOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hD_c : ContinuousOn (fun x : ℝ => (calD_up (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_calD_up.comp Complex.continuous_ofReal.continuousOn
      fun x hx => ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx, by simp⟩)
  have hE_c : ContinuousOn (fun x : ℝ => (airyUpE (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn
      fun _ _ => by simp)
  have hfsK_split : (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * fsK x) =
      (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * (calD_up (x : ℂ)).im) +
      (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * (airyUpE (x : ℂ)).im) := by
    have hiD : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * (calD_up (x : ℂ)).im) volume (-R) R :=
      (hF_re_c.mul hD_c).intervalIntegrable_of_Icc (by linarith)
    have hiE : IntervalIntegrable (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re * (airyUpE (x : ℂ)).im) volume (-R) R :=
      (hF_re_c.mul hE_c).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add hiD hiE]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← calD_up_im_add_airyUpE_im_eq_fsK x]; ring
  rw [hfsK_split, airyUpE_pairing_eq hR0 hF_re_c, add_assoc, neg_add_cancel, add_zero]
  have hψ_sph : ContinuousOn (psiTilde prob c g) (sphere 0 R) := by
    have han := Q.analytic hcQ ((ofProblem_testClass_iff prob).mpr hwf.1)
    change AnalyticOnNhd ℂ (psiTildeSrc (ShiftSource.ofProblem prob) c g) (psiDom c) at han
    rw [psiTildeSrc_ofProblem] at han
    exact han.continuousOn.mono fun z hz => Q.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans (hR.2.trans hQA_bd)))
  have hF_sph : ContinuousOn (lowerF prob phi c g) (sphere 0 R) :=
    hf_diff.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRR'])
  have heta_half : (∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) ≤ lowerEta prob phi c g R := by
    rw [half_eta_eq hR0]
    exact ctEta_ge_half hR0 hψ_sph hF_sph
  have hR32 : R ^ (-(3 / 2 : ℝ)) ≤ (100 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)) := by
    have h1 : R ^ (-(3 / 2 : ℝ)) ≤ (c ^ (1 / 2 : ℝ) / 100) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR.1 (by norm_num)
    have h2 : (c ^ (1 / 2 : ℝ) / 100) ^ (-(3 / 2 : ℝ)) = (100 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hc0.le _) (by positivity),
        ← Real.rpow_mul hc0.le, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      norm_num; ring
    exact h1.trans_eq h2
  have h_eta_nn : 0 ≤ lowerEta prob phi c g R :=
    le_trans (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      div_nonneg (mul_nonneg hR0.le (norm_nonneg _)) (airyEnv_pos _).le) heta_half
  calc |∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re * (calD_up (x : ℂ)).im|
      ≤ (11 * R ^ (-(3 / 2 : ℝ))) *
          ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := hD_orth
    _ ≤ (11 * R ^ (-(3 / 2 : ℝ))) * lowerEta prob phi c g R :=
          mul_le_mul_of_nonneg_left heta_half (by positivity)
    _ ≤ (11 * ((100 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(3 / 4 : ℝ)))) * lowerEta prob phi c g R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR32 (by norm_num)) h_eta_nn
    _ = C_D * c ^ (-(3 / 4 : ℝ)) * lowerEta prob phi c g R := by dsimp [C_D]; ring

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_lowerF_holo_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_lowerF_holo_real

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_window_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_window_cov

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_rosc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_rosc

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_D_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_D_orth
