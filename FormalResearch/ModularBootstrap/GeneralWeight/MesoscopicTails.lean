module

public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicWindow
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQUniform

/-!
# General-Weight Mesoscopic Tail, Positive-Lobe, Taper, and Truncation Bounds (Step A7c)

For any `prob : FixedWeightProblem` (`hw : 1 ≤ prob.w`) and canonical shifted chart
`(phi, uhat) := (gwPhi prob.w hw hA, gwUhat prob.w hw hA)` at a mesoscopic radius
`R ∈ MesoscopicRadiusRange c` (`c^{1/2} / 100 ≤ R ≤ (9 / 400) c^{1/2}`):

* `gw_mesoscopic_tail_bound`: `∫ t in Ioc 0 (Δ_c(φ_c(R))), |g t| V / M ≤ C c^{-2}`
  (from `lemmaQSrc_part1_uniform` on `[0, Δ_c(A_c²)]` and `LemmaQSrcData.part2` on `[φ_c(R), A_c²]`).
* `gw_mesoscopic_diag_mass`: `|∫_{-R}^R Re f + g_vac/(2π M) + ∫_{Δ_c(φ_c(-R))}^∞ dm| ≤ C c^{-2}`.
* `gw_mesoscopic_pos_lobe_taper`: `|∫_0^R lowerWR R v Re f(v) dv| ≤ C c^{-2}`
  (using `LemmaQSrcData.part2` for `∫_2^R v^{12} |f(v)| = O(1)` and mass `≤ 1` on `[0, 2]`).
* `gw_mesoscopic_neg_taper`: `|∫_0^R lowerWR R v Re f(-v) dv - ∫_{Δ_c(0)}^{Δ_c(φ_c(-R))} tap * dm| ≤ C c^{-2}`.
* `gw_mesoscopic_taper_osc`:
  `|∫_0^R lowerWR R v Re f(-v) sin(4/3 v^{3/2}) dv + ∫_{Δ_c(0)}^{Δ_c(φ_c(-R))} tap * dm * sc| ≤ C c^{-2/3}`.
* `gw_mesoscopic_taper_trunc`:
  `|∫_{Δ_c(0)}^{Δ_c(-c^{1/3})} tap * dm * (1 + 2 sc)| ≤ C c^{-2}`.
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

/-- Elementary taper upper bound: for `0 < R` and `|v| ≤ R`, `0 ≤ lowerWR R v ≤ 2 (|v| / R)^12`
and `lowerWR R v ≤ 1`. -/
lemma lowerWR_bounds {R v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) :
    0 ≤ lowerWR R v ∧ lowerWR R v ≤ 1 ∧ lowerWR R v ≤ 2 * (|v| / R) ^ 12 := by
  have ht_nn : 0 ≤ (|v| / R) ^ 12 := by positivity
  have ht_le1 : (|v| / R) ^ 12 ≤ 1 := by
    have h1 : |v| / R ≤ 1 := (div_le_one hR).mpr hv
    exact pow_le_one₀ (by positivity) h1
  have heq : lowerWR R v = 1 - (1 - (|v| / R) ^ 12) ^ 2 := by
    unfold lowerWR lowerW6
    have hpow : (-v / R) ^ 12 = (|v| / R) ^ 12 := by
      rw [div_pow, div_pow, show (-v) ^ 12 = ((-v) ^ 2) ^ 6 by ring,
        show |v| ^ 12 = (|v| ^ 2) ^ 6 by ring, neg_sq, sq_abs]
    rw [hpow]
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (1 - (|v| / R) ^ 12)]
  · linarith [sq_nonneg (1 - (|v| / R) ^ 12)]
  · nlinarith [sq_nonneg ((|v| / R) ^ 12)]

/-- `|lowerSc Gout c x| ≤ 1` for `c ≥ 2` and `x ≥ xiStar`. -/
lemma abs_lowerSc_le_one (Gout : ℂ → ℂ) {c x : ℝ} (hc2 : 2 ≤ c) (hx : xiStar ≤ x) :
    |lowerSc Gout c x| ≤ 1 := by
  have hc0 : 0 < c := by linarith
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  unfold lowerSc
  rw [abs_mul]
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hy0 : lowerY xiStar = 0 := by
      unfold lowerY; rw [FiveTerm.cosh_pi_xiStar, sub_self, zero_div, Real.sqrt_zero]
    have hw1 : lowerWeps (c ^ (-2 : ℝ)) 0 = 1 := by
      unfold lowerWeps lowerMt
      simp only [Complex.ofReal_zero, mul_zero, zero_pow two_ne_zero, add_zero, mul_one]
      have hne : (1 : ℂ) + ((c ^ (-2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
        rw [show (1 : ℂ) + ((c ^ (-2 : ℝ) : ℝ) : ℂ) = ((1 + c ^ (-2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [div_self hne, norm_one, one_pow]
    rw [hy0, hw1, abs_one, one_mul]
    exact Real.abs_sin_le_one _
  · obtain ⟨hw_nn, hw_le1⟩ := lowerWeps_mem_Icc hε0 hx_gt
    rw [abs_of_nonneg hw_nn]
    calc lowerWeps (c ^ (-2 : ℝ)) (lowerY x) * |Real.sin _|
        ≤ 1 * 1 := mul_le_mul hw_le1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Pointwise exponential decay of `‖psiTilde prob c g (u : ℂ)‖` on `1 ≤ u ≤ Q.AC c ^ 2`
from `LemmaQSrcData.part2` once `generalSigma Q.D.p_e c ≤ 1 / 3`. -/
private lemma psiTilde_pos_real_exp_bound (prob : FixedWeightProblem)
    (Q : LemmaQSrcData (CommonSource.ofProblem prob))
    {c T u : ℝ} {g : ℝ → ℝ} (hcQ : Q.cQ ≤ c)
    (hσ : generalSigma Q.D.p_e c ≤ 1 / 3)
    (hwf : prob.IsWeaklyFeasible (c / 12) T g)
    (hu1 : 1 ≤ u) (huA : u ≤ Q.AC c ^ 2) :
    ‖psiTilde prob c g (u : ℂ)‖ ≤ Q.C0 * Real.exp (-u) := by
  have hu0 : 0 < u := by linarith
  have hg_src : (CommonSource.ofProblem prob).src.IsWeaklyFeasible (c / 12) T g :=
    (ofProblem_isWeaklyFeasible_iff prob).mpr hwf
  have hM_src : 0 < (CommonSource.ofProblem prob).src.cardyNorm (c / 12) g :=
    Q.cardyNorm_pos hcQ hg_src
  obtain ⟨-, -, hp2⟩ := Q.part2 hcQ hg_src.1 hM_src
  have hmem : (u : ℂ) ∈ closedBall (0 : ℂ) (Q.AC c ^ 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; exact huA
  have hcut : ¬((u : ℂ).im = 0 ∧ (u : ℂ).re ≤ 0) := fun h => by
    have := h.2; simp at this; linarith
  have hbd := hp2 (u : ℂ) hmem hcut
  change ‖psiTildeSrc (ShiftSource.ofProblem prob) c g (u : ℂ)‖ ≤ _ at hbd
  rw [psiTildeSrc_ofProblem] at hbd
  have hcpow12 : ((u : ℂ) ^ (1 / 2 : ℂ)).re = √u := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hu0.le,
      Complex.ofReal_re, Real.sqrt_eq_rpow]
  have hcpow32 : ((u : ℂ) ^ (3 / 2 : ℂ)).re = u ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hu0.le,
      Complex.ofReal_re]
  have henv : airyEnv (u : ℂ) = Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) := by
    unfold airyEnv; rw [hcpow32]
  have hnorm_u : ‖(u : ℂ)‖ ^ (-(1 / 2 : ℝ)) = (√u)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, Real.rpow_neg hu0.le, Real.sqrt_eq_rpow]
  rw [henv, hcpow12, hnorm_u] at hbd
  have hfac_le1 : (√u)⁻¹ * (√u)⁻¹ ≤ 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hu0.le]
    exact inv_le_one_of_one_le₀ hu1
  have hu32_ge : u ≤ u ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hsqrt_le : √u ≤ u ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hexp_mul : Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) * Real.exp (generalSigma Q.D.p_e c * √u) ≤
      Real.exp (-u) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : generalSigma Q.D.p_e c * √u ≤ (1 / 3) * u ^ (3 / 2 : ℝ) :=
      mul_le_mul hσ hsqrt_le (Real.sqrt_nonneg u) (by norm_num)
    linarith
  have hC0 : 0 ≤ Q.C0 := Q.hC0.le
  calc ‖psiTilde prob c g (u : ℂ)‖
      ≤ Q.C0 * Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) * Real.exp (generalSigma Q.D.p_e c * √u) *
          (√u)⁻¹ * (√u)⁻¹ := hbd
    _ = Q.C0 * (Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) * Real.exp (generalSigma Q.D.p_e c * √u)) *
          ((√u)⁻¹ * (√u)⁻¹) := by ring
    _ ≤ Q.C0 * Real.exp (-u) * 1 := by
          have hnn : 0 ≤ Real.exp (-(4 / 3) * u ^ (3 / 2 : ℝ)) * Real.exp (generalSigma Q.D.p_e c * √u) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_mul hC0) hfac_le1 (by positivity) (by positivity)
    _ = Q.C0 * Real.exp (-u) := mul_one _

/-- Helper: `lowerTaper phi uhat c R` is continuous on `Icc (Δ_c 0) (Δ_c (phiR (-R)))`. -/
private lemma gw_continuousOn_lowerTaper
    {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ} {c R x₀ : ℝ}
    (hc0 : 0 < c) (_hR0 : 0 < R)
    (hphiR_cont : ContinuousOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R))
    (hphiR_mono : StrictMonoOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R))
    (hx₀_Icc : x₀ ∈ Icc (-R) R) (hx₀_zero : (phi c (x₀ : ℂ)).re = 0)
    (hA2_mem : ∀ y ∈ Icc (-R) R, (phi c (y : ℂ)).re ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2))
    (hφ_uhat : ∀ x ∈ Icc (-R) R, uhat c (phi c (x : ℂ)).re = x) :
    ContinuousOn (lowerTaper phi uhat c R)
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re)) := by
  let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
  let tMap : ℝ → ℝ := fun x => virasoroDeltaChart c (phiR x)
  have hΔC_c : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
    have hdom := virasoroAC_sq_lt_domain hc0
    have h1 : ContinuousOn (fun u : ℝ => (virasoroDeltaChartC c (u : ℂ)).re)
        (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
      Complex.continuous_re.comp_continuousOn ((virasoroDeltaChartC_analyticOnNhd hc0).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun u hu => mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hdom))
    exact h1.congr fun u hu => by dsimp only; rw [virasoroDeltaChartC_ofReal hc0 (abs_le.mpr hu), Complex.ofReal_re]
  have ht_cont : ContinuousOn tMap (Icc (-R) x₀) :=
    hΔC_c.comp (hphiR_cont.mono (Icc_subset_Icc_right hx₀_Icc.2)) fun x hx =>
      hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
  have ht_anti : StrictAntiOn tMap (Icc (-R) x₀) := fun x hx y hy hxy =>
    (virasoroDeltaChart_strictAnti hc0) (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)
      (hA2_mem y ⟨hy.1, hy.2.trans hx₀_Icc.2⟩)
      (hphiR_mono ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ ⟨hy.1, hy.2.trans hx₀_Icc.2⟩ hxy)
  have ht_maps : ∀ x ∈ Icc (-R) x₀, tMap x ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) :=
    fun x hx => ⟨by
      have hle := ht_anti.antitoneOn hx ⟨hx₀_Icc.1, le_rfl⟩ hx.2
      dsimp [tMap, phiR] at hle ⊢; rwa [hx₀_zero] at hle,
      ht_anti.antitoneOn ⟨le_rfl, hx₀_Icc.1⟩ hx hx.1⟩
  let fSub : Icc (-R) x₀ → Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) :=
    fun x => ⟨tMap x.1, ht_maps x.1 x.2⟩
  have hfSub_cont : Continuous fSub :=
    (continuousOn_iff_continuous_domRestrict.mp ht_cont).subtype_mk _
  have hfSub_bij : Function.Bijective fSub := by
    refine ⟨fun x y hxy => Subtype.ext (ht_anti.injOn x.2 y.2 (congrArg Subtype.val hxy)), fun y => ?_⟩
    have hy_in : y.1 ∈ Icc (tMap x₀) (tMap (-R)) := by
      have hy := y.2; dsimp [tMap, phiR] at hy ⊢; rwa [hx₀_zero]
    obtain ⟨x, hx, htx⟩ := intermediate_value_Icc' hx₀_Icc.1 ht_cont hy_in
    exact ⟨⟨x, hx⟩, Subtype.ext htx⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fSub hfSub_bij) hfSub_cont
  have hWR_c : Continuous (fun x : ℝ => lowerWR R (-x)) := by unfold lowerWR lowerW6; fun_prop
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have heq : (fun y : Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) =>
      lowerTaper phi uhat c R y.1) = fun y => lowerWR R (-(e.symm y).1) := by
    funext y
    have hy : tMap (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    have hx := (e.symm y).2
    rw [← hy]
    unfold lowerTaper
    rw [ite_eq_left (by rw [hy]; exact y.2)]
    dsimp only [tMap]
    rw [virasoroUChart_deltaChart hc0 (abs_le.mpr (hA2_mem _ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)),
      hφ_uhat _ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩]
  change Continuous (fun y : Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) =>
      lowerTaper phi uhat c R y.1)
  rw [heq]
  exact hWR_c.comp (continuous_subtype_val.comp e.symm.continuous)

/-- **Far-left tail mass bound**: `∫_{0}^{Δ_c(φ_c(R))} |g| V / M ≤ C c^{-2}` at `R ∈ MesoscopicRadiusRange c`. -/
theorem gw_mesoscopic_tail_bound (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          ∫ t in Ioc (0 : ℝ) (virasoroDeltaChart c (phi c (R : ℂ)).re),
            |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g ≤ C * c ^ (-2 : ℝ) := by
  intro hA phi
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  obtain ⟨c_gap, C_gap, κ_gap, hCgap, hκgap, hGap⟩ := lemmaQSrc_part1_uniform Q
  obtain ⟨cc_h, Cφ, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ Q.cQ ≤ c ∧ c_gap ≤ c ∧ 10000 ≤ c ∧
      2 ≤ c ^ (1 / 2 : ℝ) / 100 ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 ∧
      generalSigma Q.D.p_e c ≤ 1 / 3 ∧
      Real.exp (-κ_gap * c) ≤ c ^ (-2 : ℝ) ∧
      Real.exp (-(c ^ (1 / 2 : ℝ) / 200)) ≤ c ^ (-2 : ℝ) := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hσ_lim : Tendsto (fun c : ℝ => generalSigma Q.D.p_e c) atTop (𝓝 0) :=
      generalSigma_tendsto_zero Q.D.p_e
    have hexp1 : Tendsto (fun c : ℝ => c ^ (2 : ℝ) * Real.exp (-κ_gap * c)) atTop (𝓝 0) := by
      have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 := h1.comp (tendsto_id.const_mul_atTop hκgap)
      have h3 : Tendsto (fun c : ℝ => (κ_gap ^ 2)⁻¹ * ((κ_gap * c) ^ 2 * Real.exp (-(κ_gap * c)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_zero] using h2.const_mul (κ_gap ^ 2)⁻¹
      refine h3.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => ?_)
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, neg_mul]
      field_simp [hκgap.ne']
    have hexp2 : Tendsto (fun c : ℝ => c ^ (2 : ℝ) * Real.exp (-(c ^ (1 / 2 : ℝ) / 200))) atTop (𝓝 0) := by
      have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      have hsub : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 200) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
      have h2 : Tendsto (fun c : ℝ => (200 : ℝ) ^ 4 * ((c ^ (1 / 2 : ℝ) / 200) ^ 4 *
          Real.exp (-(c ^ (1 / 2 : ℝ) / 200)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (h1.comp hsub).const_mul ((200 : ℝ) ^ 4)
      refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => ?_)
      dsimp only
      rw [div_pow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hc.le]
      norm_num; ring
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop Q.cQ, eventually_ge_atTop c_gap,
      eventually_ge_atTop (10000 : ℝ), h12.eventually_ge_atTop 2,
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h16.eventually_ge_atTop (1 / Q.bV ^ 2),
      hσ_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
      hexp1.eventually (Iic_mem_nhds zero_lt_one),
      hexp2.eventually (Iic_mem_nhds zero_lt_one)] with
        c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hQA : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have hb : 0 < Q.bV ^ 2 := sq_pos_of_pos Q.bV_pos
      have h11 : 1 ≤ Q.bV ^ 2 * c ^ (1 / 6 : ℝ) := by have := (div_le_iff₀ hb).mp h7; linarith
      have hc12 : 200 ≤ c ^ (1 / 2 : ℝ) := by linarith
      nlinarith
    have he1 : Real.exp (-κ_gap * c) ≤ c ^ (-2 : ℝ) := by
      have hc2p : 0 < c ^ (2 : ℝ) := Real.rpow_pos_of_pos hc0 _
      rw [Real.rpow_neg hc0.le, le_inv_comm₀ (Real.exp_pos _) hc2p, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
      linarith [h9]
    have he2 : Real.exp (-(c ^ (1 / 2 : ℝ) / 200)) ≤ c ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hc0.le]
      have hmul := h10
      have hc2p : 0 < c ^ (2 : ℝ) := Real.rpow_pos_of_pos hc0 _
      rw [le_inv_comm₀ (Real.exp_pos _) hc2p, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    exact ⟨h1, h2, h3, h4, h5, h6, hQA, h8, he1, he2⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_tail : ℝ := C_gap + Q.C0
  refine ⟨max cc 10000, C_tail, le_max_right _ _, by dsimp [C_tail]; have := Q.hC0; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hcQ, hc_gap, hc10, hR2_bd, hCφ_half, hQA_bd, hσ_bd, he1, he2⟩ :=
    hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hR_ge2 : 2 ≤ R := hR2_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨hM_pos, ⟨_, _, _, _, _, _, _, _, hφ_R⟩, _⟩ := hHolo hc_h hwf hR
  set phiR_R : ℝ := (phi c (R : ℂ)).re
  have hphiR_lo : c ^ (1 / 2 : ℝ) / 200 ≤ phiR_R := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1
    dsimp [phiR_R]; linarith [hR.1, hCφ_half, hR2_bd]
  have hphiR_ge1 : 1 ≤ phiR_R := by linarith [hR2_bd, hphiR_lo]
  have hphiR_hi : phiR_R ≤ Q.AC c ^ 2 := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).2
    dsimp [phiR_R]; linarith [hR.2, hCφ_half, hQA_bd]
  set tA : ℝ := virasoroDeltaChart c (Q.AC c ^ 2)
  set tR : ℝ := virasoroDeltaChart c phiR_R
  have htA_pos : 0 < tA := Q.deltaChart_pos hc0 (by rw [abs_of_nonneg (sq_nonneg _)])
  have htA_le_tR : tA ≤ tR := by
    have hQ_le : Q.AC c ^ 2 ≤ virasoroAC c ^ 2 := Q.AC_sq_le_virasoro hc0.le
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
      ⟨by linarith [sq_nonneg (virasoroAC c)], hphiR_hi.trans hQ_le⟩
      ⟨by linarith [sq_nonneg (virasoroAC c)], hQ_le⟩ hphiR_hi
  have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c / 12) t := fun {t} ht => by
    have ha : prob.totalShift ≤ c / 12 := by have := Q.hcQ_prob_shift; change 24 * prob.totalShift ≤ Q.cQ at this; linarith
    exact FixedWeightProblem.cardyV_nonneg prob ha ht
  -- Integrability of `|g t| * V / M` on `Ioi 0`
  have hint_all : IntegrableOn (fun t : ℝ => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) (Ioi 0) :=
    hwf.1.int_cardy.div_const _
  have hsplit : ∫ t in Ioc (0 : ℝ) tR, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g =
      (∫ t in Ioc (0 : ℝ) tA, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) +
      (∫ t in Ioc tA tR, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi htA_pos.le))),
      Ioc_union_Ioc_eq_Ioc htA_pos.le htA_le_tR]
  -- Part 1: `[0, tA]` via `lemmaQSrc_part1_uniform`
  have hpart1 : ∫ t in Ioc (0 : ℝ) tA, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g ≤
      C_gap * c ^ (-2 : ℝ) := by
    have hg_src : Csrc.src.IsWeaklyFeasible (c / 12) T g := (ofProblem_isWeaklyFeasible_iff prob).mpr hwf
    have hdl := (hGap hc_gap hg_src).2.1
    have hdl_eq : deltaLobeSrc Csrc.src Q.r_1 c g =
        ∫ t in Ioc (0 : ℝ) tA, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g := by
      unfold deltaLobeSrc
      dsimp only [Csrc, CommonSource.ofProblem]
      simp only [ofProblem_cardyNorm, ofProblem_cardyV]
      change (prob.cardyNorm (c / 12) g)⁻¹ * ∫ t in (0 : ℝ)..tA, |g t| * prob.cardyV (c / 12) t = _
      rw [intervalIntegral.integral_of_le htA_pos.le, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
    rw [← hdl_eq]
    exact hdl.trans (mul_le_mul_of_nonneg_left he1 hCgap.le)
  -- Part 2: `[tA, tR]` via `psiTilde_norm_integral_eq` and `psiTilde_pos_real_exp_bound`
  have hpart2 : ∫ t in Ioc tA tR, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g ≤
      Q.C0 * c ^ (-2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le htA_le_tR]
    have hQ_le : Q.AC c ^ 2 ≤ virasoroAC c ^ 2 := Q.AC_sq_le_virasoro hc0.le
    have hcov_norm := psiTilde_norm_integral_eq prob hc0 hV_nn hwf.1 hM_pos
      (by linarith [hphiR_ge1, sq_nonneg (virasoroAC c)]) hQ_le hphiR_hi
    have heq_norm : ∫ t in tA..tR, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g =
        ∫ u in phiR_R..(Q.AC c ^ 2), ‖psiTilde prob c g (u : ℂ)‖ := by
      rw [hcov_norm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [heq_norm]
    have hψ_an := Q.analytic hcQ ((ofProblem_testClass_iff prob).mpr hwf.1)
    change AnalyticOnNhd ℂ (psiTildeSrc (ShiftSource.ofProblem prob) c g) (psiDom c) at hψ_an
    rw [psiTildeSrc_ofProblem] at hψ_an
    have hcont_L : ContinuousOn (fun u : ℝ => ‖psiTilde prob c g (u : ℂ)‖) (Icc phiR_R (Q.AC c ^ 2)) :=
      continuous_norm.comp_continuousOn (hψ_an.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun u hu => Q.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1])]; exact hu.2)))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hphiR_hi
      (hcont_L.intervalIntegrable_of_Icc hphiR_hi)
      ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable phiR_R (Q.AC c ^ 2))
      (fun u hu => psiTilde_pos_real_exp_bound prob Q hcQ hσ_bd hwf (hphiR_ge1.trans hu.1) hu.2)
    have hexp_int : ∫ u in phiR_R..(Q.AC c ^ 2), Q.C0 * Real.exp (-u) =
        Q.C0 * (Real.exp (-phiR_R) - Real.exp (-(Q.AC c ^ 2))) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ u ∈ uIcc phiR_R (Q.AC c ^ 2), HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-u)) u :=
        fun u _ => (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
      ring
    have hexp_le : Real.exp (-phiR_R) ≤ Real.exp (-(c ^ (1 / 2 : ℝ) / 200)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc ∫ u in phiR_R..(Q.AC c ^ 2), ‖psiTilde prob c g (u : ℂ)‖
        ≤ Q.C0 * (Real.exp (-phiR_R) - Real.exp (-(Q.AC c ^ 2))) := hmono.trans_eq hexp_int
      _ ≤ Q.C0 * Real.exp (-phiR_R) := by
          have := Real.exp_pos (-(Q.AC c ^ 2)); have := Q.hC0; nlinarith
      _ ≤ Q.C0 * c ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left (hexp_le.trans he2) Q.hC0.le
  rw [hsplit]
  dsimp [C_tail]; linarith

/-- **Diagonal mass identity (T2)**:
`|∫_{-R}^R Re f + g_vac/(2π M) + ∫_{Δ_c(φ_c(-R))}^∞ dm| ≤ C c^{-2}`. -/
theorem gw_mesoscopic_diag_mass (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |(∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            ∫ t in Ioi (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
              g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g| ≤ C * c ^ (-2 : ℝ) := by
  intro hA phi
  obtain ⟨cc_t, C_t, hcc10, hCt, hTail⟩ := gw_mesoscopic_tail_bound prob hw
  obtain ⟨cc_cov, _, hCov⟩ := gw_window_cov prob hw
  obtain ⟨cc_h, Cφ, _, hCφ, hHolo⟩ := gw_lowerF_holo_real prob hw
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_t ≤ c ∧ cc_cov ≤ c ∧ cc_h ≤ c ∧ 10000 ≤ c ∧ 24 * prob.totalShift ≤ c ∧
      2 ≤ c ^ (1 / 2 : ℝ) / 100 ∧ Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    filter_upwards [eventually_ge_atTop cc_t, eventually_ge_atTop cc_cov, eventually_ge_atTop cc_h,
      eventually_ge_atTop (10000 : ℝ), eventually_ge_atTop (24 * prob.totalShift),
      h12.eventually_ge_atTop 2,
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with c h1 h2 h3 h4 h4b h5 h6
    exact ⟨h1, h2, h3, h4, h4b, h5, h6⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  refine ⟨max cc 10000, C_t, le_max_right _ _, hCt, fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_t, hc_cov, hc_h, hc10, hc_sh, hR2_bd, hCφ_half⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hR_ge2 : 2 ≤ R := hR2_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨hM_pos, ⟨_, _, _, _, _, _, _, _, hφ_R⟩, _⟩ := hHolo hc_h hwf hR
  have hcov := hCov hc_cov hwf hR le_rfl (by linarith) le_rfl (continuousOn_const (c := (1 : ℝ)))
  simp only [mul_one] at hcov
  set tR : ℝ := virasoroDeltaChart c (phi c (R : ℂ)).re
  set tL : ℝ := virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re
  have hA2_R : |(phi c (R : ℂ)).re| ≤ virasoroAC c ^ 2 := by
    have := (hφ_R R (by rw [abs_of_pos hR0])).2.2.1; linarith [sq_nonneg (virasoroAC c)]
  have hA2_L : |(phi c ((-R : ℝ) : ℂ)).re| ≤ virasoroAC c ^ 2 := by
    have := (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.2.1; linarith [sq_nonneg (virasoroAC c)]
  have htR_pos : 0 < tR := virasoroDeltaChart_pos hc0 hA2_R
  have htR_le_tL : tR ≤ tL := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1
    have h2 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2_L) (abs_le.mp hA2_R) (by linarith)
  set dm : ℝ → ℝ := fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  have hV_nn_all : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c / 12) t := fun {t} ht => by
    have h1 : 0 ≤ prob.totalShift := by
      unfold FixedWeightProblem.totalShift; exact Finset.sum_nonneg fun l _ => (prob.hμ l).le
    exact FixedWeightProblem.cardyV_nonneg prob (by linarith) ht
  have hint_dm : IntegrableOn dm (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun t => g t * prob.cardyV (c / 12) t) (volume.restrict (Ioi 0)) :=
      ((hwf.1.cont.mono Ioi_subset_Ici_self).mul
        (continuous_cardyV prob (c / 12)).continuousOn).aestronglyMeasurable measurableSet_Ioi
    exact (hwf.1.int_cardy.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV_nn_all (mem_Ioi.mp ht).le)])).div_const _
  have hgvac_eq : prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) = -∫ t in Ioi (0 : ℝ), dm t := by
    unfold FixedWeightProblem.gVac
    dsimp [dm]
    rw [MeasureTheory.integral_div]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hM : prob.cardyNorm (c / 12) g ≠ 0 := hM_pos.ne'
    field_simp [hpi, hM]
  have hsplit1 : ∫ t in Ioi (0 : ℝ), dm t =
      (∫ t in Ioc (0 : ℝ) tR, dm t) + (∫ t in Ioi tR, dm t) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_dm.mono_set Ioc_subset_Ioi_self) (hint_dm.mono_set (Ioi_subset_Ioi htR_pos.le)),
      Ioc_union_Ioi_eq_Ioi htR_pos.le]
  have hsplit2 : ∫ t in Ioi tR, dm t =
      (∫ t in Ioc tR tL, dm t) + (∫ t in Ioi tL, dm t) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_dm.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi htR_pos.le)))
      (hint_dm.mono_set (Ioi_subset_Ioi (htR_pos.le.trans htR_le_tL))),
      Ioc_union_Ioi_eq_Ioi htR_le_tL]
  have hcov_Ioc : ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re = ∫ t in Ioc tR tL, dm t := by
    rw [← hcov, intervalIntegral.integral_of_le htR_le_tL]
  have hsum_eq : (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re) +
      prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
      ∫ t in Ioi tL, dm t = -(∫ t in Ioc (0 : ℝ) tR, dm t) := by
    rw [hcov_Ioc, hgvac_eq, hsplit1, hsplit2]; ring
  rw [hsum_eq, abs_neg]
  have hV_nn : ∀ t ∈ Ioc (0 : ℝ) tR, 0 ≤ prob.cardyV (c / 12) t := fun t ht => by
    have h1 : 0 ≤ prob.totalShift := by
      unfold FixedWeightProblem.totalShift; exact Finset.sum_nonneg fun l _ => (prob.hμ l).le
    exact FixedWeightProblem.cardyV_nonneg prob (by linarith) ht.1.le
  have h_abs_le : |∫ t in Ioc (0 : ℝ) tR, dm t| ≤
      ∫ t in Ioc (0 : ℝ) tR, |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (f := dm) (μ := volume.restrict (Ioc 0 tR))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
    dsimp [dm]
    rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn t ht)]
  exact h_abs_le.trans (hTail hc_t hwf hR)

/-- **Positive-lobe taper bound (T3)**:
`|∫_0^R lowerWR R v * Re f(v) dv| ≤ C c^{-2}` using `LemmaQSrcData.part2` on `[2, R]`
and `L¹([-R, R]) ≤ 1` on `[0, 2]`. -/
theorem gw_mesoscopic_pos_lobe_taper (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g (v : ℂ)).re| ≤ C * c ^ (-2 : ℝ) := by
  intro hA phi
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  obtain ⟨cc_h, Cφ, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ Q.cQ ≤ c ∧ 10000 ≤ c ∧
      4 ≤ c ^ (1 / 2 : ℝ) / 100 ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 ∧
      generalSigma Q.D.p_e c ≤ 1 / 3 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hσ_lim : Tendsto (fun c : ℝ => generalSigma Q.D.p_e c) atTop (𝓝 0) :=
      generalSigma_tendsto_zero Q.D.p_e
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop Q.cQ, eventually_ge_atTop (10000 : ℝ),
      h12.eventually_ge_atTop 4, hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h16.eventually_ge_atTop (1 / Q.bV ^ 2),
      hσ_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with
        c h1 h2 h3 h4 h5 h6 h7
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hQA : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc0.le, hrp23]
      have hb : 0 < Q.bV ^ 2 := sq_pos_of_pos Q.bV_pos
      have h8 : 1 ≤ Q.bV ^ 2 * c ^ (1 / 6 : ℝ) := by have := (div_le_iff₀ hb).mp h6; linarith
      have hc12 : 400 ≤ c ^ (1 / 2 : ℝ) := by linarith
      nlinarith
    exact ⟨h1, h2, h3, h4, h5, hQA, h7⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_pos : ℝ := (2 * 2 ^ 12 + 3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ) * 4)) * (100 : ℝ) ^ 12
  refine ⟨max cc 10000, C_pos, le_max_right _ _, by dsimp [C_pos]; have := Q.hC0; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hcQ, hc10, hR4_bd, hCφ_half, hQA_bd, hσ_bd⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hR4 : 4 ≤ R := hR4_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨_, ⟨R', hRR', _, _, hf_diff, _, _, _, hφ_R⟩, hL1⟩ := hHolo hc_h hwf hR
  have hF_re_c : ContinuousOn (fun v : ℝ => (lowerF prob phi c g (v : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun v hv => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hv).trans_lt hRR'))
  have hF_norm_c : ContinuousOn (fun v : ℝ => ‖lowerF prob phi c g (v : ℂ)‖) (Icc (-R) R) :=
    continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun v hv => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hv).trans_lt hRR'))
  have hWR_c : Continuous (fun v : ℝ => lowerWR R v) := by unfold lowerWR lowerW6; fun_prop
  have hi_0R : IntervalIntegrable (fun v : ℝ => lowerWR R v * (lowerF prob phi c g (v : ℂ)).re) volume 0 R :=
    (hWR_c.continuousOn.mul (hF_re_c.mono (Icc_subset_Icc (by linarith) le_rfl))).intervalIntegrable_of_Icc hR0.le
  have h2_mem : (2 : ℝ) ∈ uIcc 0 R := by rw [uIcc_of_le hR0.le]; exact ⟨by norm_num, by linarith⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_0R.mono_set (uIcc_subset_uIcc_left h2_mem)) (hi_0R.mono_set (uIcc_subset_uIcc_right h2_mem))]
  have hR12_le : R ^ (-12 : ℤ) ≤ (100 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
    have h1 : (R ^ 12)⁻¹ ≤ ((c ^ (1 / 2 : ℝ) / 100) ^ 12)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR.1 12)
    have h2 : ((c ^ (1 / 2 : ℝ) / 100) ^ 12)⁻¹ = (100 : ℝ) ^ 12 * c ^ (-6 : ℝ) := by
      rw [div_pow, inv_div, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 12, ← Real.rpow_mul hc0.le,
        div_eq_mul_inv, ← Real.rpow_neg hc0.le]
      norm_num
    have h3 : c ^ (-6 : ℝ) ≤ c ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  -- Part 1: `[0, 2]` via `lowerWR R v ≤ 2 * (2 / R)^12` and `∫_0^2 ‖F‖ ≤ 1`
  have hpart1 : |∫ v in (0 : ℝ)..2, lowerWR R v * (lowerF prob phi c g (v : ℂ)).re| ≤
      2 * 2 ^ 12 * R ^ (-12 : ℤ) := by
    have hni := intervalIntegral.abs_integral_le_integral_abs
      (f := fun v : ℝ => lowerWR R v * (lowerF prob phi c g (v : ℂ)).re) (μ := volume) (by norm_num : (0 : ℝ) ≤ 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 2)
      ((hWR_c.continuousOn.mul (hF_re_c.mono (Icc_subset_Icc (by linarith) (by linarith)))).abs.intervalIntegrable_of_Icc (by norm_num))
      ((continuousOn_const.mul (hF_norm_c.mono (Icc_subset_Icc (by linarith) (by linarith)))).intervalIntegrable_of_Icc (by norm_num))
      (fun v hv => by
        have hv_abs : |v| ≤ R := by rw [abs_of_nonneg hv.1]; linarith [hv.2]
        obtain ⟨hw_nn, _, hw_ub⟩ := lowerWR_bounds hR0 hv_abs
        dsimp only [Pi.mul_apply, Pi.abs_apply]
        rw [abs_mul, abs_of_nonneg hw_nn]
        have h1 : lowerWR R v ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) := by
          refine hw_ub.trans ?_
          rw [div_pow, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, div_eq_mul_inv, abs_of_nonneg hv.1]
          have : v ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ hv.1 hv.2 12
          nlinarith [inv_nonneg.mpr (pow_nonneg hR0.le 12)]
        exact mul_le_mul h1 (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity))
    dsimp only [Pi.mul_apply, Pi.abs_apply] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    have hL1_02 : ∫ v in (0 : ℝ)..2, ‖lowerF prob phi c g (v : ℂ)‖ ≤ 1 := by
      have hi_all : IntervalIntegrable (fun v : ℝ => ‖lowerF prob phi c g (v : ℂ)‖) volume (-R) R :=
        hF_norm_c.intervalIntegrable_of_Icc (by linarith : -R ≤ R)
      have h0m : (0 : ℝ) ∈ uIcc (-R) R := by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR0.le⟩
      have h2m : (2 : ℝ) ∈ uIcc 0 R := h2_mem
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hi_all.mono_set (uIcc_subset_uIcc_left h0m)) (hi_all.mono_set (uIcc_subset_uIcc_right h0m))
      have hi0R := hi_all.mono_set (uIcc_subset_uIcc_right h0m)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hi0R.mono_set (uIcc_subset_uIcc_left h2m)) (hi0R.mono_set (uIcc_subset_uIcc_right h2m))
      have hnn1 : 0 ≤ ∫ v in (-R)..0, ‖lowerF prob phi c g (v : ℂ)‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
      have hnn3 : 0 ≤ ∫ v in (2 : ℝ)..R, ‖lowerF prob phi c g (v : ℂ)‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
      linarith
    calc _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) * ∫ v in (0 : ℝ)..2, ‖lowerF prob phi c g (v : ℂ)‖ := hni.trans hmono
      _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) * 1 := mul_le_mul_of_nonneg_left hL1_02 (by positivity)
      _ = 2 * 2 ^ 12 * R ^ (-12 : ℤ) := mul_one _
  -- Part 2: `[2, R]` via `LemmaQSrcData.part2` (`v^12 * exp(-v/2) ≤ 4^12 * 12! * exp(-v/4)`)
  have hpart2 : |∫ v in (2 : ℝ)..R, lowerWR R v * (lowerF prob phi c g (v : ℂ)).re| ≤
      3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ) * 4) * R ^ (-12 : ℤ) := by
    have hni := intervalIntegral.abs_integral_le_integral_abs
      (f := fun v : ℝ => lowerWR R v * (lowerF prob phi c g (v : ℂ)).re) (μ := volume) (by linarith : (2 : ℝ) ≤ R)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (2 : ℝ) ≤ R)
      ((hWR_c.continuousOn.mul (hF_re_c.mono (Icc_subset_Icc (by linarith) le_rfl))).abs.intervalIntegrable_of_Icc (by linarith))
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.div_const 4)))).intervalIntegrable 2 R)
      (fun v hv => by
        have hv0 : 0 < v := by linarith [hv.1]
        have hv_abs : |v| ≤ R := by rw [abs_of_pos hv0]; exact hv.2
        obtain ⟨hw_nn, _, hw_ub⟩ := lowerWR_bounds hR0 hv_abs
        obtain ⟨him, hcl, _, _, hd_ub, himd⟩ := hφ_R v hv_abs
        set u : ℝ := (phi c (v : ℂ)).re
        have hu_ge : v / 2 ≤ u := by
          have h1 := (abs_le.mp hcl).1; dsimp [u]; linarith [hv.1, hCφ_half]
        have hu1 : 1 ≤ u := by linarith [hv.1, hu_ge]
        have huA : u ≤ Q.AC c ^ 2 := by
          have h1 := (abs_le.mp hcl).2; dsimp [u]; linarith [hv.2, hR.2, hCφ_half, hQA_bd]
        have hψ_bd := psiTilde_pos_real_exp_bound prob Q hcQ hσ_bd hwf hu1 huA
        have hF_bd : |(lowerF prob phi c g (v : ℂ)).re| ≤ (3 / 2) * Q.C0 * Real.exp (-v / 2) := by
          have hφ_eq : phi c (v : ℂ) = (u : ℂ) := Complex.ext rfl him
          have hd_eq : deriv (phi c) (v : ℂ) = (((deriv (phi c) (v : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl himd
          have hn : ‖lowerF prob phi c g (v : ℂ)‖ = ‖psiTilde prob c g (u : ℂ)‖ * |(deriv (phi c) (v : ℂ)).re| := by
            unfold lowerF; rw [hφ_eq, hd_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
          have hd_abs : |(deriv (phi c) (v : ℂ)).re| ≤ 3 / 2 := by
            have hd_lb := (hφ_R v hv_abs).2.2.2.1; rw [abs_of_nonneg (by linarith)]; exact hd_ub
          have hexp : Real.exp (-u) ≤ Real.exp (-v / 2) := Real.exp_le_exp.mpr (by linarith)
          calc |(lowerF prob phi c g (v : ℂ)).re|
              ≤ ‖lowerF prob phi c g (v : ℂ)‖ := Complex.abs_re_le_norm _
            _ = ‖psiTilde prob c g (u : ℂ)‖ * |(deriv (phi c) (v : ℂ)).re| := hn
            _ ≤ (Q.C0 * Real.exp (-u)) * (3 / 2) :=
                mul_le_mul hψ_bd hd_abs (abs_nonneg _) (by have := Q.hC0; positivity)
            _ ≤ (Q.C0 * Real.exp (-v / 2)) * (3 / 2) := by
                have := Q.hC0; gcongr
            _ = (3 / 2) * Q.C0 * Real.exp (-v / 2) := by ring
        have hpow_exp : v ^ 12 * Real.exp (-v / 2) ≤ 4 ^ 12 * (Nat.factorial 12 : ℝ) * Real.exp (-(v / 4)) := by
          have hfac := Real.pow_div_factorial_le_exp (v / 4) (by positivity) 12
          have h1 : v ^ 12 ≤ 4 ^ 12 * (Nat.factorial 12 : ℝ) * Real.exp (v / 4) := by
            rw [div_pow] at hfac
            have hfpos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by positivity
            have h4pos : (0 : ℝ) < 4 ^ 12 := by positivity
            rw [div_le_iff₀ hfpos, div_le_iff₀ h4pos] at hfac
            linarith
          have hexp_split : Real.exp (v / 4) * Real.exp (-v / 2) = Real.exp (-(v / 4)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc v ^ 12 * Real.exp (-v / 2)
              ≤ (4 ^ 12 * (Nat.factorial 12 : ℝ) * Real.exp (v / 4)) * Real.exp (-v / 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 4 ^ 12 * (Nat.factorial 12 : ℝ) * (Real.exp (v / 4) * Real.exp (-v / 2)) := by ring
            _ = 4 ^ 12 * (Nat.factorial 12 : ℝ) * Real.exp (-(v / 4)) := by rw [hexp_split]
        dsimp only [Pi.mul_apply, Pi.abs_apply]
        rw [abs_mul, abs_of_nonneg hw_nn]
        have hw_ub' : lowerWR R v ≤ 2 * v ^ 12 * R ^ (-12 : ℤ) := by
          refine hw_ub.trans_eq ?_
          rw [div_pow, abs_of_pos hv0, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
        calc lowerWR R v * |(lowerF prob phi c g (v : ℂ)).re|
            ≤ (2 * v ^ 12 * R ^ (-12 : ℤ)) * ((3 / 2) * Q.C0 * Real.exp (-v / 2)) :=
              mul_le_mul hw_ub' hF_bd (abs_nonneg _) (by positivity)
          _ = 3 * Q.C0 * R ^ (-12 : ℤ) * (v ^ 12 * Real.exp (-v / 2)) := by ring
          _ ≤ 3 * Q.C0 * R ^ (-12 : ℤ) * (4 ^ 12 * (Nat.factorial 12 : ℝ) * Real.exp (-(v / 4))) :=
              mul_le_mul_of_nonneg_left hpow_exp (by have := Q.hC0; positivity)
          _ = (3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ)) * R ^ (-12 : ℤ)) * Real.exp (-(v / 4)) := by ring)
    have hexp_int : ∫ v in (2 : ℝ)..R, Real.exp (-(v / 4)) ≤ 4 := by
      have hd : ∀ v ∈ uIcc (2 : ℝ) R, HasDerivAt (fun x => -4 * Real.exp (-(x / 4))) (Real.exp (-(v / 4))) v :=
        fun v _ => by
          have h1 : HasDerivAt (fun x : ℝ => -(x / 4)) (-(1 / 4 : ℝ)) v :=
            ((hasDerivAt_neg (v / 4)).comp v ((hasDerivAt_id v).div_const 4)).congr_deriv (by ring)
          have h2 := (Real.hasDerivAt_exp (-(v / 4))).comp v h1
          exact (h2.const_mul (-4 : ℝ)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_neg.comp (continuous_id.div_const 4))).intervalIntegrable 2 R)]
      have h1 : Real.exp (-(2 / 4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : 0 < Real.exp (-(R / 4)) := Real.exp_pos _
      linarith
    dsimp only [Pi.mul_apply, Pi.abs_apply] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    calc _ ≤ (3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ)) * R ^ (-12 : ℤ)) *
          ∫ v in (2 : ℝ)..R, Real.exp (-(v / 4)) := hni.trans hmono
      _ ≤ (3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ)) * R ^ (-12 : ℤ)) * 4 :=
          mul_le_mul_of_nonneg_left hexp_int (by have := Q.hC0; positivity)
      _ = 3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ) * 4) * R ^ (-12 : ℤ) := by ring
  have hsum : |(∫ v in (0 : ℝ)..2, lowerWR R v * (lowerF prob phi c g (v : ℂ)).re) +
      ∫ v in (2 : ℝ)..R, lowerWR R v * (lowerF prob phi c g (v : ℂ)).re| ≤
      (2 * 2 ^ 12 + 3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ) * 4)) * R ^ (-12 : ℤ) := by
    calc _ ≤ |∫ v in (0 : ℝ)..2, _| + |∫ v in (2 : ℝ)..R, _| := abs_add_le _ _
      _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) + 3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ) * 4) * R ^ (-12 : ℤ) :=
          add_le_add hpart1 hpart2
      _ = _ := by ring
  exact hsum.trans (by
    calc _ ≤ (2 * 2 ^ 12 + 3 * Q.C0 * (4 ^ 12 * (Nat.factorial 12 : ℝ) * 4)) * ((100 : ℝ) ^ 12 * c ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hR12_le (by have := Q.hC0; positivity)
      _ = C_pos * c ^ (-2 : ℝ) := by dsimp [C_pos]; ring)

/-- **Negative-lobe taper mismatch (T4)**:
`|∫_0^R lowerWR R v Re f(-v) dv - ∫_{Δ_c(0)}^{Δ_c(φ_c(-R))} tap * dm| ≤ C c^{-2}`. -/
theorem gw_mesoscopic_neg_taper (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    let uhat := gwUhat prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |(∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re) -
            ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
              lowerTaper phi uhat c R t *
                (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g)| ≤ C * c ^ (-2 : ℝ) := by
  intro hA phi uhat
  obtain ⟨cc_h, Cφ, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_cov, _, hCov⟩ := gw_window_cov prob hw
  obtain ⟨cc_ch, _, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ cc_cov ≤ c ∧ cc_ch ≤ c ∧ 10000 ≤ c ∧
      4 ≤ c ^ (1 / 2 : ℝ) / 100 ∧ Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
    have h12 : Tendsto (fun c : ℝ => c ^ (1 / 2 : ℝ) / 100) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop cc_cov, eventually_ge_atTop cc_ch,
      eventually_ge_atTop (10000 : ℝ), h12.eventually_ge_atTop 4,
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with c h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_neg : ℝ := 2 * (100 : ℝ) ^ 12
  refine ⟨max cc 10000, C_neg, le_max_right _ _, by dsimp [C_neg]; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hc_cov, hc_ch, hc10, hR4_bd, hCφ_half⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hR4 : 4 ≤ R := hR4_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨_, ⟨R', hRR', hR'_rmax, _, hf_diff, _, _, _, hφ_R⟩, hL1⟩ := hHolo hc_h hwf hR
  obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, -, -, hφ_uhat, -⟩ := hch c hc_ch
  let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
  have hR_rho : R < ρ := hRR'.trans (hR'_rmax.trans_lt hρ_gt)
  have hphiR_cont : ContinuousOn phiR (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
  have hphiR_neg : phiR (-R) < 0 := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2; dsimp [phiR]; linarith
  have hphiR_pos : 0 < phiR R := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1; dsimp [phiR]; linarith
  obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ :=
    intermediate_value_Icc (by linarith : -R ≤ R) hphiR_cont ⟨hphiR_neg.le, hphiR_pos.le⟩
  have hx₀_abs : |x₀| ≤ 1 / 2 := by
    have h1 := (hφ_R x₀ (abs_le.mpr hx₀_Icc)).2.1
    dsimp [phiR] at hx₀_zero; rw [hx₀_zero, zero_sub, abs_neg] at h1; exact h1.trans hCφ_half
  -- Continuity of `lowerTaper` on `Icc (Δ_c 0) (Δ_c (phiR (-R)))`
  have hphiR_mono : StrictMonoOn phiR (Icc (-R) R) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_cont fun x hx => ?_
    have hx_in : x ∈ Icc (-R) R := interior_subset hx
    have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx_in).trans_lt hR_rho)))).hasDerivAt
    have hdR : HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
    rw [hdR.deriv]
    linarith [(hφ_R x (abs_le.mpr hx_in)).2.2.2.1]
  have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
    abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
  have htap_cont : ContinuousOn (lowerTaper phi uhat c R)
      (Icc (virasoroDeltaChart c (phiR x₀)) (virasoroDeltaChart c (phiR (-R)))) := by
    rw [hx₀_zero]
    exact gw_continuousOn_lowerTaper hc0 hR0 hphiR_cont hphiR_mono hx₀_Icc hx₀_zero hA2_mem
      (fun x hx => hφ_uhat x ((abs_le.mpr hx).trans (hRR'.le.trans hR'_rmax)))
  have hcov := hCov hc_cov hwf hR le_rfl hx₀_Icc.1 hx₀_Icc.2 htap_cont
  dsimp only [phiR] at hx₀_zero
  rw [hx₀_zero] at hcov
  have hcov_eq : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phiR (-R))),
        lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g)) =
      ∫ x in (-R)..x₀, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re := by
    have h1 : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phiR (-R))),
          lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g)) =
        ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phiR (-R))),
          (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * lowerTaper phi uhat c R t :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [h1, hcov]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hx₀_Icc.1] at hx
    have hx_R : |x| ≤ R := abs_le.mpr ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
    have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
      abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
    have ht_mem : virasoroDeltaChart c (phiR x) ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) := by
      refine ⟨?_, ?_⟩
      · dsimp only [phiR]; rw [← hx₀_zero]
        exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
          (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hA2_mem x₀ hx₀_Icc)
          (hphiR_mono.monotoneOn ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx.2)
      · exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩)
          (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)
          (hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1)
    unfold lowerTaper
    dsimp only [phiR] at ht_mem ⊢
    rw [ite_eq_left (mem_Icc.mp ht_mem), virasoroUChart_deltaChart hc0 (abs_le.mpr (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩))]
    dsimp only [uhat, phi]
    rw [hφ_uhat x (hx_R.trans (hRR'.le.trans hR'_rmax)), mul_comm]
  have hfst_eq : (∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re) =
      ∫ x in (-R)..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re)
    simp only [neg_zero, neg_neg] at hcomp
    exact hcomp
  rw [hfst_eq, hcov_eq]
  have hF_re_c : ContinuousOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hF_norm_c : ContinuousOn (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) (Icc (-R) R) :=
    continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hWR_c : Continuous (fun x : ℝ => lowerWR R (-x)) := by unfold lowerWR lowerW6; fun_prop
  have hi_all : IntervalIntegrable (fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re) volume (-R) R :=
    (hWR_c.continuousOn.mul hF_re_c).intervalIntegrable_of_Icc (by linarith)
  have hdiff_eq : (∫ x in (-R)..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re) -
      (∫ x in (-R)..x₀, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re) =
      ∫ x in x₀..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
        (by rw [uIcc_of_le (by linarith)]; exact hx₀_Icc)))
      (hi_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact hx₀_Icc)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR0.le⟩)))
    linarith
  rw [hdiff_eq]
  set lo := min x₀ 0
  set hi := max x₀ 0
  have hlo_hi : lo ≤ hi := min_le_max
  have habs_eq : |∫ x in x₀..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re| =
      |∫ x in lo..hi, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re| := by
    dsimp only [lo, hi]
    rcases le_total x₀ 0 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
  rw [habs_eq]
  have hni := intervalIntegral.abs_integral_le_integral_abs
    (f := fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re) (μ := volume) hlo_hi
  have hsub_Icc : Icc lo hi ⊆ Icc (-R) R := Icc_subset_Icc (le_min hx₀_Icc.1 (by linarith)) (max_le hx₀_Icc.2 hR0.le)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hlo_hi
    (((hWR_c.continuousOn.mul hF_re_c).mono hsub_Icc).abs.intervalIntegrable_of_Icc hlo_hi)
    ((continuousOn_const.mul (hF_norm_c.mono hsub_Icc)).intervalIntegrable_of_Icc hlo_hi)
    (fun x hx => by
      have hx_le1 : |x| ≤ 1 := by
        rw [abs_le]
        constructor
        · have h1 : -1 ≤ lo := le_min (by linarith [(abs_le.mp hx₀_abs).1]) (by norm_num)
          linarith [hx.1]
        · have h2 : hi ≤ 1 := max_le (by linarith [(abs_le.mp hx₀_abs).2]) (by norm_num)
          linarith [hx.2]
      have hx_R : |-x| ≤ R := by rw [abs_neg]; exact hx_le1.trans (by linarith)
      obtain ⟨hw_nn, _, hw_ub⟩ := lowerWR_bounds hR0 hx_R
      dsimp only [Pi.mul_apply, Pi.abs_apply]
      rw [abs_mul, abs_of_nonneg hw_nn]
      have h1 : lowerWR R (-x) ≤ 2 * R ^ (-12 : ℤ) := by
        refine hw_ub.trans ?_
        rw [abs_neg, div_pow, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, div_eq_mul_inv]
        have : |x| ^ 12 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx_le1
        nlinarith [inv_nonneg.mpr (pow_nonneg hR0.le 12)]
      exact mul_le_mul h1 (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity))
  dsimp only [Pi.mul_apply, Pi.abs_apply] at hmono
  rw [intervalIntegral.integral_const_mul] at hmono
  have hL1_sub : ∫ x in lo..hi, ‖lowerF prob phi c g (x : ℂ)‖ ≤ 1 := by
    have hi_norm : IntervalIntegrable (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) volume (-R) R :=
      hF_norm_c.intervalIntegrable_of_Icc (by linarith : -R ≤ R)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact hsub_Icc ⟨le_rfl, hlo_hi⟩)))
      (hi_norm.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact hsub_Icc ⟨le_rfl, hlo_hi⟩)))
    have hi_r := hi_norm.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact hsub_Icc ⟨le_rfl, hlo_hi⟩))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_r.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hsub_Icc ⟨le_rfl, hlo_hi⟩).2]; exact ⟨hlo_hi, (hsub_Icc ⟨hlo_hi, le_rfl⟩).2⟩)))
      (hi_r.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (hsub_Icc ⟨le_rfl, hlo_hi⟩).2]; exact ⟨hlo_hi, (hsub_Icc ⟨hlo_hi, le_rfl⟩).2⟩)))
    have hnn1 : 0 ≤ ∫ x in (-R)..lo, ‖lowerF prob phi c g (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg (hsub_Icc ⟨le_rfl, hlo_hi⟩).1 fun _ _ => norm_nonneg _
    have hnn3 : 0 ≤ ∫ x in hi..R, ‖lowerF prob phi c g (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg (hsub_Icc ⟨hlo_hi, le_rfl⟩).2 fun _ _ => norm_nonneg _
    linarith
  have hR12_le : R ^ (-12 : ℤ) ≤ (100 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
    have h1 : (R ^ 12)⁻¹ ≤ ((c ^ (1 / 2 : ℝ) / 100) ^ 12)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR.1 12)
    have h2 : ((c ^ (1 / 2 : ℝ) / 100) ^ 12)⁻¹ = (100 : ℝ) ^ 12 * c ^ (-6 : ℝ) := by
      rw [div_pow, inv_div, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 12, ← Real.rpow_mul hc0.le,
        div_eq_mul_inv, ← Real.rpow_neg hc0.le]; norm_num
    have h3 : c ^ (-6 : ℝ) ≤ c ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  calc _ ≤ 2 * R ^ (-12 : ℤ) * ∫ x in lo..hi, ‖lowerF prob phi c g (x : ℂ)‖ := hni.trans hmono
    _ ≤ 2 * R ^ (-12 : ℤ) * 1 := mul_le_mul_of_nonneg_left hL1_sub (by positivity)
    _ = 2 * R ^ (-12 : ℤ) := mul_one _
    _ ≤ 2 * ((100 : ℝ) ^ 12 * c ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hR12_le (by norm_num)
    _ = C_neg * c ^ (-2 : ℝ) := by dsimp [C_neg]; ring

set_option maxHeartbeats 800000 in
/-- **Tapered oscillatory mismatch (T5)**:
`|∫_0^R lowerWR R v Re f(-v) sin(4/3 v^{3/2}) dv + ∫_{Δ_c(0)}^{Δ_c(φ_c(-R))} tap * dm * sc| ≤ C c^{-2/3}`. -/
theorem gw_mesoscopic_taper_osc (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let Gout := GoutWA prob.w (nullAmp prob)
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    let uhat := gwUhat prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |(∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
            ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
              lowerTaper phi uhat c R t *
                (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                lowerSc Gout c (√(3 * t / c))| ≤ C * c ^ (-(2 / 3 : ℝ)) := by
  intro Gout hA phi uhat
  obtain ⟨cc_h, Cφ, hcc10, hCφ, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_cov, _, hCov⟩ := gw_window_cov prob hw
  obtain ⟨cc_ch, _, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  obtain ⟨δ_x, hδx_pos, hSc_cont⟩ := continuousOn_lowerSc_near_xiStar prob
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  let c1 := gwC1 prob.w hw hA
  have hc1_pos : 0 < c1 := gwC1_pos prob.w hw hA
  set δ_win : ℝ := min δ_x 1
  have hδw_pos : 0 < δ_win := lt_min hδx_pos zero_lt_one
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ cc_cov ≤ c ∧ cc_ch ≤ c ∧ 10000 ≤ c ∧
      4 ≤ c ^ (1 / 2 : ℝ) / 100 ∧ Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ 5 * c1 ^ 2 * c ^ (2 / 3 : ℝ) ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ virasoroAC c ^ 2 ∧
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
        simpa only [mul_zero, add_zero] using ((h1.const_mul cStar).add (h2.const_mul ConcreteBootstrap.chartParams.C_xi)).const_mul 3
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
      have hdiv : 3 * virasoroDeltaChart c u / c - xiStar ^ 2 =
          3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)) +
          3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u) := by
        have hrp : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
        rw [← hxi, ← hrp]; field_simp [hc0.ne']; ring
      have hu_le : -u ≤ ((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ) := by
        dsimp [u]; have : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num); linarith
      have h1 : |3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u))| ≤
          3 * ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hu2 : u ^ 2 ≤ ((9 / 400 : ℝ) + 1) ^ 2 * c := by
          have hsq : (-u) ^ 2 ≤ (((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by dsimp [u]; linarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]) hu_le 2
          rw [neg_sq, mul_pow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hc0.le,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
          exact hsq
        have h3 : (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u ^ 2) ≤
            (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) ^ 2 * c)) := by
          have := ConcreteBootstrap.chartParams.hCxi_nn; gcongr
        have h4 : (3 / c) * (ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) ^ 2 * c)) =
            3 * ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * ((9 / 400 : ℝ) + 1) ^ 2 := by
          field_simp [hc0.ne']
        exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans (h3.trans_eq h4)
      have h2 : |3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u)| ≤
          3 * cStar * c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1) := by
        have hmu_nn : 0 ≤ -u := by dsimp [u]; linarith [Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
        rw [abs_of_nonneg (by have := cStar_pos; positivity)]
        have hrp : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 2 : ℝ) = c ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add hc0]; norm_num
        calc 3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u)
            ≤ 3 * cStar * c ^ (-(2 / 3 : ℝ)) * (((9 / 400 : ℝ) + 1) * c ^ (1 / 2 : ℝ)) := by
              have := cStar_pos; gcongr
          _ = 3 * cStar * (c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 2 : ℝ)) * ((9 / 400 : ℝ) + 1) := by ring
          _ = 3 * cStar * c ^ (-(1 / 6 : ℝ)) * ((9 / 400 : ℝ) + 1) := by rw [hrp]
      have hce_lt := hc_e c ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := cStar_pos; have := ConcreteBootstrap.chartParams.hCxi_nn; positivity)] at hce_lt
      rw [Real.dist_eq, hdiv]
      linarith [abs_add_le (3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)))
        (3 * cStar * c ^ (-(2 / 3 : ℝ)) * (-u))]
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop cc_cov, eventually_ge_atTop cc_ch,
      eventually_ge_atTop (10000 : ℝ), h12.eventually_ge_atTop 4,
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h16.eventually_ge_atTop (max (1 / (2 * c1 ^ 2)) (1 / virasoroBV ^ 2)),
      hΔ_lim.eventually (Iic_mem_nhds (show xiStar ^ 2 < (xiStar + δ_win) ^ 2 by nlinarith [xiStar_pos, hδw_pos]))] with
        c h1 h2 h3 h4 h5 h6 h7 h8
    have hc0 : 0 < c := by linarith
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc12 : 400 ≤ c ^ (1 / 2 : ℝ) := by linarith
    have h5c1 : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ 5 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      rw [hrp23]
      have hb : 0 < 2 * c1 ^ 2 := by positivity
      have h9 : 1 ≤ 2 * c1 ^ 2 * c ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_left _ _).trans h7); linarith
      nlinarith
    have hA2 : (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1 ≤ virasoroAC c ^ 2 := by
      rw [virasoroAC_sq c hc0.le, hrp23]
      have hb : 0 < virasoroBV ^ 2 := sq_pos_of_pos virasoroBV_pos
      have h9 : 1 ≤ virasoroBV ^ 2 * c ^ (1 / 6 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h7); linarith
      nlinarith
    exact ⟨h1, h2, h3, h4, h5, h6, h5c1, hA2, h8⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_osc : ℝ := 2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2 + 4 * 2 ^ 12 * (100 : ℝ) ^ 12
  refine ⟨max cc 10000, C_osc, le_max_right _ _, by dsimp [C_osc]; have := slitA_pos (xiStar + δ_win); positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hc_cov, hc_ch, hc10, hR4_bd, hCφ_half, h5c1_bd, hA2_bd, hXhi_bd⟩ :=
    hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hc2 : 2 ≤ c := by linarith
  have hR4 : 4 ≤ R := hR4_bd.trans hR.1
  have hR0 : 0 < R := by linarith
  obtain ⟨_, ⟨R', hRR', hR'_rmax, _, hf_diff, _, _, _, hφ_R⟩, hL1⟩ := hHolo hc_h hwf hR
  obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, -, -, hφ_uhat, -⟩ := hch c hc_ch
  let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
  have hR_rho : R < ρ := hRR'.trans (hR'_rmax.trans_lt hρ_gt)
  have hphiR_cont : ContinuousOn phiR (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
  have hphiR_neg : phiR (-R) < 0 := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2; dsimp [phiR]; linarith
  have hphiR_pos : 0 < phiR R := by
    have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1; dsimp [phiR]; linarith
  obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ :=
    intermediate_value_Icc (by linarith : -R ≤ R) hphiR_cont ⟨hphiR_neg.le, hphiR_pos.le⟩
  have hx₀_abs : |x₀| ≤ 1 / 2 := by
    have h1 := (hφ_R x₀ (abs_le.mpr hx₀_Icc)).2.1
    dsimp [phiR] at hx₀_zero; rw [hx₀_zero, zero_sub, abs_neg] at h1; exact h1.trans hCφ_half
  have hphiR_mono : StrictMonoOn phiR (Icc (-R) R) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_cont fun x hx => ?_
    have hx_in : x ∈ Icc (-R) R := interior_subset hx
    have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx_in).trans_lt hR_rho)))).hasDerivAt
    have hdR : HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
    rw [hdR.deriv]
    linarith [(hφ_R x (abs_le.mpr hx_in)).2.2.2.1]
  have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
    abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
  have hphiR_mR_lo : -((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1) ≤ phiR (-R) := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).1
    dsimp [phiR]; linarith [hR.2, hCφ_half]
  have hx_map_Icc : ∀ t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))),
      √(3 * t / c) ∈ Icc xiStar (xiStar + δ_win) := fun t ht => by
    have hΔ0 : virasoroDeltaChart c 0 = xiBar * c := virasoroDeltaChart_zero
    have hxiBar : xiBar = xiStar ^ 2 / 3 := rfl
    have hxiBar_pos : 0 < xiBar := by rw [hxiBar]; positivity [xiStar_pos]
    have hlo : xiStar ≤ √(3 * t / c) := by
      have ht_nn : 0 ≤ t := by have := ht.1; rw [hΔ0] at this; nlinarith
      rw [Real.le_sqrt xiStar_pos.le (by positivity)]
      rw [le_div_iff₀ hc0]; rw [hΔ0, hxiBar] at ht; linarith [ht.1]
    have hΔ_le : virasoroDeltaChart c (phiR (-R)) ≤
        virasoroDeltaChart c (-((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)) :=
      (virasoroDeltaChart_strictAnti hc0).antitoneOn ⟨by linarith, by linarith [sq_nonneg (virasoroAC c)]⟩
        (hA2_mem (-R) ⟨le_rfl, by linarith⟩) hphiR_mR_lo
    have hhi : √(3 * t / c) ≤ xiStar + δ_win := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith [xiStar_pos, hδw_pos], ?_⟩
      calc 3 * t / c ≤ 3 * virasoroDeltaChart c (phiR (-R)) / c := by gcongr; exact ht.2
        _ ≤ 3 * virasoroDeltaChart c (-((9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + 1)) / c := by gcongr
        _ ≤ (xiStar + δ_win) ^ 2 := hXhi_bd
    exact ⟨hlo, hhi⟩
  -- Transfer second integral to `∫ x in (-R)..x₀, lowerWR R (-x) * Re f(x) * lowerSc (Δ_c(phiR x))`
  have hSc_t_cont : ContinuousOn (fun t : ℝ => lowerSc Gout c (√(3 * t / c)))
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R)))) :=
    ((hSc_cont hc2).mono (Icc_subset_Icc_right (by linarith [min_le_left δ_x 1]))).comp
      (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun t ht => hx_map_Icc t ht
  let tMap : ℝ → ℝ := fun x => virasoroDeltaChart c (phiR x)
  have htap_cont : ContinuousOn (lowerTaper phi uhat c R)
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R)))) :=
    gw_continuousOn_lowerTaper hc0 hR0 hphiR_cont hphiR_mono hx₀_Icc hx₀_zero hA2_mem
      (fun x hx => hφ_uhat x ((abs_le.mpr hx).trans (hRR'.le.trans hR'_rmax)))
  have hcov := hCov hc_cov hwf hR le_rfl hx₀_Icc.1 hx₀_Icc.2
    (show ContinuousOn (fun t => lowerTaper phi uhat c R t * lowerSc Gout c (√(3 * t / c)))
        (Icc (virasoroDeltaChart c (phiR x₀)) (virasoroDeltaChart c (phiR (-R)))) by
      rw [hx₀_zero]; exact htap_cont.mul hSc_t_cont)
  dsimp only [phiR] at hx₀_zero
  rw [hx₀_zero] at hcov
  have hcov_eq : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phiR (-R))),
        lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
          lowerSc Gout c (√(3 * t / c))) =
      ∫ x in (-R)..x₀, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
        lowerSc Gout c (√(3 * tMap x / c)) := by
    have h1 : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phiR (-R))),
          lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
            lowerSc Gout c (√(3 * t / c))) =
        ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phiR (-R))),
          (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
            (lowerTaper phi uhat c R t * lowerSc Gout c (√(3 * t / c))) :=
      intervalIntegral.integral_congr fun _ _ => by ring
    rw [h1, hcov]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hx₀_Icc.1] at hx
    have hx_R : |x| ≤ R := abs_le.mpr ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
    have ht_mem : tMap x ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) := by
      refine ⟨?_, ?_⟩
      · dsimp only [tMap, phiR]; rw [← hx₀_zero]
        exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
          (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hA2_mem x₀ hx₀_Icc)
          (hphiR_mono.monotoneOn ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx.2)
      · exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩)
          (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)
          (hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1)
    unfold lowerTaper
    dsimp only [tMap, phiR] at ht_mem ⊢
    rw [ite_eq_left (mem_Icc.mp ht_mem), virasoroUChart_deltaChart hc0
      (abs_le.mpr (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩))]
    dsimp only [uhat, phi]
    rw [hφ_uhat x (hx_R.trans (hRR'.le.trans hR'_rmax))]; ring
  have hfst_eq : (∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
        Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) =
      ∫ x in (-R)..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
        Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ)))
    simp only [neg_zero, neg_neg] at hcomp; exact hcomp
  rw [hfst_eq, hcov_eq]
  -- Split both at `-2` (note `-R < -2 < x₀` and `-2 < 0`)
  have hF_re_c : ContinuousOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hF_norm_c : ContinuousOn (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) (Icc (-R) R) :=
    continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))
  have hWR_c : Continuous (fun x : ℝ => lowerWR R (-x)) := by unfold lowerWR lowerW6; fun_prop
  have hsin_c : ContinuousOn (fun x : ℝ => Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) (Icc (-R) 0) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_const.mul
      ((continuous_neg.continuousOn).rpow_const fun _ _ => Or.inr (by norm_num)))
  have hΔC_c : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
    have hdom := virasoroAC_sq_lt_domain hc0
    have h1 : ContinuousOn (fun u : ℝ => (virasoroDeltaChartC c (u : ℂ)).re)
        (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
      Complex.continuous_re.comp_continuousOn ((virasoroDeltaChartC_analyticOnNhd hc0).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun u hu => mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hdom))
    exact h1.congr fun u hu => by dsimp only; rw [virasoroDeltaChartC_ofReal hc0 (abs_le.mpr hu), Complex.ofReal_re]
  have ht_cont : ContinuousOn tMap (Icc (-R) x₀) :=
    hΔC_c.comp (hphiR_cont.mono (Icc_subset_Icc_right hx₀_Icc.2)) fun x hx =>
      hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩
  have hSc_x_c : ContinuousOn (fun x : ℝ => lowerSc Gout c (√(3 * tMap x / c))) (Icc (-R) x₀) :=
    hSc_t_cont.comp ht_cont fun x hx => ⟨by
      dsimp only [tMap, phiR]; rw [← hx₀_zero]
      exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
        (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hA2_mem x₀ hx₀_Icc)
        (hphiR_mono.monotoneOn ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx.2),
      (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩)
        (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)
        (hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1)⟩
  have hi1 : IntervalIntegrable (fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
      Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) volume (-R) 0 :=
    ((hWR_c.continuousOn.mul (hF_re_c.mono (Icc_subset_Icc_right hR0.le))).mul hsin_c).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable (fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
      lowerSc Gout c (√(3 * tMap x / c))) volume (-R) x₀ :=
    ((hWR_c.continuousOn.mul (hF_re_c.mono (Icc_subset_Icc_right hx₀_Icc.2))).mul hSc_x_c).intervalIntegrable_of_Icc hx₀_Icc.1
  have hm2_0 : (-2 : ℝ) ∈ uIcc (-R) 0 := by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by norm_num⟩
  have hm2_x0 : (-2 : ℝ) ∈ uIcc (-R) x₀ := by
    rw [uIcc_of_le hx₀_Icc.1]; exact ⟨by linarith, by linarith [(abs_le.mp hx₀_abs).1]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.mono_set (uIcc_subset_uIcc_left hm2_0))
      (hi1.mono_set (uIcc_subset_uIcc_right hm2_0)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi2.mono_set (uIcc_subset_uIcc_left hm2_x0))
      (hi2.mono_set (uIcc_subset_uIcc_right hm2_x0))]
  have hL1_sub : ∀ {a b : ℝ}, -R ≤ a → a ≤ b → b ≤ R → ∫ x in a..b, ‖lowerF prob phi c g (x : ℂ)‖ ≤ 1 := fun {a b} ha hab hb => by
    have hi_norm : IntervalIntegrable (fun x : ℝ => ‖lowerF prob phi c g (x : ℂ)‖) volume (-R) R :=
      hF_norm_c.intervalIntegrable_of_Icc (by linarith : -R ≤ R)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨ha, hab.trans hb⟩)))
      (hi_norm.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨ha, hab.trans hb⟩)))
    have hi_r := hi_norm.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨ha, hab.trans hb⟩))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_r.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hab.trans hb)]; exact ⟨hab, hb⟩)))
      (hi_r.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (hab.trans hb)]; exact ⟨hab, hb⟩)))
    have hnn1 : 0 ≤ ∫ x in (-R)..a, ‖lowerF prob phi c g (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg ha fun _ _ => norm_nonneg _
    have hnn3 : 0 ≤ ∫ x in b..R, ‖lowerF prob phi c g (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg hb fun _ _ => norm_nonneg _
    linarith [h1, h2, hnn1, hnn3, hL1]
  have hR12_le : R ^ (-12 : ℤ) ≤ (100 : ℝ) ^ 12 * c ^ (-(2 / 3 : ℝ)) := by
    have h1 : (R ^ 12)⁻¹ ≤ ((c ^ (1 / 2 : ℝ) / 100) ^ 12)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR.1 12)
    have h2 : ((c ^ (1 / 2 : ℝ) / 100) ^ 12)⁻¹ = (100 : ℝ) ^ 12 * c ^ (-6 : ℝ) := by
      rw [div_pow, inv_div, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 12, ← Real.rpow_mul hc0.le,
        div_eq_mul_inv, ← Real.rpow_neg hc0.le]; norm_num
    have h3 : c ^ (-6 : ℝ) ≤ c ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have ht_maps : ∀ x ∈ Icc (-R) x₀, tMap x ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phiR (-R))) :=
    fun x hx => ⟨by
      dsimp only [tMap, phiR]; rw [← hx₀_zero]
      exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
        (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩) (hA2_mem x₀ hx₀_Icc)
        (hphiR_mono.monotoneOn ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx₀_Icc hx.2),
      (virasoroDeltaChart_strictAnti hc0).antitoneOn (hA2_mem (-R) ⟨le_rfl, by linarith⟩)
        (hA2_mem x ⟨hx.1, hx.2.trans hx₀_Icc.2⟩)
        (hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hx.2.trans hx₀_Icc.2⟩ hx.1)⟩
  -- Main region `[-R, -2]`: pointwise phase difference `≤ (2 Cφ² + 4/slitA²) c^{-2/3}`
  have hmain : |(∫ x in (-R)..(-2 : ℝ), lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
        Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) +
      (∫ x in (-R)..(-2 : ℝ), lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
        lowerSc Gout c (√(3 * tMap x / c)))| ≤
      (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) := by
    rw [← intervalIntegral.integral_add (hi1.mono_set (uIcc_subset_uIcc_left hm2_0))
      (hi2.mono_set (uIcc_subset_uIcc_left hm2_x0))]
    have hni := intervalIntegral.abs_integral_le_integral_abs
      (f := fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ)) +
        lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c)))
      (μ := volume) (by linarith : -R ≤ -2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ -2)
      (((hi1.mono_set (uIcc_subset_uIcc_left hm2_0)).add (hi2.mono_set (uIcc_subset_uIcc_left hm2_x0))).abs)
      ((continuousOn_const.mul (hF_norm_c.mono (Icc_subset_Icc le_rfl (by linarith)))).intervalIntegrable_of_Icc (by linarith))
      (fun x hx => by
        have hx_R : |x| ≤ R := abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
        have hx_mR_x0 : x ∈ Icc (-R) x₀ := ⟨hx.1, by linarith [hx.2, (abs_le.mp hx₀_abs).1]⟩
        obtain ⟨hw_nn, hw_le1, _⟩ := lowerWR_bounds hR0 (by rwa [abs_neg])
        set v : ℝ := -x
        set v' : ℝ := -phiR x
        have hv_ge2 : 2 ≤ v := by dsimp [v]; linarith [hx.2]
        have hdiff_vv' : |v - v'| ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by
          have : v - v' = phiR x - x := by dsimp [v, v']; ring
          rw [this]; exact (hφ_R x hx_R).2.1
        have hv'_ge1 : 1 ≤ v' := by
          have := (abs_le.mp (hdiff_vv'.trans hCφ_half)).2; linarith
        have hv'_pos : 0 < v' := by linarith
        have hut_neg : phiR x < 0 := by dsimp [v'] at hv'_pos; linarith
        have hut_lo : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ phiR x := by
          have h1 : phiR (-R) ≤ phiR x := hphiR_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, by linarith [hx.2]⟩ hx.1
          linarith [hphiR_mR_lo, h5c1_bd]
        have hpm := gwUhat_phase_match prob.w hw hA hc2 hut_lo hut_neg
        have hu_band : -(FiveTerm.chartParams.δ_band * c ^ (2 / 3 : ℝ)) ≤ phiR x := by
          have h1 : 5 * c1 ^ 2 ≤ FiveTerm.chartParams.δ_band := by
            have h2 : c1 ≤ √(FiveTerm.chartParams.δ_band / 10) := by unfold c1 gwC1; exact (min_le_right _ _).trans (min_le_right _ _)
            have hsq : c1 ^ 2 ≤ FiveTerm.chartParams.δ_band / 10 :=
              (pow_le_pow_left₀ hc1_pos.le h2 2).trans_eq (Real.sq_sqrt (div_nonneg FiveTerm.chartParams.hδ_band_pos.le (by norm_num)))
            linarith [FiveTerm.chartParams.hδ_band_pos]
          nlinarith [Real.rpow_nonneg hc0.le (2 / 3 : ℝ)]
        have hcum := cumulN_eq_four_thirds_ut hc0 hu_band hut_neg hpm.1
        have hth : lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * tMap x / c))) =
            2 * √v' * (v' - v) := by
          have hu_eq : gwUhat prob.w hw hA c (phiR x) = x := by
            dsimp only [phiR, phi]; exact hφ_uhat x (hx_R.trans (hRR'.le.trans hR'_rmax))
          have h1 := hpm.2.2
          rw [hu_eq] at h1
          have hy_eq : lowerY (√(3 * tMap x / c)) = lowerYVal (√(3 * virasoroDeltaChart c (phiR x) / c)) := rfl
          unfold lowerThetaEps lowerMt
          rw [hy_eq]
          dsimp only [Gout, v, v', tMap] at h1 ⊢
          linarith
        have hphase_diff : |(lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * tMap x / c))) -
            2 * π * c * cumulN (√(3 * tMap x / c))) - (-(4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            2 * Cφ ^ 2 * c ^ (-(2 / 3 : ℝ)) := by
          rw [hth, ← hcum]
          have harg : 2 * √v' * (v' - v) - 4 / 3 * (-phiR x) ^ (3 / 2 : ℝ) - -(4 / 3 * v ^ (3 / 2 : ℝ)) =
              (4 / 3 : ℝ) * (v' + (v - v')) ^ (3 / 2 : ℝ) - (4 / 3 : ℝ) * v' ^ (3 / 2 : ℝ) - 2 * √v' * (v - v') := by
            dsimp [v']; ring_nf
          rw [harg]
          have hδ_half : |v - v'| ≤ v' / 2 := (hdiff_vv'.trans hCφ_half).trans (by linarith)
          have htay := rpow_three_halves_taylor_err hv'_pos hδ_half
          have hv'_rpow : v' ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv'_ge1 (by norm_num)
          have hsq : (v - v') ^ 2 ≤ Cφ ^ 2 * c ^ (-(2 / 3 : ℝ)) := by
            have h1 : (v - v') ^ 2 ≤ (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 := by
              rw [← sq_abs (v - v')]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_vv' 2
            rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc0.le,
              show -(1 / 3 : ℝ) * (2 : ℕ) = -(2 / 3 : ℝ) by norm_num] at h1
            exact h1
          calc _ ≤ 2 * v' ^ (-(1 / 2 : ℝ)) * (v - v') ^ 2 := htay
            _ ≤ 2 * 1 * (Cφ ^ 2 * c ^ (-(2 / 3 : ℝ))) := by
                have := Real.rpow_nonneg hv'_pos.le (-(1 / 2 : ℝ)); gcongr
            _ = 2 * Cφ ^ 2 * c ^ (-(2 / 3 : ℝ)) := by ring
        have hx_mem : √(3 * tMap x / c) ∈ Icc xiStar (xiStar + δ_win) :=
          hx_map_Icc (tMap x) (ht_maps x hx_mR_x0)
        have hsc_diff : |Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) + lowerSc Gout c (√(3 * tMap x / c))| ≤
            (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) := by
          set θ := lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * tMap x / c))) -
            2 * π * c * cumulN (√(3 * tMap x / c))
          set W := lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * tMap x / c)))
          have hdecomp : Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) + W * Real.sin θ =
              (Real.sin θ - Real.sin (-(4 / 3 * v ^ (3 / 2 : ℝ)))) - (1 - W) * Real.sin θ := by
            rw [Real.sin_neg]; ring
          change |Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) + W * Real.sin θ| ≤ _
          rw [hdecomp]
          have h1 : |Real.sin θ - Real.sin (-(4 / 3 * v ^ (3 / 2 : ℝ)))| ≤ 2 * Cφ ^ 2 * c ^ (-(2 / 3 : ℝ)) :=
            (Real.abs_sin_sub_sin_le _ _).trans hphase_diff
          have h2 : |(1 - W) * Real.sin θ| ≤ (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) := by
            rw [abs_mul]
            have hc_pow : c ^ (-2 : ℝ) ≤ c ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
            calc |1 - W| * |Real.sin θ|
                ≤ ((4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-2 : ℝ)) * 1 :=
                  mul_le_mul (one_sub_lowerWeps_le hc2 hx_mem.1 hx_mem.2) (Real.abs_sin_le_one _)
                    (abs_nonneg _) (by have := slitA_pos (xiStar + δ_win); positivity)
              _ ≤ (4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left hc_pow (by have := slitA_pos (xiStar + δ_win); positivity)
          have htri := abs_sub (Real.sin θ - Real.sin (-(4 / 3 * v ^ (3 / 2 : ℝ)))) ((1 - W) * Real.sin θ)
          linarith
        have hfac : lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ)) +
            lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c)) =
            lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
              (Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) + lowerSc Gout c (√(3 * tMap x / c))) := by ring
        dsimp only [Pi.mul_apply]
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg hw_nn]
        calc lowerWR R (-x) * |(lowerF prob phi c g (x : ℂ)).re| *
              |Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) + lowerSc Gout c (√(3 * tMap x / c))|
            ≤ 1 * ‖lowerF prob phi c g (x : ℂ)‖ *
              ((2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ))) :=
              mul_le_mul (mul_le_mul hw_le1 (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one)
                hsc_diff (abs_nonneg _) (by positivity)
          _ = (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) *
              ‖lowerF prob phi c g (x : ℂ)‖ := by ring)
    dsimp only [Pi.mul_apply] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    calc _ ≤ (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) *
          ∫ x in (-R)..(-2 : ℝ), ‖lowerF prob phi c g (x : ℂ)‖ := hni.trans hmono
      _ ≤ (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hL1_sub le_rfl (by linarith) (by linarith))
            (by have := slitA_pos (xiStar + δ_win); positivity)
      _ = _ := mul_one _
  -- Small region 1: `[-2, 0]`
  have hsm1 : |∫ x in (-2 : ℝ)..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
      Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))| ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) := by
    have hni := intervalIntegral.abs_integral_le_integral_abs
      (f := fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ)))
      (μ := volume) (by norm_num : (-2 : ℝ) ≤ 0)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-2 : ℝ) ≤ 0)
      (hi1.mono_set (uIcc_subset_uIcc_right hm2_0)).abs
      ((continuousOn_const.mul (hF_norm_c.mono (Icc_subset_Icc (by linarith) hR0.le))).intervalIntegrable_of_Icc (by norm_num))
      (fun x hx => by
        have hx_le2 : |-x| ≤ 2 := by rw [abs_neg, abs_le]; constructor <;> linarith [hx.1, hx.2]
        obtain ⟨hw_nn, _, hw_ub⟩ := lowerWR_bounds hR0 (hx_le2.trans (by linarith))
        dsimp only [Pi.mul_apply]
        rw [abs_mul, abs_mul, abs_of_nonneg hw_nn]
        have hw2 : lowerWR R (-x) ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) := by
          refine hw_ub.trans ?_
          rw [div_pow, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, div_eq_mul_inv]
          have : |-x| ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (abs_nonneg _) hx_le2 12
          nlinarith [inv_nonneg.mpr (pow_nonneg hR0.le 12)]
        calc lowerWR R (-x) * |(lowerF prob phi c g (x : ℂ)).re| * |Real.sin _|
            ≤ (2 * 2 ^ 12 * R ^ (-12 : ℤ)) * ‖lowerF prob phi c g (x : ℂ)‖ * 1 :=
              mul_le_mul (mul_le_mul hw2 (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity))
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 * 2 ^ 12 * R ^ (-12 : ℤ) * ‖lowerF prob phi c g (x : ℂ)‖ := mul_one _)
    dsimp only [Pi.mul_apply] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    calc _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) * ∫ x in (-2 : ℝ)..0, ‖lowerF prob phi c g (x : ℂ)‖ := hni.trans hmono
      _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) * 1 := mul_le_mul_of_nonneg_left (hL1_sub (by linarith) (by norm_num) hR0.le) (by positivity)
      _ = 2 * 2 ^ 12 * R ^ (-12 : ℤ) := mul_one _
  -- Small region 2: `[-2, x₀]`
  have hsm2 : |∫ x in (-2 : ℝ)..x₀, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re *
      lowerSc Gout c (√(3 * tMap x / c))| ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) := by
    have hm2_le : (-2 : ℝ) ≤ x₀ := by linarith [(abs_le.mp hx₀_abs).1]
    have hni := intervalIntegral.abs_integral_le_integral_abs
      (f := fun x : ℝ => lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c)))
      (μ := volume) hm2_le
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hm2_le
      (hi2.mono_set (uIcc_subset_uIcc_right hm2_x0)).abs
      ((continuousOn_const.mul (hF_norm_c.mono (Icc_subset_Icc (by linarith) hx₀_Icc.2))).intervalIntegrable_of_Icc hm2_le)
      (fun x hx => by
        have hx_le2 : |-x| ≤ 2 := by rw [abs_neg, abs_le]; constructor <;> linarith [hx.1, hx.2, (abs_le.mp hx₀_abs).2]
        obtain ⟨hw_nn, _, hw_ub⟩ := lowerWR_bounds hR0 (hx_le2.trans (by linarith))
        have hx_mem : √(3 * tMap x / c) ∈ Icc xiStar (xiStar + δ_win) :=
          hx_map_Icc (tMap x) (ht_maps x ⟨by linarith [hx.1], hx.2⟩)
        dsimp only [Pi.mul_apply]
        rw [abs_mul, abs_mul, abs_of_nonneg hw_nn]
        have hw2 : lowerWR R (-x) ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) := by
          refine hw_ub.trans ?_
          rw [div_pow, show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, div_eq_mul_inv]
          have : |-x| ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (abs_nonneg _) hx_le2 12
          nlinarith [inv_nonneg.mpr (pow_nonneg hR0.le 12)]
        calc lowerWR R (-x) * |(lowerF prob phi c g (x : ℂ)).re| * |lowerSc Gout c (√(3 * tMap x / c))|
            ≤ (2 * 2 ^ 12 * R ^ (-12 : ℤ)) * ‖lowerF prob phi c g (x : ℂ)‖ * 1 :=
              mul_le_mul (mul_le_mul hw2 (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity))
                (abs_lowerSc_le_one Gout hc2 hx_mem.1) (abs_nonneg _) (by positivity)
          _ = 2 * 2 ^ 12 * R ^ (-12 : ℤ) * ‖lowerF prob phi c g (x : ℂ)‖ := mul_one _)
    dsimp only [Pi.mul_apply] at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    calc _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) * ∫ x in (-2 : ℝ)..x₀, ‖lowerF prob phi c g (x : ℂ)‖ := hni.trans hmono
      _ ≤ 2 * 2 ^ 12 * R ^ (-12 : ℤ) * 1 := mul_le_mul_of_nonneg_left (hL1_sub (by linarith) hm2_le hx₀_Icc.2) (by positivity)
      _ = 2 * 2 ^ 12 * R ^ (-12 : ℤ) := mul_one _
  have hrearr :
      ((∫ x in (-R)..(-2 : ℝ), lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) +
        ∫ x in (-2 : ℝ)..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) +
      ((∫ x in (-R)..(-2 : ℝ), lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c))) +
        ∫ x in (-2 : ℝ)..x₀, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c))) =
      ((∫ x in (-R)..(-2 : ℝ), lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) +
        ∫ x in (-R)..(-2 : ℝ), lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c))) +
      (∫ x in (-2 : ℝ)..0, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * Real.sin (4 / 3 * (-x) ^ (3 / 2 : ℝ))) +
      (∫ x in (-2 : ℝ)..x₀, lowerWR R (-x) * (lowerF prob phi c g (x : ℂ)).re * lowerSc Gout c (√(3 * tMap x / c))) := by ring
  rw [hrearr]
  have htri : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d => by
    linarith [abs_add_le (a + b) d, abs_add_le a b]
  calc _ ≤ _ := htri _ _ _
    _ ≤ (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) +
          2 * 2 ^ 12 * R ^ (-12 : ℤ) + 2 * 2 ^ 12 * R ^ (-12 : ℤ) := add_le_add (add_le_add hmain hsm1) hsm2
    _ = (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) +
          4 * 2 ^ 12 * R ^ (-12 : ℤ) := by ring
    _ ≤ (2 * Cφ ^ 2 + 4 / slitA (xiStar + δ_win) ^ 2) * c ^ (-(2 / 3 : ℝ)) +
          4 * 2 ^ 12 * ((100 : ℝ) ^ 12 * c ^ (-(2 / 3 : ℝ))) := by gcongr
    _ = C_osc * c ^ (-(2 / 3 : ℝ)) := by dsimp [C_osc]; ring

/-- **Taper truncation `[Δ_c(0), Δ_c(-c^{1/3})]` (T7)**:
`|∫_{Δ_c(0)}^{Δ_c(-c^{1/3})} tap * dm * (1 + 2 sc)| ≤ C c^{-2}`. -/
theorem gw_mesoscopic_taper_trunc (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let Gout := GoutWA prob.w (nullAmp prob)
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w hw hA
    let uhat := gwUhat prob.w hw hA
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g → MesoscopicRadiusRange c R →
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ)))),
              lowerTaper phi uhat c R t *
                (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                (1 + 2 * lowerSc Gout c (√(3 * t / c)))| ≤ C * c ^ (-2 : ℝ) := by
  intro Gout hA phi uhat
  obtain ⟨cc_h, Cφ, hcc10, _, hHolo⟩ := gw_lowerF_holo_real prob hw
  obtain ⟨cc_ch, _, _, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  obtain ⟨δ_x, hδx_pos, hSc_cont⟩ := continuousOn_lowerSc_near_xiStar prob
  let Csrc : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty Csrc
  have hev : ∀ᶠ c : ℝ in atTop,
      cc_h ≤ c ∧ cc_ch ≤ c ∧ Q.cQ ≤ c ∧ 10000 ≤ c ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 ∧
      2 * c ^ (1 / 3 : ℝ) + 1 ≤ c ^ (1 / 2 : ℝ) / 100 ∧
      c ^ (1 / 3 : ℝ) ≤ virasoroAC c ^ 2 ∧
      3 * virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) / c ≤ (xiStar + δ_x) ^ 2 := by
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have h13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hΔ_lim : Tendsto (fun c : ℝ => 3 * virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) / c) atTop (𝓝 (xiStar ^ 2)) := by
      have hlim0 : Tendsto (fun c : ℝ => 3 * (cStar + chartParams.C_xi) * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul _
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨c_e, hc_e⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
      obtain ⟨c_a, hc_a⟩ := (h13.eventually_ge_atTop (max 1 (1 / (2 * virasoroBV ^ 2)))).exists_forall_of_atTop
      refine ⟨max (max c_e c_a) 10000, fun c hc => ?_⟩
      have hc10 : 10000 ≤ c := (le_max_right _ _).trans hc
      have hc0 : 0 < c := by linarith
      set u : ℝ := -(c ^ (1 / 3 : ℝ))
      have hu_abs : |u| ≤ virasoroAC c ^ 2 := by
        rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hc0 _), virasoroAC_sq c hc0.le]
        have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hc0]; norm_num
        rw [hrp23]
        have hb : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
        have h8 : 1 ≤ 2 * virasoroBV ^ 2 * c ^ (1 / 3 : ℝ) := by
          have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans (hc_a c ((le_max_right _ _).trans ((le_max_left _ _).trans hc))))
          linarith
        nlinarith [Real.rpow_nonneg hc0.le (1 / 3 : ℝ)]
      have herr := virasoro_deltaChart_err hc0 hu_abs
      have hxi : 3 * xiBar = xiStar ^ 2 := by unfold xiBar; ring
      have hdiv : 3 * virasoroDeltaChart c u / c - xiStar ^ 2 =
          3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)) +
          3 * cStar * c ^ (-(1 / 3 : ℝ)) := by
        have hrp1 : c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) / c = c ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hc0, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
        dsimp [u]; rw [← hxi, ← hrp1]; field_simp [hc0.ne']; ring
      have h1 : |3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u))| ≤
          3 * chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hu2 : u ^ 2 = c ^ (2 / 3 : ℝ) := by
          dsimp [u]; rw [neg_sq, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
        have h3 : (3 / c) * (chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u ^ 2) =
            3 * chartParams.C_xi * c ^ (-(2 / 3 : ℝ)) := by
          rw [hu2]
          have hrp : c ^ (-(1 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_add hc0, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
          calc (3 / c) * (chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * c ^ (2 / 3 : ℝ))
              = 3 * chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) / c) := by ring
            _ = 3 * chartParams.C_xi * c ^ (-(2 / 3 : ℝ)) := by rw [hrp]
        have hpow : c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans
          (h3.le.trans (mul_le_mul_of_nonneg_left hpow (by have := chartParams.hCxi_nn; positivity)))
      have hce_lt := hc_e c ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := cStar_pos; have := chartParams.hCxi_nn; positivity)] at hce_lt
      rw [Real.dist_eq, hdiv]
      have h2 : |3 * cStar * c ^ (-(1 / 3 : ℝ))| = 3 * cStar * c ^ (-(1 / 3 : ℝ)) :=
        abs_of_nonneg (by have := cStar_pos; positivity)
      linarith [abs_add_le (3 / c * (virasoroDeltaChart c u - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * u)))
        (3 * cStar * c ^ (-(1 / 3 : ℝ)))]
    filter_upwards [eventually_ge_atTop cc_h, eventually_ge_atTop cc_ch, eventually_ge_atTop Q.cQ,
      eventually_ge_atTop (10000 : ℝ), hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h16.eventually_ge_atTop 300, h13.eventually_ge_atTop (max 1 (1 / (2 * virasoroBV ^ 2))),
      hΔ_lim.eventually (Iic_mem_nhds (show xiStar ^ 2 < (xiStar + δ_x) ^ 2 by nlinarith [xiStar_pos, hδx_pos]))] with
        c h1 h2 h3 h4 h5 h6 h7 h8
    have hc0 : 0 < c := by linarith
    have hrp12 : c ^ (1 / 2 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hc13_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) := (le_max_left _ _).trans h7
    have h2c : 2 * c ^ (1 / 3 : ℝ) + 1 ≤ c ^ (1 / 2 : ℝ) / 100 := by
      rw [hrp12]; nlinarith
    have hA2 : c ^ (1 / 3 : ℝ) ≤ virasoroAC c ^ 2 := by
      rw [virasoroAC_sq c hc0.le]
      have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hc0]; norm_num
      rw [hrp23]
      have hb : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
      have h9 : 1 ≤ 2 * virasoroBV ^ 2 * c ^ (1 / 3 : ℝ) := by
        have := (div_le_iff₀ hb).mp ((le_max_right _ _).trans h7); linarith
      nlinarith
    exact ⟨h1, h2, h3, h4, h5, h2c, hA2, h8⟩
  obtain ⟨cc, hcc⟩ := eventually_atTop.mp hev
  let C_tr : ℝ := 6 * (200 : ℝ) ^ 12
  refine ⟨max cc 10000, C_tr, le_max_right _ _, by dsimp [C_tr]; positivity,
    fun {c T R g} hc hwf hR => ?_⟩
  obtain ⟨hc_h, hc_ch, hcQ, hc10, hCφ_half, h2c_bd, hA2_bd, hXhi_t1⟩ := hcc c ((le_max_left _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hc2 : 2 ≤ c := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR.1
  obtain ⟨hM_pos, ⟨R', hRR', hR'_rmax, _, _, _, _, _, hφ_R⟩, _⟩ := hHolo hc_h hwf hR
  obtain ⟨⟨ρ, hρ_gt, hφ_diff⟩, -, -, hφ_uhat, -⟩ := hch c hc_ch
  set t0 : ℝ := virasoroDeltaChart c 0
  set t1 : ℝ := virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ)))
  have hc13_nn : 0 ≤ c ^ (1 / 3 : ℝ) := by positivity
  have hc13_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have ht0_pos : 0 < t0 := virasoroDeltaChart_pos hc0 (by simp [sq_nonneg])
  have ht0_le_t1 : t0 ≤ t1 :=
    (virasoroDeltaChart_strictAnti hc0).antitoneOn ⟨by linarith, by linarith [sq_nonneg (virasoroAC c)]⟩
      ⟨by linarith [sq_nonneg (virasoroAC c)], sq_nonneg _⟩ (by linarith)
  have ht1_le_tR : t1 ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re := by
    have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
    have hA2_mR : |(phi c ((-R : ℝ) : ℂ)).re| ≤ virasoroAC c ^ 2 := by
      have := (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.2.1; linarith [sq_nonneg (virasoroAC c)]
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2_mR)
      ⟨by linarith, by linarith [sq_nonneg (virasoroAC c)]⟩ (by linarith [hR.1, h2c_bd, hCφ_half])
  have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c / 12) t := fun {t} ht => by
    have ha : prob.totalShift ≤ c / 12 := by have := Q.hcQ_prob_shift; change 24 * prob.totalShift ≤ Q.cQ at this; linarith
    exact FixedWeightProblem.cardyV_nonneg prob ha ht
  let dm_abs : ℝ → ℝ := fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  have hint_abs : IntegrableOn dm_abs (Ioi 0) := hwf.1.int_cardy.div_const _
  have hM_eq1 : ∫ t in Ioi (0 : ℝ), dm_abs t = 1 := by
    dsimp [dm_abs]
    rw [MeasureTheory.integral_div]
    exact div_self hM_pos.ne'
  have hΔC_c : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
    have hdom := virasoroAC_sq_lt_domain hc0
    have h1 : ContinuousOn (fun u : ℝ => (virasoroDeltaChartC c (u : ℂ)).re)
        (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
      Complex.continuous_re.comp_continuousOn ((virasoroDeltaChartC_analyticOnNhd hc0).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun u hu => mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hdom))
    exact h1.congr fun u hu => by dsimp only; rw [virasoroDeltaChartC_ofReal hc0 (abs_le.mpr hu), Complex.ofReal_re]
  -- Bound integrand pointwise on `Icc t0 t1` by `C_tr * c^{-2} * dm_abs t`
  have hpt : ∀ t ∈ Icc t0 t1,
      |lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
        (1 + 2 * lowerSc Gout c (√(3 * t / c)))| ≤ C_tr * c ^ (-2 : ℝ) * dm_abs t := fun t ht => by
    have ht_mem : virasoroDeltaChart c 0 ≤ t ∧ t ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re :=
      ⟨ht.1, ht.2.trans ht1_le_tR⟩
    set ut : ℝ := virasoroUChart c (t / c)
    have hut_Icc : ut ∈ Icc (-(c ^ (1 / 3 : ℝ))) 0 := by
      have hΔ_sub : ContinuousOn (virasoroDeltaChart c) (Icc (-(c ^ (1 / 3 : ℝ))) 0) :=
        hΔC_c.mono (Icc_subset_Icc (by linarith) (sq_nonneg _))
      obtain ⟨u, hu_Icc, hΔu⟩ := intermediate_value_Icc' (by linarith : -(c ^ (1 / 3 : ℝ)) ≤ 0) hΔ_sub ht
      have hu_A2 : |u| ≤ virasoroAC c ^ 2 := abs_le.mpr ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2, sq_nonneg (virasoroAC c)]⟩
      have hut_eq : ut = u := by
        dsimp only [ut]; rw [← hΔu]; exact virasoroUChart_deltaChart hc0 hu_A2
      rwa [hut_eq]
    -- Find `x ∈ [-R, R]` with `(phi c x).re = ut`, so `uhat c ut = x` and `|x| ≤ 2 c^{1/3}`
    let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
    have hR_rho : R < ρ := hRR'.trans (hR'_rmax.trans_lt hρ_gt)
    have hphiR_cont : ContinuousOn phiR (Icc (-R) R) :=
      Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
    have hphiR_mR : phiR (-R) ≤ ut := by
      have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2
      dsimp [phiR]; linarith [hR.1, h2c_bd, hCφ_half, hut_Icc.1]
    have hphiR_R : ut ≤ phiR R := by
      have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1
      dsimp [phiR]; linarith [hR.1, h2c_bd, hCφ_half, hut_Icc.2]
    obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hphiR_cont ⟨hphiR_mR, hphiR_R⟩
    have hx_R : |x| ≤ R := abs_le.mpr hx_Icc
    have huhat_x : uhat c ut = x := by rw [← hx_eq]; exact hφ_uhat x (hx_R.trans (hRR'.le.trans hR'_rmax))
    have hx_abs : |-x| ≤ 2 * c ^ (1 / 3 : ℝ) := by
      have h1 := (hφ_R x hx_R).2.1.trans hCφ_half
      dsimp [phiR] at hx_eq; rw [hx_eq] at h1
      rw [abs_neg, abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, hut_Icc.1, hut_Icc.2]
    have htap_bd : |lowerTaper phi uhat c R t| ≤ 2 * (200 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
      unfold lowerTaper; rw [ite_eq_left ht_mem, huhat_x]
      obtain ⟨hw_nn, _, hw_ub⟩ := lowerWR_bounds hR0 (by rwa [abs_neg])
      rw [abs_of_nonneg hw_nn]
      have hrat : |-x| / R ≤ 200 * c ^ (-(1 / 6 : ℝ)) := by
        have h1 : |-x| / R ≤ (2 * c ^ (1 / 3 : ℝ)) / (c ^ (1 / 2 : ℝ) / 100) :=
          div_le_div₀ (by positivity) hx_abs (by positivity) hR.1
        have h2 : (2 * c ^ (1 / 3 : ℝ)) / (c ^ (1 / 2 : ℝ) / 100) = 200 * c ^ (-(1 / 6 : ℝ)) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hc0.le]
          calc 2 * c ^ (1 / 3 : ℝ) * 100 * c ^ (-(1 / 2 : ℝ))
              = 200 * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ))) := by ring
            _ = 200 * c ^ (-(1 / 6 : ℝ)) := by rw [← Real.rpow_add hc0]; norm_num
        exact h1.trans_eq h2
      have hpow : (|-x| / R) ^ 12 ≤ (200 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hrat 12
        rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 6 : ℝ))) 12, ← Real.rpow_mul hc0.le,
          show -(1 / 6 : ℝ) * (12 : ℕ) = -2 by norm_num] at h1
        exact h1
      exact hw_ub.trans (by linarith)
    have hsc_bd : |1 + 2 * lowerSc Gout c (√(3 * t / c))| ≤ 3 := by
      have hx_ge : xiStar ≤ √(3 * t / c) := by
        have hΔ0 : t0 = xiBar * c := virasoroDeltaChart_zero
        have hxiBar : xiBar = xiStar ^ 2 / 3 := rfl
        have ht_nn : 0 ≤ t := ht0_pos.le.trans ht.1
        rw [Real.le_sqrt xiStar_pos.le (by positivity), le_div_iff₀ hc0]
        have := ht.1; rw [hΔ0, hxiBar] at this; linarith
      have h1 := abs_lowerSc_le_one Gout hc2 hx_ge
      calc |1 + 2 * lowerSc Gout c (√(3 * t / c))|
          ≤ |1| + |2 * lowerSc Gout c (√(3 * t / c))| := abs_add_le _ _
        _ = 1 + 2 * |lowerSc Gout c (√(3 * t / c))| := by rw [abs_one, abs_mul, abs_two]
        _ ≤ 3 := by linarith
    have hdm_abs : |g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g| = dm_abs t := by
      dsimp [dm_abs]; rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (hV_nn (ht0_pos.le.trans ht.1))]
    rw [abs_mul, abs_mul, hdm_abs]
    have hdm_nn : 0 ≤ dm_abs t := div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (ht0_pos.le.trans ht.1))) hM_pos.le
    calc |lowerTaper phi uhat c R t| * dm_abs t * |1 + 2 * lowerSc Gout c (√(3 * t / c))|
        ≤ (2 * (200 : ℝ) ^ 12 * c ^ (-2 : ℝ)) * dm_abs t * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right htap_bd hdm_nn) hsc_bd (abs_nonneg _) (by positivity)
      _ = C_tr * c ^ (-2 : ℝ) * dm_abs t := by dsimp [C_tr]; ring
  rw [intervalIntegral.integral_of_le ht0_le_t1]
  have h1 := MeasureTheory.norm_integral_le_integral_norm
    (f := fun t => lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
      (1 + 2 * lowerSc Gout c (√(3 * t / c)))) (μ := volume.restrict (Ioc t0 t1))
  rw [Real.norm_eq_abs] at h1
  have hint_sub : IntegrableOn dm_abs (Ioc t0 t1) :=
    hint_abs.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0_pos.le))
  -- Also `lowerTaper` and `lowerSc` are continuous on `Icc t0 t1`, hence AEStronglyMeasurable on `Ioc t0 t1`
  have hmeas_lhs : AEStronglyMeasurable
      (fun t => lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
        (1 + 2 * lowerSc Gout c (√(3 * t / c)))) (volume.restrict (Ioc t0 t1)) := by
    have htap_c : ContinuousOn (lowerTaper phi uhat c R) (Icc t0 t1) := by
      let phiR : ℝ → ℝ := fun x => (phi c (x : ℂ)).re
      have hR_rho : R < ρ := hRR'.trans (hR'_rmax.trans_lt hρ_gt)
      have hphiR_cont : ContinuousOn phiR (Icc (-R) R) :=
        Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hR_rho))
      have hphiR_mono : StrictMonoOn phiR (Icc (-R) R) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_cont fun x hx => ?_
        have hx_in : x ∈ Icc (-R) R := interior_subset hx
        have hd := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx_in).trans_lt hR_rho)))).hasDerivAt
        have hdR : HasDerivAt phiR (deriv (phi c) (x : ℂ)).re x :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
        rw [hdR.deriv]
        linarith [(hφ_R x (abs_le.mpr hx_in)).2.2.2.1]
      have hA2_mem : ∀ y ∈ Icc (-R) R, phiR y ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun y hy =>
        abs_le.mp (by have := (hφ_R y (abs_le.mpr hy)).2.2.1; linarith [sq_nonneg (virasoroAC c)])
      have hphiR_neg : phiR (-R) < 0 := by
        have h1 := (abs_le.mp (hφ_R (-R) (by rw [abs_neg, abs_of_pos hR0])).2.1).2; dsimp [phiR]; linarith [hR.1, h2c_bd, hCφ_half]
      have hphiR_pos : 0 < phiR R := by
        have h1 := (abs_le.mp (hφ_R R (by rw [abs_of_pos hR0])).2.1).1; dsimp [phiR]; linarith [hR.1, h2c_bd, hCφ_half]
      obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ :=
        intermediate_value_Icc (by linarith : -R ≤ R) hphiR_cont ⟨hphiR_neg.le, hphiR_pos.le⟩
      exact (gw_continuousOn_lowerTaper hc0 hR0 hphiR_cont hphiR_mono hx₀_Icc hx₀_zero hA2_mem
        (fun x hx => hφ_uhat x ((abs_le.mpr hx).trans (hRR'.le.trans hR'_rmax)))).mono (Icc_subset_Icc_right ht1_le_tR)
    have hsc_c : ContinuousOn (fun t : ℝ => 1 + 2 * lowerSc Gout c (√(3 * t / c))) (Icc t0 t1) := by
      refine continuousOn_const.add (continuousOn_const.mul ?_)
      refine (hSc_cont hc2).comp (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun t ht => ?_
      have hΔ0 : t0 = xiBar * c := virasoroDeltaChart_zero
      have hxiBar : xiBar = xiStar ^ 2 / 3 := rfl
      have ht_nn : 0 ≤ t := ht0_pos.le.trans ht.1
      refine ⟨?_, ?_⟩
      · rw [Real.le_sqrt xiStar_pos.le (by positivity), le_div_iff₀ hc0]
        have := ht.1; rw [hΔ0, hxiBar] at this; linarith
      · refine Real.sqrt_le_iff.mpr ⟨by linarith [xiStar_pos, hδx_pos], ?_⟩
        calc 3 * t / c ≤ 3 * t1 / c := by gcongr; exact ht.2
          _ ≤ (xiStar + δ_x) ^ 2 := hXhi_t1
    have hdm_meas : AEStronglyMeasurable (fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g)
        (volume.restrict (Ioc t0 t1)) :=
      (((hwf.1.cont.mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_pos.le)))).mul
        (continuous_cardyV prob (c / 12)).continuousOn).div_const _).aestronglyMeasurable measurableSet_Ioc
    exact ((htap_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul hdm_meas).mul
      ((hsc_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hmono : ∫ t in Ioc t0 t1, ‖lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
        (1 + 2 * lowerSc Gout c (√(3 * t / c)))‖ ≤
      ∫ t in Ioc t0 t1, C_tr * c ^ (-2 : ℝ) * dm_abs t := by
    refine setIntegral_mono_on ?_ (hint_sub.const_mul _) measurableSet_Ioc fun t ht => ?_
    · exact Integrable.norm ((hint_sub.const_mul (C_tr * c ^ (-2 : ℝ))).mono' hmeas_lhs
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
          rw [Real.norm_eq_abs]; exact hpt t ⟨ht.1.le, ht.2⟩))
    · rw [Real.norm_eq_abs]; exact hpt t ⟨ht.1.le, ht.2⟩
  have hsub_le1 : ∫ t in Ioc t0 t1, dm_abs t ≤ 1 := by
    rw [← hM_eq1]
    exact setIntegral_mono_set hint_abs
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        dsimp [dm_abs]; exact div_nonneg (mul_nonneg (abs_nonneg _) (hV_nn (mem_Ioi.mp ht).le)) hM_pos.le)
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0_pos.le)).eventuallySubset
  calc _ ≤ ∫ t in Ioc t0 t1, C_tr * c ^ (-2 : ℝ) * dm_abs t := h1.trans hmono
    _ = C_tr * c ^ (-2 : ℝ) * ∫ t in Ioc t0 t1, dm_abs t := MeasureTheory.integral_const_mul _ _
    _ ≤ C_tr * c ^ (-2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub_le1 (by positivity)
    _ = C_tr * c ^ (-2 : ℝ) := mul_one _

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_tail_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_diag_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_diag_mass

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_pos_lobe_taper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_pos_lobe_taper

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_neg_taper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_neg_taper

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_taper_osc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_taper_osc

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_taper_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gw_mesoscopic_taper_trunc

