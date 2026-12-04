module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeGwSigned
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Dm

/-!
# General-Weight Window Pairing of the Dual Identity (`LowerCombinedDualR2GwWin`)

Source: `CFT/modular_bootstrap/paper/constant_term_universality.tex` (`ctu:five` lower half,
Step 0 and Lower transfer table rows 4–5), `constant_term_slit_strip.tex` (`cts:combined-residual`,
`cts:Kedge-signed`, `cts:D-orth`).

Proves `gw_dual_window_pairing (prob : FixedWeightProblem) (Q : LemmaQData prob)`:
for every `cl > 0` and radius `cl c^{2/3} ≤ R ≤ rbar c^{2/3}`, the dual edge kernel
`fixedWeightDualW prob c t` pairs with the window density `dm(t)` to `-X(R)` up to
`O_{prob, Q, cl}(c⁻¹ η_R + c^{-4/3})`, where
`X(R) = ∫_0^R Re lowerF(prob, gwPhi, c, g, -v) sin(4/3 v^{3/2}) dv`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

/-- **General-weight window part of the dual identity** (`cts:combined-residual`,
`cts:Kedge-signed`, `cts:D-orth`, `ctu:five` lower half):
for every `(prob : FixedWeightProblem)`, `(Q : LemmaQData prob)`, `cl > 0`, and radius
`cl c^{2/3} ≤ R ≤ rbar c^{2/3}`, the dual edge kernel `fixedWeightDualW prob c t` pairs with
the window density to `-X(R)` up to `O(c⁻¹ η_R + c^{-4/3})`. -/
theorem gw_dual_window_pairing (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w prob.hw hA
    ∃ rbar : ℝ, 0 < rbar ∧ ∀ {cl : ℝ}, 0 < cl → ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ rbar * c ^ (2 / 3 : ℝ) →
          c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c (phi c (R : ℂ)).re ∧
          |(∫ t in (virasoroDeltaChart c (phi c (R : ℂ)).re)..
                (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
              (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                fixedWeightDualW prob c t) +
            (∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) := by
  intro hA phi
  let c1 : ℝ := gwJointC1 prob Q
  let D : RoscDiscData prob := RoscDiscData.ofLemmaQ prob Q
  have hc1_pos : 0 < c1 := gwJointC1_pos prob Q
  have hc1_gw : c1 ≤ gwC1 prob.w prob.hw hA := min_le_left _ _
  have hc1_q : 10 * c1 ≤ Q.bvChoice := by
    have h1 : c1 ≤ Q.bvChoice / 10 := min_le_right _ _
    linarith only [h1]
  have hc1_disc : 10 * c1 ≤ D.b_disc := hc1_q.trans Q.bvChoice_le
  have hchart : LowerChart (jMinWA prob.w prob.hw hA) (gamma0WA prob.w prob.hw hA) c1
      phi (gwUhat prob.w prob.hw hA) :=
    lowerChart_mono_c1 hc1_pos hc1_gw (generalWeight_lowerChart_WA prob.w prob.hw hA)
  obtain ⟨cu_sign, hcu_pos, hcu_le, hsign⟩ := gw_kedge_signed prob
  obtain ⟨r_xp, B1, B2, hr_xp, hB1, hB2, hnb, hbd, hreal⟩ := gw_v1Weights_xp prob
  obtain ⟨cc_h, Cφ, hccD, hCφ, hHolo⟩ := lowerF_fixedWeight_holo_real prob D hc1_pos hc1_disc hchart
  have hchart' := hchart
  obtain ⟨cc_ch, C_ch, hCch, hch⟩ := hchart'
  let rbar : ℝ := min cu_sign (min (r_xp / 16) (2 * c1 ^ 2))
  have hrbar_pos : 0 < rbar := lt_min hcu_pos (lt_min (by positivity) (by positivity))
  refine ⟨rbar, hrbar_pos, fun {cl} hcl => ?_⟩
  obtain ⟨c_sign, C_eta, C_rem, C_ext, hcs, hCeta, hCrem, hCext, hsg⟩ := hsign hcl
  obtain ⟨cc_cov, hcov10000, hcovD, hcov⟩ := fixedWeight_window_cov prob D hc1_pos hc1_disc hchart hcl
  have hev : ∀ᶠ c : ℝ in atTop, (1 / cl ≤ c ^ (2 / 3 : ℝ)) ∧ (16 / r_xp ≤ c ^ (2 / 3 : ℝ)) ∧
      (1 / (2 * c1 ^ 2) ≤ c ^ (2 / 3 : ℝ)) ∧ (16 * (C_ch + 1) / r_xp ≤ c) := by
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h23.eventually_ge_atTop (1 / cl), h23.eventually_ge_atTop (16 / r_xp),
      h23.eventually_ge_atTop (1 / (2 * c1 ^ 2)), eventually_ge_atTop (16 * (C_ch + 1) / r_xp)]
      with c h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨c0, hc0⟩ := eventually_atTop.1 hev
  let cc : ℝ := max (max (max c_sign cc_cov) (max cc_h cc_ch)) (max c0 10000)
  let C : ℝ := C_eta * (1 + B1 + B2) + 11 * cl ^ (-(3 / 2 : ℝ)) * (1 + B1) + B1 +
    (C_rem + C_ext) * (1 + B1 + B2)
  have hC_nn : 0 ≤ C := by positivity
  have hcc10000 : 10000 ≤ cc := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨cc, C, hcc10000, hC_nn, fun {c T R g} hc hwf hR_lo hR_hi => ?_⟩
  have hc_sign : c_sign ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc_cov : cc_cov ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc_h : cc_h ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc_ch : cc_ch ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc_0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc10000 : 10000 ≤ c := hcc10000.trans hc
  have hc_D : D.c_disc ≤ c := hccD.trans hc_h
  have hc0pos : 0 < c := by linarith only [hc10000]
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0pos _
  obtain ⟨h1cl, h16, h12c, hCchc⟩ := hc0 c hc_0
  have hR1 : 1 ≤ R := by
    calc (1 : ℝ) = cl * (1 / cl) := by field_simp
      _ ≤ cl * c ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1cl hcl.le
      _ ≤ R := hR_lo
  have hR0 : 0 < R := by linarith only [hR1]
  have hR_cu : R ≤ cu_sign * c ^ (2 / 3 : ℝ) :=
    hR_hi.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hc23_pos.le)
  have hR_xp : R ≤ (r_xp / 16) * c ^ (2 / 3 : ℝ) :=
    hR_hi.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hc23_pos.le)
  have hR_2c : R ≤ 2 * c1 ^ 2 * c ^ (2 / 3 : ℝ) :=
    hR_hi.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hc23_pos.le)
  have h1_xp : 1 ≤ (r_xp / 16) * c ^ (2 / 3 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have := (div_le_iff₀ hr_xp).1 h16
    linarith only [this]
  have h1_c1 : 1 ≤ 2 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * c1 ^ 2)).1 h12c
    linarith only [this]
  have hR1_max : R + 1 ≤ lowerRmax c1 c := by
    unfold lowerRmax; nlinarith only [hR_2c, h1_c1]
  have hR_max : R ≤ lowerRmax c1 c := by linarith only [hR1_max]
  have hR_A2 : R ≤ virasoroAC c ^ 2 := by
    have hbv : 10 * c1 ≤ virasoroBV := hc1_disc.trans D.hb_le
    have h4 : 4 * c1 ^ 2 ≤ 2 * virasoroBV ^ 2 := by
      have hsq : (10 * c1) ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ (by positivity) hbv 2
      nlinarith only [hsq]
    rw [virasoroAC_sq c hc0pos.le]
    unfold lowerRmax at hR_max
    nlinarith only [hR_max, h4, hc23_pos]
  -- Holomorphy facts for `F = lowerF prob phi c g` from `hHolo` at `R_top := max R R_min`
  let R_top := max R (lowerRmin c1 c)
  have hR_top_range : LowerRadiusRange c1 c R_top := by
    refine ⟨le_max_right _ _, max_le hR_max ?_⟩
    unfold lowerRmin lowerRmax
    nlinarith only [hc23_pos, sq_nonneg c1]
  have hR_le_top : R ≤ R_top := le_max_left _ _
  obtain ⟨⟨R', hR_top_lt, hf_diff, _, hf_real, _, hφ_top⟩, hL1⟩ := hHolo hc_h hwf hR_top_range
  have hRR' : R < R' := hR_le_top.trans_lt hR_top_lt
  obtain ⟨⟨ρch, hρch, hφ_diff⟩, hφ_im, hφ_close, _, _⟩ := hch c hc_ch
  set F : ℂ → ℂ := lowerF prob phi c g with hF_def
  let ρ : ℝ := min R' (R + 1)
  have hRρ : R < ρ := lt_min hRR' (by linarith)
  have hρ_le : ρ ≤ R + 1 := min_le_right _ _
  have hF_diff : DifferentiableOn ℂ F (ball 0 ρ) := hf_diff.mono (ball_subset_ball (min_le_left _ _))
  have hF_real : ∀ x : ℝ, |x| ≤ R → (F (x : ℂ)).im = 0 := fun x hx => hf_real x (hx.trans hR_le_top)
  have hMF : ∫ x in (-R)..R, ‖F (x : ℂ)‖ ≤ 1 := by
    refine le_trans ?_ hL1
    refine intervalIntegral.integral_mono_interval (by linarith [hR_le_top, hR0]) (by linarith) hR_le_top
      (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_
    exact (ContinuousOn.intervalIntegrable_of_Icc (by linarith [hR_le_top, hR0])
      (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.mpr hx).trans_lt hR_top_lt)).norm)
  -- Small-argument control of `lowerPhiInv phi`
  obtain ⟨hcb1, hcb2⟩ := hcbig_aux hr_xp hCch hCchc
  have hVn1 : ∀ z : ℂ, ‖z‖ ≤ R + 1 → ‖lowerPhiInv phi c z‖ < r_xp := fun z hz =>
    lowerPhiInv_norm_lt_of_bound hc0pos hr_xp hcb2
      (by nlinarith only [hR_xp, h1_xp]) hz (hφ_close z (hz.trans hR1_max)).1
  have hVn2 : ∀ z : ℂ, ‖z‖ ≤ R → ‖lowerPhiInv phi c z‖ < r_xp / 2 := fun z hz =>
    lowerPhiInv_norm_lt_of_bound hc0pos (half_pos hr_xp) (by rwa [show r_xp / 2 / 2 = r_xp / 4 by ring])
      (by nlinarith only [hR_xp]) hz (hφ_close z (hz.trans hR_max)).1
  let b1 : ℂ → ℂ := fun z => gwB1C prob (virXPrime (lowerPhiInv phi c z))
  let b2 : ℂ → ℂ := fun z => gwB2C prob (virXPrime (lowerPhiInv phi c z))
  let xR : ℝ → ℝ := fun x => √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)
  have hlt_ρch : ∀ z : ℂ, ‖z‖ < ρ → ‖z‖ < ρch := fun z hz =>
    hz.trans_le ((hρ_le.trans hR1_max).trans hρch.le)
  have hInv_dAt : ∀ z : ℂ, ‖z‖ < ρ → DifferentiableAt ℂ (lowerPhiInv phi c) z := fun z hz => by
    show DifferentiableAt ℂ (fun z => (((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
      phi c z) z
    exact (differentiableAt_const _).mul
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt_ρch z hz))))
  have hb_diff : DifferentiableOn ℂ b1 (ball 0 ρ) ∧ DifferentiableOn ℂ b2 (ball 0 ρ) := by
    constructor <;> intro z hz <;> {
      have hz' : ‖z‖ < ρ := mem_ball_zero_iff.1 hz
      have hw : lowerPhiInv phi c z ∈ ball (0 : ℂ) r_xp := mem_ball_zero_iff.2 (hVn1 z (hz'.le.trans hρ_le))
      first
        | exact (((hnb _ hw).1).comp z (hInv_dAt z hz')).differentiableWithinAt
        | exact (((hnb _ hw).2.1).comp z (hInv_dAt z hz')).differentiableWithinAt }
  have hb1_bd : ∀ z ∈ closedBall (0 : ℂ) R, ‖b1 z‖ ≤ B1 := fun z hz =>
    (hbd (lowerPhiInv phi c z) (mem_closedBall_zero_iff.2 (hVn2 z (mem_closedBall_zero_iff.1 hz)).le)).1
  have hb2_bd : ∀ z ∈ closedBall (0 : ℂ) R, ‖b2 z‖ ≤ B2 := fun z hz =>
    (hbd (lowerPhiInv phi c z) (mem_closedBall_zero_iff.2 (hVn2 z (mem_closedBall_zero_iff.1 hz)).le)).2
  have hwin : ∀ x : ℝ, |x| ≤ R → (b1 (x : ℂ)).im = 0 ∧ (b2 (x : ℂ)).im = 0 ∧
      (b1 (x : ℂ)).re = gwOmega prob (xR x) ∧
      (b2 (x : ℂ)).re = -(3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)) / (16 * π * xR x) ∧
      xiStar / 2 ≤ xR x := by
    intro x hx
    have hxn : ‖(x : ℂ)‖ ≤ R := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hnorm : ‖lowerPhiInv phi c (x : ℂ)‖ < r_xp := (hVn2 _ hxn).trans (by linarith)
    have him_phi : (phi c (x : ℂ)).im = 0 := hφ_im x (hx.trans hR_max)
    have him_inv : (lowerPhiInv phi c (x : ℂ)).im = 0 := by
      unfold lowerPhiInv; rw [Complex.im_ofReal_mul, him_phi, mul_zero]
    obtain ⟨-, hx_eq, hb1i, hb2i, hb1r, hb2r⟩ := hreal (c := c) (x := x) (by linarith) hnorm him_inv him_phi
    have hw : lowerPhiInv phi c (x : ℂ) ∈ ball (0 : ℂ) r_xp := mem_ball_zero_iff.2 hnorm
    have hge := (hnb _ hw).2.2.1
    refine ⟨hb1i, hb2i, hb1r, hb2r, ?_⟩
    show xiStar / 2 ≤ √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)
    rw [← hx_eq]; exact hge
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0pos.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hAD_le : chartACAt D.b_disc c ^ 2 ≤ virasoroAC c ^ 2 := D.AC_sq_le_virasoro c hc0pos.le
  have hAD_pos : 0 < chartACAt D.b_disc c ^ 2 := by
    rw [D.AC_sq c hc0pos.le]; have := D.hb_pos; positivity
  have hΔ_cont : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
    fun u hu => (virasoroDeltaChart_hasDerivAt hc0pos (abs_le.2 hu)).continuousAt.continuousWithinAt
  have hφR_cont : ContinuousOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact ((abs_le.2 hx).trans hR_max).trans_lt hρch)
  have hφR_A2 : ∀ x ∈ Icc (-R) R, (phi c (x : ℂ)).re ∈
      Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun x hx => by
    have h1 := (hφ_top x ((abs_le.2 hx).trans hR_le_top)).2.1
    exact abs_le.1 (by linarith only [h1, hAD_pos, hAD_le])
  have hxR_cont : ContinuousOn xR (Icc (-R) R) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    exact (continuousOn_const.mul (hΔ_cont.comp hφR_cont hφR_A2)).div_const c
  have hxR_ge : ∀ x ∈ Icc (-R) R, xiStar / 2 ≤ xR x := fun x hx => (hwin x (abs_le.2 hx)).2.2.2.2
  have hKt_cont : ContinuousOn (fun x => gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) (Icc (-R) R) :=
    (continuousOn_gwKedgeEps prob (c := c) hε).comp hxR_cont fun x hx => hxR_ge x hx
  have hKt1_cont : ContinuousOn (fun x => gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) (Icc (-R) R) :=
    (continuousOn_gwKedge1Eps prob (c := c) hε).comp hxR_cont fun x hx => hxR_ge x hx
  have hthalf : c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c (phi c (R : ℂ)).re := by
    have h := hxR_ge R ⟨by linarith, le_rfl⟩
    have h2 : (xiStar / 2) ^ 2 ≤ 3 * virasoroDeltaChart c (phi c (R : ℂ)).re / c :=
      (Real.le_sqrt' (by have := xiStar_pos; positivity)).1 h
    rw [le_div_iff₀ hc0pos] at h2
    linarith only [h2]
  -- Signed CFU pairings (`cts:Kedge-signed`)
  have hk0 := (hsg (c := c) (R := R) (ρ := ρ) (Bn := 1) (MF := 1) (F := F) (b := fun _ => (1 : ℂ))
    hc_sign hR1 hRρ hR_lo hR_cu zero_le_one hF_diff (differentiableOn_const _) hF_real
    (fun x _ => by simp) (fun z _ => by simp) hMF).1
  have hk1 := (hsg (c := c) (R := R) (ρ := ρ) (Bn := B1) (MF := 1) (F := F) (b := b1)
    hc_sign hR1 hRρ hR_lo hR_cu hB1 hF_diff hb_diff.1 hF_real
    (fun x hx => (hwin x hx).1) hb1_bd hMF).1
  have hk2 := (hsg (c := c) (R := R) (ρ := ρ) (Bn := B2) (MF := 1) (F := F) (b := b2)
    hc_sign hR1 hRρ hR_lo hR_cu hB2 hF_diff hb_diff.2 hF_real
    (fun x hx => (hwin x hx).2.1) hb2_bd hMF).2
  beta_reduce at hk0 hk1 hk2
  simp only [Complex.one_re, mul_one] at hk0
  set H : ℝ := ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) with hH
  have hH_nn : 0 ≤ H :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      div_nonneg (mul_nonneg hR0.le (norm_nonneg _)) (airyEnv_pos _).le
  have hH_le : H ≤ lowerEta prob phi c g R :=
    etaF_le_lowerEta_gen prob D hc_D hwf hR0 hRρ hR_A2 hF_diff
  -- Continuity and window decomposition
  have hre_cont : ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ρ) →
      ContinuousOn (fun x : ℝ => (G (x : ℂ)).re) (Icc (-R) R) := fun G hG =>
    Complex.continuous_re.comp_continuousOn (hG.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 hx).trans_lt hRρ)
  have hFre_cont := hre_cont F hF_diff
  have hb1re_cont := hre_cont b1 hb_diff.1
  have hb2re_cont := hre_cont b2 hb_diff.2
  have hfsK_c : Continuous fsK := continuous_iff_continuousAt.2 fun x => (hasDerivAt_fsK x).continuousAt
  have hWt_cont : ContinuousOn (fixedWeightDualW prob c)
      (Icc (virasoroDeltaChart c (phi c (R : ℂ)).re)
        (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re)) :=
    (continuousOn_fixedWeightDualW prob hc0pos hε).mono fun t ht => hthalf.trans ht.1
  have hcov' := hcov (c := c) (T := T) (R := R) (g := g) (W_t := fixedWeightDualW prob c) hc_cov hwf hR_lo
    hR_max hWt_cont
  have hform : ∀ x ∈ Icc (-R) R, (F (x : ℂ)).re * fixedWeightDualW prob c (virasoroDeltaChart c (phi c (x : ℂ)).re) =
      (F (x : ℂ)).re * gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) -
        c⁻¹ * ((F (x : ℂ)).re * (b1 (x : ℂ)).re * gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) +
        (F (x : ℂ)).re * (b2 (x : ℂ)).re * (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) := by
    intro x hx
    obtain ⟨-, -, hb1r, hb2r, hge⟩ := hwin x (abs_le.2 hx)
    have hxpos : 0 < xR x := lt_of_lt_of_le (by have := xiStar_pos; positivity) hge
    show (F (x : ℂ)).re * ((1 - gwOmega prob (xR x) / c) *
        gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) -
      (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * xR x * c)) *
        gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) = _
    rw [hb1r, hb2r]
    field_simp; ring
  have hII : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-R) R) → IntervalIntegrable f volume (-R) R :=
    fun hf => hf.intervalIntegrable_of_Icc (by linarith only [hR0])
  have hfsK_co : ContinuousOn fsK (Icc (-R) R) := hfsK_c.continuousOn
  have hi0 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re *
      gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) volume (-R) R := hII (hFre_cont.mul hKt_cont)
  have hi1 : IntervalIntegrable (fun x : ℝ => c⁻¹ * ((F (x : ℂ)).re * (b1 (x : ℂ)).re *
      gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x))) volume (-R) R :=
    hII ((continuousOn_const (c := c⁻¹)).mul ((hFre_cont.mul hb1re_cont).mul hKt_cont))
  have hi2 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b2 (x : ℂ)).re *
      (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x))) volume (-R) R :=
    hII ((hFre_cont.mul hb2re_cont).mul ((continuousOn_const (c := c⁻¹)).mul hKt1_cont))
  have hI_main : (∫ x in (-R)..R, (F (x : ℂ)).re *
        fixedWeightDualW prob c (virasoroDeltaChart c (phi c (x : ℂ)).re)) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) -
        c⁻¹ * (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
          gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * (b2 (x : ℂ)).re *
          (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) := by
    rw [intervalIntegral.integral_congr (fun x hx => hform x
      (by rwa [uIcc_of_le (by linarith only [hR0])] at hx))]
    rw [intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const_mul]
  have hj1 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re *
      (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) volume (-R) R :=
    hII (hFre_cont.mul (hKt_cont.sub hfsK_co))
  have hj2 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * fsK x) volume (-R) R :=
    hII (hFre_cont.mul hfsK_co)
  have hA0 : (∫ x in (-R)..R, (F (x : ℂ)).re * gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * fsK x := by
    rw [← intervalIntegral.integral_add hj1 hj2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hj3 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b1 (x : ℂ)).re *
      (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) volume (-R) R :=
    hII ((hFre_cont.mul hb1re_cont).mul (hKt_cont.sub hfsK_co))
  have hj4 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b1 (x : ℂ)).re * fsK x) volume (-R) R :=
    hII ((hFre_cont.mul hb1re_cont).mul hfsK_co)
  have hA1 : (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
        gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
        (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re * fsK x := by
    rw [← intervalIntegral.integral_add hj3 hj4]
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- `fs`-pairings
  obtain ⟨hp0a, hp0b, -⟩ := fs_pairing hR1 hRρ hF_diff hF_real
  have hG_diff : DifferentiableOn ℂ (fun z => F z * b1 z) (ball 0 ρ) := hF_diff.mul hb_diff.1
  have hG_real : ∀ x : ℝ, |x| ≤ R → ((fun z => F z * b1 z) (x : ℂ)).im = 0 := by
    intro x hx
    simp only [Complex.mul_im, hF_real x hx, (hwin x hx).1]; ring
  obtain ⟨hp1a, hp1b, hp1c⟩ := fs_pairing hR1 hRρ hG_diff hG_real
  have hGre : ∀ x : ℝ, |x| ≤ R → ((fun z => F z * b1 z) (x : ℂ)).re = (F (x : ℂ)).re * (b1 (x : ℂ)).re := by
    intro x hx
    simp only [Complex.mul_re, hF_real x hx, (hwin x hx).1]; ring
  have hS1 : (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re * fsK x) =
      ∫ x in (-R)..R, ((fun z => F z * b1 z) (x : ℂ)).re * fsK x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by linarith only [hR0])] at hx
      simp only []; rw [hGre x (abs_le.2 hx)]
  have hF_sph : ContinuousOn F (sphere 0 R) := hF_diff.continuousOn.mono fun z hz =>
    mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRρ])
  have hG_sph : ContinuousOn (fun z => F z * b1 z) (sphere 0 R) := hG_diff.continuousOn.mono fun z hz =>
    mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRρ])
  have hH1 : (∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ) * b1 (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) ≤ B1 * H :=
    half_eta_mono (F := F) (G := fun z => F z * b1 z) hR0 hB1 hF_sph hG_sph fun z hz => by
      simp only [norm_mul]
      calc ‖F z‖ * ‖b1 z‖ ≤ ‖F z‖ * B1 :=
            mul_le_mul_of_nonneg_left (hb1_bd z (mem_closedBall_zero_iff.2 hz.le)) (norm_nonneg _)
        _ = B1 * ‖F z‖ := by ring
  -- Numeric bounds and arithmetic assembly
  have hc1 : (1 : ℝ) ≤ c := by linarith only [hc10000]
  have hu0 : 0 < c⁻¹ := inv_pos.2 hc0pos
  have hu1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hP_nn : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0pos.le _
  have hP53 : c ^ (-(5 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hP32 : c ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hP52 : c ^ (-(5 / 2 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hRk : R ^ (-(3 / 2 : ℝ)) ≤ cl ^ (-(3 / 2 : ℝ)) * c⁻¹ := by
    have h1 : R ^ (-(3 / 2 : ℝ)) ≤ (cl * c ^ (2 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo (by norm_num)
    have h2 : (cl * c ^ (2 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) = cl ^ (-(3 / 2 : ℝ)) * c⁻¹ := by
      rw [Real.mul_rpow hcl.le hc23_pos.le, ← Real.rpow_mul hc0pos.le]; norm_num
      left; exact Real.rpow_neg_one c
    rw [h2] at h1; exact h1
  have hJ0 : |∫ x in (-R)..R, (F (x : ℂ)).re *
      (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)| ≤
      C_eta * c⁻¹ * H + (C_rem + C_ext) * c ^ (-(4 / 3 : ℝ)) := by
    refine hk0.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hP53 hCrem, mul_le_mul_of_nonneg_left hP32 hCext]
  have hJ1 : |∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
      (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)| ≤
      B1 * (C_eta * c⁻¹ * H + (C_rem + C_ext) * c ^ (-(4 / 3 : ℝ))) := by
    refine hk1.trans (mul_le_mul_of_nonneg_left ?_ hB1)
    nlinarith only [mul_le_mul_of_nonneg_left hP53 hCrem, mul_le_mul_of_nonneg_left hP32 hCext]
  have hJ2 : |∫ x in (-R)..R, (F (x : ℂ)).re * (b2 (x : ℂ)).re *
      (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x))| ≤
      B2 * (C_eta * c⁻¹ * H + (C_rem + C_ext) * c ^ (-(4 / 3 : ℝ))) := by
    refine hk2.trans (mul_le_mul_of_nonneg_left ?_ hB2)
    nlinarith only [mul_le_mul_of_nonneg_left hP53 hCrem, mul_le_mul_of_nonneg_left hP52 hCext]
  have hcD : |∫ x in (-R)..R, (F (x : ℂ)).re * (calD_up (x : ℂ)).im| ≤
      11 * cl ^ (-(3 / 2 : ℝ)) * c⁻¹ * H := by
    refine hp0b.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRk (by norm_num : (0 : ℝ) ≤ 11)) hH_nn
    nlinarith only [this]
  have hcD1 : |∫ x in (-R)..R, ((fun z => F z * b1 z) (x : ℂ)).re * (calD_up (x : ℂ)).im| ≤
      11 * cl ^ (-(3 / 2 : ℝ)) * c⁻¹ * (B1 * H) := by
    refine hp1b.trans ?_
    have hR32_nn : 0 ≤ 11 * R ^ (-(3 / 2 : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hH1 hR32_nn
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRk (by norm_num : (0 : ℝ) ≤ 11))
      (mul_nonneg hB1 hH_nn)
    nlinarith only [h1, h2]
  have hX1 : |∫ v in (0 : ℝ)..R, ((fun z => F z * b1 z) ((-v : ℝ) : ℂ)).re *
      Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤ B1 * H := hp1c.trans hH1
  have heq : (∫ t in (virasoroDeltaChart c (phi c (R : ℂ)).re)..
        (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
          fixedWeightDualW prob c t) +
      (∫ v in (0 : ℝ)..R, (F ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
        (∫ x in (-R)..R, (F (x : ℂ)).re * (calD_up (x : ℂ)).im) -
        c⁻¹ * ((∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
            (gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
          (∫ x in (-R)..R, ((fun z => F z * b1 z) (x : ℂ)).re * (calD_up (x : ℂ)).im) -
          (∫ v in (0 : ℝ)..R, ((fun z => F z * b1 z) ((-v : ℝ) : ℂ)).re *
            Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * (b2 (x : ℂ)).re *
          (c⁻¹ * gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (xR x)) := by
    rw [hcov', hI_main, hA0, hA1, hp0a, hS1, hp1a]
    ring
  refine ⟨hthalf, ?_⟩
  rw [heq]
  exact dual_window_arith hu0 hu1 hP_nn hH_nn hH_le hCeta (add_nonneg hCrem hCext) hB1 hB2
    (by positivity) hJ0 hJ1 hJ2 hcD hcD1 hX1

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_dual_window_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gw_dual_window_pairing
