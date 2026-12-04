module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Aux
public import FormalResearch.ModularBootstrap.FiveTerm.LowerRoscMass

/-!
# Window pairing of the dual identity (`LowerCombinedDualR2Win`)

* `virasoro_window_cov`: the change of variables `t = Δ_c(φ_c(x))` on the whole transferred window
  `x ∈ [-R, R]` for every `cl c^{2/3} ≤ R ≤ R_max` (no `R ≥ c_1² c^{2/3}` needed);
* `virasoro_dual_window_pairing`: the window part of the dual identity pairs to `-X(R)` up to
  `O(c⁻¹ η_R + c^{-4/3})`.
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
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

/-- General fixed-weight change of variables `t = Δ_c(φ_c(x))` on the window `x ∈ [-R, R]`,
for `cl c^{2/3} ≤ R ≤ R_max` (`cts:combined-residual`, `ctu:five` lower half). -/
theorem fixedWeight_window_cov (prob : FixedWeightProblem) (D : RoscDiscData prob)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hc1_pos : 0 < c1) (hc1_disc : 10 * c1 ≤ D.b_disc)
    (hchart : LowerChart c0 γ0 c1 phi uhat)
    {cl : ℝ} (hcl : 0 < cl) :
    ∃ cc : ℝ, 10000 ≤ cc ∧ D.c_disc ≤ cc ∧
      ∀ {c T R : ℝ} {g W_t : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ lowerRmax c1 c →
        ContinuousOn W_t (Icc (virasoroDeltaChart c (phi c (R : ℂ)).re)
          (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re)) →
        ∫ t in (virasoroDeltaChart c (phi c (R : ℂ)).re)..
            (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t =
          ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re *
            W_t (virasoroDeltaChart c (phi c (x : ℂ)).re) := by
  obtain ⟨cc_h, Cφ, hcc_D, hCφ, hHolo⟩ := lowerF_fixedWeight_holo_real prob D hc1_pos hc1_disc hchart
  obtain ⟨cc_ch, C_ch, _, hch⟩ := hchart
  let cc : ℝ := max (max cc_h cc_ch) (max ((1 / cl) ^ (3 / 2 : ℝ) + 1) 10000)
  have hcc10000 : 10000 ≤ cc := (le_max_right _ _).trans (le_max_right _ _)
  have hccD : D.c_disc ≤ cc := hcc_D.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨cc, hcc10000, hccD, fun {c T R g W_t} hc hwf hR_lo hR_hi hWt => ?_⟩
  have hc_h : cc_h ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_ch : cc_ch ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_D : D.c_disc ≤ c := hccD.trans hc
  have hc_R : (1 / cl) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc10000 : 10000 ≤ c := hcc10000.trans hc
  have hc0 : 0 < c := by linarith only [hc10000]
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hR1 : 1 ≤ R := by
    have hp := Real.rpow_le_rpow (by positivity) (by linarith only [hc_R] : (1 / cl) ^ (3 / 2 : ℝ) ≤ c)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    calc (1 : ℝ) = cl * cl⁻¹ := by field_simp
      _ ≤ cl * c ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hp hcl.le
      _ ≤ R := hR_lo
  have hR0 : 0 < R := by linarith only [hR1]
  let R_top := max R (lowerRmin c1 c)
  have hR_top_range : LowerRadiusRange c1 c R_top := by
    refine ⟨le_max_right _ _, max_le hR_hi ?_⟩
    unfold lowerRmin lowerRmax
    nlinarith only [hc23_pos, sq_nonneg c1]
  have hR_le_top : R ≤ R_top := le_max_left _ _
  obtain ⟨⟨R', hR_top_lt, hf_diff, _, hf_real, _, hφ_top⟩, _⟩ := hHolo hc_h hwf hR_top_range
  obtain ⟨hφ_diff_ball, hφ_im, _, _, _⟩ := hch c hc_ch
  obtain ⟨ρ, hρ_gt, hφ_d⟩ := hφ_diff_ball
  have hphiR_diff : ∀ x ∈ Icc (-R) R,
      HasDerivAt (fun x : ℝ => (phi c (x : ℂ)).re) (deriv (phi c) (x : ℂ)).re x := fun x hx => by
    have hx_rm : |x| ≤ lowerRmax c1 c := (abs_le.mpr hx).trans hR_hi
    have hd := (hφ_d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx_rm.trans_lt hρ_gt)))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  have hphiR_cont : ContinuousOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R) := fun x hx =>
    (hphiR_diff x hx).continuousAt.continuousWithinAt
  have hphiR_deriv_cont : ContinuousOn (fun x : ℝ => (deriv (phi c) (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn
      (((hφ_d.analyticOnNhd isOpen_ball).deriv).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun x hx => mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact ((abs_le.mpr hx).trans hR_hi).trans_lt hρ_gt))
  have hphiR_strictMono : StrictMonoOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-R) R) hphiR_cont fun x hx => ?_
    have hx_in : x ∈ Icc (-R) R := interior_subset hx
    rw [(hphiR_diff x hx_in).deriv]
    have hge := (hφ_top x ((abs_le.mpr hx_in).trans hR_le_top)).2.2.1
    linarith only [hge]
  have hAD_le : chartACAt D.b_disc c ^ 2 ≤ virasoroAC c ^ 2 := D.AC_sq_le_virasoro c hc0.le
  have hAD_pos : 0 < chartACAt D.b_disc c ^ 2 := by
    rw [D.AC_sq c hc0.le]; have := D.hb_pos; positivity
  have hphiR_A2 : ∀ x ∈ Icc (-R) R, |(phi c (x : ℂ)).re| ≤ virasoroAC c ^ 2 := fun x hx => by
    have h1 := (hφ_top x ((abs_le.mpr hx).trans hR_le_top)).2.1
    linarith only [h1, hAD_pos, hAD_le]
  have h_re_f_eq : ∀ x ∈ Icc (-R) R,
      (lowerF prob phi c g (x : ℂ)).re =
        (psiTilde prob c g (((phi c (x : ℂ)).re : ℝ) : ℂ)).re *
          (deriv (phi c) (x : ℂ)).re := by
    intro x hx
    have hx_rm : |x| ≤ lowerRmax c1 c := (abs_le.mpr hx).trans hR_hi
    have himφ : (phi c (x : ℂ)).im = 0 := hφ_im x hx_rm
    have hφ_eq : phi c (x : ℂ) = (((phi c (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl himφ
    have hψ_im : (psiTilde prob c g (((phi c (x : ℂ)).re : ℝ) : ℂ)).im = 0 :=
      psiTilde_im_ofReal prob hc0 hwf.1 (hphiR_A2 x hx)
    have hF : lowerF prob phi c g (x : ℂ) =
        psiTilde prob c g (((phi c (x : ℂ)).re : ℝ) : ℂ) * deriv (phi c) (x : ℂ) := by
      unfold lowerF
      exact congrArg (fun z => psiTilde prob c g z * deriv (phi c) (x : ℂ)) hφ_eq
    rw [hF, Complex.mul_re, hψ_im, zero_mul, sub_zero]
  have hψ_re_cont_A2 : ContinuousOn (fun ut : ℝ => (psiTilde prob c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
    Complex.continuous_re.comp_continuousOn
      ((D.analytic hc_D hwf.1).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun ut hut =>
          virasoro_closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hut)))
  exact fixedWeight_window_dm_to_F prob hc0 hR0 hwf.1 hψ_re_cont_A2 hphiR_diff hphiR_deriv_cont
    hphiR_strictMono hphiR_A2 h_re_f_eq hWt

/-- Change of variables `t = Δ_c(φ_c(x))` on the window `x ∈ [-R, R]`, for `cl c^{2/3} ≤ R ≤ R_max`. -/
theorem virasoro_window_cov {cl : ℝ} (hcl : 0 < cl) :
    ∃ cc : ℝ, 10000 ≤ cc ∧ virasoroCQEnv ≤ cc ∧
      ∀ {c T R : ℝ} {g W_t : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ lowerRmax virasoroC1 c →
        ContinuousOn W_t (Icc (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)
          (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re)) →
        ∫ t in (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)..
            (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
            (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) * W_t t =
          ∫ x in (-R)..R, (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).re *
            W_t (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re) := by
  obtain ⟨cc, hcc10000, hccD, hcov⟩ :=
    fixedWeight_window_cov virasoroProblem virasoroRoscDiscData
      virasoroC1_pos (virasoroC1_small.trans virasoroBVChoice_le) virasoroChart_holds hcl
  exact ⟨cc, hcc10000, (le_max_left virasoroCQEnv 10000).trans hccD, hcov⟩

/-- `∫_{-R}^R Re F(x) Im airyUpE(x) dx = -∫_0^R Re F(-v) sin(4/3 v^{3/2}) dv`. -/
lemma airyUpE_pairing_eq {F : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R)
    (hF_c : ContinuousOn (fun x : ℝ => (F (x : ℂ)).re) (Icc (-R) R)) :
    ∫ x in (-R)..R, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im =
      -(∫ v in (0 : ℝ)..R, (F ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
  have hE_c : ContinuousOn (fun x : ℝ => (airyUpE (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn
      fun _ _ => by simp)
  have hi_tot : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (airyUpE (x : ℂ)).im) volume (-R) R :=
    (hF_c.mul hE_c).intervalIntegrable_of_Icc (by linarith only [hR0])
  have h0_mem : (0 : ℝ) ∈ uIcc (-R) R := by
    rw [uIcc_of_le (by linarith only [hR0])]; exact ⟨by linarith only [hR0], hR0.le⟩
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hi_tot.mono_set (uIcc_subset_uIcc_left h0_mem)) (hi_tot.mono_set (uIcc_subset_uIcc_right h0_mem))
  have h_right : ∫ x in (0 : ℝ)..R, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im = 0 := by
    have h0 : EqOn (fun x : ℝ => (F (x : ℂ)).re * (airyUpE (x : ℂ)).im) (fun _ => 0) (uIcc 0 R) := by
      intro x hx
      rw [uIcc_of_le hR0.le] at hx
      dsimp only
      simp only [airyUpE_im_real, not_lt.mpr hx.1, ↓reduceIte, mul_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have h_left : ∫ x in (-R)..0, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im =
      -(∫ v in (0 : ℝ)..R, (F ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x : ℝ => (F (x : ℂ)).re * (airyUpE (x : ℂ)).im)
    simp only [neg_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hR0.le] at hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · have h0im : (airyUpE (0 : ℂ)).im = 0 := by
        rw [← Complex.ofReal_zero, airyUpE_im_real]
        simp only [lt_irrefl, ↓reduceIte]
      rw [neg_zero, Complex.ofReal_zero, h0im, mul_zero,
        show (0 : ℝ) ^ (3 / 2 : ℝ) = 0 by norm_num, mul_zero, Real.sin_zero, mul_zero, neg_zero]
    · simp only [airyUpE_im_real, neg_lt_zero.mpr hv_pos, ↓reduceIte, neg_neg]; ring
  rw [← hsp, h_right, add_zero, h_left]

private lemma etaF_le_lowerEta_of_cont {prob : FixedWeightProblem} {phi : ℝ → ℂ → ℂ}
    {c R ρ : ℝ} {g : ℝ → ℝ} (hR0 : 0 < R) (hRρ : R < ρ)
    (hψ_cont : ContinuousOn (psiTilde prob c g) (sphere 0 R))
    (hF_diff : DifferentiableOn ℂ (lowerF prob phi c g) (ball 0 ρ)) :
    ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ /
        airyEnv (circleMap 0 R θ) ≤ lowerEta prob phi c g R := by
  have hF_sph : ContinuousOn (lowerF prob phi c g) (sphere 0 R) :=
    hF_diff.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRρ])
  have heta_half := ctEta_ge_half hR0 hψ_cont hF_sph
  have heq_pi : (∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) =
      ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ *
        ‖airyUpE (circleMap 0 R θ)‖ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have huim : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [div_eq_mul_inv, ← norm_airyUpE huim]
  rw [heq_pi]
  exact heta_half

/-- General fixed-weight half-circle `F`-integral bound by `lowerEta`. -/
lemma etaF_le_lowerEta_gen (prob : FixedWeightProblem) (D : RoscDiscData prob)
    {phi : ℝ → ℂ → ℂ} {c T R ρ : ℝ} {g : ℝ → ℝ} (hc_D : D.c_disc ≤ c)
    (hwf : prob.IsWeaklyFeasible (c / 12) T g) (hR0 : 0 < R) (hRρ : R < ρ)
    (hR_A2 : R ≤ virasoroAC c ^ 2)
    (hF_diff : DifferentiableOn ℂ (lowerF prob phi c g) (ball 0 ρ)) :
    ∫ θ in (0 : ℝ)..π, R * ‖lowerF prob phi c g (circleMap 0 R θ)‖ /
        airyEnv (circleMap 0 R θ) ≤ lowerEta prob phi c g R := by
  have hc0 : 0 < c := by have := D.hc_10000; linarith only [this, hc_D]
  have hψ_cont : ContinuousOn (psiTilde prob c g) (sphere 0 R) :=
    (D.analytic hc_D hwf.1).continuousOn.mono fun z hz =>
      virasoro_closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr (by
        rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans hR_A2))
  exact etaF_le_lowerEta_of_cont hR0 hRρ hψ_cont hF_diff

/-- The half-circle `F`-integral against `1 / e` is bounded by `lowerEta`. -/
lemma etaF_le_lowerEta {c T R ρ : ℝ} {g : ℝ → ℝ} (hc_1000 : 1000 ≤ c)
    (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g) (hR0 : 0 < R) (hRρ : R < ρ)
    (hR_A2 : R ≤ virasoroAC c ^ 2)
    (hF_diff : DifferentiableOn ℂ (lowerF virasoroProblem virasoroPhi c g) (ball 0 ρ)) :
    ∫ θ in (0 : ℝ)..π, R * ‖lowerF virasoroProblem virasoroPhi c g (circleMap 0 R θ)‖ /
        airyEnv (circleMap 0 R θ) ≤ lowerEta virasoroProblem virasoroPhi c g R := by
  have hc0 : 0 < c := by linarith only [hc_1000]
  have hψ_cont : ContinuousOn (psiTilde virasoroProblem c g) (sphere 0 R) := by
    have heq : psiTilde virasoroProblem c g = virasoroPsiTilde c g :=
      funext (psiTilde_virasoroProblem hc0.le g)
    rw [heq]
    refine (virasoroPsiTilde_analyticOnNhd hc_1000 hwf.1).continuousOn.mono fun z hz => ?_
    refine virasoro_closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr ?_)
    rw [mem_sphere_zero_iff_norm] at hz
    exact hz.le.trans hR_A2
  exact etaF_le_lowerEta_of_cont hR0 hRρ hψ_cont hF_diff

lemma half_eta_eq {G : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) :
    (∫ θ in (0 : ℝ)..π, R * ‖G (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) =
      ∫ θ in (0 : ℝ)..π, R * ‖G (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ := by
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have huim : 0 ≤ (circleMap 0 R θ).im := by
    rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  rw [div_eq_mul_inv, ← norm_airyUpE huim]

lemma half_eta_cont {G : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) (hG : ContinuousOn G (sphere 0 R)) :
    ContinuousOn (fun θ : ℝ => R * ‖G (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖) (Icc 0 π) := by
  have hcm : ContinuousOn (fun θ : ℝ => circleMap 0 R θ) (Icc 0 π) :=
    (continuous_circleMap 0 R).continuousOn
  have hsph : ∀ θ : ℝ, circleMap 0 R θ ∈ sphere (0 : ℂ) R := fun θ =>
    circleMap_mem_sphere 0 hR0.le θ
  refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
  · exact (hG.comp hcm fun θ _ => hsph θ).norm
  · refine (continuousOn_airyUpE.comp hcm fun θ hθ => ?_).norm
    show 0 ≤ (circleMap 0 R θ).im
    rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)


lemma half_eta_mono {F G : ℂ → ℂ} {R B : ℝ} (hR0 : 0 < R) (_hB : 0 ≤ B)
    (hF : ContinuousOn F (sphere 0 R)) (hG : ContinuousOn G (sphere 0 R))
    (hle : ∀ z : ℂ, ‖z‖ = R → ‖G z‖ ≤ B * ‖F z‖) :
    (∫ θ in (0 : ℝ)..π, R * ‖G (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) ≤
      B * ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
  rw [half_eta_eq hR0, half_eta_eq hR0, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((half_eta_cont hR0 hG).intervalIntegrable_of_Icc Real.pi_pos.le)
    (((half_eta_cont hR0 hF).const_mul B).intervalIntegrable_of_Icc Real.pi_pos.le) fun θ hθ => ?_
  have hn : ‖circleMap 0 R θ‖ = R := by simp [norm_circleMap_zero, abs_of_pos hR0]
  have := hle _ hn
  have h0 : 0 ≤ R * ‖airyUpE (circleMap 0 R θ)‖ := mul_nonneg hR0.le (norm_nonneg _)
  calc R * ‖G (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖
      = (R * ‖airyUpE (circleMap 0 R θ)‖) * ‖G (circleMap 0 R θ)‖ := by ring
    _ ≤ (R * ‖airyUpE (circleMap 0 R θ)‖) * (B * ‖F (circleMap 0 R θ)‖) :=
        mul_le_mul_of_nonneg_left this h0
    _ = B * (R * ‖F (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖) := by ring


lemma continuousOn_virasoroOmega : ContinuousOn virasoroOmega (Ioi 0) := by
  unfold virasoroOmega virasoroV1
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.mul ?_ ?_) ?_) ?_
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
      have : 0 < x := hx
      positivity
    · fun_prop
    · fun_prop
    · fun_prop
  · fun_prop
  · intro x hx
    have hx' : 0 < x := hx
    have : Real.exp (-4 * π * x) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have h2 : 0 < 1 - Real.exp (-4 * π * x) := by linarith
    positivity

/-- Kernel combination of the dual identity at `ε = c^{-2}`. -/
def virasoroDualW (c t : ℝ) : ℝ :=
  (1 - virasoroOmega (√(3 * t / c)) / c) * virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c)) +
    (3 / (16 * π * √(3 * t / c) * c)) * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))


/-- Pairing of a real-symmetric holomorphic `G` with `fsK = Im calD_up + Im airyUpE` on `[-R, R]`. -/
lemma fs_pairing {G : ℂ → ℂ} {ρ R : ℝ} (hR1 : 1 ≤ R) (hRρ : R < ρ)
    (hG_diff : DifferentiableOn ℂ G (ball 0 ρ))
    (hG_real : ∀ x : ℝ, |x| ≤ R → (G (x : ℂ)).im = 0) :
    (∫ x in (-R)..R, (G (x : ℂ)).re * fsK x) =
      (∫ x in (-R)..R, (G (x : ℂ)).re * (calD_up (x : ℂ)).im) -
        (∫ v in (0 : ℝ)..R, (G ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) ∧
    |∫ x in (-R)..R, (G (x : ℂ)).re * (calD_up (x : ℂ)).im| ≤
      (11 * R ^ (-(3 / 2 : ℝ))) *
        ∫ θ in (0 : ℝ)..π, R * ‖G (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) ∧
    |∫ v in (0 : ℝ)..R, (G ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      ∫ θ in (0 : ℝ)..π, R * ‖G (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
  have hR0 : 0 < R := by linarith only [hR1]
  have hG_c : ContinuousOn (fun x : ℝ => (G (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hG_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 hx).trans_lt hRρ)
  have hairy := airyUpE_pairing_eq hR0 hG_c
  have hD_c : ContinuousOn (fun x : ℝ => (calD_up (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_calD_up (R := R) |>.comp
      Complex.continuous_ofReal.continuousOn fun x hx => ⟨by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx, by simp⟩)
  have hE_c : ContinuousOn (fun x : ℝ => (airyUpE (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn
      fun _ _ => by simp)
  have hint1 : IntervalIntegrable (fun x : ℝ => (G (x : ℂ)).re * (calD_up (x : ℂ)).im) volume (-R) R :=
    (hG_c.mul hD_c).intervalIntegrable_of_Icc (by linarith only [hR0])
  have hint2 : IntervalIntegrable (fun x : ℝ => (G (x : ℂ)).re * (airyUpE (x : ℂ)).im) volume (-R) R :=
    (hG_c.mul hE_c).intervalIntegrable_of_Icc (by linarith only [hR0])
  have hsplit : (∫ x in (-R)..R, (G (x : ℂ)).re * fsK x) =
      (∫ x in (-R)..R, (G (x : ℂ)).re * (calD_up (x : ℂ)).im) +
        ∫ x in (-R)..R, (G (x : ℂ)).re * (airyUpE (x : ℂ)).im := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← calD_up_im_add_airyUpE_im_eq_fsK, mul_add]
  refine ⟨by rw [hsplit, hairy]; ring, ?_, ?_⟩
  · refine (virasoro_D_orth_of_holo hR1 hRρ hG_diff hG_real)
  · have hcau := virasoro_cauchy_airyUpE_bound hR0 hRρ hG_diff hG_real
    rw [hairy, abs_neg] at hcau
    exact hcau


lemma continuousOn_virasoroDualW {c : ℝ} (hc : 0 < c) (hε : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (virasoroDualW c) (Ici (c * (xiStar / 2) ^ 2 / 3)) := by
  have hxi := xiStar_pos
  have hxt : ContinuousOn (fun t : ℝ => √(3 * t / c)) (Ici (c * (xiStar / 2) ^ 2 / 3)) :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.mul continuousOn_id).div_const c)
  have hge : ∀ t ∈ Ici (c * (xiStar / 2) ^ 2 / 3), xiStar / 2 ≤ √(3 * t / c) := fun t ht => by
    refine (Real.le_sqrt' (by positivity)).2 ?_
    rw [le_div_iff₀ hc]
    have : c * (xiStar / 2) ^ 2 / 3 ≤ t := ht
    linarith only [this]
  have hpos : ∀ t ∈ Ici (c * (xiStar / 2) ^ 2 / 3), 0 < √(3 * t / c) := fun t ht =>
    lt_of_lt_of_le (by positivity) (hge t ht)
  have hK := ((continuous_virasoroKedgeEps hc hε).1).comp hxt hge
  have hK1 := ((continuous_virasoroKedgeEps hc hε).2).comp hxt hge
  have hω := continuousOn_virasoroOmega.comp hxt hpos
  unfold virasoroDualW
  refine ContinuousOn.add (ContinuousOn.mul (continuousOn_const.sub (hω.div_const c)) hK)
    (ContinuousOn.mul ?_ hK1)
  refine ContinuousOn.div continuousOn_const ((continuousOn_const.mul hxt).mul continuousOn_const) fun t ht => ?_
  have := hpos t ht
  positivity

lemma hcbig_aux {r C c : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hc : 16 * (C + 1) / r ≤ c) :
    2 ^ (2 / 3 : ℝ) * (C + 1) / (r / 4) ≤ c ∧ 2 ^ (2 / 3 : ℝ) * (C + 1) / (r / 2) ≤ c := by
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
    have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    norm_num at h1; exact h1
  have hC1 : 0 ≤ C + 1 := by linarith
  constructor
  · calc 2 ^ (2 / 3 : ℝ) * (C + 1) / (r / 4) ≤ 4 * (C + 1) / (r / 4) := by gcongr
      _ = 16 * (C + 1) / r := by field_simp; ring
      _ ≤ c := hc
  · calc 2 ^ (2 / 3 : ℝ) * (C + 1) / (r / 2) ≤ 4 * (C + 1) / (r / 2) := by gcongr
      _ = 8 * (C + 1) / r := by field_simp; ring
      _ ≤ 16 * (C + 1) / r := by gcongr; linarith
      _ ≤ c := hc

lemma dual_window_arith {u H Lη P Ce s B1 B2 k J0 J1 J2 cD cD1 X1 : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hP : 0 ≤ P) (hH : 0 ≤ H) (hHL : H ≤ Lη) (hCe : 0 ≤ Ce) (hs : 0 ≤ s)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hk : 0 ≤ k)
    (hJ0 : |J0| ≤ Ce * u * H + s * P) (hJ1 : |J1| ≤ B1 * (Ce * u * H + s * P))
    (hJ2 : |J2| ≤ B2 * (Ce * u * H + s * P))
    (hcD : |cD| ≤ 11 * k * u * H) (hcD1 : |cD1| ≤ 11 * k * u * (B1 * H)) (hX1 : |X1| ≤ B1 * H) :
    |J0 + cD - u * (J1 + cD1 - X1) + J2| ≤
      (Ce * (1 + B1 + B2) + 11 * k * (1 + B1) + B1 + s * (1 + B1 + B2)) * (u * Lη + P) := by
  have e1 : u * |J1| ≤ B1 * (Ce * u * H + s * P) :=
    (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hJ1
  have e2 : u * |cD1| ≤ 11 * k * u * (B1 * H) :=
    (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hcD1
  have e3 : u * |X1| ≤ u * (B1 * H) := mul_le_mul_of_nonneg_left hX1 hu0.le
  have htri : |J0 + cD - u * (J1 + cD1 - X1) + J2| ≤
      |J0| + |cD| + (u * |J1| + u * |cD1| + u * |X1|) + |J2| := by
    have h1 : |J0 + cD - u * (J1 + cD1 - X1) + J2| ≤
        |J0 + cD - u * (J1 + cD1 - X1)| + |J2| := abs_add_le _ _
    have h2 : |J0 + cD - u * (J1 + cD1 - X1)| ≤ |J0 + cD| + |u * (J1 + cD1 - X1)| := abs_sub _ _
    have h3 : |J0 + cD| ≤ |J0| + |cD| := abs_add_le _ _
    have h4 : |u * (J1 + cD1 - X1)| ≤ u * |J1| + u * |cD1| + u * |X1| := by
      rw [abs_mul, abs_of_pos hu0]
      have : |J1 + cD1 - X1| ≤ |J1| + |cD1| + |X1| := by
        calc |J1 + cD1 - X1| ≤ |J1 + cD1| + |X1| := abs_sub _ _
          _ ≤ |J1| + |cD1| + |X1| := by gcongr; exact abs_add_le _ _
      nlinarith [mul_le_mul_of_nonneg_left this hu0.le]
    linarith only [h1, h2, h3, h4]
  have hHu : (Ce + 11 * k + B1 * Ce + 11 * k * B1 + B1 + B2 * Ce) * (u * H) ≤
      (Ce + 11 * k + B1 * Ce + 11 * k * B1 + B1 + B2 * Ce) * (u * Lη) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHL hu0.le)
    positivity
  have hsP : 0 ≤ s * P := mul_nonneg hs hP
  have hfin : Ce * u * H + s * P + 11 * k * u * H + (B1 * (Ce * u * H + s * P) + 11 * k * u * (B1 * H) +
      u * (B1 * H)) + B2 * (Ce * u * H + s * P) ≤
      (Ce * (1 + B1 + B2) + 11 * k * (1 + B1) + B1 + s * (1 + B1 + B2)) * (u * Lη + P) := by
    have hL : 0 ≤ Lη := hH.trans hHL
    have t1 : 0 ≤ s * (u * Lη) * (1 + B1 + B2) := by positivity
    have t2 : 0 ≤ P * (Ce * (1 + B1 + B2) + 11 * k * (1 + B1) + B1) := by positivity
    nlinarith only [hHu, t1, t2]
  linarith only [htri, hJ0, hcD, hJ2, e1, e2, e3, hfin]


/-- **Window part of the dual identity** (`cts:combined-residual`, `cts:Kedge-signed`, `cts:D-orth`):
for every `cl > 0` and radius `cl c^{2/3} ≤ R ≤ r̄ c^{2/3}` the dual edge kernel pairs with the window
density to `-X(R)` up to `O(c⁻¹ η_R + c^{-4/3})`, where `X(R) = ∫_0^R Re f(-v) sin(4/3 v^{3/2}) dv`. -/
theorem virasoro_dual_window_pairing :
    ∃ rbar : ℝ, 0 < rbar ∧ ∀ {cl : ℝ}, 0 < cl → ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ rbar * c ^ (2 / 3 : ℝ) →
          c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re ∧
          |(∫ t in (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)..
                (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
              (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) *
                virasoroDualW c t) +
            (∫ v in (0 : ℝ)..R, (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))) := by
  obtain ⟨cu_sign, hcu_pos, hcu_le, hsign⟩ := virasoro_kedge_signed
  obtain ⟨r_xp, B1, B2, hr_xp, hB1, hB2, hnb, hbd, hreal⟩ := virasoro_v1Weights_xp
  obtain ⟨cc_h, Cφ, hccQ, hCφ, hHolo⟩ := lowerF_virasoro_holo_real
  obtain ⟨cc_ch, C_ch, hCch, hch⟩ := virasoroChart_holds
  have hc1_pos := virasoroC1_pos
  let rbar : ℝ := min cu_sign (min (r_xp / 16) (2 * virasoroC1 ^ 2))
  have hrbar_pos : 0 < rbar := lt_min hcu_pos (lt_min (by positivity) (by positivity))
  refine ⟨rbar, hrbar_pos, fun {cl} hcl => ?_⟩
  obtain ⟨c_sign, C_eta, C_rem, C_ext, hcs, hCeta, hCrem, hCext, hsg⟩ := hsign hcl
  obtain ⟨cc_cov, hcov10000, hcovQ, hcov⟩ := virasoro_window_cov hcl
  have hev : ∀ᶠ c : ℝ in atTop, (1 / cl ≤ c ^ (2 / 3 : ℝ)) ∧ (16 / r_xp ≤ c ^ (2 / 3 : ℝ)) ∧
      (1 / (2 * virasoroC1 ^ 2) ≤ c ^ (2 / 3 : ℝ)) ∧ (16 * (C_ch + 1) / r_xp ≤ c) := by
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h23.eventually_ge_atTop (1 / cl), h23.eventually_ge_atTop (16 / r_xp),
      h23.eventually_ge_atTop (1 / (2 * virasoroC1 ^ 2)), eventually_ge_atTop (16 * (C_ch + 1) / r_xp)]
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
  have hc0pos : 0 < c := by linarith only [hc10000]
  have hc1000 : 1000 ≤ c := by linarith only [hc10000]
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
  have hR_2c : R ≤ 2 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) :=
    hR_hi.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hc23_pos.le)
  have h1_xp : 1 ≤ (r_xp / 16) * c ^ (2 / 3 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have := (div_le_iff₀ hr_xp).1 h16
    linarith only [this]
  have h1_c1 : 1 ≤ 2 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * virasoroC1 ^ 2)).1 h12c
    linarith only [this]
  have hR1_max : R + 1 ≤ lowerRmax virasoroC1 c := by
    unfold lowerRmax; nlinarith only [hR_2c, h1_c1]
  have hR_max : R ≤ lowerRmax virasoroC1 c := by linarith only [hR1_max]
  have hR_A2 : R ≤ virasoroAC c ^ 2 := by
    have hbv := virasoroC1_small.trans virasoroBVChoice_le
    have h4 : 4 * virasoroC1 ^ 2 ≤ 2 * virasoroBV ^ 2 := by
      have hsq : (10 * virasoroC1) ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ (by positivity) hbv 2
      nlinarith only [hsq]
    rw [virasoroAC_sq c hc0pos.le]
    unfold lowerRmax at hR_max
    nlinarith only [hR_max, h4, hc23_pos]
  -- Holomorphy facts for `F = lowerF` from `hHolo` at `R_top := max R R_min`
  let R_top := max R (lowerRmin virasoroC1 c)
  have hR_top_range : LowerRadiusRange virasoroC1 c R_top := by
    refine ⟨le_max_right _ _, max_le hR_max ?_⟩
    unfold lowerRmin lowerRmax
    nlinarith only [hc23_pos, sq_nonneg virasoroC1]
  have hR_le_top : R ≤ R_top := le_max_left _ _
  obtain ⟨⟨R', hR_top_lt, hf_diff, _, hf_real, _, hφ_top⟩, hL1⟩ := hHolo hc_h hwf hR_top_range
  have hRR' : R < R' := hR_le_top.trans_lt hR_top_lt
  obtain ⟨⟨ρch, hρch, hφ_diff⟩, hφ_im, hφ_close, _, _⟩ := hch c hc_ch
  set F : ℂ → ℂ := lowerF virasoroProblem virasoroPhi c g with hF_def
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
  -- small-argument control of `virPhiInv`
  obtain ⟨hcb1, hcb2⟩ := hcbig_aux hr_xp hCch hCchc
  have hVn1 : ∀ z : ℂ, ‖z‖ ≤ R + 1 → ‖virPhiInv c z‖ < r_xp := fun z hz =>
    virPhiInv_norm_lt_of_bound hc0pos hr_xp hcb2
      (by nlinarith only [hR_xp, h1_xp]) hz (hφ_close z (hz.trans hR1_max)).1
  have hVn2 : ∀ z : ℂ, ‖z‖ ≤ R → ‖virPhiInv c z‖ < r_xp / 2 := fun z hz =>
    virPhiInv_norm_lt_of_bound hc0pos (half_pos hr_xp) (by rwa [show r_xp / 2 / 2 = r_xp / 4 by ring])
      (by nlinarith only [hR_xp]) hz (hφ_close z (hz.trans hR_max)).1
  let b1 : ℂ → ℂ := fun z => virasoroB1C (virXPrime (virPhiInv c z))
  let b2 : ℂ → ℂ := fun z => virasoroB2C (virXPrime (virPhiInv c z))
  let xR : ℝ → ℝ := fun x => √(3 * virasoroDeltaChart c ((virasoroPhi c (x : ℂ)).re) / c)
  have hlt_ρch : ∀ z : ℂ, ‖z‖ < ρ → ‖z‖ < ρch := fun z hz =>
    hz.trans_le ((hρ_le.trans hR1_max).trans hρch.le)
  have hInv_dAt : ∀ z : ℂ, ‖z‖ < ρ → DifferentiableAt ℂ (virPhiInv c) z := fun z hz => by
    show DifferentiableAt ℂ (fun z => (((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
      virasoroPhi c z) z
    exact (differentiableAt_const _).mul
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt_ρch z hz))))
  have hb_diff : DifferentiableOn ℂ b1 (ball 0 ρ) ∧ DifferentiableOn ℂ b2 (ball 0 ρ) := by
    constructor <;> intro z hz <;> {
      have hz' : ‖z‖ < ρ := mem_ball_zero_iff.1 hz
      have hw : virPhiInv c z ∈ ball (0 : ℂ) r_xp := mem_ball_zero_iff.2 (hVn1 z (hz'.le.trans hρ_le))
      first
        | exact (((hnb _ hw).1).comp z (hInv_dAt z hz')).differentiableWithinAt
        | exact (((hnb _ hw).2.1).comp z (hInv_dAt z hz')).differentiableWithinAt }
  have hb1_bd : ∀ z ∈ closedBall (0 : ℂ) R, ‖b1 z‖ ≤ B1 := fun z hz =>
    (hbd (virPhiInv c z) (mem_closedBall_zero_iff.2 (hVn2 z (mem_closedBall_zero_iff.1 hz)).le)).1
  have hb2_bd : ∀ z ∈ closedBall (0 : ℂ) R, ‖b2 z‖ ≤ B2 := fun z hz =>
    (hbd (virPhiInv c z) (mem_closedBall_zero_iff.2 (hVn2 z (mem_closedBall_zero_iff.1 hz)).le)).2
  have hwin : ∀ x : ℝ, |x| ≤ R → (b1 (x : ℂ)).im = 0 ∧ (b2 (x : ℂ)).im = 0 ∧
      (b1 (x : ℂ)).re = virasoroOmega (xR x) ∧ (b2 (x : ℂ)).re = 3 / (16 * π * xR x) ∧
      xiStar / 2 ≤ xR x := by
    intro x hx
    have hxn : ‖(x : ℂ)‖ ≤ R := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hnorm : ‖virPhiInv c (x : ℂ)‖ < r_xp := (hVn2 _ hxn).trans (by linarith)
    have him_phi : (virasoroPhi c (x : ℂ)).im = 0 := hφ_im x (hx.trans hR_max)
    have him_inv : (virPhiInv c (x : ℂ)).im = 0 := by
      unfold virPhiInv; rw [Complex.im_ofReal_mul, him_phi, mul_zero]
    obtain ⟨-, hx_eq, hb1i, hb2i, hb1r, hb2r⟩ := hreal (c := c) (x := x) (by linarith) hnorm him_inv him_phi
    have hw : virPhiInv c (x : ℂ) ∈ ball (0 : ℂ) r_xp := mem_ball_zero_iff.2 hnorm
    have hge := (hnb _ hw).2.2.1
    refine ⟨hb1i, hb2i, ?_, ?_, ?_⟩
    · exact hb1r
    · exact hb2r
    · show xiStar / 2 ≤ √(3 * virasoroDeltaChart c ((virasoroPhi c (x : ℂ)).re) / c)
      rw [← hx_eq]; exact hge
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0pos.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hA2_pos : 0 < virasoroAC c ^ 2 := by
    rw [virasoroAC_sq c hc0pos.le]; have := virasoroBV_pos; positivity
  have hΔ_cont : ContinuousOn (virasoroDeltaChart c) (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
    fun u hu => (virasoroDeltaChart_hasDerivAt hc0pos (abs_le.2 hu)).continuousAt.continuousWithinAt
  have hφR_cont : ContinuousOn (fun x : ℝ => (virasoroPhi c (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact ((abs_le.2 hx).trans hR_max).trans_lt hρch)
  have hφR_A2 : ∀ x ∈ Icc (-R) R, (virasoroPhi c (x : ℂ)).re ∈
      Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun x hx => by
    have h1 := (hφ_top x ((abs_le.2 hx).trans hR_le_top)).2.1
    exact abs_le.1 (by linarith only [h1, hA2_pos])
  have hxR_cont : ContinuousOn xR (Icc (-R) R) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    exact (continuousOn_const.mul (hΔ_cont.comp hφR_cont hφR_A2)).div_const c
  have hxR_ge : ∀ x ∈ Icc (-R) R, xiStar / 2 ≤ xR x := fun x hx => (hwin x (abs_le.2 hx)).2.2.2.2
  have hKt_cont : ContinuousOn (fun x => virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x)) (Icc (-R) R) :=
    ((continuous_virasoroKedgeEps hc0pos hε).1).comp hxR_cont fun x hx => hxR_ge x hx
  have hKt1_cont : ContinuousOn (fun x => virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x)) (Icc (-R) R) :=
    ((continuous_virasoroKedgeEps hc0pos hε).2).comp hxR_cont fun x hx => hxR_ge x hx
  have hthalf : c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re := by
    have h := hxR_ge R ⟨by linarith, le_rfl⟩
    have h2 : (xiStar / 2) ^ 2 ≤ 3 * virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re / c :=
      (Real.le_sqrt' (by have := xiStar_pos; positivity)).1 h
    rw [le_div_iff₀ hc0pos] at h2
    linarith only [h2]
  -- kedge pairings (`cts:Kedge-signed`)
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
  have hH_le : H ≤ lowerEta virasoroProblem virasoroPhi c g R :=
    etaF_le_lowerEta hc1000 hwf hR0 hRρ hR_A2 hF_diff
  -- continuity facts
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
  -- change of variables and algebra in the window variable
  have hWt_cont : ContinuousOn (virasoroDualW c)
      (Icc (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)
        (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re)) :=
    (continuousOn_virasoroDualW hc0pos hε).mono fun t ht => hthalf.trans ht.1
  have hcov' := hcov (c := c) (T := T) (R := R) (g := g) (W_t := virasoroDualW c) hc_cov hwf hR_lo
    hR_max hWt_cont
  have hform : ∀ x ∈ Icc (-R) R, (F (x : ℂ)).re * virasoroDualW c (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re) =
      (F (x : ℂ)).re * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) -
        c⁻¹ * ((F (x : ℂ)).re * (b1 (x : ℂ)).re * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x)) +
        (F (x : ℂ)).re * (b2 (x : ℂ)).re * (c⁻¹ * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x)) := by
    intro x hx
    obtain ⟨-, -, hb1r, hb2r, hge⟩ := hwin x (abs_le.2 hx)
    have hxpos : 0 < xR x := lt_of_lt_of_le (by have := xiStar_pos; positivity) hge
    show (F (x : ℂ)).re * ((1 - virasoroOmega (xR x) / c) * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) +
      (3 / (16 * π * xR x * c)) * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x)) = _
    rw [hb1r, hb2r]
    field_simp
  -- decomposition of the window integral
  have hII : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-R) R) → IntervalIntegrable f volume (-R) R :=
    fun hf => hf.intervalIntegrable_of_Icc (by linarith only [hR0])
  have hfsK_co : ContinuousOn fsK (Icc (-R) R) := hfsK_c.continuousOn
  have hi0 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x))
      volume (-R) R := hII (hFre_cont.mul hKt_cont)
  have hi1 : IntervalIntegrable (fun x : ℝ => c⁻¹ * ((F (x : ℂ)).re * (b1 (x : ℂ)).re *
      virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x))) volume (-R) R :=
    hII ((continuousOn_const (c := c⁻¹)).mul ((hFre_cont.mul hb1re_cont).mul hKt_cont))
  have hi2 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b2 (x : ℂ)).re *
      (c⁻¹ * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x))) volume (-R) R :=
    hII ((hFre_cont.mul hb2re_cont).mul ((continuousOn_const (c := c⁻¹)).mul hKt1_cont))
  have hI_main : (∫ x in (-R)..R, (F (x : ℂ)).re *
        virasoroDualW c (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re)) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x)) -
        c⁻¹ * (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
          virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x)) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * (b2 (x : ℂ)).re *
          (c⁻¹ * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x)) := by
    rw [intervalIntegral.integral_congr (fun x hx => hform x
      (by rwa [uIcc_of_le (by linarith only [hR0])] at hx))]
    rw [intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const_mul]
  -- split `K̃ = (K̃ - fsK) + fsK`
  have hj1 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re *
      (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)) volume (-R) R :=
    hII (hFre_cont.mul (hKt_cont.sub hfsK_co))
  have hj2 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * fsK x) volume (-R) R :=
    hII (hFre_cont.mul hfsK_co)
  have hA0 : (∫ x in (-R)..R, (F (x : ℂ)).re * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x)) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * fsK x := by
    rw [← intervalIntegral.integral_add hj1 hj2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hj3 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b1 (x : ℂ)).re *
      (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)) volume (-R) R :=
    hII ((hFre_cont.mul hb1re_cont).mul (hKt_cont.sub hfsK_co))
  have hj4 : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (b1 (x : ℂ)).re * fsK x) volume (-R) R :=
    hII ((hFre_cont.mul hb1re_cont).mul hfsK_co)
  have hA1 : (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re * virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x)) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
        (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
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
  have hD1 : (∫ x in (-R)..R, ((fun z => F z * b1 z) (x : ℂ)).re * (calD_up (x : ℂ)).im) =
      ∫ x in (-R)..R, ((fun z => F z * b1 z) (x : ℂ)).re * (calD_up (x : ℂ)).im := rfl
  -- ratio bound `H₁ ≤ B₁ H`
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
  -- numeric bounds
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
  have hk_nn : 0 ≤ cl ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hcl.le _
  have hJ0 : |∫ x in (-R)..R, (F (x : ℂ)).re * (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)| ≤
      C_eta * c⁻¹ * H + (C_rem + C_ext) * c ^ (-(4 / 3 : ℝ)) := by
    refine hk0.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hP53 hCrem, mul_le_mul_of_nonneg_left hP32 hCext]
  have hJ1 : |∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
      (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)| ≤
      B1 * (C_eta * c⁻¹ * H + (C_rem + C_ext) * c ^ (-(4 / 3 : ℝ))) := by
    refine hk1.trans (mul_le_mul_of_nonneg_left ?_ hB1)
    nlinarith only [mul_le_mul_of_nonneg_left hP53 hCrem, mul_le_mul_of_nonneg_left hP32 hCext]
  have hJ2 : |∫ x in (-R)..R, (F (x : ℂ)).re * (b2 (x : ℂ)).re *
      (c⁻¹ * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x))| ≤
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
  have heq : (∫ t in (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)..
        (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
        (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) *
          virasoroDualW c t) +
      (∫ v in (0 : ℝ)..R, (F ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) =
      (∫ x in (-R)..R, (F (x : ℂ)).re * (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
        (∫ x in (-R)..R, (F (x : ℂ)).re * (calD_up (x : ℂ)).im) -
        c⁻¹ * ((∫ x in (-R)..R, (F (x : ℂ)).re * (b1 (x : ℂ)).re *
            (virasoroKedgeEps c (c ^ (-2 : ℝ)) (xR x) - fsK x)) +
          (∫ x in (-R)..R, ((fun z => F z * b1 z) (x : ℂ)).re * (calD_up (x : ℂ)).im) -
          (∫ v in (0 : ℝ)..R, ((fun z => F z * b1 z) ((-v : ℝ) : ℂ)).re *
            Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))) +
        ∫ x in (-R)..R, (F (x : ℂ)).re * (b2 (x : ℂ)).re *
          (c⁻¹ * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (xR x)) := by
    rw [hcov', hI_main, hA0, hA1, hp0a, hS1, hp1a]
    ring
  refine ⟨hthalf, ?_⟩
  rw [heq]
  exact dual_window_arith hu0 hu1 hP_nn hH_nn hH_le hCeta (add_nonneg hCrem hCext) hB1 hB2
    (by positivity) hJ0 hJ1 hJ2 hcD hcD1 hX1


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_window_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_window_cov

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_dual_window_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_dual_window_pairing

end

end FormalResearch.ModularBootstrap.FiveTerm
