module

public import FormalResearch.ModularBootstrap.Rigidity.QuantChartMap

/-!
# Quantitative Chart Setup and Langer `s`-Chart `bl:norm`(b) (`m₀ = 1`, `N = Ai`)

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`(b))
at `m₀ = 1`, `N = Ai`.

For any fixed-weight problem `prob` with uniform Proposition P data `D`, and any slack-feasible test
`IsSlackFeasible prob (c' / 12) T η g` (`0 ≤ η`), define the linear-chart error parameter
`quantBlnormEps c' T η := c' ^ (-1/3) * log c' + |uAiry c' T - airyZero 1| + η`
(`blowup_limit.tex`).

Main declarations:
1. `quantBlnormEps`: the error parameter `E_c` of `bl:norm`(b) at `m₀ = 1`, `N = Ai`.
2. `blnorm_slack_chart_setup`: `E_c` and threshold bookkeeping linking `quantBlnormEps` to
   `DensityHyp` and `quantAiryEps` (`quantAiryEps ≤ C_E * quantBlnormEps`), together with the
   quantitative comparison between the normalised vacuum integral `M[g]⁻¹ ∫₀^∞ g V` and the
   truncated chart integral `∫_{-A²}^{A²} Re ψ̃`.
3. `airy_blnorm_s_quant_chart`: quantitative `bl:norm`(b) at `m₀ = 1`, `N = Ai` for the Langer
   `s`-density `psiTildeS prob c' g` against `phiStar` (window `L¹(ℝ)`, vacuum integral, and
   compact `C¹` and `iteratedDeriv k` rates of order `E_c^{1/6}`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap
open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Section 1: Error Parameter `E_c` and Slack Chart Bookkeeping -/

/-- The error parameter `E_c := c'^{-1/3} log c' + |uAiry c' T - a₁| + η` of quantitative
`bl:norm`(b) at `m₀ = 1`, `N = Ai` (`blowup_limit.tex`). -/
noncomputable def quantBlnormEps (c' T η : ℝ) : ℝ :=
  c' ^ (-(1 / 3 : ℝ)) * Real.log c' + |uAiry c' T - airyZero 1| + η

lemma integrable_phiStar_real : Integrable (fun s : ℝ => phiStar (s : ℂ)) := by
  have hb : 0 < betaTip := betaTip_pos
  have hint_u : Integrable (fun u : ℝ => airyProfile (u : ℂ)) :=
    normProfile_integrable airyExtremalProfile
  have hint_s : Integrable (fun s : ℝ =>
      ((betaTip : ℝ) : ℂ) * airyProfile (((-betaTip) * s : ℝ) : ℂ)) :=
    (hint_u.comp_mul_left' (neg_ne_zero.mpr hb.ne')).const_mul ((betaTip : ℝ) : ℂ)
  refine hint_s.congr (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← normProfileS_airyExtremal_eq_phiStar_pt]
  unfold normProfileS
  congr 2
  push_cast; ring

lemma differentiable_phiStar_all : Differentiable ℂ phiStar := by
  have h1 : Differentiable ℂ (normProfileS airyExtremal) := fun z => by
    unfold normProfileS
    exact ((normProfile_differentiable airyExtremalProfile _).comp z
      (differentiableAt_id.const_mul _)).const_mul _
  have heq : phiStar = normProfileS airyExtremal := by
    ext z; exact (normProfileS_airyExtremal_eq_phiStar_pt z).symm
  rwa [heq]

/-- General unit-norm `L¹(ℝ)` window reduction: if `‖f‖₁ = 1` and `‖g‖₁ = 1`, then on all of `ℝ`,
`‖f - g‖₁ ≤ 2 ∫_{-R}^R ‖f - g‖ + 2 (1 - ∫_{-R}^R ‖g‖)`. -/
lemma l1_dist_le_two_window_add_two_tail_of_unit_norm {f g : ℝ → ℂ} {R : ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf1 : ∫ s : ℝ, ‖f s‖ = 1) (hg1 : ∫ s : ℝ, ‖g s‖ = 1) (hR : 0 ≤ R) :
    (∫ s : ℝ, ‖f s - g s‖) ≤
      2 * (∫ s in (-R)..R, ‖f s - g s‖) + 2 * (1 - ∫ s in (-R)..R, ‖g s‖) := by
  have hR_le : -R ≤ R := by linarith only [hR]
  have hfg : Integrable (fun s => ‖f s - g s‖) := (hf.sub hg).norm
  have hfn : Integrable (fun s => ‖f s‖) := hf.norm
  have hgn : Integrable (fun s => ‖g s‖) := hg.norm
  have h_icc_eq : ∀ {h : ℝ → ℝ}, (∫ s in Icc (-R) R, h s) = ∫ s in (-R)..R, h s := fun {h} => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hR_le]
  have hsplit_fg := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hfg
  have hsplit_f := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hfn
  have hsplit_g := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hgn
  rw [h_icc_eq] at hsplit_fg
  rw [h_icc_eq, hf1] at hsplit_f
  rw [h_icc_eq, hg1] at hsplit_g
  have hcompl_tri : (∫ s in (Icc (-R) R)ᶜ, ‖f s - g s‖) ≤
      (∫ s in (Icc (-R) R)ᶜ, ‖f s‖) + ∫ s in (Icc (-R) R)ᶜ, ‖g s‖ := by
    rw [← integral_add hfn.integrableOn hgn.integrableOn]
    exact setIntegral_mono_on hfg.integrableOn (hfn.integrableOn.add hgn.integrableOn)
      measurableSet_Icc.compl fun s _ => norm_sub_le (f s) (g s)
  have hrev_in : (∫ s in (-R)..R, ‖g s‖) - (∫ s in (-R)..R, ‖f s‖) ≤
      ∫ s in (-R)..R, ‖f s - g s‖ := by
    have hi_g : IntervalIntegrable (fun s => ‖g s‖) volume (-R) R := hgn.intervalIntegrable
    have hi_f : IntervalIntegrable (fun s => ‖f s‖) volume (-R) R := hfn.intervalIntegrable
    have hi_fg : IntervalIntegrable (fun s => ‖f s - g s‖) volume (-R) R := hfg.intervalIntegrable
    rw [← intervalIntegral.integral_sub hi_g hi_f]
    refine intervalIntegral.integral_mono_on hR_le (hi_g.sub hi_f) hi_fg fun s _ => ?_
    simpa only [norm_sub_rev] using norm_sub_norm_le (g s) (f s)
  linarith only [hsplit_fg, hsplit_f, hsplit_g, hcompl_tri, hrev_in]

/-- Cauchy sphere estimate packaging `h`, `deriv h`, and all `iteratedDeriv k h` on
`closedBall 0 R` from a uniform bound on `closedBall 0 (R + 1)` and holomorphy on
`ball 0 (R + 2)`. -/
lemma cauchy_all_derivs_of_sup_ball {h : ℂ → ℂ} {R B : ℝ}
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) (R + 2)))
    (hh_sup : ∀ w ∈ closedBall (0 : ℂ) (R + 1), ‖h w‖ ≤ B)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖h z‖ ≤ B ∧ ‖deriv h z‖ ≤ B ∧
      ∀ k : ℕ, ‖iteratedDeriv k h z‖ ≤ (k.factorial : ℝ) * B := by
  have hzn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hz_R1 : z ∈ closedBall (0 : ℂ) (R + 1) :=
    mem_closedBall_zero_iff.mpr (by linarith only [hzn])
  have hsub_R1 : closedBall z 1 ⊆ closedBall (0 : ℂ) (R + 1) := fun w hw => by
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - z) z
    linarith only [htri, hw, hzn]
  have hsub_R2 : closedBall (0 : ℂ) (R + 1) ⊆ ball (0 : ℂ) (R + 2) :=
    closedBall_subset_ball (by linarith only)
  have hdiff_cl : DiffContOnCl ℂ h (ball z 1) :=
    ⟨hh_diff.mono (ball_subset_closedBall.trans (hsub_R1.trans hsub_R2)),
      hh_diff.continuousOn.mono (closure_ball_subset_closedBall.trans (hsub_R1.trans hsub_R2))⟩
  have hS : ∀ w ∈ sphere z 1, ‖h w‖ ≤ B := fun w hw =>
    hh_sup w (hsub_R1 (sphere_subset_closedBall hw))
  have hd1 : ‖deriv h z‖ ≤ B := by
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdiff_cl hS
    rwa [div_one] at hc
  refine ⟨hh_sup z hz_R1, hd1, fun k => ?_⟩
  have hck := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hdiff_cl hS
  simpa only [one_pow, div_one, mul_assoc] using hck

/-- **`E_c` and threshold bookkeeping for `bl:norm`(b) at `m₀ = 1`, `N = Ai`.**
For `c' ≥ c_setup` and `quantBlnormEps c' T η ≤ 1/4`, `T` lies strictly inside the Langer chart,
`psiTilde prob c' g` satisfies `DensityHyp`, `quantAiryEps ≤ C_E * quantBlnormEps`,
`c'^{-1/18} ≤ quantBlnormEps^{1/6}`, and the normalised vacuum integral differs from the truncated
real chart integral by at most `C_vac * quantBlnormEps`. -/
theorem blnorm_slack_chart_setup {prob : FixedWeightProblem} (D : UniformPropositionPData prob) :
    ∃ (c_setup C₀ C_E C_vac : ℝ),
      max (Real.exp 1) D.c₀ ≤ c_setup ∧ 0 < C₀ ∧ 0 < C_E ∧ 0 < C_vac ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ},
        c_setup ≤ c' → 0 ≤ η →
        IsSlackFeasible prob (c' / 12) T η g →
        quantBlnormEps c' T η ≤ 1 / 4 →
        let A := chartAC D.r_1 c'
        let ς := generalSigma D.p_e c'
        let uT := chartUT c' T
        let d := max 0 (airyZero 1 - uT)
        let η_tr := deltaLobe prob D.r_1 c' g + η
        0 < T ∧
        0 < quantBlnormEps c' T η ∧
        c' ^ (-(1 / 18 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
        2 ≤ A ∧ 0 ≤ ς ∧ 0 ≤ d ∧ 0 ≤ η_tr ∧
        airyZero 1 - d ≤ uT ∧
        DensityHyp C₀ (A ^ 2) ς η_tr (psiTilde prob c' g) uT ∧
        0 < quantAiryEps A ς d η_tr ∧
        quantAiryEps A ς d η_tr ≤ C_E * quantBlnormEps c' T η ∧
        |(prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| ≤
          |∫ x in (-(A ^ 2))..(A ^ 2), (psiTilde prob c' g (x : ℂ)).re| +
            C_vac * quantBlnormEps c' T η := by
  obtain ⟨c_S, C₀, C_gap, κ_gap, hcS, hC₀, hC_gap, hκ_gap, hslack⟩ := densityHyp_of_slack D
  obtain ⟨hr_φ_pos, _, hM_φ_pos, _⟩ := quantLanger_spec
  have hb_pos : 0 < betaTip := betaTip_pos
  have hξ_pos : 0 < xiStar := xiStar_pos
  set b_V : ℝ := chartBV D.r_1
  have hbV_pos : 0 < b_V := chartBV_pos D.hr1_pos
  have hsq2bV_pos : 0 < √2 * b_V := by positivity
  set C₁ : ℝ := generalEnvC1 D.p_e
  have hC₁_pos : 0 < C₁ := generalEnvC1_pos D.hp_e_nn
  set M_a : ℝ := |airyZero 1| + 1
  have hMa_pos : 0 < M_a := by dsimp [M_a]; have := abs_nonneg (airyZero 1); linarith only [this]
  set C_uT : ℝ := quantLangerM * M_a ^ 2 / betaTip ^ 2
  have hCuT_pos : 0 < C_uT := by dsimp [C_uT]; positivity
  set c_A1 : ℝ := (max (2 / (√2 * b_V)) (√2 * b_V)) ^ (3 : ℝ)
  set c_Tpos : ℝ := ((M_a + 1) / (betaTip * xiStar)) ^ (3 / 2 : ℝ)
  set c_Tchart : ℝ :=
    (max (M_a / (betaTip * quantLangerR)) (max C_uT ((M_a + 2) / (2 * b_V ^ 2)))) ^ (3 / 2 : ℝ)
  set c_setup : ℝ := max (max (Real.exp 1) c_S) (max c_A1 (max c_Tpos c_Tchart))
  have hc_setup_ge : max (Real.exp 1) D.c₀ ≤ c_setup :=
    (max_le_max_left _ hcS).trans (le_max_left _ _)
  set C_Δ : ℝ := max (4 * C₁) (40 * π / (√2 * b_V))
  have hCΔ_pos : 0 < C_Δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_E : ℝ := C_Δ + C_uT + C_gap / κ_gap + 1
  have hCE_pos : 0 < C_E := by dsimp [C_E]; positivity
  set C_vac : ℝ := C_gap / κ_gap + 1
  have hCvac_pos : 0 < C_vac := by dsimp [C_vac]; positivity
  refine ⟨c_setup, C₀, C_E, C_vac, hc_setup_ge, hC₀, hCE_pos, hCvac_pos, ?_⟩
  intro c' T η g hc' hη0 hsf hEb_le
  have hc'_exp : Real.exp 1 ≤ c' :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
  have hc'_S : c_S ≤ c' :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hc'
  have hc'_c₀ : D.c₀ ≤ c' := hcS.trans hc'_S
  have hc'_A1 : c_A1 ≤ c' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hc'
  have hc'_Tpos : c_Tpos ≤ c' :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc'
  have hc'_Tch : c_Tchart ≤ c' :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc'
  have hexp1_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
  have hc'_ge1 : 1 ≤ c' := hexp1_gt1.le.trans hc'_exp
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  have hlog_ge1 : 1 ≤ Real.log c' := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c' := Real.log_le_log (Real.exp_pos 1) hc'_exp
  have hc_m13_pos : 0 < c' ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc'_pos _
  set L_c : ℝ := c' ^ (-(1 / 3 : ℝ)) * Real.log c'
  have hLc_pos : 0 < L_c := mul_pos hc_m13_pos (lt_of_lt_of_le zero_lt_one hlog_ge1)
  have hc_m13_le_Lc : c' ^ (-(1 / 3 : ℝ)) ≤ L_c := by
    dsimp [L_c]; exact le_mul_of_one_le_right hc_m13_pos.le hlog_ge1
  set E_b : ℝ := quantBlnormEps c' T η
  have hdu_nn : 0 ≤ |uAiry c' T - airyZero 1| := abs_nonneg _
  have hEb_pos : 0 < E_b := by
    change 0 < L_c + |uAiry c' T - airyZero 1| + η
    linarith only [hLc_pos, hdu_nn, hη0]
  have hη_le_q : η ≤ 1 / 4 := by
    have : η ≤ E_b := by
      change η ≤ L_c + |uAiry c' T - airyZero 1| + η; linarith only [hLc_pos, hdu_nn]
    exact this.trans hEb_le
  have hdu_le_q : |uAiry c' T - airyZero 1| ≤ 1 / 4 := by
    have : |uAiry c' T - airyZero 1| ≤ E_b := by
      change |uAiry c' T - airyZero 1| ≤ L_c + |uAiry c' T - airyZero 1| + η
      linarith only [hLc_pos, hη0]
    exact this.trans hEb_le
  have hc18_le : c' ^ (-(1 / 18 : ℝ)) ≤ E_b ^ (1 / 6 : ℝ) := by
    have h1 : c' ^ (-(1 / 3 : ℝ)) ≤ E_b := by
      change c' ^ (-(1 / 3 : ℝ)) ≤ L_c + |uAiry c' T - airyZero 1| + η
      linarith only [hc_m13_le_Lc, hdu_nn, hη0]
    calc c' ^ (-(1 / 18 : ℝ))
        = (c' ^ (-(1 / 3 : ℝ))) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul hc'_pos.le]; norm_num
      _ ≤ E_b ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hc_m13_pos.le h1 (by norm_num)
  have hε_le_Lc : tipEps c' ≤ L_c := by
    unfold tipEps
    exact (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc_m13_le_Lc
  have huAiry_abs : |uAiry c' T| ≤ M_a := by
    have htri : |uAiry c' T| ≤ |uAiry c' T - airyZero 1| + |airyZero 1| := by
      simpa only [sub_add_cancel] using abs_add_le (uAiry c' T - airyZero 1) (airyZero 1)
    dsimp [M_a]; linarith only [htri, hdu_le_q]
  have hc23_Tpos : (M_a + 1) / (betaTip * xiStar) ≤ c' ^ ((2 : ℝ) / 3) := by
    calc (M_a + 1) / (betaTip * xiStar)
        = (c_Tpos) ^ ((2 : ℝ) / 3) := by
            dsimp [c_Tpos]; rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ c' ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hc'_Tpos (by norm_num)
  have hT_pos : 0 < T := by
    by_contra hle
    push Not at hle
    have hsq0 : √(3 * T / c') = 0 :=
      Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) hc'_pos.le)
    have hu_val : uAiry c' T = (betaTip * xiStar) * c' ^ ((2 : ℝ) / 3) := by
      unfold uAiry; rw [hsq0]; ring
    have hu_big : M_a + 1 ≤ uAiry c' T := by
      rw [hu_val]
      have hbx : 0 < betaTip * xiStar := mul_pos hb_pos hξ_pos
      calc M_a + 1 = (betaTip * xiStar) * ((M_a + 1) / (betaTip * xiStar)) :=
            (mul_div_cancel₀ _ hbx.ne').symm
        _ ≤ (betaTip * xiStar) * c' ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hc23_Tpos hbx.le
    have hu_hi := (abs_le.mp huAiry_abs).2
    linarith only [hu_big, hu_hi]
  have hc23_Tch :
      max (M_a / (betaTip * quantLangerR)) (max C_uT ((M_a + 2) / (2 * b_V ^ 2))) ≤
        c' ^ ((2 : ℝ) / 3) := by
    calc max (M_a / (betaTip * quantLangerR)) (max C_uT ((M_a + 2) / (2 * b_V ^ 2)))
        = c_Tchart ^ ((2 : ℝ) / 3) := by
            dsimp [c_Tchart]; rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ c' ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hc'_Tch (by norm_num)
  have hc_mul_ε : c' ^ ((2 : ℝ) / 3) * tipEps c' = 1 := by
    unfold tipEps; rw [← Real.rpow_add hc'_pos]; norm_num
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'_pos
  have hu_in_R : tipEps c' * (|uAiry c' T| / betaTip) ≤ quantLangerR := by
    have h1 : M_a / (betaTip * quantLangerR) ≤ c' ^ ((2 : ℝ) / 3) :=
      (le_max_left _ _).trans hc23_Tch
    have h2 : tipEps c' * (M_a / (betaTip * quantLangerR)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
      rw [hc_mul_ε, mul_comm] at hm
      exact hm
    have h3 : tipEps c' * (M_a / betaTip) ≤ quantLangerR := by
      have hm := mul_le_mul_of_nonneg_right h2 hr_φ_pos.le
      have hid : tipEps c' * (M_a / (betaTip * quantLangerR)) * quantLangerR =
          tipEps c' * (M_a / betaTip) := by field_simp [hb_pos.ne', hr_φ_pos.ne']
      rwa [hid, one_mul] at hm
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huAiry_abs hb_pos.le)
      hε_pos.le).trans h3
  obtain ⟨hΔ_uT, huT_err_raw⟩ := chartUT_sub_uAiry_and_delta_eq hc'_pos hT_pos.le hu_in_R
  have huT_err : |chartUT c' T - uAiry c' T| ≤ C_uT * tipEps c' := by
    have hsq : (uAiry c' T) ^ 2 ≤ M_a ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huAiry_abs 2
    refine huT_err_raw.trans ?_
    calc (quantLangerM / betaTip ^ 2) * tipEps c' * (uAiry c' T) ^ 2
        ≤ (quantLangerM / betaTip ^ 2) * tipEps c' * M_a ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C_uT * tipEps c' := by dsimp [C_uT]; ring
  have hCuT_ε_le1 : C_uT * tipEps c' ≤ 1 := by
    have h1 : C_uT ≤ c' ^ ((2 : ℝ) / 3) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hc23_Tch
    have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
    rwa [hc_mul_ε] at hm
  set A : ℝ := chartAC D.r_1 c'
  set ς : ℝ := generalSigma D.p_e c'
  set uT : ℝ := chartUT c' T
  set d : ℝ := max 0 (airyZero 1 - uT)
  set η_tr : ℝ := deltaLobe prob D.r_1 c' g + η
  have huT_abs : |uT| ≤ M_a + 1 := by
    have htri : |uT| ≤ |uT - uAiry c' T| + |uAiry c' T| := by
      simpa only [sub_add_cancel] using abs_add_le (uT - uAiry c' T) (uAiry c' T)
    linarith only [htri, huT_err, hCuT_ε_le1, huAiry_abs]
  have hA2_gt : M_a + 2 ≤ A ^ 2 := by
    have h1 : (M_a + 2) / (2 * b_V ^ 2) ≤ c' ^ ((2 : ℝ) / 3) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hc23_Tch
    have h2bV_pos : 0 < 2 * b_V ^ 2 := by positivity
    rw [show A ^ 2 = 2 * b_V ^ 2 * c' ^ (2 / 3 : ℝ) from chartAC_sq D.r_1 c' hc'_pos.le]
    calc M_a + 2 = (2 * b_V ^ 2) * ((M_a + 2) / (2 * b_V ^ 2)) :=
          (mul_div_cancel₀ _ h2bV_pos.ne').symm
      _ ≤ 2 * b_V ^ 2 * c' ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left h1 h2bV_pos.le
  have hT_int : T < virasoroDeltaChart c' (-(A ^ 2)) := by
    rw [← hΔ_uT]
    have hanti := virasoroDeltaChart_strictAnti hc'_pos
    have hA2_vir : A ^ 2 ≤ virasoroAC c' ^ 2 := chartAC_sq_le_virasoroAC_sq D.hr1_pos hc'_pos.le
    have huT_lo := (abs_le.mp huT_abs).1
    have huT_hi := (abs_le.mp huT_abs).2
    exact hanti (a := -(A ^ 2)) (b := uT)
      ⟨by linarith only [hA2_vir], by linarith only [hA2_gt, hMa_pos, hA2_vir]⟩
      ⟨by linarith only [huT_lo, hA2_gt, hA2_vir], by linarith only [huT_hi, hA2_gt, hA2_vir]⟩
      (by linarith only [huT_lo, hA2_gt])
  obtain ⟨hdl_bd, hDH, hT_lo, _⟩ := hslack hc'_S hη0 hη_le_q hsf hT_int
  have hdl_nn : 0 ≤ deltaLobe prob D.r_1 c' g := deltaLobe_nonneg' D hc'_c₀ hsf.2.1
  have hc13_A : max (2 / (√2 * b_V)) (√2 * b_V) ≤ c' ^ (1 / 3 : ℝ) := by
    calc max (2 / (√2 * b_V)) (√2 * b_V)
        = c_A1 ^ (1 / 3 : ℝ) := by
            dsimp [c_A1]; rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ c' ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_A1 (by norm_num)
  have hA_ge2 : 2 ≤ A := by
    have h1 : 2 / (√2 * b_V) ≤ c' ^ (1 / 3 : ℝ) := (le_max_left _ _).trans hc13_A
    dsimp [A]; unfold chartAC; change 2 ≤ (√2 * b_V) * c' ^ (1 / 3 : ℝ)
    calc (2 : ℝ) = (√2 * b_V) * (2 / (√2 * b_V)) := (mul_div_cancel₀ _ hsq2bV_pos.ne').symm
      _ ≤ (√2 * b_V) * c' ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 hsq2bV_pos.le
  have hA_le_c : A ≤ c' := by
    have h1 : √2 * b_V ≤ c' ^ (1 / 3 : ℝ) := (le_max_right _ _).trans hc13_A
    calc A = (√2 * b_V) * c' ^ (1 / 3 : ℝ) := by dsimp [A]; unfold chartAC; rfl
      _ ≤ c' ^ (1 / 3 : ℝ) * c' ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc'_pos.le _)
      _ = c' ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hc'_pos]; norm_num
      _ ≤ c' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)
      _ = c' := Real.rpow_one c'
  have hA_pos : 0 < A := by linarith only [hA_ge2]
  have hlogA_le : Real.log A ≤ Real.log c' := Real.log_le_log hA_pos hA_le_c
  have hς_pos : 0 < ς := by
    dsimp [ς]; unfold generalSigma
    exact mul_pos (mul_pos hC₁_pos hc_m13_pos) (lt_of_lt_of_le zero_lt_one hlog_ge1)
  have hd_nn : 0 ≤ d := le_max_left _ _
  have hηtr_nn : 0 ≤ η_tr := add_nonneg hdl_nn hη0
  have ha1_sub_d : airyZero 1 - d ≤ uT := by
    have : airyZero 1 - uT ≤ d := le_max_right _ _
    linarith only [this]
  have hΔ_pos : 0 < quantAiryDelta A ς :=
    lt_of_lt_of_le (by positivity : 0 < 4 * ς) (le_max_left _ _)
  have hE_airy_pos : 0 < quantAiryEps A ς d η_tr := by
    unfold quantAiryEps; linarith only [hΔ_pos, hd_nn, hηtr_nn]
  have hΔ_le : quantAiryDelta A ς ≤ C_Δ * L_c := by
    refine max_le ?_ ?_
    · have h4ς : 4 * ς = (4 * C₁) * L_c := by dsimp [ς, L_c, C₁]; unfold generalSigma; ring
      rw [h4ς]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hLc_pos.le
    · have hinvA : A⁻¹ = (√2 * b_V)⁻¹ * c' ^ (-(1 / 3 : ℝ)) := by
        dsimp [A, b_V]; unfold chartAC
        rw [mul_inv, ← Real.rpow_neg hc'_pos.le]
      have h1 : 40 * π * Real.log A / A ≤ (40 * π / (√2 * b_V)) * L_c := by
        rw [div_eq_mul_inv, hinvA]
        calc 40 * π * Real.log A * ((√2 * b_V)⁻¹ * c' ^ (-(1 / 3 : ℝ)))
            ≤ 40 * π * Real.log c' * ((√2 * b_V)⁻¹ * c' ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogA_le (by positivity [Real.pi_pos])) (by positivity)
          _ = (40 * π / (√2 * b_V)) * L_c := by dsimp [L_c]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hLc_pos.le)
  have hd_le : d ≤ |uAiry c' T - airyZero 1| + C_uT * L_c := by
    refine max_le (by positivity) ?_
    have h1 : airyZero 1 - uAiry c' T ≤ |uAiry c' T - airyZero 1| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : uAiry c' T - uT ≤ C_uT * tipEps c' := by
      rw [abs_sub_comm] at huT_err; exact (le_abs_self _).trans huT_err
    have h3 : C_uT * tipEps c' ≤ C_uT * L_c :=
      mul_le_mul_of_nonneg_left hε_le_Lc hCuT_pos.le
    linarith only [h1, h2, h3]
  have hdl_le_Lc : deltaLobe prob D.r_1 c' g ≤ (C_gap / κ_gap) * L_c := by
    have hκc_pos : 0 < κ_gap * c' := mul_pos hκ_gap hc'_pos
    have hexp_ge : κ_gap * c' ≤ Real.exp (κ_gap * c') := by
      have := Real.add_one_le_exp (κ_gap * c'); linarith only [this]
    have hexp_neg : Real.exp (-κ_gap * c') ≤ (κ_gap * c')⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ hκc_pos hexp_ge
    have hc_inv_le : c'⁻¹ ≤ c' ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)
    calc deltaLobe prob D.r_1 c' g
        ≤ C_gap * Real.exp (-κ_gap * c') := hdl_bd
      _ ≤ C_gap * (κ_gap * c')⁻¹ := mul_le_mul_of_nonneg_left hexp_neg hC_gap.le
      _ = (C_gap / κ_gap) * c'⁻¹ := by rw [mul_inv]; ring
      _ ≤ (C_gap / κ_gap) * c' ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_inv_le (by positivity)
      _ ≤ (C_gap / κ_gap) * L_c := mul_le_mul_of_nonneg_left hc_m13_le_Lc (by positivity)
  have hE_airy_le : quantAiryEps A ς d η_tr ≤ C_E * E_b := by
    unfold quantAiryEps
    change quantAiryDelta A ς + d + (deltaLobe prob D.r_1 c' g + η) ≤
      (C_Δ + C_uT + C_gap / κ_gap + 1) * (L_c + |uAiry c' T - airyZero 1| + η)
    have hpos_sum : 0 ≤ C_Δ + C_uT + C_gap / κ_gap := by positivity
    nlinarith only [hΔ_le, hd_le, hdl_le_Lc, hLc_pos, hdu_nn, hη0, hpos_sum]
  have hvac_bd :
      |(prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| ≤
        |∫ x in (-(A ^ 2))..(A ^ 2), (psiTilde prob c' g (x : ℂ)).re| + C_vac * E_b := by
    obtain ⟨hg, hM_pos, hvac_hi_raw, htail⟩ := hsf
    have hA2_nn : 0 ≤ A ^ 2 := sq_nonneg A
    have hA2_vir : A ^ 2 ≤ virasoroAC c' ^ 2 := chartAC_sq_le_virasoroAC_sq D.hr1_pos hc'_pos.le
    have hre_eq := psiTilde_re_integral_eq prob hc'_pos hg (a := -(A ^ 2)) (b := A ^ 2)
      (by linarith only [hA2_vir]) hA2_vir (by linarith only [hA2_nn])
    set t_lo := virasoroDeltaChart c' (A ^ 2)
    set t_hi := virasoroDeltaChart c' (-(A ^ 2))
    have ht_lo_pos : 0 < t_lo := virasoroDeltaChart_pos hc'_pos
      (chart_real_abs_le_virasoro D.hr1_pos hc'_pos (by rw [abs_of_nonneg hA2_nn]))
    have ht_lo_hi : t_lo ≤ t_hi := (hT_lo.trans hT_int).le
    have ht_hi_nn : 0 ≤ t_hi := ht_lo_pos.le.trans ht_lo_hi
    have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c' / 12) t := fun {t} ht =>
      D.cardyV_nonneg hc'_c₀ ht
    have hgv_int : IntegrableOn (fun t => g t * prob.cardyV (c' / 12) t) (Ioi 0) :=
      hg.int_cardy.norm.mono'
        (((hg.cont.mul (continuous_cardyV prob (c' / 12)).continuousOn).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
    have hsplit1 : ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t =
        (∫ t in (0 : ℝ)..t_hi, g t * prob.cardyV (c' / 12) t) +
        ∫ t in Ioi t_hi, g t * prob.cardyV (c' / 12) t := by
      rw [intervalIntegral.integral_of_le ht_hi_nn, ← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hgv_int.mono_set Ioc_subset_Ioi_self)
        (hgv_int.mono_set (Ioi_subset_Ioi ht_hi_nn)), Ioc_union_Ioi_eq_Ioi ht_hi_nn]
    have hsplit2 : ∫ t in (0 : ℝ)..t_hi, g t * prob.cardyV (c' / 12) t =
        (∫ t in (0 : ℝ)..t_lo, g t * prob.cardyV (c' / 12) t) +
        ∫ t in t_lo..t_hi, g t * prob.cardyV (c' / 12) t := by
      have hcont : ContinuousOn (fun t => g t * prob.cardyV (c' / 12) t) (Ici 0) :=
        hg.cont.mul (continuous_cardyV prob (c' / 12)).continuousOn
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht_lo_pos.le)
        ((hcont.mono (fun t (ht : t ∈ Set.Icc (_ : ℝ) _) => ht_lo_pos.le.trans ht.1)).intervalIntegrable_of_Icc
          (μ := volume) ht_lo_hi)).symm
    have htail_nn : 0 ≤ ∫ t in Ioi t_hi, g t * prob.cardyV (c' / 12) t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (htail t (hT_int.le.trans (mem_Ioi.mp ht).le))
          (hV_nn (ht_hi_nn.trans (mem_Ioi.mp ht).le))
    have h_lobe_bd : -(prob.cardyNorm (c' / 12) g * deltaLobe prob D.r_1 c' g) ≤
        ∫ t in (0 : ℝ)..t_lo, g t * prob.cardyV (c' / 12) t := by
      have hlobe_eq : ∫ t in (0 : ℝ)..t_lo, |g t| * prob.cardyV (c' / 12) t =
          prob.cardyNorm (c' / 12) g * deltaLobe prob D.r_1 c' g := by
        rw [deltaLobe, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      have hcont1 : ContinuousOn (fun t => -(g t * prob.cardyV (c' / 12) t)) (Icc 0 t_lo) :=
        ((hg.cont.mul (continuous_cardyV prob (c' / 12)).continuousOn).mono Icc_subset_Ici_self).neg
      have hcont2 : ContinuousOn (fun t => |g t| * prob.cardyV (c' / 12) t) (Icc 0 t_lo) :=
        (hg.cont.abs.mul (continuous_cardyV prob (c' / 12)).continuousOn).mono Icc_subset_Ici_self
      have hm := intervalIntegral.integral_mono_on ht_lo_pos.le
        (hcont1.intervalIntegrable_of_Icc (μ := volume) ht_lo_pos.le)
        (hcont2.intervalIntegrable_of_Icc (μ := volume) ht_lo_pos.le) fun t ht => by
          calc -(g t * prob.cardyV (c' / 12) t) = (-g t) * prob.cardyV (c' / 12) t := by ring
            _ ≤ |g t| * prob.cardyV (c' / 12) t :=
                mul_le_mul_of_nonneg_right (neg_le_abs _) (hV_nn ht.1)
      rw [intervalIntegral.integral_neg, hlobe_eq] at hm
      linarith only [hm]
    have hv_lo : (∫ x in (-(A ^ 2))..(A ^ 2), (psiTilde prob c' g (x : ℂ)).re) -
        deltaLobe prob D.r_1 c' g ≤
        (prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t := by
      have h_int_ineq : (∫ t in t_lo..t_hi, g t * prob.cardyV (c' / 12) t) -
          prob.cardyNorm (c' / 12) g * deltaLobe prob D.r_1 c' g ≤
          ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t := by
        linarith only [hsplit1, hsplit2, htail_nn, h_lobe_bd]
      have hmul := mul_le_mul_of_nonneg_left h_int_ineq (inv_nonneg.mpr hM_pos.le)
      have hid : (prob.cardyNorm (c' / 12) g)⁻¹ *
          ((∫ t in t_lo..t_hi, g t * prob.cardyV (c' / 12) t) -
            prob.cardyNorm (c' / 12) g * deltaLobe prob D.r_1 c' g) =
          (prob.cardyNorm (c' / 12) g)⁻¹ * (∫ t in t_lo..t_hi, g t * prob.cardyV (c' / 12) t) -
            deltaLobe prob D.r_1 c' g := by
        field_simp [hM_pos.ne']
      rw [hid, ← hre_eq] at hmul
      exact hmul
    have hv_hi : (prob.cardyNorm (c' / 12) g)⁻¹ *
        ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t ≤ η := by
      have hmul := mul_le_mul_of_nonneg_left hvac_hi_raw (inv_nonneg.mpr hM_pos.le)
      have hid : (prob.cardyNorm (c' / 12) g)⁻¹ * (η * prob.cardyNorm (c' / 12) g) = η := by
        field_simp [hM_pos.ne']
      rwa [hid] at hmul
    have hre_abs_lo := neg_abs_le (∫ x in (-(A ^ 2))..(A ^ 2), (psiTilde prob c' g (x : ℂ)).re)
    have hre_abs_hi := abs_nonneg (∫ x in (-(A ^ 2))..(A ^ 2), (psiTilde prob c' g (x : ℂ)).re)
    have hdl_η_le : deltaLobe prob D.r_1 c' g + η ≤ C_vac * E_b := by
      change deltaLobe prob D.r_1 c' g + η ≤
        (C_gap / κ_gap + 1) * (L_c + |uAiry c' T - airyZero 1| + η)
      have h1 : 0 ≤ C_gap / κ_gap := by positivity
      nlinarith only [hdl_le_Lc, hLc_pos, hdu_nn, hη0, h1]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hv_lo, hre_abs_lo, hdl_nn, hη0, hdl_η_le]
    · linarith only [hv_hi, hre_abs_hi, hdl_nn, hdl_η_le]
  exact ⟨hT_pos, hEb_pos, hc18_le, hA_ge2, hς_pos.le, hd_nn, hηtr_nn, ha1_sub_d, hDH,
    hE_airy_pos, hE_airy_le, hvac_bd⟩

/-! ### Section 2: Headline: Quantitative `bl:norm`(b) for the Langer `s`-Density `psiTildeS` -/

/-- **Quantitative Lemma BL-N (`bl:norm`(b), `blowup_limit.tex`) at `m₀ = 1`,
`N = Ai`, in the Langer `s`-chart (`psiTildeS prob c' g` vs `phiStar`).**

Quantitative counterpart of `Blowup.airy_blnorm_s` at fixed `(prob, D)`:
1. **Window `L¹(ℝ)` and normalised vacuum integral rates**: there exist `(c₀, ε₀, C_L1)` depending
   **only on `(prob, D)`** such that for all `c' ≥ c₀`, `η ≥ 0`, `IsSlackFeasible prob (c'/12) T η g`,
   and `E_c := quantBlnormEps c' T η ≤ ε₀`, both the zero-extended `L¹(ℝ)` distance between
   `psiTildeS prob c' g` and `phiStar` and the normalised vacuum integral
   `|M[g]⁻¹ ∫₀^∞ g V|` are `≤ C_L1 * E_c^{1/6}`.
2. **Compact `C¹` and `iteratedDeriv k` rates**: for every `R > 0`, there exist `(c_R, ε_R, C_R)`
   depending **only on `(prob, D, R)`** such that on `closedBall 0 R`, `psiTildeS - phiStar`, its
   first derivative, and its `k`-th derivative (`k! * C_R`) are bounded by `O_R(E_c^{1/6})`. -/
theorem airy_blnorm_s_quant_chart {prob : FixedWeightProblem} (D : UniformPropositionPData prob) :
    (∃ (c₀ ε₀ C_L1 : ℝ),
      max (Real.exp 1) D.c₀ ≤ c₀ ∧ 0 < ε₀ ∧ 0 < C_L1 ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ},
        c₀ ≤ c' → 0 ≤ η →
        IsSlackFeasible prob (c' / 12) T η g →
        quantBlnormEps c' T η ≤ ε₀ →
        (∫ s : ℝ,
          ‖(Icc (-(chartAC D.r_1 c' ^ 2 / betaTip)) (chartAC D.r_1 c' ^ 2 / betaTip)).indicator
            (fun t : ℝ => psiTildeS prob c' g (t : ℂ)) s - phiStar (s : ℂ)‖) ≤
          C_L1 * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
        |(prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| ≤
          C_L1 * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) ∧
    (∀ {R : ℝ}, 0 < R →
      ∃ (c_R ε_R C_R : ℝ),
        max (Real.exp 1) D.c₀ ≤ c_R ∧ 0 < ε_R ∧ 0 < C_R ∧
        ∀ {c' T η : ℝ} {g : ℝ → ℝ},
          c_R ≤ c' → 0 ≤ η →
          IsSlackFeasible prob (c' / 12) T η g →
          quantBlnormEps c' T η ≤ ε_R →
          ∀ z ∈ closedBall (0 : ℂ) R,
            ‖psiTildeS prob c' g z - phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ‖deriv (psiTildeS prob c' g) z - deriv phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ∀ k : ℕ, ‖iteratedDeriv k (fun w => psiTildeS prob c' g w - phiStar w) z‖ ≤
              (k.factorial : ℝ) * C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) := by
  obtain ⟨c_setup, C₀, C_E, C_vac, hc_setup, hC₀, hCE_pos, hCvac_pos, hsetup⟩ :=
    blnorm_slack_chart_setup D
  obtain ⟨ε_u, _, C_L1_u, hε_u_pos, _, hCL1_u_pos, h_l1_u, h_sup_u⟩ :=
    airy_densityHyp_rates hC₀
  have hb_pos : 0 < betaTip := betaTip_pos
  refine ⟨?_, ?_⟩
  · set ε₀ : ℝ := min (1 / 4) (ε_u / C_E)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hε_u_pos hCE_pos)
    set C_L1 : ℝ := C_L1_u * C_E ^ (1 / 6 : ℝ) + C_vac
    have hCL1_pos : 0 < C_L1 := by dsimp [C_L1]; positivity
    refine ⟨c_setup, ε₀, C_L1, hc_setup, hε₀_pos, hCL1_pos, ?_⟩
    intro c' T η g hc' hη0 hsf hEb_le
    have hEb_q : quantBlnormEps c' T η ≤ 1 / 4 := hEb_le.trans (min_le_left _ _)
    have hEb_u : quantBlnormEps c' T η ≤ ε_u / C_E := hEb_le.trans (min_le_right _ _)
    obtain ⟨_, hEb_pos, _, hA2, hς0, hd0, hηtr0, ha1_d, hDH, hEa_pos, hEa_le_CE, hvac_bd⟩ :=
      hsetup hc' hη0 hsf hEb_q
    have hEa_le_εu : quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
        (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η) ≤ ε_u :=
      hEa_le_CE.trans ((mul_le_mul_of_nonneg_left hEb_u hCE_pos.le).trans_eq
        (mul_div_cancel₀ _ hCE_pos.ne'))
    obtain ⟨_, hl1_u_bd, hre_u_bd⟩ :=
      h_l1_u hA2 hς0 hd0 hηtr0 hDH ha1_d hEa_pos hEa_le_εu
    have hEa_sixth :
        (quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
          (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η)) ^ (1 / 6 : ℝ) ≤
          C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (C_E * quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEa_pos.le hEa_le_CE (by norm_num)
        _ = C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.mul_rpow hCE_pos.le hEb_pos.le
    have hcov_L1 :
        (∫ s : ℝ,
          ‖(Icc (-(chartAC D.r_1 c' ^ 2 / betaTip)) (chartAC D.r_1 c' ^ 2 / betaTip)).indicator
            (fun t : ℝ => psiTildeS prob c' g (t : ℂ)) s - phiStar (s : ℂ)‖) =
        ∫ u : ℝ,
          ‖(Icc (-(chartAC D.r_1 c' ^ 2)) (chartAC D.r_1 c' ^ 2)).indicator
            (fun t : ℝ => psiTilde prob c' g (t : ℂ)) u - airyProfile (u : ℂ)‖ := by
      set A2 : ℝ := chartAC D.r_1 c' ^ 2
      let errU : ℝ → ℝ := fun u =>
        ‖(Icc (-A2) A2).indicator (fun t : ℝ => psiTilde prob c' g (t : ℂ)) u - airyProfile (u : ℂ)‖
      have hpt : ∀ s : ℝ,
          ‖(Icc (-(A2 / betaTip)) (A2 / betaTip)).indicator
            (fun t : ℝ => psiTildeS prob c' g (t : ℂ)) s - phiStar (s : ℂ)‖ =
          betaTip * errU (-betaTip * s) := fun s => by
        have hmem_iff : s ∈ Icc (-(A2 / betaTip)) (A2 / betaTip) ↔ (-betaTip * s) ∈ Icc (-A2) A2 := by
          rw [mem_Icc, mem_Icc]
          constructor <;> intro ⟨h1, h2⟩
          · have m1 := mul_le_mul_of_nonneg_left h1 hb_pos.le
            have m2 := mul_le_mul_of_nonneg_left h2 hb_pos.le
            have e1 : betaTip * -(A2 / betaTip) = -A2 := by field_simp [hb_pos.ne']
            have e2 : betaTip * (A2 / betaTip) = A2 := by field_simp [hb_pos.ne']
            rw [e1] at m1; rw [e2] at m2
            exact ⟨by linarith only [m2], by linarith only [m1]⟩
          · rw [← neg_div, div_le_iff₀ hb_pos, le_div_iff₀ hb_pos]
            exact ⟨by linarith only [h2], by linarith only [h1]⟩
        rw [← normProfileS_airyExtremal_eq_phiStar_pt]
        unfold normProfileS
        rw [show normProfile airyExtremal = airyProfile from rfl]
        have hcast : -(betaTip : ℂ) * (s : ℂ) = (((-betaTip * s : ℝ)) : ℂ) := by push_cast; ring
        by_cases hs : s ∈ Icc (-(A2 / betaTip)) (A2 / betaTip)
        · have hu : (-betaTip * s) ∈ Icc (-A2) A2 := hmem_iff.mp hs
          simp only [errU, indicator_of_mem hs, indicator_of_mem hu, psiTildeS, hcast]
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
        · have hu : (-betaTip * s) ∉ Icc (-A2) A2 := fun h => hs (hmem_iff.mpr h)
          simp only [errU, indicator_of_notMem hs, indicator_of_notMem hu, zero_sub, hcast,
            norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
      simp_rw [hpt]
      rw [integral_const_mul, Measure.integral_comp_mul_left errU (-betaTip),
        abs_inv, abs_neg, abs_of_pos hb_pos, smul_eq_mul]
      field_simp [hb_pos.ne']
      rfl
    have hEb_le1 : quantBlnormEps c' T η ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc quantBlnormEps c' T η = (quantBlnormEps c' T η) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hEb_pos (hEb_q.trans (by norm_num)) (by norm_num)
    have hl1_s : (∫ s : ℝ,
        ‖(Icc (-(chartAC D.r_1 c' ^ 2 / betaTip)) (chartAC D.r_1 c' ^ 2 / betaTip)).indicator
          (fun t : ℝ => psiTildeS prob c' g (t : ℂ)) s - phiStar (s : ℂ)‖) ≤
        C_L1 * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      rw [hcov_L1]
      have hm := hl1_u_bd.trans (mul_le_mul_of_nonneg_left hEa_sixth hCL1_u_pos.le)
      have hpos : 0 ≤ C_vac * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by positivity
      dsimp only [C_L1]
      linarith only [hm, hpos]
    have hvac_s : |(prob.cardyNorm (c' / 12) g)⁻¹ *
        ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| ≤
        C_L1 * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hm1 := hre_u_bd.trans (mul_le_mul_of_nonneg_left hEa_sixth hCL1_u_pos.le)
      have hm2 := mul_le_mul_of_nonneg_left hEb_le1 hCvac_pos.le
      dsimp only [C_L1]
      linarith only [hvac_bd, hm1, hm2]
    exact ⟨hl1_s, hvac_s⟩
  · intro R hR_pos
    set R₁ : ℝ := max 1 (betaTip * (R + 2))
    have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
    obtain ⟨ε₁_u, C_sup_u, hε₁_pos, hCsup_pos, h_c1_u⟩ := h_sup_u hR₁_ge1
    set b_V : ℝ := chartBV D.r_1
    have hbV_pos : 0 < b_V := chartBV_pos D.hr1_pos
    set c_R : ℝ := max c_setup ((R₁ / (2 * b_V ^ 2)) ^ (3 / 2 : ℝ))
    have hc_R_ge : max (Real.exp 1) D.c₀ ≤ c_R := hc_setup.trans (le_max_left _ _)
    set ε_R : ℝ := min (1 / 4) (ε₁_u / C_E)
    have hε_R_pos : 0 < ε_R := lt_min (by norm_num) (div_pos hε₁_pos hCE_pos)
    set C_R : ℝ := betaTip * C_sup_u * C_E ^ (1 / 6 : ℝ)
    have hC_R_pos : 0 < C_R := by dsimp [C_R]; positivity
    refine ⟨c_R, ε_R, C_R, hc_R_ge, hε_R_pos, hC_R_pos, ?_⟩
    intro c' T η g hc' hη0 hsf hEb_le z hz
    have hc'_setup : c_setup ≤ c' := (le_max_left _ _).trans hc'
    have hc'_R1 : (R₁ / (2 * b_V ^ 2)) ^ (3 / 2 : ℝ) ≤ c' := (le_max_right _ _).trans hc'
    have hEb_q : quantBlnormEps c' T η ≤ 1 / 4 := hEb_le.trans (min_le_left _ _)
    have hEb_u1 : quantBlnormEps c' T η ≤ ε₁_u / C_E := hEb_le.trans (min_le_right _ _)
    obtain ⟨_, hEb_pos, _, hA2, hς0, hd0, hηtr0, ha1_d, hDH, hEa_pos, hEa_le_CE, _⟩ :=
      hsetup hc'_setup hη0 hsf hEb_q
    have hc'_pos : 0 < c' := lt_of_lt_of_le (Real.exp_pos 1)
      (((le_max_left _ _).trans hc_setup).trans hc'_setup)
    have hR₁_le_A2 : R₁ ≤ chartAC D.r_1 c' ^ 2 := by
      have h2bV_pos : 0 < 2 * b_V ^ 2 := by positivity
      have hc23 : R₁ / (2 * b_V ^ 2) ≤ c' ^ (2 / 3 : ℝ) := by
        calc R₁ / (2 * b_V ^ 2)
            = ((R₁ / (2 * b_V ^ 2)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ c' ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_R1 (by norm_num)
      rw [chartAC_sq D.r_1 c' hc'_pos.le]
      calc R₁ = (2 * b_V ^ 2) * (R₁ / (2 * b_V ^ 2)) := (mul_div_cancel₀ _ h2bV_pos.ne').symm
        _ ≤ 2 * b_V ^ 2 * c' ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hc23 h2bV_pos.le
    have hEa_le_ε1 : quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
        (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η) ≤ ε₁_u :=
      hEa_le_CE.trans ((mul_le_mul_of_nonneg_left hEb_u1 hCE_pos.le).trans_eq
        (mul_div_cancel₀ _ hCE_pos.ne'))
    have hEa_sixth :
        (quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
          (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η)) ^ (1 / 6 : ℝ) ≤
          C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (C_E * quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEa_pos.le hEa_le_CE (by norm_num)
        _ = C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.mul_rpow hCE_pos.le hEb_pos.le
    have hmap_R1 : ∀ w : ℂ, ‖w‖ ≤ R + 2 → -(betaTip : ℂ) * w ∈ closedBall (0 : ℂ) R₁ :=
      fun w hw => by
        rw [mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hb_pos]
        exact (mul_le_mul_of_nonneg_left hw hb_pos.le).trans (le_max_right _ _)
    have hpsiS_diff : ∀ w : ℂ, ‖w‖ ≤ R + 2 → DifferentiableAt ℂ (psiTildeS prob c' g) w :=
      fun w hw => by
        unfold psiTildeS
        have hu_A2 : -(betaTip : ℂ) * w ∈ closedBall (0 : ℂ) (chartAC D.r_1 c' ^ 2) :=
          closedBall_subset_closedBall hR₁_le_A2 (hmap_R1 w hw)
        exact ((hDH.analytic _ hu_A2).differentiableAt.comp w
          (differentiableAt_id.const_mul _)).const_mul _
    let h_err : ℂ → ℂ := fun w => psiTildeS prob c' g w - phiStar w
    have hh_diff : DifferentiableOn ℂ h_err (ball (0 : ℂ) (R + 2)) := fun w hw =>
      ((hpsiS_diff w (mem_ball_zero_iff.mp hw).le).sub
        (differentiable_phiStar_all w)).differentiableWithinAt
    have hh_sup : ∀ w ∈ closedBall (0 : ℂ) (R + 1),
        ‖h_err w‖ ≤ C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := fun w hw => by
      have hwn : ‖w‖ ≤ R + 2 := by
        have := mem_closedBall_zero_iff.mp hw; linarith only [this]
      have hu_R1 := hmap_R1 w hwn
      have h_u := (h_c1_u hA2 hς0 hd0 hηtr0 hDH ha1_d hEa_pos hEa_le_ε1
        (-(betaTip : ℂ) * w) hu_R1).1
      have hid : h_err w = (betaTip : ℂ) *
          (psiTilde prob c' g (-(betaTip : ℂ) * w) - airyProfile (-(betaTip : ℂ) * w)) := by
        dsimp [h_err]
        rw [← normProfileS_airyExtremal_eq_phiStar_pt]
        unfold psiTildeS normProfileS
        rw [show normProfile airyExtremal = airyProfile from rfl]
        ring
      rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
      calc betaTip * ‖psiTilde prob c' g (-(betaTip : ℂ) * w) - airyProfile (-(betaTip : ℂ) * w)‖
          ≤ betaTip * (C_sup_u * (C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ))) :=
            mul_le_mul_of_nonneg_left (h_u.trans (mul_le_mul_of_nonneg_left hEa_sixth hCsup_pos.le))
              hb_pos.le
        _ = C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by dsimp [C_R]; ring
    obtain ⟨h0, hd1, hdk⟩ := cauchy_all_derivs_of_sup_ball hh_diff hh_sup hz
    have hzn : ‖z‖ ≤ R + 2 := by
      have := mem_closedBall_zero_iff.mp hz; linarith only [this]
    have hderiv_eq : deriv h_err z = deriv (psiTildeS prob c' g) z - deriv phiStar z :=
      ((hpsiS_diff z hzn).hasDerivAt.sub (differentiable_phiStar_all z).hasDerivAt).deriv
    rw [hderiv_eq] at hd1
    exact ⟨h0, hd1, fun k => (hdk k).trans_eq (by ring)⟩

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_blnorm_s_quant_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_s_quant_chart

end FormalResearch.ModularBootstrap.Rigidity
