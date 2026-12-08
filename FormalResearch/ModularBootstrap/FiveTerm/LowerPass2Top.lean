module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerPass2Window
public import FormalResearch.ModularBootstrap.FiveTerm.LowerGoodArea
public import FormalResearch.ModularBootstrap.FixedWeightBand.NearThresholdBootstrap
public import FormalResearch.SignUncertainty.AiryEtaUnfold
public import FormalResearch.SignUncertainty.CtDyadicGReg

/-!
# Top-Scale Two-Moment Bounds for `ctl:pass2` (`LowerPass2Top`)

Proves the sign-free top-scale arc-mass and second-moment bounds on
`airyGReg (psiTilde prob c g) A` at the top scale
`R_J = A^2 ∈ [pass2ScaleLoW Q ^ 2 * c^{2/3}, pass2ScaleHiW Q ^ 2 * c^{2/3} - 1]`,
parametrised over `(prob : FixedWeightProblem) (Q : LemmaQData prob)` and any upper threshold
offset `M : ℝ` (`T ≤ ξ̄ c + A_opt c^{1/3} + M`, with no sign assumption on `c₀*` or `u_T - a₁`):

* `fixedWeight_top_moments`: `B₁(R_J) + B₂(R_J) ≤ K c^{-1/3}` from
  `FixedWeightBand.fixedWeight_nearThreshold_band_moments_of_upper` (`teb:bootstrap` (6));
* `virasoro_top_moments_of_upper` and `virasoro_top_moments`: re-derived from
  `fixedWeight_top_moments` via the scale-transfer lemma `band_moments_transfer`;
* `top_arcMass_le_gen` and `top_secondMoment_le_gen`: sign-free arc-mass and second-moment bounds
  (dropping `ha1_uT`, using `T ≤ Δ(-virasoroAThr)` and `UT_between` directly);
* `fixedWeight_pass2_top_data` (and `virasoro_pass2_top_data_of_upper`, `virasoro_pass2_top_data`):
  bundled top-scale output consumed by `LowerPass2Main`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special
open FormalResearch.TwoEdgeBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty

/-! ### 0. Top-scale dimensionless widths -/

/-- General fixed-weight dimensionless lower scale `b_lo := (95/100) * Q.bvChoice`. -/
noncomputable def pass2ScaleLoW {prob : FixedWeightProblem} (Q : LemmaQData prob) : ℝ :=
  (95 / 100 : ℝ) * Q.bvChoice

/-- General fixed-weight dimensionless upper scale `b_hi := √2 * Q.bvChoice`. -/
noncomputable def pass2ScaleHiW {prob : FixedWeightProblem} (Q : LemmaQData prob) : ℝ :=
  Real.sqrt 2 * Q.bvChoice

lemma pass2ScaleLoW_pos {prob : FixedWeightProblem} (Q : LemmaQData prob) : 0 < pass2ScaleLoW Q := by
  unfold pass2ScaleLoW; have := Q.bvChoice_pos; positivity

lemma pass2ScaleLoW_le_choice {prob : FixedWeightProblem} (Q : LemmaQData prob) :
    pass2ScaleLoW Q ≤ Q.bvChoice := by
  unfold pass2ScaleLoW; have := Q.bvChoice_pos; linarith

lemma pass2ScaleLoW_le_hi {prob : FixedWeightProblem} (Q : LemmaQData prob) :
    pass2ScaleLoW Q ≤ pass2ScaleHiW Q := by
  unfold pass2ScaleLoW pass2ScaleHiW
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have := Q.bvChoice_pos
  nlinarith

lemma pass2ScaleHiW_sq {prob : FixedWeightProblem} (Q : LemmaQData prob) :
    pass2ScaleHiW Q ^ 2 = 2 * Q.bvChoice ^ 2 := by
  unfold pass2ScaleHiW; rw [mul_pow, Real.sq_sqrt zero_le_two]

/-- Dimensionless lower scale `b_lo := (95/100) * virasoroBVChoice`. -/
noncomputable def pass2ScaleLo : ℝ := (95 / 100 : ℝ) * virasoroBVChoice

/-- Dimensionless upper scale `b_hi := √2 * virasoroBVChoice`. -/
noncomputable def pass2ScaleHi : ℝ := Real.sqrt 2 * virasoroBVChoice

lemma pass2ScaleLo_pos : 0 < pass2ScaleLo := by
  unfold pass2ScaleLo; have := virasoroBVChoice_pos; positivity

lemma pass2ScaleLo_le_choice : pass2ScaleLo ≤ virasoroBVChoice := by
  unfold pass2ScaleLo; have := virasoroBVChoice_pos; linarith

lemma pass2ScaleLo_le_hi : pass2ScaleLo ≤ pass2ScaleHi := by
  unfold pass2ScaleLo pass2ScaleHi
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have := virasoroBVChoice_pos
  nlinarith

lemma pass2ScaleHi_sq : pass2ScaleHi ^ 2 = 2 * virasoroBVChoice ^ 2 := by
  unfold pass2ScaleHi; rw [mul_pow, Real.sq_sqrt zero_le_two]

/-! ### 1. Sign-free top-scale band moments via `fixedWeight_nearThreshold_band_moments_of_upper` -/

private lemma log_le_inv_alpha_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Real.log c ≤ (1 / α) * c ^ α := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc α)
  rw [Real.log_rpow hc] at h
  have h1 : α * Real.log c ≤ c ^ α := by linarith only [h]
  calc Real.log c = (1 / α) * (α * Real.log c) := by field_simp [hα.ne']
    _ ≤ (1 / α) * c ^ α := by gcongr

/-- **Sign-free top-scale band moments at general fixed weight `(w, Q)` (`teb:bootstrap` (6), `ctl:pass2`)**:
for any `(prob : FixedWeightProblem)`, `(Q : LemmaQData prob)`, and upper threshold offset `M : ℝ`,
every sufficiently large `c` and every weakly feasible test `(T, g)` with
`T ≤ ξ̄ c + A_opt c^{1/3} + M` admits a radius `R` in
`[pass2ScaleLoW Q ^ 2 * c^{2/3}, pass2ScaleHiW Q ^ 2 * c^{2/3} - 1]` with
`bandB1W prob c R T g + bandB2W prob c R g ≤ K c^{-1/3}`. -/
theorem fixedWeight_top_moments (prob : FixedWeightProblem) (Q : LemmaQData prob) (M : ℝ) :
    ∃ K c₀ : ℝ, 0 ≤ K ∧ Q.cQ ≤ c₀ ∧ ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
      ∃ R : ℝ,
        pass2ScaleLoW Q ^ 2 * c ^ (2 / 3 : ℝ) ≤ R ∧
        R + 1 ≤ pass2ScaleHiW Q ^ 2 * c ^ (2 / 3 : ℝ) ∧
        virasoroAThr ≤ R ∧
        bandB1W prob c R T g + bandB2W prob c R g ≤ K * c ^ (-(1 / 3 : ℝ)) := by
  have hb_pos : 0 < pass2ScaleLoW Q := pass2ScaleLoW_pos Q
  have hb_bv : pass2ScaleLoW Q ≤ Q.bV := (pass2ScaleLoW_le_choice Q).trans Q.bvChoice_le
  have hb_scale : 2 * pass2ScaleLoW Q ^ 2 ≤ Q.scaleThresh := by
    have hsq : pass2ScaleLoW Q ^ 2 ≤ Q.bvChoice ^ 2 :=
      pow_le_pow_left₀ hb_pos.le (pass2ScaleLoW_le_choice Q) 2
    exact (by linarith : 2 * pass2ScaleLoW Q ^ 2 ≤ 2 * Q.bvChoice ^ 2).trans Q.bvChoice_scaleCompat
  obtain ⟨_, K_B, _, c_fb, _, hKB, _, hc_fb_Q, hfb⟩ :=
    fixedWeight_nearThreshold_band_moments_of_upper prob Q hb_pos hb_bv hb_scale M
  have hdiff : 0 < pass2ScaleHiW Q ^ 2 - pass2ScaleLoW Q ^ 2 := by
    rw [pass2ScaleHiW_sq Q]; unfold pass2ScaleLoW
    have := sq_pos_of_pos Q.bvChoice_pos
    nlinarith
  have hev : ∀ᶠ c : ℝ in atTop,
      3 ≤ (pass2ScaleHiW Q ^ 2 - pass2ScaleLoW Q ^ 2) * c ^ (2 / 3 : ℝ) ∧ c_fb ≤ c :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop hdiff).eventually_ge_atTop
      3).and (eventually_ge_atTop c_fb)
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨K_B, max c_ev Q.cQ, hKB, le_max_right _ _, fun {c T} hc {g} hg hT_up => ?_⟩
  obtain ⟨hroom, hc_fb⟩ := hc_ev c ((le_max_left _ _).trans hc)
  obtain ⟨_, _, R, hR_lo, hR_ub2, _, hR_thr, hB_le, _⟩ := hfb hc_fb hg hT_up
  refine ⟨R, hR_lo, ?_, hR_thr, hB_le⟩
  linarith

/-- Transfer of the combined band moment `B₁(R) + B₂(R)` between any two radii
`R₁, R₂ ∈ [virasoroAThr, virasoroAC c ^ 2]`:
`B₁(R₂) + B₂(R₂) ≤ max 1 (R₁ / R₂) * (B₁(R₁) + B₂(R₁))`. -/
lemma band_moments_transfer (prob : FixedWeightProblem) {c T R₁ R₂ : ℝ} {g : ℝ → ℝ}
    (hc_pos : 0 < c) (hshift : prob.totalShift ≤ c / 12)
    (hR₁_thr : virasoroAThr ≤ R₁) (hR₁_ub : R₁ ≤ virasoroAC c ^ 2)
    (hR₂_thr : virasoroAThr ≤ R₂) (hR₂_ub : R₂ ≤ virasoroAC c ^ 2)
    (hg : prob.IsWeaklyFeasible (c / 12) T g)
    (hM_pos : 0 < prob.cardyNorm (c / 12) g)
    (hT_lo : virasoroDeltaChart c 0 ≤ T)
    (hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr)) :
    bandB1W prob c R₂ T g + bandB2W prob c R₂ g ≤
      max 1 (R₁ / R₂) * (bandB1W prob c R₁ T g + bandB2W prob c R₁ g) := by
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le virasoroAThr_pos hR₁_thr
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le virasoroAThr_pos hR₂_thr
  set M := prob.cardyNorm (c / 12) g
  set μ : ℝ → ℝ := fun t => M⁻¹ * (g t * prob.cardyV (c / 12) t)
  have hT_pos : 0 < T := by
    have h0 : 0 < virasoroDeltaChart c 0 := by rw [virasoroDeltaChart_zero]; unfold xiBar; have := xiStar_pos; positivity
    exact lt_of_lt_of_le h0 hT_lo
  have hT_le : ∀ {R : ℝ}, virasoroAThr ≤ R → R ≤ virasoroAC c ^ 2 → T ≤ virasoroDeltaChart c (-R) := by
    intro R hR_t hR_u
    have hRp : 0 < R := lt_of_lt_of_le virasoroAThr_pos hR_t
    exact hT_hi.trans ((virasoroDeltaChart_strictAnti hc_pos).antitoneOn
      ⟨by linarith only [hR_u], by linarith only [hRp, sq_nonneg (virasoroAC c)]⟩
      ⟨by linarith only [hR_t, hR_u], by linarith only [virasoroAThr_pos, sq_nonneg (virasoroAC c)]⟩
      (by linarith only [hR_t]))
  have hT_le₁ : T ≤ virasoroDeltaChart c (-R₁) := hT_le hR₁_thr hR₁_ub
  have hT_le₂ : T ≤ virasoroDeltaChart c (-R₂) := hT_le hR₂_thr hR₂_ub
  have hμ_nn : ∀ t, T ≤ t → 0 ≤ μ t := fun t ht =>
    mul_nonneg (inv_nonneg.mpr hM_pos.le)
      (mul_nonneg (hg.2.2.2 t ht) (prob.cardyV_nonneg hshift (lt_of_lt_of_le hT_pos ht).le))
  have hμ_int : IntegrableOn μ (Ioi 0) := by
    have habs : IntegrableOn (fun t => M⁻¹ * (|g t| * prob.cardyV (c / 12) t)) (Ioi 0) :=
      hg.1.int_cardy.const_mul M⁻¹
    refine habs.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    · exact ((hg.1.cont.mono Ioi_subset_Ici_self).mul (continuous_cardyV prob (c / 12)).continuousOn
        |>.const_mul M⁻¹).aestronglyMeasurable measurableSet_Ioi
    · dsimp [μ]
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM_pos.le),
        abs_of_nonneg (prob.cardyV_nonneg hshift (mem_Ioi.mp ht).le)]
  have hB1_eq : ∀ {R : ℝ}, virasoroAThr ≤ R → R ≤ virasoroAC c ^ 2 →
      bandB1W prob c R T g = R⁻¹ * ∫ t in Ioc T (virasoroDeltaChart c (-R)), (-virasoroUT c t) * μ t := by
    intro R hRt hRu
    unfold bandB1W
    rw [intervalIntegral.integral_of_le (hT_le hRt hRu), mul_assoc, ← MeasureTheory.integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp [μ]; ring
  have hB2_eq : ∀ {R : ℝ}, bandB2W prob c R g = ∫ t in Ici (virasoroDeltaChart c (-R)), μ t := by
    intro R; unfold bandB2W; rw [← MeasureTheory.integral_const_mul]
  have hu_bd : ∀ {R : ℝ}, virasoroAThr ≤ R → R ≤ virasoroAC c ^ 2 →
      ∀ t ∈ Icc T (virasoroDeltaChart c (-R)), 0 ≤ -virasoroUT c t ∧ -virasoroUT c t ≤ R := by
    intro R hRt hRu t ht
    have hRp : 0 < R := lt_of_lt_of_le virasoroAThr_pos hRt
    have hu := virasoroUT_between hc_pos (by linarith only [hRu] : -(virasoroAC c ^ 2) ≤ -R)
      (sq_nonneg _) (by linarith only [hRp] : -R ≤ 0) (hT_lo.trans ht.1) ht.2
    exact ⟨by linarith only [hu.1.2], by linarith only [hu.1.1]⟩
  have h_ut_int : ∀ {R : ℝ}, virasoroAThr ≤ R → R ≤ virasoroAC c ^ 2 →
      IntegrableOn (fun t => (-virasoroUT c t) * μ t) (Ioc T (virasoroDeltaChart c (-R))) := by
    intro R hRt hRu
    have hRp : 0 < R := lt_of_lt_of_le virasoroAThr_pos hRt
    have hsub : Ioc T (virasoroDeltaChart c (-R)) ⊆ Ioi 0 := fun t ht => lt_trans hT_pos ht.1
    refine ((hμ_int.mono_set hsub).const_mul R).mono' ?_ ?_
    · have hcont_u : ContinuousOn (fun t => -virasoroUT c t) (Ioc T (virasoroDeltaChart c (-R))) := by
        intro t ht
        have hu := virasoroUT_between hc_pos (by linarith only [hRu] : -(virasoroAC c ^ 2) ≤ -R)
          (sq_nonneg _) (by linarith only [hRp] : -R ≤ 0) (hT_lo.trans ht.1.le) ht.2
        have hmem_Icc : t / c ∈ Icc (xiBar - virasoroChartR0) (xiBar + virasoroChartR0) := by
          have h1 := virasoroDeltaChart_div_mem hc_pos
            (abs_le.mpr ⟨by linarith only [hu.1.1, hRu], hu.1.2.trans (sq_nonneg _)⟩)
          rwa [hu.2] at h1
        have hcont_chart : ContinuousAt (fun x : ℝ => virasoroUChart c (x / c)) t := by
          have hξ_open : ((t / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
            rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |t / c - xiBar| ≤ virasoroChartR0 :=
              abs_le.mpr ⟨by linarith only [hmem_Icc.1], by linarith only [hmem_Icc.2]⟩
            exact h1.trans_lt (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
          have h1 : ContinuousAt (fun z : ℝ => (virasoroUInf (z : ℂ)).re) (t / c) :=
            Complex.continuous_re.continuousAt.comp
              ((virasoroUInf_an _ hξ_open).continuousAt.comp Complex.continuous_ofReal.continuousAt)
          have h2 : ContinuousAt (fun x : ℝ => x / c) t := (continuous_id.div_const c).continuousAt
          exact continuousAt_const.mul (ContinuousAt.comp (f := fun x : ℝ => x / c) h1 h2)
        exact hcont_chart.neg.continuousWithinAt
      have hμ_cont : ContinuousOn μ (Ioc T (virasoroDeltaChart c (-R))) :=
        ((hg.1.cont.mono (fun t ht => (hsub ht).le)).mul
          (continuous_cardyV prob (c / 12)).continuousOn).const_mul M⁻¹
      exact (hcont_u.mul hμ_cont).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 := hu_bd hRt hRu t ⟨ht.1.le, ht.2⟩
      have h2 := hμ_nn t ht.1.le
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2)]
      exact mul_le_mul_of_nonneg_right h1.2 h2
  have hB1_nn₁ : 0 ≤ bandB1W prob c R₁ T g := by
    rw [hB1_eq hR₁_thr hR₁_ub]
    exact mul_nonneg (inv_nonneg.mpr hR₁_pos.le)
      (setIntegral_nonneg measurableSet_Ioc fun t ht =>
        mul_nonneg (hu_bd hR₁_thr hR₁_ub t ⟨ht.1.le, ht.2⟩).1 (hμ_nn t ht.1.le))
  have hB2_nn₁ : 0 ≤ bandB2W prob c R₁ g := by
    rw [hB2_eq]
    exact setIntegral_nonneg measurableSet_Ici fun t ht => hμ_nn t (hT_le₁.trans ht)
  rcases le_total R₁ R₂ with hle | hle
  · -- Case 1: R₁ ≤ R₂, so B₁(R₂) + B₂(R₂) ≤ B₁(R₁) + B₂(R₁)
    have hΔ_le : virasoroDeltaChart c (-R₁) ≤ virasoroDeltaChart c (-R₂) :=
      (virasoroDeltaChart_strictAnti hc_pos).antitoneOn
        ⟨by linarith only [hR₂_ub], by linarith only [hR₂_pos, sq_nonneg (virasoroAC c)]⟩
        ⟨by linarith only [hR₁_ub], by linarith only [hR₁_pos, sq_nonneg (virasoroAC c)]⟩
        (by linarith only [hle])
    have hunion : Ioc T (virasoroDeltaChart c (-R₂)) =
        Ioc T (virasoroDeltaChart c (-R₁)) ∪ Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)) :=
      (Set.Ioc_union_Ioc_eq_Ioc hT_le₁ hΔ_le).symm
    have hdisj : Disjoint (Ioc T (virasoroDeltaChart c (-R₁)))
        (Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂))) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint₂ := h_ut_int hR₂_thr hR₂_ub
    have hsplit_B1 : ∫ t in Ioc T (virasoroDeltaChart c (-R₂)), (-virasoroUT c t) * μ t =
        (∫ t in Ioc T (virasoroDeltaChart c (-R₁)), (-virasoroUT c t) * μ t) +
        ∫ t in Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)), (-virasoroUT c t) * μ t := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc
        (hint₂.mono_set (Ioc_subset_Ioc_right hΔ_le))
        (hint₂.mono_set (Ioc_subset_Ioc_left hT_le₁))
    have hpart1 : R₂⁻¹ * ∫ t in Ioc T (virasoroDeltaChart c (-R₁)), (-virasoroUT c t) * μ t ≤
        bandB1W prob c R₁ T g := by
      rw [hB1_eq hR₁_thr hR₁_ub]
      have hnn : 0 ≤ ∫ t in Ioc T (virasoroDeltaChart c (-R₁)), (-virasoroUT c t) * μ t :=
        setIntegral_nonneg measurableSet_Ioc fun t ht =>
          mul_nonneg (hu_bd hR₁_thr hR₁_ub t ⟨ht.1.le, ht.2⟩).1 (hμ_nn t ht.1.le)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hR₁_pos hle) hnn
    have hsub_mid : Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)) ⊆ Ioi 0 :=
      fun t ht => lt_trans hT_pos (lt_of_le_of_lt hT_le₁ ht.1)
    have hpart2 : R₂⁻¹ * ∫ t in Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)),
          (-virasoroUT c t) * μ t ≤
        ∫ t in Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)), μ t := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on ((hint₂.mono_set (Ioc_subset_Ioc_left hT_le₁)).const_mul R₂⁻¹)
        (hμ_int.mono_set hsub_mid) measurableSet_Ioc fun t ht => ?_
      have h1 := hu_bd hR₂_thr hR₂_ub t ⟨hT_le₁.trans ht.1.le, ht.2⟩
      have h2 := hμ_nn t (hT_le₁.trans ht.1.le)
      calc R₂⁻¹ * ((-virasoroUT c t) * μ t) = (R₂⁻¹ * (-virasoroUT c t)) * μ t := by ring
        _ ≤ (R₂⁻¹ * R₂) * μ t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.mpr hR₂_pos.le)) h2
        _ = μ t := by rw [inv_mul_cancel₀ hR₂_pos.ne', one_mul]
    have htail_sum : (∫ t in Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)), μ t) +
        (∫ t in Ici (virasoroDeltaChart c (-R₂)), μ t) ≤
        ∫ t in Ici (virasoroDeltaChart c (-R₁)), μ t := by
      have hsub1 : Ici (virasoroDeltaChart c (-R₁)) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hT_pos (hT_le₁.trans ht)
      have hsub2 : Ici (virasoroDeltaChart c (-R₂)) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hT_pos (hT_le₂.trans ht)
      have hsub_u : Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)) ∪
          Ici (virasoroDeltaChart c (-R₂)) ⊆ Ici (virasoroDeltaChart c (-R₁)) := by
        rintro t (ht | ht)
        · exact ht.1.le
        · exact hΔ_le.trans ht
      have hdisj2 : Disjoint (Ioc (virasoroDeltaChart c (-R₁)) (virasoroDeltaChart c (-R₂)))
          (Ioi (virasoroDeltaChart c (-R₂))) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi (x := virasoroDeltaChart c (-R₂)),
        ← setIntegral_union hdisj2 measurableSet_Ioi (hμ_int.mono_set hsub_mid)
          (hμ_int.mono_set (Ioi_subset_Ici_self.trans hsub2))]
      refine setIntegral_mono_set (hμ_int.mono_set hsub1)
        (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => hμ_nn t (hT_le₁.trans ht))
        (Eventually.of_forall fun t ht => ht.elim (fun h => h.1.le) (fun h => hΔ_le.trans h.le))
    have hsum_le : bandB1W prob c R₂ T g + bandB2W prob c R₂ g ≤
        bandB1W prob c R₁ T g + bandB2W prob c R₁ g := by
      rw [hB1_eq hR₂_thr hR₂_ub, hsplit_B1, mul_add, hB2_eq, hB2_eq]
      linarith only [hpart1, hpart2, htail_sum]
    calc bandB1W prob c R₂ T g + bandB2W prob c R₂ g
        ≤ 1 * (bandB1W prob c R₁ T g + bandB2W prob c R₁ g) := by linarith only [hsum_le]
      _ ≤ max 1 (R₁ / R₂) * (bandB1W prob c R₁ T g + bandB2W prob c R₁ g) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hB1_nn₁ hB2_nn₁)
  · -- Case 2: R₂ ≤ R₁, so B₁(R₂) + B₂(R₂) ≤ (R₁ / R₂) * (B₁(R₁) + B₂(R₁))
    have hΔ_le : virasoroDeltaChart c (-R₂) ≤ virasoroDeltaChart c (-R₁) :=
      (virasoroDeltaChart_strictAnti hc_pos).antitoneOn
        ⟨by linarith only [hR₁_ub], by linarith only [hR₁_pos, sq_nonneg (virasoroAC c)]⟩
        ⟨by linarith only [hR₂_ub], by linarith only [hR₂_pos, sq_nonneg (virasoroAC c)]⟩
        (by linarith only [hle])
    have hsub1 : Ici (virasoroDeltaChart c (-R₁)) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hT_pos (hT_le₁.trans ht)
    have hsub2 : Ici (virasoroDeltaChart c (-R₂)) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hT_pos (hT_le₂.trans ht)
    have hsub_mid : Ioc (virasoroDeltaChart c (-R₂)) (virasoroDeltaChart c (-R₁)) ⊆ Ioi 0 :=
      fun t ht => lt_trans hT_pos (lt_of_le_of_lt hT_le₂ ht.1)
    have hsplit_B2 : ∫ t in Ici (virasoroDeltaChart c (-R₂)), μ t =
        (∫ t in Ioc (virasoroDeltaChart c (-R₂)) (virasoroDeltaChart c (-R₁)), μ t) +
        ∫ t in Ici (virasoroDeltaChart c (-R₁)), μ t := by
      have hdisj_mid : Disjoint (Ioc (virasoroDeltaChart c (-R₂)) (virasoroDeltaChart c (-R₁)))
          (Ioi (virasoroDeltaChart c (-R₁))) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi (x := virasoroDeltaChart c (-R₂)),
        MeasureTheory.integral_Ici_eq_integral_Ioi (x := virasoroDeltaChart c (-R₁)),
        ← setIntegral_union hdisj_mid
          measurableSet_Ioi (hμ_int.mono_set hsub_mid) (hμ_int.mono_set (Ioi_subset_Ici_self.trans hsub1)),
        Set.Ioc_union_Ioi_eq_Ioi hΔ_le]
    have hint₁ := h_ut_int hR₁_thr hR₁_ub
    have hmid_le : ∫ t in Ioc (virasoroDeltaChart c (-R₂)) (virasoroDeltaChart c (-R₁)), μ t ≤
        R₂⁻¹ * ∫ t in Ioc (virasoroDeltaChart c (-R₂)) (virasoroDeltaChart c (-R₁)),
          (-virasoroUT c t) * μ t := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hμ_int.mono_set hsub_mid)
        ((hint₁.mono_set (Ioc_subset_Ioc_left hT_le₂)).const_mul R₂⁻¹) measurableSet_Ioc fun t ht => ?_
      have hu := virasoroUT_between hc_pos (by linarith only [hR₁_ub] : -(virasoroAC c ^ 2) ≤ -R₁)
        (by linarith only [hR₂_pos, sq_nonneg (virasoroAC c)] : -R₂ ≤ virasoroAC c ^ 2)
        (by linarith only [hle] : -R₁ ≤ -R₂) ht.1.le ht.2
      have h2 := hμ_nn t (hT_le₂.trans ht.1.le)
      calc μ t = (R₂⁻¹ * R₂) * μ t := by rw [inv_mul_cancel₀ hR₂_pos.ne', one_mul]
        _ ≤ (R₂⁻¹ * (-virasoroUT c t)) * μ t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith only [hu.1.2]) (inv_nonneg.mpr hR₂_pos.le)) h2
        _ = R₂⁻¹ * ((-virasoroUT c t) * μ t) := by ring
    have hcombine : (R₂⁻¹ * ∫ t in Ioc T (virasoroDeltaChart c (-R₂)), (-virasoroUT c t) * μ t) +
        (R₂⁻¹ * ∫ t in Ioc (virasoroDeltaChart c (-R₂)) (virasoroDeltaChart c (-R₁)),
          (-virasoroUT c t) * μ t) = (R₁ / R₂) * bandB1W prob c R₁ T g := by
      rw [← mul_add, ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint₁.mono_set (Ioc_subset_Ioc_right hΔ_le)) (hint₁.mono_set (Ioc_subset_Ioc_left hT_le₂)),
        Set.Ioc_union_Ioc_eq_Ioc hT_le₂ hΔ_le, hB1_eq hR₁_thr hR₁_ub]
      field_simp [hR₁_pos.ne', hR₂_pos.ne']
    have hrat_ge1 : 1 ≤ R₁ / R₂ := (one_le_div hR₂_pos).mpr hle
    have hsum_le : bandB1W prob c R₂ T g + bandB2W prob c R₂ g ≤
        (R₁ / R₂) * (bandB1W prob c R₁ T g + bandB2W prob c R₁ g) := by
      rw [hB1_eq hR₂_thr hR₂_ub, hB2_eq, hsplit_B2, hB2_eq]
      have hB2_scale : ∫ t in Ici (virasoroDeltaChart c (-R₁)), μ t ≤
          (R₁ / R₂) * ∫ t in Ici (virasoroDeltaChart c (-R₁)), μ t := by
        rw [← hB2_eq]
        nlinarith only [hrat_ge1, hB2_nn₁]
      linarith only [hmid_le, hcombine, hB2_scale]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hB1_nn₁ hB2_nn₁))

/-- **Sign-free Virasoro top-scale band moments (`teb:bootstrap` (6), `ctl:pass2`)**:
re-derived from `fixedWeight_top_moments` + `band_moments_transfer` without `T < Δ(a₁)` or `corL_virasoro`. -/
theorem virasoro_top_moments_of_upper (M : ℝ) :
    ∃ K c₀ : ℝ, 0 ≤ K ∧ virasoroCQEnv ≤ c₀ ∧ ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
      T ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
      ∃ R : ℝ,
        pass2ScaleLo ^ 2 * c ^ (2 / 3 : ℝ) ≤ R ∧
        R + 1 ≤ pass2ScaleHi ^ 2 * c ^ (2 / 3 : ℝ) ∧
        virasoroAThr ≤ R ∧
        virasoroBandB1 c R T g + virasoroBandB2 c R g ≤ K * c ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Q⟩ := LemmaQData.nonempty virasoroProblem
  obtain ⟨K₁, c_mom, hK₁, _, hmom⟩ := fixedWeight_top_moments virasoroProblem Q M
  obtain ⟨c_J, C_J, _, _, hJ⟩ := theoremJ_unconditional
  set ratio : ℝ := max 1 (pass2ScaleHiW Q ^ 2 / pass2ScaleLo ^ 2)
  have hrat_nn : 0 ≤ ratio := le_trans zero_le_one (le_max_left _ _)
  have hdiff_v : 0 < pass2ScaleHi ^ 2 - pass2ScaleLo ^ 2 := by
    rw [pass2ScaleHi_sq]; unfold pass2ScaleLo
    have := sq_pos_of_pos virasoroBVChoice_pos
    nlinarith
  have hAThr_eq : -virasoroAThr = airyZero 1 - 1 := by
    unfold virasoroAThr; rw [abs_of_neg (airyZero_neg 1)]; ring
  have hev : ∀ᶠ c : ℝ in atTop,
      c_mom ≤ c ∧ c_J ≤ c ∧ virasoroCQEnv ≤ c ∧ (10000 : ℝ) ≤ c ∧
      C_J ≤ Aopt * c ^ (1 / 3 : ℝ) ∧
      1 ≤ (pass2ScaleHi ^ 2 - pass2ScaleLo ^ 2) * c ^ (2 / 3 : ℝ) ∧
      virasoroAThr ≤ pass2ScaleLo ^ 2 * c ^ (2 / 3 : ℝ) ∧
      virasoroAThr ≤ virasoroAC c ^ 2 ∧
      M + ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * virasoroAThr ^ 2 ≤ cStar * c ^ (1 / 3 : ℝ) := by
    have hc13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hc23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hm13 : Tendsto (fun c : ℝ => ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * virasoroAThr ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul ConcreteBootstrap.chartParams.C_xi).mul_const _
    have hAC_ev : ∀ᶠ c : ℝ in atTop, virasoroAThr ≤ virasoroAC c ^ 2 := by
      have hvb : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
      filter_upwards [(hc23.const_mul_atTop hvb).eventually_ge_atTop virasoroAThr,
        eventually_ge_atTop (1 : ℝ)] with c h1 h2
      rwa [virasoroAC_sq c (by linarith only [h2])]
    have hM_ev : ∀ᶠ c : ℝ in atTop,
        M + ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * virasoroAThr ^ 2 ≤ cStar * c ^ (1 / 3 : ℝ) := by
      filter_upwards [hm13.eventually (Iic_mem_nhds zero_lt_one),
        (hc13.const_mul_atTop cStar_pos).eventually_ge_atTop (M + 1)] with c h1 h2
      linarith only [h1, h2]
    filter_upwards [eventually_ge_atTop c_mom, eventually_ge_atTop c_J,
      eventually_ge_atTop virasoroCQEnv, eventually_ge_atTop (10000 : ℝ),
      (hc13.const_mul_atTop Aopt_pos).eventually_ge_atTop C_J,
      (hc23.const_mul_atTop hdiff_v).eventually_ge_atTop 1,
      (hc23.const_mul_atTop (pow_pos pass2ScaleLo_pos 2)).eventually_ge_atTop virasoroAThr,
      hAC_ev, hM_ev] with c h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨ratio * K₁, max c_ev virasoroCQEnv, mul_nonneg hrat_nn hK₁, le_max_right _ _,
    fun {c T} hc {g} hg hT_up => ?_⟩
  obtain ⟨hc_mom, hc_J, _, hc10000, hCJ, hroom, hR2_thr, hAC_thr, hM_thr⟩ :=
    hc_ev c ((le_max_left _ _).trans hc)
  have hc_pos : 0 < c := by linarith only [hc10000]
  have hshift : virasoroProblem.totalShift ≤ c / 12 := by
    rw [virasoroProblem_totalShift]; linarith only [hc10000]
  have hM_pos : 0 < virasoroProblem.cardyNorm (c / 12) g :=
    cardyNorm_pos_of_nonzero hshift hg.1 hg.2.1
  have hT_lo : virasoroDeltaChart c 0 ≤ T := by
    rw [virasoroDeltaChart_zero]
    have hJc := hJ (by linarith only [hc_J] : c_J ≤ c + 1) (by simpa [add_sub_cancel_right] using hg)
    simp only [add_sub_cancel_right] at hJc; linarith only [hJc, hCJ]
  have hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr) := by
    have ha_abs : |-virasoroAThr| ≤ virasoroAC c ^ 2 := by
      rw [abs_neg, abs_of_pos virasoroAThr_pos]; exact hAC_thr
    have herr := (abs_le.mp (virasoro_deltaChart_err hc_pos ha_abs)).1
    have hA_eq : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * (-virasoroAThr) =
        xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + cStar * c ^ (1 / 3 : ℝ) := by
      rw [hAThr_eq, ← hA_eq]; ring
    rw [neg_sq] at herr
    linarith only [hT_up, herr, hrew, hM_thr]
  obtain ⟨R₁, _, hR₁_hi, hR₁_thr, hB₁⟩ := hmom hc_mom hg hT_up
  set R₂ : ℝ := pass2ScaleLo ^ 2 * c ^ (2 / 3 : ℝ)
  have hR₁_ub : R₁ ≤ virasoroAC c ^ 2 := by
    have h1 : R₁ ≤ Q.AC c ^ 2 := by
      rw [Q.AC_sq c hc_pos.le]
      have hhi : pass2ScaleHiW Q ^ 2 ≤ 2 * Q.bV ^ 2 := by
        rw [pass2ScaleHiW_sq Q]; have := Q.bvChoice_pos; have := Q.bvChoice_le; gcongr
      exact (by linarith only [hR₁_hi] : R₁ ≤ pass2ScaleHiW Q ^ 2 * c ^ (2 / 3 : ℝ)).trans
        (mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hc_pos.le _))
    exact h1.trans (Q.AC_sq_le_virasoro hc_pos.le)
  have hR₂_ub : R₂ ≤ virasoroAC c ^ 2 := by
    rw [virasoroAC_sq c hc_pos.le]
    have hlo : pass2ScaleLo ^ 2 ≤ 2 * virasoroBV ^ 2 := by
      have h1 : pass2ScaleLo ≤ virasoroBV := pass2ScaleLo_le_choice.trans virasoroBVChoice_le
      have h2 : pass2ScaleLo ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ pass2ScaleLo_pos.le h1 2
      linarith only [h2, sq_nonneg virasoroBV]
    exact mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hc_pos.le _)
  have htr := band_moments_transfer virasoroProblem hc_pos hshift hR₁_thr hR₁_ub hR2_thr hR₂_ub
    hg hM_pos hT_lo hT_hi
  have hrat_le : max 1 (R₁ / R₂) ≤ ratio := by
    refine max_le_max_left 1 ?_
    have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hR₁_le : R₁ ≤ pass2ScaleHiW Q ^ 2 * c ^ (2 / 3 : ℝ) := by linarith only [hR₁_hi]
    calc R₁ / R₂ ≤ (pass2ScaleHiW Q ^ 2 * c ^ (2 / 3 : ℝ)) / (pass2ScaleLo ^ 2 * c ^ (2 / 3 : ℝ)) :=
          div_le_div_of_nonneg_right hR₁_le (by dsimp [R₂]; positivity)
      _ = pass2ScaleHiW Q ^ 2 / pass2ScaleLo ^ 2 := mul_div_mul_right _ _ hc23.ne'
  have hB12_nn : 0 ≤ bandB1W virasoroProblem c R₁ T g + bandB2W virasoroProblem c R₁ g := by
    have h1 := virasoroBandB1_nonneg ((le_max_right _ _).trans hc) hR₁_thr hR₁_ub hg hT_lo hT_hi
    have h2 := virasoroBandB2_nonneg ((le_max_right _ _).trans hc) hR₁_thr hR₁_ub hg hT_hi
    exact add_nonneg h1 h2
  refine ⟨R₂, le_rfl, by dsimp [R₂]; linarith only [hroom], hR2_thr, ?_⟩
  calc virasoroBandB1 c R₂ T g + virasoroBandB2 c R₂ g
      ≤ max 1 (R₁ / R₂) * (bandB1W virasoroProblem c R₁ T g + bandB2W virasoroProblem c R₁ g) := htr
    _ ≤ ratio * (K₁ * c ^ (-(1 / 3 : ℝ))) := mul_le_mul hrat_le hB₁ hB12_nn hrat_nn
    _ = (ratio * K₁) * c ^ (-(1 / 3 : ℝ)) := by ring

/-- **Top-scale band moments (`ctl:pass2`, `ct:dyadic` (1) at `R_J`)**:
for all sufficiently large `c`, any weakly feasible Virasoro violator `(T, g)` with
`T < Δ(a₁)` and `T ≤ Δ(-virasoroAThr)` has a radius `R_J` in
`[pass2ScaleLo^2 c^{2/3}, pass2ScaleHi^2 c^{2/3} - 1]` satisfying `B₁(R_J) + B₂(R_J) ≤ K c^{-1/3}`.
Re-derived from the sign-free `virasoro_top_moments_of_upper` (hence `fixedWeight_top_moments`). -/
theorem virasoro_top_moments :
    ∃ K c₀ : ℝ, 0 ≤ K ∧ virasoroCQEnv ≤ c₀ ∧ ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
      T < virasoroDeltaChart c (airyZero 1) →
      T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∃ R : ℝ,
        pass2ScaleLo ^ 2 * c ^ (2 / 3 : ℝ) ≤ R ∧
        R + 1 ≤ pass2ScaleHi ^ 2 * c ^ (2 / 3 : ℝ) ∧
        virasoroAThr ≤ R ∧
        virasoroBandB1 c R T g + virasoroBandB2 c R g ≤ K * c ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨K, c_up, hK0, hc_up_Q, hup⟩ := virasoro_top_moments_of_upper 1
  have hev : ∀ᶠ c : ℝ in atTop,
      c_up ≤ c ∧ |airyZero 1| ≤ virasoroAC c ^ 2 ∧
      ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2 ≤ 1 := by
    have hc23 : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    have hm13 : Tendsto (fun c : ℝ => ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul ConcreteBootstrap.chartParams.C_xi).mul_const _
    filter_upwards [eventually_ge_atTop c_up, hc23.eventually_ge_atTop |airyZero 1|,
      eventually_ge_atTop (1 : ℝ), hm13.eventually (Iic_mem_nhds zero_lt_one)] with c h1 h2 h3 h4
    exact ⟨h1, by rwa [virasoroAC_sq c (by linarith only [h3])], h4⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨K, max c_ev virasoroCQEnv, hK0, le_max_right _ _, fun {c T} hc {g} hg hT_a1 _ => ?_⟩
  obtain ⟨hc_up, ha1_abs, herr_le⟩ := hc_ev c ((le_max_left _ _).trans hc)
  have hc_pos : 0 < c := lt_of_lt_of_le (by have := virasoroCQEnv_ge; linarith) ((le_max_right _ _).trans hc)
  have hΔ_ub : virasoroDeltaChart c (airyZero 1) ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + 1 := by
    have hd := (abs_le.mp (virasoro_deltaChart_err hc_pos ha1_abs)).2
    have hA_eq : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * airyZero 1 =
        xiBar * c + Aopt * c ^ (1 / 3 : ℝ) := by rw [← hA_eq]; ring
    linarith only [hd, hrew, herr_le]
  exact hup hc_up hg (hT_a1.le.trans hΔ_ub)

/-! ### 2. Arc mass and second moment of `airyGReg Ψ A` at top scale -/

private lemma airyGReg_analytic_of {Ψ : ℂ → ℂ} {A B : ℝ} (hA0 : 0 < A) (hAB : A ^ 2 ≤ B)
    (hΨ : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) B)) :
    AnalyticOnNhd ℂ (airyGReg Ψ A) (closedBall (0 : ℂ) A) := by
  intro w hw
  have hw_norm : ‖w‖ ≤ A := mem_closedBall_zero_iff.mp hw
  have hneg_mem : -(w ^ 2) ∈ closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans hAB
  have hpsi : AnalyticAt ℂ (fun z => Ψ (-(z ^ 2))) w :=
    (hΨ _ hneg_mem).comp_of_eq ((analyticAt_id.pow 2).neg) rfl
  have hpre : AnalyticAt ℂ (fun z => (1 - z ^ 2 / (A : ℂ) ^ 2) ^ 2 * z) w :=
    (((analyticAt_const.sub ((analyticAt_id.pow 2).div analyticAt_const
      (by exact_mod_cast (pow_pos hA0 2).ne'))).pow 2).mul analyticAt_id)
  have hexp : AnalyticAt ℂ (fun z => Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)) w :=
    (analyticAt_const.mul (analyticAt_id.pow 3)).cexp
  exact (hpre.mul hpsi).mul hexp

private lemma airyGReg_norm_arc {A : ℝ} (hA : 0 < A) (Ψ : ℂ → ℂ)
    {y : ℝ} (hy : y ∈ Icc 0 π) :
    ‖airyGReg Ψ A ((A : ℂ) * Complex.exp (y * I))‖ =
      (2 * Real.sin y) ^ 2 * A * ‖Ψ (-(((A : ℂ) * Complex.exp (y * I)) ^ 2))‖ *
        ‖Complex.exp ((4 / 3 : ℂ) * I * ((A : ℂ) * Complex.exp (y * I)) ^ 3)‖ := by
  have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
  unfold airyGReg
  rw [norm_mul, norm_mul, norm_mul, norm_pow, arc_sq_div hA, norm_one_sub_exp_two_mul, norm_arc hA,
    abs_of_nonneg hs]

private lemma airyGReg_norm_reflect {Ψ : ℂ → ℂ} {A B : ℝ} {w : ℂ}
    (hw : ‖w‖ ^ 2 ≤ B)
    (hconj : ∀ z ∈ closedBall (0 : ℂ) B, Ψ (star z) = star (Ψ z)) :
    ‖airyGReg Ψ A (-(star w))‖ = ‖airyGReg Ψ A w‖ := by
  have hmem : -(w ^ 2) ∈ closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_pow]; exact hw
  have hpsi : Ψ (-((-(star w)) ^ 2)) = star (Ψ (-(w ^ 2))) := by
    rw [← hconj _ hmem]; congr 1; simp [star_pow]
  have hexp : ‖Complex.exp ((4 / 3 : ℂ) * I * (-(star w)) ^ 3)‖ =
      ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ := by
    rw [Complex.norm_exp, Complex.norm_exp]
    congr 1; simp [Complex.mul_re, Complex.mul_im, pow_succ]; ring
  unfold airyGReg
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hpsi, norm_star, hexp, norm_neg, norm_star]
  congr 3
  rw [norm_pow, norm_pow]
  congr 1
  rw [← norm_star]
  congr 1
  simp [star_pow, star_sub, star_div₀]

private lemma airyGReg_norm_real (Ψ : ℂ → ℂ) (A t : ℝ) :
    ‖airyGReg Ψ A (t : ℂ)‖ = (1 - t ^ 2 / A ^ 2) ^ 2 * |t| * ‖Ψ (-((t ^ 2 : ℝ) : ℂ))‖ := by
  unfold airyGReg
  have h1 : (1 - (t : ℂ) ^ 2 / (A : ℂ) ^ 2) = ((1 - t ^ 2 / A ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ‖Complex.exp ((4 / 3 : ℂ) * I * (t : ℂ) ^ 3)‖ = 1 := by
    rw [Complex.norm_exp]; simp [pow_succ, Complex.mul_re, Complex.mul_im]
  rw [norm_mul, norm_mul, norm_mul, h2, mul_one, h1, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast; ring_nf

/-- Sign-free second-moment bound on `airyGReg Ψ A` (drops `ha1_uT`: `-u ≤ virasoroAThr` follows
directly from `hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr)` and `virasoroUT_between`). -/
private lemma top_secondMoment_le_gen (prob : FixedWeightProblem) {c T R A B : ℝ}
    {Ψ : ℂ → ℂ} {g : ℝ → ℝ}
    (hc_pos : 0 < c) (hA : 0 < A) (hAR : A ^ 2 = R)
    (hR_thr : virasoroAThr ≤ R) (hR_ub : R ≤ B) (hB_vir : B ≤ virasoroAC c ^ 2)
    (hT_lo : virasoroDeltaChart c 0 ≤ T) (hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr))
    (hΨ_an : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) B))
    (hΨ_im : ∀ u : ℝ, |u| ≤ B → (Ψ (u : ℂ)).im = 0)
    (hΨ_re_nn : ∀ u : ℝ, |u| ≤ B → T ≤ virasoroDeltaChart c u → 0 ≤ (Ψ (u : ℂ)).re)
    (hΨ_L1 : ∫ u in (-B)..B, ‖Ψ (u : ℂ)‖ ≤ 1)
    (hΨ_mom : ∫ u in (-R)..(virasoroUT c T), (-u) * (Ψ (u : ℂ)).re =
      (prob.cardyNorm (c / 12) g)⁻¹ *
        ∫ t in T..(virasoroDeltaChart c (-R)), (-virasoroUT c t) * (g t * prob.cardyV (c / 12) t)) :
    ∫ t in (-A)..A, t ^ 2 * ‖airyGReg Ψ A (t : ℂ)‖ ≤
      R * bandB1W prob c R T g + virasoroAThr := by
  have hA_ub : A ^ 2 ≤ B := hAR.symm ▸ hR_ub
  have hR_pos : 0 < R := lt_of_lt_of_le virasoroAThr_pos hR_thr
  have hB_nn : 0 ≤ B := hR_pos.le.trans hR_ub
  have hPsi_cont : ContinuousOn (fun u : ℝ => ‖Ψ (u : ℂ)‖) (Icc (-B) B) :=
    continuous_norm.comp_continuousOn
      (hΨ_an.continuousOn.comp Complex.continuous_ofReal.continuousOn fun v hv => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hv)
  set gv : ℝ → ℝ := fun v => v * ‖Ψ (-(v : ℂ))‖
  have hgv_cont : ContinuousOn gv (Icc 0 R) := by
    refine continuousOn_id.mul (ContinuousOn.norm ?_)
    refine hΨ_an.continuousOn.comp (by fun_prop : Continuous fun v : ℝ => -(v : ℂ)).continuousOn
      fun v hv => ?_
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2.trans hR_ub
  set H : ℝ → ℝ := fun t => |t| * gv (t ^ 2)
  have hHc : ContinuousOn H (Icc (-A) A) := by
    refine continuous_abs.continuousOn.mul (hgv_cont.comp (continuous_pow 2).continuousOn fun t ht => ?_)
    refine ⟨sq_nonneg t, ?_⟩
    rw [← sq_abs t, ← hAR]
    exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
  have hpt : ∀ t ∈ Icc (-A) A, t ^ 2 * ‖airyGReg Ψ A (t : ℂ)‖ ≤ H t := by
    intro t ht
    have hsq : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
    have hfac : (1 - t ^ 2 / A ^ 2) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - t ^ 2 / A ^ 2 := by rw [sub_nonneg, div_le_one (pow_pos hA 2)]; exact hsq
      have h1 : 1 - t ^ 2 / A ^ 2 ≤ 1 := sub_le_self 1 (by positivity)
      nlinarith
    rw [airyGReg_norm_real]
    dsimp [H, gv]
    have hn : 0 ≤ t ^ 2 * (|t| * ‖Ψ (-((t ^ 2 : ℝ) : ℂ))‖) := by positivity
    calc t ^ 2 * ((1 - t ^ 2 / A ^ 2) ^ 2 * |t| * ‖Ψ (-((t ^ 2 : ℝ) : ℂ))‖)
        = (1 - t ^ 2 / A ^ 2) ^ 2 * (t ^ 2 * (|t| * ‖Ψ (-((t ^ 2 : ℝ) : ℂ))‖)) := by ring
      _ ≤ 1 * (t ^ 2 * (|t| * ‖Ψ (-((t ^ 2 : ℝ) : ℂ))‖)) := by gcongr
      _ = |t| * (t ^ 2 * ‖Ψ (-((t ^ 2 : ℝ) : ℂ))‖) := by ring
  have hGan := airyGReg_analytic_of hA hA_ub hΨ_an
  have hLc : ContinuousOn (fun t : ℝ => t ^ 2 * ‖airyGReg Ψ A (t : ℂ)‖) (Icc (-A) A) := by
    refine (continuous_pow 2).continuousOn.mul (ContinuousOn.norm ?_)
    exact hGan.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ht
  have hAA : -A ≤ A := by linarith
  have step1 : ∫ t in (-A)..A, t ^ 2 * ‖airyGReg Ψ A (t : ℂ)‖ ≤ ∫ t in (-A)..A, H t :=
    intervalIntegral.integral_mono_on hAA (hLc.intervalIntegrable_of_Icc hAA)
      (hHc.intervalIntegrable_of_Icc hAA) hpt
  have hHeven : ∀ t, H (-t) = H t := fun t => by simp [H]
  have step2 : ∫ t in (-A)..A, H t = 2 * ∫ t in (0 : ℝ)..A, H t := by
    have hint0 : IntervalIntegrable H volume 0 A :=
      (hHc.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩ : Icc 0 A ⊆ Icc (-A) A)).intervalIntegrable_of_Icc hA.le
    have hintn : IntervalIntegrable H volume (-A) 0 :=
      (hHc.mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩ : Icc (-A) 0 ⊆ Icc (-A) A)).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hintn hint0]
    have hneg : ∫ t in (-A)..0, H t = ∫ t in (0 : ℝ)..A, H t := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := A) H
      simp only [hHeven, neg_zero] at h
      exact h.symm
    rw [hneg]; ring
  have step3 : 2 * ∫ t in (0 : ℝ)..A, H t = ∫ v in (0 : ℝ)..R, gv v := by
    rw [← hAR]
    have hcv := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := A) (f := fun t : ℝ => t ^ 2)
      (f' := fun t => 2 * t) (g := gv) (continuous_pow 2).continuousOn
      (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      (by fun_prop) (hgv_cont.mono (by
        rintro _ ⟨t, ht, rfl⟩
        rw [uIcc_of_le hA.le] at ht
        refine ⟨sq_nonneg t, ?_⟩
        rw [← hAR]
        exact pow_le_pow_left₀ ht.1 ht.2 2))
    simp only [Function.comp_apply, zero_pow two_ne_zero] at hcv
    rw [← hcv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hA.le] at ht
    simp only [H, abs_of_nonneg ht.1]; ring
  have step4 : ∫ v in (0 : ℝ)..R, gv v = ∫ u in (-R)..0, (-u) * ‖Ψ (u : ℂ)‖ := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun u : ℝ => (-u) * ‖Ψ (u : ℂ)‖)
    simp only [neg_neg, neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    dsimp [gv]; congr 2; push_cast; ring
  -- Sign-free `u_T ∈ [-virasoroAThr, 0]` directly from `hT_lo` and `hT_hi`
  have hu_mem := virasoroUT_between hc_pos
    (by linarith only [hR_thr, hR_ub, hB_vir] : -(virasoroAC c ^ 2) ≤ -virasoroAThr)
    (sq_nonneg _) (by linarith only [virasoroAThr_pos] : -virasoroAThr ≤ 0) hT_lo hT_hi
  set uT := virasoroUT c T
  have huT_le0 : uT ≤ 0 := hu_mem.1.2
  have huT_ge_thr : -virasoroAThr ≤ uT := hu_mem.1.1
  have huT_geR : -R ≤ uT := by linarith only [hR_thr, huT_ge_thr]
  have hcont_prod : ContinuousOn (fun u : ℝ => (-u) * ‖Ψ (u : ℂ)‖) (Icc (-R) 0) :=
    continuousOn_id.neg.mul (hPsi_cont.mono (Icc_subset_Icc (by linarith only [hR_ub]) hB_nn))
  have hI1 : IntervalIntegrable (fun u => (-u) * ‖Ψ (u : ℂ)‖) volume (-R) uT :=
    (hcont_prod.mono (Icc_subset_Icc_right huT_le0)).intervalIntegrable_of_Icc huT_geR
  have hI2 : IntervalIntegrable (fun u => (-u) * ‖Ψ (u : ℂ)‖) volume uT 0 :=
    (hcont_prod.mono (Icc_subset_Icc_left huT_geR)).intervalIntegrable_of_Icc huT_le0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hband_eq : ∫ u in (-R)..uT, (-u) * ‖Ψ (u : ℂ)‖ = R * bandB1W prob c R T g := by
    have hcongr : EqOn (fun u : ℝ => (-u) * ‖Ψ (u : ℂ)‖) (fun u : ℝ => (-u) * (Ψ (u : ℂ)).re)
        (Icc (-R) uT) := fun u hu => by
      have hu_abs : |u| ≤ B := abs_le.mpr ⟨by linarith only [hu.1, hR_ub], by linarith only [hu.2, huT_le0, hB_nn]⟩
      have him : (Ψ (u : ℂ)).im = 0 := hΨ_im u hu_abs
      have hre : 0 ≤ (Ψ (u : ℂ)).re := by
        refine hΨ_re_nn u hu_abs ?_
        rw [← hu_mem.2]
        exact (virasoroDeltaChart_strictAnti hc_pos).antitoneOn
          ⟨by linarith only [hu.1, hR_ub, hB_vir], by linarith only [hu.2, huT_le0, sq_nonneg (virasoroAC c)]⟩
          ⟨by linarith only [huT_geR, hR_ub, hB_vir], by linarith only [huT_le0, sq_nonneg (virasoroAC c)]⟩ hu.2
      have hnorm : ‖Ψ (u : ℂ)‖ = (Ψ (u : ℂ)).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, Real.sqrt_mul_self hre]
      dsimp only; rw [hnorm]
    rw [intervalIntegral.integral_congr (fun u hu => hcongr (by rwa [uIcc_of_le huT_geR] at hu))]
    unfold bandB1W
    rw [hΨ_mom]
    field_simp [hR_pos.ne']
  have hcore_le : ∫ u in uT..0, (-u) * ‖Ψ (u : ℂ)‖ ≤ virasoroAThr := by
    have hpt2 : ∀ u ∈ Icc uT 0, (-u) * ‖Ψ (u : ℂ)‖ ≤ virasoroAThr * ‖Ψ (u : ℂ)‖ := fun u hu =>
      mul_le_mul_of_nonneg_right (by linarith only [hu.1, huT_ge_thr]) (norm_nonneg _)
    have hPsi_sub : IntervalIntegrable (fun u => ‖Ψ (u : ℂ)‖) volume uT 0 :=
      (hPsi_cont.mono (Icc_subset_Icc (by linarith only [huT_geR, hR_ub]) hB_nn)).intervalIntegrable_of_Icc huT_le0
    have hmono := intervalIntegral.integral_mono_on huT_le0 hI2 (hPsi_sub.const_mul virasoroAThr) hpt2
    rw [intervalIntegral.integral_const_mul] at hmono
    have hL1 : ∫ u in uT..0, ‖Ψ (u : ℂ)‖ ≤ ∫ u in (-B)..B, ‖Ψ (u : ℂ)‖ :=
      intervalIntegral.integral_mono_interval (by linarith only [huT_geR, hR_ub]) huT_le0 hB_nn
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hPsi_cont.intervalIntegrable_of_Icc (by linarith only [hB_nn]))
    have hAThr_nn := virasoroAThr_pos.le
    calc ∫ u in uT..0, (-u) * ‖Ψ (u : ℂ)‖
        ≤ virasoroAThr * ∫ u in uT..0, ‖Ψ (u : ℂ)‖ := hmono
      _ ≤ virasoroAThr * 1 := mul_le_mul_of_nonneg_left (hL1.trans hΨ_L1) hAThr_nn
      _ = virasoroAThr := mul_one _
  linarith [step1, step2, step3, step4, hsplit, hband_eq, hcore_le]

private lemma top_arcMass_le_gen {c R A B C0 sig C_ang L_top CSig : ℝ} {Ψ : ℂ → ℂ}
    (hc_ge1 : 1 ≤ c) (hA : 0 < A) (hAR : A ^ 2 = R) (hA_ub : A ^ 2 ≤ B)
    (hC0_pos : 0 < C0) (hC_ang : 0 ≤ C_ang) (hL_top : 0 ≤ L_top)
    (hCSig : CSig = 4 * π * L_top + 4 * π * C0 * Real.exp 1 * C_ang ^ 2)
    (hsig_le1 : sig ≤ 1)
    (hlog_le_A2 : Real.log c ≤ A ^ 2)
    (hAφ0_le : A * (C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c)) ≤ 1)
    (hφ0_le : C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) ≤ 1)
    (hΨ_an : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) B))
    (hΨ_conj : ∀ z ∈ closedBall (0 : ℂ) B, Ψ (star z) = star (Ψ z))
    (hΨ_II : ∀ u : ℂ, u ∈ closedBall (0 : ℂ) B → ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖Ψ u‖ ≤ C0 * airyEnv u * Real.exp (sig * (u ^ (1 / 2 : ℂ)).re) *
        ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹)
    (hcov_pt : ∀ {u : ℂ}, 0 ≤ u.im → ‖u‖ = R →
      C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) * Real.sqrt ‖u‖ ≤ (u ^ (1 / 2 : ℂ)).re →
      ‖Ψ u‖ ≤ L_top * airyEnv u * (u ^ (1 / 2 : ℂ)).re ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ))) :
    hdArcMass A (airyGReg Ψ A) ≤ CSig / A := by
  set φ₀ : ℝ := C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c)
  have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc_ge1
  have hR_nn : 0 ≤ R := hAR ▸ sq_nonneg A
  have hφ0_nn : 0 ≤ φ₀ := by dsimp [φ₀]; positivity
  have h_cov_half : ∀ {y : ℝ}, y ∈ Icc (π / 2) π → φ₀ ≤ Real.sin y → 0 < Real.sin y →
      ‖airyGReg Ψ A ((A : ℂ) * Complex.exp (y * I))‖ * A ≤ 4 * L_top / A := by
    intro y hy hsin_ge hsin_pos
    have hy' : y ∈ Icc 0 π := ⟨by linarith only [hy.1, Real.pi_pos], hy.2⟩
    set w : ℂ := (A : ℂ) * Complex.exp (y * I)
    have hwim : 0 < w.im := by dsimp [w]; rw [im_arc]; positivity
    obtain ⟨hre, henv⟩ := lowerGood_airyEnv_neg_sq_of_im_pos hwim
    have him : w.im = A * Real.sin y := im_arc A y
    have hnorm : ‖-(w ^ 2)‖ = R := by rw [norm_neg, norm_pow, norm_arc hA, hAR]
    have hcos : Real.cos y ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hy.1 (by linarith only [hy.2, Real.pi_pos])
    have hure : 0 ≤ (-(w ^ 2)).im := by
      have hwre : w.re = A * Real.cos y := by
        dsimp [w]; rw [Complex.exp_mul_I]; simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.neg_im, pow_two, Complex.mul_im]
      rw [hwre, him]; nlinarith only [mul_nonneg hA.le (neg_nonneg.2 hcos), mul_pos hA hsin_pos]
    have hsq : Real.sqrt ‖-(w ^ 2)‖ = A := by rw [hnorm, ← hAR, Real.sqrt_sq hA.le]
    have hang : C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) * Real.sqrt ‖-(w ^ 2)‖ ≤
        ((-(w ^ 2)) ^ (1 / 2 : ℂ)).re := by
      rw [hre, him, hsq, mul_comm A (Real.sin y)]
      exact mul_le_mul_of_nonneg_right (by simpa [φ₀] using hsin_ge) hA.le
    have hwv := hcov_pt hure hnorm hang
    rw [hre, him, henv, hnorm] at hwv
    have hX : 0 < ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    have hAlg : (2 * Real.sin y) ^ 2 * A * ((A * Real.sin y) ^ (-(3 / 2 : ℝ)) * R ^ (-(3 / 4 : ℝ))) * A =
        4 * A⁻¹ * Real.sin y ^ (1 / 2 : ℝ) := by
      have hR_eq : R = A ^ (2 : ℝ) := by rw [← hAR, Real.rpow_two]
      have hR34 : R ^ (-(3 / 4 : ℝ)) = A ^ (-(3 / 2 : ℝ)) := by
        rw [hR_eq, ← Real.rpow_mul hA.le]; norm_num
      have hAp : A ^ (-(3 / 2 : ℝ)) * A ^ (-(3 / 2 : ℝ)) = A ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hA]; norm_num
      have hA2 : A ^ (2 : ℝ) * A ^ (-3 : ℝ) = A⁻¹ := by
        rw [← Real.rpow_add hA, ← Real.rpow_neg_one]; norm_num
      have hs2 : Real.sin y ^ (2 : ℝ) * Real.sin y ^ (-(3 / 2 : ℝ)) = Real.sin y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hsin_pos]; norm_num
      rw [hR34, Real.mul_rpow hA.le hsin_pos.le]
      calc (2 * Real.sin y) ^ 2 * A * (A ^ (-(3 / 2 : ℝ)) * Real.sin y ^ (-(3 / 2 : ℝ)) * A ^ (-(3 / 2 : ℝ))) * A
          = 4 * (A ^ 2 * (A ^ (-(3 / 2 : ℝ)) * A ^ (-(3 / 2 : ℝ)))) *
              (Real.sin y ^ 2 * Real.sin y ^ (-(3 / 2 : ℝ))) := by ring
        _ = 4 * (A ^ (2 : ℝ) * A ^ (-3 : ℝ)) * (Real.sin y ^ (2 : ℝ) * Real.sin y ^ (-(3 / 2 : ℝ))) := by
            rw [hAp, Real.rpow_two, Real.rpow_two]
        _ = 4 * A⁻¹ * Real.sin y ^ (1 / 2 : ℝ) := by rw [hA2, hs2]
    have hs1 : Real.sin y ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hsin_pos.le (Real.sin_le_one y) (by norm_num)
    calc ‖airyGReg Ψ A w‖ * A
        = ((2 * Real.sin y) ^ 2 * A * A) * (‖Ψ (-(w ^ 2))‖ *
            ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖) := by
          rw [airyGReg_norm_arc hA Ψ hy']; ring
      _ ≤ ((2 * Real.sin y) ^ 2 * A * A) *
            ((L_top * (‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖)⁻¹ *
              (A * Real.sin y) ^ (-(3 / 2 : ℝ)) * R ^ (-(3 / 4 : ℝ))) *
              ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖) := by
            have hk : 0 ≤ (2 * Real.sin y) ^ 2 * A * A := by positivity
            gcongr
      _ = L_top * ((2 * Real.sin y) ^ 2 * A * ((A * Real.sin y) ^ (-(3 / 2 : ℝ)) * R ^ (-(3 / 4 : ℝ))) * A) := by
            field_simp
      _ = L_top * (4 * A⁻¹ * Real.sin y ^ (1 / 2 : ℝ)) := by rw [hAlg]
      _ ≤ L_top * (4 * A⁻¹ * 1) := by gcongr
      _ = 4 * L_top / A := by ring
  have h_cov : ∀ {y : ℝ}, y ∈ Icc 0 π → φ₀ ≤ Real.sin y →
      ‖airyGReg Ψ A ((A : ℂ) * Complex.exp (y * I))‖ * A ≤ 4 * L_top / A := by
    intro y hy hsin_ge
    have hs0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
    rcases hs0.eq_or_lt with hs | hs
    · rw [airyGReg_norm_arc hA Ψ hy, ← hs]; simp; positivity
    · rcases le_total (π / 2) y with hh | hh
      · exact h_cov_half ⟨hh, hy.2⟩ hsin_ge hs
      · have hy2 : π - y ∈ Icc (π / 2) π := ⟨by linarith only [hh], by linarith only [hy.1]⟩
        have hs2 : Real.sin (π - y) = Real.sin y := Real.sin_pi_sub y
        have h1 := h_cov_half hy2 (by rw [hs2]; exact hsin_ge) (by rw [hs2]; exact hs)
        rw [arc_reflect, airyGReg_norm_reflect (by rw [norm_arc hA]; exact hA_ub) hΨ_conj] at h1
        exact h1
  have h_wedge : ∀ {y : ℝ}, y ∈ Icc 0 π → Real.sin y ≤ φ₀ →
      ‖airyGReg Ψ A ((A : ℂ) * Complex.exp (y * I))‖ * A ≤ 4 * C0 * Real.exp 1 * φ₀ := by
    intro y hy hsin_le
    have hs0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
    rcases hs0.eq_or_lt with hs | hs
    · rw [airyGReg_norm_arc hA Ψ hy, ← hs]; simp; positivity
    · set w : ℂ := (A : ℂ) * Complex.exp (y * I)
      have hwim : 0 < w.im := by dsimp [w]; rw [im_arc]; positivity
      obtain ⟨hre, henv⟩ := lowerGood_airyEnv_neg_sq_of_im_pos hwim
      have him : w.im = A * Real.sin y := im_arc A y
      have hnorm : ‖-(w ^ 2)‖ = A ^ 2 := by rw [norm_neg, norm_pow, norm_arc hA]
      have hu_mem : -(w ^ 2) ∈ closedBall (0 : ℂ) B := by
        rw [mem_closedBall_zero_iff, hnorm]; exact hA_ub
      have hnotcut : ¬ ((-(w ^ 2)).im = 0 ∧ (-(w ^ 2)).re ≤ 0) := arc_data hwim
      have hII := hΨ_II (-(w ^ 2)) hu_mem hnotcut
      have hsig_bd : sig * ((-(w ^ 2)) ^ (1 / 2 : ℂ)).re ≤ 1 := by
        rw [hre, him]
        have h1 : A * Real.sin y ≤ A * φ₀ := mul_le_mul_of_nonneg_left hsin_le hA.le
        have h2 : A * Real.sin y ≤ 1 := h1.trans hAφ0_le
        have h3 := mul_le_mul hsig_le1 h2 (mul_nonneg hA.le hs0) zero_le_one
        linarith only [h3]
      have hX : 0 < ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
      rw [hre, him, hnorm, henv] at hII
      have hA2_pos : 0 < A ^ 2 := pow_pos hA 2
      have hII' : ‖Ψ (-(w ^ 2))‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ ≤
          C0 * Real.exp 1 * A ^ (-2 : ℝ) * (Real.sin y)⁻¹ := by
        have hexp_le : Real.exp (sig * (A * Real.sin y)) ≤ Real.exp 1 := by
          rw [hre, him] at hsig_bd; exact Real.exp_le_exp.mpr hsig_bd
        have hpow : (A ^ 2) ^ (-(1 / 2 : ℝ)) = A⁻¹ := by
          rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le]; norm_num; exact Real.rpow_neg_one A
        calc ‖Ψ (-(w ^ 2))‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖
            ≤ (C0 * (‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖)⁻¹ *
                Real.exp (sig * (A * Real.sin y)) *
                (A ^ 2) ^ (-(1 / 2 : ℝ)) * (A * Real.sin y)⁻¹) *
                ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖ := by gcongr
          _ = C0 * Real.exp (sig * (A * Real.sin y)) * ((A ^ 2) ^ (-(1 / 2 : ℝ)) * A⁻¹) * (Real.sin y)⁻¹ := by
              field_simp
          _ ≤ C0 * Real.exp 1 * (A⁻¹ * A⁻¹) * (Real.sin y)⁻¹ := by rw [hpow]; gcongr
          _ = C0 * Real.exp 1 * A ^ (-2 : ℝ) * (Real.sin y)⁻¹ := by
              rw [Real.rpow_neg hA.le, Real.rpow_two]; ring
      calc ‖airyGReg Ψ A w‖ * A
          = ((2 * Real.sin y) ^ 2 * A * A) * (‖Ψ (-(w ^ 2))‖ *
              ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3)‖) := by
            rw [airyGReg_norm_arc hA Ψ hy]; ring
        _ ≤ ((2 * Real.sin y) ^ 2 * A * A) *
              (C0 * Real.exp 1 * A ^ (-2 : ℝ) * (Real.sin y)⁻¹) := by
            exact mul_le_mul_of_nonneg_left hII' (by positivity)
        _ = 4 * C0 * Real.exp 1 * Real.sin y * (A ^ 2 * A ^ (-2 : ℝ)) := by field_simp; ring
        _ = 4 * C0 * Real.exp 1 * Real.sin y := by
            rw [Real.rpow_neg hA.le, Real.rpow_two, mul_inv_cancel₀ hA2_pos.ne', mul_one]
        _ ≤ 4 * C0 * Real.exp 1 * φ₀ := by gcongr
  set F : ℝ → ℝ := fun y => ‖airyGReg Ψ A ((A : ℂ) * Complex.exp (y * I))‖ * A
  have hGan := airyGReg_analytic_of hA hA_ub hΨ_an
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun y : ℝ => (A : ℂ) * Complex.exp (y * I)) := by fun_prop
    exact (hGan.continuousOn.comp_continuous h1 fun y => by
      rw [mem_closedBall_zero_iff, norm_arc hA]).norm.mul continuous_const
  set Bd : ℝ := 4 * L_top / A + 4 * C0 * Real.exp 1 * φ₀
  have hFB : ∀ y ∈ Icc 0 π, F y ≤ Bd := fun y hy => by
    have hLA : 0 ≤ 4 * L_top / A := by positivity
    have hWd : 0 ≤ 4 * C0 * Real.exp 1 * φ₀ := by positivity
    rcases le_or_gt φ₀ (Real.sin y) with h | h
    · exact (h_cov hy h).trans (by linarith only [hWd])
    · exact (h_wedge hy h.le).trans (by linarith only [hLA])
  set a : ℝ := π / 2 * φ₀
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ≤ π / 2 := by dsimp [a]; nlinarith only [hφ0_le, Real.pi_pos]
  have hmid : ∀ y ∈ Icc a (π - a), F y ≤ 4 * L_top / A := by
    intro y hy
    refine h_cov ⟨by linarith only [ha0, hy.1], by linarith only [ha0, hy.2]⟩ ?_
    rcases le_total y (π / 2) with hh | hh
    · have hsin := Real.mul_le_sin (by linarith only [ha0, hy.1]) hh
      have h' : φ₀ ≤ 2 / π * y := by
        have := hy.1; dsimp [a] at this; field_simp; nlinarith only [this, Real.pi_pos]
      exact h'.trans hsin
    · have hsin := Real.mul_le_sin (x := π - y) (by linarith only [ha0, hy.2]) (by linarith only [hh])
      rw [Real.sin_pi_sub] at hsin
      have h' : φ₀ ≤ 2 / π * (π - y) := by
        have := hy.2; dsimp [a] at this; field_simp; nlinarith only [this, Real.pi_pos]
      exact h'.trans hsin
  have i1 : ∫ y in (0 : ℝ)..a, F y ≤ (a - 0) * Bd :=
    integral_le_const_mul hF_cont ha0 fun y hy => hFB y ⟨hy.1, by linarith only [hy.2, ha2, Real.pi_pos]⟩
  have i2 : ∫ y in a..(π - a), F y ≤ (π - a - a) * (4 * L_top / A) :=
    integral_le_const_mul hF_cont (by linarith only [ha2]) hmid
  have i3 : ∫ y in (π - a)..π, F y ≤ (π - (π - a)) * Bd :=
    integral_le_const_mul hF_cont (by linarith only [ha0]) fun y hy =>
      hFB y ⟨by linarith only [hy.1, ha2, Real.pi_pos], hy.2⟩
  have hsplit : ∫ y in (0 : ℝ)..π, F y =
      (∫ y in (0 : ℝ)..a, F y) + (∫ y in a..(π - a), F y) + ∫ y in (π - a)..π, F y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_cont.intervalIntegrable 0 (π - a))
      (hF_cont.intervalIntegrable (π - a) π), ← intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 a) (hF_cont.intervalIntegrable a (π - a))]
  have hsum : hdArcMass A (airyGReg Ψ A) ≤ 4 * π * L_top / A + 4 * π * C0 * Real.exp 1 * φ₀ ^ 2 := by
    change ∫ y in (0 : ℝ)..π, F y ≤ _
    have he1 : (a - 0) * Bd + (π - a - a) * (4 * L_top / A) + (π - (π - a)) * Bd =
        4 * π * L_top / A + 4 * π * C0 * Real.exp 1 * φ₀ ^ 2 := by
      dsimp [Bd, a]; ring
    linarith only [hsplit, i1, i2, i3, he1]
  have hφ0_sq : φ₀ ^ 2 ≤ C_ang ^ 2 / A := by
    have hR_eq : R = A ^ (2 : ℝ) := by rw [← hAR, Real.rpow_two]
    have hR32 : (R ^ (-(3 / 4 : ℝ))) ^ 2 = A ^ (-3 : ℝ) := by
      rw [hR_eq, ← Real.rpow_mul hA.le, ← Real.rpow_natCast, ← Real.rpow_mul hA.le]
      congr 1; norm_num
    have hA3_A2 : A ^ (-3 : ℝ) * A ^ 2 = A⁻¹ := by
      rw [← Real.rpow_two A, ← Real.rpow_add hA, ← Real.rpow_neg_one]; norm_num
    calc φ₀ ^ 2 = C_ang ^ 2 * (R ^ (-(3 / 4 : ℝ))) ^ 2 * Real.sqrt (Real.log c) ^ 2 := by dsimp [φ₀]; ring
      _ = C_ang ^ 2 * A ^ (-3 : ℝ) * Real.log c := by rw [hR32, Real.sq_sqrt hlog_nn]
      _ ≤ C_ang ^ 2 * A ^ (-3 : ℝ) * A ^ 2 := by gcongr
      _ = C_ang ^ 2 / A := by rw [mul_assoc, hA3_A2, div_eq_mul_inv]
  calc hdArcMass A (airyGReg Ψ A)
      ≤ 4 * π * L_top / A + 4 * π * C0 * Real.exp 1 * φ₀ ^ 2 := hsum
    _ ≤ 4 * π * L_top / A + 4 * π * C0 * Real.exp 1 * (C_ang ^ 2 / A) := by gcongr
    _ = CSig / A := by rw [hCSig]; ring

/-! ### 3. Shared top-scale assembly core -/

private lemma pass2_top_data_core (prob : FixedWeightProblem)
    {b_lo b_hi bV C0 cQ M : ℝ} {AC sigma : ℝ → ℝ} {Psi : ℝ → (ℝ → ℝ) → ℂ → ℂ}
    (hb_lo : 0 < b_lo) (_hb_le : b_lo ≤ b_hi) (hhi_bv : b_hi ^ 2 ≤ 2 * bV ^ 2)
    (hC0_pos : 0 < C0) (hcQ_10000 : 10000 ≤ cQ)
    (hAC_sq : ∀ c, 0 ≤ c → AC c ^ 2 = 2 * bV ^ 2 * c ^ (2 / 3 : ℝ))
    (hAC_vir : ∀ c, 0 ≤ c → AC c ^ 2 ≤ virasoroAC c ^ 2)
    (hsig_ev : ∀ᶠ c : ℝ in atTop, sigma c ≤ 1)
    (hmom : ∃ K c_mom : ℝ, 0 ≤ K ∧ cQ ≤ c_mom ∧ ∀ {c T : ℝ}, c_mom ≤ c → ∀ {g : ℝ → ℝ},
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
      ∃ R : ℝ, b_lo ^ 2 * c ^ (2 / 3 : ℝ) ≤ R ∧ R + 1 ≤ b_hi ^ 2 * c ^ (2 / 3 : ℝ) ∧
        virasoroAThr ≤ R ∧ bandB1W prob c R T g + bandB2W prob c R g ≤ K * c ^ (-(1 / 3 : ℝ)))
    (hcov : ∃ c_cov C_cov : ℝ, cQ ≤ c_cov ∧ 1 ≤ C_cov ∧ ∀ {c R T : ℝ}, c_cov ≤ c →
      b_lo ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R + 1 ≤ b_hi ^ 2 * c ^ (2 / 3 : ℝ) → virasoroAThr ≤ R →
      ∀ {g : ℝ → ℝ}, prob.IsWeaklyFeasible (c / 12) T g →
        virasoroDeltaChart c 0 ≤ T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
        ∀ {u : ℂ}, 0 ≤ u.im → ‖u‖ = R →
          pass2AngleC2 * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) * Real.sqrt ‖u‖ ≤ (u ^ (1 / 2 : ℂ)).re →
          ‖Psi c g u‖ ≤
            C_cov * (c ^ (1 / 3 : ℝ) * (bandB1W prob c R T g + bandB2W prob c R g) + 1) *
              airyEnv u * (u ^ (1 / 2 : ℂ)).re ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ)))
    (hJ : ∃ c_J C_J : ℝ, 0 ≤ C_J ∧ ∀ {c T : ℝ}, c_J ≤ c → ∀ {g : ℝ → ℝ},
      prob.IsWeaklyFeasible (c / 12) T g → xiBar * c + Aopt * c ^ (1 / 3 : ℝ) - C_J ≤ T)
    (hPsi_facts : ∀ {c T R : ℝ} {g : ℝ → ℝ}, cQ ≤ c → virasoroAThr ≤ R → R ≤ AC c ^ 2 →
      prob.IsWeaklyFeasible (c / 12) T g →
      virasoroDeltaChart c 0 ≤ T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      AnalyticOnNhd ℂ (Psi c g) (closedBall (0 : ℂ) (AC c ^ 2)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (AC c ^ 2), Psi c g (star z) = star (Psi c g z)) ∧
      (∀ u : ℂ, u ∈ closedBall (0 : ℂ) (AC c ^ 2) → ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Psi c g u‖ ≤ C0 * airyEnv u * Real.exp (sigma c * (u ^ (1 / 2 : ℂ)).re) *
          ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) ∧
      (∀ u : ℝ, |u| ≤ AC c ^ 2 → (Psi c g (u : ℂ)).im = 0) ∧
      (∀ u : ℝ, |u| ≤ AC c ^ 2 → T ≤ virasoroDeltaChart c u → 0 ≤ (Psi c g (u : ℂ)).re) ∧
      (∫ u in (-(AC c ^ 2))..(AC c ^ 2), ‖Psi c g (u : ℂ)‖ ≤ 1) ∧
      (∫ u in (-R)..(virasoroUT c T), (-u) * (Psi c g (u : ℂ)).re =
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in T..(virasoroDeltaChart c (-R)), (-virasoroUT c t) * (g t * prob.cardyV (c / 12) t)) ∧
      0 ≤ bandB1W prob c R T g ∧ 0 ≤ bandB2W prob c R g) :
    ∃ CSig CS c₀ : ℝ, 0 ≤ CSig ∧ 0 ≤ CS ∧ cQ ≤ c₀ ∧
      ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
        prob.IsWeaklyFeasible (c / 12) T g →
        T ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
        ∃ A : ℝ, b_lo * c ^ (1 / 3 : ℝ) ≤ A ∧ A ^ 2 ≤ AC c ^ 2 ∧
          hdArcMass A (airyGReg (Psi c g) A) ≤ CSig / A ∧
          ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (Psi c g) A (t : ℂ)‖ ≤ CS * A := by
  obtain ⟨K, c_mom, hK0, _, hmom'⟩ := hmom
  obtain ⟨c_cov, C_cov, _, hC_cov, hcov'⟩ := hcov
  obtain ⟨c_J, C_J, _, hJ'⟩ := hJ
  set L_top : ℝ := C_cov * (K + 1)
  set C_ang : ℝ := pass2AngleC2
  set CSig : ℝ := 4 * π * L_top + 4 * π * C0 * Real.exp 1 * C_ang ^ 2
  set CS : ℝ := b_hi ^ 2 * K / b_lo + virasoroAThr
  have hAThr_eq : -virasoroAThr = airyZero 1 - 1 := by
    unfold virasoroAThr; rw [abs_of_neg (airyZero_neg 1)]; ring
  have hev : ∀ᶠ c : ℝ in atTop,
      1 ≤ b_lo * c ^ (1 / 3 : ℝ) ∧
      C_J ≤ Aopt * c ^ (1 / 3 : ℝ) ∧
      C_ang * (b_lo ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) ≤ 1 ∧
      C_ang * (b_lo * c ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log c) ≤ 1 ∧
      sigma c ≤ 1 ∧
      Real.log c ≤ b_lo ^ 2 * c ^ (2 / 3 : ℝ) ∧
      virasoroAThr ≤ virasoroAC c ^ 2 ∧
      M + ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * virasoroAThr ^ 2 ≤ cStar * c ^ (1 / 3 : ℝ) ∧
      max (max c_mom c_cov) (max c_J cQ) ≤ c := by
    have hc13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hc23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hlog_c23 : ∀ᶠ c : ℝ in atTop, Real.log c ≤ b_lo ^ 2 * c ^ (2 / 3 : ℝ) := by
      let M0 := 6 / b_lo ^ 2
      have h13 : Tendsto (fun c : ℝ => M0 * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul M0
      filter_upwards [h13.eventually (Iic_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)] with c hc1 hc0
      have hlog : Real.log c ≤ 6 * c ^ (1 / 3 : ℝ) := by
        have h := log_le_inv_alpha_rpow (by norm_num : (0 : ℝ) < 1 / 3) hc0; norm_num at h
        have hc3 : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc0.le _
        linarith only [h, hc3]
      have hc_eq : c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hc0]; norm_num
      have hc_cancel : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero]
      have h6 : 6 ≤ b_lo ^ 2 * c ^ (1 / 3 : ℝ) := by
        have h2 : 6 / b_lo ^ 2 * c ^ (-(1 / 3 : ℝ)) ≤ 1 := hc1
        rw [div_mul_eq_mul_div, div_le_one (pow_pos hb_lo 2)] at h2
        calc 6 = (6 * c ^ (-(1 / 3 : ℝ))) * c ^ (1 / 3 : ℝ) := by rw [mul_assoc, hc_cancel, mul_one]
          _ ≤ b_lo ^ 2 * c ^ (1 / 3 : ℝ) := by gcongr
      calc Real.log c ≤ 6 * c ^ (1 / 3 : ℝ) := hlog
        _ ≤ (b_lo ^ 2 * c ^ (1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) := by gcongr
        _ = b_lo ^ 2 * c ^ (2 / 3 : ℝ) := by rw [mul_assoc, hc_eq]
    have hlog_sq1 : ∀ᶠ c : ℝ in atTop,
        C_ang * (b_lo * c ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log c) ≤ 1 := by
      have ht : Tendsto (fun c : ℝ => (C_ang * b_lo ^ (-(1 / 2 : ℝ)) * Real.sqrt 12) *
          c ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
      filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℝ)] with c hc1 hc_ge1
      have hc0 : 0 < c := by linarith
      have hlog : Real.log c ≤ 12 * c ^ (1 / 12 : ℝ) := by
        have h := log_le_inv_alpha_rpow (by norm_num : (0 : ℝ) < 1 / 12) hc0; norm_num at h; exact h
      have hsq : Real.sqrt (Real.log c) ≤ Real.sqrt 12 * c ^ (1 / 24 : ℝ) := by
        calc Real.sqrt (Real.log c) ≤ Real.sqrt (12 * c ^ (1 / 12 : ℝ)) := Real.sqrt_le_sqrt hlog
          _ = Real.sqrt 12 * Real.sqrt (c ^ (1 / 12 : ℝ)) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 12 * c ^ (1 / 24 : ℝ) := by
              rw [Real.sqrt_eq_rpow (c ^ (1 / 12 : ℝ)), ← Real.rpow_mul hc0.le]; norm_num
      have hpow1 : (b_lo * c ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) =
          b_lo ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) := by
        rw [Real.mul_rpow hb_lo.le (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]; norm_num
      have hpow2 : c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 24 : ℝ) = c ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hc0]; norm_num
      have hCa := pass2AngleC2_pos.le
      calc C_ang * (b_lo * c ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log c)
          ≤ C_ang * (b_lo ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ))) *
              (Real.sqrt 12 * c ^ (1 / 24 : ℝ)) := by rw [hpow1]; gcongr
        _ = (C_ang * b_lo ^ (-(1 / 2 : ℝ)) * Real.sqrt 12) * c ^ (-(1 / 8 : ℝ)) := by rw [← hpow2]; ring
        _ ≤ 1 := hc1
    have hlog_sq2 : ∀ᶠ c : ℝ in atTop,
        C_ang * (b_lo ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) ≤ 1 := by
      have ht : Tendsto (fun c : ℝ => (C_ang * (b_lo ^ 2) ^ (-(3 / 4 : ℝ)) * Real.sqrt 12) *
          c ^ (-(11 / 24 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 24)).const_mul _
      filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℝ)] with c hc1 hc_ge1
      have hc0 : 0 < c := by linarith
      have hlog : Real.log c ≤ 12 * c ^ (1 / 12 : ℝ) := by
        have h := log_le_inv_alpha_rpow (by norm_num : (0 : ℝ) < 1 / 12) hc0; norm_num at h; exact h
      have hsq : Real.sqrt (Real.log c) ≤ Real.sqrt 12 * c ^ (1 / 24 : ℝ) := by
        calc Real.sqrt (Real.log c) ≤ Real.sqrt (12 * c ^ (1 / 12 : ℝ)) := Real.sqrt_le_sqrt hlog
          _ = Real.sqrt 12 * c ^ (1 / 24 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (c ^ (1 / 12 : ℝ)),
                ← Real.rpow_mul hc0.le]; norm_num
      have hpow1 : (b_lo ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) =
          (b_lo ^ 2) ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]; norm_num
      have hpow2 : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 24 : ℝ) = c ^ (-(11 / 24 : ℝ)) := by
        rw [← Real.rpow_add hc0]; norm_num
      have hCa := pass2AngleC2_pos.le
      calc C_ang * (b_lo ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c)
          ≤ C_ang * ((b_lo ^ 2) ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 2 : ℝ))) *
              (Real.sqrt 12 * c ^ (1 / 24 : ℝ)) := by rw [hpow1]; gcongr
        _ = (C_ang * (b_lo ^ 2) ^ (-(3 / 4 : ℝ)) * Real.sqrt 12) * c ^ (-(11 / 24 : ℝ)) := by
              rw [← hpow2]; ring
        _ ≤ 1 := hc1
    have hAC_ev : ∀ᶠ c : ℝ in atTop, virasoroAThr ≤ virasoroAC c ^ 2 := by
      have hvb : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
      filter_upwards [(hc23.const_mul_atTop hvb).eventually_ge_atTop virasoroAThr,
        eventually_ge_atTop (1 : ℝ)] with c h1 h2
      rwa [virasoroAC_sq c (by linarith only [h2])]
    have hM_ev : ∀ᶠ c : ℝ in atTop,
        M + ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * virasoroAThr ^ 2 ≤ cStar * c ^ (1 / 3 : ℝ) := by
      have hm13 : Tendsto (fun c : ℝ => ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * virasoroAThr ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul ConcreteBootstrap.chartParams.C_xi).mul_const _
      filter_upwards [hm13.eventually (Iic_mem_nhds zero_lt_one),
        (hc13.const_mul_atTop cStar_pos).eventually_ge_atTop (M + 1)] with c h1 h2
      linarith only [h1, h2]
    filter_upwards [(hc13.const_mul_atTop hb_lo).eventually_ge_atTop 1,
      (hc13.const_mul_atTop Aopt_pos).eventually_ge_atTop C_J,
      hlog_sq2, hlog_sq1, hsig_ev, hlog_c23, hAC_ev, hM_ev,
      eventually_ge_atTop (max (max c_mom c_cov) (max c_J cQ))] with
        c h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.1 hev
  refine ⟨CSig, CS, max c_ev cQ, ?_, ?_, le_max_right _ _, ?_⟩
  · have := Real.pi_pos; dsimp [CSig, L_top]; positivity
  · have := virasoroAThr_pos; dsimp [CS]; positivity
  intro c T hc g hg hT_up
  obtain ⟨hA_ge1, hCJ_le, hφ0_le1, hAφ0_le1, hsig_le1, hlog_A2, hAC_thr, hM_thr, hmax⟩ :=
    hc_ev c ((le_max_left _ _).trans hc)
  have hc_mom : c_mom ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hmax)
  have hc_cov : c_cov ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hmax)
  have hc_J : c_J ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have hc_Q : cQ ≤ c := (le_max_right _ _).trans hc
  have hc_10000 : 10000 ≤ c := hcQ_10000.trans hc_Q
  have hc_pos : 0 < c := by linarith only [hc_10000]
  have hT_lo : virasoroDeltaChart c 0 ≤ T := by
    rw [virasoroDeltaChart_zero]
    have hJc := hJ' hc_J hg
    linarith only [hJc, hCJ_le]
  have hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr) := by
    have ha_abs : |-virasoroAThr| ≤ virasoroAC c ^ 2 := by
      rw [abs_neg, abs_of_pos virasoroAThr_pos]; exact hAC_thr
    have herr := (abs_le.mp (virasoro_deltaChart_err hc_pos ha_abs)).1
    have hA_eq : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * (-virasoroAThr) =
        xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + cStar * c ^ (1 / 3 : ℝ) := by
      rw [hAThr_eq, ← hA_eq]; ring
    rw [neg_sq] at herr
    linarith only [hT_up, herr, hrew, hM_thr]
  obtain ⟨R, hR_lo, hR_hi, hR_thr, hB_sum⟩ := hmom' hc_mom hg hT_up
  have hR_pos : 0 < R := lt_of_lt_of_le virasoroAThr_pos hR_thr
  set A : ℝ := Real.sqrt R
  have hA : 0 < A := Real.sqrt_pos.mpr hR_pos
  have hAR : A ^ 2 = R := Real.sq_sqrt hR_pos.le
  have hA_lo : b_lo * c ^ (1 / 3 : ℝ) ≤ A := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]
    simpa only [Nat.cast_ofNat, show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] using hR_lo
  have hR_ub_AC : R ≤ AC c ^ 2 := by
    rw [hAC_sq c hc_pos.le]
    have h2 : R ≤ b_hi ^ 2 * c ^ (2 / 3 : ℝ) := by linarith only [hR_hi]
    exact h2.trans (mul_le_mul_of_nonneg_right hhi_bv (Real.rpow_nonneg hc_pos.le _))
  have hA_ub : A ^ 2 ≤ AC c ^ 2 := hAR.symm ▸ hR_ub_AC
  obtain ⟨hPsi_an, hPsi_conj, hPsi_II, hPsi_im, hPsi_re_nn, hPsi_L1, hPsi_mom, hB1_nn, hB2_nn⟩ :=
    hPsi_facts hc_Q hR_thr hR_ub_AC hg hT_lo hT_hi
  -- 1. Arc mass bound
  have hAφ0_le : A * (C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c)) ≤ 1 := by
    have hR_eq : R = A ^ (2 : ℝ) := by rw [← hAR, Real.rpow_two]
    have hR34 : R ^ (-(3 / 4 : ℝ)) = A ^ (-(3 / 2 : ℝ)) := by
      rw [hR_eq, ← Real.rpow_mul hA.le]; norm_num
    have hAR34 : A * R ^ (-(3 / 4 : ℝ)) = A ^ (-(1 / 2 : ℝ)) := by
      rw [hR34]; conv_lhs => arg 1; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA]; congr 1; norm_num
    have hA_m12 : A ^ (-(1 / 2 : ℝ)) ≤ (b_lo * c ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hA_lo (by norm_num)
    have hCa := pass2AngleC2_pos.le
    calc A * (C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c))
        = C_ang * (A * R ^ (-(3 / 4 : ℝ))) * Real.sqrt (Real.log c) := by ring
      _ = C_ang * A ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log c) := by rw [hAR34]
      _ ≤ C_ang * (b_lo * c ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log c) := by gcongr
      _ ≤ 1 := hAφ0_le1
  have hφ0_le : C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) ≤ 1 := by
    have h1 : R ^ (-(3 / 4 : ℝ)) ≤ (b_lo ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo (by norm_num)
    have hCa := pass2AngleC2_pos.le
    calc C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c)
        ≤ C_ang * (b_lo ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) := by gcongr
      _ ≤ 1 := hφ0_le1
  have hS_arc : hdArcMass A (airyGReg (Psi c g) A) ≤ CSig / A := by
    refine top_arcMass_le_gen (by linarith only [hc_10000]) hA hAR hA_ub hC0_pos
      pass2AngleC2_pos.le (by dsimp [L_top]; positivity) rfl hsig_le1
      (by rw [hAR]; exact hlog_A2.trans hR_lo) hAφ0_le hφ0_le
      hPsi_an hPsi_conj hPsi_II fun {u} hu_im hu_norm hu_ang => ?_
    have hL_le : C_cov * (c ^ (1 / 3 : ℝ) * (bandB1W prob c R T g + bandB2W prob c R g) + 1) ≤ L_top := by
      have hc13 : c ^ (1 / 3 : ℝ) * (bandB1W prob c R T g + bandB2W prob c R g) ≤ K := by
        have hcs : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc_pos.le _
        calc c ^ (1 / 3 : ℝ) * (bandB1W prob c R T g + bandB2W prob c R g)
            ≤ c ^ (1 / 3 : ℝ) * (K * c ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hB_sum hcs
          _ = K * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by ring
          _ = K * 1 := by rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
          _ = K := mul_one _
      dsimp [L_top]; gcongr
    have hu_re_nn : 0 ≤ (u ^ (1 / 2 : ℂ)).re := by
      have hCa := pass2AngleC2_pos.le
      have hR_nn : 0 ≤ R := hR_pos.le
      have hln : 0 ≤ Real.log c := Real.log_nonneg (by linarith only [hc_10000])
      exact (by positivity : 0 ≤ C_ang * R ^ (-(3 / 4 : ℝ)) * Real.sqrt (Real.log c) * Real.sqrt ‖u‖).trans hu_ang
    have h0 : 0 ≤ airyEnv u * (u ^ (1 / 2 : ℂ)).re ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ)) := by
      have := airyEnv_pos u; positivity
    exact (hcov' hc_cov hR_lo hR_hi hR_thr hg hT_lo hT_hi hu_im hu_norm hu_ang).trans (by
      calc _ = C_cov * (c ^ (1 / 3 : ℝ) * (bandB1W prob c R T g + bandB2W prob c R g) + 1) *
            (airyEnv u * (u ^ (1 / 2 : ℂ)).re ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ))) := by ring
        _ ≤ L_top * (airyEnv u * (u ^ (1 / 2 : ℂ)).re ^ (-(3 / 2 : ℝ)) * ‖u‖ ^ (-(3 / 4 : ℝ))) := by gcongr
        _ = _ := by ring)
  -- 2. Second moment bound (sign-free!)
  have hS2 : ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (Psi c g) A (t : ℂ)‖ ≤ CS * A := by
    have hm2 := top_secondMoment_le_gen prob hc_pos hA hAR hR_thr hR_ub_AC (hAC_vir c hc_pos.le)
      hT_lo hT_hi hPsi_an hPsi_im hPsi_re_nn hPsi_L1 hPsi_mom
    have hB1_le : bandB1W prob c R T g ≤ K * c ^ (-(1 / 3 : ℝ)) := by linarith only [hB_sum, hB2_nn]
    have hR_le : R ≤ b_hi ^ 2 * c ^ (2 / 3 : ℝ) := by linarith only [hR_hi]
    have hc23_pow : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hc_pos]; norm_num
    have hc13_le : c ^ (1 / 3 : ℝ) ≤ A / b_lo := by rw [le_div_iff₀ hb_lo]; linarith only [hA_lo]
    have hRB1 : R * bandB1W prob c R T g ≤ (b_hi ^ 2 * K / b_lo) * A := by
      calc R * bandB1W prob c R T g
          ≤ (b_hi ^ 2 * c ^ (2 / 3 : ℝ)) * (K * c ^ (-(1 / 3 : ℝ))) := by gcongr
        _ = b_hi ^ 2 * K * (c ^ (2 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by ring
        _ = b_hi ^ 2 * K * c ^ (1 / 3 : ℝ) := by rw [hc23_pow]
        _ ≤ b_hi ^ 2 * K * (A / b_lo) := by gcongr
        _ = (b_hi ^ 2 * K / b_lo) * A := by ring
    have hAThr_le : virasoroAThr ≤ virasoroAThr * A :=
      le_mul_of_one_le_right virasoroAThr_pos.le (hA_ge1.trans hA_lo)
    calc ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (Psi c g) A (t : ℂ)‖
        ≤ R * bandB1W prob c R T g + virasoroAThr := hm2
      _ ≤ (b_hi ^ 2 * K / b_lo) * A + virasoroAThr * A := add_le_add hRB1 hAThr_le
      _ = CS * A := by dsimp [CS]; ring
  exact ⟨A, hA_lo, hA_ub, hS_arc, hS2⟩

/-- **Sign-free bundled top-scale data at general fixed weight `(w, Q)` (`ctl:pass2`)**:
for any `(prob : FixedWeightProblem)`, `(Q : LemmaQData prob)`, and upper threshold offset `M : ℝ`,
every sufficiently large `c` and every weakly feasible test `(T, g)` with
`T ≤ ξ̄ c + A_opt c^{1/3} + M` admits a radius `A` with `pass2ScaleLoW Q * c^{1/3} ≤ A`,
`A^2 ≤ Q.AC c ^ 2`, `hdArcMass A (airyGReg (psiTilde prob c g) A) ≤ CSig / A`, and
`∫_{-A}^A t^2 ‖airyGReg (psiTilde prob c g) A t‖ dt ≤ CS * A`. -/
theorem fixedWeight_pass2_top_data (prob : FixedWeightProblem) (Q : LemmaQData prob) (M : ℝ) :
    ∃ CSig CS c₀ : ℝ, 0 ≤ CSig ∧ 0 ≤ CS ∧ Q.cQ ≤ c₀ ∧
      ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
        prob.IsWeaklyFeasible (c / 12) T g →
        T ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
        ∃ A : ℝ, pass2ScaleLoW Q * c ^ (1 / 3 : ℝ) ≤ A ∧ A ^ 2 ≤ Q.AC c ^ 2 ∧
          hdArcMass A (airyGReg (psiTilde prob c g) A) ≤ CSig / A ∧
          ∫ t in (-A)..A, t ^ 2 * ‖airyGReg (psiTilde prob c g) A (t : ℂ)‖ ≤ CS * A := by
  have hhi_bv : pass2ScaleHiW Q ^ 2 ≤ 2 * Q.bV ^ 2 := by
    rw [pass2ScaleHiW_sq Q]; have := Q.bvChoice_pos; have := Q.bvChoice_le; gcongr
  obtain ⟨c_J, C_J, _, hCJ_nn, hJ⟩ :=
    theoremFTLFW_W_of_YVFor Q Q.bvChoice_pos Q.bvChoice_le Q.yvInputForW_bvChoice
  refine pass2_top_data_core prob (b_lo := pass2ScaleLoW Q) (b_hi := pass2ScaleHiW Q)
    (bV := Q.bV) (C0 := Q.C0) (cQ := Q.cQ) (M := M) (AC := Q.AC) (sigma := Q.sigma)
    (Psi := psiTilde prob) (pass2ScaleLoW_pos Q) (pass2ScaleLoW_le_hi Q) hhi_bv Q.hC0 Q.hcQ_10000
    Q.AC_sq (fun _ hc => Q.AC_sq_le_virasoro hc) (Q.sigma_tendsto_zero.eventually (Iic_mem_nhds zero_lt_one))
    (fixedWeight_top_moments prob Q M)
    (fixedWeight_cov_window_log prob Q (pass2ScaleLoW_pos Q) (pass2ScaleLoW_le_hi Q) le_rfl)
    ⟨c_J, C_J, hCJ_nn, fun {_ _} hc {_} hg => hJ hc hg⟩ ?_
  intro c T R g hc_Q hR_thr hR_ub hg hT_lo hT_hi
  have hc_10000 : 10000 ≤ c := Q.c'_ge_10000 hc_Q
  have hc_pos : 0 < c := by linarith only [hc_10000]
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := Q.cardyNorm_pos hc_Q hg
  have hp2 := Q.part2 hc_Q hg.1 hM_pos
  have hp3 := Q.part3 hc_Q hg
  have hu_mem := Q.UT_between hc_pos (by linarith only [hR_thr, hR_ub] : -(Q.AC c ^ 2) ≤ -virasoroAThr)
    (sq_nonneg _) (by linarith only [virasoroAThr_pos] : -virasoroAThr ≤ 0) hT_lo hT_hi
  have hmom := Q.psiTilde_moment_integral_eq (by linarith only [hc_10000] : 24 ≤ c) hg.1
    (by linarith only [hR_ub] : -(Q.AC c ^ 2) ≤ -R)
    (by linarith only [hu_mem.1.2, sq_nonneg (Q.AC c)] : virasoroUT c T ≤ Q.AC c ^ 2)
    (by linarith only [hR_thr, hu_mem.1.1] : -R ≤ virasoroUT c T)
  rw [hu_mem.2] at hmom
  refine ⟨(Q.analytic hc_Q hg.1).mono (Q.closedBall_subset_psiDom hc_pos),
    fun z hz => Q.psiTilde_conj hc_Q hg.1 hM_pos hz,
    hp2.2.2,
    fun u hu => (hp2.2.1 u hu).1,
    hp3.1,
    hp3.2.1,
    hmom,
    bandB1W_nonneg_thr (Q := Q) virasoroAThr_pos hc_Q hR_thr hR_ub hg hT_lo hT_hi,
    bandB2W_nonneg_thr (Q := Q) virasoroAThr_pos hc_Q hR_thr hR_ub hg hT_hi⟩

/-- **Sign-free bundled Virasoro top-scale data (`ctl:pass2`)**:
re-derived from `pass2_top_data_core` and `virasoro_top_moments_of_upper` without `T < Δ(a₁)` or
`corL_virasoro`. -/
theorem virasoro_pass2_top_data_of_upper (M : ℝ) :
    ∃ CSig CS c₀ : ℝ, 0 ≤ CSig ∧ 0 ≤ CS ∧ virasoroCQEnv ≤ c₀ ∧
      ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        T ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
        ∃ A : ℝ, pass2ScaleLo * c ^ (1 / 3 : ℝ) ≤ A ∧ A ^ 2 ≤ virasoroAC c ^ 2 ∧
          hdArcMass A (lowerGoodGReg A c g) ≤ CSig / A ∧
          ∫ t in (-A)..A, t ^ 2 * ‖lowerGoodGReg A c g (t : ℂ)‖ ≤ CS * A := by
  have hhi_bv : pass2ScaleHi ^ 2 ≤ 2 * virasoroBV ^ 2 := by
    rw [pass2ScaleHi_sq]; have := virasoroBVChoice_pos; have := virasoroBVChoice_le; gcongr
  obtain ⟨c_J, C_J, _, hCJ_nn, hJ⟩ := theoremJ_unconditional
  have hsig_ev : ∀ᶠ c : ℝ in atTop, virasoroSigma c ≤ 1 := by
    have ht : Tendsto (fun c : ℝ => (6 * virasoroEnvC1) * c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul _
    filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℝ)] with c hc1 hc_ge1
    have hc0 : 0 < c := by linarith
    have hlog : Real.log c ≤ 6 * c ^ (1 / 6 : ℝ) := by
      have h := log_le_inv_alpha_rpow (by norm_num : (0 : ℝ) < 1 / 6) hc0; norm_num at h; exact h
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hC1 := virasoroEnvC1_pos.le
    calc virasoroSigma c = virasoroEnvC1 * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by unfold virasoroSigma; ring
      _ ≤ virasoroEnvC1 * (c ^ (-(1 / 3 : ℝ)) * (6 * c ^ (1 / 6 : ℝ))) := by gcongr
      _ = (6 * virasoroEnvC1) * (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 6 : ℝ)) := by ring
      _ = (6 * virasoroEnvC1) * c ^ (-(1 / 6 : ℝ)) := by rw [hpow]
      _ ≤ 1 := hc1
  refine pass2_top_data_core virasoroProblem (b_lo := pass2ScaleLo) (b_hi := pass2ScaleHi)
    (bV := virasoroBV) (C0 := virasoroEnvC0) (cQ := virasoroCQEnv) (M := M)
    (AC := virasoroAC) (sigma := virasoroSigma) (Psi := virasoroPsiTilde)
    pass2ScaleLo_pos pass2ScaleLo_le_hi hhi_bv virasoroEnvC0_pos virasoroCQEnv_ge
    virasoroAC_sq (fun _ _ => le_rfl) hsig_ev
    (virasoro_top_moments_of_upper M)
    (virasoro_cov_window_log pass2ScaleLo_pos pass2ScaleLo_le_hi le_rfl)
    ⟨c_J, C_J, hCJ_nn, fun {c T} hc {g} hg => by
      have hJc := hJ (by linarith only [hc] : c_J ≤ c + 1) (by simpa [add_sub_cancel_right] using hg)
      simpa [add_sub_cancel_right] using hJc⟩ ?_
  intro c T R g hc_Q hR_thr hR_ub hg hT_lo hT_hi
  have hc_10000 : 10000 ≤ c := virasoroCQEnv_ge.trans hc_Q
  have hc_pos : 0 < c := by linarith only [hc_10000]
  have hshift : virasoroProblem.totalShift ≤ c / 12 := by
    rw [virasoroProblem_totalShift]; linarith only [hc_10000]
  have hM_pos : 0 < virasoroProblem.cardyNorm (c / 12) g :=
    cardyNorm_pos_of_nonzero hshift hg.1 hg.2.1
  have hp2 := lemmaQ_part2 hc_Q hg.1 hM_pos
  have hp3 := lemmaQ_part3 hc_Q hg
  have hu_mem := virasoroUT_between hc_pos
    (by linarith only [hR_thr, hR_ub] : -(virasoroAC c ^ 2) ≤ -virasoroAThr)
    (sq_nonneg _) (by linarith only [virasoroAThr_pos] : -virasoroAThr ≤ 0) hT_lo hT_hi
  have hmom := virasoroPsiTilde_moment_integral_eq (by linarith only [hc_10000] : 24 ≤ c) hg.1
    (by linarith only [hR_ub] : -(virasoroAC c ^ 2) ≤ -R)
    (by linarith only [hu_mem.1.2, sq_nonneg (virasoroAC c)] : virasoroUT c T ≤ virasoroAC c ^ 2)
    (by linarith only [hR_thr, hu_mem.1.1] : -R ≤ virasoroUT c T)
  rw [hu_mem.2] at hmom
  refine ⟨(virasoroPsiTilde_analyticOnNhd (by linarith only [hc_10000] : 1000 ≤ c) hg.1).mono
      fun z hz => virasoro_closedBall_subset_psiDom hc_pos hz,
    fun z hz => virasoroPsiTilde_conj hc_Q hg.1 hM_pos hz,
    fun u hu hcut => virasoroPsiTilde_typeII_envelope hc_Q hg.1 hM_pos hu hcut,
    fun u hu => (hp2.2.1 u hu).1,
    hp3.1,
    hp3.2.1,
    hmom,
    virasoroBandB1_nonneg hc_Q hR_thr hR_ub hg hT_lo hT_hi,
    virasoroBandB2_nonneg hc_Q hR_thr hR_ub hg hT_hi⟩

/-- **Bundled top-scale data for `ctl:pass2`**:
for all sufficiently large `c`, every weakly feasible Virasoro test `(T, g)` with `T < Δ(a₁)` and
`T ≤ Δ(-virasoroAThr)` admits a radius `A` with `pass2ScaleLo * c^{1/3} ≤ A`, `A^2 ≤ virasoroAC c^2`,
`hdArcMass A (lowerGoodGReg A c g) ≤ CSig / A`, and `∫_{-A}^A t^2 ‖lowerGoodGReg A c g t‖ dt ≤ CS * A`.
Re-derived from the sign-free `virasoro_pass2_top_data_of_upper`. -/
theorem virasoro_pass2_top_data :
    ∃ CSig CS c₀ : ℝ, 0 ≤ CSig ∧ 0 ≤ CS ∧ virasoroCQEnv ≤ c₀ ∧
      ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        T < virasoroDeltaChart c (airyZero 1) →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        ∃ A : ℝ, pass2ScaleLo * c ^ (1 / 3 : ℝ) ≤ A ∧ A ^ 2 ≤ virasoroAC c ^ 2 ∧
          hdArcMass A (lowerGoodGReg A c g) ≤ CSig / A ∧
          ∫ t in (-A)..A, t ^ 2 * ‖lowerGoodGReg A c g (t : ℂ)‖ ≤ CS * A := by
  obtain ⟨CSig, CS, c_up, hCSig, hCS, _, hup⟩ := virasoro_pass2_top_data_of_upper 1
  have hev : ∀ᶠ c : ℝ in atTop,
      c_up ≤ c ∧ |airyZero 1| ≤ virasoroAC c ^ 2 ∧
      ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2 ≤ 1 := by
    have hc23 : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    have hm13 : Tendsto (fun c : ℝ => ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul ConcreteBootstrap.chartParams.C_xi).mul_const _
    filter_upwards [eventually_ge_atTop c_up, hc23.eventually_ge_atTop |airyZero 1|,
      eventually_ge_atTop (1 : ℝ), hm13.eventually (Iic_mem_nhds zero_lt_one)] with c h1 h2 h3 h4
    exact ⟨h1, by rwa [virasoroAC_sq c (by linarith only [h3])], h4⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev
  refine ⟨CSig, CS, max c_ev virasoroCQEnv, hCSig, hCS, le_max_right _ _,
    fun {c T} hc {g} hg hT_a1 _ => ?_⟩
  obtain ⟨hc_up, ha1_abs, herr_le⟩ := hc_ev c ((le_max_left _ _).trans hc)
  have hc_pos : 0 < c := lt_of_lt_of_le (by have := virasoroCQEnv_ge; linarith) ((le_max_right _ _).trans hc)
  have hΔ_ub : virasoroDeltaChart c (airyZero 1) ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + 1 := by
    have hd := (abs_le.mp (virasoro_deltaChart_err hc_pos ha1_abs)).2
    have hA_eq : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * airyZero 1 =
        xiBar * c + Aopt * c ^ (1 / 3 : ℝ) := by rw [← hA_eq]; ring
    linarith only [hd, hrew, herr_le]
  exact hup hc_up hg (hT_a1.le.trans hΔ_ub)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_top_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_top_moments

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_top_moments_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_top_moments_of_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_top_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_top_moments

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_pass2_top_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_pass2_top_data

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_pass2_top_data_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_pass2_top_data_of_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_pass2_top_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_pass2_top_data

end FormalResearch.ModularBootstrap.FiveTerm
