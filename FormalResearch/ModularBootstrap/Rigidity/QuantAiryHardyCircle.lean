module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryHardyPoisson
public import FormalResearch.ModularBootstrap.FiveTerm.LowerGoodCircle
public import FormalResearch.SignUncertainty.CtDyadicArea

/-!
# Half-Annulus Area Bound and Good-Circle Selection (`TE.0'`, `teb:ml_circ`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(89)`, `(97)`, at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `r_∞ = 0`) for
type-(II) transported densities (`Blowup.DensityHyp`).

Main declarations:
* `quantGoodCircleConst`: explicit circle-`L¹` constant `C_circ(C₀)` depending only on `C₀`.
* `quantHardyJ_annulus_area_le`: half-annulus area bound `≤ (9/2 + 2 C₀) r₀` (`(89)`).
* `airy_good_circle_l1_bound`: good-circle selection `(teb:ml_circ)` (eq. `(97)`),
  producing `R ∈ [r₀², (9/4) r₀²]` and `N : ℕ` with `LowerGoodCircle N R` and
  `R * ∫_{-π}^π ‖F(R e^{iθ})‖ / airyEnv(R e^{iθ}) dθ ≤ quantGoodCircleConst C₀`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.CtHalfDiscPoisson
open FormalResearch.HalfDiscCauchy

/-- Explicit circle-`L¹` constant `C_circ(C₀)` of the good-circle selection (`(teb:ml_circ)`, eq. `(97)`). -/
noncomputable def quantGoodCircleConst (C₀ : ℝ) : ℝ :=
  (8 / 3 : ℝ) * Real.exp 1 * (36 * (9 / 2 + 2 * C₀) + 1)

lemma quantGoodCircleConst_pos {C₀ : ℝ} (hC0 : 0 < C₀) : 0 < quantGoodCircleConst C₀ := by
  unfold quantGoodCircleConst; positivity

/-- Half-annulus area bound (`CFT/common/two_edge_bootstrap.tex`, eq. `(89)`): on
`ρ ∈ (r₀, (3/2) r₀]`, `φ ∈ (0, π)`, with `0 < r₀` and `9 * r₀ ≤ A`,
`∫_{r₀}^{(3/2) r₀} ∫_0^π ρ ‖J(ρ e^{iφ})‖ dφ dρ ≤ (9/2 + 2 C₀) r₀`. -/
lemma quantHardyJ_annulus_area_le {C₀ A ς η_tr uT r₀ : ℝ} {F : ℂ → ℂ}
    (hC0 : 0 < C₀) (hς0 : 0 ≤ ς) (hr₀ : 0 < r₀) (hA9 : 9 * r₀ ≤ A)
    (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT) :
    ∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
      ENNReal.ofReal (ρ * ‖quantHardyJ F A ς ((ρ : ℂ) * Complex.exp (φ * I))‖) ≤
      ENNReal.ofReal ((9 / 2 + 2 * C₀) * r₀) := by
  have hA0 : 0 < A := by linarith only [hr₀, hA9]
  set J : ℂ → ℂ := quantHardyJ F A ς
  have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
  have hS_meas : MeasurableSet ((Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π)) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hpt : ∀ ρ ∈ Ioc r₀ (3 / 2 * r₀), ∀ φ ∈ Ioo (0 : ℝ) π,
      ENNReal.ofReal (ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖) ≤
      (∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ *
        (ENNReal.ofReal ρ *
          (ENNReal.ofReal (π * ‖(ρ : ℂ) * Complex.exp (φ * I) - (t : ℂ)‖))⁻¹)) +
      ENNReal.ofReal (27 * π * C₀ * (r₀ ^ 2 / A ^ 2)) := by
    intro ρ hρ φ hφ
    have hρ_pos : 0 < ρ := lt_trans hr₀ hρ.1
    set z : ℂ := (ρ : ℂ) * Complex.exp (φ * I)
    have hz_norm : ‖z‖ = ρ := quantHardy_norm_exp_polar hρ_pos φ
    have hz_im : z.im = ρ * Real.sin φ := quantHardy_im_exp_polar ρ φ
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hz_open : z ∈ openHalfDisc A :=
      ⟨by rw [hz_norm]; linarith only [hρ.2, hA9, hr₀],
        by rw [hz_im]; exact mul_pos hρ_pos hsin_pos⟩
    have hz4 : ‖z‖ ≤ A / 4 := by rw [hz_norm]; linarith only [hρ.2, hA9, hr₀]
    have hpois := quantHardyJ_poisson_le hC0 hA0 hς0 hF hz_open hz4
    have harc_term : ρ * (12 * π * C₀ * A ^ (-2 : ℝ) * z.im) ≤
        27 * π * C₀ * (r₀ ^ 2 / A ^ 2) := by
      have him_le : z.im ≤ (3 / 2 : ℝ) * r₀ := (Complex.im_le_norm z).trans (hz_norm ▸ hρ.2)
      have hA_m2 : A ^ (-2 : ℝ) = (A ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hA0.le, Real.rpow_natCast]
      rw [hA_m2]
      have hprod : ρ * z.im ≤ (9 / 4 : ℝ) * r₀ ^ 2 := by
        have := mul_le_mul hρ.2 him_le hz_open.2.le (by positivity)
        nlinarith only [this]
      have hpi := Real.pi_pos
      calc ρ * (12 * π * C₀ * (A ^ 2)⁻¹ * z.im)
          = 12 * π * C₀ * (A ^ 2)⁻¹ * (ρ * z.im) := by ring
        _ ≤ 12 * π * C₀ * (A ^ 2)⁻¹ * ((9 / 4 : ℝ) * r₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 27 * π * C₀ * (r₀ ^ 2 / A ^ 2) := by ring
    have hmul : ρ * ‖J z‖ ≤
        ρ * (∫ t in (-A)..A, pDiam A z t * ‖J (t : ℂ)‖) +
          27 * π * C₀ * (r₀ ^ 2 / A ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpois hρ_pos.le
      linarith only [h1, harc_term]
    refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
    have hdiam_nn : 0 ≤ ρ * (∫ t in (-A)..A, pDiam A z t * ‖J (t : ℂ)‖) :=
      mul_nonneg hρ_pos.le (intervalIntegral.integral_nonneg (by linarith only [hA0])
        fun t ht => mul_nonneg (quantHardy_pDiam_nonneg_on_Icc hz_open ht) (norm_nonneg _))
    have hpi := Real.pi_pos
    rw [ENNReal.ofReal_add hdiam_nn (by positivity)]
    refine add_le_add ?_ le_rfl
    rw [intervalIntegral.integral_of_le (by linarith only [hA0]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul ρ]
    have hcont_p : ContinuousOn (fun t : ℝ => ρ * (pDiam A z t * ‖J (t : ℂ)‖)) (Icc (-A) A) := by
      refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
      · unfold pDiam
        refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul (by fun_prop) (by fun_prop))
          fun t ht => ?_
        have hzt_ne : z - (t : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.im (sub_eq_zero.mp h0)
          simp at this; linarith only [this, hz_open.2]
        have hAtz_ne : (A : ℂ) ^ 2 - (t : ℂ) * z ≠ 0 := by
          intro h0
          have hn := congrArg norm (sub_eq_zero.mp h0)
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0,
            norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
          have hlt : |t| * ‖z‖ ≤ A * (A / 4) :=
            mul_le_mul (abs_le.mpr ht) hz4 (norm_nonneg _) hA0.le
          nlinarith only [hn, hlt, hA0]
        exact mul_ne_zero (Complex.normSq_pos.mpr hzt_ne).ne' (Complex.normSq_pos.mpr hAtz_ne).ne'
      · exact (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ht).norm
    have hint_p : IntegrableOn (fun t : ℝ => ρ * (pDiam A z t * ‖J (t : ℂ)‖)) (Ioo (-A) A) :=
      hcont_p.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint_p
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => by
        have hp0 := (pDiam_le hz_open.2
          (by rw [Complex.normSq_eq_norm_sq]; exact pow_lt_pow_left₀ hz_open.1 (norm_nonneg _) two_ne_zero)
          (abs_lt.mpr ht)).1
        exact mul_nonneg hρ_pos.le (mul_nonneg hp0 (norm_nonneg _))))]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have hp_le := (pDiam_le hz_open.2
      (by rw [Complex.normSq_eq_norm_sq]; exact pow_lt_pow_left₀ hz_open.1 (norm_nonneg _) two_ne_zero)
      (abs_lt.mpr ht)).2.2
    have hzt_pos : 0 < ‖z - (t : ℂ)‖ := by
      rw [norm_pos_iff, sub_ne_zero]; intro heq
      have := congrArg Complex.im heq; simp at this; linarith only [this, hz_open.2]
    have hbd : ρ * (pDiam A z t * ‖J (t : ℂ)‖) ≤ ‖J (t : ℂ)‖ * (ρ / (π * ‖z - (t : ℂ)‖)) := by
      calc ρ * (pDiam A z t * ‖J (t : ℂ)‖)
          ≤ ρ * ((1 / (π * ‖z - (t : ℂ)‖)) * ‖J (t : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _)) hρ_pos.le
        _ = ‖J (t : ℂ)‖ * (ρ / (π * ‖z - (t : ℂ)‖)) := by ring
    refine (ENNReal.ofReal_le_ofReal hbd).trans_eq ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), div_eq_mul_inv, ENNReal.ofReal_mul hρ_pos.le,
      ENNReal.ofReal_inv_of_pos (mul_pos Real.pi_pos hzt_pos)]
  -- Swap `t` and `(ρ, φ)` by Tonelli and apply `ct_inv_norm_area_id`
  have h_swap : ∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
        (∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ *
          (ENNReal.ofReal ρ *
            (ENNReal.ofReal (π * ‖(ρ : ℂ) * Complex.exp (φ * I) - (t : ℂ)‖))⁻¹)) ≤
      ENNReal.ofReal ((9 / 2 : ℝ) * r₀) := by
    let F_ker : (ℝ × ℝ) → ℝ → ℝ≥0∞ := fun p t =>
      ENNReal.ofReal ‖J (t : ℂ)‖ *
        (ENNReal.ofReal p.1 *
          (ENNReal.ofReal (π * ‖(p.1 : ℂ) * Complex.exp (p.2 * I) - (t : ℂ)‖))⁻¹)
    have hcont_g : ContinuousOn (fun t : ℝ => ‖J (t : ℂ)‖) (Icc (-A) A) :=
      (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ht).norm
    have hF_aem : AEMeasurable (Function.uncurry F_ker)
        ((volume.restrict ((Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π))).prod
          (volume.restrict (Ioo (-A) A))) := by
      refine AEMeasurable.mul ?_ ?_
      · have hg_aem : AEMeasurable (fun t : ℝ => ENNReal.ofReal ‖J (t : ℂ)‖)
            (volume.restrict (Ioo (-A) A)) :=
          (ENNReal.continuous_ofReal.comp_continuousOn
            (hcont_g.mono Ioo_subset_Icc_self)).aemeasurable measurableSet_Ioo
        exact hg_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      · have h_z_cont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            π * ‖(q.1.1 : ℂ) * Complex.exp (q.1.2 * I) - (q.2 : ℂ)‖) := by fun_prop
        exact ((ENNReal.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).aemeasurable).mul
          ((ENNReal.continuous_ofReal.comp h_z_cont).aemeasurable.inv)
    have h_prod_eq : ∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
          (∫⁻ t in Ioo (-A) A, F_ker (ρ, φ) t) =
        ∫⁻ p in (Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π), ∫⁻ t in Ioo (-A) A, F_ker p t := by
      have h_vol : (volume : Measure (ℝ × ℝ)).restrict ((Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π)) =
          (volume.restrict (Ioc r₀ (3 / 2 * r₀))).prod (volume.restrict (Ioo (0 : ℝ) π)) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [h_vol, lintegral_prod]
      exact AEMeasurable.lintegral_prod_right' (h_vol ▸ hF_aem)
    rw [h_prod_eq, lintegral_lintegral_swap hF_aem]
    have h_inner : ∀ t ∈ Ioo (-A) A,
        ∫⁻ p in (Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π), F_ker p t ≤
        ENNReal.ofReal ‖J (t : ℂ)‖ * ENNReal.ofReal ((9 / 2 : ℝ) * r₀) := by
      intro t _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      have h_pi_pull : ∫⁻ p in (Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π),
            ENNReal.ofReal p.1 *
              (ENNReal.ofReal (π * ‖(p.1 : ℂ) * Complex.exp (p.2 * I) - (t : ℂ)‖))⁻¹ =
          (ENNReal.ofReal π)⁻¹ * ∫⁻ p in (Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π),
            ENNReal.ofReal p.1 *
              (ENNReal.ofReal ‖(p.1 : ℂ) * Complex.exp (p.2 * I) - (t : ℂ)‖)⁻¹ := by
        rw [← lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')]
        refine setLIntegral_congr_fun hS_meas fun p _ => ?_
        rw [ENNReal.ofReal_mul Real.pi_pos.le,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
        ring
      rw [h_pi_pull]
      calc (ENNReal.ofReal π)⁻¹ * ∫⁻ p in (Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π),
              ENNReal.ofReal p.1 *
                (ENNReal.ofReal ‖(p.1 : ℂ) * Complex.exp (p.2 * I) - (t : ℂ)‖)⁻¹
          ≤ (ENNReal.ofReal π)⁻¹ * ENNReal.ofReal (9 * π / 2 * r₀) := by
            gcongr; exact ct_inv_norm_area_id hr₀ t
        _ = ENNReal.ofReal ((9 / 2 : ℝ) * r₀) := by
            have hpi := Real.pi_pos
            rw [← ENNReal.ofReal_inv_of_pos hpi, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
    calc ∫⁻ t in Ioo (-A) A, ∫⁻ p in (Ioc r₀ (3 / 2 * r₀)) ×ˢ (Ioo (0 : ℝ) π), F_ker p t
        ≤ ∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ * ENNReal.ofReal ((9 / 2 : ℝ) * r₀) :=
          setLIntegral_mono' measurableSet_Ioo h_inner
      _ = ENNReal.ofReal ((9 / 2 : ℝ) * r₀) * ∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _
      _ ≤ ENNReal.ofReal ((9 / 2 : ℝ) * r₀) * 1 := by
          gcongr; exact quantHardyJ_diam_lintegral_le hA0 hF
      _ = ENNReal.ofReal ((9 / 2 : ℝ) * r₀) := mul_one _
  have h_arc_int : ∫⁻ _ in Ioc r₀ (3 / 2 * r₀), ∫⁻ _ in Ioo (0 : ℝ) π,
        ENNReal.ofReal (27 * π * C₀ * (r₀ ^ 2 / A ^ 2)) ≤
      ENNReal.ofReal (2 * C₀ * r₀) := by
    have hpi := Real.pi_pos
    simp only [setLIntegral_const, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
      show 3 / 2 * r₀ - r₀ = r₀ / 2 by ring]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrA : r₀ ^ 2 / A ^ 2 ≤ 1 / 81 := by
      rw [div_le_div_iff₀ (pow_pos hA0 2) (by norm_num)]
      have hsq : (9 * r₀) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA9 2
      linarith only [hsq]
    have hpi2 : π * π ≤ 12 := by
      have h315 : π < 3.15 := Real.pi_lt_d2
      nlinarith only [hpi, h315]
    have h1 : 27 * π * C₀ * (r₀ ^ 2 / A ^ 2) * π * (r₀ / 2) =
        (27 / 2 : ℝ) * C₀ * r₀ * (π * π) * (r₀ ^ 2 / A ^ 2) := by ring
    rw [h1]
    have h2 : (π * π) * (r₀ ^ 2 / A ^ 2) ≤ 12 * (1 / 81 : ℝ) :=
      mul_le_mul hpi2 hrA (by positivity) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (27 / 2 : ℝ) * C₀ * r₀ by positivity)
    linarith only [h3]
  calc ∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
        ENNReal.ofReal (ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖)
      ≤ ∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
          ((∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ *
            (ENNReal.ofReal ρ *
              (ENNReal.ofReal (π * ‖(ρ : ℂ) * Complex.exp (φ * I) - (t : ℂ)‖))⁻¹)) +
            ENNReal.ofReal (27 * π * C₀ * (r₀ ^ 2 / A ^ 2))) :=
        setLIntegral_mono' measurableSet_Ioc fun ρ hρ =>
          setLIntegral_mono' measurableSet_Ioo fun φ hφ => hpt ρ hρ φ hφ
    _ = (∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), ∫⁻ φ in Ioo (0 : ℝ) π,
          (∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ *
            (ENNReal.ofReal ρ *
              (ENNReal.ofReal (π * ‖(ρ : ℂ) * Complex.exp (φ * I) - (t : ℂ)‖))⁻¹))) +
        (∫⁻ _ in Ioc r₀ (3 / 2 * r₀), ∫⁻ _ in Ioo (0 : ℝ) π,
          ENNReal.ofReal (27 * π * C₀ * (r₀ ^ 2 / A ^ 2))) := by
        simp_rw [lintegral_add_right _ measurable_const]
    _ ≤ ENNReal.ofReal ((9 / 2 : ℝ) * r₀) + ENNReal.ofReal (2 * C₀ * r₀) :=
        add_le_add h_swap h_arc_int
    _ = ENNReal.ofReal ((9 / 2 + 2 * C₀) * r₀) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Proposition `TE.0'`: Good-circle selection `(teb:ml_circ)`**
(`CFT/common/two_edge_bootstrap.tex`, eq. `(97)`): for any
`DensityHyp C₀ (A²) ς η_tr F uT` (`0 < C₀`, `0 ≤ ς`, `10 ≤ r₀`, `9 r₀ ≤ A`,
`(ς + A^{-1/2}) ((3/2) r₀) ≤ 1`), there exist `R ∈ [r₀², (9/4) r₀²]` and `N : ℕ` satisfying
`LowerGoodCircle N R` and
`R * ∫_{-π}^π ‖F(R e^{iθ})‖ / airyEnv(R e^{iθ}) dθ ≤ quantGoodCircleConst C₀`. -/
theorem airy_good_circle_l1_bound {C₀ A ς η_tr uT r₀ : ℝ} {F : ℂ → ℂ}
    (hC0 : 0 < C₀) (hς0 : 0 ≤ ς) (hr₀10 : 10 ≤ r₀) (hA9 : 9 * r₀ ≤ A)
    (hς_r₀ : (ς + A ^ (-(1 / 2 : ℝ))) * ((3 / 2 : ℝ) * r₀) ≤ 1)
    (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT) :
    ∃ (R : ℝ) (N : ℕ),
      r₀ ^ 2 ≤ R ∧ R ≤ (9 / 4 : ℝ) * r₀ ^ 2 ∧
      LowerGoodCircle N R ∧
      R * (∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) ≤
        quantGoodCircleConst C₀ := by
  have hr₀_pos : 0 < r₀ := by linarith only [hr₀10]
  have hA0 : 0 < A := by linarith only [hr₀_pos, hA9]
  set J : ℂ → ℂ := quantHardyJ F A ς
  set Ψ_enn : ℝ → ℝ≥0∞ := fun ρ =>
    ∫⁻ φ in Ioo (0 : ℝ) π, ENNReal.ofReal (ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖)
  set M_avg : ℝ := 36 * (9 / 2 + 2 * C₀) + 1
  have hM_pos : 0 < M_avg := by dsimp [M_avg]; positivity
  -- Select `ρ ∈ lowerGoodSet r₀` with `Ψ_enn ρ ≤ ENNReal.ofReal M_avg`
  have hex_ρ : ∃ ρ ∈ lowerGoodSet r₀, Ψ_enn ρ ≤ ENNReal.ofReal M_avg := by
    by_contra h_all
    push Not at h_all
    have h_meas_good := lowerGoodSet_measurable r₀
    have h_sub : lowerGoodSet r₀ ⊆ Icc r₀ (3 / 2 * r₀) := fun _ h => h.1
    have h_vol : ENNReal.ofReal (r₀ / 36) ≤ volume (lowerGoodSet r₀) := by
      have hm := lowerGoodSet_measure hr₀10
      rw [Measure.real_def] at hm
      exact (ENNReal.ofReal_le_ofReal hm).trans_eq
        (ENNReal.ofReal_toReal (lowerGoodSet_finite_measure r₀))
    have h_lo : ENNReal.ofReal M_avg * ENNReal.ofReal (r₀ / 36) ≤
        ∫⁻ ρ in lowerGoodSet r₀, Ψ_enn ρ := by
      calc ENNReal.ofReal M_avg * ENNReal.ofReal (r₀ / 36)
          ≤ ENNReal.ofReal M_avg * volume (lowerGoodSet r₀) := by gcongr
        _ = ∫⁻ _ in lowerGoodSet r₀, ENNReal.ofReal M_avg := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ρ in lowerGoodSet r₀, Ψ_enn ρ :=
            setLIntegral_mono' h_meas_good fun ρ hρ => (h_all ρ hρ).le
    have h_hi : ∫⁻ ρ in lowerGoodSet r₀, Ψ_enn ρ ≤
        ENNReal.ofReal ((9 / 2 + 2 * C₀) * r₀) := by
      calc ∫⁻ ρ in lowerGoodSet r₀, Ψ_enn ρ
          ≤ ∫⁻ ρ in Icc r₀ (3 / 2 * r₀), Ψ_enn ρ := lintegral_mono_set h_sub
        _ = ∫⁻ ρ in Ioc r₀ (3 / 2 * r₀), Ψ_enn ρ :=
            (setLIntegral_congr Ioc_ae_eq_Icc).symm
        _ ≤ ENNReal.ofReal ((9 / 2 + 2 * C₀) * r₀) :=
            quantHardyJ_annulus_area_le hC0 hς0 hr₀_pos hA9 hF
    have h_comb := h_lo.trans h_hi
    rw [← ENNReal.ofReal_mul hM_pos.le] at h_comb
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_comb
    dsimp [M_avg] at h_real
    nlinarith only [h_real, hr₀_pos]
  obtain ⟨ρ, hρ_good, hρ_bd⟩ := hex_ρ
  obtain ⟨⟨hρ_lo, hρ_hi⟩, m, hm⟩ := hρ_good
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀_pos hρ_lo
  obtain ⟨N, hgoodN⟩ := lowerGood_circle_of_phase (hr₀10.trans hρ_lo) m hm
  set R : ℝ := ρ ^ 2
  have hR_pos : 0 < R := sq_pos_of_pos hρ_pos
  have hR_lo : r₀ ^ 2 ≤ R := pow_le_pow_left₀ hr₀_pos.le hρ_lo 2
  have hR_hi : R ≤ (9 / 4 : ℝ) * r₀ ^ 2 := by
    calc ρ ^ 2 ≤ (3 / 2 * r₀) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_hi 2
      _ = (9 / 4 : ℝ) * r₀ ^ 2 := by ring
  refine ⟨R, N, hR_lo, hR_hi, hgoodN, ?_⟩
  -- Convert `Ψ_enn ρ ≤ ENNReal.ofReal M_avg` to the real interval integral over `[0, π]`
  have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
  have hcont_Jφ : ContinuousOn (fun φ : ℝ => ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖) (Icc 0 π) :=
    continuousOn_const.mul ((hanJ.continuousOn.comp (by fun_prop) fun φ _ => by
      rw [mem_closedBall_zero_iff, quantHardy_norm_exp_polar hρ_pos φ]
      linarith only [hρ_hi, hA9, hr₀_pos]).norm)
  have hJφ_int_le : ∫ φ in (0 : ℝ)..π, ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖ ≤ M_avg := by
    have hint_oo : IntegrableOn (fun φ : ℝ => ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖) (Ioo 0 π) :=
      hcont_Jφ.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have heq_enn : ENNReal.ofReal (∫ φ in (0 : ℝ)..π, ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖) =
        Ψ_enn ρ := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_oo
          (Eventually.of_forall fun _ => mul_nonneg hρ_pos.le (norm_nonneg _))]
    rw [← heq_enn] at hρ_bd
    exact (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp hρ_bd
  -- Unfold `R * ∫_{-π}^π ‖F(circleMap 0 R θ)‖ / airyEnv(circleMap 0 R θ) dθ` via `θ = 2 φ - π`
  set H : ℂ → ℝ := fun u => R * (‖F u‖ / airyEnv u)
  have hR_le_A2 : R ≤ A ^ 2 := by
    calc R ≤ (9 / 4 : ℝ) * r₀ ^ 2 := hR_hi
      _ ≤ (9 * r₀) ^ 2 := by nlinarith only [hr₀_pos]
      _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA9 2
  have hcont_env : Continuous (fun z : ℂ => airyEnv z) := by
    unfold airyEnv
    have hre32 : Continuous (fun z : ℂ => (z ^ (3 / 2 : ℂ)).re) := by
      have heq : (fun z : ℂ => (z ^ (3 / 2 : ℂ)).re) =
          fun z => 3 * z.re * √((‖z‖ + z.re) / 2) - 2 * (√((‖z‖ + z.re) / 2)) ^ 3 := by
        ext z; rw [re_cpow_three_halves_eq]
        have h1 := airySqrtRe_sq_sub z
        have h2 := airySqrtRe_sq_add z
        have hnn : 0 ≤ airySqrtRe z := airySqrtRe_nonneg z
        have hsq : airySqrtRe z ^ 2 = (‖z‖ + z.re) / 2 := by linarith only [h1, h2]
        have hsq2 : √((‖z‖ + z.re) / 2) = airySqrtRe z := by rw [← hsq, Real.sqrt_sq hnn]
        rw [hsq2]
      rw [heq]; fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul hre32)
  have hcont_H : Continuous (fun θ : ℝ => H (circleMap 0 R θ)) := by
    have hF_circ : Continuous (fun θ : ℝ => ‖F (circleMap 0 R θ)‖) :=
      (hF.analytic.continuousOn.comp_continuous (continuous_circleMap 0 R) fun θ => by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR_pos]
        exact hR_le_A2).norm
    exact continuous_const.mul
      (hF_circ.div (hcont_env.comp (continuous_circleMap 0 R)) fun _ => (airyEnv_pos _).ne')
  have h_sub : R * (∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) =
      2 * ∫ φ in (0 : ℝ)..π, H (-(((ρ : ℂ) * Complex.exp (φ * I)) ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    change ∫ θ in (-π)..π, H (circleMap 0 R θ) = _
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun θ : ℝ => H (circleMap 0 R θ)) π (a := 0) (b := 2 * π)
    simp only [zero_sub, show 2 * π - π = π by ring] at h1
    have h2 := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => H (circleMap 0 R (x - π))) two_ne_zero (a := 0) (b := π)
    simp only [mul_zero] at h2
    have h2' : ∫ x in (0 : ℝ)..(2 * π), H (circleMap 0 R (x - π)) =
        2 * ∫ φ in (0 : ℝ)..π, H (circleMap 0 R (2 * φ - π)) := by
      rw [h2]; ring
    rw [← h1, h2']
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hcm : circleMap 0 R (2 * φ - π) = -(((ρ : ℂ) * Complex.exp (φ * I)) ^ 2) := by
      dsimp [R]
      rw [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp (((2 * φ - π : ℝ) : ℂ) * I) = -Complex.exp ((2 : ℕ) * (φ * I)) := by
        rw [show ((2 * φ - π : ℝ) : ℂ) * I = ((2 : ℕ) * (φ * I)) + (-(π : ℂ) * I) by push_cast; ring,
          Complex.exp_add, show -(π : ℂ) * I = -(π * I) by ring, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        ring
      rw [hexp]; push_cast; ring
    rw [hcm]
  rw [h_sub]
  -- Pointwise comparison on `φ ∈ (0, π)`: `H(-z²) ≤ (4 / 3) * e * (ρ * ‖J z‖)`
  have hpt_φ : ∀ φ ∈ Ioo (0 : ℝ) π,
      H (-(((ρ : ℂ) * Complex.exp (φ * I)) ^ 2)) ≤
        (4 / 3 : ℝ) * Real.exp 1 * (ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖) := by
    intro φ hφ
    set z : ℂ := (ρ : ℂ) * Complex.exp (φ * I)
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hz_im : z.im = ρ * Real.sin φ := quantHardy_im_exp_polar ρ φ
    have hz_im_pos : 0 < z.im := by rw [hz_im]; exact mul_pos hρ_pos hsin_pos
    have hz_norm : ‖z‖ = ρ := quantHardy_norm_exp_polar hρ_pos φ
    have hmod := quantHardyJ_norm_of_im_pos F A ς hz_im_pos
    rw [hz_norm] at hmod
    have h1z_sq : (3 / 4 : ℝ) ≤ ‖1 - z ^ 2 / (A : ℂ) ^ 2‖ ^ 2 := by
      have hquot : ‖z ^ 2 / (A : ℂ) ^ 2‖ ≤ 1 / 16 := by
        rw [norm_div, norm_pow, norm_pow, hz_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hA0, div_le_div_iff₀ (pow_pos hA0 2) (by norm_num)]
        have h4 : 4 * ρ ≤ A := by linarith only [hρ_hi, hA9, hr₀_pos]
        have hsq : (4 * ρ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
        linarith only [hsq]
      have htri : 1 - ‖z ^ 2 / (A : ℂ) ^ 2‖ ≤ ‖(1 : ℂ) - z ^ 2 / (A : ℂ) ^ 2‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z ^ 2 / (A : ℂ) ^ 2)
        simpa using this
      have h15 : (15 / 16 : ℝ) ≤ ‖(1 : ℂ) - z ^ 2 / (A : ℂ) ^ 2‖ := by linarith only [htri, hquot]
      have hsq : (15 / 16 : ℝ) ^ 2 ≤ ‖(1 : ℂ) - z ^ 2 / (A : ℂ) ^ 2‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h15 2
      linarith only [hsq]
    have hexp_lo : (Real.exp 1)⁻¹ ≤ Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * z.im)) := by
      rw [← Real.exp_neg, Real.exp_le_exp]
      have h1 : (ς + A ^ (-(1 / 2 : ℝ))) * z.im ≤ 1 := by
        have him_hi : z.im ≤ (3 / 2 : ℝ) * r₀ := (Complex.im_le_norm z).trans (hz_norm ▸ hρ_hi)
        have hcoeff_nn : 0 ≤ ς + A ^ (-(1 / 2 : ℝ)) := by positivity
        exact (mul_le_mul_of_nonneg_left him_hi hcoeff_nn).trans hς_r₀
      linarith only [h1]
    have hratio_nn : 0 ≤ ‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2)) :=
      div_nonneg (norm_nonneg _) (airyEnv_pos _).le
    have hJ_ge : (3 / 4 : ℝ) * (Real.exp 1)⁻¹ * (ρ ^ 2 * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2)))) ≤
        ρ * ‖J z‖ := by
      dsimp [J]
      rw [hmod]
      calc (3 / 4 : ℝ) * (Real.exp 1)⁻¹ * (ρ ^ 2 * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2))))
          = ((3 / 4 : ℝ) * (Real.exp 1)⁻¹) * (ρ ^ 2 * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2)))) := by
            ring
        _ ≤ (‖1 - z ^ 2 / (A : ℂ) ^ 2‖ ^ 2 *
              Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * z.im))) *
              (ρ ^ 2 * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2)))) :=
            mul_le_mul (mul_le_mul h1z_sq hexp_lo (by positivity) (by norm_num))
              le_rfl (mul_nonneg (sq_nonneg ρ) hratio_nn) (by positivity)
        _ = ρ * (‖1 - z ^ 2 / (A : ℂ) ^ 2‖ ^ 2 * ρ * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2))) *
              Real.exp (-((ς + A ^ (-(1 / 2 : ℝ))) * z.im))) := by ring
    dsimp [H, R]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_left hJ_ge (show 0 ≤ (4 / 3 : ℝ) * Real.exp 1 by positivity)
    have hcancel : (4 / 3 : ℝ) * Real.exp 1 *
        ((3 / 4 : ℝ) * (Real.exp 1)⁻¹ * (ρ ^ 2 * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2))))) =
        ρ ^ 2 * (‖F (-(z ^ 2))‖ / airyEnv (-(z ^ 2))) := by
      field_simp [he_pos.ne']
    linarith only [hmul, hcancel]
  have hcont_lhs : ContinuousOn
      (fun φ : ℝ => H (-(((ρ : ℂ) * Complex.exp (φ * I)) ^ 2))) (Icc 0 π) := by
    have hF_φ : ContinuousOn (fun φ : ℝ => ‖F (-(((ρ : ℂ) * Complex.exp (φ * I)) ^ 2))‖) (Icc 0 π) :=
      (hF.analytic.continuousOn.comp (by fun_prop) fun φ _ => by
        rw [mem_closedBall_zero_iff, norm_neg, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hρ_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hR_le_A2).norm
    exact continuousOn_const.mul
      (hF_φ.div ((hcont_env.comp (by fun_prop)).continuousOn) fun _ _ => (airyEnv_pos _).ne')
  have hint_mono : ∫ φ in (0 : ℝ)..π, H (-(((ρ : ℂ) * Complex.exp (φ * I)) ^ 2)) ≤
      (4 / 3 : ℝ) * Real.exp 1 *
        (∫ φ in (0 : ℝ)..π, ρ * ‖J ((ρ : ℂ) * Complex.exp (φ * I))‖) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on
      (hcont_lhs.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hcont_Jφ.const_mul _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo hpt_φ
  unfold quantGoodCircleConst
  have he_pos := Real.exp_pos 1
  have h1 := mul_le_mul_of_nonneg_left hJφ_int_le (show 0 ≤ (8 / 3 : ℝ) * Real.exp 1 by positivity)
  dsimp only [M_avg] at h1
  linarith only [hint_mono, h1]

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_good_circle_l1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_good_circle_l1_bound

end FormalResearch.ModularBootstrap.Rigidity
