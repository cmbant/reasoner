module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryHardyLocal
public import FormalResearch.Special.AiryCftLemHp

/-!
# Carleson Budget Summability and Good-Circle Assembly (`TE.0'`, `teb:ml_circ` budget sum)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(114)–(120)`, specialized to `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`,
`r_∞ = 0`) on `Blowup.DensityHyp`.

Main declarations:
* `airy_local_budgets_sum_le`: uniform Carleson sum `∑_{j ∈ S} b_j ≤ C_B(C₀)` via the box Poisson
  estimate `box_poisson_kernel_le` and `Special.airyRoot_kernel_sum`.
* `airy_hardy_circle_and_budgets`: combined good-circle and Hardy-budget theorem at scale `r = E^{-2/3}`.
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

/-- Pointwise upper-box Poisson integral bound: for `0 < r_k`, `d = r_k / 4`, and
`Q = [x₀ - 2 d, x₀ + 2 d] × (0, 2 d]`,
`∫_Q (Im w / (π |w - t|²)) dA(w) ≤ d · 4 r_k² / ((t - x₀)² + r_k²)` for every `t : ℝ`. -/
private lemma box_poisson_kernel_le {x₀ r_k : ℝ} (hr_k : 0 < r_k) (t : ℝ) :
    ∫⁻ w in {w : ℂ |
        w.re ∈ Icc (x₀ - 2 * ((1 / 4 : ℝ) * r_k)) (x₀ + 2 * ((1 / 4 : ℝ) * r_k)) ∧
        w.im ∈ Ioc 0 (2 * ((1 / 4 : ℝ) * r_k))},
      ENNReal.ofReal (w.im / (π * Complex.normSq (w - (t : ℂ)))) ≤
      ENNReal.ofReal (((1 / 4 : ℝ) * r_k) * (4 * r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2))) := by
  set d : ℝ := (1 / 4 : ℝ) * r_k
  set Q : Set ℂ := {w : ℂ | w.re ∈ Icc (x₀ - 2 * d) (x₀ + 2 * d) ∧ w.im ∈ Ioc 0 (2 * d)}
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hpi := Real.pi_pos
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_Icc.preimage Complex.measurable_re).inter
      (measurableSet_Ioc.preimage Complex.measurable_im)
  set ψ : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (w.im / (π * Complex.normSq (w - (t : ℂ))))
  have hψ_meas : Measurable ψ := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact Complex.measurable_im.div
      (measurable_const.mul
        (Complex.continuous_normSq.comp (continuous_id.sub continuous_const)).measurable)
  rw [← lintegral_indicator hQ_meas, lemHp_lintegral_complex _ (hψ_meas.indicator hQ_meas)]
  have hslice : ∀ y : ℝ,
      (∫⁻ x : ℝ, Q.indicator ψ ((x : ℂ) + (y : ℂ) * I)) =
      (Ioc 0 (2 * d)).indicator
        (fun y => ∫⁻ x in Icc (x₀ - 2 * d) (x₀ + 2 * d),
          ENNReal.ofReal (y / (π * ((x - t) ^ 2 + y ^ 2)))) y := by
    intro y
    by_cases hy : y ∈ Ioc 0 (2 * d)
    · rw [Set.indicator_of_mem hy, ← lintegral_indicator measurableSet_Icc]
      congr 1; ext x
      have hmem : ((x : ℂ) + (y : ℂ) * I ∈ Q) ↔ x ∈ Icc (x₀ - 2 * d) (x₀ + 2 * d) := by
        simp [Q, hy.1, hy.2]
      have hnsq : Complex.normSq ((x : ℂ) + (y : ℂ) * I - (t : ℂ)) = (x - t) ^ 2 + y ^ 2 := by
        simp [Complex.normSq_apply]; ring
      by_cases hx : x ∈ Icc (x₀ - 2 * d) (x₀ + 2 * d)
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
        simp [ψ, hnsq]
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ x : ℝ, Q.indicator ψ ((x : ℂ) + (y : ℂ) * I) = 0 := fun x =>
        Set.indicator_of_notMem (fun hQ => hy (by simpa using hQ.2)) _
      simp [h0]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioc]
  by_cases hnear : |t - x₀| ≤ r_k
  · have hkern_ge : (1 / 2 : ℝ) ≤ r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq : (t - x₀) ^ 2 ≤ r_k ^ 2 := by
        rw [← sq_abs (t - x₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hnear 2
      linarith only [hsq]
    have hy_bd : ∀ y ∈ Ioc 0 (2 * d),
        ∫⁻ x in Icc (x₀ - 2 * d) (x₀ + 2 * d),
          ENNReal.ofReal (y / (π * ((x - t) ^ 2 + y ^ 2))) ≤ 1 := by
      intro y hy
      have hy_pos : 0 < y := hy.1
      have hcont_x : Continuous (fun x : ℝ => y / (π * ((x - t) ^ 2 + y ^ 2))) :=
        continuous_const.div (continuous_const.mul (by fun_prop)) fun x =>
          (mul_pos hpi (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy_pos))).ne'
      rw [← setLIntegral_congr Ioc_ae_eq_Icc,
        ← ofReal_integral_eq_lintegral_ofReal (hcont_x.integrableOn_Ioc)
          (Eventually.of_forall fun _ => by positivity),
        ← intervalIntegral.integral_of_le (by linarith only [hd_pos])]
      have hderiv : ∀ x ∈ Set.uIcc (x₀ - 2 * d) (x₀ + 2 * d),
          HasDerivAt (fun u : ℝ => Real.arctan ((u - t) / y) / π)
            (y / (π * ((x - t) ^ 2 + y ^ 2))) x := by
        intro x _
        have hd1 : HasDerivAt (fun u : ℝ => (u - t) / y) (1 / y) x := by
          simpa using ((hasDerivAt_id x).sub_const t).div_const y
        refine ((hd1.arctan).div_const π).congr_deriv ?_
        have hpos_den : 0 < (x - t) ^ 2 + y ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy_pos)
        field_simp [hy_pos.ne', hpi.ne', hpos_den.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_x.intervalIntegrable _ _)]
      have hi1 := Real.arctan_lt_pi_div_two ((x₀ + 2 * d - t) / y)
      have hi2 := Real.neg_pi_div_two_lt_arctan ((x₀ - 2 * d - t) / y)
      have hle1 : Real.arctan ((x₀ + 2 * d - t) / y) / π -
          Real.arctan ((x₀ - 2 * d - t) / y) / π ≤ 1 := by
        rw [← sub_div, div_le_one hpi]; linarith only [hi1, hi2]
      simpa using ENNReal.ofReal_le_ofReal hle1
    calc ∫⁻ y in Ioc 0 (2 * d), ∫⁻ x in Icc (x₀ - 2 * d) (x₀ + 2 * d),
          ENNReal.ofReal (y / (π * ((x - t) ^ 2 + y ^ 2)))
        ≤ ∫⁻ _ in Ioc 0 (2 * d), (1 : ℝ≥0∞) := setLIntegral_mono' measurableSet_Ioc hy_bd
      _ = ENNReal.ofReal (2 * d) := by
          rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
      _ ≤ ENNReal.ofReal (d * (4 * r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ≤ 4 * (r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2)) := by
            linarith only [hkern_ge]
          have := mul_le_mul_of_nonneg_left h1 hd_pos.le
          linarith only [this, show d * (4 * (r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2))) =
            d * (4 * r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2)) by ring]
  · push Not at hnear
    set C_far : ℝ := 16 * d / (π * ((t - x₀) ^ 2 + r_k ^ 2))
    have hpt_far : ∀ y ∈ Ioc 0 (2 * d), ∀ x ∈ Icc (x₀ - 2 * d) (x₀ + 2 * d),
        y / (π * ((x - t) ^ 2 + y ^ 2)) ≤ C_far := by
      intro y hy x hx
      have hxt_abs : (1 / 2 : ℝ) * |t - x₀| ≤ |x - t| := by
        have hxx0 : |x - x₀| ≤ 2 * d := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
        have htri : |t - x₀| ≤ |x - x₀| + |x - t| := by
          calc |t - x₀| = |(x - x₀) - (x - t)| := by congr 1; ring
            _ ≤ |x - x₀| + |x - t| := abs_sub _ _
        have h2d : 2 * d = (1 / 2 : ℝ) * r_k := by dsimp [d]; ring
        linarith only [htri, hxx0, hnear, h2d]
      have hden_ge : (1 / 8 : ℝ) * ((t - x₀) ^ 2 + r_k ^ 2) ≤ (x - t) ^ 2 + y ^ 2 := by
        have hsq1 : ((1 / 2 : ℝ) * |t - x₀|) ^ 2 ≤ |x - t| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hxt_abs 2
        rw [sq_abs, mul_pow, sq_abs] at hsq1
        have hsq2 : r_k ^ 2 ≤ (t - x₀) ^ 2 := by
          rw [← sq_abs (t - x₀)]; exact pow_le_pow_left₀ hr_k.le hnear.le 2
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
        linarith only [hsq1, hsq2, hy2]
      dsimp [C_far]
      rw [div_le_div_iff₀ (mul_pos hpi (lt_of_lt_of_le (by positivity) hden_ge))
        (by positivity)]
      have h1 : y * (π * ((t - x₀) ^ 2 + r_k ^ 2)) ≤ (2 * d) * (π * ((t - x₀) ^ 2 + r_k ^ 2)) :=
        mul_le_mul_of_nonneg_right hy.2 (by positivity)
      have h2 : (2 * d) * (π * ((t - x₀) ^ 2 + r_k ^ 2)) =
          16 * d * (π * ((1 / 8 : ℝ) * ((t - x₀) ^ 2 + r_k ^ 2))) := by ring
      have h3 : 16 * d * (π * ((1 / 8 : ℝ) * ((t - x₀) ^ 2 + r_k ^ 2))) ≤
          16 * d * (π * ((x - t) ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge hpi.le) (by positivity)
      linarith only [h1, h2, h3]
    calc ∫⁻ y in Ioc 0 (2 * d), ∫⁻ x in Icc (x₀ - 2 * d) (x₀ + 2 * d),
          ENNReal.ofReal (y / (π * ((x - t) ^ 2 + y ^ 2)))
        ≤ ∫⁻ _ in Ioc 0 (2 * d), ∫⁻ _ in Icc (x₀ - 2 * d) (x₀ + 2 * d),
            ENNReal.ofReal C_far :=
          setLIntegral_mono' measurableSet_Ioc fun y hy =>
            setLIntegral_mono' measurableSet_Icc fun x hx =>
              ENNReal.ofReal_le_ofReal (hpt_far y hy x hx)
      _ = ENNReal.ofReal (C_far * (4 * d) * (2 * d)) := by
          simp only [setLIntegral_const, Real.volume_Icc, Real.volume_Ioc, sub_zero,
            show x₀ + 2 * d - (x₀ - 2 * d) = 4 * d by ring]
          have hC_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
          rw [← ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (d * (4 * r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpi3 : 3 < π := Real.pi_gt_three
          have h_eq : C_far * (4 * d) * (2 * d) =
              (8 / π) * (d * (r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2))) := by
            dsimp [C_far, d]; field_simp [hpi.ne']; ring
          rw [h_eq]
          have h8_pi : 8 / π ≤ 4 := by rw [div_le_iff₀ hpi]; linarith only [hpi3]
          have hnn : 0 ≤ d * (r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2)) := by positivity
          have := mul_le_mul_of_nonneg_right h8_pi hnn
          linarith only [this, show 4 * (d * (r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2))) =
            d * (4 * r_k ^ 2 / ((t - x₀) ^ 2 + r_k ^ 2)) by ring]

/-- **Uniform Carleson sum of local budgets `quantLocalBudget`** (`TE.0'`, eq. `(118)`):
there exists `C_B > 0` depending **only on `C₀`** such that `∑_{j ∈ S} b_j ≤ C_B` for every
finite set `S` of band nodes (`2 ≤ j`, `|a_j| ≤ (9/4) r₀²`). -/
theorem airy_local_budgets_sum_le {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ {A ς η_tr uT r₀ : ℝ} {F : ℂ → ℂ} (S : Finset ℕ),
        10 ≤ r₀ → 9 * r₀ ≤ A → 0 ≤ ς →
        (ς + A ^ (-(1 / 2 : ℝ))) * ((3 / 2 : ℝ) * r₀) ≤ 1 →
        DensityHyp C₀ (A ^ 2) ς η_tr F uT →
        (∀ j ∈ S, 2 ≤ j ∧ |airyZero j| ≤ (9 / 4 : ℝ) * r₀ ^ 2) →
        ∑ j ∈ S, quantLocalBudget F A ς j ≤ C_B := by
  obtain ⟨K_kern, hK_kern⟩ := airyRoot_kernel_sum
  have hK_nn : 0 ≤ K_kern := by
    have := hK_kern 0 0; simp at this; exact this
  have hsum_p : Summable (fun j : ℕ => ((j : ℝ) ^ (-(4 / 3 : ℝ)))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set T_p : ℝ := ∑' j : ℕ, ((j : ℝ) ^ (-(4 / 3 : ℝ)))
  have hTp_nn : 0 ≤ T_p := tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _
  refine ⟨4 * K_kern + (6 * C₀ + 1) * T_p + 1, by positivity, ?_⟩
  intro A ς η_tr uT r₀ F S hr₀10 hA9 hς0 hς_r₀ hF hS
  have hr₀_pos : 0 < r₀ := by linarith only [hr₀10]
  have hA0 : 0 < A := by linarith only [hr₀_pos, hA9]
  set J : ℂ → ℂ := quantHardyJ F A ς
  have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
  have hper_j : ∀ j ∈ S,
      quantLocalBudget F A ς j ≤
        (∫ t in (-A)..A, ‖J (t : ℂ)‖ *
          (4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2))) +
        (6 * C₀ + 1) * ((j : ℝ) ^ (-(4 / 3 : ℝ))) := by
    intro j hjS
    obtain ⟨hj2, hj_range⟩ := hS j hjS
    obtain ⟨hx_sq3, hx_gt1, habs⟩ := airyZeroRoot_sq_ge_three hj2
    set x_j : ℝ := airyZeroRoot j
    set d_j : ℝ := quantNodeD j
    set r_k : ℝ := quantNodeKernR j
    have hx_pos : 0 < x_j := by linarith only [hx_gt1]
    have hd_pos : 0 < d_j := by dsimp [d_j, quantNodeD]; positivity
    have hr_k_pos : 0 < r_k := by dsimp [r_k, quantNodeKernR]; positivity
    have hd_rk : d_j = (1 / 4 : ℝ) * r_k := by dsimp [d_j, r_k, quantNodeD, quantNodeKernR]; ring
    have hpt_box : ∀ w ∈ quantNodeBox j,
        ENNReal.ofReal ‖J w‖ ≤
          (∫⁻ t in Ioo (-A) A, ENNReal.ofReal ‖J (t : ℂ)‖ *
            ENNReal.ofReal (w.im / (π * Complex.normSq (w - (t : ℂ))))) +
          ENNReal.ofReal (24 * π * C₀ * A ^ (-2 : ℝ) * d_j) := by
      intro w hw
      obtain ⟨hw_open, hw4, _⟩ := quantNodeBox_geom_and_omega hj2 hr₀10 hA9 hς0 hς_r₀ hj_range hw
      have hpois : ‖J w‖ ≤ (∫ t in (-A)..A, pDiam A w t * ‖J (t : ℂ)‖) +
          12 * π * C₀ * A ^ (-2 : ℝ) * w.im :=
        quantHardyJ_poisson_le hC0 hA0 hς0 hF hw_open hw4
      have harc : 12 * π * C₀ * A ^ (-2 : ℝ) * w.im ≤ 24 * π * C₀ * A ^ (-2 : ℝ) * d_j := by
        have := mul_le_mul_of_nonneg_left hw.2.2 (show 0 ≤ 12 * π * C₀ * A ^ (-2 : ℝ) by positivity)
        linarith only [this]
      have hJw_le : ‖J w‖ ≤ (∫ t in (-A)..A, pDiam A w t * ‖J (t : ℂ)‖) +
          24 * π * C₀ * A ^ (-2 : ℝ) * d_j := by linarith only [hpois, harc]
      have hdiam_nn : 0 ≤ ∫ t in (-A)..A, pDiam A w t * ‖J (t : ℂ)‖ :=
        intervalIntegral.integral_nonneg (by linarith only [hA0])
          fun t ht => mul_nonneg (quantHardy_pDiam_nonneg_on_Icc hw_open ht) (norm_nonneg _)
      refine (ENNReal.ofReal_le_ofReal hJw_le).trans ?_
      rw [ENNReal.ofReal_add hdiam_nn (by positivity)]
      refine add_le_add ?_ le_rfl
      rw [intervalIntegral.integral_of_le (by linarith only [hA0]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcont_p : ContinuousOn (fun t : ℝ => pDiam A w t * ‖J (t : ℂ)‖) (Icc (-A) A) := by
        refine ContinuousOn.mul ?_ ?_
        · unfold pDiam
          refine ContinuousOn.div (by fun_prop) (ContinuousOn.mul (by fun_prop) (by fun_prop))
            fun t ht => ?_
          have hwt_ne : w - (t : ℂ) ≠ 0 := fun h0 => by
            have := congrArg Complex.im (sub_eq_zero.mp h0)
            simp at this; linarith only [this, hw_open.2]
          have hAtw_ne : (A : ℂ) ^ 2 - (t : ℂ) * w ≠ 0 := fun h0 => by
            have hn := congrArg norm (sub_eq_zero.mp h0)
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0,
              norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
            have hlt : |t| * ‖w‖ ≤ A * (A / 4) :=
              mul_le_mul (abs_le.mpr ht) hw4 (norm_nonneg _) hA0.le
            nlinarith only [hn, hlt, hA0]
          exact mul_ne_zero (Complex.normSq_pos.mpr hwt_ne).ne' (Complex.normSq_pos.mpr hAtw_ne).ne'
        · exact (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
            exact abs_le.mpr ht).norm
      rw [ofReal_integral_eq_lintegral_ofReal (hcont_p.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht =>
          mul_nonneg (quantHardy_pDiam_nonneg_on_Icc hw_open (Ioo_subset_Icc_self ht))
            (norm_nonneg _)))]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      have hp_le := (pDiam_le hw_open.2
        (by rw [Complex.normSq_eq_norm_sq]; exact pow_lt_pow_left₀ hw_open.1 (norm_nonneg _) two_ne_zero)
        (abs_lt.mpr ht)).2.1
      rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖J (t : ℂ)‖]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _))
    let G_ker : ℂ → ℝ → ℝ≥0∞ := fun w t =>
      ENNReal.ofReal ‖J (t : ℂ)‖ * ENNReal.ofReal (w.im / (π * Complex.normSq (w - (t : ℂ))))
    have hcont_g : ContinuousOn (fun t : ℝ => ‖J (t : ℂ)‖) (Icc (-A) A) :=
      (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ht).norm
    have hG_aem : AEMeasurable (Function.uncurry G_ker)
        ((volume.restrict (quantNodeBox j)).prod (volume.restrict (Ioo (-A) A))) := by
      have ha1 : AEMeasurable (fun q : ℂ × ℝ => ENNReal.ofReal ‖J (q.2 : ℂ)‖)
          ((volume.restrict (quantNodeBox j)).prod (volume.restrict (Ioo (-A) A))) :=
        ((ENNReal.continuous_ofReal.comp_continuousOn
          (hcont_g.mono Ioo_subset_Icc_self)).aemeasurable measurableSet_Ioo).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
      have ha2 : AEMeasurable
          (fun q : ℂ × ℝ => ENNReal.ofReal (q.1.im / (π * Complex.normSq (q.1 - (q.2 : ℂ)))))
          ((volume.restrict (quantNodeBox j)).prod (volume.restrict (Ioo (-A) A))) :=
        (ENNReal.continuous_ofReal.measurable.comp
          ((Complex.measurable_im.comp measurable_fst).div
            (measurable_const.mul (Complex.continuous_normSq.measurable.comp
              (measurable_fst.sub (Complex.continuous_ofReal.measurable.comp measurable_snd)))))).aemeasurable
      exact ha1.mul ha2
    have h_swap : ∫⁻ w in quantNodeBox j, ∫⁻ t in Ioo (-A) A, G_ker w t ≤
        ENNReal.ofReal (d_j * ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
          (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2))) := by
      rw [lintegral_lintegral_swap hG_aem]
      have hcont_rhs : ContinuousOn
          (fun t : ℝ => d_j * (‖J (t : ℂ)‖ * (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2))))
          (Icc (-A) A) :=
        continuousOn_const.mul (hcont_g.mul (ContinuousOn.div continuousOn_const (by fun_prop)
          fun t _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr_k_pos)).ne'))
      rw [intervalIntegral.integral_of_le (by linarith only [hA0]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal
          (hcont_rhs.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall fun t => by positivity)]
      refine setLIntegral_mono' measurableSet_Ioo fun t _ => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hbox := box_poisson_kernel_le (x₀ := x_j) hr_k_pos t
      have hQ_eq : {w : ℂ | w.re ∈ Icc (x_j - 2 * ((1 / 4 : ℝ) * r_k))
          (x_j + 2 * ((1 / 4 : ℝ) * r_k)) ∧ w.im ∈ Ioc 0 (2 * ((1 / 4 : ℝ) * r_k))} =
          quantNodeBox j := by
        dsimp [quantNodeBox, x_j]; rw [← hd_rk]
      rw [hQ_eq, ← hd_rk] at hbox
      calc ENNReal.ofReal ‖J (t : ℂ)‖ *
            ∫⁻ w in quantNodeBox j, ENNReal.ofReal (w.im / (π * Complex.normSq (w - (t : ℂ))))
          ≤ ENNReal.ofReal ‖J (t : ℂ)‖ *
              ENNReal.ofReal (d_j * (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2))) :=
            mul_le_mul_right hbox _
        _ = ENNReal.ofReal
              (d_j * (‖J (t : ℂ)‖ * (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2)))) := by
            rw [← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; ring
    have hvol_box : volume (quantNodeBox j) = ENNReal.ofReal (8 * d_j ^ 2) := by
      rw [← setLIntegral_one, ← lintegral_indicator (quantNodeBox_measurable j),
        lemHp_lintegral_complex _ (measurable_const.indicator (quantNodeBox_measurable j))]
      have hsl : ∀ y : ℝ, (∫⁻ x : ℝ, (quantNodeBox j).indicator (fun _ => (1 : ℝ≥0∞))
          ((x : ℂ) + (y : ℂ) * I)) =
          (Ioc 0 (2 * d_j)).indicator (fun _ => ENNReal.ofReal (4 * d_j)) y := by
        intro y
        by_cases hy : y ∈ Ioc 0 (2 * d_j)
        · rw [Set.indicator_of_mem hy]
          have heq : (fun x : ℝ => (quantNodeBox j).indicator (fun _ => (1 : ℝ≥0∞))
              ((x : ℂ) + (y : ℂ) * I)) =
              (Icc (x_j - 2 * d_j) (x_j + 2 * d_j)).indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext x; simp [quantNodeBox, x_j, d_j, hy.1, hy.2, Set.indicator]
          rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
          congr 1; ring
        · rw [Set.indicator_of_notMem hy]
          have h0 : ∀ x : ℝ, (quantNodeBox j).indicator (fun _ => (1 : ℝ≥0∞))
              ((x : ℂ) + (y : ℂ) * I) = 0 := fun x =>
            Set.indicator_of_notMem (fun hQ => hy (by simpa [d_j] using hQ.2)) _
          simp [h0]
      simp_rw [hsl]
      rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hbox_tot : ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖J w‖ ≤
        ENNReal.ofReal (d_j * (∫ t in (-A)..A, ‖J (t : ℂ)‖ *
          (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2))) +
          192 * π * C₀ * A ^ (-2 : ℝ) * d_j ^ 3) := by
      calc ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖J w‖
          ≤ ∫⁻ w in quantNodeBox j,
              ((∫⁻ t in Ioo (-A) A, G_ker w t) +
                ENNReal.ofReal (24 * π * C₀ * A ^ (-2 : ℝ) * d_j)) :=
            setLIntegral_mono' (quantNodeBox_measurable j) hpt_box
        _ = (∫⁻ w in quantNodeBox j, ∫⁻ t in Ioo (-A) A, G_ker w t) +
              ENNReal.ofReal (24 * π * C₀ * A ^ (-2 : ℝ) * d_j) * volume (quantNodeBox j) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ ENNReal.ofReal (d_j * ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
              (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2))) +
            ENNReal.ofReal (24 * π * C₀ * A ^ (-2 : ℝ) * d_j) * ENNReal.ofReal (8 * d_j ^ 2) :=
            add_le_add h_swap (by rw [hvol_box])
        _ = _ := by
            have hdiam_nn : 0 ≤ d_j * ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
                (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2)) :=
              mul_nonneg hd_pos.le (intervalIntegral.integral_nonneg (by linarith only [hA0])
                fun t _ => by positivity)
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hdiam_nn (by positivity)]
            congr 1; ring
    have hdiam_nn : 0 ≤ ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
        (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2)) :=
      intervalIntegral.integral_nonneg (by linarith only [hA0]) fun t _ => by positivity
    have htoReal : d_j⁻¹ * (∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖J w‖).toReal ≤
        (∫ t in (-A)..A, ‖J (t : ℂ)‖ * (4 * r_k ^ 2 / ((t - x_j) ^ 2 + r_k ^ 2))) +
          192 * π * C₀ * A ^ (-2 : ℝ) * d_j ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbox_tot
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd_pos.le)
      refine h2.trans_eq ?_
      rw [mul_add, inv_mul_cancel_left₀ hd_pos.ne']
      congr 1
      field_simp [hd_pos.ne']
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hX_m2_le : (1 + |airyZero j|) ^ (-2 : ℝ) ≤ (j : ℝ) ^ (-(4 / 3 : ℝ)) := by
      have h6 := airyZeroRoot_sixth_ge (ℓ := j) (by omega)
      have hx4 : (j : ℝ) ^ (4 / 3 : ℝ) ≤ x_j ^ 4 := by
        have hpow : ((j : ℝ) ^ (4 / 3 : ℝ)) ^ 3 ≤ (x_j ^ 4) ^ 3 := by
          have hlhs : ((j : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (j : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast ((j : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hj_pos.le,
              ← Real.rpow_natCast (j : ℝ) 4]; norm_num
          rw [hlhs, show (x_j ^ 4) ^ 3 = (x_j ^ 6) ^ 2 by ring]
          have hj_ge2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            nlinarith only [this]
          have h12 : (j : ℝ) ^ 4 ≤ (12 * (j : ℝ) ^ 2) ^ 2 := by nlinarith only [hj_ge2]
          exact h12.trans (pow_le_pow_left₀ (by positivity) h6 2)
        exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
      have hX2 : x_j ^ 4 ≤ (1 + |airyZero j|) ^ (2 : ℝ) := by
        rw [Real.rpow_two, habs]; nlinarith only [sq_nonneg x_j]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hj_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hj_pos _) (hx4.trans hX2)
    have harc_tail : 192 * π * C₀ * A ^ (-2 : ℝ) * d_j ^ 2 ≤
        6 * C₀ * (j : ℝ) ^ (-(4 / 3 : ℝ)) := by
      have hA_ge90 : 90 ≤ A := by linarith only [hr₀10, hA9]
      have hA_m2 : A ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hA_ge90]) (by norm_num)
      have hd2_le : d_j ^ 2 ≤ (1 / 144 : ℝ) * (1 + |airyZero j|) ^ (-2 : ℝ) := by
        dsimp [d_j, quantNodeD]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, habs, div_pow, one_pow, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 12 * (1 + x_j ^ 2) ≤ 16 * x_j ^ 2 := by linarith only [hx_sq3]
        have hsq := pow_le_pow_left₀ (by positivity) this 2
        linarith only [hsq]
      have hpi_lt4 : π < 4 := Real.pi_lt_four
      have h1 : 192 * π * C₀ * A ^ (-2 : ℝ) ≤ 768 * C₀ := by
        have h_a : 192 * π * C₀ * A ^ (-2 : ℝ) ≤ 192 * π * C₀ * 1 :=
          mul_le_mul_of_nonneg_left hA_m2 (by positivity)
        nlinarith only [h_a, hpi_lt4, hC0]
      calc 192 * π * C₀ * A ^ (-2 : ℝ) * d_j ^ 2
          ≤ (768 * C₀) * ((1 / 144 : ℝ) * (1 + |airyZero j|) ^ (-2 : ℝ)) :=
            mul_le_mul h1 hd2_le (by positivity) (by positivity)
        _ ≤ 6 * C₀ * (j : ℝ) ^ (-(4 / 3 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hX_m2_le (show 0 ≤ (16 / 3 : ℝ) * C₀ by positivity)
            nlinarith only [this, hC0, Real.rpow_nonneg hj_pos.le (-(4 / 3 : ℝ))]
    unfold quantLocalBudget
    linarith only [htoReal, hX_m2_le, harc_tail]
  have hsum_step := Finset.sum_le_sum hper_j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have hcont_J : ContinuousOn (fun t : ℝ => ‖J (t : ℂ)‖) (Icc (-A) A) :=
    (hanJ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ht).norm
  have hint_each : ∀ j ∈ S, IntervalIntegrable
      (fun t : ℝ => ‖J (t : ℂ)‖ *
        (4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2)))
      volume (-A) A := fun j _ => by
    have hr_pos : 0 < quantNodeKernR j := by
      unfold quantNodeKernR; have := airyZeroRoot_pos j; positivity
    exact (hcont_J.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun t _ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr_pos)).ne')).intervalIntegrable_of_Icc
      (by linarith only [hA0])
  have hsum_int : ∑ j ∈ S, (∫ t in (-A)..A, ‖J (t : ℂ)‖ *
        (4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2))) =
      ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
        (∑ j ∈ S, 4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2)) := by
    rw [← intervalIntegral.integral_finsetSum hint_each]
    exact intervalIntegral.integral_congr fun t _ => by rw [Finset.mul_sum]
  have hkern_S : ∀ t : ℝ,
      ∑ j ∈ S, 4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2) ≤
        4 * K_kern := by
    intro t
    have hfactor : ∑ j ∈ S, 4 * quantNodeKernR j ^ 2 /
          ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2) =
        4 * ∑ j ∈ S, quantNodeKernR j ^ 2 /
          ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let N_max : ℕ := S.sup id
    have hinj : Set.InjOn (fun j : ℕ => j - 1) (S : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have h1 := (hS j₁ hj₁).1
      have h2 := (hS j₂ hj₂).1
      omega
    have himg_eq : ∑ j ∈ S, quantNodeKernR j ^ 2 /
          ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2) =
        ∑ n ∈ S.image (fun j => j - 1),
          (1 / (4 * airyZeroRoot (n + 1) ^ 2)) ^ 2 /
            ((t - airyZeroRoot (n + 1)) ^ 2 + (1 / (4 * airyZeroRoot (n + 1) ^ 2)) ^ 2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j - 1 + 1 = j := by have := (hS j hj).1; omega
      simp only [quantNodeKernR, hj1]
    rw [himg_eq]
    have hsub_range : S.image (fun j => j - 1) ⊆ Finset.range N_max := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      have hj_le : j ≤ N_max := Finset.le_sup (f := id) hj
      have hj2 := (hS j hj).1
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => by positivity).trans
      (hK_kern t N_max)
  have hint_sum_le : ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
        (∑ j ∈ S, 4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2)) ≤
      4 * K_kern := by
    have hmono : ∫ t in (-A)..A, ‖J (t : ℂ)‖ *
          (∑ j ∈ S, 4 * quantNodeKernR j ^ 2 / ((t - airyZeroRoot j) ^ 2 + quantNodeKernR j ^ 2)) ≤
        ∫ t in (-A)..A, ‖J (t : ℂ)‖ * (4 * K_kern) :=
      intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hA0])
        (by
          have := IntervalIntegrable.sum S hint_each
          refine this.congr fun t _ => ?_
          simp [Finset.mul_sum])
        ((hcont_J.mul continuousOn_const).intervalIntegrable_of_Icc (by linarith only [hA0]))
        fun t _ => mul_le_mul_of_nonneg_left (hkern_S t) (norm_nonneg _)
    refine hmono.trans ?_
    rw [intervalIntegral.integral_mul_const]
    have hd := quantHardyJ_diam_integral_le hA0 hF
    nlinarith only [hd, hK_nn]
  have htsum_le : ∑ j ∈ S, ((j : ℝ) ^ (-(4 / 3 : ℝ))) ≤ T_p :=
    hsum_p.sum_le_tsum S fun j _ => Real.rpow_nonneg (Nat.cast_nonneg j) _
  have htail_le : (6 * C₀ + 1) * ∑ j ∈ S, ((j : ℝ) ^ (-(4 / 3 : ℝ))) ≤ (6 * C₀ + 1) * T_p :=
    mul_le_mul_of_nonneg_left htsum_le (by positivity)
  rw [hsum_int] at hsum_step
  linarith only [hsum_step, hint_sum_le, htail_le]

/-- **Proposition `TE.0'` (`teb:quant_c1_hb`): good circle and Hardy budgets combined**
(`CFT/common/two_edge_bootstrap.tex`, eqs. `(97)`, `(110)`, `(118)`), at
`(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `r_∞ = 0`):
for every `0 < C₀`, there exist `C_circ > 0` and `C_B > 0` depending **only on `C₀`** such that
for any `DensityHyp C₀ (A²) ς η_tr F uT` and target scale `113 ≤ r` with `6 √(2 r) ≤ A`,
`0 ≤ ς`, and `(ς + A^{-1/2}) √(2 r) ≤ 1`:
1. there exist a good radius `R ∈ [(8/9) r, 2 r]` and `N : ℕ` with `LowerGoodCircle N R` and
   `R * ∫_{-π}^π ‖F(R e^{iθ})‖ / airyEnv(R e^{iθ}) dθ ≤ C_circ`;
2. the positive local budgets `b_j = quantLocalBudget F A ς j` satisfy `∑_{j ∈ S} b_j ≤ C_B` for
   every finite set `S` of band nodes (`2 ≤ j`, `|a_j| ≤ 2 r`), together with the local `C²`
   Cauchy bounds on `closedBall a_j (c_* (1 + |a_j|)^{-1/2})` (`0 < c_* ≤ 1/60`). -/
theorem airy_hardy_circle_and_budgets {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ (C_circ C_B : ℝ), 0 < C_circ ∧ 0 < C_B ∧
      ∀ {A ς η_tr uT r : ℝ} {F : ℂ → ℂ},
        113 ≤ r → 6 * √(2 * r) ≤ A → 0 ≤ ς →
        (ς + A ^ (-(1 / 2 : ℝ))) * √(2 * r) ≤ 1 →
        DensityHyp C₀ (A ^ 2) ς η_tr F uT →
        (∃ (R : ℝ) (N : ℕ),
          (8 / 9 : ℝ) * r ≤ R ∧ R ≤ 2 * r ∧
          LowerGoodCircle N R ∧
          R * (∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) ≤ C_circ) ∧
        (∀ j : ℕ, 0 < quantLocalBudget F A ς j) ∧
        (∀ S : Finset ℕ, (∀ j ∈ S, 2 ≤ j ∧ |airyZero j| ≤ 2 * r) →
          ∑ j ∈ S, quantLocalBudget F A ς j ≤ C_B) ∧
        (∀ {j : ℕ} {c_star : ℝ} {z : ℂ},
          2 ≤ j → |airyZero j| ≤ 2 * r → 0 < c_star → c_star ≤ 1 / 60 →
          z ∈ closedBall (airyZero j : ℂ) (c_star * (1 + |airyZero j|) ^ (-(1 / 2 : ℝ))) →
          let X := 1 + |airyZero j|
          let b_j := quantLocalBudget F A ς j
          ‖F z‖ ≤ 46 * X ^ (1 / 2 : ℝ) * b_j ∧
          ‖deriv F z‖ ≤ 46 * c_star ^ (-1 : ℝ) * X * b_j ∧
          ‖iteratedDeriv 2 F z‖ ≤ 92 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j) := by
  obtain ⟨C_B, hCB_pos, hCB⟩ := airy_local_budgets_sum_le hC0
  refine ⟨quantGoodCircleConst C₀, C_B, quantGoodCircleConst_pos hC0, hCB_pos, ?_⟩
  intro A ς η_tr uT r F hr113 hA6 hς0 hς_r hF
  set r₀ : ℝ := (2 / 3 : ℝ) * √(2 * r)
  have hr_pos : 0 < r := by linarith only [hr113]
  have hr₀_sq : r₀ ^ 2 = (8 / 9 : ℝ) * r := by
    dsimp [r₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h94_sq : (9 / 4 : ℝ) * r₀ ^ 2 = 2 * r := by rw [hr₀_sq]; ring
  have hr₀10 : 10 ≤ r₀ := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ r₀ := by dsimp [r₀]; positivity
    have : r₀ ^ 2 < 10 ^ 2 := pow_lt_pow_left₀ hlt hnn two_ne_zero
    linarith only [this, hr₀_sq, hr113]
  have hA9 : 9 * r₀ ≤ A := by
    have : 9 * r₀ = 6 * √(2 * r) := by dsimp [r₀]; ring
    linarith only [this, hA6]
  have hς_r₀ : (ς + A ^ (-(1 / 2 : ℝ))) * ((3 / 2 : ℝ) * r₀) ≤ 1 := by
    have : (3 / 2 : ℝ) * r₀ = √(2 * r) := by dsimp [r₀]; ring
    rwa [this]
  refine ⟨?_, quantLocalBudget_pos F A ς, ?_, ?_⟩
  · obtain ⟨R, N, hlo, hhi, hgood, hint⟩ :=
      airy_good_circle_l1_bound hC0 hς0 hr₀10 hA9 hς_r₀ hF
    rw [hr₀_sq] at hlo
    rw [h94_sq] at hhi
    exact ⟨R, N, hlo, hhi, hgood, hint⟩
  · intro S hS
    refine hCB S hr₀10 hA9 hς0 hς_r₀ hF fun j hj => ?_
    rw [h94_sq]; exact hS j hj
  · intro j c_star z hj2 hj_r hc_pos hc_60 hz
    exact quantLocalBudget_c2_bounds hj2 hr₀10 hA9 hς0 hς_r₀ (by rwa [h94_sq]) hc_pos hc_60 hF hz

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_local_budgets_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_local_budgets_sum_le

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_hardy_circle_and_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_hardy_circle_and_budgets

end FormalResearch.ModularBootstrap.Rigidity
