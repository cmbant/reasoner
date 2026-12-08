module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryHardyCircle
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.AiryDiscBounds
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuadratureBounds
public import FormalResearch.Special.AiryCftQSampleZeros

/-!
# Local Hardy Budgets and `C²` Node Bounds (`TE.0'`, `teb:ml_circ` local budgets)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(102)–(111)`, at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `r_∞ = 0`) on
`Blowup.DensityHyp`.

Main declarations:
* `densityHyp_conj`: Schwarz reflection `F (star u) = star (F u)` on `closedBall 0 R_dom`.
* `quantNodeKernR`, `quantNodeD`, `quantNodeBox`, `quantLocalBudget`: upper half-box `Q_j^+`
  around `x_j = √(-a_j)` of half-width `2 d_j`, `d_j = 1 / (16 x_j²)`, and local budget `b_j`.
* `quantLocalBudget_c2_bounds`: local `C²` Cauchy bounds on
  `closedBall a_j (c_* (1 + |a_j|)^{-1/2})` (`0 < c_* ≤ 1/60`) with constants `46`, `46 c_*⁻¹`,
  `92 c_*⁻²` matching `airy_node_deriv_backshift` from `QuantAiryLandau.lean`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.CtHalfDiscPoisson
open FormalResearch.HalfDiscCauchy

/-! ### Section 1: Schwarz Reflection and Local Disc Area Mean -/

private lemma measurable_indicator_of_continuousOn {S K : Set ℂ} {z_def : ℂ}
    (hS : MeasurableSet S) (hSK : S ⊆ K) (hz : z_def ∈ K)
    {ψ : ℂ → ℝ≥0∞} (hψ : ContinuousOn ψ K) :
    Measurable (S.indicator ψ) := by
  classical
  let f_raw : ℂ → ℂ := S.piecewise id (fun _ => z_def)
  have hf_meas : Measurable f_raw := Measurable.piecewise hS measurable_id measurable_const
  have hf_mem : ∀ w, f_raw w ∈ K := fun w => by
    by_cases hw : w ∈ S
    · simp only [f_raw, Set.piecewise_eq_of_mem _ _ _ hw, id_eq]; exact hSK hw
    · simp only [f_raw, Set.piecewise_eq_of_notMem _ _ _ hw]; exact hz
  let cSub : ℂ → K := fun w => ⟨f_raw w, hf_mem w⟩
  have hcomp : Measurable (fun w => ψ (cSub w)) :=
    hψ.domRestrict.measurable.comp (Measurable.subtype_mk hf_meas)
  have heq : S.indicator ψ = S.indicator (fun w => ψ (cSub w)) := by
    ext w
    by_cases hw : w ∈ S
    · simp [cSub, f_raw, hw]
    · simp [hw]
  rw [heq]
  exact hcomp.indicator hS

/-- Schwarz reflection `F (star u) = star (F u)` on `closedBall 0 R_dom` for any
`DensityHyp C₀ R_dom ς η_tr F uT` with `0 < R_dom`. -/
lemma densityHyp_conj {C₀ R_dom ς η_tr uT : ℝ} {F : ℂ → ℂ}
    (hR : 0 < R_dom) (hF : DensityHyp C₀ R_dom ς η_tr F uT)
    {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) R_dom) :
    F (star u) = star (F u) := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) R_dom).exists_thickening_subset_open
      (isOpen_analyticAt ℂ F) hF.analytic
  let r_ball : ℝ := R_dom + δ
  have hr_sub : ball (0 : ℂ) r_ball ⊆ {w : ℂ | AnalyticAt ℂ F w} := fun z hz => by
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    by_cases hz0 : ‖z‖ ≤ R_dom
    · exact ⟨z, mem_closedBall_zero_iff.mpr hz0, by simpa⟩
    · push Not at hz0
      have hz_pos : 0 < ‖z‖ := lt_trans hR hz0
      let w : ℂ := ((R_dom / ‖z‖ : ℝ) : ℂ) * z
      have hw_mem : w ∈ closedBall (0 : ℂ) R_dom := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hR.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
      have hw_dist : dist z w < δ := by
        rw [dist_eq_norm]
        have hdiff : z - w = ((1 - R_dom / ‖z‖ : ℝ) : ℂ) * z := by dsimp [w]; push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz_pos).mpr hz0.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
        rw [mem_ball_zero_iff] at hz
        linarith only [hz]
      exact ⟨w, hw_mem, hw_dist⟩
  have hF1_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) r_ball) := hr_sub
  let F2 : ℂ → ℂ := fun z => star (F (star z))
  have hF2_diff : DifferentiableOn ℂ F2 (ball (0 : ℂ) r_ball) := by
    intro z hz
    have hsz : star z ∈ ball (0 : ℂ) r_ball := by simpa [mem_ball_zero_iff] using hz
    have hda := (hF1_an (star z) hsz).differentiableAt.hasDerivAt
    have hd_conj : HasDerivAt F2 (star (deriv F (star z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have ht_f := hda.tendsto_slope_zero
      have hstar_t : Tendsto (fun h : ℂ => star h) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using (continuous_star.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with h hh; simpa using hh⟩
      refine (continuous_star.continuousAt.tendsto.comp (ht_f.comp hstar_t)).congr'
        (Eventually.of_forall fun h => ?_)
      simp only [Function.comp_apply, smul_eq_mul, F2, star_add, star_mul, star_inv₀, star_sub,
        star_star]
      ring
    exact hd_conj.differentiableAt.differentiableWithinAt
  have hF2_an : AnalyticOnNhd ℂ F2 (ball (0 : ℂ) r_ball) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hF2_diff
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F2 z = F z := by
    rw [frequently_nhdsWithin_iff, nhds_basis_ball.frequently_iff]
    intro ε hε
    let x : ℝ := min (ε / 2) (R_dom / 2)
    have hx_pos : 0 < x := lt_min (half_pos hε) (half_pos hR)
    have hx_mem : x ∈ Icc (-R_dom) R_dom :=
      ⟨by linarith only [hR, hx_pos], (min_le_right _ _).trans (by linarith only [hR])⟩
    have him : (F (x : ℂ)).im = 0 := hF.real x hx_mem
    refine ⟨(x : ℂ), ?_, ?_, Complex.ofReal_ne_zero.mpr hx_pos.ne'⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [F2, Complex.star_def, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr him]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) r_ball := mem_ball_self (by linarith only [hR, hδ_pos])
  have hu_ball : u ∈ ball (0 : ℂ) r_ball :=
    closedBall_subset_ball (by linarith only [hδ_pos] : R_dom < r_ball) hu
  have heq := hF2_an.eqOn_of_preconnected_of_frequently_eq hF1_an
    (convex_ball (0 : ℂ) r_ball).isPreconnected h0_mem hfreq hu_ball
  calc F (star u) = star (F2 u) := by simp [F2]
    _ = star (F u) := by rw [heq]

private lemma local_circle_lower {g : ℂ → ℂ} {z₀ : ℂ} {a : ℝ} (ha : 0 < a)
    (hg : DiffContOnCl ℂ g (ball z₀ a)) :
    ENNReal.ofReal (2 * π * ‖g z₀‖) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ‖g (circleMap z₀ a θ)‖ := by
  have hpi := Real.pi_pos
  have hmv : Real.circleAverage g z₀ a = g z₀ := by
    have hdc : DiffContOnCl ℂ g (ball z₀ |a|) := by rwa [abs_of_pos ha]
    exact hdc.circleAverage
  have hcont : Continuous (fun θ : ℝ => ‖g (circleMap z₀ a θ)‖) := by
    refine (hg.2.comp_continuous (continuous_circleMap z₀ a) fun θ => ?_).norm
    rw [closure_ball z₀ ha.ne', mem_closedBall, dist_eq_norm, circleMap_sub_center,
      norm_circleMap_zero, abs_of_pos ha]
  have h1 : ‖g z₀‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ a θ)‖ := by
    rw [Real.circleAverage_def] at hmv
    calc ‖g z₀‖ = ‖(2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), g (circleMap z₀ a θ)‖ := by rw [hmv]
      _ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap z₀ a θ)‖ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        exact intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by positivity)
  have h2 : ∫ θ in (-π)..(-π + 2 * π), ‖g (circleMap z₀ a θ)‖ =
      ∫ θ in (0 : ℝ)..(0 + 2 * π), ‖g (circleMap z₀ a θ)‖ :=
    Function.Periodic.intervalIntegral_add_eq
      (fun x => by show ‖g (circleMap z₀ a (x + 2 * π))‖ = ‖g (circleMap z₀ a x)‖; rw [periodic_circleMap])
      (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h2
  have h3 : 2 * π * ‖g z₀‖ ≤ ∫ θ in (-π)..π, ‖g (circleMap z₀ a θ)‖ := by
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have hint : IntegrableOn (fun θ : ℝ => ‖g (circleMap z₀ a θ)‖) (Ioo (-π) π) :=
    (hcont.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  calc ENNReal.ofReal (2 * π * ‖g z₀‖)
      ≤ ENNReal.ofReal (∫ θ in (-π)..π, ‖g (circleMap z₀ a θ)‖) := ENNReal.ofReal_le_ofReal h3
    _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ‖g (circleMap z₀ a θ)‖ := by
        rw [intervalIntegral.integral_of_le (by linarith only [hpi]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _)]

/-- Local area mean-value inequality on `ball z₀ d` for `g` analytic on `closedBall z₀ d`. -/
private lemma local_area_mean {g : ℂ → ℂ} {z₀ : ℂ} {d : ℝ} (hd : 0 < d)
    (hg : AnalyticOnNhd ℂ g (closedBall z₀ d)) :
    ENNReal.ofReal (π * d ^ 2 * ‖g z₀‖) ≤
      ∫⁻ w in ball z₀ d, ENNReal.ofReal ‖g w‖ := by
  have hpi := Real.pi_pos
  rw [← lintegral_indicator measurableSet_ball]
  have hshift : ∫⁻ w, (ball z₀ d).indicator (fun w => ENNReal.ofReal ‖g w‖) w =
      ∫⁻ w, (ball (0 : ℂ) d).indicator (fun w => ENNReal.ofReal ‖g (z₀ + w)‖) w := by
    rw [← lintegral_add_left_eq_self
      (fun w => (ball z₀ d).indicator (fun w => ENNReal.ofReal ‖g w‖) w) z₀]
    congr 1; ext w
    simp [Set.indicator, mem_ball, dist_eq_norm]
  rw [hshift, ← Complex.lintegral_comp_polarCoord_symm]
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
    push_cast; ring
  set f : ℂ → ℝ≥0∞ := (ball (0 : ℂ) d).indicator (fun w => ENNReal.ofReal ‖g (z₀ + w)‖) with hf
  have hsub : Ioo (0 : ℝ) d ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono (fun a ha => ha.1) subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  simp_rw [hsymm]
  have hc : Continuous (fun p : ℝ × ℝ => circleMap z₀ p.1 p.2) := by unfold circleMap; fun_prop
  have hcont_pol_real : ContinuousOn
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * ‖g (circleMap z₀ p.1 p.2)‖))
      (Ioo (0 : ℝ) d ×ˢ Ioo (-π) π) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn.mul ?_)
    refine (hg.continuousOn.comp hc.continuousOn fun p hp => ?_).norm
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp.1.1]
    exact hp.1.2.le
  have haem_pol : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ENNReal.ofReal ‖g (circleMap z₀ p.1 p.2)‖)
      (volume.restrict (Ioo (0 : ℝ) d ×ˢ Ioo (-π) π)) := by
    refine (hcont_pol_real.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact Eventually.of_forall fun p hp => ENNReal.ofReal_mul hp.1.1.le
  have hcongr_pol : ∫⁻ p in Ioo (0 : ℝ) d ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 • f (circleMap 0 p.1 p.2) =
      ∫⁻ p in Ioo (0 : ℝ) d ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 * ENNReal.ofReal ‖g (circleMap z₀ p.1 p.2)‖ := by
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have hmem : circleMap 0 p.1 p.2 ∈ ball (0 : ℂ) d := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hp.1.1]; exact hp.1.2
    rw [smul_eq_mul, hf, Set.indicator_of_mem hmem]
    congr 2
    simp [circleMap]
  rw [hcongr_pol, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact haem_pol)]
  have hid : ∫⁻ a in Ioo (0 : ℝ) d, ENNReal.ofReal a = ENNReal.ofReal (d ^ 2 / 2) := by
    have hint : IntegrableOn (fun a : ℝ => a) (Ioo 0 d) :=
      (continuous_id.integrableOn_Icc (a := 0) (b := d)).mono_set Ioo_subset_Icc_self
    have h := ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun a ha => ha.1.le))
    rw [← h, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hd.le, integral_id]
    ring_nf
  calc ENNReal.ofReal (π * d ^ 2 * ‖g z₀‖)
      = ENNReal.ofReal (d ^ 2 / 2) * ENNReal.ofReal (2 * π * ‖g z₀‖) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ∫⁻ a in Ioo (0 : ℝ) d, ENNReal.ofReal a * ENNReal.ofReal (2 * π * ‖g z₀‖) := by
        rw [← hid, lintegral_mul_const _ ENNReal.measurable_ofReal]
    _ ≤ ∫⁻ a in Ioo (0 : ℝ) d, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal a * ENNReal.ofReal ‖g (circleMap z₀ a θ)‖ := by
        refine setLIntegral_mono' measurableSet_Ioo fun a ha => ?_
        have hsub_a : closedBall z₀ a ⊆ closedBall z₀ d := closedBall_subset_closedBall ha.2.le
        have hdc_a : DiffContOnCl ℂ g (ball z₀ a) :=
          ⟨(hg.differentiableOn.mono (ball_subset_closedBall.trans hsub_a)),
            (hg.mono hsub_a).continuousOn.mono closure_ball_subset_closedBall⟩
        have hm_θ : Measurable (fun θ : ℝ => ENNReal.ofReal ‖g (circleMap z₀ a θ)‖) := by
          refine ENNReal.continuous_ofReal.measurable.comp ?_
          exact ((hg.mono hsub_a).continuousOn.comp_continuous (continuous_circleMap z₀ a) fun θ => by
            rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
              abs_of_pos ha.1]).norm.measurable
        rw [lintegral_const_mul _ hm_θ]
        exact mul_le_mul_right (local_circle_lower ha.1 hdc_a) _

/-! ### Section 2: Node Box `quantNodeBox`, Local Budget `quantLocalBudget`, and `C²` Bounds -/

/-- Separation kernel scale `r_kern(j) = 1 / (4 x_j²)` matching `Special.airyRoot_kernel_sum`. -/
noncomputable def quantNodeKernR (j : ℕ) : ℝ :=
  1 / (4 * airyZeroRoot j ^ 2)

/-- Local box radius `d_j = 1 / (16 x_j²) = (1/4) r_kern(j)` at node `j`. -/
noncomputable def quantNodeD (j : ℕ) : ℝ :=
  1 / (16 * airyZeroRoot j ^ 2)

/-- Upper half-box `Q_j^+ = [x_j - 2 d_j, x_j + 2 d_j] × (0, 2 d_j]` around `x_j = √(-a_j)`. -/
def quantNodeBox (j : ℕ) : Set ℂ :=
  {w : ℂ |
    w.re ∈ Icc (airyZeroRoot j - 2 * quantNodeD j) (airyZeroRoot j + 2 * quantNodeD j) ∧
    w.im ∈ Ioc 0 (2 * quantNodeD j)}

/-- Local Hardy budget `b_j = d_j⁻¹ ∫_{Q_j^+} ‖J(w)‖ dA + (1 + |a_j|)⁻²` (`TE.0'`, local Hardy budgets). -/
noncomputable def quantLocalBudget (F : ℂ → ℂ) (A ς : ℝ) (j : ℕ) : ℝ :=
  (quantNodeD j)⁻¹ *
    (∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖).toReal +
    (1 + |airyZero j|) ^ (-2 : ℝ)

lemma quantNodeBox_measurable (j : ℕ) : MeasurableSet (quantNodeBox j) :=
  (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Ioc.preimage Complex.measurable_im)

lemma quantLocalBudget_pos (F : ℂ → ℂ) (A ς : ℝ) (j : ℕ) :
    0 < quantLocalBudget F A ς j := by
  unfold quantLocalBudget quantNodeD
  have h1 : 0 ≤ (1 / (16 * airyZeroRoot j ^ 2))⁻¹ *
      (∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖).toReal :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have h2 : 0 < (1 + |airyZero j|) ^ (-2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith only [h1, h2]

lemma airyZeroRoot_sq_ge_three {j : ℕ} (hj : 2 ≤ j) :
    3 ≤ airyZeroRoot j ^ 2 ∧ 1 < airyZeroRoot j ∧ |airyZero j| = airyZeroRoot j ^ 2 := by
  have h6 := airyZeroRoot_sixth_ge (ℓ := j) (by omega)
  have hj2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith only [this]
  have h48 : (27 : ℝ) < airyZeroRoot j ^ 6 := by linarith only [h6, hj2]
  have hsq_ge3 : 3 ≤ airyZeroRoot j ^ 2 := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ airyZeroRoot j ^ 2 := sq_nonneg _
    have : (airyZeroRoot j ^ 2) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ hlt hnn (by norm_num)
    linarith only [this, h48]
  have hgt1 : 1 < airyZeroRoot j := by
    by_contra hle; push Not at hle
    have hpos := airyZeroRoot_pos j
    nlinarith only [hsq_ge3, hle, hpos]
  have habs : |airyZero j| = airyZeroRoot j ^ 2 := by
    rw [airyZero_eq_neg_root_sq j, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact ⟨hsq_ge3, hgt1, habs⟩

lemma quantNodeBox_geom_and_omega {A ς r₀ : ℝ} {j : ℕ}
    (hj : 2 ≤ j) (hr₀10 : 10 ≤ r₀) (hA9 : 9 * r₀ ≤ A) (_hς0 : 0 ≤ ς)
    (hς_r₀ : (ς + A ^ (-(1 / 2 : ℝ))) * ((3 / 2 : ℝ) * r₀) ≤ 1)
    (hj_range : |airyZero j| ≤ (9 / 4 : ℝ) * r₀ ^ 2)
    {w : ℂ} (hw : w ∈ quantNodeBox j) :
    w ∈ openHalfDisc A ∧ ‖w‖ ≤ A / 4 ∧
      (575 / 1536 : ℝ) * airyZeroRoot j ≤ ‖quantHardyOmega A ς w‖ := by
  obtain ⟨hx_sq3, hx_gt1, habs⟩ := airyZeroRoot_sq_ge_three hj
  set x_j : ℝ := airyZeroRoot j
  set d_j : ℝ := quantNodeD j
  have hx_pos : 0 < x_j := by linarith only [hx_gt1]
  have hr₀_pos : 0 < r₀ := by linarith only [hr₀10]
  have hA0 : 0 < A := by linarith only [hr₀_pos, hA9]
  have hx_hi_r₀ : x_j ≤ (3 / 2 : ℝ) * r₀ := by
    rw [habs] at hj_range
    by_contra hgt; push Not at hgt
    have : ((3 / 2 : ℝ) * r₀) ^ 2 < x_j ^ 2 := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    nlinarith only [this, hj_range]
  have hd_pos : 0 < d_j := by dsimp [d_j, quantNodeD]; positivity
  have hd_le : d_j ≤ 1 / 48 := by
    dsimp [d_j, quantNodeD]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hx_sq3]
  have h2d_le_xj : 2 * d_j ≤ (1 / 24 : ℝ) * x_j := by
    dsimp [d_j, quantNodeD]
    rw [show 2 * (1 / (16 * x_j ^ 2)) = 1 / (8 * x_j ^ 2) by ring,
      div_le_iff₀ (by positivity)]
    have hx3 : 3 ≤ x_j ^ 3 := by nlinarith only [hx_sq3, hx_gt1]
    linarith only [hx3]
  obtain ⟨⟨hre_lo, hre_hi⟩, ⟨him_pos, him_hi⟩⟩ := hw
  have hre_pos : (23 / 24 : ℝ) * x_j ≤ w.re := by linarith only [hre_lo, h2d_le_xj]
  have hre_ub : w.re ≤ (25 / 24 : ℝ) * x_j := by linarith only [hre_hi, h2d_le_xj]
  have hw_norm_ub : ‖w‖ ≤ A / 4 := by
    have htri : ‖w‖ ≤ |w.re| + |w.im| := by
      have h1 : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hre_pos), abs_of_pos him_pos] at htri
    linarith only [htri, hre_hi, him_hi, hx_hi_r₀, hd_le, hr₀10, hA9]
  have hw_open : w ∈ openHalfDisc A := ⟨by linarith only [hw_norm_ub, hA0], him_pos⟩
  refine ⟨hw_open, hw_norm_ub, ?_⟩
  have h1w_sq : (225 / 256 : ℝ) ≤ ‖1 - w ^ 2 / (A : ℂ) ^ 2‖ ^ 2 := by
    have hquot : ‖w ^ 2 / (A : ℂ) ^ 2‖ ≤ 1 / 16 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0,
        div_le_div_iff₀ (pow_pos hA0 2) (by norm_num)]
      have hsq : (4 * ‖w‖) ^ 2 ≤ A ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hw_norm_ub]) 2
      linarith only [hsq]
    have htri := norm_sub_norm_le (1 : ℂ) (w ^ 2 / (A : ℂ) ^ 2)
    simp only [norm_one] at htri
    have h15 : (15 / 16 : ℝ) ≤ ‖(1 : ℂ) - w ^ 2 / (A : ℂ) ^ 2‖ := by linarith only [htri, hquot]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) h15 2
    linarith only [hsq]
  have hw_norm_lo : (23 / 24 : ℝ) * x_j ≤ ‖w‖ :=
    hre_pos.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hexp_lo : (4 / 9 : ℝ) ≤
      ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3 +
        I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w)‖ := by
    rw [Complex.norm_exp]
    have hre_exp : ((4 / 3 : ℂ) * I * w ^ 3 +
        I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w).re =
        -(4 * w.re ^ 2 * w.im) + (4 / 3 : ℝ) * w.im ^ 3 -
          (ς + A ^ (-(1 / 2 : ℝ))) * w.im := by
      have hw3 : (w ^ 3).im = 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
        simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im, hw3]
      ring
    rw [hre_exp]
    have hterm1 : 4 * w.re ^ 2 * w.im ≤ 625 / 1152 := by
      have hre2 : w.re ^ 2 ≤ ((25 / 24 : ℝ) * x_j) ^ 2 :=
        pow_le_pow_left₀ (lt_of_lt_of_le (by positivity) hre_pos).le hre_ub 2
      have him_eq : 2 * d_j = 1 / (8 * x_j ^ 2) := by dsimp [d_j, quantNodeD]; ring
      have h1 : w.re ^ 2 * w.im ≤ ((25 / 24 : ℝ) * x_j) ^ 2 * (1 / (8 * x_j ^ 2)) :=
        mul_le_mul hre2 (him_hi.trans_eq him_eq) him_pos.le (by positivity)
      have h2 : ((25 / 24 : ℝ) * x_j) ^ 2 * (1 / (8 * x_j ^ 2)) = 625 / 4608 := by
        field_simp [hx_pos.ne']; ring
      linarith only [h1, h2]
    have hterm2 : 0 ≤ (4 / 3 : ℝ) * w.im ^ 3 := by positivity
    have hterm3 : (ς + A ^ (-(1 / 2 : ℝ))) * w.im ≤ 1 / 360 := by
      have hcoeff_ub : ς + A ^ (-(1 / 2 : ℝ)) ≤ 1 / 15 := by
        have h15 : (15 : ℝ) ≤ (3 / 2 : ℝ) * r₀ := by linarith only [hr₀10]
        have hnn : 0 ≤ ς + A ^ (-(1 / 2 : ℝ)) := by positivity
        have := mul_le_mul_of_nonneg_left h15 hnn
        linarith only [this, hς_r₀]
      have hy24 : w.im ≤ 1 / 24 := by linarith only [him_hi, hd_le]
      have := mul_le_mul hcoeff_ub hy24 him_pos.le (by norm_num)
      linarith only [this]
    have hexp_ge : -(5 / 9 : ℝ) ≤
        -(4 * w.re ^ 2 * w.im) + (4 / 3 : ℝ) * w.im ^ 3 - (ς + A ^ (-(1 / 2 : ℝ))) * w.im := by
      linarith only [hterm1, hterm2, hterm3]
    calc (4 / 9 : ℝ) = -(5 / 9 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp (-(5 / 9 : ℝ)) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr hexp_ge
  unfold quantHardyOmega
  rw [norm_mul, norm_mul, norm_pow]
  calc (575 / 1536 : ℝ) * x_j
      = (225 / 256 : ℝ) * ((23 / 24 : ℝ) * x_j) * (4 / 9 : ℝ) := by ring
    _ ≤ ‖1 - w ^ 2 / (A : ℂ) ^ 2‖ ^ 2 * ‖w‖ *
          ‖Complex.exp ((4 / 3 : ℂ) * I * w ^ 3 +
            I * ((ς + A ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w)‖ :=
        mul_le_mul (mul_le_mul h1w_sq hw_norm_lo (by positivity) (by positivity))
          hexp_lo (by norm_num) (by positivity)

/-- Pointwise bound on `‖F (-z₀²)‖` for `‖z₀ - x_j‖ ≤ d_j` in terms of `quantLocalBudget`. -/
private lemma quantLocalBudget_F_point_le {C₀ A ς η_tr uT r₀ : ℝ} {F : ℂ → ℂ} {j : ℕ}
    (hj : 2 ≤ j) (hr₀10 : 10 ≤ r₀) (hA9 : 9 * r₀ ≤ A) (hς0 : 0 ≤ ς)
    (hς_r₀ : (ς + A ^ (-(1 / 2 : ℝ))) * ((3 / 2 : ℝ) * r₀) ≤ 1)
    (hj_range : |airyZero j| ≤ (9 / 4 : ℝ) * r₀ ^ 2)
    (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT)
    {z₀ : ℂ} (hz₀ : ‖z₀ - (airyZeroRoot j : ℂ)‖ ≤ quantNodeD j) :
    ‖F (-(z₀ ^ 2))‖ ≤
      46 * (1 + |airyZero j|) ^ (1 / 2 : ℝ) * quantLocalBudget F A ς j := by
  obtain ⟨hx_sq3, hx_gt1, habs⟩ := airyZeroRoot_sq_ge_three hj
  set x_j : ℝ := airyZeroRoot j
  set d_j : ℝ := quantNodeD j
  have hx_pos : 0 < x_j := by linarith only [hx_gt1]
  have hd_pos : 0 < d_j := by dsimp [d_j, quantNodeD]; positivity
  have hd_le : d_j ≤ 1 / 48 := by
    dsimp [d_j, quantNodeD]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hx_sq3]
  have hr₀_pos : 0 < r₀ := by linarith only [hr₀10]
  have hA0 : 0 < A := by linarith only [hr₀_pos, hA9]
  have hx_hi_r₀ : x_j ≤ (3 / 2 : ℝ) * r₀ := by
    rw [habs] at hj_range
    by_contra hgt; push Not at hgt
    have : ((3 / 2 : ℝ) * r₀) ^ 2 < x_j ^ 2 := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    nlinarith only [this, hj_range]
  set g : ℂ → ℂ := fun w => F (-(w ^ 2))
  have hg_an_A : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) A) := fun w hw => by
    have hneg : -(w ^ 2) ∈ closedBall (0 : ℂ) (A ^ 2) := by
      rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hw) 2
    exact (hF.analytic _ hneg).comp_of_eq ((analyticAt_id.pow 2).neg) rfl
  have hsub_z₀ : closedBall z₀ d_j ⊆ closedBall (0 : ℂ) A := fun w hw => by
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw_xj : ‖w - (x_j : ℂ)‖ ≤ 2 * d_j := by
      calc ‖w - (x_j : ℂ)‖ = ‖(w - z₀) + (z₀ - (x_j : ℂ))‖ := by ring_nf
        _ ≤ ‖w - z₀‖ + ‖z₀ - (x_j : ℂ)‖ := norm_add_le _ _
        _ ≤ d_j + d_j := add_le_add hw hz₀
        _ = 2 * d_j := by ring
    calc ‖w‖ = ‖(w - (x_j : ℂ)) + (x_j : ℂ)‖ := by ring_nf
      _ ≤ ‖w - (x_j : ℂ)‖ + ‖(x_j : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * d_j + x_j := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
          linarith only [hw_xj]
      _ ≤ A := by linarith only [hx_hi_r₀, hd_le, hr₀10, hA9]
  have hbox_sub_A : quantNodeBox j ⊆ closedBall (0 : ℂ) A := fun w hw =>
    mem_closedBall_zero_iff.mpr
      ((quantNodeBox_geom_and_omega hj hr₀10 hA9 hς0 hς_r₀ hj_range hw).2.1.trans
        (by linarith only [hA0]))
  have hmean := local_area_mean hd_pos (hg_an_A.mono hsub_z₀)
  set φ_box : ℂ → ℝ≥0∞ := (quantNodeBox j).indicator (fun w => ENNReal.ofReal ‖g w‖)
  set φ_real : ℂ → ℝ≥0∞ := {w : ℂ | w.im = 0}.indicator (fun _ => ⊤)
  have h0_in_A : (0 : ℂ) ∈ closedBall (0 : ℂ) A := mem_closedBall_self hA0.le
  have hcont_g : ContinuousOn (fun w => ENNReal.ofReal ‖g w‖) (closedBall (0 : ℂ) A) :=
    ENNReal.continuous_ofReal.comp_continuousOn hg_an_A.continuousOn.norm
  have hm_box : Measurable φ_box :=
    measurable_indicator_of_continuousOn (quantNodeBox_measurable j) hbox_sub_A h0_in_A hcont_g
  have hm_box_star : Measurable (fun w => φ_box (star w)) :=
    hm_box.comp continuous_star.measurable
  have hm_real : Measurable φ_real :=
    measurable_const.indicator (isClosed_eq Complex.continuous_im continuous_const).measurableSet
  have hpt_ball : ∀ w, (ball z₀ d_j).indicator (fun w => ENNReal.ofReal ‖g w‖) w ≤
      (φ_box w + φ_box (star w)) + φ_real w := by
    intro w
    by_cases hw : w ∈ ball z₀ d_j
    · rw [Set.indicator_of_mem hw]
      have hw_norm : ‖w - z₀‖ < d_j := by rwa [mem_ball, dist_eq_norm] at hw
      have hw_xj : ‖w - (x_j : ℂ)‖ ≤ 2 * d_j := by
        calc ‖w - (x_j : ℂ)‖ = ‖(w - z₀) + (z₀ - (x_j : ℂ))‖ := by ring_nf
          _ ≤ ‖w - z₀‖ + ‖z₀ - (x_j : ℂ)‖ := norm_add_le _ _
          _ ≤ d_j + d_j := add_le_add hw_norm.le hz₀
          _ = 2 * d_j := by ring
      have hre_abs : |w.re - x_j| ≤ 2 * d_j := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - (x_j : ℂ))).trans hw_xj
      have him_abs : |w.im| ≤ 2 * d_j := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - (x_j : ℂ))).trans hw_xj
      rcases lt_trichotomy w.im 0 with him_neg | him_zero | him_pos
      · have hsw_box : star w ∈ quantNodeBox j := by
          refine ⟨?_, ?_⟩
          · simp only [Complex.star_def, Complex.conj_re]
            exact ⟨by linarith only [(abs_le.mp hre_abs).1], by linarith only [(abs_le.mp hre_abs).2]⟩
          · simp only [Complex.star_def, Complex.conj_im]
            exact ⟨by linarith only [him_neg], by linarith only [(abs_le.mp him_abs).1]⟩
        have hw_A : w ∈ closedBall (0 : ℂ) A := hsub_z₀ (ball_subset_closedBall hw)
        have hneg_A : -(w ^ 2) ∈ closedBall (0 : ℂ) (A ^ 2) := by
          rw [mem_closedBall_zero_iff, norm_neg, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hw_A) 2
        have hg_symm : ‖g (star w)‖ = ‖g w‖ := by
          show ‖F (-((star w) ^ 2))‖ = ‖F (-(w ^ 2))‖
          have h1 : -((star w) ^ 2) = star (-(w ^ 2)) := by rw [← star_pow, ← star_neg]
          rw [h1, densityHyp_conj (pow_pos hA0 2) hF hneg_A, norm_star]
        have hval : φ_box (star w) = ENNReal.ofReal ‖g w‖ := by
          simp only [φ_box, Set.indicator_of_mem hsw_box, hg_symm]
        rw [← hval]
        exact le_add_of_le_of_nonneg le_add_self bot_le
      · have hval : φ_real w = ⊤ := Set.indicator_of_mem him_zero _
        rw [hval, add_top]; exact le_top
      · have hw_box : w ∈ quantNodeBox j :=
          ⟨⟨by linarith only [(abs_le.mp hre_abs).1], by linarith only [(abs_le.mp hre_abs).2]⟩,
            ⟨him_pos, (abs_le.mp him_abs).2⟩⟩
        have hval : φ_box w = ENNReal.ofReal ‖g w‖ := Set.indicator_of_mem hw_box _
        rw [← hval]
        exact le_add_of_le_of_nonneg le_self_add bot_le
    · rw [Set.indicator_of_notMem hw]; exact bot_le
  have hconj_int : ∫⁻ w, φ_box (star w) = ∫⁻ w, φ_box w := by
    simpa [Complex.conjLIE_apply] using Complex.conjLIE.measurePreserving.lintegral_comp hm_box
  have hreal_int : ∫⁻ w, φ_real w = 0 := by
    dsimp [φ_real]
    rw [lintegral_indicator (isClosed_eq Complex.continuous_im continuous_const).measurableSet,
      setLIntegral_const, airy_volume_real_axis_zero, mul_zero]
  have hball_le : ∫⁻ w in ball z₀ d_j, ENNReal.ofReal ‖g w‖ ≤
      2 * ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖g w‖ := by
    rw [← lintegral_indicator measurableSet_ball]
    calc ∫⁻ w, (ball z₀ d_j).indicator (fun w => ENNReal.ofReal ‖g w‖) w
        ≤ ∫⁻ w, ((φ_box w + φ_box (star w)) + φ_real w) := lintegral_mono hpt_ball
      _ = ((∫⁻ w, φ_box w) + (∫⁻ w, φ_box (star w))) + (∫⁻ w, φ_real w) := by
          rw [lintegral_add_right _ hm_real, lintegral_add_left hm_box]
      _ = 2 * ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖g w‖ := by
          rw [hconj_int, hreal_int, add_zero, ← two_mul (∫⁻ w, φ_box w)]
          dsimp [φ_box]
          rw [lintegral_indicator (quantNodeBox_measurable j)]
  have hbox_J : ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖g w‖ ≤
      ENNReal.ofReal (((575 / 1536 : ℝ) * x_j)⁻¹) *
        ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (quantNodeBox_measurable j) fun w hw => ?_
    have hΩ := (quantNodeBox_geom_and_omega hj hr₀10 hA9 hς0 hς_r₀ hj_range hw).2.2
    have hΩ_pos : 0 < (575 / 1536 : ℝ) * x_j := by positivity
    have hbd : ‖g w‖ ≤ ((575 / 1536 : ℝ) * x_j)⁻¹ * ‖quantHardyJ F A ς w‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hΩ_pos, mul_comm]
      unfold quantHardyJ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hΩ (norm_nonneg _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hbd
  have hJ_fin : ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖ ≠ ⊤ := by
    have hanJ := quantHardyJ_analyticOnNhd ς hA0 hF.analytic
    obtain ⟨M_J, hM_J⟩ := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
      hanJ.continuousOn
    have hvol_fin : volume (quantNodeBox j) < ⊤ := by
      have hsub_ball : quantNodeBox j ⊆ ball (0 : ℂ) (A + 1) := fun w hw =>
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hbox_sub_A hw)).trans_lt
          (by linarith only [hA0]))
      exact (measure_mono hsub_ball).trans_lt measure_ball_lt_top
    refine ne_of_lt (lt_of_le_of_lt ?_
      (ENNReal.mul_lt_top (@ENNReal.ofReal_lt_top (max M_J 0)) hvol_fin))
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (quantNodeBox_measurable j) fun w hw =>
      ENNReal.ofReal_le_ofReal ((hM_J w (hbox_sub_A hw)).trans (le_max_left _ _))
  have hcomb : ENNReal.ofReal (π * d_j ^ 2 * ‖g z₀‖) ≤
      ENNReal.ofReal (2 * ((575 / 1536 : ℝ) * x_j)⁻¹ *
        (∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖).toReal) := by
    calc ENNReal.ofReal (π * d_j ^ 2 * ‖g z₀‖)
        ≤ 2 * ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖g w‖ := hmean.trans hball_le
      _ ≤ 2 * (ENNReal.ofReal (((575 / 1536 : ℝ) * x_j)⁻¹) *
            ∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖) := by gcongr
      _ = ENNReal.ofReal (2 * ((575 / 1536 : ℝ) * x_j)⁻¹ *
            (∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖).toReal) := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          nth_rewrite 1 [← ENNReal.ofReal_toReal hJ_fin]
          rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  set I_J : ℝ := (∫⁻ w in quantNodeBox j, ENNReal.ofReal ‖quantHardyJ F A ς w‖).toReal
  have hI_nn : 0 ≤ I_J := ENNReal.toReal_nonneg
  have hpi3 : 3 < π := Real.pi_gt_three
  have h1 : 3 * d_j ^ 2 * ‖g z₀‖ ≤ π * d_j ^ 2 * ‖g z₀‖ := by
    have : 0 ≤ d_j ^ 2 * ‖g z₀‖ := by positivity
    nlinarith only [hpi3, this]
  have h2 : 3 * d_j ^ 2 * ‖g z₀‖ ≤ (3072 / 575 : ℝ) * x_j⁻¹ * I_J := by
    have : 2 * ((575 / 1536 : ℝ) * x_j)⁻¹ * I_J = (3072 / 575 : ℝ) * x_j⁻¹ * I_J := by
      field_simp [hx_pos.ne']; ring
    linarith only [h1, hreal, this]
  have h3 : ‖g z₀‖ ≤ (16384 / 575 : ℝ) * x_j * (d_j⁻¹ * I_J) := by
    have hd_eq : (3 * d_j ^ 2)⁻¹ * ((3072 / 575 : ℝ) * x_j⁻¹ * I_J) =
        (16384 / 575 : ℝ) * x_j * (d_j⁻¹ * I_J) := by
      dsimp [d_j, quantNodeD]
      field_simp [hx_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by positivity : 0 ≤ 3 * d_j ^ 2))
    rw [inv_mul_cancel_left₀ (by positivity)] at hmul
    exact hmul.trans_eq hd_eq
  have hxj_le_X : x_j ≤ (1 + |airyZero j|) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by rw [habs]; linarith only [])
  have hbud_ge : d_j⁻¹ * I_J ≤ quantLocalBudget F A ς j := by
    unfold quantLocalBudget
    have : 0 ≤ (1 + |airyZero j|) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    linarith only [this]
  have hprod_nn : 0 ≤ x_j * (d_j⁻¹ * I_J) := by positivity
  calc ‖F (-(z₀ ^ 2))‖ = ‖g z₀‖ := rfl
    _ ≤ (16384 / 575 : ℝ) * x_j * (d_j⁻¹ * I_J) := h3
    _ ≤ 46 * x_j * (d_j⁻¹ * I_J) := by linarith only [hprod_nn]
    _ ≤ 46 * (1 + |airyZero j|) ^ (1 / 2 : ℝ) * quantLocalBudget F A ς j := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hxj_le_X (by norm_num))
          hbud_ge (by positivity) (by positivity)

/-- **Local `C²` Cauchy bounds in terms of `quantLocalBudget`** (`TE.0'`, eq. `(110)`),
matching the exact constants `46`, `46 c_*⁻¹`, `92 c_*⁻²` of `airy_node_deriv_backshift`. -/
theorem quantLocalBudget_c2_bounds {C₀ A ς η_tr uT r₀ c_star : ℝ} {F : ℂ → ℂ} {j : ℕ}
    (hj : 2 ≤ j) (hr₀10 : 10 ≤ r₀) (hA9 : 9 * r₀ ≤ A) (hς0 : 0 ≤ ς)
    (hς_r₀ : (ς + A ^ (-(1 / 2 : ℝ))) * ((3 / 2 : ℝ) * r₀) ≤ 1)
    (hj_range : |airyZero j| ≤ (9 / 4 : ℝ) * r₀ ^ 2)
    (hc_pos : 0 < c_star) (hc_60 : c_star ≤ 1 / 60)
    (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT)
    {z : ℂ} (hz : z ∈ closedBall (airyZero j : ℂ)
      (c_star * (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)))) :
    let X := 1 + |airyZero j|
    let b_j := quantLocalBudget F A ς j
    ‖F z‖ ≤ 46 * X ^ (1 / 2 : ℝ) * b_j ∧
    ‖deriv F z‖ ≤ 46 * c_star ^ (-1 : ℝ) * X * b_j ∧
    ‖iteratedDeriv 2 F z‖ ≤ 92 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j := by
  obtain ⟨hx_sq3, hx_gt1, habs⟩ := airyZeroRoot_sq_ge_three hj
  set x_j : ℝ := airyZeroRoot j
  set X : ℝ := 1 + |airyZero j|
  set r_C : ℝ := c_star * X ^ (-(1 / 2 : ℝ))
  set b_j : ℝ := quantLocalBudget F A ς j
  set M : ℝ := 46 * X ^ (1 / 2 : ℝ) * b_j
  have hx_pos : 0 < x_j := by linarith only [hx_gt1]
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hr_C_pos : 0 < r_C := by dsimp [r_C]; positivity
  have hb_pos : 0 < b_j := quantLocalBudget_pos F A ς j
  have hX_mhalf_le : X ^ (-(1 / 2 : ℝ)) ≤ x_j⁻¹ := by
    rw [Real.rpow_neg hX_pos.le, ← Real.sqrt_eq_rpow]
    refine inv_anti₀ hx_pos (Real.le_sqrt_of_sq_le ?_)
    dsimp [X]; rw [habs]; linarith only []
  have hF_2r : ∀ v ∈ closedBall (airyZero j : ℂ) (2 * r_C), ‖F v‖ ≤ M := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    have hv_bd : ‖v - (airyZero j : ℂ)‖ ≤ (1 / 30 : ℝ) * x_j⁻¹ := by
      calc ‖v - (airyZero j : ℂ)‖ ≤ 2 * (c_star * X ^ (-(1 / 2 : ℝ))) := hv
        _ ≤ 2 * ((1 / 60 : ℝ) * x_j⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hc_60 hX_mhalf_le (by positivity) (by norm_num)) (by norm_num)
        _ = (1 / 30 : ℝ) * x_j⁻¹ := by ring
    have hneg_v_re : 0 < (-v).re := by
      have hre_diff : |v.re - airyZero j| ≤ (1 / 30 : ℝ) * x_j⁻¹ := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (v - (airyZero j : ℂ))).trans hv_bd
      have haj : airyZero j = -(x_j ^ 2) := airyZero_eq_neg_root_sq j
      have hx_inv_le1 : x_j⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx_gt1.le
      have h1 := (abs_le.mp hre_diff).2
      rw [Complex.neg_re]
      linarith only [h1, haj, hx_sq3, hx_inv_le1]
    set z₀ : ℂ := (-v) ^ (1 / 2 : ℂ)
    have hz₀_re_pos : 0 < z₀.re :=
      re_cpow_half_pos_of_slit (Complex.mem_slitPlane_iff.mpr (Or.inl hneg_v_re))
    have hz₀_sq : -(z₀ ^ 2) = v := by
      have hne : -v ≠ 0 := fun h0 => by simp [h0] at hneg_v_re
      dsimp [z₀]
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (Complex.log (-v) * (1 / 2 : ℂ)) = Complex.log (-v) by
          push_cast; ring,
        Complex.exp_log hne, neg_neg]
    have hz₀_plus : x_j ≤ ‖z₀ + (x_j : ℂ)‖ := by
      have hre : x_j ≤ (z₀ + (x_j : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]; linarith only [hz₀_re_pos]
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hz₀_prod : ‖z₀ - (x_j : ℂ)‖ * ‖z₀ + (x_j : ℂ)‖ = ‖v - (airyZero j : ℂ)‖ := by
      rw [← norm_mul]
      have hid : (z₀ - (x_j : ℂ)) * (z₀ + (x_j : ℂ)) = -(v - (airyZero j : ℂ)) := by
        have haj : (airyZero j : ℂ) = -((x_j : ℂ) ^ 2) := by
          exact_mod_cast airyZero_eq_neg_root_sq j
        calc (z₀ - (x_j : ℂ)) * (z₀ + (x_j : ℂ)) = z₀ ^ 2 - (x_j : ℂ) ^ 2 := by ring
          _ = -v - (-(airyZero j : ℂ)) := by rw [← hz₀_sq, haj]; ring
          _ = -(v - (airyZero j : ℂ)) := by ring
      rw [hid, norm_neg]
    have hz₀_dist : ‖z₀ - (x_j : ℂ)‖ ≤ quantNodeD j := by
      have h1 : ‖z₀ - (x_j : ℂ)‖ * x_j ≤ (1 / 30 : ℝ) * x_j⁻¹ :=
        (mul_le_mul_of_nonneg_left hz₀_plus (norm_nonneg _)).trans (hz₀_prod ▸ hv_bd)
      rw [← le_div_iff₀ hx_pos] at h1
      refine h1.trans ?_
      unfold quantNodeD
      have hdiv_x : (1 / 30 : ℝ) * x_j⁻¹ / x_j = 1 / (30 * airyZeroRoot j ^ 2) := by
        dsimp [x_j]; field_simp [hx_pos.ne']
      rw [hdiv_x]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by nlinarith only [sq_nonneg (airyZeroRoot j)])
    rw [← hz₀_sq]
    exact quantLocalBudget_F_point_le hj hr₀10 hA9 hς0 hς_r₀ hj_range hF hz₀_dist
  have hsub_2r : closedBall z r_C ⊆ closedBall (airyZero j : ℂ) (2 * r_C) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw hz ⊢
    calc ‖w - (airyZero j : ℂ)‖ = ‖(w - z) + (z - (airyZero j : ℂ))‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - (airyZero j : ℂ)‖ := norm_add_le _ _
      _ ≤ r_C + r_C := add_le_add hw hz
      _ = 2 * r_C := by ring
  have h2r_sub_A2 : closedBall (airyZero j : ℂ) (2 * r_C) ⊆ closedBall (0 : ℂ) (A ^ 2) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have hr_C_ub : 2 * r_C ≤ 1 := by
      have : X ^ (-(1 / 2 : ℝ)) ≤ 1 := hX_mhalf_le.trans (inv_le_one_of_one_le₀ hx_gt1.le)
      have := mul_le_mul hc_60 this (by positivity) (by norm_num)
      dsimp [r_C]; linarith only [this]
    have hr₀_pos : 0 < r₀ := by linarith only [hr₀10]
    have hA2_lb : (9 / 4 : ℝ) * r₀ ^ 2 + 1 ≤ A ^ 2 := by
      have : (9 * r₀) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA9 2
      nlinarith only [this, hr₀10]
    calc ‖w‖ = ‖(w - (airyZero j : ℂ)) + (airyZero j : ℂ)‖ := by ring_nf
      _ ≤ ‖w - (airyZero j : ℂ)‖ + ‖(airyZero j : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + (9 / 4 : ℝ) * r₀ ^ 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith only [hw, hr_C_ub, hj_range]
      _ ≤ A ^ 2 := by linarith only [hA2_lb]
  have hsub_A2 : closedBall z r_C ⊆ closedBall (0 : ℂ) (A ^ 2) := hsub_2r.trans h2r_sub_A2
  have hdiff : DiffContOnCl ℂ F (ball z r_C) :=
    ⟨(hF.analytic.differentiableOn.mono (ball_subset_closedBall.trans hsub_A2)),
      (hF.analytic.mono hsub_A2).continuousOn.mono closure_ball_subset_closedBall⟩
  have hS : ∀ w ∈ sphere z r_C, ‖F w‖ ≤ M := fun w hw =>
    hF_2r w (hsub_2r (sphere_subset_closedBall hw))
  have hd0 : ‖F z‖ ≤ M := hF_2r z (hsub_2r (mem_closedBall_self hr_C_pos.le))
  have hd1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_C_pos hdiff hS
  have hd2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr_C_pos hdiff hS
  have heq1 : M / r_C = 46 * c_star ^ (-1 : ℝ) * X * b_j := by
    dsimp only [M, r_C]
    rw [Real.rpow_neg_one, Real.rpow_neg hX_pos.le]
    have hX_sq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc 46 * X ^ (1 / 2 : ℝ) * b_j / (c_star * (X ^ (1 / 2 : ℝ))⁻¹)
        = 46 * c_star⁻¹ * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) * b_j := by
          rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
      _ = 46 * c_star⁻¹ * X * b_j := by rw [hX_sq]
  have heq2 : (Nat.factorial 2 : ℝ) * M / r_C ^ 2 =
      92 * c_star ^ (-2 : ℝ) * X ^ (3 / 2 : ℝ) * b_j := by
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    dsimp only [M, r_C]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_pos.le, Real.rpow_natCast,
      Real.rpow_neg hX_pos.le, mul_pow, inv_pow]
    have hX_32 : X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 : ℝ)) ^ 2 = X ^ (3 / 2 : ℝ) := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    calc 2 * (46 * X ^ (1 / 2 : ℝ) * b_j) / (c_star ^ 2 * ((X ^ (1 / 2 : ℝ)) ^ 2)⁻¹)
        = 92 * (c_star ^ 2)⁻¹ * (X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 : ℝ)) ^ 2) * b_j := by
          rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
      _ = 92 * (c_star ^ 2)⁻¹ * X ^ (3 / 2 : ℝ) * b_j := by rw [hX_32]
  exact ⟨hd0, hd1.trans_eq heq1, hd2.trans_eq heq2⟩

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quantLocalBudget_c2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantLocalBudget_c2_bounds

end FormalResearch.ModularBootstrap.Rigidity
