module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContSubst

/-!
# FIVE-U E7 finite cut correction

The two cuts for the continuum comparison in `ctu:tip-kernel` (1) need
not coincide. With either orientation, the added model integral and its
derivative are bounded by the absolute difference of the two endpoint
counts times uniform bounds for the separated logarithmic kernel.
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Comb

/-- The signed finite model-cut correction in `ctu:tip-kernel` (1). -/
noncomputable def tauChartCutCorrection (c b A t : ℝ) : ℝ :=
  ∫ s in b..A, 2 * deriv (tauChartModelCount c) s * Real.log (s - t)

/-- The parameter derivative of the signed model-cut correction, on
`t < min b A`. -/
noncomputable def tauChartCutCorrectionD (c b A t : ℝ) : ℝ :=
  ∫ s in b..A, 2 * deriv (tauChartModelCount c) s * (-1 / (s - t))

private theorem continuous_model_density (c : ℝ) :
    Continuous (fun s => 2 * deriv (tauChartModelCount c) s) := by
  simp only [(hasDerivAt_tauChartModelCount c _).deriv]
  exact continuous_const.mul (continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)))

private theorem model_density_nonneg {c : ℝ} (hc : 0 < c) (s : ℝ) :
    0 ≤ 2 * deriv (tauChartModelCount c) s := by
  rw [(hasDerivAt_tauChartModelCount c s).deriv]
  have := kTip_pos
  positivity

/-- The model log kernel is integrable on every finite interval, including
intervals through the logarithmic singularity. -/
theorem intervalIntegrable_tauChartModelLog (c a b t : ℝ) :
    IntervalIntegrable (fun s => 2 * deriv (tauChartModelCount c) s * Real.log |s - t|)
      volume a b := by
  have hA : AnalyticOnNhd ℝ (fun s : ℝ => s - t) (uIcc a b) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  simp only [Real.log_abs]
  exact hA.meromorphicOn.intervalIntegrable_log.continuousOn_mul
    (continuous_model_density c).continuousOn

/-- Splitting the finite model potential at the exact cut adds precisely
`tauChartCutCorrection` for the comparison in `ctu:tip-kernel` (1). -/
theorem integral_tauChartModelLog_split (c a b A t : ℝ) :
    (∫ s in a..A, 2 * deriv (tauChartModelCount c) s * Real.log |s - t|) =
      (∫ s in a..b, 2 * deriv (tauChartModelCount c) s * Real.log |s - t|) +
        tauChartCutCorrection c b A t := by
  unfold tauChartCutCorrection
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tauChartModelLog c a b t) (intervalIntegrable_tauChartModelLog c b A t)
  simpa only [Real.log_abs] using h.symm

/-- The finite-cut correction in `ctu:tip-kernel` (1) can be differentiated
under the ordinary integral when the evaluation point lies below both cuts. -/
theorem hasDerivAt_tauChartCutCorrection (c b A : ℝ) {t : ℝ} (ht : t < min b A) :
    HasDerivAt (tauChartCutCorrection c b A) (tauChartCutCorrectionD c b A t) t := by
  let w : ℝ → ℝ := fun s => 2 * deriv (tauChartModelCount c) s
  let r := (min b A - t) / 2
  have hr : 0 < r := by dsimp [r]; linarith only [ht]
  have hsep : ∀ u ∈ ball t r, ∀ s ∈ uIcc b A, r ≤ s - u := by
    intro u hu s hs
    rw [mem_ball, Real.dist_eq, abs_lt] at hu
    have hsl : min b A ≤ s := hs.1
    dsimp [r] at hu ⊢
    linarith only [hu.2, hsl]
  have hlog : ∀ u ∈ ball t r, ContinuousOn (fun s : ℝ => Real.log (s - u)) (uIcc b A) := by
    intro u hu
    exact (continuous_id.sub continuous_const).continuousOn.log
      (fun s hs => (hr.trans_le (hsep u hu s hs)).ne')
  obtain ⟨C0, hC0⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hlog t (mem_ball_self hr))
  have hden : ContinuousOn (fun s : ℝ => -1 / (s - t)) (uIcc b A) :=
    continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      (fun s hs => (hr.trans_le (hsep t (mem_ball_self hr) s hs)).ne')
  have hwi : IntegrableOn w (uIoc b A) :=
    intervalIntegrable_iff.mp ((continuous_model_density c).intervalIntegrable b A)
  have H := hasDerivAt_weighted_integral (w := w) (S := uIoc b A)
    measurableSet_uIoc hwi (Φ := fun u s => Real.log (s - u)) (Φ1 := fun u s => -1 / (s - u))
    (x₀ := t) (r := r) (C := 1 / r) (C0 := C0) hr
    (fun u hu => (hlog u hu).mono uIoc_subset_uIcc)
    (hden.mono uIoc_subset_uIcc)
    (fun s hs => by simpa only [Real.norm_eq_abs] using hC0 s (uIoc_subset_uIcc hs))
    (fun u hu s hs => by
      have h := hsep u hu s (uIoc_subset_uIcc hs)
      rw [abs_div, abs_neg, abs_one, abs_of_pos (hr.trans_le h)]
      exact one_div_le_one_div_of_le hr h)
    (fun u hu s hs => by
      have hn := (hr.trans_le (hsep u hu s (uIoc_subset_uIcc hs))).ne'
      exact ((hasDerivAt_const u s).sub (hasDerivAt_id u)).log hn |>.congr_deriv (by norm_num))
  have hEq : tauChartCutCorrection c b A = fun u =>
      (if b ≤ A then (1 : ℝ) else -1) * ∫ s in uIoc b A, w s * Real.log (s - u) := by
    funext u
    simp only [tauChartCutCorrection, intervalIntegral.intervalIntegral_eq_integral_uIoc,
      smul_eq_mul, w]
  rw [hEq, tauChartCutCorrectionD, intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
  exact H.const_mul (if b ≤ A then 1 else -1)

/-- The derivative of the finite-cut correction is continuous throughout the
region (t<\min(b,A)) used in `ctu:tip-kernel` (1). -/
theorem continuousOn_tauChartCutCorrectionD (c b A : ℝ) :
    ContinuousOn (tauChartCutCorrectionD c b A) (Iio (min b A)) := by
  intro t ht
  have ht' : t < min b A := ht
  let r := (min b A - t) / 2
  have hr : 0 < r := by dsimp [r]; linarith only [ht']
  let F : ℝ → ℝ → ℝ := fun u s =>
    2 * deriv (tauChartModelCount c) s * (-1 / max (s - u) r)
  have hF : Continuous (Function.uncurry F) := by
    have hMax : Continuous (fun p : ℝ × ℝ => max (p.2 - p.1) r) :=
      (continuous_snd.sub continuous_fst).max continuous_const
    exact ((continuous_model_density c).comp continuous_snd).mul
      (continuous_const.div hMax (fun p => (hr.trans_le (le_max_right (p.2 - p.1) r)).ne'))
  have hG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF b A
    (μ := (volume : Measure ℝ))
  have hev : (fun u => ∫ s in b..A, F u s) =ᶠ[nhds t] tauChartCutCorrectionD c b A := by
    have htr : t < min b A - r := by dsimp [r]; linarith only [ht']
    filter_upwards [Iio_mem_nhds htr] with u hu
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : min b A ≤ s := hs.1
    have hu' : u < min b A - r := hu
    have hru : r ≤ s - u := by linarith only [hs', hu']
    dsimp only [F]
    rw [max_eq_left hru]
  exact (hG.continuousAt.congr hev).continuousWithinAt

private theorem abs_intervalIntegral_mul_le_mass {a b C : ℝ} {w g : ℝ → ℝ}
    (hC : 0 ≤ C) (hw : IntervalIntegrable w volume a b) (hw₀ : ∀ s, 0 ≤ w s)
    (hgb : ∀ s ∈ uIcc a b, |g s| ≤ C) :
    |∫ s in a..b, w s * g s| ≤ C * |∫ s in a..b, w s| := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le (g := fun s => C * w s) ?_
    (hw.const_mul C)).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [norm_mul, Real.norm_of_nonneg (hw₀ s), Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hgb s (uIoc_subset_uIcc hs)) (hw₀ s)
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC]

/-- For a separated evaluation point, the oriented cut correction and its
derivative satisfy the `ctu:tip-kernel` (1) bounds with the absolute
endpoint count difference. The hypotheses bound the distance of the
evaluation point to all points of the cut interval. -/
theorem tauChartCutCorrection_bound {c b A t η R : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hsep : η ≤ min b A - t) (hsize : max b A - t ≤ R) :
    |tauChartCutCorrection c b A t| + |tauChartCutCorrectionD c b A t| ≤
      (max |Real.log η| |Real.log R| + 1 / η) *
        |2 * tauChartModelCount c A - 2 * tauChartModelCount c b| := by
  let w : ℝ → ℝ := fun s => 2 * deriv (tauChartModelCount c) s
  let C := max |Real.log η| |Real.log R|
  have hpos : ∀ s ∈ uIcc b A, 0 < s - t := fun s hs =>
    hη.trans_le (hsep.trans (sub_le_sub_right hs.1 t))
  have hMass : (∫ s in b..A, w s) = 2 * tauChartModelCount c A - 2 * tauChartModelCount c b := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => 2 * tauChartModelCount c s) (f' := w) (fun s _ => ?_)
      ((continuous_model_density c).intervalIntegrable _ _)
    exact ((hasDerivAt_tauChartModelCount c s).differentiableAt.hasDerivAt).const_mul 2
  have hwi : IntervalIntegrable w volume b A := (continuous_model_density c).intervalIntegrable _ _
  have hlog : |tauChartCutCorrection c b A t| ≤ C * |∫ s in b..A, w s| := by
    apply abs_intervalIntegral_mul_le_mass (le_max_of_le_left (abs_nonneg _)) hwi
      (model_density_nonneg hc)
    intro s hs
    have hLo := Real.log_le_log hη (hsep.trans (sub_le_sub_right hs.1 t))
    have hHi := Real.log_le_log (hpos s hs) ((sub_le_sub_right hs.2 t).trans hsize)
    exact abs_le.mpr ⟨(neg_le_neg ((le_max_left _ _ : |Real.log η| ≤ C))).trans
      ((neg_abs_le (Real.log η)).trans hLo),
      hHi.trans ((le_abs_self (Real.log R)).trans (le_max_right _ _))⟩
  have hden : |tauChartCutCorrectionD c b A t| ≤ (1 / η) * |∫ s in b..A, w s| := by
    apply abs_intervalIntegral_mul_le_mass (by positivity) hwi (model_density_nonneg hc)
    intro s hs
    rw [abs_div, abs_neg, abs_one, abs_of_pos (hpos s hs)]
    exact one_div_le_one_div_of_le hη (hsep.trans (sub_le_sub_right hs.1 t))
  rw [← hMass, add_mul]
  exact add_le_add hlog hden

/-- If the endpoint count difference is bounded by `D/c`, so are the
cut correction and its derivative up to the separated kernel constant. -/
theorem tauChartCutCorrection_bound_of_count {c b A t η R D : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hsep : η ≤ min b A - t) (hsize : max b A - t ≤ R)
    (hM : |2 * tauChartModelCount c A - 2 * tauChartModelCount c b| ≤ D / c) :
    |tauChartCutCorrection c b A t| + |tauChartCutCorrectionD c b A t| ≤
      (max |Real.log η| |Real.log R| + 1 / η) * D / c := by
  rw [mul_div_assoc]
  exact (tauChartCutCorrection_bound hc hη hsep hsize).trans
    (mul_le_mul_of_nonneg_left hM (by positivity))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.intervalIntegrable_tauChartModelLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervalIntegrable_tauChartModelLog

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_tauChartModelLog_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_tauChartModelLog_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.hasDerivAt_tauChartCutCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_tauChartCutCorrection

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.continuousOn_tauChartCutCorrectionD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_tauChartCutCorrectionD

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCutCorrection_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCutCorrection_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCutCorrection_bound_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCutCorrection_bound_of_count

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
