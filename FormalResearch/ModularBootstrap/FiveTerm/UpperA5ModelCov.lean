module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A5 step (3.1f): abstract change of variables for the model integral

Let `f` be strictly increasing and differentiable on `[T, N]`, `G m : ℝ → ℝ` with `m t = G (f t) * f' t * J t` on `[T, N]`, `J ≥ 1/2` measurable and
`|J - 1| ≤ e`, `m` continuous and bounded by `B`.  Then `|∫_T^N m - ∫_{f T}^{f N} G| ≤ 2 B ∫_T^N e`.  Class: proved.  No integrability of `G` is assumed:
the identity `∫_{f T}^{f N} G = ∫_T^N G(f t) f'(t) dt` is the Jacobian formula, and `G(f t) f'(t) = m t / J t` is bounded and measurable. -/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCov

theorem cov_abstract {T N : ℝ} (hTN : T ≤ N) {f f' G m J e : ℝ → ℝ} {B : ℝ}
    (hfd : ∀ t ∈ Icc T N, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo T N, 0 < f' t)
    (hrel : ∀ t ∈ Icc T N, m t = G (f t) * f' t * J t) (hJ : ∀ t ∈ Icc T N, 1 / 2 ≤ J t)
    (hJe : ∀ t ∈ Icc T N, |J t - 1| ≤ e t) (he : IntervalIntegrable e volume T N)
    (hm : ContinuousOn m (Icc T N)) (hJm : AEStronglyMeasurable J (volume.restrict (Icc T N)))
    (hB : ∀ t ∈ Icc T N, |m t| ≤ B) :
    |(∫ t in T..N, m t) - ∫ x in f T..f N, G x| ≤ 2 * B * ∫ t in T..N, e t := by
  set h : ℝ → ℝ := fun t => f' t * G (f t) with hh
  have hfc : ContinuousOn f (Icc T N) := fun t ht => (hfd t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc T N) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc T N) hfc fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hfd x (Ioo_subset_Icc_self hx)).deriv]
    exact hpos x hx
  have himage : f '' Ioc T N = Ioc (f T) (f N) := hfc.image_Ioc_of_strictMonoOn hTN hmono
  have hjac := integral_image_eq_integral_deriv_smul_of_monotoneOn (f := f) (f' := f') measurableSet_Ioc
    (fun x hx => (hfd x (Ioc_subset_Icc_self hx)).hasDerivWithinAt)
    (hmono.monotoneOn.mono Ioc_subset_Icc_self) G
  rw [himage] at hjac
  have hfTN : f T ≤ f N := hmono.monotoneOn (left_mem_Icc.2 hTN) (right_mem_Icc.2 hTN) hTN
  rw [intervalIntegral.integral_of_le hfTN, hjac]
  simp only [smul_eq_mul]
  have hhJ : ∀ t ∈ Icc T N, h t = m t / J t := by
    intro t ht
    have : 0 < J t := by linarith only [hJ t ht]
    rw [hrel t ht]; simp only [hh]; field_simp
  have hhB : ∀ t ∈ Icc T N, |h t| ≤ 2 * B := by
    intro t ht
    have hJt := hJ t ht
    have hJ0 : 0 < J t := by linarith only [hJt]
    rw [hhJ t ht, abs_div, abs_of_pos hJ0, div_le_iff₀ hJ0]
    have := hB t ht
    have hB0 : 0 ≤ B := (abs_nonneg _).trans this
    nlinarith only [this, hJt, hB0]
  have hmeasI : AEStronglyMeasurable (fun t => m t / J t) (volume.restrict (Icc T N)) :=
    ((hm.aestronglyMeasurable measurableSet_Icc).aemeasurable.div hJm.aemeasurable).aestronglyMeasurable
  have hmeasH : AEStronglyMeasurable h (volume.restrict (Ioc T N)) :=
    (hmeasI.congr ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht =>
      (hhJ t ht).symm))).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hintH : IntegrableOn h (Ioc T N) volume := by
    refine Integrable.mono' (g := fun _ => 2 * B) (integrableOn_const (by simp)) hmeasH ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact hhB t (Ioc_subset_Icc_self ht)
  have hintM : IntegrableOn m (Ioc T N) volume := (hm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hinte : IntegrableOn e (Ioc T N) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le hTN).1 he
  rw [intervalIntegral.integral_of_le hTN, intervalIntegral.integral_of_le hTN, ← integral_sub hintM hintH,
    ← MeasureTheory.integral_const_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB T (left_mem_Icc.2 hTN))
  have key : ‖∫ t in Ioc T N, (m t - h t)‖ ≤ ∫ t in Ioc T N, 2 * B * e t := by
    refine norm_integral_le_of_norm_le (hinte.const_mul (2 * B)) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => by
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      have e1 : m t - h t = h t * (J t - 1) := by rw [hrel t ht']; simp only [hh]; ring
      rw [e1, abs_mul]
      exact mul_le_mul (hhB t ht') (hJe t ht') (abs_nonneg _) (by linarith only [hB0]))
  rw [Real.norm_eq_abs] at key
  exact key

/-- Integrability of `G` on `[f T, f N]` under the hypotheses of `cov_abstract`. -/
theorem cov_integrable {T N : ℝ} (hTN : T ≤ N) {f f' G m J : ℝ → ℝ} {B : ℝ}
    (hfd : ∀ t ∈ Icc T N, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo T N, 0 < f' t)
    (hrel : ∀ t ∈ Icc T N, m t = G (f t) * f' t * J t) (hJ : ∀ t ∈ Icc T N, 1 / 2 ≤ J t)
    (hm : ContinuousOn m (Icc T N)) (hJm : AEStronglyMeasurable J (volume.restrict (Icc T N)))
    (hB : ∀ t ∈ Icc T N, |m t| ≤ B) :
    IntervalIntegrable G volume (f T) (f N) := by
  set h : ℝ → ℝ := fun t => f' t * G (f t) with hh
  have hfc : ContinuousOn f (Icc T N) := fun t ht => (hfd t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc T N) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc T N) hfc fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hfd x (Ioo_subset_Icc_self hx)).deriv]
    exact hpos x hx
  have hfTN : f T ≤ f N := hmono.monotoneOn (left_mem_Icc.2 hTN) (right_mem_Icc.2 hTN) hTN
  have himage : f '' Ioo T N = Ioo (f T) (f N) := hfc.image_Ioo_of_strictMonoOn hTN hmono
  have hhJ : ∀ t ∈ Icc T N, h t = m t / J t := by
    intro t ht
    have : 0 < J t := by linarith only [hJ t ht]
    rw [hrel t ht]; simp only [hh]; field_simp
  have hhB : ∀ t ∈ Icc T N, |h t| ≤ 2 * B := by
    intro t ht
    have hJt := hJ t ht
    have hJ0 : 0 < J t := by linarith only [hJt]
    rw [hhJ t ht, abs_div, abs_of_pos hJ0, div_le_iff₀ hJ0]
    have := hB t ht
    have hB0 : 0 ≤ B := (abs_nonneg _).trans this
    nlinarith only [this, hJt, hB0]
  have hmeasI : AEStronglyMeasurable (fun t => m t / J t) (volume.restrict (Icc T N)) :=
    ((hm.aestronglyMeasurable measurableSet_Icc).aemeasurable.div hJm.aemeasurable).aestronglyMeasurable
  have hmeasH : AEStronglyMeasurable h (volume.restrict (Ioo T N)) :=
    (hmeasI.congr ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht =>
      (hhJ t ht).symm))).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hintH : IntegrableOn h (Ioo T N) volume := by
    refine Integrable.mono' (g := fun _ => 2 * B) (integrableOn_const (by simp)) hmeasH ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact hhB t (Ioo_subset_Icc_self ht)
  have hG : IntegrableOn G (f '' Ioo T N) volume := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (hfd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self) G]
    refine hintH.congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only [hh, smul_eq_mul, abs_of_pos (hpos t ht)]
  rw [himage] at hG
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hfTN]
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).2 hG

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCov.cov_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cov_integrable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCov.cov_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cov_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCov
