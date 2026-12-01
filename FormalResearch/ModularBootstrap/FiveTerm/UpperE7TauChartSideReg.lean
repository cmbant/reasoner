module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Parameter regularity of the separated contour sides

An upper-half-plane logarithm with a real parameter has its usual derivative up to the
boundary wherever its argument stays away from zero. This gives the derivative of each
separated side in the rectangular contour for `ctu:tip-kernel` (1).
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

private lemma rotate_mem_slitPlane {w : ℂ} (hw : 0 ≤ w.im) (hne : w ≠ 0) :
    -Complex.I * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases lt_or_eq_of_le hw with hi | hi
  · left
    simpa [Complex.mul_re] using hi
  · right
    have hr : w.re ≠ 0 := fun h => hne (Complex.ext (by simpa using h) (by simpa using hi.symm))
    simpa [Complex.mul_im] using hr

private lemma log_eq_log_rotate {w : ℂ} (hw : 0 ≤ w.im) (hne : w ≠ 0) :
    Complex.log w = Complex.log (-Complex.I * w) - Complex.log (-Complex.I) := by
  rw [Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hne]
  · abel
  · rw [Complex.arg_neg_I]
    have h₀ := Complex.arg_nonneg_iff.mpr hw
    have h₁ := Complex.arg_le_pi w
    exact ⟨by linarith only [Real.pi_pos, h₀], by linarith only [Real.pi_pos, h₁]⟩

lemma log_continuousOn_upper : ContinuousOn Complex.log {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := by
  have h : ContinuousOn (fun w : ℂ => Complex.log (-Complex.I * w)) {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} :=
    fun w hw => (Complex.hasDerivAt_log (rotate_mem_slitPlane hw.1 hw.2)).continuousAt
      |>.comp_continuousWithinAt (continuous_const.mul continuous_id).continuousWithinAt
  exact (h.sub (continuousOn_const (c := Complex.log (-Complex.I)))).congr
    (fun w hw => log_eq_log_rotate hw.1 hw.2)

/-- `ctu:tip-kernel` (1), contour sides. The real parameter of the upper logarithm can
be differentiated at every nonzero argument, including on the negative real axis. -/
theorem hasDerivAt_log_sub_real {z : ℂ} (hz : 0 ≤ z.im) {t : ℝ} (hne : z - (t : ℂ) ≠ 0) :
    HasDerivAt (fun t : ℝ => Complex.log (z - (t : ℂ))) (-(z - (t : ℂ))⁻¹) t := by
  have hs : -Complex.I * (z - (t : ℂ)) ∈ Complex.slitPlane :=
    rotate_mem_slitPlane (by simpa using hz) hne
  have hw : HasDerivAt (fun u : ℂ => -Complex.I * (z - u)) Complex.I (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).const_sub z).const_mul (-Complex.I))
  have h := ((Complex.hasDerivAt_log hs).comp (t : ℂ) hw).comp_ofReal.sub_const (Complex.log (-Complex.I))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have ho : IsOpen {u : ℝ | z - (u : ℂ) ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub Complex.continuous_ofReal)
    filter_upwards [ho.mem_nhds hne] with u hu
    exact log_eq_log_rotate (by simpa using hz) hu
  · rw [mul_inv_rev, mul_assoc, inv_neg, neg_mul, inv_mul_cancel₀ Complex.I_ne_zero, mul_neg, mul_one]

private lemma log_side_continuousOn {a b t : ℝ} {q z : ℝ → ℂ}
    (hq : ContinuousOn q (uIcc a b)) (hz : ContinuousOn z (uIcc a b))
    (hi : ∀ s ∈ uIcc a b, 0 ≤ (z s).im)
    (hn : ∀ s ∈ uIcc a b, z s - (t : ℂ) ≠ 0) :
    ContinuousOn (fun s => q s * Complex.log (z s - (t : ℂ))) (uIcc a b) :=
  hq.mul (log_continuousOn_upper.comp (hz.sub (continuousOn_const (c := (t : ℂ))))
    (fun s hs => ⟨by simpa using hi s hs, hn s hs⟩))

/-- `ctu:tip-kernel` (1), contour sides. The integral of a continuous weight times
`log (z - t)` has a continuous real parameter derivative on every open parameter
set with uniform positive separation. The interval of integration is oriented. -/
theorem log_side_hasDerivAt {a b m : ℝ} {q z : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hq : ContinuousOn q (uIcc a b)) (hz : ContinuousOn z (uIcc a b))
    (hi : ∀ s ∈ uIcc a b, 0 ≤ (z s).im) (hm : 0 < m)
    (hsep : ∀ t ∈ U, ∀ s ∈ uIcc a b, m ≤ ‖z s - (t : ℂ)‖) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun x : ℝ => ∫ s in a..b, q s * Complex.log (z s - (x : ℂ)))
      (∫ s in a..b, -(q s / (z s - (t : ℂ)))) t ∧
    ContinuousAt (fun x : ℝ => ∫ s in a..b, -(q s / (z s - (x : ℂ)))) t := by
  have hn : ∀ x ∈ U, ∀ s ∈ uIcc a b, z s - (x : ℂ) ≠ 0 :=
    fun x hx s hs => norm_pos_iff.mp (hm.trans_le (hsep x hx s hs))
  obtain ⟨Q, hQ⟩ := isCompact_uIcc.exists_bound_of_continuousOn hq
  have hnb : ∀ᶠ x in 𝓝 t, x ∈ U := hU.mem_nhds ht
  have hF : ∀ x ∈ U, ContinuousOn (fun s => q s * Complex.log (z s - (x : ℂ))) (uIcc a b) :=
    fun x hx => log_side_continuousOn hq hz hi (hn x hx)
  have hG : ∀ x ∈ U, ContinuousOn (fun s => -(q s / (z s - (x : ℂ)))) (uIcc a b) :=
    fun x hx => (hq.div (hz.sub (continuousOn_const (c := (x : ℂ)))) (hn x hx)).neg
  have hmeas {f : ℝ → ℂ} (hf : ContinuousOn f (uIcc a b)) :
      AEStronglyMeasurable f (volume.restrict (uIoc a b)) :=
    (hf.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hb : ∀ s ∈ uIoc a b, ∀ x ∈ U, ‖-(q s / (z s - (x : ℂ)))‖ ≤ Q / m := by
    intro s hs x hx
    have hsc := uIoc_subset_uIcc hs
    rw [norm_neg, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hsep x hx s hsc) |>.trans
      (div_le_div_of_nonneg_right (hQ s hsc) hm.le)
  have hint : IntervalIntegrable (fun _ : ℝ => Q / m) volume a b := intervalIntegrable_const
  refine ⟨?_, ?_⟩
  · refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => Q / m) hnb (hnb.mono fun x hx => hmeas (hF x hx))
      (hF t ht).intervalIntegrable (hmeas (hG t ht)) (Eventually.of_forall hb) hint
      (Eventually.of_forall fun s hs x hx => ?_)).2
    have hsc := uIoc_subset_uIcc hs
    have hf := (hasDerivAt_log_sub_real (hi s hsc) (hn x hx s hsc)).const_mul (q s)
    simpa only [mul_neg, div_eq_mul_inv] using hf
  · refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => Q / m)
      (hnb.mono fun x hx => hmeas (hG x hx))
      (hnb.mono fun x hx => Eventually.of_forall fun s hs => hb s hs x hx) hint
      (Eventually.of_forall fun s hs => ?_)
    exact ((continuousAt_const.div (continuous_const.sub Complex.continuous_ofReal).continuousAt
      (hn t ht s (uIoc_subset_uIcc hs))).neg : ContinuousAt (fun x : ℝ => -(q s / (z s - (x : ℂ)))) t)

/-- `ctu:tip-kernel` (1), side estimate. Positive lower and upper bounds for the argument
norm give an explicit principal logarithm bound, uniform in its argument. -/
theorem norm_log_le_of_norm_bounds {w : ℂ} {m M : ℝ} (hm : 0 < m)
    (hl : m ≤ ‖w‖) (hu : ‖w‖ ≤ M) :
    ‖Complex.log w‖ ≤ max |Real.log m| |Real.log M| + π := by
  have hlo := Real.log_le_log hm hl
  have hhi := Real.log_le_log (hm.trans_le hl) hu
  have hlog : |Real.log ‖w‖| ≤ max |Real.log m| |Real.log M| := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
      hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  calc
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + |w.arg| := by
      simpa only [Complex.log, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using norm_add_le (Real.log ‖w‖ : ℂ) ((w.arg : ℂ) * Complex.I)
    _ ≤ max |Real.log m| |Real.log M| + π :=
      add_le_add hlog (abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩)

/-- `ctu:tip-kernel` (1), side estimate. The contour integral and its parameter derivative
are bounded by their supremum integrand estimates times the length of the side. -/
theorem log_side_norm_bounds {a b t m Q L : ℝ} {q z : ℝ → ℂ} (hm : 0 < m)
    (hQ : ∀ s ∈ uIcc a b, ‖q s‖ ≤ Q) (hsep : ∀ s ∈ uIcc a b, m ≤ ‖z s - (t : ℂ)‖)
    (hlog : ∀ s ∈ uIcc a b, ‖Complex.log (z s - (t : ℂ))‖ ≤ L) :
    ‖∫ s in a..b, q s * Complex.log (z s - (t : ℂ))‖ ≤ Q * L * |b - a| ∧
    ‖∫ s in a..b, -(q s / (z s - (t : ℂ)))‖ ≤ Q / m * |b - a| := by
  constructor
  · refine norm_integral_le_of_norm_le_const (fun s hs => ?_)
    have hs' := uIoc_subset_uIcc hs
    rw [norm_mul]
    exact mul_le_mul (hQ s hs') (hlog s hs') (norm_nonneg _) (le_trans (norm_nonneg _) (hQ s hs'))
  · refine norm_integral_le_of_norm_le_const (fun s hs => ?_)
    have hs' := uIoc_subset_uIcc hs
    rw [norm_neg, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hsep s hs') |>.trans
      (div_le_div_of_nonneg_right (hQ s hs') hm.le)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.hasDerivAt_log_sub_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_log_sub_real

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.log_side_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_side_hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.norm_log_le_of_norm_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_log_le_of_norm_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.log_side_norm_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_side_norm_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
