module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The complex phase defect of the shifted Langer chart

The contour in `ctu:tip-kernel` (1) uses the difference between a three-halves
power and its first Taylor polynomial. Factoring the cubic in the two square
roots gives exact quadratic cancellation for both the phase and its derivative.
The results here are local in the chart and apply to either sign of the shift.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open Complex

theorem sqrt_sq_upper (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · unfold Complex.sqrt
    rw [pow_two, ← Complex.cpow_add _ _ hz]
    norm_num

private theorem sqrt_ne_zero_upper {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  apply hz
  rw [← sqrt_sq_upper z, h, zero_pow (by decide : 2 ≠ 0)]

/-- The principal square root is continuous up to the upper bank of the real axis. -/
theorem continuousOn_upper_sqrt : ContinuousOn Complex.sqrt {z : ℂ | 0 ≤ z.im} := by
  have hc : Continuous (fun z : ℂ => (↑(√((‖z‖ + z.re) / 2)) : ℂ) +
      (↑(√((‖z‖ - z.re) / 2)) : ℂ) * I) := by fun_prop
  refine hc.continuousOn.congr fun z hz => ?_
  rw [Complex.sqrt_eq_real_add_ite, ite_eq_left (show 0 ≤ z.im from hz), one_mul]

private theorem sqrt_hasDerivAt_inv {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  refine (Complex.hasDerivAt_sqrt hz).congr_deriv ?_
  rw [show (-1 / 2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg, ← Complex.sqrt,
    show (1 / (2 * z.sqrt) : ℂ) = z.sqrt⁻¹ * 2⁻¹ by rw [div_eq_mul_inv, mul_inv_rev, one_mul]]
  rw [div_eq_mul_inv]

private theorem norm_sqrt_upper (z : ℂ) : ‖Complex.sqrt z‖ = √‖z‖ := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (norm_nonneg z) (norm_nonneg (Complex.sqrt z))).2
  rw [← norm_pow, sqrt_sq_upper]

private theorem norm_sqrt_le_add {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    ‖Complex.sqrt z‖ ≤ ‖Complex.sqrt z + Complex.sqrt w‖ := by
  have hr (v : ℂ) : 0 ≤ (Complex.sqrt v).re := by
    rw [Complex.sqrt_eq_real_add_ite]
    split_ifs <;> simp <;> positivity
  have hi (v : ℂ) (hv : 0 ≤ v.im) : 0 ≤ (Complex.sqrt v).im := by
    rw [Complex.sqrt_eq_real_add_ite]
    simp [hv]
    positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, add_re, add_im]
  apply Real.sqrt_le_sqrt
  nlinarith only [sq_nonneg (Complex.sqrt w).re, sq_nonneg (Complex.sqrt w).im,
    mul_nonneg (hr z) (hr w), mul_nonneg (hi z hz) (hi w hw)]

/-- The phase polynomial difference in `ctu:tip-kernel` (1), with `K = c * kTip`. -/
noncomputable def chartPhase (K : ℝ) (z v : ℂ) : ℂ :=
  (K : ℂ) * (2 * Complex.sqrt z ^ 3 + 3 * ((v - z) * Complex.sqrt z) - 2 * Complex.sqrt v ^ 3)

/-- The phase derivative with respect to the old coordinate, where `dv` is the shifted chart derivative. -/
noncomputable def chartPhaseSlope (K : ℝ) (z v dv : ℂ) : ℂ :=
  3 * (K : ℂ) * (dv * (Complex.sqrt z - Complex.sqrt v) + (v - z) / (2 * Complex.sqrt z))

/-- Complex derivative of the phase defect used in `ctu:tip-kernel` (1). -/
theorem hasDerivAt_chartPhase {K : ℝ} {f : ℂ → ℂ} {z df : ℂ}
    (hz : z ∈ slitPlane) (hfz : f z ∈ slitPlane) (hf : HasDerivAt f df z) :
    HasDerivAt (fun w => chartPhase K w (f w)) (chartPhaseSlope K z (f z) df) z := by
  have hp := sqrt_hasDerivAt_inv hz
  have hq := (sqrt_hasDerivAt_inv hfz).comp z hf
  have h := ((((hp.pow 3).const_mul 2).add
    (((hf.sub (hasDerivAt_id z)).mul hp).const_mul 3)).sub
      ((hq.pow 3).const_mul 2)).const_mul (K : ℂ)
  refine h.congr_deriv ?_
  simp only [chartPhaseSlope, id, Function.comp_apply, Pi.sub_apply]
  have hp0 := sqrt_ne_zero_upper (slitPlane_ne_zero hz)
  have hq0 := sqrt_ne_zero_upper (slitPlane_ne_zero hfz)
  field_simp
  ring

private theorem sqrt_ofReal_upper_pos {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (√x : ℝ) := by
  have h := Complex.sqrt_eq_real_add_ite (a := (x : ℂ))
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, show (x + x) / 2 = x by ring] using h

private theorem sqrt_ofReal_upper_neg {x : ℝ} (hx : x ≤ 0) :
    Complex.sqrt (x : ℂ) = (√(-x) : ℝ) * I := by
  have h := Complex.sqrt_eq_real_add_ite (a := (x : ℂ))
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx, show (-x - x) / 2 = -x by ring] using h

private theorem hasDerivAt_sqrt_real_trace {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Complex.sqrt (y : ℂ)) (1 / (2 * Complex.sqrt (x : ℂ))) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have h := (((hasDerivAt_id x).neg.sqrt (neg_ne_zero.mpr hx)).ofReal_comp).mul_const I
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hn] with y hy
      exact sqrt_ofReal_upper_neg hy.le
    · rw [sqrt_ofReal_upper_neg hn.le]
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_one]
      have h0 : ((√(-x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hn)).ne'
      field_simp [h0, Complex.I_ne_zero]
      simp
  · have h := ((hasDerivAt_id x).sqrt hx).ofReal_comp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hp] with y hy
      exact sqrt_ofReal_upper_pos hy.le
    · simp only [sqrt_ofReal_upper_pos hp.le, id, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]

/-- Derivative of the upper phase trace off the two tips in `ctu:tip-kernel` (1). -/
theorem hasDerivAt_chartPhase_real {K : ℝ} {f : ℝ → ℝ} {x df : ℝ}
    (hx : x ≠ 0) (hfx : f x ≠ 0) (hf : HasDerivAt f df x) :
    HasDerivAt (fun y : ℝ => chartPhase K y (f y)) (chartPhaseSlope K x (f x) df) x := by
  have hp := hasDerivAt_sqrt_real_trace hx
  have hq := (hasDerivAt_sqrt_real_trace hfx).scomp x hf
  have hv := (hf.sub (hasDerivAt_id x)).ofReal_comp
  have h := ((((hp.pow 3).const_mul 2).add ((hv.mul hp).const_mul 3)).sub
      ((hq.pow 3).const_mul 2)).const_mul (K : ℂ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [chartPhase, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Function.comp_apply, id, Complex.ofReal_sub]
  · simp only [chartPhaseSlope, id, Function.comp_apply, Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.real_smul]
    have hp0 := sqrt_ne_zero_upper (Complex.ofReal_ne_zero.mpr hx)
    have hq0 := sqrt_ne_zero_upper (Complex.ofReal_ne_zero.mpr hfx)
    field_simp
    ring

private theorem sqrt_pow_three (x : ℝ) (hx : 0 ≤ x) : (√x) ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem sqrt_ofReal_cube_re (x : ℝ) : (Complex.sqrt (x : ℂ) ^ 3).re = (max x 0) ^ (3 / 2 : ℝ) := by
  rcases le_total 0 x with h | h
  · rw [sqrt_ofReal_upper_pos h, ← Complex.ofReal_pow, Complex.ofReal_re, max_eq_left h, sqrt_pow_three x h]
  · rw [sqrt_ofReal_upper_neg h, mul_pow, Complex.I_pow_three, ← Complex.ofReal_pow]
    simp only [mul_neg, neg_re, mul_I_re, ofReal_im, neg_zero, max_eq_right h]
    norm_num

private theorem sqrt_ofReal_cube_im (x : ℝ) :
    (Complex.sqrt (x : ℂ) ^ 3).im = - (max (-x) 0) ^ (3 / 2 : ℝ) := by
  rcases le_total 0 x with h | h
  · rw [sqrt_ofReal_upper_pos h, ← Complex.ofReal_pow, Complex.ofReal_im, max_eq_right (neg_nonpos.mpr h)]
    norm_num
  · rw [sqrt_ofReal_upper_neg h, mul_pow, Complex.I_pow_three, ← Complex.ofReal_pow,
      max_eq_left (neg_nonneg.mpr h)]
    rw [mul_neg, neg_im, mul_I_im, ofReal_re, sqrt_pow_three _ (neg_nonneg.mpr h)]

private theorem sqrt_ofReal_re (x : ℝ) : (Complex.sqrt (x : ℂ)).re = √(max x 0) := by
  rcases le_total 0 x with h | h
  · rw [sqrt_ofReal_upper_pos h, Complex.ofReal_re, max_eq_left h]
  · simp [sqrt_ofReal_upper_neg h, max_eq_right h]

private theorem sqrt_ofReal_im (x : ℝ) : (Complex.sqrt (x : ℂ)).im = √(max (-x) 0) := by
  rcases le_total 0 x with h | h
  · simp [sqrt_ofReal_upper_pos h, max_eq_right (neg_nonpos.mpr h)]
  · simp [sqrt_ofReal_upper_neg h, max_eq_left (neg_nonneg.mpr h)]

/-- Real trace of the phase in `ctu:tip-kernel` (1), twice the count difference. -/
theorem chartPhase_re (K x v : ℝ) :
    (chartPhase K x v).re = 2 * K * (max x 0) ^ (3 / 2 : ℝ) +
      3 * K * (v - x) * √(max x 0) - 2 * K * (max v 0) ^ (3 / 2 : ℝ) := by
  unfold chartPhase
  rw [← Complex.ofReal_sub]
  simp only [mul_re, mul_im, sub_re, add_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, zero_mul,
    sub_zero, sqrt_ofReal_re, sqrt_ofReal_cube_re]
  ring

/-- Imaginary trace of the phase in `ctu:tip-kernel` (1), the signed lobe difference divided by π. -/
theorem chartPhase_im (K x v : ℝ) :
    (chartPhase K x v).im = -2 * K * (max (-x) 0) ^ (3 / 2 : ℝ) +
      3 * K * (v - x) * √(max (-x) 0) + 2 * K * (max (-v) 0) ^ (3 / 2 : ℝ) := by
  unfold chartPhase
  rw [← Complex.ofReal_sub]
  simp only [mul_im, sub_im, add_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, zero_mul,
    add_zero, sqrt_ofReal_im, sqrt_ofReal_cube_im]
  ring

/-- Exact quadratic factorization of the phase in `ctu:tip-kernel` (1). -/
theorem chartPhase_factor (K : ℝ) (z v : ℂ) (hs : Complex.sqrt z + Complex.sqrt v ≠ 0) :
    chartPhase K z v =
      -(K : ℂ) * (v - z) ^ 2 * (Complex.sqrt z + 2 * Complex.sqrt v) /
        (Complex.sqrt z + Complex.sqrt v) ^ 2 := by
  unfold chartPhase
  have h : v - z = (Complex.sqrt v - Complex.sqrt z) * (Complex.sqrt z + Complex.sqrt v) := by
    calc
      v - z = Complex.sqrt v ^ 2 - Complex.sqrt z ^ 2 := by rw [sqrt_sq_upper, sqrt_sq_upper]
      _ = _ := by ring
  rw [h]
  field_simp
  ring

/-- Exact quadratic cancellation of the derivative in `ctu:tip-kernel` (1). -/
theorem chartPhaseSlope_factor (K : ℝ) (z v dv : ℂ) (hp : Complex.sqrt z ≠ 0)
    (hs : Complex.sqrt z + Complex.sqrt v ≠ 0) :
    chartPhaseSlope K z v dv = (3 * (K : ℂ) / 2) *
      ((v - z) ^ 2 / (Complex.sqrt z * (Complex.sqrt z + Complex.sqrt v) ^ 2) -
        2 * (v - z) * (dv - 1) / (Complex.sqrt z + Complex.sqrt v)) := by
  have h : v - z = (Complex.sqrt v - Complex.sqrt z) * (Complex.sqrt z + Complex.sqrt v) := by
    calc
      v - z = Complex.sqrt v ^ 2 - Complex.sqrt z ^ 2 := by rw [sqrt_sq_upper, sqrt_sq_upper]
      _ = _ := by ring
  unfold chartPhaseSlope
  rw [h]
  field_simp
  ring

/-- Uniform bounds for the phase and its derivative on the three separated sides
of the contour in `ctu:tip-kernel` (1). Here `m` bounds the old square root from
below, `M` bounds both square roots above, and the two shift bounds are pointwise. -/
theorem chartPhase_bounds {K m M ε η : ℝ} {z v dv : ℂ}
    (hm : 0 < m) (hz : 0 ≤ z.im) (hv : 0 ≤ v.im)
    (hlo : m ≤ √‖z‖) (hzhi : √‖z‖ ≤ M) (hvhi : √‖v‖ ≤ M)
    (he : ‖v - z‖ ≤ ε) (hd : ‖dv - 1‖ ≤ η) :
    ‖chartPhase K z v‖ ≤ |K| * ε ^ 2 * (3 * M) / m ^ 2 ∧
      ‖chartPhaseSlope K z v dv‖ ≤ 3 * |K| / 2 * (ε ^ 2 / m ^ 3 + 2 * ε * η / m) := by
  have he0 := (norm_nonneg _).trans he
  have hmM := hm.le.trans (hlo.trans hzhi)
  have hp := (norm_sqrt_upper z).symm ▸ hlo
  have hs := hp.trans (norm_sqrt_le_add hz hv)
  have hp0 : Complex.sqrt z ≠ 0 := norm_pos_iff.mp (hm.trans_le hp)
  have hs0 : Complex.sqrt z + Complex.sqrt v ≠ 0 := norm_pos_iff.mp (hm.trans_le hs)
  have hnum : ‖Complex.sqrt z + 2 * Complex.sqrt v‖ ≤ 3 * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_sqrt_upper, norm_sqrt_upper, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith only [hzhi, hvhi]
  constructor
  · rw [chartPhase_factor _ _ _ hs0, norm_div, norm_mul, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
        (abs_nonneg _)) hnum (norm_nonneg _) (by positivity))
      (by positivity) (pow_le_pow_left₀ hm.le hs 2)
  · rw [chartPhaseSlope_factor _ _ _ _ hp0 hs0, norm_mul, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, show ‖(3 : ℂ)‖ = 3 by norm_num,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans _) (by positivity)
    rw [norm_div, norm_div, norm_pow, norm_mul, norm_pow, norm_mul, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply add_le_add
    · apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) he 2) (by positivity)
      simpa only [pow_succ, pow_one, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul hp (pow_le_pow_left₀ hm.le hs 2) (by positivity) (norm_nonneg _)
    · exact div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) he0) ((norm_nonneg _).trans hd))
        (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hd (norm_nonneg _) (mul_nonneg (by norm_num) he0))
        hm hs

/-- The phase slope is continuous up to the upper boundary away from the old tip. -/
theorem continuousOn_chartPhaseSlope {K : ℝ} {S : Set ℂ} {f df : ℂ → ℂ}
    (hf : ContinuousOn f S) (hd : ContinuousOn df S) (hi : ∀ z ∈ S, 0 ≤ z.im)
    (hif : ∀ z ∈ S, 0 ≤ (f z).im) (h0 : ∀ z ∈ S, z ≠ 0) :
    ContinuousOn (fun z => chartPhaseSlope K z (f z) (df z)) S := by
  have hp := continuousOn_upper_sqrt.mono hi
  have hq := continuousOn_upper_sqrt.comp hf hif
  exact continuousOn_const.mul ((hd.mul (hp.sub hq)).add
    ((hf.sub continuousOn_id).div (continuousOn_const.mul hp)
      (fun z hz => mul_ne_zero (by norm_num) (sqrt_ne_zero_upper (h0 z hz)))))

/-- A local integrable growth bound for the derivative of the phase on
the bottom of the contour in `ctu:tip-kernel` (1). The only inverse square
root in its derivative is at the old tip. -/
theorem chartPhaseSlope_bottom_bound {K M D E x ε : ℝ} {v dv : ℂ}
    (hx : x ≠ 0) (hz : √‖(x : ℂ) + ε * I‖ ≤ M) (hv : √‖v‖ ≤ M)
    (hd : ‖dv‖ ≤ D) (he : ‖v - ((x : ℂ) + ε * I)‖ ≤ E) :
    ‖chartPhaseSlope K ((x : ℂ) + ε * I) v dv‖ ≤
      (3 * |K| * (D * (2 * M) + E / 2)) * (1 + |x| ^ (-(1 / 2) : ℝ)) := by
  let z : ℂ := (x : ℂ) + ε * I
  have hxz : |x| ≤ ‖z‖ := by
    simpa only [z, add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, zero_mul, ofReal_im, sub_zero,
      add_zero] using abs_re_le_norm z
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans hz
  have hE : 0 ≤ E := (norm_nonneg _).trans he
  have hD : 0 ≤ D := (norm_nonneg _).trans hd
  have hN : ‖Complex.sqrt z - Complex.sqrt v‖ ≤ 2 * M := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_sqrt_upper, norm_sqrt_upper]
    linarith only [hz, hv]
  have hInv : ‖v - z‖ / (2 * √‖z‖) ≤ E / 2 * |x| ^ (-(1 / 2) : ℝ) := by
    have hxS := Real.sqrt_pos.mpr hx0
    have h := div_le_div₀ hE he (by positivity : 0 < 2 * √|x|)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxz) (by norm_num : (0 : ℝ) ≤ 2))
    convert h using 1
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
    field_simp [hxS.ne']
  have hvterm := mul_le_mul hd hN (norm_nonneg _) hD
  have hxP : 0 ≤ |x| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hP : D * (2 * M) + E / 2 * |x| ^ (-(1 / 2) : ℝ) ≤
      (D * (2 * M) + E / 2) * (1 + |x| ^ (-(1 / 2) : ℝ)) := by
    nlinarith only [hE, mul_nonneg (mul_nonneg hD (by positivity : 0 ≤ 2 * M)) hxP]
  change ‖chartPhaseSlope K z v dv‖ ≤ _
  unfold chartPhaseSlope
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(3 : ℂ)‖ = 3 by norm_num]
  calc
    _ ≤ 3 * |K| * (D * (2 * M) + E / 2 * |x| ^ (-(1 / 2) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_div, norm_mul, Complex.norm_two, norm_sqrt_upper]
      exact add_le_add hvterm hInv
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg K))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartPhase_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPhase_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.hasDerivAt_chartPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_chartPhase

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
