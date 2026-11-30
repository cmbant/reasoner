module

public import FormalResearch.Special.AiryReal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Laplace reduction on the upper Airy contour

C11 (2), `cts:regI-vdC`: the infinite horizontal Airy contour above the
branch point. Absolute integrability permits Laplace insertion and interchange.
Finite-contour comparison and the CFU amplitude estimates are separate steps.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm

private lemma integrableOn_laplaceWeight {p : ℝ} (hp : -1 < p) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (t ^ p : ℝ) * Complex.exp (-w * (t : ℂ))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp one_pos hw
  simp only [Real.rpow_one] at h
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    Complex.norm_exp]
  simp [mul_re]

/-- C11 (2), `cts:regI-vdC`: the complex Gamma Laplace integral in the open
right half-plane. It fixes the principal power used when inserting the Laplace
representation above a branch point. -/
theorem integral_laplaceWeight {p : ℝ} (hp : -1 < p) {w : ℂ} (hw : 0 < w.re) :
    (∫ t in Ioi (0 : ℝ), (t ^ p : ℝ) * Complex.exp (-w * (t : ℂ))) =
      w ^ (-((p + 1 : ℝ) : ℂ)) * (Real.Gamma (p + 1) : ℝ) := by
  let F (w : ℂ) := ∫ t in Ioi (0 : ℝ), (t ^ p : ℝ) * Complex.exp (-w * (t : ℂ))
  let G (w : ℂ) := w ^ (-((p + 1 : ℝ) : ℂ)) * (Real.Gamma (p + 1) : ℝ)
  let D : Set ℂ := {w | 0 < w.re}
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ F D := by
    intro z hz
    have hz' : 0 < z.re := hz
    let W (z : ℂ) (t : ℝ) := (t ^ p : ℝ) * Complex.exp (-z * (t : ℂ))
    let W' (z : ℂ) (t : ℝ) := -(t : ℂ) * W z t
    have hball : ∀ y ∈ Metric.ball z (z.re / 2), z.re / 2 ≤ y.re := by
      intro y hy
      rw [Metric.mem_ball, Complex.dist_eq] at hy
      have h := (abs_le.mp (Complex.abs_re_le_norm (y - z))).1
      simp only [sub_re] at h
      linarith only [h, hy]
    have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (show -1 < p + 1 by linarith only [hp]) one_pos (half_pos hz')
    simp only [Real.rpow_one] at hb
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := W) (F' := W')
      (x₀ := z) (Metric.ball_mem_nhds z (half_pos hz'))
      (Eventually.of_forall fun _ => by dsimp [W]; fun_prop)
      (integrableOn_laplaceWeight hp hz') (by dsimp [W', W]; fun_prop)
      (bound := fun t => t ^ (p + 1) * Real.exp (-(z.re / 2) * t)) ?_ hb ?_
    · exact h.2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht' : 0 < t := ht
      dsimp [W', W]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht'.le, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),
        Complex.norm_exp, ← mul_assoc, mul_comm t, ← Real.rpow_add_one ht'.ne']
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hball y hy) ht'.le)))
        (Real.rpow_nonneg ht'.le _)
    · exact Eventually.of_forall fun t y _ => by
        have hd := (((hasDerivAt_id y).neg.mul_const (t : ℂ)).cexp.const_mul
          ((t ^ p : ℝ) : ℂ))
        have hd' : HasDerivAt (fun z => W z t)
            ((t ^ p : ℝ) * (Complex.exp (-y * (t : ℂ)) * (-1 * (t : ℂ)))) y := hd
        refine hd'.congr_deriv ?_
        dsimp [W', W]
        ring
  have hG : DifferentiableOn ℂ G D := by
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    exact ((differentiableAt_id.cpow (differentiableAt_const _) hslit).mul_const _).differentiableWithinAt
  have hreal (r : ℝ) (hr : 0 < r) : F (r : ℂ) = G (r : ℂ) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1)
      (by linarith only [hp]) hr
    simp only [add_sub_cancel_right] at h
    have he (t : ℝ) :
        (↑(t ^ p) : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) =
          ((t ^ p * Real.exp (-(r * t)) : ℝ) : ℂ) := by push_cast; ring_nf
    dsimp only [F, G]
    simp_rw [he]
    rw [integral_complex_ofReal, h, Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow hr.le, Real.rpow_neg hr.le, one_div, Real.inv_rpow hr.le]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((1 + r / 2 : ℝ) : ℂ), hrU ?_, hreal _ (by positivity), ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq,
        show (((1 + r / 2 : ℝ) : ℂ) - 1) = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
      linarith only [hr]
  exact (hF.analyticOnNhd hD).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hD)
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num [D]) hfreq hw

private lemma airyPoly_add_real (k : ℕ) (d : ℝ) (A : ℂ) (x t : ℝ) :
    airyPoly k d (A + t) x = airyPoly k d A x * Complex.exp (-airyLine d x * t) := by
  unfold airyPoly airyKernel
  rw [show airyLine d x ^ 3 / 3 - (A + t) * airyLine d x =
    (airyLine d x ^ 3 / 3 - A * airyLine d x) + -airyLine d x * t by ring, Complex.exp_add]
  ring

/-- C11 (2), `cts:regI-vdC`: Laplace insertion for a cubic contour moment.
The left contour is written in the vertical Airy coordinate `d + ix`. The
branch point is at `-σ` in this coordinate. Both integrations are absolute. -/
theorem upperCfu_laplace_moment {p d σ : ℝ} (hp : -1 < p) (hd : 0 < d)
    (hσ : 0 < σ + d) (k : ℕ) (A : ℂ) :
    (∫ x : ℝ, airyPoly k d A x * (σ + airyLine d x) ^ (-((p + 1 : ℝ) : ℂ))) *
        (Real.Gamma (p + 1) : ℝ) =
      (2 * (π : ℂ)) *
        ∫ t in Ioi (0 : ℝ), (t ^ p * Real.exp (-(σ * t)) : ℝ) * airyMom k d (A + t) := by
  let K (x t : ℝ) := airyPoly k d A x *
    ((t ^ p : ℝ) * Complex.exp (-(σ + airyLine d x) * t))
  have hw (x : ℝ) : (σ + airyLine d x).re = σ + d := by simp [airyLine, mul_re]
  have hnorm (x : ℝ) {t : ℝ} (ht : 0 < t) :
      ‖K x t‖ = ‖airyPoly k d A x‖ * (t ^ p * Real.exp (-(σ + d) * t)) := by
    simp only [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re, hw]
  have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp one_pos hσ
  simp only [Real.rpow_one] at hg
  have hKm : Measurable (Function.uncurry K) := by
    have hpoly : Measurable (fun xt : ℝ × ℝ => airyPoly k d A xt.1) :=
      (continuous_airyPoly k d A).measurable.comp measurable_fst
    dsimp [Function.uncurry, K, airyLine]
    fun_prop
  have hprod : Integrable (Function.uncurry K) (volume.prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_airyPoly hd k A).norm.mul_prod hg).mono' ?_ ?_
    · exact hKm.aestronglyMeasurable
    · have hprodNorm : Measurable (fun xt : ℝ × ℝ => ‖airyPoly k d A xt.1‖ *
          (xt.2 ^ p * Real.exp (-(σ + d) * xt.2))) :=
        ((continuous_airyPoly k d A).measurable.comp measurable_fst).norm.mul (by fun_prop)
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hKm.norm hprodNorm)]
      exact Eventually.of_forall fun x => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hnorm x ht).le
  have hK (x t : ℝ) : K x t =
      (t ^ p * Real.exp (-(σ * t)) : ℝ) * airyPoly k d (A + t) x := by
    rw [airyPoly_add_real]
    dsimp [K]
    push_cast
    rw [show -(σ + airyLine d x) * (t : ℂ) = -(σ * t) + -airyLine d x * t by ring,
      Complex.exp_add]
    ring
  calc
    _ = ∫ x, (∫ t in Ioi (0 : ℝ), K x t) := by
      rw [← integral_mul_const]
      congr 1
      ext x
      simp only [K, integral_const_mul, integral_laplaceWeight hp (hw x ▸ hσ), mul_assoc]
    _ = ∫ t in Ioi (0 : ℝ), (∫ x, K x t) := integral_integral_swap hprod
    _ = _ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [hK, integral_const_mul, airyMom]
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp

private lemma integrable_airyPoly_branch {d σ p : ℝ} (hd : 0 < d) (hσ : 0 < σ + d)
    (hp : 0 < p + 1) (k : ℕ) (A : ℂ) :
    Integrable (fun x : ℝ => airyPoly k d A x * (σ + airyLine d x) ^ (-((p + 1 : ℝ) : ℂ))) := by
  refine ((integrable_airyPoly hd k A).norm.mul_const ((σ + d) ^ (-(p + 1)))).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hm := (continuous_airyPoly k d A).measurable
    dsimp [airyLine]
    fun_prop
  · refine Eventually.of_forall fun x => ?_
    have hre : (σ + airyLine d x).re = σ + d := by simp [airyLine, mul_re]
    have hb : σ + d ≤ ‖σ + airyLine d x‖ := hre ▸ Complex.re_le_norm _
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_cpow_real]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hσ hb (neg_nonpos.mpr hp.le))
      (norm_nonneg _)

/-- C11 (2), `cts:regI-vdC`: the saddle factor in the secant term shifts the
Laplace weight from `t^p` to `-t^(p+1)`, by the Airy equation.
The vertical coordinate `z = d + ix` corresponds to `s = iz`, so
`A - z²` is the horizontal saddle factor `s² + A`. -/
theorem upperCfu_laplace_secant_moment {p d σ : ℝ} (hp : -1 < p) (hd : 0 < d)
    (hσ : 0 < σ + d) (A : ℂ) :
    (∫ x : ℝ, (A - airyLine d x ^ 2) * airyPoly 0 d A x *
        (σ + airyLine d x) ^ (-((p + 1 : ℝ) : ℂ))) * (Real.Gamma (p + 1) : ℝ) =
      -(2 * (π : ℂ)) *
        ∫ t in Ioi (0 : ℝ), (t ^ (p + 1) * Real.exp (-(σ * t)) : ℝ) * airyMom 0 d (A + t) := by
  let J (k : ℕ) := ∫ t in Ioi (0 : ℝ), (t ^ p * Real.exp (-(σ * t)) : ℝ) * airyMom k d (A + t)
  have hp' : 0 < p + 1 := by linarith only [hp]
  have hi (k : ℕ) : IntegrableOn (fun t : ℝ =>
      (t ^ p * Real.exp (-(σ * t)) : ℝ) * airyMom k d (A + t)) (Ioi 0) := by
    let h (t : ℝ) := t ^ p * Real.exp (-(σ + d) * t)
    have hh : IntegrableOn h (Ioi 0) := by
      simpa only [h, Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hp one_pos hσ
    have hπ : 0 < 2 * π := by positivity
    refine (hh.const_mul ((2 * π)⁻¹ * ∫ x, ‖airyPoly k d A x‖)).mono' ?_ ?_
    · have hm : Continuous (fun t : ℝ => airyMom k d (A + t)) :=
        (show Differentiable ℂ (airyMom k d) from
          (fun z => (hasDerivAt_airyMom hd k z).differentiableAt)).continuous.comp
          (continuous_const.add Complex.continuous_ofReal)
      have hm' := hm.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t ^ p * Real.exp (-(σ * t)) := mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
      have hn (x : ℝ) : ‖airyPoly k d (A + t) x‖ =
          ‖airyPoly k d A x‖ * Real.exp (-d * t) := by
        rw [airyPoly_add_real, norm_mul, Complex.norm_exp]
        simp [airyLine, mul_re]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, airyMom, norm_mul]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)) ht0).trans_eq ?_
      simp_rw [hn]
      rw [integral_mul_const, one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg hπ.le]
      have he : Real.exp (-(σ + d) * t) = Real.exp (-(σ * t)) * Real.exp (-d * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp [h]
      rw [he]
      ring
  have he (x : ℝ) : (A - airyLine d x ^ 2) * airyPoly 0 d A x *
      (σ + airyLine d x) ^ (-((p + 1 : ℝ) : ℂ)) =
      A * (airyPoly 0 d A x * (σ + airyLine d x) ^ (-((p + 1 : ℝ) : ℂ))) -
        airyPoly 2 d A x * (σ + airyLine d x) ^ (-((p + 1 : ℝ) : ℂ)) := by
    simp only [airyPoly, pow_zero, one_mul, neg_sq]
    ring
  simp_rw [he]
  rw [integral_sub ((integrable_airyPoly_branch hd hσ hp' 0 A).const_mul A)
    (integrable_airyPoly_branch hd hσ hp' 2 A), integral_const_mul, sub_mul, mul_assoc,
    upperCfu_laplace_moment hp hd hσ 0 A, upperCfu_laplace_moment hp hd hσ 2 A]
  change A * ((2 * (π : ℂ)) * J 0) - (2 * (π : ℂ)) * J 2 = _
  have hJ : A * J 0 - J 2 =
      ∫ t in Ioi (0 : ℝ), -(t ^ (p + 1) * Real.exp (-(σ * t)) : ℝ) * airyMom 0 d (A + t) := by
    unfold J
    rw [← integral_const_mul, ← integral_sub ((hi 0).const_mul A) (hi 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    rw [airyMom_two hd, Real.rpow_add_one ht'.ne']
    push_cast
    ring
  rw [show A * ((2 * (π : ℂ)) * J 0) - (2 * (π : ℂ)) * J 2 =
      (2 * (π : ℂ)) * (A * J 0 - J 2) by ring, hJ]
  simp only [neg_mul, integral_neg, mul_neg]

/-- C11 (2), `cts:regI-vdC`: branch-safe rotation from the right half-plane
to the upper half-plane. The strict inequality on the real part fixes the
principal branch through the entire rotation. -/
theorem upperCfu_rotated_cpow {w : ℂ} (hw : 0 < w.re) (ν : ℂ) :
    (I * w) ^ ν = Complex.exp ((π / 2 : ℂ) * I * ν) * w ^ ν := by
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [Complex.mul_cpow (by
    rw [Complex.arg_I]
    constructor <;> linarith only [(abs_lt.mp ha).1, (abs_lt.mp ha).2, Real.pi_pos]),
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]

/-- C11 (2), `cts:regI-vdC`: the principal branch Laplace identity for
`Im s > -σ`, including the two powers `p = -1/2` and `p = 1/2` used by the
leading and secant terms. -/
theorem upperCfu_laplace_branch {p σ : ℝ} {s : ℂ} (hp : -1 < p) (hs : -σ < s.im) :
    (s + σ * I) ^ (-((p + 1 : ℝ) : ℂ)) =
      Complex.exp (-(π / 2 : ℂ) * I * (p + 1)) / (Real.Gamma (p + 1) : ℝ) *
        ∫ t in Ioi (0 : ℝ), (t ^ p : ℝ) * Complex.exp (-(σ * (t : ℂ)) + I * s * t) := by
  have hw : 0 < ((σ : ℂ) - I * s).re := by
    simp only [sub_re, ofReal_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
    linarith only [hs]
  have hΓ : (Real.Gamma (p + 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith only [hp])).ne'
  have he (t : ℝ) : -(σ * (t : ℂ)) + I * s * t = -((σ : ℂ) - I * s) * t := by ring
  simp_rw [he, integral_laplaceWeight hp hw]
  rw [show s + σ * I = I * ((σ : ℂ) - I * s) by linear_combination s * I_mul_I,
    upperCfu_rotated_cpow hw]
  push_cast
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.integral_laplaceWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_laplaceWeight

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_laplace_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_laplace_moment

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_laplace_secant_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_laplace_secant_moment

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_rotated_cpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_rotated_cpow

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_laplace_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_laplace_branch

end FormalResearch.ModularBootstrap.FiveTerm
