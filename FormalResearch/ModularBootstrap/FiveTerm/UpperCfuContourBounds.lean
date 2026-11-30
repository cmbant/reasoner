module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Weighted bounds on the rescaled Region-I saddle contour

C11 (2), `cts:regI-vdC`, the odd divided-difference remainder for large
positive `v`. With saddle radius `b = 2^(1/3) √v`, the reflected segments
have the same absolute bounds as the right-hand ones. The two right-hand
pieces below retain the real parameter Jacobian (the arc-length factor
`√2` for both linear pieces can be included in the outer constant).
-/

@[expose] public section

open Complex Set MeasureTheory Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

/-- The cubic phase modulus at the rescaled argument `-b²`. -/
noncomputable def upperCubicWeight (b : ℝ) (w : ℂ) : ℝ :=
  ‖Complex.exp (I * (-(b : ℂ) ^ 2 * w + w ^ 3 / 3))‖

private lemma upperCubicWeight_xy (b x y : ℝ) :
    upperCubicWeight b ((x : ℂ) + y * I) =
      Real.exp ((b ^ 2 - x ^ 2) * y + y ^ 3 / 3) := by
  unfold upperCubicWeight
  rw [Complex.norm_exp]
  congr 1
  simp only [pow_succ, pow_zero, mul_one, neg_mul, neg_re, neg_im, mul_re, mul_im,
    add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero, zero_add,
    add_zero, one_mul, mul_one, sub_zero, zero_sub, div_ofNat_im]
  ring

/-- C11 (2), `cts:regI-vdC`: the large-`v` saddle segment has integrated
weight `O(b⁻¹)` for an inverse-half-power amplitude. The full semi-infinite
segment dominates every truncated segment used in the CFU chart. -/
theorem upperCfu_saddle_inverse_half_bound {b : ℝ} (hb : 0 < b) :
    let w (u : ℝ) : ℂ := (b * (1 + u) : ℝ) + (b * u : ℝ) * I
    let f (u : ℝ) := ‖w u‖ ^ (-(1 / 2) : ℝ) * upperCubicWeight b (w u)
    IntegrableOn f (Ioi (-(1 / 2) : ℝ)) ∧
      b * (∫ u in Ioi (-(1 / 2) : ℝ), f u) ≤ Real.sqrt (6 * π / 5) / b := by
  intro w f
  let g (u : ℝ) := (b / 2) ^ (-(1 / 2) : ℝ) * Real.exp (-((5 / 3 : ℝ) * b ^ 3) * u ^ 2)
  have hG : Integrable g := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hdom u (hu : -(1 / 2 : ℝ) < u) : f u ≤ g u := by
    have hre : (w u).re = b * (1 + u) := by simp [w, mul_re]
    have hnorm : b / 2 ≤ ‖w u‖ := by
      have hh := Complex.re_le_norm (w u)
      rw [hre] at hh
      exact (by nlinarith only [mul_pos hb (show 0 < u + 1 / 2 by linarith only [hu])] :
        b / 2 ≤ b * (1 + u)).trans hh
    have he : (b ^ 2 - (b * (1 + u)) ^ 2) * (b * u) + (b * u) ^ 3 / 3 ≤
        -((5 / 3 : ℝ) * b ^ 3) * u ^ 2 := by
      have h := mul_nonneg (mul_nonneg (pow_nonneg hb.le 3) (sq_nonneg u))
        (show 0 ≤ u + 1 / 2 by linarith only [hu])
      nlinarith only [h]
    dsimp [f, g]
    rw [show w u = ((b * (1 + u) : ℝ) : ℂ) + ((b * u : ℝ) : ℂ) * I from rfl,
      upperCubicWeight_xy]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (half_pos hb) hnorm (by norm_num))
      (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (Real.rpow_nonneg (half_pos hb).le _)
  have hpos (u : ℝ) : 0 ≤ f u := by dsimp [f, upperCubicWeight]; positivity
  have hcont : ContinuousOn f (Ioi (-(1 / 2) : ℝ)) := by
    have hw : Continuous w := by dsimp [w]; fun_prop
    have hf : Continuous (fun u => upperCubicWeight b (w u)) := by unfold upperCubicWeight; fun_prop
    refine (hw.norm.continuousOn.rpow_const ?_).mul hf.continuousOn
    intro u hu
    left
    exact (norm_pos_iff.mpr (fun h =>
      (mul_pos hb (show 0 < 1 + u by linarith only [show -(1 / 2 : ℝ) < u from hu])).ne'
        (by simpa [w, mul_re] using congrArg Complex.re h))).ne'
  have hi : IntegrableOn f (Ioi (-(1 / 2) : ℝ)) :=
    hG.integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        rw [Real.norm_of_nonneg (hpos u)]
        exact hdom u hu)
  refine ⟨hi, ?_⟩
  have hle := setIntegral_mono_on hi hG.integrableOn measurableSet_Ioi (fun u hu => hdom u hu)
  have hfull : (∫ u in Ioi (-(1 / 2) : ℝ), g u) ≤ ∫ u : ℝ, g u :=
    setIntegral_le_integral hG (Eventually.of_forall fun _ => by dsimp [g]; positivity)
  refine (mul_le_mul_of_nonneg_left (hle.trans hfull) hb.le).trans_eq ?_
  simp only [g, integral_const_mul, integral_gaussian]
  rw [Real.rpow_neg (half_pos hb).le, ← Real.sqrt_eq_rpow]
  have hsq : (1 / (Real.sqrt (b / 2)) * Real.sqrt (π / ((5 / 3 : ℝ) * b ^ 3))) ^ 2 =
      (Real.sqrt (6 * π / 5) / b ^ 2) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (half_pos hb).le,
      Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hfac : 1 / (Real.sqrt (b / 2)) * Real.sqrt (π / ((5 / 3 : ℝ) * b ^ 3)) =
      Real.sqrt (6 * π / 5) / b ^ 2 := by
    have h₁ : 0 ≤ 1 / (Real.sqrt (b / 2)) * Real.sqrt (π / ((5 / 3 : ℝ) * b ^ 3)) := by positivity
    have h₂ : 0 ≤ Real.sqrt (6 * π / 5) / b ^ 2 := by positivity
    nlinarith only [hsq, h₁, h₂]
  rw [inv_eq_one_div, hfac]
  field_simp

/-- C11 (2), `cts:regI-vdC`: the large-`v` joining ray has integrated
weight `O(b⁻¹)`. Here the damping is exponential in the distance from
the origin, with rate proportional to the squared saddle radius. -/
theorem upperCfu_join_inverse_half_bound {b : ℝ} (hb : 0 < b) :
    let w (ξ : ℝ) : ℂ := (ξ : ℂ) - ξ * I
    let f (ξ : ℝ) := ‖w ξ‖ ^ (-(1 / 2) : ℝ) * upperCubicWeight b (w ξ)
    IntegrableOn f (Ioo 0 (b / 2)) ∧
      (∫ ξ in Ioo 0 (b / 2), f ξ) ≤ Real.sqrt (6 / 5) * Real.sqrt π / b := by
  intro w f
  let a := (5 / 6 : ℝ) * b ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g (ξ : ℝ) := ξ ^ (-(1 / 2) : ℝ) * Real.exp (-a * ξ)
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (by norm_num : (-1 : ℝ) < -(1 / 2)) one_pos ha
  have hsub : Ioo (0 : ℝ) (b / 2) ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hdom ξ (hξ : ξ ∈ Ioo (0 : ℝ) (b / 2)) : f ξ ≤ g ξ := by
    have hre : (w ξ).re = ξ := by simp [w, mul_re]
    have hnorm : ξ ≤ ‖w ξ‖ := calc
      ξ = (w ξ).re := hre.symm
      _ ≤ ‖w ξ‖ := Complex.re_le_norm _
    have hsq : ξ ^ 2 ≤ b ^ 2 / 4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hξ.2.le) (show 0 ≤ b / 2 + ξ by linarith [hξ.1])]
    have hph : (b ^ 2 - ξ ^ 2) * (-ξ) + (-ξ) ^ 3 / 3 ≤ -a * ξ := by
      dsimp [a]
      nlinarith only [mul_nonneg hξ.1.le (sub_nonneg.mpr hsq)]
    have hphase : upperCubicWeight b (w ξ) =
        Real.exp ((b ^ 2 - ξ ^ 2) * (-ξ) + (-ξ) ^ 3 / 3) := by
      rw [show w ξ = (ξ : ℂ) + ((-ξ : ℝ) : ℂ) * I by simp [w, sub_eq_add_neg],
        upperCubicWeight_xy]
    dsimp [f, g]
    rw [hphase]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hξ.1 hnorm (by norm_num))
      (Real.exp_le_exp.mpr hph) (Real.exp_pos _).le (Real.rpow_nonneg hξ.1.le _)
  have hf0 (ξ : ℝ) : 0 ≤ f ξ := by dsimp [f, upperCubicWeight]; positivity
  have hm : Measurable f := by unfold f w upperCubicWeight; fun_prop
  have hi : IntegrableOn f (Ioo 0 (b / 2)) :=
    (hg.mono_set hsub).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ξ hξ => by
        rw [Real.norm_of_nonneg (hf0 ξ)]
        exact hdom ξ hξ)
  refine ⟨hi, (setIntegral_mono_on hi (hg.mono_set hsub) measurableSet_Ioo hdom).trans ?_⟩
  refine (setIntegral_mono_set hg ?_ (Eventually.of_forall hsub)).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hξ) _) (Real.exp_pos _).le
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) ha
  norm_num [Real.Gamma_one_half_eq] at hh
  rw [show (∫ ξ in Ioi (0 : ℝ), g ξ) = (1 / a) ^ (1 / 2 : ℝ) * Real.sqrt π by
      simpa only [g, one_div, neg_mul] using hh,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  dsimp [a]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 6), Real.sqrt_sq hb.le]
  have hr : Real.sqrt (6 / 5) = 1 / Real.sqrt (5 / 6) := by
    rw [show (6 / 5 : ℝ) = 1 / (5 / 6) by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one]
  rw [hr]
  field_simp

/-- C11 (2), `cts:regI-vdC`: separation from the downward branch point
on the upper half-plane and the two sectors containing the joining rays.
The large-`v` saddle segments are in this union as well. -/
theorem upperCfu_branch_separation {w : ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hw : 0 ≤ w.im ∨ |w.im| ≤ |w.re|) :
    (‖w‖ + τ) / 4 ≤ ‖w + τ * I‖ := by
  let z := w + τ * I
  have hzr : z.re = w.re := by simp [z, mul_re]
  have hzi : z.im = w.im + τ := by simp [z, mul_im]
  have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hz2 : ‖z‖ ^ 2 = w.re ^ 2 + (w.im + τ) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hzr, hzi]
    ring
  have hnorm : ‖w‖ ≤ 3 / 2 * ‖z‖ := by
    suffices h : ‖w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 by
      have h' : ‖w‖ ^ 2 ≤ (3 / 2 * ‖z‖) ^ 2 := by
        nlinarith only [h, sq_nonneg ‖z‖]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h'
    rcases hw with hu | hu
    · rw [hw2, hz2]
      nlinarith only [mul_nonneg hu hτ, sq_nonneg τ, sq_nonneg w.re, sq_nonneg w.im]
    · have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs, sq_abs] at hu'
      rw [hw2, hz2]
      nlinarith only [hu', sq_nonneg (w.im + τ)]
  have ht : τ ≤ ‖z‖ + ‖w‖ := by
    have h := norm_sub_le z w
    rw [show z - w = τ * I by dsimp [z]; ring, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hτ] at h
    exact h
  change (‖w‖ + τ) / 4 ≤ ‖z‖
  linarith only [hnorm, ht]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_saddle_inverse_half_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_saddle_inverse_half_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_join_inverse_half_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_join_inverse_half_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_branch_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_branch_separation

end FormalResearch.ModularBootstrap.FiveTerm
