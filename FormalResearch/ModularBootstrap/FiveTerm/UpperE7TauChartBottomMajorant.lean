module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# An integrable lower-edge majorant for the logarithmic contour

The logarithm can grow at the evaluation point while the phase derivative can grow at
the unshifted tip. Bounding the logarithm by a quarter-power puts the product under
a sum of integrable three-quarter powers, even when the two points coincide.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- A translate of an absolute real power is interval integrable when its power is
strictly above `-1`. This includes the two lower-edge singularities in `ctu:tip-kernel` (1). -/
theorem intervalIntegrable_abs_sub_rpow {p : ℝ} (hp : -1 < p) (u a b : ℝ) :
    IntervalIntegrable (fun x => |x - u| ^ p) volume a b := by
  have h₀ : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ p) volume a b := by
    intro a b
    refine intervalIntegrable_of_even (fun x => by rw [abs_neg]) (fun t ht => ?_)
    refine (intervalIntegrable_rpow' hp).congr (fun x hx => ?_)
    rw [uIoc_of_le ht.le] at hx
    rw [abs_of_nonneg hx.1.le]
  simpa only [sub_add_cancel] using (h₀ (a - u) (b - u)).comp_sub_right u

private lemma product_le_sum_cubes {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (1 + A ^ 2) * (1 + B) ≤ 4 * (1 + A ^ 3 + B ^ 3) := by
  let M := max 1 (max A B)
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hMA : A ≤ M := (le_max_left A B).trans (le_max_right _ _)
  have hMB : B ≤ M := (le_max_right A B).trans (le_max_right _ _)
  have hM : 0 ≤ M := zero_le_one.trans hM₁
  have hsq : 1 + A ^ 2 ≤ 2 * M ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hA hMA 2, one_le_pow₀ hM₁ (n := 2)]
  have hl : 1 + B ≤ 2 * M := by linarith only [hM₁, hMB]
  have hcu : M ^ 3 ≤ 1 + A ^ 3 + B ^ 3 := by
    change (max 1 (max A B)) ^ 3 ≤ _
    rcases max_choice (1 : ℝ) (max A B) with h | h
    · rw [h]
      nlinarith only [pow_nonneg hA 3, pow_nonneg hB 3]
    · rw [h]
      rcases max_choice A B with h' | h'
      · rw [h']
        nlinarith only [pow_nonneg hB 3]
      · rw [h']
        nlinarith only [pow_nonneg hA 3]
  calc
    (1 + A ^ 2) * (1 + B) ≤ (2 * M ^ 2) * (2 * M) :=
      mul_le_mul hsq hl (by positivity) (by positivity)
    _ = 4 * M ^ 3 := by ring
    _ ≤ 4 * (1 + A ^ 3 + B ^ 3) := mul_le_mul_of_nonneg_left hcu (by norm_num)

private lemma norm_log_le_bottom {z : ℂ} {d R : ℝ} (hd : 0 < d)
    (hl : d / 2 ≤ ‖z‖) (hu : ‖z‖ ≤ R) :
    ‖Complex.log z‖ ≤ (π + R + 8) * (1 + d ^ (-(1 / 4) : ℝ)) := by
  have hz : 0 < ‖z‖ := (half_pos hd).trans_le hl
  have hR : 0 ≤ R := (norm_nonneg z).trans hu
  have hp : ‖z‖ ^ (-(1 / 4) : ℝ) ≤ 2 * d ^ (-(1 / 4) : ℝ) := by
    calc
      ‖z‖ ^ (-(1 / 4) : ℝ) ≤ (d / 2) ^ (-(1 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hd) hl (by norm_num)
      _ = d ^ (-(1 / 4) : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hd.le (by norm_num), div_eq_mul_inv,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      _ ≤ 2 * d ^ (-(1 / 4) : ℝ) := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hd.le _)
  have hB : 0 ≤ d ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hd.le _
  have habs : |Real.log ‖z‖| ≤ R + 8 * d ^ (-(1 / 4) : ℝ) := by
    apply abs_le.mpr
    have h₁ := Real.neg_rpow_div_le_log (norm_nonneg z) (by norm_num : (0 : ℝ) < 1 / 4)
    have h₂ := Real.log_le_sub_one_of_pos hz
    exact ⟨by linarith only [h₁, hp, hR], by linarith only [h₂, hu, hB]⟩
  have harg : |z.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  calc
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + |z.arg| := by
      simpa only [Complex.log, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using norm_add_le (Real.log ‖z‖ : ℂ) ((z.arg : ℂ) * Complex.I)
    _ ≤ (R + 8 * d ^ (-(1 / 4) : ℝ)) + π := add_le_add habs harg
    _ ≤ (π + R + 8) * (1 + d ^ (-(1 / 4) : ℝ)) := by
      nlinarith only [mul_nonneg (add_nonneg Real.pi_pos.le hR) hB]

/-- Lower-edge majorant for the differentiated phase times the chart logarithm
in the rectangle for `ctu:tip-kernel` (1). -/
noncomputable def chartBottomMajorant (C R u x : ℝ) : ℝ :=
  C * (π + R + 8) * 4 * (1 + |x| ^ (-(3 / 4) : ℝ) + |x - u| ^ (-(3 / 4) : ℝ))

/-- `ctu:tip-kernel` (1), lower edge. A square-root bound on the phase derivative,
a positive distance from the evaluation point, and an upper bound on the logarithm's
argument give the integrable majorant. No separation between the two real tips is needed. -/
theorem norm_mul_log_le_chartBottomMajorant {C R u x : ℝ} {S z : ℂ}
    (hC : 0 ≤ C) (hxu : x ≠ u) (hl : |x - u| / 2 ≤ ‖z‖) (hu : ‖z‖ ≤ R)
    (hS : ‖S‖ ≤ C * (1 + |x| ^ (-(1 / 2) : ℝ))) :
    ‖S * Complex.log z‖ ≤ chartBottomMajorant C R u x := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hu
  have hd : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr hxu)
  let A := |x| ^ (-(1 / 4) : ℝ)
  let B := |x - u| ^ (-(1 / 4) : ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ B := Real.rpow_nonneg (abs_nonneg _) _
  have hA2 : A ^ 2 = |x| ^ (-(1 / 2) : ℝ) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast (abs_nonneg x)]
    norm_num
  have hA3 : A ^ 3 = |x| ^ (-(3 / 4) : ℝ) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast (abs_nonneg x)]
    norm_num
  have hB3 : B ^ 3 = |x - u| ^ (-(3 / 4) : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_mul_natCast (abs_nonneg (x - u))]
    norm_num
  have hlog := norm_log_le_bottom hd hl hu
  rw [norm_mul]
  calc
    ‖S‖ * ‖Complex.log z‖ ≤ (C * (1 + A ^ 2)) * ((π + R + 8) * (1 + B)) :=
      mul_le_mul (by simpa only [hA2] using hS) hlog (norm_nonneg _) (by positivity)
    _ = (C * (π + R + 8)) * ((1 + A ^ 2) * (1 + B)) := by ring
    _ ≤ (C * (π + R + 8)) * (4 * (1 + A ^ 3 + B ^ 3)) :=
      mul_le_mul_of_nonneg_left (product_le_sum_cubes hA hB) (by positivity)
    _ = chartBottomMajorant C R u x := by rw [hA3, hB3, chartBottomMajorant]; ring

/-- `ctu:tip-kernel` (1), lower edge. The power majorant is integrable over any
finite interval, including when the evaluation point is the unshifted tip. -/
theorem intervalIntegrable_chartBottomMajorant (C R u a b : ℝ) :
    IntervalIntegrable (chartBottomMajorant C R u) volume a b := by
  have h₁ : IntervalIntegrable (fun x : ℝ => |x| ^ (-(3 / 4) : ℝ)) volume a b := by
    simpa only [sub_zero] using intervalIntegrable_abs_sub_rpow
      (p := -(3 / 4 : ℝ)) (by norm_num) 0 a b
  have h₂ := intervalIntegrable_abs_sub_rpow (p := -(3 / 4 : ℝ)) (by norm_num) u a b
  exact ((intervalIntegrable_const.add h₁).add h₂).const_mul _

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.intervalIntegrable_abs_sub_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervalIntegrable_abs_sub_rpow

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.norm_mul_log_le_chartBottomMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_mul_log_le_chartBottomMajorant

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.intervalIntegrable_chartBottomMajorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervalIntegrable_chartBottomMajorant

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
