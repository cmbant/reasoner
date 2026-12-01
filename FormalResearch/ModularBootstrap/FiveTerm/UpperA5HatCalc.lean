module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc

/-! # A5 step (3.2b): elementary integrals over the chart window

Integrals over `[-1, q]` and `[a, -1]` of the cut-off functions used by the dominators of the `E4` remainder `Ẽ`:
`invSqrtC`, `sqrtExpC b`, `expC b w = exp(-b max(w,0))` and the lobe profile `exp(-|w|/C)`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc

/-- `w ↦ exp(-b max(w,0))`. -/
noncomputable def expC (b w : ℝ) : ℝ := Real.exp (-(b * max w 0))

/-- `w ↦ exp(-|w|/C)`. -/
noncomputable def lobeC (C w : ℝ) : ℝ := Real.exp (-(|w| / C))

theorem expC_continuous (b : ℝ) : Continuous (expC b) := by unfold expC; fun_prop

theorem lobeC_continuous (C : ℝ) : Continuous (lobeC C) := by unfold lobeC; fun_prop

theorem expC_nonneg (b w : ℝ) : 0 ≤ expC b w := (Real.exp_pos _).le

theorem lobeC_nonneg (C w : ℝ) : 0 ≤ lobeC C w := (Real.exp_pos _).le

theorem expC_le_one {b : ℝ} (hb : 0 ≤ b) (w : ℝ) : expC b w ≤ 1 := by
  unfold expC; rw [Real.exp_le_one_iff]; have := le_max_right w 0; nlinarith only [this, hb]

theorem lobeC_le_one {C : ℝ} (hC : 0 < C) (w : ℝ) : lobeC C w ≤ 1 := by
  unfold lobeC; rw [Real.exp_le_one_iff]; have := abs_nonneg w; have := div_nonneg this hC.le; linarith only [this]

theorem invSqrtC_le_one (w : ℝ) : invSqrtC w ≤ 1 := by
  unfold invSqrtC
  have h1 : 1 ≤ Real.sqrt (max w 1) := Real.one_le_sqrt.mpr (le_max_right _ _)
  exact inv_le_one_of_one_le₀ h1

theorem int_invSqrtC_neg1 {q : ℝ} (hq : 1 ≤ q) : ∫ w in (-1)..q, invSqrtC w ≤ 2 + 2 * Real.sqrt q := by
  have hc := invSqrtC_continuous
  rw [← integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ w in (-1 : ℝ)..1, invSqrtC w ≤ ∫ w in (-1 : ℝ)..1, (1 : ℝ) :=
    integral_mono_on (by norm_num) (hc.intervalIntegrable _ _) (by simp) fun w _ => invSqrtC_le_one w
  have h2 := int_invSqrtC_le (le_refl (1 : ℝ)) hq
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  norm_num at h1
  linarith only [h1, h2]

theorem int_expC_neg1 {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) : ∫ w in (-1)..q, expC b w ≤ 1 + 1 / b := by
  have hc := expC_continuous b
  rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ w in (-1 : ℝ)..0, expC b w ≤ ∫ w in (-1 : ℝ)..0, (1 : ℝ) :=
    integral_mono_on (by norm_num) (hc.intervalIntegrable _ _) (by simp) fun w _ => expC_le_one hb.le w
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  norm_num at h1
  have h2 : ∫ w in (0 : ℝ)..q, expC b w = ∫ w in (0 : ℝ)..q, Real.exp (-(b * w)) := by
    refine integral_congr fun w hw => ?_
    rw [uIcc_of_le hq] at hw
    simp only [expC, max_eq_left hw.1]
  have hd : ∀ w ∈ uIcc (0 : ℝ) q, HasDerivAt (fun w : ℝ => -(1 / b) * Real.exp (-(b * w))) (Real.exp (-(b * w))) w := by
    intro w _
    have h1 : HasDerivAt (fun w : ℝ => -(b * w)) (-b) w := ((hasDerivAt_id w).const_mul b).neg.congr_deriv (by simp)
    refine (h1.exp.const_mul (-(1 / b))).congr_deriv ?_
    field_simp
  have h3 : ∫ w in (0 : ℝ)..q, Real.exp (-(b * w)) = -(1 / b) * Real.exp (-(b * q)) - -(1 / b) * Real.exp (-(b * 0)) :=
    integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun w : ℝ => Real.exp (-(b * w))).intervalIntegrable _ _)
  rw [h2, h3]
  have h4 : 0 ≤ (1 / b) * Real.exp (-(b * q)) := by positivity
  simp only [mul_zero, neg_zero, Real.exp_zero] at *
  nlinarith only [h1, h4]

theorem int_sqrtExpC_neg1 {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    ∫ w in (-1)..q, sqrtExpC b w ≤ 2 / (b * Real.sqrt b) := by
  have hc := sqrtExpC_continuous b
  rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ w in (-1 : ℝ)..0, sqrtExpC b w = 0 := by
    have : ∫ w in (-1 : ℝ)..0, sqrtExpC b w = ∫ w in (-1 : ℝ)..0, (0 : ℝ) := by
      refine integral_congr fun w hw => ?_
      rw [uIcc_of_le (by norm_num)] at hw
      simp only [sqrtExpC, max_eq_right hw.2, Real.sqrt_zero, zero_mul]
    rw [this]; simp
  have h2 := int_sqrtExpC_le hb (le_refl (0 : ℝ)) hq
  linarith only [h1, h2]

theorem int_lobe_left {C a : ℝ} (hC : 0 < C) (ha : a ≤ -1) : ∫ w in a..(-1), lobeC C w ≤ C := by
  have h1 : ∫ w in a..(-1), lobeC C w = ∫ w in a..(-1), Real.exp (w / C) := by
    refine integral_congr fun w hw => ?_
    rw [uIcc_of_le ha] at hw
    simp only [lobeC, abs_of_nonpos (by linarith only [hw.2] : w ≤ 0)]
    congr 1; ring
  have hd : ∀ w ∈ uIcc a (-1), HasDerivAt (fun w : ℝ => C * Real.exp (w / C)) (Real.exp (w / C)) w := by
    intro w _
    have h1 : HasDerivAt (fun w : ℝ => w / C) (1 / C) w := (hasDerivAt_id w).div_const C
    refine (h1.exp.const_mul C).congr_deriv ?_
    field_simp
  rw [h1, integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun w : ℝ => Real.exp (w / C)).intervalIntegrable _ _)]
  have : 0 ≤ C * Real.exp (a / C) := by positivity
  have h2 : Real.exp (-1 / C) ≤ 1 := by rw [Real.exp_le_one_iff]; have := div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hC; exact this.le
  nlinarith only [this, h2, hC]

theorem int_lobe_right {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q) : ∫ w in (-1)..q, lobeC C w ≤ 1 + C := by
  have hc := lobeC_continuous C
  rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ w in (-1 : ℝ)..0, lobeC C w ≤ ∫ w in (-1 : ℝ)..0, (1 : ℝ) :=
    integral_mono_on (by norm_num) (hc.intervalIntegrable _ _) (by simp) fun w _ => lobeC_le_one hC w
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  norm_num at h1
  have h2 : ∫ w in (0 : ℝ)..q, lobeC C w = ∫ w in (0 : ℝ)..q, Real.exp (-(w / C)) := by
    refine integral_congr fun w hw => ?_
    rw [uIcc_of_le hq] at hw
    simp only [lobeC, abs_of_nonneg hw.1]
  have hd : ∀ w ∈ uIcc (0 : ℝ) q, HasDerivAt (fun w : ℝ => -C * Real.exp (-(w / C))) (Real.exp (-(w / C))) w := by
    intro w _
    have h1 : HasDerivAt (fun w : ℝ => -(w / C)) (-(1 / C)) w := ((hasDerivAt_id w).div_const C).neg
    refine (h1.exp.const_mul (-C)).congr_deriv ?_
    field_simp
  have h3 : ∫ w in (0 : ℝ)..q, Real.exp (-(w / C)) = -C * Real.exp (-(q / C)) - -C * Real.exp (-(0 / C)) :=
    integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun w : ℝ => Real.exp (-(w / C))).intervalIntegrable _ _)
  rw [h2, h3]
  have h4 : 0 ≤ C * Real.exp (-(q / C)) := by positivity
  simp only [zero_div, neg_zero, Real.exp_zero] at *
  nlinarith only [h1, h4]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc.int_invSqrtC_neg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_invSqrtC_neg1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc.int_expC_neg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_expC_neg1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc.int_sqrtExpC_neg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_sqrtExpC_neg1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc.int_lobe_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_lobe_left

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc.int_lobe_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_lobe_right

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc
