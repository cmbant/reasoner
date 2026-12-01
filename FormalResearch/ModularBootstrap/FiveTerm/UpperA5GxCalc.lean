module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A5 step (3.2a): two elementary integrals

`∫_p^q v^{-1/2} dv <= 2 sqrt q` (for `1 <= p`) and `∫_p^q sqrt v e^{-b v} dv <= 2 b^{-3/2}` (`0 <= p`, `b > 0`), in continuous
global forms (`max` cut-offs) so that they can be used with the change of variables `∫ F(g x) g'(x) dx = ∫ F`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc

/-- `v ↦ v^{-1/2}`, cut off below `1` (continuous on `ℝ`). -/
noncomputable def invSqrtC (v : ℝ) : ℝ := (Real.sqrt (max v 1))⁻¹

/-- `v ↦ sqrt v e^{-b v}`, cut off below `0` (continuous on `ℝ`). -/
noncomputable def sqrtExpC (b v : ℝ) : ℝ := Real.sqrt (max v 0) * Real.exp (-(b * v))

theorem invSqrtC_continuous : Continuous invSqrtC := by
  unfold invSqrtC
  refine (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ fun v => ?_
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))).ne'

theorem sqrtExpC_continuous (b : ℝ) : Continuous (sqrtExpC b) := by
  unfold sqrtExpC
  fun_prop

theorem invSqrtC_nonneg (v : ℝ) : 0 ≤ invSqrtC v := by unfold invSqrtC; positivity

theorem sqrtExpC_nonneg (b v : ℝ) : 0 ≤ sqrtExpC b v := by unfold sqrtExpC; positivity

theorem int_invSqrtC_le {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∫ v in p..q, invSqrtC v ≤ 2 * Real.sqrt q := by
  have hd : ∀ v ∈ uIcc p q, HasDerivAt (fun v => 2 * Real.sqrt v) (invSqrtC v) v := by
    intro v hv
    rw [uIcc_of_le hpq] at hv
    have hv0 : 0 < v := by linarith only [hv.1, hp]
    have := (Real.hasDerivAt_sqrt hv0.ne').const_mul 2
    refine this.congr_deriv ?_
    unfold invSqrtC
    rw [max_eq_left (by linarith only [hv.1, hp])]
    have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (invSqrtC_continuous.intervalIntegrable _ _)]
  have : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  linarith only [this]

theorem sqrtExpC_le {b : ℝ} (hb : 0 < b) {v : ℝ} (hv : 0 ≤ v) :
    sqrtExpC b v ≤ (Real.sqrt b)⁻¹ * Real.exp (-(b / 2 * v)) := by
  unfold sqrtExpC
  rw [max_eq_left hv]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  -- (sqrt v e^{-b v/2})^2 = v e^{-b v} <= 1/b
  have h1 : Real.sqrt v * Real.exp (-(b * v)) = (Real.sqrt v * Real.exp (-(b / 2 * v))) * Real.exp (-(b / 2 * v)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  set y := Real.sqrt v * Real.exp (-(b / 2 * v)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have he : Real.exp (-(b / 2 * v)) ^ 2 = Real.exp (-(b * v)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hbv : b * v * Real.exp (-(b * v)) ≤ 1 := by
    have h := Real.add_one_le_exp (b * v)
    have h2 : Real.exp (b * v) * Real.exp (-(b * v)) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-(b * v))
    nlinarith only [h, h2, h3]
  have hsq : (y * Real.sqrt b) ^ 2 ≤ 1 := by
    have : (y * Real.sqrt b) ^ 2 = b * v * Real.exp (-(b * v)) := by
      rw [mul_pow, hy, mul_pow, hv2, he, hb2]; ring
    rw [this]; exact hbv
  have hle : y * Real.sqrt b ≤ 1 := by
    by_contra h
    have h := not_le.mp h
    nlinarith only [h, hsq]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  calc y = y * Real.sqrt b * (Real.sqrt b)⁻¹ := by field_simp
    _ ≤ 1 * (Real.sqrt b)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (Real.sqrt b)⁻¹ := one_mul _

theorem int_sqrtExpC_le {b : ℝ} (hb : 0 < b) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ v in p..q, sqrtExpC b v ≤ 2 / (b * Real.sqrt b) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hd : ∀ v ∈ uIcc p q, HasDerivAt (fun v => -(2 / b) * Real.exp (-(b / 2 * v)))
      (Real.exp (-(b / 2 * v))) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => -(b / 2 * v)) (-(b / 2)) v := ((hasDerivAt_id v).const_mul (b / 2)).neg.congr_deriv (by simp)
    have := (h1.exp).const_mul (-(2 / b))
    refine this.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun v : ℝ => Real.exp (-(b / 2 * v))) volume p q :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-(b / 2 * v))).intervalIntegrable _ _
  have h2 : ∫ v in p..q, (Real.sqrt b)⁻¹ * Real.exp (-(b / 2 * v)) ≤ 2 / (b * Real.sqrt b) := by
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd hint]
    have h3 : 0 < Real.exp (-(b / 2 * q)) := Real.exp_pos _
    have h4 : 0 ≤ Real.exp (-(b / 2 * p)) := (Real.exp_pos _).le
    have h5 : Real.exp (-(b / 2 * q)) ≤ Real.exp (-(b / 2 * p)) := by
      apply Real.exp_le_exp.mpr; nlinarith only [hpq, hb]
    have h6 : Real.exp (-(b / 2 * p)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith only [hp, hb]
    have : -(2 / b) * Real.exp (-(b / 2 * q)) - -(2 / b) * Real.exp (-(b / 2 * p)) ≤ 2 / b := by
      have h7 : 0 < 2 / b := by positivity
      nlinarith only [h3, h4, h6, h7]
    calc (Real.sqrt b)⁻¹ * (-(2 / b) * Real.exp (-(b / 2 * q)) - -(2 / b) * Real.exp (-(b / 2 * p)))
        ≤ (Real.sqrt b)⁻¹ * (2 / b) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 / (b * Real.sqrt b) := by field_simp
  refine (intervalIntegral.integral_mono_on hpq ((sqrtExpC_continuous b).intervalIntegrable _ _)
    (hint.const_mul _) (fun v hv => sqrtExpC_le hb (hp.trans hv.1))).trans h2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc.int_invSqrtC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_invSqrtC_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc.int_sqrtExpC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_sqrtExpC_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxCalc
