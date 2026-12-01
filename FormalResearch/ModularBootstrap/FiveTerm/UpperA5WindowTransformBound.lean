module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-! Pointwise-to-integrated bounds for the CFU transform remainder. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowTransformBound

private theorem window_linear_exp_integral {q a b : ℝ} (hq : q ≠ 0) :
    (∫ v in a..b, Real.exp (q * v)) = (Real.exp (q * b) - Real.exp (q * a)) / q := by
  have hd (v : ℝ) : HasDerivAt (fun x => Real.exp (q * x) / q) (Real.exp (q * v)) v := by
    refine (((hasDerivAt_id v).const_mul q).exp.div_const q).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  exact (sub_div _ _ _).symm

/-- A square-root factor in an exponentially damped remainder can be
absorbed by spending half the exponent. -/
theorem window_damped_sqrt_bound {β v : ℝ} (hβ : 0 < β) (hv : 0 ≤ v) :
    √(1 + v) * Real.exp (-(β * v)) ≤
      (1 + (√β)⁻¹) * Real.exp (-(β * v) / 2) := by
  have h0 : 0 ≤ β * v := mul_nonneg hβ.le hv
  have hx := Real.add_one_le_exp (β * v)
  have hs : √(β * v) ≤ Real.exp (β * v / 2) := by
    calc
      √(β * v) ≤ √(Real.exp (β * v)) :=
        Real.sqrt_le_sqrt (show β * v ≤ Real.exp (β * v) by linarith only [hx])
      _ = Real.exp (β * v / 2) := by
        rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le,
          Real.sq_sqrt (Real.exp_pos _).le, pow_two, ← Real.exp_add]
        congr 1
        ring
  have hb : 0 < √β := Real.sqrt_pos.mpr hβ
  have hs' : √v ≤ (√β)⁻¹ * Real.exp (β * v / 2) := by
    rw [Real.sqrt_mul hβ.le] at hs
    rw [inv_mul_eq_div, le_div_iff₀ hb]
    linarith only [hs, mul_comm (√v) (√β)]
  have hg : (1 : ℝ) ≤ Real.exp (β * v / 2) := Real.one_le_exp (by positivity)
  have hsqrt : √(1 + v) ≤ 1 + √v := by
    have hsq := Real.sq_sqrt hv
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hsq, Real.sqrt_nonneg v]⟩
  calc
    _ ≤ (1 + √v) * Real.exp (-(β * v)) := mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
    _ ≤ ((1 + (√β)⁻¹) * Real.exp (β * v / 2)) * Real.exp (-(β * v)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [add_mul, one_mul]
      exact add_le_add hg hs'
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Integral of the two remainder envelopes from E4 after factoring out
the normalized Cardy density. The damping in this estimate is a lower
bound on the variable damping in E4. -/
theorem window_transform_remainder_raw {a S A B M D E β q : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ -1) (hS : 0 ≤ S) (hβ : 0 < β) (hq : 0 < q)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hi : IntervalIntegrable f volume a S)
    (hl : ∀ v ∈ Ioc a (-1), |f v| ≤ A * Real.exp (q * v) + B)
    (hm : ∀ v ∈ Ioc (-1 : ℝ) 0, |f v| ≤ M + D + E)
    (hr : ∀ v ∈ Ioc 0 S, |f v| ≤ M * (1 + v) ^ (-(1 / 2) : ℝ) + D + E * √(1 + v) * Real.exp (-(β * v))) :
    |∫ v in a..S, f v| ≤ A / q + B * (-1 - a) +
      M * (1 + 2 * √(1 + S)) + D * (S + 1) + E * (1 + (1 + (√β)⁻¹) * (2 / β)) := by
  have hcut {a' b' : ℝ} (hle : a' ≤ b') (h1 : a ≤ a') (h2 : b' ≤ S) :
      IntervalIntegrable f volume a' b' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [ha, hS])).mp hi).mono_set
      (Ioc_subset_Ioc h1 h2)
  have hlInt : |∫ v in a..(-1 : ℝ), f v| ≤ A / q + B * (-1 - a) := by
    have hex : IntervalIntegrable (fun v => Real.exp (q * v)) volume a (-1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have h := intervalIntegral.norm_integral_le_of_norm_le ha
      (f := f) (g := fun v => A * Real.exp (q * v) + B)
      (Filter.Eventually.of_forall fun v hv => by rw [Real.norm_eq_abs]; exact hl v hv)
      ((hex.const_mul A).add intervalIntegrable_const)
    rw [Real.norm_eq_abs, intervalIntegral.integral_add (hex.const_mul A) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, window_linear_exp_integral hq.ne', intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (-1 - a)] at h
    have hle : Real.exp (q * (-1)) - Real.exp (q * a) ≤ 1 :=
      (sub_le_self _ (Real.exp_pos _).le).trans
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq.le (by norm_num)))
    exact h.trans (add_le_add ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hle hq.le) hA).trans_eq (by ring)) le_rfl)
  have hmInt : |∫ v in (-1 : ℝ)..0, f v| ≤ M + D + E := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 0)
      (C := M + D + E) (fun v hv => by
        rw [Real.norm_eq_abs, uIoc_of_le (by norm_num)] at *
        exact hm v hv)
    rw [Real.norm_eq_abs] at h
    exact h.trans_eq (by norm_num)
  let g (v : ℝ) := M * (1 + v) ^ (-(1 / 2) : ℝ) + D +
    (E * (1 + (√β)⁻¹)) * Real.exp (-(β * v) / 2)
  have hpow : ContinuousOn (fun v : ℝ => (1 + v) ^ (-(1 / 2) : ℝ)) (Icc 0 S) := by
    intro v hv
    have hv1 : 0 < 1 + v := by linarith only [hv.1]
    exact ((Real.continuousAt_rpow_const (1 + v) _ (Or.inl hv1.ne')).comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hpowI : IntervalIntegrable (fun v : ℝ => (1 + v) ^ (-(1 / 2) : ℝ)) volume 0 S :=
    hpow.intervalIntegrable_of_Icc hS
  have hExp : IntervalIntegrable (fun v : ℝ => Real.exp (-(β * v) / 2)) volume 0 S := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hInt : IntervalIntegrable g volume 0 S :=
    ((hpowI.const_mul M).add intervalIntegrable_const).add (hExp.const_mul _)
  have hrInt : |∫ v in (0 : ℝ)..S, f v| ≤
      M * (2 * √(1 + S)) + D * S + E * (1 + (√β)⁻¹) * (2 / β) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hS (f := f) (g := g)
      (Filter.Eventually.of_forall fun v hv => by
        rw [Real.norm_eq_abs]
        refine (hr v hv).trans ?_
        have hs := mul_le_mul_of_nonneg_left (window_damped_sqrt_bound hβ hv.1.le) hE
        dsimp only [g]
        rw [mul_assoc E, mul_assoc E (1 + (√β)⁻¹)]
        exact add_le_add le_rfl hs) hInt
    rw [Real.norm_eq_abs] at h
    have hps : (∫ v in (0 : ℝ)..S, (1 + v) ^ (-(1 / 2) : ℝ)) ≤ 2 * √(1 + S) := by
      have hd (v : ℝ) (hv : v ∈ uIcc 0 S) :
          HasDerivAt (fun x => 2 * √(1 + x)) ((1 + v) ^ (-(1 / 2) : ℝ)) v := by
        rw [uIcc_of_le hS] at hv
        have hp : 0 < 1 + v := by linarith only [hv.1]
        refine (((hasDerivAt_id v).const_add 1).sqrt hp.ne').const_mul 2 |>.congr_deriv ?_
        simp only [id_eq]
        rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
        field_simp [show √(1 + v) ≠ 0 from (Real.sqrt_pos.mpr hp).ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hpowI]
      exact sub_le_self _ (by positivity)
    have hExp' : (∫ v in (0 : ℝ)..S, Real.exp (-(β * v) / 2)) ≤ 2 / β := by
      simp_rw [show ∀ v : ℝ, -(β * v) / 2 = (-β / 2) * v by intro; ring]
      rw [window_linear_exp_integral (by linarith only [hβ]), mul_zero, Real.exp_zero]
      rw [div_le_iff_of_neg (by linarith only [hβ])]
      have hmul : 2 / β * (-β / 2) = -1 := by field_simp
      linarith only [hmul, (Real.exp_pos ((-β / 2) * S)).le]
    dsimp only [g] at h
    rw [intervalIntegral.integral_add ((hpowI.const_mul M).add intervalIntegrable_const) (hExp.const_mul _),
      intervalIntegral.integral_add (hpowI.const_mul M) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm S D] at h
    exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hps hM) le_rfl)
      (mul_le_mul_of_nonneg_left hExp' (by positivity)))
  have hlI := hcut ha le_rfl (by linarith only [hS])
  have hmI := hcut (a' := -1) (b' := 0) (by norm_num) ha hS
  have hrI := hcut hS (by linarith only [ha]) le_rfl
  rw [← integral_add_adjacent_intervals (hlI.trans hmI) hrI, ← integral_add_adjacent_intervals hlI hmI]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hlInt hmInt)) hrInt).trans_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowTransformBound.window_damped_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_damped_sqrt_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowTransformBound.window_transform_remainder_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_transform_remainder_raw

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowTransformBound
