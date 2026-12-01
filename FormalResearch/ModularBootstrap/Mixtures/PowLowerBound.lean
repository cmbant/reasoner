module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary power lower bounds for the every-`k` single-`θ` node bounds (`wone:slack`)

* `log_one_add_ge_sub_two_sq`: `y - 2y² ≤ log (1 + y)` for `y ≥ -1/2`.
* `pow_one_add_ge_exp`: `exp (n (y - 2y²)) ≤ (1 + y)ⁿ` for `y ≥ -1/2`, `n : ℕ`.
* `clark_pow_quarter_le`: for `R ≥ 48`, `-4.84 ≤ z ≤ 0` and `k` with `k ≤ R / 5`,
  `0.2575 ≤ (1 + z / R)^(k + 1)` (`0.2575 ≤ e^{-13/10}`).  This replaces the Bernoulli bound, which fails for `|z|`
  up to `4.84`.
-/

@[expose] public section

open Real

namespace FormalResearch.ModularBootstrap.Mixtures

/-- `y - 2 y² ≤ log (1 + y)` for `y ≥ -1/2`. -/
lemma log_one_add_ge_sub_two_sq {y : ℝ} (hy : -1 / 2 ≤ y) : y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
  have h1 : 0 < 1 + y := by linarith
  have hlog : 1 - (1 + y)⁻¹ ≤ Real.log (1 + y) := Real.one_sub_inv_le_log_of_pos h1
  have hid : 1 - (1 + y)⁻¹ - (y - 2 * y ^ 2) = y ^ 2 * (1 + 2 * y) / (1 + y) := by
    field_simp
    ring
  have hnn : 0 ≤ y ^ 2 * (1 + 2 * y) / (1 + y) :=
    div_nonneg (mul_nonneg (sq_nonneg y) (by linarith)) h1.le
  linarith

/-- `(1 + y)ⁿ ≥ exp (n (y - 2 y²))` for `y ≥ -1/2`. -/
lemma pow_one_add_ge_exp {y : ℝ} (hy : -1 / 2 ≤ y) (n : ℕ) :
    Real.exp ((n : ℝ) * (y - 2 * y ^ 2)) ≤ (1 + y) ^ n := by
  have h1 : 0 < 1 + y := by linarith
  have hpow : (1 + y) ^ n = Real.exp ((n : ℝ) * Real.log (1 + y)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos h1 n)]
  rw [hpow]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (log_one_add_ge_sub_two_sq hy) (Nat.cast_nonneg n)

/-- For `R ≥ 48`, `-4.84 ≤ z ≤ 0` and `k ≤ R/5`: `0.2575 ≤ (1 + z/R)^(k+1)`. -/
lemma clark_pow_quarter_le {R z : ℝ} (hR : 48 ≤ R) (hz0 : z ≤ 0) (hz1 : -4.84 ≤ z)
    {k : ℕ} (hk : (k : ℝ) ≤ R / 5) : (0.2575 : ℝ) ≤ (1 + z / R) ^ (k + 1) := by
  have hRpos : 0 < R := by linarith
  set y : ℝ := z / R with hy_def
  have hy0 : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz0 hRpos.le
  have hy_lo : -4.84 / R ≤ y := div_le_div_of_nonneg_right hz1 hRpos.le
  have hR4 : (4.84 : ℝ) / R ≤ 4.84 / 48 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR
  have hy_half : -1 / 2 ≤ y := by
    have : (4.84 : ℝ) / 48 ≤ 1 / 2 := by norm_num
    have hneg : -4.84 / R = -(4.84 / R) := by ring
    linarith
  -- M := R/5 + 1 bounds the exponent factor; `y - 2y²` is nonpositive
  set M : ℝ := R / 5 + 1 with hM
  have hn : ((k + 1 : ℕ) : ℝ) ≤ M := by push_cast; linarith
  have hfac : y - 2 * y ^ 2 ≤ 0 := by nlinarith
  have hy_big : -(4.84 / 48 : ℝ) ≤ y := by
    have h2 : -(4.84 / 48 : ℝ) ≤ -4.84 / R := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR)
    linarith
  have hexp_lb : -13 / 10 ≤ M * (y - 2 * y ^ 2) := by
    have hRy : R * y = z := by rw [hy_def]; field_simp
    have hMy : M * y = z / 5 + y := by
      rw [hM]; linear_combination (1 / 5 : ℝ) * hRy
    have hz_lo : -(4.84 / 5 : ℝ) ≤ z / 5 := by linarith
    have hMy_lo : -1.0689 ≤ M * y := by
      rw [hMy]; norm_num at hz_lo ⊢; linarith
    have hMy_nn : M * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by rw [hM]; positivity) hy0
    have hsq : (M * y) * y ≤ 1.0689 * (4.84 / 48) := by
      have hA : -(M * y) ≤ 1.0689 := by linarith
      have hB : -y ≤ 4.84 / 48 := by linarith
      have := mul_le_mul hA hB (by linarith) (by norm_num)
      have e : (-(M * y)) * (-y) = (M * y) * y := by ring
      linarith
    have hfin : M * (y - 2 * y ^ 2) = M * y - 2 * ((M * y) * y) := by ring
    rw [hfin]
    norm_num at hsq ⊢
    linarith
  have hn_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmono : M * (y - 2 * y ^ 2) ≤ ((k + 1 : ℕ) : ℝ) * (y - 2 * y ^ 2) :=
    mul_le_mul_of_nonpos_right hn hfac
  have hA : (-13 / 10 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (y - 2 * y ^ 2) := by linarith
  have hlow : Real.exp (-13 / 10) ≤ (1 + y) ^ (k + 1) :=
    le_trans (Real.exp_le_exp.mpr hA) (pow_one_add_ge_exp hy_half (k + 1))
  have hconst : (0.2575 : ℝ) ≤ Real.exp (-13 / 10) := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hpos1 : 0 < Real.exp (-1) := Real.exp_pos _
    have hlow1 : 1 / 2.7182818286 ≤ Real.exp (-1) := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [hexp1, Real.exp_pos 1]
    have hm : (0.7 : ℝ) ≤ Real.exp (-3 / 10) := by
      have := Real.add_one_le_exp (-3 / 10 : ℝ); norm_num at this ⊢; linarith
    have : Real.exp (-13 / 10) = Real.exp (-1) * Real.exp (-3 / 10) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    have h7 : (1 / 2.7182818286 : ℝ) * 0.7 ≤ Real.exp (-1) * Real.exp (-3 / 10) :=
      mul_le_mul hlow1 hm (by norm_num) hpos1.le
    norm_num at h7 ⊢
    linarith
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.clark_pow_quarter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.clark_pow_quarter_le

end FormalResearch.ModularBootstrap.Mixtures
