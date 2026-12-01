/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Middle band, coefficient bounds: pure real/complex leaf lemmas (`fct:warp-mid`)

Leaf module for `mid_bleistein_coeff_bounds` (`FctWarpMidCoeff`).

* `mid_log_one_add_sub_le`: `|log(1 + x) - x| ≤ 2 x²` for `|x| ≤ 1/2`.
* `mid_logJ_cancel`: the exact curvature-cancellation algebra.  For `A = M + p`, `B = M' + q`
  (`M, M' > 0`, `|p/M|, |q/M'| ≤ 1/2`) and `J = √(A/M) √(M'/B)` one has
  `|log J - (p/M - q/M')/2| ≤ (p/M)² + (q/M')²`.
* `mid_rho_bounds`: from `ρ = e^s z` with `|s + P| ≤ P/4 + e₁` and `‖z - 1‖ ≤ d`, the real part
  `Re ρ - 1` lies in `[-2P - E, -P/3 + E]` with `E = 3 e₁ + 2 d` (and in `[-1/4, 1/4]`), and
  `|Im ρ| ≤ 1.1 d`.
* `mid_unit_factor_close`: `‖e^{ib} w - 1‖ ≤ |b|(1 + ω) + ω` when `‖w - 1‖ ≤ ω`.

Class: proved.
-/

@[expose] public section

open Real

namespace FormalResearch.SignUncertainty

/-- `|log(1 + x) - x| ≤ 2 x²` for `|x| ≤ 1/2`. -/
lemma mid_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx' := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith only [hx'.1]
  -- two-sided Taylor bounds from `Real.abs_log_sub_add_sum_range_le` is for `-log(1-x)`;
  -- use the elementary bounds `x/(1+x) ≤ log(1+x) ≤ x`.
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith only [this]
  have h2 : x / (1 + x) ≤ Real.log (1 + x) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at this
    have h3 : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp; ring
    rw [h3] at this
    have h4 : -x / (1 + x) = -(x / (1 + x)) := by ring
    linarith only [this, h4]
  have h5 : x - x / (1 + x) = x ^ 2 / (1 + x) := by field_simp; ring
  have h6 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith only [sq_nonneg x, hx'.1]
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, h5, h6]

/-- Exact curvature-cancellation algebra for `J = √(A/M) √(M'/B)`. -/
lemma mid_logJ_cancel {M M' p q : ℝ} (hM : 0 < M) (hM' : 0 < M')
    (hp : |p / M| ≤ 1 / 2) (hq : |q / M'| ≤ 1 / 2) :
    |Real.log (Real.sqrt ((M + p) / M) * Real.sqrt (M' / (M' + q))) - (p / M - q / M') / 2| ≤
      (p / M) ^ 2 + (q / M') ^ 2 := by
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  have ha : (M + p) / M = 1 + p / M := by field_simp
  have hb : M' / (M' + q) = (1 + q / M')⁻¹ := by field_simp
  have hapos : 0 < 1 + p / M := by linarith only [hp'.1]
  have hbpos : 0 < 1 + q / M' := by linarith only [hq'.1]
  rw [ha, hb, Real.log_mul (Real.sqrt_pos.mpr hapos).ne' (Real.sqrt_pos.mpr (inv_pos.mpr hbpos)).ne',
    Real.log_sqrt hapos.le, Real.log_sqrt (inv_pos.mpr hbpos).le, Real.log_inv]
  have e1 := mid_log_one_add_sub_le hp
  have e2 := mid_log_one_add_sub_le hq
  set x := p / M
  set y := q / M'
  have : Real.log (1 + x) / 2 + -Real.log (1 + y) / 2 - (x - y) / 2 =
      ((Real.log (1 + x) - x) - (Real.log (1 + y) - y)) / 2 := by ring
  rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have := abs_sub (Real.log (1 + x) - x) (Real.log (1 + y) - y)
  nlinarith only [this, e1, e2]

/-- From `ρ = e^s z`, `|s + P| ≤ P/4 + e₁`, `‖z - 1‖ ≤ d`: bounds on `Re ρ - 1` and `Im ρ`. -/
lemma mid_rho_bounds {P e₁ d s : ℝ} {z : ℂ} (hP0 : 0 ≤ P) (hP : P ≤ 1 / 16) (he0 : 0 ≤ e₁)
    (he : e₁ ≤ 1 / 16) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 16) (hs : |s + P| ≤ P / 4 + e₁)
    (hz : ‖z - 1‖ ≤ d) :
    let ρ : ℂ := (Real.exp s : ℂ) * z;
    -(2 * P) - (3 * e₁ + 2 * d) ≤ ρ.re - 1 ∧ ρ.re - 1 ≤ -(P / 3) + (3 * e₁ + 2 * d) ∧
    -(1 / 4 : ℝ) ≤ ρ.re - 1 ∧ ρ.re - 1 ≤ 1 / 4 ∧ (|ρ.im| ≤ 1.1 * d) := by
  intro ρ
  have hs' := abs_le.mp hs
  have hzre : |z.re - 1| ≤ d := by
    have := Complex.abs_re_le_norm (z - 1)
    simpa using this.trans hz
  have hzim : |z.im| ≤ d := by
    have := Complex.abs_im_le_norm (z - 1)
    simpa using this.trans hz
  have hzre' := abs_le.mp hzre
  have hρre : ρ.re = Real.exp s * z.re := Complex.re_ofReal_mul _ _
  have hρim : ρ.im = Real.exp s * z.im := Complex.im_ofReal_mul _ _
  have hsup : s ≤ -(3 / 4 * P) + e₁ := by linarith only [hs'.2]
  have hsinf : -(5 / 4 * P) - e₁ ≤ s := by linarith only [hs'.1]
  have hsabs : |s| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hsup, hsinf, hP, hP0, he, he0]
  -- exp bounds
  have hexp_ge : 1 + s ≤ Real.exp s := by linarith only [Real.add_one_le_exp s]
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_le_1 : Real.exp s ≤ 1.1 := by
    have h1 : s ≤ 1 / 16 := by linarith only [hsup, hP0, he]
    have h2 : Real.exp s ≤ Real.exp (1 / 16) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (1 / 16 : ℝ) ≤ 1.1 := by
      have := Real.exp_bound' (x := 1 / 16) (n := 4) (by norm_num) (by norm_num) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact h2.trans h3
  -- upper bound for exp
  have hexp_up : ∀ x : ℝ, |x| ≤ 1 / 2 → Real.exp x ≤ 1 + x + x ^ 2 := by
    intro x hx
    have hb := Real.exp_bound (x := x) (n := 2) (by linarith only [hx] : |x| ≤ 1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
    have hb' : |Real.exp x - (1 + x)| ≤ x ^ 2 := by
      refine hb.trans ?_
      norm_num [Nat.factorial]
      nlinarith only [sq_abs x]
    have := (abs_le.mp hb').2
    linarith only [this]
  set smax : ℝ := -(3 / 4 * P) + e₁ with hsmax
  have hsmax_abs : |smax| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hsmax, hP, hP0, he, he0]
  have hexp_s : Real.exp s ≤ Real.exp smax := Real.exp_le_exp.mpr hsup
  have hexp_smax := hexp_up smax hsmax_abs
  have hsm2 : smax ^ 2 ≤ |smax| / 8 := by
    have h1 : |smax| ≤ 1 / 8 := by
      rw [abs_le]; constructor <;> nlinarith only [hsmax, hP, hP0, he, he0]
    have : smax ^ 2 = |smax| * |smax| := by rw [← sq_abs]; ring
    rw [this]; nlinarith only [h1, abs_nonneg smax]
  have hsmax_abs_le : |smax| ≤ 3 / 4 * P + e₁ := by
    rw [abs_le]; constructor <;> nlinarith only [hsmax, hP0, he0]
  have hup : Real.exp s - 1 ≤ -(P / 3) + 2 * e₁ := by
    have : smax + smax ^ 2 ≤ smax + |smax| / 8 := by linarith only [hsm2]
    nlinarith only [hexp_s, hexp_smax, this, hsmax_abs_le, hsmax, hP0, he0]
  have hg1 : -(5 / 4 * P) - e₁ ≤ Real.exp s - 1 := by linarith only [hexp_ge, hsinf]
  have hρ1 : ρ.re - 1 = (Real.exp s - 1) + Real.exp s * (z.re - 1) := by rw [hρre]; ring
  have hgd : |Real.exp s * (z.re - 1)| ≤ 1.1 * d := by
    rw [abs_mul, abs_of_pos hexp_pos]
    exact mul_le_mul hexp_le_1 hzre (abs_nonneg _) (by norm_num)
  have hgd' := abs_le.mp hgd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ1]; nlinarith only [hg1, hgd'.1, hd0, he0, hP0]
  · rw [hρ1]; nlinarith only [hup, hgd'.2, hd0, he0, hP0]
  · rw [hρ1]; nlinarith only [hg1, hgd'.1, hd, he, hP]
  · rw [hρ1]; nlinarith only [hup, hgd'.2, hd, he, hP, hP0]
  · rw [hρim, abs_mul, abs_of_pos hexp_pos]
    exact mul_le_mul hexp_le_1 hzim (abs_nonneg _) (by norm_num)

/-- `‖e^{ib} w - 1‖ ≤ |b|(1 + ω) + ω` when `‖w - 1‖ ≤ ω`. -/
lemma mid_unit_factor_close {b ω : ℝ} {w : ℂ} (hω : ‖w - 1‖ ≤ ω) :
    ‖Complex.exp ((b : ℂ) * Complex.I) * w - 1‖ ≤ |b| * (1 + ω) + ω := by
  have h1 : ‖Complex.exp ((b : ℂ) * Complex.I) - 1‖ ≤ |b| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := b)
    rwa [mul_comm, Real.norm_eq_abs] at this
  have hw : ‖w‖ ≤ 1 + ω := by
    have := norm_le_insert' w 1
    simp only [norm_one] at this
    linarith only [this, hω]
  have : Complex.exp ((b : ℂ) * Complex.I) * w - 1 =
      (Complex.exp ((b : ℂ) * Complex.I) - 1) * w + (w - 1) := by ring
  rw [this]
  calc ‖(Complex.exp ((b : ℂ) * Complex.I) - 1) * w + (w - 1)‖
      ≤ ‖(Complex.exp ((b : ℂ) * Complex.I) - 1) * w‖ + ‖w - 1‖ := norm_add_le _ _
    _ ≤ |b| * (1 + ω) + ω := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul h1 hw (norm_nonneg _) (abs_nonneg _)) hω

/-- info: 'FormalResearch.SignUncertainty.mid_logJ_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_logJ_cancel

/-- info: 'FormalResearch.SignUncertainty.mid_rho_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_rho_bounds

end FormalResearch.SignUncertainty
