module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Rder
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogReg

/-!
# FIVE-U package E6, step F2b: quadratic decay of the slit-coordinate derivatives

For `ρ = x - ξ_* > 0`: `sinh(πx) - 1 ≥ π√2 ρ + π²ρ²/2` (`sinh_sub_one_quad`), hence
`|σ'(x)| = π cosh³/(sinh² - 1)² ≤ 3/(πρ²)` (`abs_sigX_deriv_le`) and `|∂_x² log R_δ| ≤ 16/ρ²` (`abs_Dlog2_le_sq`),
which sharpens `abs_Dlog2_le` (`8/ρ² + 10/ρ`) for large `ρ`; the quadratic decay is what makes the weight of the hole sum
regular on the whole ray (`1/a²` bound at `a ~ c x²`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign

/-- `cosh t - 1 ≥ t²/2`. -/
lemma cosh_sub_one_ge (t : ℝ) : t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  have e1 : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  have e3 := Real.cosh_sq (t / 2)
  have e4 : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    rw [e1]; nlinarith only [e3]
  rw [e4]
  have h : |t / 2| ≤ |Real.sinh (t / 2)| := by
    rcases le_total 0 (t / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      exact Real.self_le_sinh_iff.mpr h
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
      have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [Real.sinh_neg] at this
      linarith
  have := sq_le_sq.mpr h
  nlinarith only [this]

/-- `sinh(πx) - 1 ≥ π√2 ρ + π²ρ²/2` for `ρ = x - ξ_* ≥ 0`. -/
lemma sinh_sub_one_quad {x : ℝ} (hx : xiStar ≤ x) :
    π * √2 * (x - xiStar) + π ^ 2 * (x - xiStar) ^ 2 / 2 ≤ Real.sinh (π * x) - 1 := by
  have hpi := Real.pi_pos
  have ha : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
  have hc : Real.cosh (π * xiStar) = √2 := cosh_pi_xiStar
  have ht : 0 ≤ π * (x - xiStar) := mul_nonneg hpi.le (sub_nonneg.mpr hx)
  have hsum : π * x = π * xiStar + π * (x - xiStar) := by ring
  have h1 : Real.sinh (π * x) = Real.sinh (π * xiStar) * Real.cosh (π * (x - xiStar)) +
      Real.cosh (π * xiStar) * Real.sinh (π * (x - xiStar)) := by rw [hsum, Real.sinh_add]
  have h2 := cosh_sub_one_ge (π * (x - xiStar))
  have h3 : π * (x - xiStar) ≤ Real.sinh (π * (x - xiStar)) := Real.self_le_sinh_iff.mpr ht
  rw [h1, ha, hc]
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h4 : √2 * (π * (x - xiStar)) ≤ √2 * Real.sinh (π * (x - xiStar)) :=
    mul_le_mul_of_nonneg_left h3 hs2.le
  nlinarith only [h2, h4]

/-- `|σ'(x)| ≤ 3/(πρ²)`. -/
lemma sigX_deriv_le {x : ℝ} (hx : xiStar < x) :
    π * Real.cosh (π * x) ^ 3 / (Real.sinh (π * x) ^ 2 - 1) ^ 2 ≤ 3 / (π * (x - xiStar) ^ 2) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  set r := x - xiStar with hrdef
  have hq := sinh_sub_one_quad hx.le
  set S := Real.sinh (π * x) with hSdef
  set C := Real.cosh (π * x) with hCdef
  have hcs : C ^ 2 = S ^ 2 + 1 := by linarith [Real.cosh_sq (π * x)]
  have hC0 : 0 < C := Real.cosh_pos _
  have hm0 : 0 < π * √2 * r := by positivity
  have hm : 0 < S - 1 := by nlinarith only [hq, hm0, sq_nonneg (π * r)]
  have hCS : C ≤ S + 1 := by nlinarith [sq_nonneg (C - S - 1)]
  have hlin : π * √2 * r ≤ S - 1 := by nlinarith only [hq, sq_nonneg (π * r)]
  have hquad : π ^ 2 * r ^ 2 / 2 ≤ S - 1 := by nlinarith only [hq, hm0]
  have h1 : C ^ 3 / (S ^ 2 - 1) ^ 2 ≤ 1 / (S - 1) + 2 / (S - 1) ^ 2 := by
    have hS2 : 0 < S ^ 2 - 1 := by nlinarith only [hm]
    rw [div_add_div _ _ hm.ne' (pow_pos hm 2).ne', div_le_div_iff₀ (pow_pos hS2 2) (mul_pos hm (pow_pos hm 2))]
    have hC3 : C ^ 3 ≤ (S + 1) ^ 3 := pow_le_pow_left₀ hC0.le hCS 3
    have e1 : S ^ 2 - 1 = (S - 1) * (S + 1) := by ring
    rw [e1]
    have : C ^ 3 * (S - 1) ^ 2 ≤ (S + 1) ^ 3 * (S - 1) ^ 2 := by gcongr
    have hS0 : 0 < S + 1 := by linarith
    nlinarith only [this, hm, hS0, mul_pos hm hm, pow_pos hm 3, pow_pos hS0 2]
  have h2 : 1 / (S - 1) ≤ 2 / (π ^ 2 * r ^ 2) := by
    rw [div_le_div_iff₀ hm (by positivity)]; nlinarith only [hquad]
  have h3 : 2 / (S - 1) ^ 2 ≤ 1 / (π ^ 2 * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : (π * √2 * r) ^ 2 ≤ (S - 1) ^ 2 := pow_le_pow_left₀ hm0.le hlin 2
    have e : (π * √2 * r) ^ 2 = 2 * (π ^ 2 * r ^ 2) := by rw [mul_pow, mul_pow, h22]; ring
    nlinarith only [this, e]
  calc π * C ^ 3 / (S ^ 2 - 1) ^ 2 = π * (C ^ 3 / (S ^ 2 - 1) ^ 2) := by ring
    _ ≤ π * (2 / (π ^ 2 * r ^ 2) + 1 / (π ^ 2 * r ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hpi.le
        linarith only [h1, h2, h3]
    _ = 3 / (π * r ^ 2) := by field_simp; ring_nf

/-- `|∂_x² log R_δ| ≤ 16/ρ²` (sharpening of `abs_Dlog2_le`). -/
lemma abs_Dlog2_le_sq {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |Dlog2 δ x| ≤ 16 / (x - xiStar) ^ 2 := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  set r := x - xiStar with hrdef
  have hv0 := vx_pos hx
  have hσ0 := sigX_pos hx
  have hσ := sigX_le hx
  have hQf := abs_Qf_le hδ0 hδ1 hv0
  have hQd := abs_Qd_mul_le hδ0 hδ1 hv0
  have hvσ := vx_mul_sigX hx
  have hv' : 2 * √2 * π * Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2 = 2 * √2 * π * (vx x * sigX x) := by
    rw [hvσ]; ring
  have hσ2 : sigX x ^ 2 ≤ 1 / (2 * π ^ 2 * r ^ 2) := by
    have : sigX x ^ 2 ≤ (1 / (π * √2 * r)) ^ 2 := pow_le_pow_left₀ hσ0.le hσ 2
    refine this.trans (le_of_eq ?_)
    have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, mul_pow, h22]; field_simp
  have hsig' := sigX_deriv_le hx
  set S := Real.sinh (π * x)
  set C := Real.cosh (π * x)
  unfold Dlog2
  rw [hv']
  have habs : |Qd δ (vx x) * (2 * √2 * π * (vx x * sigX x)) * sigX x| ≤ 6 * √2 * π * sigX x ^ 2 := by
    have e : Qd δ (vx x) * (2 * √2 * π * (vx x * sigX x)) * sigX x =
        (Qd δ (vx x) * vx x) * (2 * √2 * π * sigX x ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √2 * π * sigX x ^ 2)]
    have := mul_le_mul_of_nonneg_right hQd (by positivity : 0 ≤ 2 * √2 * π * sigX x ^ 2)
    calc _ ≤ 3 * (2 * √2 * π * sigX x ^ 2) := this
      _ = 6 * √2 * π * sigX x ^ 2 := by ring
  have habs2 : |Qf δ (vx x) * (-(π * C ^ 3 / (S ^ 2 - 1) ^ 2))| ≤ 6 * (3 / (π * r ^ 2)) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * C ^ 3 / (S ^ 2 - 1) ^ 2)]
    exact mul_le_mul hQf hsig' (by positivity) (by norm_num)
  have hsum := (abs_add_le _ _).trans (add_le_add habs habs2)
  rw [abs_mul, abs_of_pos (by positivity : 0 < √2 * π / 2)]
  have t1 : √2 * π / 2 * (6 * √2 * π * sigX x ^ 2) ≤ 3 / r ^ 2 := by
    calc √2 * π / 2 * (6 * √2 * π * sigX x ^ 2) ≤ √2 * π / 2 * (6 * √2 * π * (1 / (2 * π ^ 2 * r ^ 2))) := by
          gcongr
      _ = 3 / r ^ 2 := by
        have : √2 * π / 2 * (6 * √2 * π * (1 / (2 * π ^ 2 * r ^ 2))) = (√2 * √2) * (3 / (2 * r ^ 2)) := by
          field_simp
          ring_nf
        rw [this, hss]; ring
  have t2 : √2 * π / 2 * (6 * (3 / (π * r ^ 2))) = 9 * √2 / r ^ 2 := by
    field_simp
    ring_nf
  have hsq : √2 ≤ 1.42 := by nlinarith [hss, hs2]
  have t3 : 9 * √2 / r ^ 2 ≤ 13 / r ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  calc √2 * π / 2 * |_ + _| ≤ √2 * π / 2 * (6 * √2 * π * sigX x ^ 2 + 6 * (3 / (π * r ^ 2))) := by
        gcongr
    _ = √2 * π / 2 * (6 * √2 * π * sigX x ^ 2) + √2 * π / 2 * (6 * (3 / (π * r ^ 2))) := by ring
    _ ≤ 3 / r ^ 2 + 13 / r ^ 2 := by rw [t2]; linarith only [t1, t3]
    _ = 16 / r ^ 2 := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.abs_Dlog2_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_Dlog2_le_sq

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
