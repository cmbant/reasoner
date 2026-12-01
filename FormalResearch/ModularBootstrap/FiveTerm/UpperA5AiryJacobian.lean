module

public import FormalResearch.Special.AirySiteCurve
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1AiryJ

/-! # A5 step (3) input: the Airy-site Jacobian

With `v = κ s_Ai(t)`, the density of the chart `t ↦ v` is `κ s_Ai'(t) v^{1/2} / π = 1 + O(t^{-2})`: the model curve
`Φ = (t - 1/4)^{2/3}` has exactly `κ Φ' (κ Φ)^{1/2} / π = 1` (`κ^{3/2} = 3π/2`), and `|s_Ai - Φ| ≤ K t^{-4/3}`, `|s_Ai' - Φ'| ≤ K t^{-7/3}`.
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5AiryJacobian

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm UpperE1

/-- Division-free algebraic core, in the variable `w = t^{1/3}`, `a = (t - 1/4)^{1/3}`. -/
theorem jac_core {w a e0 e1 s s1 K : ℝ} (hK : 0 ≤ K) (hw : 1 ≤ w) (ha : 9 / 10 * w ≤ a) (haw : a ≤ w)
    (hs : s = a ^ 2 + e0) (hs1 : s1 = 2 / (3 * a) + e1) (h0 : |e0| * w ^ 4 ≤ K) (h1 : |e1| * w ^ 7 ≤ K)
    (hs0 : 0 ≤ s) :
    |3 / 2 * s1 * √s - 1| * w ^ 6 ≤ 2 * K * (2 + K) := by
  have hw0 : 0 < w := by linarith only [hw]
  have ha0 : 0 < a := by linarith only [ha, hw0]
  set S := √s with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = s := Real.sq_sqrt hs0
  have hX : 3 / 2 * s1 * S - 1 = 3 / 2 * e1 * S + (S - a) / a := by
    rw [hs1]; field_simp; ring
  -- |S - a| a ≤ |e0|
  have hd : |S - a| * a ≤ |e0| := by
    have h : (S - a) * (S + a) = e0 := by nlinarith only [hS2, hs]
    have h' : |S - a| * (S + a) = |e0| := by
      rw [← h, abs_mul (S - a) (S + a), abs_of_nonneg (show 0 ≤ S + a by linarith only [hS0, ha0])]
    nlinarith only [h', abs_nonneg (S - a), hS0]
  -- S ≤ w + K
  have hSw : S ≤ w + K := by
    have : S ^ 2 ≤ (w + K) ^ 2 := by
      have e : e0 ≤ |e0| := le_abs_self _
      have hw4 : 1 ≤ w ^ 4 := one_le_pow₀ hw
      have : |e0| ≤ K := by nlinarith only [h0, abs_nonneg e0, hw4]
      nlinarith only [hS2, hs, haw, ha0, e, this, hw, hK]
    exact abs_le_of_sq_le_sq' this (by linarith only [hw, hK]) |>.2
  have hw6 : 0 < w ^ 6 := by positivity
  have t1 : |3 / 2 * e1 * S| * w ^ 6 ≤ 3 / 2 * K * (1 + K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    have e1S : |e1| * S * w ^ 6 ≤ K * (1 + K) := by
      have h7 : 0 < w ^ 7 := by positivity
      have : |e1| * S * w ^ 6 * w ≤ K * (1 + K) * w := by
        calc |e1| * S * w ^ 6 * w = |e1| * w ^ 7 * S := by ring
          _ ≤ K * S := by gcongr
          _ ≤ K * (w + K) := by gcongr
          _ ≤ K * (1 + K) * w := by nlinarith only [hK, hw, mul_nonneg hK hK]
      exact le_of_mul_le_mul_right this hw0
    have : |(3 / 2 : ℝ)| = 3 / 2 := by norm_num [abs_of_pos]
    rw [this]; nlinarith only [e1S]
  have t2 : |(S - a) / a| * w ^ 6 ≤ 5 / 4 * K := by
    rw [abs_div, abs_of_pos ha0]
    have hdd : |S - a| / a * w ^ 6 = |S - a| * a * w ^ 6 / a ^ 2 := by field_simp
    rw [hdd, div_le_iff₀ (by positivity)]
    have ha2 : 81 / 100 * w ^ 2 ≤ a ^ 2 := by nlinarith only [ha, hw0]
    have : |S - a| * a * w ^ 6 ≤ |e0| * w ^ 6 := by gcongr
    have h4 : |e0| * w ^ 6 ≤ K * w ^ 2 := by nlinarith only [h0, hw0, sq_nonneg w]
    nlinarith only [this, h4, ha2, hK, sq_nonneg w]
  rw [hX]
  calc |3 / 2 * e1 * S + (S - a) / a| * w ^ 6 ≤ (|3 / 2 * e1 * S| + |(S - a) / a|) * w ^ 6 := by
        gcongr; exact abs_add_le _ _
    _ ≤ 2 * K * (2 + K) := by nlinarith only [t1, t2, hK, mul_nonneg hK hK]

theorem rpow_third_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (t ^ (1 / 3 : ℝ)) ^ n = t ^ ((n : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; ring

theorem rpow_neg_third_pow {t : ℝ} (ht : 0 < t) (n : ℕ) : t ^ (-((n : ℝ) / 3)) = ((t ^ (1 / 3 : ℝ)) ^ n)⁻¹ := by
  rw [Real.rpow_neg ht.le, rpow_third_pow ht.le]

theorem kappa_sqrt : kappaComb * √kappaComb = 3 * π / 2 := by
  have hk := kappaComb_pos
  have h3 := kappaComb_cube
  have hp : 0 < 3 * π / 2 := by have := Real.pi_pos; positivity
  have hsq : (kappaComb * √kappaComb) ^ 2 = (3 * π / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk.le, ← h3]; ring
  exact (sq_eq_sq₀ (by positivity) hp.le).1 hsq

theorem airy_jacobian : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    |kappaComb * airySite1 t * √(kappaComb * airySite t) / π - 1| ≤ C * t ^ (-2 : ℝ) := by
  refine ⟨2 * 50000 * (2 + 50000), by norm_num, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith only [ht]
  have hu : 0 < t - 1 / 4 := by linarith only [ht]
  obtain ⟨c0, c1, -, -⟩ := airySite_close ht
  set w := t ^ (1 / 3 : ℝ) with hwdef
  set a := (t - 1 / 4) ^ (1 / 3 : ℝ) with hadef
  have hw : 1 ≤ w := Real.one_le_rpow ht (by norm_num)
  have hw3 : w ^ 3 = t := by
    have := rpow_third_pow ht0.le 3; rw [this]; norm_num
  have ha0 : 0 < a := Real.rpow_pos_of_pos hu _
  have ha3 : a ^ 3 = t - 1 / 4 := by
    have := rpow_third_pow hu.le 3; rw [this]; norm_num
  have haw : a ≤ w := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (by linarith only [hw]) (by norm_num : (3 : ℕ) ≠ 0)
    linarith only [this, hw3, ha3]
  have ha : 9 / 10 * w ≤ a := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h ha0.le (by norm_num : (3 : ℕ) ≠ 0)
    have h27 : (9 / 10 * w) ^ 3 = 729 / 1000 * w ^ 3 := by ring
    nlinarith only [this, ha3, hw3, h27, ht]
  have hPhi : airySitePhi t = a ^ 2 := by
    unfold airySitePhi; rw [hadef, rpow_third_pow hu.le 2]; norm_num
  have hPhi1 : airySitePhi1 t = 2 / (3 * a) := by
    unfold airySitePhi1
    have : (t - 1 / 4) ^ (-(1 / 3) : ℝ) = a⁻¹ := by
      rw [Real.rpow_neg hu.le]
    rw [this]; field_simp
  have e4 : t ^ (-(4 / 3) : ℝ) = (w ^ 4)⁻¹ := by
    have := rpow_neg_third_pow ht0 4; push_cast at this; exact this
  have e7 : t ^ (-(7 / 3) : ℝ) = (w ^ 7)⁻¹ := by
    have := rpow_neg_third_pow ht0 7; push_cast at this; exact this
  have e6 : t ^ (-2 : ℝ) = (w ^ 6)⁻¹ := by
    have := rpow_neg_third_pow ht0 6; push_cast at this
    rw [← this]; congr 1; norm_num
  have hw4 : 0 < w ^ 4 := by positivity
  have hw7 : 0 < w ^ 7 := by positivity
  have hw6 : 0 < w ^ 6 := by positivity
  rw [hPhi, e4] at c0
  rw [hPhi1, e7] at c1
  have h0 : |airySite t - a ^ 2| * w ^ 4 ≤ 50000 := by
    have := mul_le_mul_of_nonneg_right c0 hw4.le
    rwa [mul_assoc, inv_mul_cancel₀ hw4.ne', mul_one] at this
  have h1 : |airySite1 t - 2 / (3 * a)| * w ^ 7 ≤ 50000 := by
    have := mul_le_mul_of_nonneg_right c1 hw7.le
    rwa [mul_assoc, inv_mul_cancel₀ hw7.ne', mul_one] at this
  have hs0 : 0 ≤ airySite t := (airySite_gt ht).le.trans' (by norm_num)
  have core := jac_core (K := 50000) (e0 := airySite t - a ^ 2) (e1 := airySite1 t - 2 / (3 * a))
    (s := airySite t) (s1 := airySite1 t) (by norm_num) hw ha haw (by ring) (by ring) h0 h1 hs0
  have hk := kappaComb_pos
  have hid : kappaComb * airySite1 t * √(kappaComb * airySite t) / π - 1 = 3 / 2 * airySite1 t * √(airySite t) - 1 := by
    rw [Real.sqrt_mul hk.le]
    have hp := Real.pi_pos
    have := kappa_sqrt
    have h2 : kappaComb * airySite1 t * (√kappaComb * √(airySite t)) =
        (kappaComb * √kappaComb) * airySite1 t * √(airySite t) := by ring
    rw [h2, this]; field_simp
  rw [hid, e6, ← div_eq_mul_inv, le_div_iff₀ hw6]
  exact core

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5AiryJacobian.airy_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_jacobian

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5AiryJacobian
