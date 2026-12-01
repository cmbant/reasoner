module

public import FormalResearch.ModularBootstrap.Upper.Comb.Factors

/-!
# FIVE-U package E6, S3 (smooth part of the kernel): bounded derivatives of `log(tanh(πz/2)/z)`

The real-axis kernel is `f_x(y) = log |x - y| + h_x(y)` with `h_x(y) = H(|x-y|) + 𝔥(x+y)`, `H(z) = log(tanh(πz/2)/z)`.
Inside the hole the cell remainders of `h_x ∘ s` need `|H'|, |H''| ≤ C` uniformly on `z > 0`
(`H' = 𝔥' - 1/z`, `H'' = 𝔥'' + 1/z²` with `𝔥'` = `combHDeriv`, `𝔥''` = `combHSecond`):

* `combHt_deriv_bound`: `|combHDeriv z - 1/z| ≤ π`;
* `combHt_second_bound`: `|combHSecond z + 1/z²| ≤ C_H` with an absolute constant `C_H`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.Upper.Comb

lemma cosh_le_one_add_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.cosh t ≤ 1 + t ^ 2 := by
  have h2 := Real.cosh_le_exp_half_sq t
  have hy0 : 0 ≤ t ^ 2 / 2 := by positivity
  have hy1 : t ^ 2 / 2 < 1 := by nlinarith only [h1, h0]
  have h3 := Real.exp_bound_div_one_sub_of_interval hy0 hy1
  have h4 : 1 / (1 - t ^ 2 / 2) ≤ 1 + t ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [h1, h0, sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1)]
  exact h2.trans (h3.trans h4)

lemma sinh_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.sinh t - t ≤ t ^ 3 / 3 := by
  have hm : MonotoneOn (fun u : ℝ => u ^ 3 / 3 - Real.sinh u + u) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun u : ℝ => u ^ 3 / 3 - Real.sinh u + u).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun u : ℝ => u ^ 3 / 3 - Real.sinh u + u).differentiableOn
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun u : ℝ => u ^ 3 / 3 - Real.sinh u + u) (u ^ 2 - Real.cosh u + 1) u := by
        have := (((hasDerivAt_pow 3 u).div_const 3).sub (Real.hasDerivAt_sinh u)).add (hasDerivAt_id u)
        exact this.congr_deriv (by norm_num)
      rw [hd.deriv]
      have := cosh_le_one_add_sq hu.1.le hu.2.le
      linarith
  have := hm ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  simp at this
  linarith

lemma combHt_deriv_bound {z : ℝ} (hz : 0 < z) : |combHDeriv z - 1 / z| ≤ π := by
  obtain ⟨C, hC, h1, _⟩ := combH_bounds
  have hπ := Real.pi_pos
  obtain ⟨p1, p2, _⟩ := h1 z hz
  rw [abs_of_nonpos (by rw [one_div]; linarith)]
  by_cases ht : π * z < 1
  · have ht0 : 0 < π * z := by positivity
    have hsh : π * z ≤ Real.sinh (π * z) := Real.self_le_sinh_iff.mpr ht0.le
    have hsub := sinh_sub_le ht0.le ht.le
    unfold combHDeriv
    have hs0 : 0 < Real.sinh (π * z) := by linarith
    have : 1 / z - π / Real.sinh (π * z) ≤ π := by
      set t := π * z with htdef
      have e : 1 / z - π / Real.sinh t = π * ((Real.sinh t - t) / (t * Real.sinh t)) := by
        have hz' : z = t / π := by rw [htdef]; field_simp
        rw [hz']; field_simp
      have h1' : (Real.sinh t - t) / (t * Real.sinh t) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith only [hsub, hsh, ht, ht0, pow_pos ht0 2, mul_le_mul_of_nonneg_left hsh ht0.le]
      rw [e]
      nlinarith only [h1', hπ]
    linarith
  · push Not at ht
    have : 1 / z ≤ π := by rw [div_le_iff₀ hz]; nlinarith only [ht]
    linarith

lemma combHt_second_bound : ∃ CH : ℝ, 0 < CH ∧ ∀ {z : ℝ}, 0 < z → |combHSecond z + 1 / z ^ 2| ≤ CH := by
  obtain ⟨C, hC, h1, _⟩ := combH_bounds
  have hπ := Real.pi_pos
  refine ⟨(C + 1) * π ^ 2 + π ^ 2, by positivity, fun {z} hz => ?_⟩
  by_cases ht : π * z < 1
  · have ht0 : 0 < π * z := by positivity
    set t := π * z with htdef
    have hsh : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht0.le
    have hsub := sinh_sub_le ht0.le ht.le
    have hch := cosh_le_one_add_sq ht0.le ht.le
    have hch1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hs0 : 0 < Real.sinh t := by linarith
    have e : combHSecond z + 1 / z ^ 2 = π ^ 2 * (1 / t ^ 2 - Real.cosh t / Real.sinh t ^ 2) := by
      unfold combHSecond
      rw [← htdef]
      have : z = t / π := by rw [htdef]; field_simp
      rw [this]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < π ^ 2)]
    have hq : |1 / t ^ 2 - Real.cosh t / Real.sinh t ^ 2| ≤ 1 := by
      have hS : t ^ 2 ≤ Real.sinh t ^ 2 := pow_le_pow_left₀ ht0.le hsh 2
      have hSp : 0 < Real.sinh t ^ 2 := by positivity
      have ht2 : 0 < t ^ 2 := by positivity
      have hS2 : Real.sinh t ^ 2 ≤ (t + t ^ 3 / 3) ^ 2 :=
        pow_le_pow_left₀ hs0.le (by linarith) 2
      have key : 1 / t ^ 2 - Real.cosh t / Real.sinh t ^ 2 =
          (Real.sinh t ^ 2 - Real.cosh t * t ^ 2) / (t ^ 2 * Real.sinh t ^ 2) := by
        field_simp
      rw [key, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      have ht1 : t ^ 2 ≤ 1 := by nlinarith only [ht, ht0]
      have t4 : t ^ 2 * t ^ 2 ≤ t ^ 2 * Real.sinh t ^ 2 := mul_le_mul_of_nonneg_left hS ht2.le
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hch ht2.le, hS, t4, ht2]
      · have e1 : (t + t ^ 3 / 3) ^ 2 = t ^ 2 + 2 * t ^ 4 / 3 + t ^ 6 / 9 := by ring
        have h6 : t ^ 6 ≤ t ^ 4 := by nlinarith only [ht1, pow_nonneg ht0.le 4, ht2]
        nlinarith only [mul_le_mul_of_nonneg_right hch1 ht2.le, hS2, e1, h6, t4, ht2]
    nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg π), mul_pos hC (pow_pos hπ 2), pow_pos hπ 2]
  · push Not at ht
    have hz1 : 1 / π ≤ z := by rw [div_le_iff₀ hπ]; nlinarith only [ht]
    have hzz : 1 / z ^ 2 ≤ π ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ (π * z) ^ 2 := by nlinarith only [ht]
      nlinarith only [this]
    have hb := (h1 z hz).2.2.2.2
    have hb2 : C / z ^ 2 ≤ C * π ^ 2 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hzz hC.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < 1 / z ^ 2)]
    nlinarith only [hb, hb2, hzz, sq_nonneg π, hC]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.combHt_second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combHt_second_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.combHt_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms combHt_deriv_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
