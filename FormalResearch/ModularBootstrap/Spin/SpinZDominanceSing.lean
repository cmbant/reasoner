module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceC1

/-!
# SPIN-Z Part A: the singular-fibre absorption step of `eq:L11` (`c >= 4`, `J >= 1`, `s < 1/(128 J)`)

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2), high-`Y` regime, last clause: for
`J >= 1`, `0 < s = t_R < 1/(128 J)` the bounds `rho_V sqrt(E^2-J^2) >= c a^{-1} s e^{2 Y_L}` and
`eq:L15` (`rho_B sqrt(E^2-J^2) >= c_1 J^{-5/2} s^{-2/5} e^{2 gamma a}`) give
`(rho_V + rho_B) sqrt(E^2-J^2) >= e^{Y/2 + gamma a}/a^2`, `Y = Y_L + Y_R`.

The paper balances the two bounds by the weighted AM--GM with weights `(2/7, 5/7)`; here the same
cancellation of `s` is obtained by a threshold `s = e^{-kappa}`, `kappa = (3/2) Y_L - Y_R/2 - gamma a`:
above it `rho_V` alone wins, below it `s^{-2/5} >= e^{2 kappa/5}` and `rho_B` alone wins.  The
resulting window is non-empty with room to spare (`Y_L/10 + (3/5) gamma a - (7/10) Y_R > 0`).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `x^6 <= 720 * 10^6 e^{x/10}` for `x >= 0`. -/
lemma pow_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 6 ≤ 720 * 10 ^ 6 * Real.exp (x / 10) := by
  have h := Real.pow_div_factorial_le_exp (x := x / 10) (by positivity) 6
  have h6 : (x / 10) ^ 6 / (Nat.factorial 6 : ℝ) = x ^ 6 / (720 * 10 ^ 6) := by
    simp [Nat.factorial]; ring
  rw [h6, div_le_iff₀ (by positivity)] at h
  linarith

/-- `exp(x) >= 2.88 * 10^5` for `x >= 51`. -/
lemma exp_ge_of_ge_51 {x : ℝ} (hx : 51 ≤ x) : 288000 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp (x := x) (by linarith) 6
  have h6 : x ^ 6 / (Nat.factorial 6 : ℝ) = x ^ 6 / 720 := by simp [Nat.factorial]
  rw [h6] at h
  have : (51 : ℝ) ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
  have h51 : (288000 : ℝ) ≤ 51 ^ 6 / 720 := by norm_num
  have : (51 : ℝ) ^ 6 / 720 ≤ x ^ 6 / 720 := by linarith
  linarith

/-- The exponent window of the `rho_B`-dominated case:
`4 n^3 <= a^2 exp(Y_L/10 - (7/10) Y_R + (3/5) gamma a)` when `n <= Y_L^2`, `Y_R <= pi sqrt a/8`. -/
lemma window_B {a n YL YR : ℝ} (ha : 100 ≤ a) (hn0 : 0 < n) (hYL0 : 0 ≤ YL)
    (hnY : n ≤ YL ^ 2) (hYRb : YR ≤ π * Real.sqrt a / 8) :
    4 * n ^ 3 ≤ a ^ 2 * Real.exp (YL / 10 - 7 / 10 * YR + 3 / 5 * gammaK * a) := by
  have ha0 : 0 < a := by linarith
  have hn3 : n ^ 3 ≤ YL ^ 6 := by
    calc n ^ 3 ≤ (YL ^ 2) ^ 3 := pow_le_pow_left₀ hn0.le hnY 3
      _ = YL ^ 6 := by ring
  have hY6 := pow_six_le_exp hYL0
  have hsqa : Real.sqrt a ≤ a / 10 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hX : 51 ≤ 3 / 5 * gammaK * a - 7 / 10 * YR := by
    have hg := gammaK_gt
    have hp := Real.pi_lt_d2
    have h1 : 7 / 10 * YR ≤ 7 / 10 * (π * Real.sqrt a / 8) := by linarith
    have h2 : π * Real.sqrt a ≤ 3.15 * (a / 10) := by
      have : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
      nlinarith [Real.pi_pos]
    nlinarith
  have hEX := exp_ge_of_ge_51 hX
  have e : Real.exp (YL / 10 - 7 / 10 * YR + 3 / 5 * gammaK * a) =
      Real.exp (YL / 10) * Real.exp (3 / 5 * gammaK * a - 7 / 10 * YR) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have hE1 := Real.exp_pos (YL / 10)
  have ha2 : 10000 ≤ a ^ 2 := by nlinarith
  have h3 : 10000 * 288000 ≤ a ^ 2 * Real.exp (3 / 5 * gammaK * a - 7 / 10 * YR) :=
    mul_le_mul ha2 hEX (by norm_num) (by positivity)
  calc 4 * n ^ 3 ≤ 4 * (720 * 10 ^ 6 * Real.exp (YL / 10)) := by linarith
    _ ≤ Real.exp (YL / 10) * (a ^ 2 * Real.exp (3 / 5 * gammaK * a - 7 / 10 * YR)) := by
        nlinarith [mul_le_mul_of_nonneg_left h3 hE1.le]
    _ = _ := by ring

/-- The absorption step: see the module docstring.  `YL = pi sqrt a sqrt(2n+2s)`,
`YR = pi sqrt a sqrt(2s)`, `Y = YL + YR`. -/
theorem sing_absorb {a s : ℝ} {n : ℕ} (ha : 100 ≤ a) (hn : 1 ≤ n) (hs0 : 0 < s)
    (hs : s < 1 / (128 * (n : ℝ))) {A B : ℝ}
    (hA : s * Real.exp (2 * (π * Real.sqrt a * Real.sqrt (2 * n + 2 * s))) / (18 * a) ≤ A)
    (hB : Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) * s ^ (-(2 / 5 : ℝ)) *
      lamA a ≤ B) :
    Real.exp ((π * Real.sqrt a * Real.sqrt (2 * n + 2 * s) +
        π * Real.sqrt a * Real.sqrt (2 * s)) / 2 + gammaK * a) / a ^ 2 ≤ A + B := by
  have ha0 : 0 < a := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set YL := π * Real.sqrt a * Real.sqrt (2 * n + 2 * s) with hYL
  set YR := π * Real.sqrt a * Real.sqrt (2 * s) with hYR
  set κ := 3 / 2 * YL - YR / 2 - gammaK * a with hκ
  have hΛ := lamA_pos a
  have hβ : (1 / 4 : ℝ) ≤ Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.one_le_sqrt]; norm_num
    have h2 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ 2 ^ (-(6 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    nlinarith
  have hBpos : 0 < B := by
    refine lt_of_lt_of_le ?_ hB
    have : 0 < Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ)) := by linarith
    positivity
  by_cases hcase : Real.exp (-κ) ≤ s
  · -- `rho_V` wins
    have h1 : Real.exp (-κ) * Real.exp (2 * YL) / (18 * a) ≤ s * Real.exp (2 * YL) / (18 * a) := by
      gcongr
    have h2 : Real.exp (-κ) * Real.exp (2 * YL) = Real.exp ((YL + YR) / 2 + gammaK * a) := by
      rw [← Real.exp_add]; congr 1; rw [hκ]; ring
    have h3 : Real.exp ((YL + YR) / 2 + gammaK * a) / a ^ 2 ≤
        Real.exp ((YL + YR) / 2 + gammaK * a) / (18 * a) := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      nlinarith
    rw [h2] at h1
    linarith
  · -- `rho_B` wins
    have hcase := not_le.mp hcase
    have hpow : Real.exp (2 / 5 * κ) ≤ s ^ (-(2 / 5 : ℝ)) := by
      have h1 : (Real.exp (-κ)) ^ (-(2 / 5 : ℝ)) ≤ s ^ (-(2 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs0 hcase.le (by norm_num)
      rw [← Real.exp_mul] at h1
      have : -κ * -(2 / 5 : ℝ) = 2 / 5 * κ := by ring
      rwa [this] at h1
    have hnp : ((n : ℝ) ^ 3)⁻¹ ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have h1 : (n : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h2 : (n : ℝ) ^ (-(3 : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
        rw [Real.rpow_neg hn0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [h2] at h1
    have hB' : 1 / 4 * ((n : ℝ) ^ 3)⁻¹ * Real.exp (2 / 5 * κ) * lamA a ≤ B := by
      refine le_trans ?_ hB
      have e1 : 0 ≤ ((n : ℝ) ^ 3)⁻¹ := by positivity
      have e2 := Real.exp_pos (2 / 5 * κ)
      calc 1 / 4 * ((n : ℝ) ^ 3)⁻¹ * Real.exp (2 / 5 * κ) * lamA a
          ≤ (Real.sqrt 2 * 2 ^ (-(6 / 5 : ℝ))) * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
              s ^ (-(2 / 5 : ℝ)) * lamA a := by
            gcongr
        _ = _ := by ring
    -- the exponent window
    have hYRb : YR ≤ π * Real.sqrt a / 8 := by
      have h128 : s < 1 / 128 := by
        refine lt_of_lt_of_le hs ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2s : Real.sqrt (2 * s) ≤ 1 / 8 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      rw [hYR]
      have : 0 ≤ π * Real.sqrt a := by positivity
      nlinarith
    have hYL0 : 0 ≤ YL := by rw [hYL]; positivity
    have hYR0 : 0 ≤ YR := by rw [hYR]; positivity
    have hnY : (n : ℝ) ≤ YL ^ 2 := by
      have h1 : YL ^ 2 = π ^ 2 * a * (2 * n + 2 * s) := by
        rw [hYL, mul_pow, mul_pow, Real.sq_sqrt ha0.le, Real.sq_sqrt (by positivity)]
      have hq : 1 ≤ π ^ 2 * a := by
        have hp : (3 : ℝ) < π := Real.pi_gt_three
        nlinarith
      rw [h1]
      have : 0 ≤ π ^ 2 * a * (2 * s) := by positivity
      nlinarith
    have hΛe : lamA a = Real.exp (2 * gammaK * a) := rfl
    have hgoal := window_B ha hn0 hYL0 hnY hYRb
    -- `e^{Y/2 + gamma a}/a^2 <= (1/4) n^{-3} e^{2 kappa/5} Lambda`
    have hfin : Real.exp ((YL + YR) / 2 + gammaK * a) / a ^ 2 ≤
        1 / 4 * ((n : ℝ) ^ 3)⁻¹ * Real.exp (2 / 5 * κ) * lamA a := by
      set E_ := Real.exp ((YL + YR) / 2 + gammaK * a) with hE_
      set W_ := Real.exp (YL / 10 - 7 / 10 * YR + 3 / 5 * gammaK * a) with hW_
      have h1 : Real.exp (2 / 5 * κ) * Real.exp (2 * gammaK * a) = E_ * W_ := by
        rw [hE_, hW_, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hκ]; ring
      have e : 1 / 4 * ((n : ℝ) ^ 3)⁻¹ * Real.exp (2 / 5 * κ) * lamA a =
          1 / 4 * ((n : ℝ) ^ 3)⁻¹ * (E_ * W_) := by rw [hΛe, ← h1]; ring
      rw [e, div_le_iff₀ (by positivity)]
      have hEp : 0 < E_ := Real.exp_pos _
      have e2 : 1 / 4 * ((n : ℝ) ^ 3)⁻¹ * (E_ * W_) * a ^ 2 = E_ * (a ^ 2 * W_) / (4 * (n : ℝ) ^ 3) := by
        field_simp
      rw [e2, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hgoal hEp.le]
    have hA0 : 0 ≤ A := le_trans (by positivity) hA
    linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.sing_absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.sing_absorb

end FormalResearch.ModularBootstrap.Spin.SpinZ
