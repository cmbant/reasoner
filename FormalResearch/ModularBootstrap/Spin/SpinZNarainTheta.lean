module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainFibre

/-!
# SPIN-Z Part A: the Narain theta function at `tau = i`, `Theta_R(i) <= C (R + 1/R)`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(1) proof: "`Theta_R(i) <= C(R + R^{-1})`".
With `q = e^{2 pi i tau}`, `tau = i`, `Theta_R(i) = sum_{(m,w) in Z^2} e^{-2 pi (t_L + t_R)}`
(`t_{L,R}` as in `SpinZNarainFibre`: `narTL`, `narTR`), and `t_L + t_R = (m/R)^2 + (w R/2)^2`, so
`Theta_R(i) = theta(2 pi/R^2) theta(pi R^2/2)` with `theta(x) = sum_{n in Z} e^{-x n^2}`
(`thetaR_eq_mul`).  `thG_le`: `theta(x) <= 2 + 2 sqrt(pi/x)` (for `x >= pi` by a geometric series, for
`x < pi` by Poisson summation `Real.tsum_exp_neg_mul_int_sq`), whence **`thetaR_le`**:
`Theta_R(i) <= 14 (R + 1/R)` for `R > 0`.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `theta(x) = sum_{n in Z} e^{-x n^2}`. -/
noncomputable def thG (x : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-x * (n : ℝ) ^ 2)

/-- `Theta_R(i) = sum_{(m,w) in Z^2} e^{-2 pi (t_L + t_R)}`. -/
noncomputable def thetaR (R : ℝ) : ℝ :=
  ∑' mw : ℤ × ℤ, Real.exp (-(2 * π) * (narTL R mw.1 mw.2 + narTR R mw.1 mw.2))

lemma narTL_add_narTR (R : ℝ) (m w : ℤ) :
    narTL R m w + narTR R m w = ((m : ℝ) / R) ^ 2 + ((w : ℝ) * R / 2) ^ 2 := by
  unfold narTL narTR; ring

lemma summable_exp_neg_int_sq {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℤ => Real.exp (-x * (n : ℝ) ^ 2)) := by
  have h := summable_jacobiTheta₂_term_iff (0 : ℂ) ((x / π : ℝ) * Complex.I)
  have hτ : 0 < ((((x / π : ℝ) : ℂ) * Complex.I)).im := by
    simp; positivity
  have := (h.mpr hτ).norm
  refine this.congr (fun n => ?_)
  unfold jacobiTheta₂_term
  have : Complex.exp (2 * π * Complex.I * (n : ℂ) * 0 + π * Complex.I * (n : ℂ) ^ 2 *
      (((x / π : ℝ) : ℂ) * Complex.I)) = ((Real.exp (-x * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (↑n ^ 2 * ↑x : ℂ) * hI
  rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `theta(x) <= 6/5` for `x >= pi`. -/
lemma thG_le_of_ge {x : ℝ} (hx : π ≤ x) : thG x ≤ 6 / 5 := by
  have hx0 : 0 < x := lt_of_lt_of_le Real.pi_pos hx
  set ρ := Real.exp (-π) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 / 20 := by
    rw [hρ, Real.exp_neg]
    have : (20 : ℝ) ≤ Real.exp π := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 3 ≤ Real.exp π := Real.exp_le_exp.mpr Real.pi_gt_three.le
      have : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
      have h4 : (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      linarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
  have hterm : ∀ n : ℤ, Real.exp (-x * (n : ℝ) ^ 2) ≤ ρ ^ n.natAbs := by
    intro n
    rw [hρ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (n.natAbs : ℝ) ≤ ((n.natAbs : ℝ)) ^ 2 := by
        rcases Nat.eq_zero_or_pos n.natAbs with h | h
        · rw [h]; simp
        · have : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast h
          nlinarith
      rwa [show ((n.natAbs : ℝ)) ^ 2 = (n : ℝ) ^ 2 by
        rw [show ((n.natAbs : ℝ)) = |(n : ℝ)| by rw [Nat.cast_natAbs, Int.cast_abs], sq_abs]] at this
    nlinarith
  have hs := summable_exp_neg_int_sq hx0
  unfold thG
  rw [tsum_of_nat_of_neg_add_one (hs.comp_injective Nat.cast_injective |>.congr (fun _ => rfl))
    (hs.comp_injective (by intro a b h; simpa using h) |>.congr (fun _ => rfl))]
  have hg : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0.le (by linarith)
  have hg1 : Summable (fun n : ℕ => ρ ^ (n + 1)) := (summable_nat_add_iff 1).mpr hg
  have s1 : ∑' n : ℕ, Real.exp (-x * ((n : ℤ) : ℝ) ^ 2) ≤ ∑' n : ℕ, ρ ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ hg
    · simpa using hterm n
    · exact hs.comp_injective Nat.cast_injective
  have s2 : ∑' n : ℕ, Real.exp (-x * ((-(n + 1 : ℤ) : ℤ) : ℝ) ^ 2) ≤ ∑' n : ℕ, ρ ^ (n + 1) := by
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ hg1
    · have h := hterm (-(n + 1 : ℤ))
      have e : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [e] at h
      exact h
    · exact hs.comp_injective (by intro a b h; simp at h; exact h)
  rw [tsum_geometric_of_lt_one hρ0.le (by linarith)] at s1
  have e : ∑' n : ℕ, ρ ^ (n + 1) = ρ * (1 - ρ)⁻¹ := by
    simp_rw [pow_succ]; rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0.le (by linarith)]; ring
  rw [e] at s2
  have h1ρ : 0 < 1 - ρ := by linarith
  have : (1 - ρ)⁻¹ ≤ 20 / 19 := by
    rw [inv_le_comm₀ h1ρ (by norm_num)]; linarith
  have hq : ρ * (1 - ρ)⁻¹ ≤ 1 / 20 * (20 / 19) := by
    calc ρ * (1 - ρ)⁻¹ ≤ 1 / 20 * (1 - ρ)⁻¹ := by gcongr
      _ ≤ 1 / 20 * (20 / 19) := by gcongr
  push_cast at s1 s2 ⊢
  linarith

/-- `theta(x) <= 2 + 2 sqrt(pi/x)` for `x > 0`. -/
lemma thG_le {x : ℝ} (hx : 0 < x) : thG x ≤ 2 + 2 * Real.sqrt (π / x) := by
  have hs := Real.sqrt_nonneg (π / x)
  rcases le_total π x with h | h
  · have := thG_le_of_ge h; linarith
  · have hp := Real.pi_pos
    have hxp : 0 < x / π := by positivity
    have h1 := Real.tsum_exp_neg_mul_int_sq hxp
    have e1 : thG x = ∑' n : ℤ, Real.exp (-π * (x / π) * (n : ℝ) ^ 2) := by
      unfold thG; congr 1; funext n; congr 1; field_simp
    have e2 : (∑' n : ℤ, Real.exp (-π / (x / π) * (n : ℝ) ^ 2)) = thG (π ^ 2 / x) := by
      unfold thG; congr 1; funext n; congr 1; field_simp
    have e3 : (1 : ℝ) / (x / π) ^ (1 / 2 : ℝ) = Real.sqrt (π / x) := by
      rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
    rw [e1, h1, e2, e3]
    have hq : π ≤ π ^ 2 / x := by
      rw [le_div_iff₀ hx]; nlinarith
    have := thG_le_of_ge hq
    nlinarith

lemma thetaR_eq_mul {R : ℝ} (hR : 0 < R) :
    thetaR R = thG (2 * π / R ^ 2) * thG (π * R ^ 2 / 2) := by
  have hp := Real.pi_pos
  have h1 : 0 < 2 * π / R ^ 2 := by positivity
  have h2 : 0 < π * R ^ 2 / 2 := by positivity
  have hs1 := summable_exp_neg_int_sq h1
  have hs2 := summable_exp_neg_int_sq h2
  unfold thG thetaR
  rw [tsum_mul_tsum_of_summable_norm (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hs1)
    (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hs2)]
  congr 1; funext mw
  rw [narTL_add_narTR, ← Real.exp_add]; congr 1
  field_simp
  ring

/-- **`Theta_R(i) <= C (R + 1/R)`** (`spinnotes:L2`(1)), `C = 14`. -/
theorem thetaR_le {R : ℝ} (hR : 0 < R) : thetaR R ≤ 14 * (R + 1 / R) := by
  have hp := Real.pi_pos
  rw [thetaR_eq_mul hR]
  have h1 := thG_le (x := 2 * π / R ^ 2) (by positivity)
  have h2 := thG_le (x := π * R ^ 2 / 2) (by positivity)
  have e1 : π / (2 * π / R ^ 2) = R ^ 2 / 2 := by field_simp
  have e2 : π / (π * R ^ 2 / 2) = 2 / R ^ 2 := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have s1 : Real.sqrt (R ^ 2 / 2) ≤ R := by
    rw [Real.sqrt_le_left hR.le]; nlinarith
  have s2 : Real.sqrt (2 / R ^ 2) ≤ 2 / R := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_pow]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have g1 : thG (2 * π / R ^ 2) ≤ 2 + 2 * R := by linarith
  have g2 : thG (π * R ^ 2 / 2) ≤ 2 + 2 * (2 / R) := by linarith
  have t1 : 0 ≤ thG (2 * π / R ^ 2) := by
    unfold thG; exact tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have t2 : 0 ≤ thG (π * R ^ 2 / 2) := by
    unfold thG; exact tsum_nonneg (fun _ => (Real.exp_pos _).le)
  calc thG (2 * π / R ^ 2) * thG (π * R ^ 2 / 2) ≤ (2 + 2 * R) * (2 + 2 * (2 / R)) :=
        mul_le_mul g1 g2 t2 (by positivity)
    _ = 12 + 8 / R + 4 * R := by field_simp; ring
    _ ≤ _ := by
        have : 2 ≤ R + 1 / R := by
          have := two_mul_le_add_sq R 1
          rw [← sub_nonneg]
          have e : R + 1 / R - 2 = (R - 1) ^ 2 / R := by field_simp; ring
          rw [e]; positivity
        have e : 8 / R = 8 * (1 / R) := by ring
        nlinarith

/-- `Theta_R(i)` as an extended-nonnegative series (the form in which it is integrated). -/
noncomputable def thetaE (R : ℝ) : ENNReal :=
  ∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(2 * π) * (narTL R mw.1 mw.2 + narTR R mw.1 mw.2)))

lemma summable_theta_terms {R : ℝ} (hR : 0 < R) :
    Summable (fun mw : ℤ × ℤ => Real.exp (-(2 * π) * (narTL R mw.1 mw.2 + narTR R mw.1 mw.2))) := by
  have hp := Real.pi_pos
  have h1 : 0 < 2 * π / R ^ 2 := by positivity
  have h2 : 0 < π * R ^ 2 / 2 := by positivity
  have hs1 := summable_exp_neg_int_sq h1
  have hs2 := summable_exp_neg_int_sq h2
  have := summable_mul_of_summable_norm
    (f := fun n : ℤ => Real.exp (-(2 * π / R ^ 2) * (n : ℝ) ^ 2))
    (g := fun n : ℤ => Real.exp (-(π * R ^ 2 / 2) * (n : ℝ) ^ 2))
    (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hs1)
    (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hs2)
  refine this.congr (fun mw => ?_)
  rw [narTL_add_narTR, ← Real.exp_add]; congr 1
  field_simp
  ring

lemma thetaE_eq {R : ℝ} (hR : 0 < R) : thetaE R = ENNReal.ofReal (thetaR R) := by
  unfold thetaE thetaR
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_theta_terms hR)]

lemma measurable_thetaE : Measurable thetaE := by
  unfold thetaE
  refine Measurable.tsum (fun mw => ?_)
  refine ENNReal.measurable_ofReal.comp ?_
  unfold narTL narTR
  fun_prop

lemma thetaE_le {R : ℝ} (hR : 0 < R) : thetaE R ≤ ENNReal.ofReal (14 * (R + 1 / R)) := by
  rw [thetaE_eq hR]; exact ENNReal.ofReal_le_ofReal (thetaR_le hR)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.thetaR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.thetaR_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
