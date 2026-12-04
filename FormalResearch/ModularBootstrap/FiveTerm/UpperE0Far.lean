module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Deriv

/-!
# FIVE-U package E0 (iii): the far region `τ ≥ T` -- the inputs

For `τ ≥ T > 0`, `x = τ^{-1}(τ) ≥ ξ_* + r_B`, and with `E = e^{-πx}`: `|F| ≤ C_0`, `|F'| ≤ A_1 E`, `|F''| ≤ A_2 E`, `0 < p = 1/τ'(x) ≤ 5/4`,
`|τ''(x)| ≤ C_l τ`, `E τ³ ≤ C_E` (`τ ≤ C(1+r)²` and `e^{-πr}(1+r)⁶ ≤ C`).
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE0
open OuterStrip FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Comb

lemma langerTau_le_r {x : ℝ} (hx : xiStar < x) :
    langerTau x ≤ (x - xiStar) * (1 + c1K0 * (x - xiStar)) := by
  set r := x - xiStar with hr
  have hr0 : 0 < r := by linarith
  have hxr : xiStar + r = x := by rw [hr]; ring
  have hk := kTip_pos
  have hc := c1K0_pos
  have hb := (cumulN_bounds (r := r) hr0.le).2
  rw [hxr] at hb
  rw [langerTau_eq_of_gt hx]
  have h1 : cumulN x / kTip ≤ r ^ (3 / 2 : ℝ) * (1 + c1K0 * r) := by
    rw [div_le_iff₀ hk]; linarith
  have h2 : (cumulN x / kTip) ^ (2 / 3 : ℝ) ≤ (r ^ (3 / 2 : ℝ) * (1 + c1K0 * r)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg (cumulN_pos hx).le hk.le) h1 (by norm_num)
  have h3 : (r ^ (3 / 2 : ℝ) * (1 + c1K0 * r)) ^ (2 / 3 : ℝ) = r * (1 + c1K0 * r) ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr0.le _) (by positivity), ← Real.rpow_mul hr0.le]
    norm_num
  have h4 : (1 + c1K0 * r) ^ (2 / 3 : ℝ) ≤ 1 + c1K0 * r := by
    calc (1 + c1K0 * r) ^ (2 / 3 : ℝ) ≤ (1 + c1K0 * r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [mul_pos hc hr0]) (by norm_num)
      _ = 1 + c1K0 * r := Real.rpow_one _
  calc (cumulN x / kTip) ^ (2 / 3 : ℝ) ≤ r * (1 + c1K0 * r) ^ (2 / 3 : ℝ) := h3 ▸ h2
    _ ≤ r * (1 + c1K0 * r) := mul_le_mul_of_nonneg_left h4 hr0.le

/-- For `τ ≥ T` the point `x(τ)` stays away from the tip. -/
lemma xinv_far {T : ℝ} (hT : 0 < T) : ∃ rB : ℝ, 0 < rB ∧ rB ≤ 1 ∧ ∀ τ : ℝ, T ≤ τ → xiStar + rB ≤ langerTauInv τ := by
  have hc := c1K0_pos
  refine ⟨min 1 (T / (1 + c1K0)), lt_min one_pos (by positivity), min_le_left _ _, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hT.trans_le hτ
  have hx := langerTauInv_gt hτ0
  have hl := langerTau_langerTauInv hτ0.le
  set x := langerTauInv τ with hxdef
  by_contra hcon
  push Not at hcon
  have hr : x - xiStar < min 1 (T / (1 + c1K0)) := by linarith
  have h1 := langerTau_le_r hx
  rw [hl] at h1
  set r := x - xiStar with hrdef
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := lt_of_lt_of_le hr (min_le_left _ _)
  have hr2 : r < T / (1 + c1K0) := lt_of_lt_of_le hr (min_le_right _ _)
  have : τ ≤ r * (1 + c1K0) := h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hr0.le)
  rw [lt_div_iff₀ (by positivity)] at hr2
  linarith

/-- `(1 + r)^6 ≤ (1 + 6/α)^6 e^{α r}` for any positive rate `α > 0`. -/
lemma one_add_pow_le_of_rate {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ 6 ≤ (1 + 6 / α) ^ 6 * Real.exp (α * r) := by
  have h1 : 1 + r ≤ (1 + 6 / α) * (1 + α * r / 6) := by
    have hαne : α ≠ 0 := hα.ne'
    have hcalc : (1 + 6 / α) * (1 + α * r / 6) = 1 + r + (6 / α + α * r / 6) := by
      field_simp [hαne]; ring
    rw [hcalc]
    have : 0 ≤ 6 / α + α * r / 6 := by positivity
    linarith
  have h2 : 1 + r ≤ (1 + 6 / α) * Real.exp (α * r / 6) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (α * r / 6)]) (by positivity))
  calc (1 + r) ^ 6 ≤ ((1 + 6 / α) * Real.exp (α * r / 6)) ^ 6 := pow_le_pow_left₀ (by linarith) h2 6
    _ = (1 + 6 / α) ^ 6 * Real.exp (α * r) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- `(1 + r)^6 ≤ (6/π)^6 e^{π r}`. -/
lemma one_add_pow_le {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ 6 ≤ (6 / π) ^ 6 * Real.exp (π * r) := by
  have hpi := Real.pi_pos
  have h1 : (π / 6) * (1 + r) ≤ Real.exp (π * r / 6) := by
    have := Real.add_one_le_exp (π * r / 6)
    have hp6 : π / 6 ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith [mul_nonneg hr (by linarith : 0 ≤ 1 - π / 6)]
  have h2 : 1 + r ≤ (6 / π) * Real.exp (π * r / 6) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
    nlinarith
  calc (1 + r) ^ 6 ≤ ((6 / π) * Real.exp (π * r / 6)) ^ 6 := pow_le_pow_left₀ (by linarith) h2 6
    _ = (6 / π) ^ 6 * Real.exp (π * r) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- `e^{-α x(τ)} τ³ ≤ C_E` for any positive decay rate `α > 0` (`E0 (iii)`). -/
lemma exp_tau_cube_of_rate {α : ℝ} (hα : 0 < α) :
    ∃ CE : ℝ, 0 < CE ∧ ∀ τ : ℝ, 0 < τ → Real.exp (-(α * langerTauInv τ)) * τ ^ 3 ≤ CE := by
  have hc := c1K0_pos
  refine ⟨(1 + c1K0) ^ 3 * (1 + 6 / α) ^ 6, by positivity, fun τ hτ => ?_⟩
  have hx := langerTauInv_gt hτ
  have hl := langerTau_langerTauInv hτ.le
  set x := langerTauInv τ with hxdef
  set r := x - xiStar with hr
  have hr0 : 0 < r := by linarith
  have h1 := langerTau_le_r hx
  rw [hl, ← hr] at h1
  have h2 : τ ≤ (1 + c1K0) * (1 + r) ^ 2 := by
    refine h1.trans ?_
    nlinarith [mul_pos hc hr0, sq_nonneg r]
  have h3 : τ ^ 3 ≤ ((1 + c1K0) * (1 + r) ^ 2) ^ 3 := pow_le_pow_left₀ hτ.le h2 3
  have h4 : Real.exp (-(α * x)) ≤ Real.exp (-(α * r)) := by
    apply Real.exp_le_exp.mpr
    have : 0 < xiStar := xiStar_pos
    have : x = xiStar + r := by rw [hr]; ring
    nlinarith
  have h5 := one_add_pow_le_of_rate hα hr0.le
  calc Real.exp (-(α * x)) * τ ^ 3 ≤ Real.exp (-(α * r)) * ((1 + c1K0) * (1 + r) ^ 2) ^ 3 :=
        mul_le_mul h4 h3 (by positivity) (Real.exp_pos _).le
    _ = (1 + c1K0) ^ 3 * ((1 + r) ^ 6 * Real.exp (-(α * r))) := by ring
    _ ≤ (1 + c1K0) ^ 3 * ((1 + 6 / α) ^ 6 * Real.exp (α * r) * Real.exp (-(α * r))) := by
        gcongr
    _ = (1 + c1K0) ^ 3 * (1 + 6 / α) ^ 6 := by
        rw [mul_assoc, ← Real.exp_add]; simp

/-- `e^{-πx(τ)} τ³ ≤ C_E`. -/
lemma exp_tau_cube : ∃ CE : ℝ, 0 < CE ∧ ∀ τ : ℝ, 0 < τ → Real.exp (-(π * langerTauInv τ)) * τ ^ 3 ≤ CE :=
  exp_tau_cube_of_rate Real.pi_pos

end FormalResearch.ModularBootstrap.FiveTerm.UpperE0
