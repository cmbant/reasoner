/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacStmtA3

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: assembly algebra (errors)

* `rpow_tenth`: for `c ≥ 1` and `ρ = c^{1/10}`: `c = ρ^10`, `c^{-1/2} = ρ^{-5}`, `c^{-8/5} = ρ^{-16}`, `c^{-3/2} = ρ^{-15}`,
  `c⁻¹ = ρ^{-10}`, `c^{-2} = ρ^{-20}`;
* `log_le_rho`: `log c ≤ 5 ρ²`;
* `errB`: `κ · Err ≤ C ρ^{-20} r^{-3}`, i.e. `≲ c^{-2} L^{-3/2}`.

Class: proved.
-/

@[expose] public section

open Real
open scoped Real

namespace FormalResearch.SignUncertainty

lemma rpow_tenth {c : ℝ} (hc : 1 ≤ c) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ c = ρ ^ 10 ∧ c ^ (-(1 / 2 : ℝ)) = (ρ ^ 5)⁻¹ ∧ c ^ (-(8 / 5 : ℝ)) = (ρ ^ 16)⁻¹ ∧
      c ^ (-(3 / 2 : ℝ)) = (ρ ^ 15)⁻¹ ∧ c⁻¹ = (ρ ^ 10)⁻¹ ∧ c ^ (-(2 : ℝ)) = (ρ ^ 20)⁻¹ ∧ Real.log c ≤ 5 * ρ ^ 2 := by
  have hc0 : 0 < c := by linarith only [hc]
  refine ⟨c ^ (1 / 10 : ℝ), Real.one_le_rpow hc (by norm_num), ?_⟩
  set ρ : ℝ := c ^ (1 / 10 : ℝ) with hρ
  have hk : ∀ k : ℕ, ρ ^ k = c ^ ((k : ℝ) / 10) := by
    intro k; rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; ring
  have hkn : ∀ k : ℕ, c ^ (-((k : ℝ) / 10)) = (ρ ^ k)⁻¹ := by
    intro k; rw [Real.rpow_neg hc0.le, hk k]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hk 10; rw [this]; norm_num
  · have := hkn 5; rw [← this]; norm_num
  · have := hkn 16; rw [← this]; norm_num
  · have := hkn 15; rw [← this]; norm_num
  · have := hkn 10; rw [← this]; norm_num [Real.rpow_neg_one]
  · have := hkn 20; rw [← this]; norm_num
  · have h1 := Real.log_le_rpow_div hc0.le (show (0 : ℝ) < 1 / 5 by norm_num)
    have h2 := hk 2
    rw [show ((2 : ℕ) : ℝ) / 10 = 1 / 5 by norm_num] at h2
    rw [← h2] at h1
    linarith only [h1]

lemma errB {ρ r q m n A Cm κ s r0 : ℝ} (hρ : 1 ≤ ρ) (hr0 : 0 < r0) (hrr0 : r0 ≤ r) (hr3 : r ≤ 3 * ρ)
    (hq : r / 2 ≤ q) (hm : r ^ 2 / 2 ≤ m) (hn2 : n ≤ 2) (hA : 0 < A) (hCm : 0 ≤ Cm) (hκ : 0 < κ)
    (hs : κ * r ≤ s) :
    n * A * (ρ ^ 5)⁻¹ / (π * m) * (Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s)) ≤
      (4 * A * Cm / π * (3 + 8 / r0 ^ 2 + 3 + 1 / κ)) * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) := by
  have hpi := Real.pi_pos
  have hr : 0 < r := lt_of_lt_of_le hr0 hrr0
  have hρ0 : 0 < ρ := by linarith only [hρ]
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h1 : n * A * (ρ ^ 5)⁻¹ / (π * m) ≤ 4 * A * (ρ ^ 5)⁻¹ / (π * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : n * (r ^ 2) ≤ 4 * m := by nlinarith only [hm, hn2, sq_nonneg r]
    nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ A * (ρ ^ 5)⁻¹ * π)]
  set U0 : ℝ := (ρ ^ 20)⁻¹ * (r ^ 3)⁻¹ with hU0
  have hU00 : 0 < U0 := by positivity
  have hrρ : r / ρ ≤ 3 := by rw [div_le_iff₀ hρ0]; linarith only [hr3]
  have ea : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * (ρ ^ 16)⁻¹ ≤ 3 * U0 := by
    have : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * (ρ ^ 16)⁻¹ = U0 * (r / ρ) := by rw [hU0]; field_simp
    rw [this]; nlinarith only [hrρ, hU00]
  have hq3 : (q ^ 3)⁻¹ ≤ 8 * (r ^ 3)⁻¹ := by
    have h4 : (r / 2) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by positivity) hq 3
    have : (q ^ 3)⁻¹ ≤ ((r / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) h4
    calc (q ^ 3)⁻¹ ≤ ((r / 2) ^ 3)⁻¹ := this
      _ = 8 * (r ^ 3)⁻¹ := by field_simp; ring
  have hr02 : (r ^ 2)⁻¹ ≤ (r0 ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hrr0 2)
  have eb : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ * (q ^ 3)⁻¹) ≤ (8 / r0 ^ 2) * U0 := by
    have h5 : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ * (q ^ 3)⁻¹) ≤ (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ * (8 * (r ^ 3)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq3 (by positivity)) (by positivity)
    refine h5.trans ?_
    have : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ * (8 * (r ^ 3)⁻¹)) = 8 * (r ^ 2)⁻¹ * U0 := by rw [hU0]; field_simp
    rw [this]
    have : 8 * (r ^ 2)⁻¹ ≤ 8 / r0 ^ 2 := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr02 (by norm_num)
    exact mul_le_mul_of_nonneg_right this hU00.le
  have ec : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * (ρ ^ 20)⁻¹ ≤ 3 * U0 := by
    have : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * (ρ ^ 20)⁻¹ = U0 * (r / ρ ^ 5) := by rw [hU0]; field_simp
    rw [this]
    have : r / ρ ^ 5 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have : ρ ≤ ρ ^ 5 := by
        calc ρ = ρ ^ 1 := (pow_one ρ).symm
          _ ≤ ρ ^ 5 := pow_le_pow_right₀ hρ (by norm_num)
      nlinarith only [hr3, this]
    nlinarith only [this, hU00]
  have ed : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ / s) ≤ (1 / κ) * U0 := by
    have h5 : (ρ ^ 15)⁻¹ / s ≤ (ρ ^ 15)⁻¹ / (κ * r) := div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    have : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ / (κ * r)) = (1 / κ) * U0 := by rw [hU0]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hsum : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s) ≤
      (3 + 8 / r0 ^ 2 + 3 + 1 / κ) * U0 := by
    have e : (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s) =
        (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * (ρ ^ 16)⁻¹ + (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ * (q ^ 3)⁻¹) +
        (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * (ρ ^ 20)⁻¹ + (ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ * ((ρ ^ 15)⁻¹ / s) := by ring
    rw [e]; nlinarith only [ea, eb, ec, ed]
  calc n * A * (ρ ^ 5)⁻¹ / (π * m) * (Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s))
      ≤ (4 * A * (ρ ^ 5)⁻¹ / (π * r ^ 2)) * (Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (4 * A * Cm / π) * ((ρ ^ 5)⁻¹ * (r ^ 2)⁻¹ *
          ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s)) := by field_simp
    _ ≤ (4 * A * Cm / π) * ((3 + 8 / r0 ^ 2 + 3 + 1 / κ) * U0) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [hU0]; ring

/-- info: 'FormalResearch.SignUncertainty.errB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms errB

/-- info: 'FormalResearch.SignUncertainty.rpow_tenth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rpow_tenth

end FormalResearch.SignUncertainty
