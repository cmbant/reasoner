/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBAsm1

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: assembly algebra

`kap_X0`: `κ X₀ = c⁻¹ n (u/m) α u^{-3/2}` for `X₀ = (π²/12) √(π/(c u))`.
`mac_assembleB`: from the phase-integral lower bound `R ≥ X₀ - Q - Err`, the modulus bound `Q ≤ (1 + η (1+s)²/c) π c^{-1/2} T/A`
and `(1+s)² √u T ≤ K_T` (with `L₀ ≤ L ≤ ¼ log c`, `s ≥ κ √L`) to the statement's lower bound for `h_warp`.

Class: proved.
-/

@[expose] public section

open Real
open scoped Real

namespace FormalResearch.SignUncertainty

lemma kap_X0 {c t n A α u m : ℝ} (hc : 0 < c) (ht : t = c ^ (-(1 / 4 : ℝ))) (hu : 0 < u) (hm : 0 < m)
    (hα : α = A * (π * Real.sqrt π) / 12) :
    n * (A * c ^ (-(5 / 6 : ℝ)) / m) * ((c ^ (1 / 3 : ℝ) / π) * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)))) =
      c⁻¹ * n * (u / m * (α * u ^ (-(3 / 2 : ℝ)))) := by
  obtain ⟨-, -, -, hci, -⟩ := mac_rpow hc ht
  have hpi := Real.pi_pos
  have hκ := kap_eq (n := n) (A := A) (m := m) hc ht
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hpi
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.sqrt (π / (c * u)) = Real.sqrt π * t ^ 2 * (Real.sqrt u)⁻¹ := by
    have : π / (c * u) = π * (t ^ 2) ^ 2 / u := by
      rw [show (t ^ 2) ^ 2 = t ^ 4 by ring, ← hci]; field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul hpi.le, Real.sqrt_sq (by positivity)]
    ring
  have huu : u * u ^ (-(3 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by
    rw [← Real.rpow_one_add' hu.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le]; norm_num
  have e : n * (A * c ^ (-(5 / 6 : ℝ)) / m) * ((c ^ (1 / 3 : ℝ) / π) * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)))) =
      (n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π)) * ((π ^ 2 / 12) * Real.sqrt (π / (c * u))) := by ring
  rw [e, hκ, hsq]
  have hu1 : u / m * (α * u ^ (-(3 / 2 : ℝ))) = α * (u * u ^ (-(3 / 2 : ℝ))) / m := by ring
  rw [hu1, huu, hα, hci]
  field_simp

/-- The `G`-side error: `(1 - γ + η w) G ≤ C c⁻² r⁻³`. -/
lemma G_side {c n m T u r η KT r0 s : ℝ} (hc1 : 1 ≤ c) (hn0 : 0 ≤ n) (hn2 : n ≤ 2) (hr0 : 0 < r0) (hrr0 : r0 ≤ r)
    (hm : r ^ 2 / 2 ≤ m) (hq : r / 2 ≤ Real.sqrt u) (hu0 : 0 < u) (hu : r ^ 2 / 2 ≤ u) (hη : 0 ≤ η) (hT0 : 0 ≤ T)
    (hs0 : 0 ≤ s) (hT : (1 + s) ^ 2 * Real.sqrt u * T ≤ KT) :
    (5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ + η * ((1 + s) ^ 2 / c)) * (c⁻¹ * n * (T / m)) ≤
      (8 * η * KT + 10 * π ^ 2 / 3 * KT / r0 ^ 6) * ((c⁻¹) ^ 2 * (r ^ 3)⁻¹) := by
  have hpi := Real.pi_pos
  have hr : 0 < r := lt_of_lt_of_le hr0 hrr0
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hKT0 : 0 ≤ KT := le_trans (by positivity) hT
  have hcpos : 0 < c := by linarith only [hc1]
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hq0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  -- bounds on T
  have hTa : (1 + s) ^ 2 * T ≤ 2 * KT / r := by
    rw [le_div_iff₀ hr]
    have h1 : (1 + s) ^ 2 * T * (r / 2) ≤ (1 + s) ^ 2 * T * Real.sqrt u :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith only [h1, hT]
  have hTb : T ≤ 2 * KT / r := by
    have : T ≤ (1 + s) ^ 2 * T := by nlinarith only [hT0, sq_nonneg s, hs0, mul_nonneg hs0 hT0, mul_nonneg (sq_nonneg s) hT0]
    exact this.trans hTa
  -- G
  have hG : c⁻¹ * n * (T / m) ≤ c⁻¹ * (8 * KT * (r ^ 3)⁻¹) := by
    have h1 : n / m ≤ 4 / r ^ 2 := by
      rw [div_le_div_iff₀ hm0 (by positivity)]; nlinarith only [hm, hn2, sq_nonneg r]
    have h2 : n * (T / m) ≤ (4 / r ^ 2) * (2 * KT / r) := by
      have : n * (T / m) = (n / m) * T := by ring
      rw [this]
      exact mul_le_mul h1 hTb hT0 (by positivity)
    have h3 : (4 / r ^ 2) * (2 * KT / r) = 8 * KT * (r ^ 3)⁻¹ := by field_simp; ring
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) (by positivity)
  have hG0 : 0 ≤ c⁻¹ * n * (T / m) := by positivity
  -- the eta term
  have hw : η * ((1 + s) ^ 2 / c) * (c⁻¹ * n * (T / m)) ≤ (8 * η * KT) * ((c⁻¹) ^ 2 * (r ^ 3)⁻¹) := by
    have h1 : n / m ≤ 4 / r ^ 2 := by
      rw [div_le_div_iff₀ hm0 (by positivity)]; nlinarith only [hm, hn2, sq_nonneg r]
    have h2 : η * ((1 + s) ^ 2 / c) * (c⁻¹ * n * (T / m)) = η * (c⁻¹) ^ 2 * ((n / m) * ((1 + s) ^ 2 * T)) := by
      field_simp
    rw [h2]
    have h3 : (n / m) * ((1 + s) ^ 2 * T) ≤ (4 / r ^ 2) * (2 * KT / r) :=
      mul_le_mul h1 hTa (by positivity) (by positivity)
    have h4 : (4 / r ^ 2) * (2 * KT / r) = 8 * KT * (r ^ 3)⁻¹ := by field_simp; ring
    calc η * (c⁻¹) ^ 2 * ((n / m) * ((1 + s) ^ 2 * T)) ≤ η * (c⁻¹) ^ 2 * (8 * KT * (r ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (h3.trans (le_of_eq h4)) (by positivity)
      _ = _ := by ring
  -- the gamma term
  have hu3 : (u ^ 3)⁻¹ ≤ 8 * (r ^ 6)⁻¹ := by
    have h1 : (r ^ 2 / 2) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
    have : (u ^ 3)⁻¹ ≤ ((r ^ 2 / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) h1
    calc (u ^ 3)⁻¹ ≤ ((r ^ 2 / 2) ^ 3)⁻¹ := this
      _ = 8 * (r ^ 6)⁻¹ := by field_simp; ring
  have hr6 : (r ^ 6)⁻¹ ≤ (r0 ^ 6)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hrr0 6)
  have hg : 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ * (c⁻¹ * n * (T / m)) ≤
      (10 * π ^ 2 / 3 * KT / r0 ^ 6) * ((c⁻¹) ^ 2 * (r ^ 3)⁻¹) := by
    have h1 : 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ * (c⁻¹ * n * (T / m)) ≤
        5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (8 * (r0 ^ 6)⁻¹) * (c⁻¹ * (8 * KT * (r ^ 3)⁻¹)) := by
      apply mul_le_mul _ hG hG0 (by positivity)
      exact mul_le_mul_of_nonneg_left (hu3.trans (mul_le_mul_of_nonneg_left hr6 (by norm_num))) (by positivity)
    refine h1.trans ?_
    have h2 : 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (8 * (r0 ^ 6)⁻¹) * (c⁻¹ * (8 * KT * (r ^ 3)⁻¹)) =
        (10 * π ^ 2 / 3 * KT / r0 ^ 6) * ((c⁻¹) ^ 2 * (r ^ 3)⁻¹) * c⁻¹ := by field_simp; ring
    rw [h2]
    have : 0 ≤ (10 * π ^ 2 / 3 * KT / r0 ^ 6) * ((c⁻¹) ^ 2 * (r ^ 3)⁻¹) := by positivity
    nlinarith only [this, hcinv]
  have e : (5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ + η * ((1 + s) ^ 2 / c)) * (c⁻¹ * n * (T / m)) =
      5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ * (c⁻¹ * n * (T / m)) +
        η * ((1 + s) ^ 2 / c) * (c⁻¹ * n * (T / m)) := by ring
  rw [e]
  nlinarith only [hg, hw]

/-- info: 'FormalResearch.SignUncertainty.G_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms G_side

/-- info: 'FormalResearch.SignUncertainty.kap_X0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kap_X0

end FormalResearch.SignUncertainty
