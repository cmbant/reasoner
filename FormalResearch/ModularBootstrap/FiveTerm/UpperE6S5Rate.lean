module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S5Curve

/-!
# FIVE-U package E6, S5: the rate of the `s5_curves` bound

For `e = C_e/c`, `m₀ = A₀/c`, a window of length `L ≤ L_m c` with `L ≤ 16ρ₀`, and `D ≤ 2e`, the right-hand side of
`s5_curves` is at most `K log c / c` for `c ≥ 3` (`rhs_bound`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

lemma one_le_log_of_three {c : ℝ} (hc : 3 ≤ c) : 1 ≤ Real.log c := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

lemma abs_log_div_le {y c : ℝ} (hy : 0 < y) (hc : 3 ≤ c) :
    |Real.log (y / c)| ≤ (|Real.log y| + 1) * Real.log c := by
  have hG := one_le_log_of_three hc
  rw [Real.log_div hy.ne' (by linarith)]
  have h1 := abs_sub (Real.log y) (Real.log c)
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log c)] at h1
  nlinarith only [h1, hG, abs_nonneg (Real.log y)]

theorem rhs_bound {κ Ce A0 Lm : ℝ} (hκ : 0 < κ) (hCe : 0 < Ce) (hA0 : 0 < A0) (hLm : 0 ≤ Lm) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c a0 a1 ρ0 D : ℝ, 3 ≤ c → a1 - a0 ≤ Lm * c → 0 ≤ a1 - a0 → a1 - a0 ≤ Λ * ρ0 → 0 < ρ0 →
      0 ≤ D → D ≤ 2 * (Ce / c) →
      4 * (2 * (Ce / c) / κ) * Real.log (1 + (a1 - a0) / (2 * (Ce / c) / κ)) +
        2 * (2 * (Ce / c) / κ) * (a1 - a0) / ρ0 +
        2 * (2 * (Ce / c) / κ) * (|Real.log (κ * (A0 / c))| + 1 + |Real.log (2 * (Ce / c) / κ)|) +
        2 * (3 * (Ce / c) / κ) * (|Real.log (κ * (A0 / c))| + 1 + |Real.log (3 * (Ce / c) / κ)|) +
        (π + xiStar⁻¹) * D ≤ K * (Real.log c / c) := by
  set B : ℝ := 2 * Ce / κ with hB
  have hB0 : 0 < B := by positivity
  set M1 : ℝ := |Real.log (1 + Lm / B)| + 2 with hM1
  set M2 : ℝ := |Real.log (κ * A0)| + 1 with hM2
  set M3 : ℝ := |Real.log B| + 1 with hM3
  set M4 : ℝ := |Real.log (3 / 2 * B)| + 1 with hM4
  have hL : 0 ≤ π + xiStar⁻¹ := by have := xiStar_pos; positivity
  refine ⟨4 * B * M1 + 2 * Λ * B + 2 * B * (M2 + 1 + M3) + 3 * B * (M2 + 1 + M4) + (π + xiStar⁻¹) * 2 * Ce, by positivity, ?_⟩
  intro c a0 a1 ρ0 D hc hLc hL0 hΛρ hρ0 hD0 hD
  have hG := one_le_log_of_three hc
  have hc0 : 0 < c := by linarith
  have hr1 : 2 * (Ce / c) / κ = B / c := by rw [hB]; field_simp
  have hr2 : 3 * (Ce / c) / κ = 3 / 2 * B / c := by rw [hB]; field_simp
  rw [hr1, hr2]
  have hM1p : 0 ≤ M1 := by positivity
  have hM2p : 0 ≤ M2 := by positivity
  have hM3p : 0 ≤ M3 := by positivity
  have hM4p : 0 ≤ M4 := by positivity
  have hGc : 0 ≤ Real.log c / c := div_nonneg (by linarith) hc0.le
  -- T1
  have t1 : 4 * (B / c) * Real.log (1 + (a1 - a0) / (B / c)) ≤ 4 * B * M1 * (Real.log c / c) := by
    have hq : (a1 - a0) / (B / c) ≤ (Lm / B) * c ^ 2 := by
      have e1 : (a1 - a0) / (B / c) = (a1 - a0) * c / B := by field_simp
      rw [e1]
      have : (a1 - a0) * c ≤ Lm * c * c := mul_le_mul_of_nonneg_right hLc hc0.le
      calc (a1 - a0) * c / B ≤ Lm * c * c / B := div_le_div_of_nonneg_right this hB0.le
        _ = Lm / B * c ^ 2 := by ring
    have hq0 : 0 ≤ (a1 - a0) / (B / c) := div_nonneg hL0 (by positivity)
    have hLB : 0 ≤ Lm / B := div_nonneg hLm hB0.le
    have hc2 : 1 ≤ c ^ 2 := by nlinarith only [hc]
    have h1 : Real.log (1 + (a1 - a0) / (B / c)) ≤ M1 * Real.log c := by
      calc Real.log (1 + (a1 - a0) / (B / c)) ≤ Real.log ((1 + Lm / B) * c ^ 2) :=
            Real.log_le_log (by linarith) (by nlinarith only [hq, hc2, hLB])
        _ = Real.log (1 + Lm / B) + 2 * Real.log c := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ M1 * Real.log c := by
            rw [hM1]; nlinarith only [le_abs_self (Real.log (1 + Lm / B)), hG, mul_le_mul_of_nonneg_left hG (abs_nonneg (Real.log (1 + Lm / B)))]
    calc 4 * (B / c) * Real.log (1 + (a1 - a0) / (B / c)) ≤ 4 * (B / c) * (M1 * Real.log c) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * B * M1 * (Real.log c / c) := by ring
  -- T2
  have t2 : 2 * (B / c) * (a1 - a0) / ρ0 ≤ 2 * Λ * B * (Real.log c / c) := by
    have h1 : (a1 - a0) / ρ0 ≤ Λ := by rw [div_le_iff₀ hρ0]; linarith only [hΛρ]
    calc 2 * (B / c) * (a1 - a0) / ρ0 = 2 * (B / c) * ((a1 - a0) / ρ0) := by ring
      _ ≤ 2 * (B / c) * Λ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Λ * B * (1 / c) := by ring
      _ ≤ 2 * Λ * B * (Real.log c / c) := by
          have : 1 / c ≤ Real.log c / c := div_le_div_of_nonneg_right hG hc0.le
          nlinarith only [this, mul_nonneg hΛ hB0.le]
  have lA : |Real.log (κ * (A0 / c))| ≤ M2 * Real.log c := by
    rw [← mul_div_assoc]; exact abs_log_div_le (by positivity) hc
  have lB : |Real.log (B / c)| ≤ M3 * Real.log c := abs_log_div_le hB0 hc
  have lB' : |Real.log (3 / 2 * B / c)| ≤ M4 * Real.log c := abs_log_div_le (by positivity) hc
  -- T3
  have t3 : 2 * (B / c) * (|Real.log (κ * (A0 / c))| + 1 + |Real.log (B / c)|) ≤
      2 * B * (M2 + 1 + M3) * (Real.log c / c) := by
    have h1 : |Real.log (κ * (A0 / c))| + 1 + |Real.log (B / c)| ≤ (M2 + 1 + M3) * Real.log c := by
      nlinarith only [lA, lB, hG]
    calc 2 * (B / c) * (|Real.log (κ * (A0 / c))| + 1 + |Real.log (B / c)|) ≤ 2 * (B / c) * ((M2 + 1 + M3) * Real.log c) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * B * (M2 + 1 + M3) * (Real.log c / c) := by ring
  -- T4
  have t4 : 2 * (3 / 2 * B / c) * (|Real.log (κ * (A0 / c))| + 1 + |Real.log (3 / 2 * B / c)|) ≤
      3 * B * (M2 + 1 + M4) * (Real.log c / c) := by
    have h1 : |Real.log (κ * (A0 / c))| + 1 + |Real.log (3 / 2 * B / c)| ≤ (M2 + 1 + M4) * Real.log c := by
      nlinarith only [lA, lB', hG]
    calc 2 * (3 / 2 * B / c) * (|Real.log (κ * (A0 / c))| + 1 + |Real.log (3 / 2 * B / c)|) ≤
          2 * (3 / 2 * B / c) * ((M2 + 1 + M4) * Real.log c) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * B * (M2 + 1 + M4) * (Real.log c / c) := by ring
  -- T5
  have t5 : (π + xiStar⁻¹) * D ≤ (π + xiStar⁻¹) * 2 * Ce * (Real.log c / c) := by
    have h1 : 2 * (Ce / c) ≤ 2 * Ce * (Real.log c / c) := by
      have : 1 / c ≤ Real.log c / c := div_le_div_of_nonneg_right hG hc0.le
      calc 2 * (Ce / c) = 2 * Ce * (1 / c) := by ring
        _ ≤ 2 * Ce * (Real.log c / c) := mul_le_mul_of_nonneg_left this (by positivity)
    calc (π + xiStar⁻¹) * D ≤ (π + xiStar⁻¹) * (2 * Ce * (Real.log c / c)) :=
          mul_le_mul_of_nonneg_left (hD.trans h1) hL
      _ = (π + xiStar⁻¹) * 2 * Ce * (Real.log c / c) := by ring
  nlinarith only [t1, t2, t3, t4, t5]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.rhs_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhs_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
