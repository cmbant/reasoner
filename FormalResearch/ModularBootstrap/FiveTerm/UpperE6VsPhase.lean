module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# FIVE-U package E6, step S8 (F): the hole phase `vs` against the cell coordinate `ã`

For a scale function `s` (`ScaleHyp`), `n ≥ 2` and `|a - n| ≤ 1/2`, the hole offset
`ς = (s(n) - s(a))/s'(n)` of the point `x = s(a)` satisfies `|ς + (a - n)| ≤ C₀(1 + e^{C₀})/(4n)`
(second-order Taylor at `n`, `|s''| ≤ C₀ s'/a`), hence `|cos(2π ς) - cos(2π a)| ≤ π C₀(1 + e^{C₀})/(2n)`
(`vs_phase`).  With `n ≥ ν₀c/2` this is `O(1/c)`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap.FiveTerm

lemma vs_offset {s s1 s2 s3 : ℝ → ℝ} {C0 n a : ℝ} (h : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (ha : |a - n| ≤ 1 / 2) : |(s n - s a) / s1 n + (a - n)| ≤ C0 * (1 + Real.exp C0) / (4 * n) := by
  have hn1 : 1 ≤ n := by linarith
  have hp := h.pos n hn1
  have hm : |a - n| ≤ n / 2 := ha.trans (by linarith)
  have ht := h.taylor hn hm
  rw [show n + (a - n) = a by ring] at ht
  have hs2 := h.b2 n hn1
  have hC0 := h.c0
  have hE := Real.exp_pos C0
  have hm2 : (a - n) ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp ha; nlinarith only [this.1, this.2]
  have hm3 : |a - n| ^ 3 ≤ 1 / 8 := by
    have h0 := abs_nonneg (a - n)
    calc |a - n| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ h0 ha 3
      _ = 1 / 8 := by norm_num
  have hnp : 0 < n := by linarith
  -- s n - s a + (a-n) s1 n = -(remainder)
  have e : (s n - s a) / s1 n + (a - n) = -(s a - s n - (a - n) * s1 n) / s1 n := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h1 : |s a - s n - (a - n) * s1 n| ≤ (a - n) ^ 2 / 2 * |s2 n| +
      4 * C0 * Real.exp C0 * s1 n / n ^ 2 * |a - n| ^ 3 / 6 := by
    have := abs_sub_abs_le_abs_sub (s a - s n - (a - n) * s1 n) ((a - n) ^ 2 / 2 * s2 n)
    have h3 : |(a - n) ^ 2 / 2 * s2 n| = (a - n) ^ 2 / 2 * |s2 n| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have h5 : |s a - s n - (a - n) * s1 n - (a - n) ^ 2 / 2 * s2 n| ≤
        4 * C0 * Real.exp C0 * s1 n / n ^ 2 * |a - n| ^ 3 / 6 := by
      have := ht; convert this using 2
    linarith only [this, h3, h5]
  have h2 : (a - n) ^ 2 / 2 * |s2 n| ≤ 1 / 8 * (C0 * s1 n / n) :=
    mul_le_mul (by linarith only [hm2]) hs2 (abs_nonneg _) (by norm_num)
  have h6 : 4 * C0 * Real.exp C0 * s1 n / n ^ 2 * |a - n| ^ 3 / 6 ≤
      4 * C0 * Real.exp C0 * s1 n / n ^ 2 * (1 / 8) / 6 := by
    have : 0 ≤ 4 * C0 * Real.exp C0 * s1 n / n ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hm3 this
    linarith only [this]
  have h7 : 4 * C0 * Real.exp C0 * s1 n / n ^ 2 * (1 / 8) / 6 ≤ C0 * Real.exp C0 * s1 n / n / 24 * 1 := by
    have : C0 * Real.exp C0 * s1 n / n ^ 2 ≤ C0 * Real.exp C0 * s1 n / n / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ C0 * Real.exp C0 * s1 n := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith only [hn] : n * 2 ≤ n ^ 2) this]
    have e3 : 4 * C0 * Real.exp C0 * s1 n / n ^ 2 * (1 / 8) / 6 = (C0 * Real.exp C0 * s1 n / n ^ 2) / 12 := by ring
    rw [e3]; linarith only [this]
  have h8 : C0 * (1 + Real.exp C0) / (4 * n) * s1 n = C0 * s1 n / n / 4 + C0 * Real.exp C0 * s1 n / n / 4 := by
    field_simp
  have h9 : 0 ≤ C0 * s1 n / n := by positivity
  have h10 : 0 ≤ C0 * Real.exp C0 * s1 n / n := by positivity
  have h11 : 1 / 8 * (C0 * s1 n / n) = C0 * s1 n / n / 8 := by ring
  rw [abs_neg]
  linarith only [h1, h2, h6, h7, h8, h9, h10, h11]

/-- **`vs_phase`**: `|cos(2π (s n - s a)/s'(n)) - cos(2π a)| ≤ π C₀ (1 + e^{C₀})/(2 n)` for `|a - n| ≤ 1/2`, `n ≥ 2`
(`n` a natural number). -/
theorem vs_phase {s s1 s2 s3 : ℝ → ℝ} {C0 a : ℝ} (h : ScaleHyp s s1 s2 s3 C0) {n : ℕ} (hn : 2 ≤ (n : ℝ))
    (ha : |a - n| ≤ 1 / 2) :
    |Real.cos (2 * π * ((s n - s a) / s1 n)) - Real.cos (2 * π * a)| ≤ π * C0 * (1 + Real.exp C0) / (2 * n) := by
  have hv := vs_offset h hn ha
  have hc : Real.cos (2 * π * ((s n - s a) / s1 n)) = Real.cos (2 * π * (-((s n - s a) / s1 n))) := by
    rw [mul_neg, Real.cos_neg]
  have hc2 : Real.cos (2 * π * a) = Real.cos (2 * π * (a - n)) := by
    rw [← Real.cos_sub_nat_mul_two_pi (2 * π * a) n]; congr 1; ring
  rw [hc, hc2]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have e : |2 * π * (-((s n - s a) / s1 n)) - 2 * π * (a - n)| = 2 * π * |(s n - s a) / s1 n + (a - n)| := by
    rw [show 2 * π * (-((s n - s a) / s1 n)) - 2 * π * (a - n) = -(2 * π * ((s n - s a) / s1 n + (a - n))) by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [e]
  have hnp : (0 : ℝ) < n := by linarith
  calc 2 * π * |(s n - s a) / s1 n + (a - n)| ≤ 2 * π * (C0 * (1 + Real.exp C0) / (4 * n)) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = π * C0 * (1 + Real.exp C0) / (2 * n) := by field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.vs_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vs_phase

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
