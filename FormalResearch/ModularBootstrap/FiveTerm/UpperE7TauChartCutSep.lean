module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Separation of the equal-count cut

A small model count mismatch keeps the model cut to the right of the parameter
window. The one-sided estimate follows by factoring the three-halves power
as the product of the argument and its square root.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

private lemma rpow_three_halves_as_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_one]

/-- `ctu:tip-kernel` (1), model cut. A count mismatch bounded by `C / c` and a fixed
positive lower bound `B` for `b` put the model cut `A` at most `min (m / 2) (B / 2)`
to the left of `b`. Thus the model correction stays separated from every `t ≤ b - m`
and stays in the positive chart. -/
theorem model_cut_separated {k B m C : ℝ} (hk : 0 < k) (hB : 0 < B) (hm : 0 < m)
    (hC : 0 ≤ C) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ A b : ℝ, 0 ≤ A → B ≤ b →
      |2 * (c * k) * (A ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ))| ≤ C / c →
      b - min (m / 2) (B / 2) ≤ A := by
  let d := min (m / 2) (B / 2)
  have hd : 0 < d := lt_min (half_pos hm) (half_pos hB)
  have hs : 0 < √B := Real.sqrt_pos.mpr hB
  have hden : 0 < 2 * k * (d * √B) := by positivity
  refine ⟨max 1 (C / (2 * k * (d * √B))), le_max_left _ _, ?_⟩
  intro c hc A b hA hb hcount
  have hc₁ : 1 ≤ c := (le_max_left _ _).trans hc
  have hc₀ : 0 < c := zero_lt_one.trans_le hc₁
  have hupper : C / c ≤ 2 * (c * k) * (d * √B) := by
    calc
      C / c ≤ C := div_le_self hC hc₁
      _ ≤ c * (2 * k * (d * √B)) :=
        (div_le_iff₀ hden).mp ((le_max_right _ _).trans hc)
      _ = 2 * (c * k) * (d * √B) := by ring
  change b - d ≤ A
  by_contra! h
  have hAb : A ≤ b := by linarith only [h, hd]
  have hgap : d < b - A := by linarith only [h]
  have hb₀ : 0 ≤ b := hB.le.trans hb
  have hlower : (b - A) * √B ≤ b ^ (3 / 2 : ℝ) - A ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves_as_mul_sqrt hb₀, rpow_three_halves_as_mul_sqrt hA]
    calc
      (b - A) * √B ≤ (b - A) * √b :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (sub_nonneg.mpr hAb)
      _ = b * √b - A * √b := by ring
      _ ≤ b * √b - A * √A :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAb) hA) _
  have hstrict : d * √B < b ^ (3 / 2 : ℝ) - A ^ (3 / 2 : ℝ) :=
    (mul_lt_mul_of_pos_right hgap hs).trans_le hlower
  have hcontra : 2 * (c * k) * (d * √B) < C / c := by
    calc
      2 * (c * k) * (d * √B) < 2 * (c * k) * (b ^ (3 / 2 : ℝ) - A ^ (3 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_left hstrict (by positivity)
      _ = -(2 * (c * k) * (A ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ))) := by ring
      _ ≤ |2 * (c * k) * (A ^ (3 / 2 : ℝ) - b ^ (3 / 2 : ℝ))| := neg_le_abs _
      _ ≤ C / c := hcount
  exact (not_lt_of_ge hupper) hcontra

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.model_cut_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_cut_separated

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
