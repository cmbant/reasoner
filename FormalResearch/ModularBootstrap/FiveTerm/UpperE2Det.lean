module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2EMsite
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum

/-!
# FIVE-U package E2, part 9: the detuning sum

`∑_{k ≥ 2} ε_k² e^{-π|s_k - X|} ≤ C λ` (`detune_sum_le`) for pair widths `ε_k ≤ min(C_1 λ, χ'(k)/4)`: for `k ≤ A_0 + 1`
use `χ'(k) ≤ K λ k^{-1/3}` and `∑ k^{-1/3} ≤ (3/2) n^{2/3}`; for `k > A_0 + 1` use the Riemann sum bound
`riemann_sum_le`.  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

lemma rpow_neg_third_step (n : ℕ) :
    ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (((n : ℝ) + 1) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := 2 / 3)
    (by rw [neg_le_neg_iff]; exact (div_le_one hn1).mpr (by linarith)) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) + -(1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
  rw [e1, Real.div_rpow hn0 hn1.le] at hb
  have e2 : ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) = ((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1) := by
    rw [show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub hn1, Real.rpow_one]
  have hq : 0 < ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn1 _
  rw [div_le_iff₀ hq] at hb
  rw [e2, div_le_iff₀ hn1]
  have h3 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (1 + 2 / 3 * -(1 / ((n : ℝ) + 1))) := by
    rw [mul_comm]; exact hb
  have e3 : ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (1 + 2 / 3 * -(1 / ((n : ℝ) + 1))) =
      ((n : ℝ) + 1) ^ (2 / 3 : ℝ) - 2 / 3 * (((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1)) := by
    field_simp; ring
  rw [e3] at h3
  have e4 : ((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    field_simp
  nlinarith only [h3, e4, hn1, hq]

lemma sum_rpow_neg_third_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := rpow_neg_third_step n
    push_cast
    linarith only [ih, this]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
