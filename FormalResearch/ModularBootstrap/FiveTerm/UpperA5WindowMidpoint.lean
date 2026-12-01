module

public import FormalResearch.ModularBootstrap.Upper.Holes.Peano
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAlg

/-! The midpoint estimate on the Airy index interval, with the two end half-cells. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint

open FormalResearch.ModularBootstrap.Upper.Holes

/-- An inverse-square curvature bound gives a midpoint error independent of
the number of cells. Only cells contained in the integration interval use a
second derivative. -/
theorem window_midpoint_sum {N : ℕ} {B : ℝ} {f f' f'' : ℝ → ℝ} (hN : 2 ≤ N) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf'' : ContinuousOn f'' (Icc 1 (N : ℝ)))
    (hb : ∀ t ∈ Icc 1 (N : ℝ), |f t| ≤ B ∧ |f'' t| ≤ B / t ^ 2) :
    |(∑ n ∈ Finset.Icc 2 N, f n) - ∫ t in (1 : ℝ)..(N : ℝ), f t| ≤ 3 * B := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont : ContinuousOn f (Icc 1 (N : ℝ)) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hcells (n : ℕ) (hn : n ∈ Finset.Ico 2 N) :
      Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ⊆ Icc 1 (N : ℝ) := by
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hn
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hnN)
    rw [Nat.cast_add, Nat.cast_one] at hn1
    exact Icc_subset_Icc (by linarith only [hn2r]) (by linarith only [hn1])
  have hcub (n : ℕ) (hn : n ∈ Finset.Ico 2 N) :
      |f n - ∫ t in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), f t| ≤
        B / 6 * (1 / (n : ℝ) ^ 2) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hn0 : 0 < (n : ℝ) := by linarith only [hn2]
    have hbound : ∀ t ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), |f'' t| ≤ 4 * B / (n : ℝ) ^ 2 := by
      intro t ht
      have ht0 : 0 < t := by linarith only [hn2, ht.1]
      have ht1 : (n : ℝ) / 2 ≤ t := by linarith only [hn2, ht.1]
      have ht2 := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) / 2) ht1 2
      calc
        _ ≤ B / t ^ 2 := (hb t (hcells n hn ht)).2
        _ ≤ B / ((n : ℝ) / 2) ^ 2 := div_le_div_of_nonneg_left hB (by positivity) ht2
        _ = _ := by ring
    have hge := midpoint_peano_ge
      (fun t ht => hf t (hcells n hn ht)) (fun t ht => hf' t (hcells n hn ht)) (hf''.mono (hcells n hn))
      (fun t ht => ((abs_le.mp (hbound t ht)).2))
    have hle := midpoint_peano_le
      (fun t ht => hf t (hcells n hn ht)) (fun t ht => hf' t (hcells n hn ht)) (hf''.mono (hcells n hn))
      (fun t ht => neg_le.mpr (abs_le.mp (hbound t ht)).1)
    rw [show B / 6 * (1 / (n : ℝ) ^ 2) = (1 / 24 : ℝ) * (4 * B / (n : ℝ) ^ 2) by ring]
    exact abs_le.mpr ⟨by linarith only [hge], hle⟩
  have hsi (a b : ℝ) (hab : a ≤ b) (h1 : 1 ≤ a) (h2 : b ≤ (N : ℝ)) : IntervalIntegrable f volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc h1 h2)).intervalIntegrable
  let edges (n : ℕ) := (n : ℝ) - 1 / 2
  have hsInt := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := f) (μ := volume) (a := edges) hN (fun n hn => by
      have e : edges (n + 1) = (n : ℝ) + 1 / 2 := by simp only [edges, Nat.cast_add, Nat.cast_one]; ring
      rw [e]
      refine (hcont.mono ?_).intervalIntegrable
      rw [uIcc_of_le (by dsimp only [edges]; linarith)]
      exact hcells n (Finset.mem_Ico.mpr hn))
  simp only [edges, Nat.cast_add, Nat.cast_one] at hsInt
  simp_rw [show ∀ n : ℕ, (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by intro; ring] at hsInt
  norm_num at hsInt
  have hsum : |(∑ n ∈ Finset.Ico 2 N, f n) -
      ∫ t in (3 / 2 : ℝ)..((N : ℝ) - 1 / 2), f t| ≤ B / 3 := by
    rw [← hsInt, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ Finset.Ico 2 N, |f n - ∫ t in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), f t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico 2 N, B / 6 * (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum hcub
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hsub : Finset.Ico 2 N ⊆ Finset.Icc 1 N := fun n hn =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega, (Finset.mem_Ico.mp hn).2.le⟩
        have hpow := (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => by positivity : ∀ n ∈ Finset.Icc 1 N, n ∉ Finset.Ico 2 N →
            0 ≤ 1 / (n : ℝ) ^ 2)).trans (UpperE8.sum_inv_sq_le_two N)
        exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ B / 6)).trans_eq (by ring)
  have hend (a b : ℝ) (hab : a ≤ b) (h1 : 1 ≤ a) (h2 : b ≤ (N : ℝ)) :
      |∫ t in a..b, f t| ≤ B * (b - a) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact (hb t ⟨h1.trans ht.1.le, ht.2.trans h2⟩).1
  have hlo := hend 1 (3 / 2) (by norm_num) le_rfl (by linarith only [hNr])
  have hhi := hend ((N : ℝ) - 1 / 2) (N : ℝ) (by linarith) (by linarith only [hNr]) le_rfl
  have hmid : (3 / 2 : ℝ) ≤ (N : ℝ) - 1 / 2 := by linarith only [hNr]
  have he := integral_add_adjacent_intervals (hsi 1 (3 / 2) (by norm_num) le_rfl (by linarith only [hNr]))
    (hsi (3 / 2) ((N : ℝ) - 1 / 2) hmid (by norm_num) (by linarith))
  have he' := integral_add_adjacent_intervals (hsi 1 ((N : ℝ) - 1 / 2)
    (by linarith only [hNr]) le_rfl (by linarith))
    (hsi ((N : ℝ) - 1 / 2) (N : ℝ) (by linarith) (by linarith only [hNr]) le_rfl)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hN, ← he', ← he]
  have hNval := (hb (N : ℝ) ⟨by linarith only [hNr], le_rfl⟩).1
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hB, (abs_le.mp hsum).1, (abs_le.mp hNval).1, (abs_le.mp hlo).2, (abs_le.mp hhi).2]
  · linarith only [hB, (abs_le.mp hsum).2, (abs_le.mp hNval).2, (abs_le.mp hlo).1, (abs_le.mp hhi).1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint.window_midpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_midpoint_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint
