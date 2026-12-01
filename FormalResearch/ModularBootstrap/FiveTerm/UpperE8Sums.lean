module

public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedDesignPhase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.PSeries

/-!
# FIVE-U package E8, part 19: elementary sums around the node `N` (for the circle estimate of `E8 (iv)`)

All sums run over `k ∈ [1, 2N]` with weights in `|k - N|`:

* `sum_dist_one`: `∑ 1/(1 + |k - N|) ≤ 2 (1 + log (2N))`;
* `sum_dist_two`: `∑ 1/(1 + |k - N|)² ≤ 4`;
* `sum_weighted`: `∑ k^{-p}/(1 + |k - N|) ≤ (2/(1-p) + 4) N^{-p} (1 + log (2N))` for `0 < p < 1`;
* `sum_tail_four_thirds`: the finite partial sums of `k^{-4/3}` over `k > 2N` are `≤ 3 (2N)^{-1/3}`.

Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.Upper.Ramped

/-- Reindexing about the node: `∑_{k=1}^{2N} F(|k - N|) ≤ 2 ∑_{j=0}^{N} F(j)`. -/
lemma sum_Icc_dist (N : ℕ) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ x → 0 ≤ F x) :
    ∑ k ∈ Icc 1 (2 * N), F |(k : ℝ) - N| ≤ 2 * ∑ j ∈ range (N + 1), F j := by
  classical
  set A : Finset ℕ := (range (N + 1)).image (fun j => N - j) with hA
  set B : Finset ℕ := (range (N + 1)).image (fun j => N + j) with hB
  have hsub : Icc 1 (2 * N) ⊆ A ∪ B := by
    intro k hk
    rw [mem_Icc] at hk
    rw [mem_union]
    by_cases hkN : k ≤ N
    · left
      rw [hA, mem_image]
      exact ⟨N - k, by rw [mem_range]; omega, by omega⟩
    · right
      rw [hB, mem_image]
      exact ⟨k - N, by rw [mem_range]; omega, by omega⟩
  have h1 : ∑ k ∈ Icc 1 (2 * N), F |(k : ℝ) - N| ≤ ∑ k ∈ A ∪ B, F |(k : ℝ) - N| :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _ (abs_nonneg _))
  have h2 : ∑ k ∈ A ∪ B, F |(k : ℝ) - N| ≤ ∑ k ∈ A, F |(k : ℝ) - N| + ∑ k ∈ B, F |(k : ℝ) - N| := by
    have := sum_union_inter (s₁ := A) (s₂ := B) (f := fun k : ℕ => F |(k : ℝ) - N|)
    have h3 : 0 ≤ ∑ k ∈ A ∩ B, F |(k : ℝ) - N| := sum_nonneg fun _ _ => hF _ (abs_nonneg _)
    linarith
  have hAs : ∑ k ∈ A, F |(k : ℝ) - N| = ∑ j ∈ range (N + 1), F j := by
    rw [hA, sum_image (fun a ha b hb h => by
      simp only [mem_coe, mem_range] at ha hb; omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    congr 1
    rw [Nat.cast_sub (by omega)]
    rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    ring
  have hBs : ∑ k ∈ B, F |(k : ℝ) - N| = ∑ j ∈ range (N + 1), F j := by
    rw [hB, sum_image (fun a ha b hb h => by
      simp only [mem_coe, mem_range] at ha hb; omega)]
    refine sum_congr rfl fun j hj => ?_
    congr 1
    push_cast
    rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    ring
  linarith

lemma harm_le' (L : ℕ) : ∑ m ∈ Icc 1 L, (1 / (m : ℝ)) ≤ 1 + Real.log L := by
  have := harmonic_le_one_add_log L
  rw [harmonic_eq_sum_Icc] at this
  have h2 : ((∑ i ∈ Icc 1 L, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ m ∈ Icc 1 L, (1 / (m : ℝ)) := by
    push_cast; simp
  rw [← h2]; exact_mod_cast this

lemma sum_range_inv_succ (N : ℕ) : ∑ j ∈ range (N + 1), 1 / (1 + (j : ℝ)) ≤ 1 + Real.log (N + 1 : ℕ) := by
  have h := harm_le' (N + 1)
  refine le_trans (le_of_eq ?_) h
  have hI : Icc 1 (N + 1) = Ico 1 (N + 1 + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [hI, range_eq_Ico, ← sum_Ico_add' (fun m : ℕ => 1 / (m : ℝ)) 0 (N + 1) 1]
  refine sum_congr rfl fun j _ => ?_
  push_cast; ring_nf

lemma sum_dist_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 (2 * N), 1 / (1 + |(k : ℝ) - N|) ≤ 2 * (1 + Real.log (2 * N)) := by
  have h := sum_Icc_dist N (fun x => 1 / (1 + x)) (fun x hx => by positivity)
  have h2 := sum_range_inv_succ N
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * N) := by
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  linarith

lemma sum_dist_two (N : ℕ) :
    ∑ k ∈ Icc 1 (2 * N), 1 / (1 + |(k : ℝ) - N|) ^ 2 ≤ 4 := by
  have h := sum_Icc_dist N (fun x => 1 / (1 + x) ^ 2) (fun x hx => by positivity)
  have h2 : ∑ j ∈ range (N + 1), 1 / (1 + (j : ℝ)) ^ 2 ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 2)
    refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
    have hI : Ioo 0 (N + 2) = Ico 1 (N + 1 + 1) := by ext x; simp only [mem_Ioo, mem_Ico]; omega
    rw [hI, range_eq_Ico, ← sum_Ico_add' (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) 0 (N + 1) 1]
    refine sum_congr rfl fun j _ => ?_
    push_cast; rw [one_div]; ring_nf
  linarith

lemma rpow_half_le {N : ℝ} (hN : 0 < N) {k : ℝ} (hk : N / 2 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    k ^ (-p) ≤ 2 * N ^ (-p) := by
  have h1 : k ^ (-p) ≤ (N / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hk (by linarith)
  have h2 : (N / 2) ^ (-p) = N ^ (-p) * 2 ^ p := by
    rw [Real.div_rpow hN.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have h3 : (2 : ℝ) ^ p ≤ 2 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ N ^ (-p) := Real.rpow_nonneg hN.le _
  rw [h2] at h1
  nlinarith only [h1, h3, h4]

lemma sum_weighted {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 (2 * N), (k : ℝ) ^ (-p) / (1 + |(k : ℝ) - N|) ≤
      (2 / (1 - p) + 4) * (N : ℝ) ^ (-p) * (1 + Real.log (2 * N)) := by
  classical
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hNp : 0 ≤ (N : ℝ) ^ (-p) := Real.rpow_nonneg hN0.le _
  rw [← sum_filter_add_sum_filter_not (Icc 1 (2 * N)) (fun k => 2 * k ≤ N)]
  have hA : ∑ k ∈ (Icc 1 (2 * N)).filter (fun k => 2 * k ≤ N), (k : ℝ) ^ (-p) / (1 + |(k : ℝ) - N|) ≤
      2 / (1 - p) * (N : ℝ) ^ (-p) := by
    have h1 : ∀ k ∈ (Icc 1 (2 * N)).filter (fun k => 2 * k ≤ N),
        (k : ℝ) ^ (-p) / (1 + |(k : ℝ) - N|) ≤ (k : ℝ) ^ (-p) * (2 / N) := by
      intro k hk
      rw [mem_filter, mem_Icc] at hk
      have hk2 : (2 : ℝ) * k ≤ N := by exact_mod_cast hk.2
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [abs_of_nonpos (by linarith)]
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk0.le _)
      rw [div_le_div_iff₀ (by linarith) hN0]
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    have h2 : ∑ k ∈ (Icc 1 (2 * N)).filter (fun k => 2 * k ≤ N), (k : ℝ) ^ (-p) ≤ ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-p) :=
      sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [mem_filter, mem_Icc] at hk; rw [mem_Icc]; omega)
        (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h3 := sum_Icc_rpow_neg_lt_one hp0 hp1 N
    have h4 : (N : ℝ) ^ (1 - p) = (N : ℝ) ^ (-p) * N := by
      rw [show (1 - p) = (-p) + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
    have h5 : ∑ k ∈ (Icc 1 (2 * N)).filter (fun k => 2 * k ≤ N), (k : ℝ) ^ (-p) ≤ (N : ℝ) ^ (-p) * N / (1 - p) := by
      rw [← h4]; exact h2.trans h3
    calc _ ≤ (N : ℝ) ^ (-p) * N / (1 - p) * (2 / N) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 2 / (1 - p) * (N : ℝ) ^ (-p) := by
        have : (1 - p) ≠ 0 := by linarith
        field_simp
  have hB : ∑ k ∈ (Icc 1 (2 * N)).filter (fun k => ¬ 2 * k ≤ N), (k : ℝ) ^ (-p) / (1 + |(k : ℝ) - N|) ≤
      4 * (N : ℝ) ^ (-p) * (1 + Real.log (2 * N)) := by
    have h1 : ∀ k ∈ (Icc 1 (2 * N)).filter (fun k => ¬ 2 * k ≤ N),
        (k : ℝ) ^ (-p) / (1 + |(k : ℝ) - N|) ≤ 2 * (N : ℝ) ^ (-p) * (1 / (1 + |(k : ℝ) - N|)) := by
      intro k hk
      rw [mem_filter] at hk
      have hk2 : (N : ℝ) / 2 ≤ k := by
        have : N < 2 * k := by omega
        have : (N : ℝ) < 2 * k := by exact_mod_cast this
        linarith
      have := rpow_half_le hN0 hk2 hp0 hp1
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 : ∑ k ∈ (Icc 1 (2 * N)).filter (fun k => ¬ 2 * k ≤ N), 1 / (1 + |(k : ℝ) - N|) ≤
        ∑ k ∈ Icc 1 (2 * N), 1 / (1 + |(k : ℝ) - N|) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => by positivity)
    have h3 := sum_dist_one hN
    nlinarith only [h2, h3, hNp]
  have hlog1 : 1 ≤ 1 + Real.log (2 * N) := by linarith
  have h2p : 0 ≤ 2 / (1 - p) := div_nonneg (by norm_num) (by linarith)
  calc _ ≤ 2 / (1 - p) * (N : ℝ) ^ (-p) + 4 * (N : ℝ) ^ (-p) * (1 + Real.log (2 * N)) := add_le_add hA hB
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hlog1 (mul_nonneg h2p hNp)]

/-- The finite partial sums of `k^{-4/3}` over `k > 2N`. -/
lemma sum_tail_four_thirds {N : ℕ} (hN : 1 ≤ N) (b : ℕ) :
    ∑ k ∈ Ioc (2 * N) b, (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) := by
  have h := sum_Ioc_rpow_neg_gt_one (p := 4 / 3) (by norm_num) (a := 2 * N) (by omega) b
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine h.trans ?_
  push_cast
  rw [show (1 : ℝ) - 4 / 3 = -(1 / 3) by norm_num, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]
  rw [Real.mul_rpow (by norm_num) hN0.le]
  have h2 : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h3 : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hN0.le _
  rw [div_eq_mul_inv, show ((1 / 3 : ℝ))⁻¹ = 3 by norm_num]
  nlinarith only [mul_le_mul_of_nonneg_right h2 h3]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
