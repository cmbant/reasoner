module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Euler

/-!
# FIVE-U package E8, part 43: algebra of the comb sum (step C5.3, 1)

Three elementary facts used by the comb lemma `comb_log`: `∑_{m ≤ M} 1/m² ≤ 2`; the equispaced comb
`∑_{m=1}^M 2 log(1 + W/m²) = 2 log P_M(√W)` and the Euler gap `0 ≤ 2 log(sinh(π t)/(π t)) - 2 log P_M ≤ 2t²/M`
(`M ≥ 1`), `0 ≤ log(sinh(π t)/(π t)) ≤ 2 t²`; and the splitting of `∑_{k ∈ [2,L] \ {n}}` into the `2M` sites
`n ± m` and the rest.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

lemma sum_inv_sq_le_two (M : ℕ) : ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 ≤ 2 := by
  have key : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      push_cast
      have h1 : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hk0])
      linarith only [ih, h1]
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; simp
  · have h3 := key M h
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith only [h3, this]

lemma sum_log_eulerP (W : ℝ) (hW : 0 ≤ W) (M : ℕ) :
    ∑ m ∈ Icc 1 M, Real.log (1 + W / (m : ℝ) ^ 2) = Real.log (eulerP (Real.sqrt W) M) := by
  induction M with
  | zero => simp [eulerP]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ih, eulerP_succ, Real.log_mul (by linarith only [eulerP_ge_one (Real.sqrt W) k])
      (by have : 0 ≤ Real.sqrt W ^ 2 / ((k : ℝ) + 1) ^ 2 := by positivity
          linarith only [this]), Real.sq_sqrt hW]
    push_cast
    ring

/-- The Euler gap: for `t > 0`, `0 ≤ log(sinh(π t)/(π t)) - log P_M ≤ t²/M` (`M ≥ 1`) and `log(sinh/(π t)) ≤ 2 t²`. -/
lemma euler_log_gap (t : ℝ) (ht : 0 < t) {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ Real.log (Real.sinh (π * t) / (π * t)) - Real.log (eulerP t M) ∧
      Real.log (Real.sinh (π * t) / (π * t)) - Real.log (eulerP t M) ≤ t ^ 2 / M := by
  obtain ⟨h1, h2⟩ := euler_sinh_bounds t ht hM
  have hP : 0 < eulerP t M := by linarith only [eulerP_ge_one t M]
  have hS : 0 < Real.sinh (π * t) / (π * t) := lt_of_lt_of_le hP h1
  constructor
  · have := Real.log_le_log hP h1
    linarith only [this]
  · have := Real.log_le_log hS h2
    rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith only [this]

lemma euler_log_le (t : ℝ) (ht : 0 < t) :
    0 ≤ Real.log (Real.sinh (π * t) / (π * t)) ∧ Real.log (Real.sinh (π * t) / (π * t)) ≤ 2 * t ^ 2 := by
  have g := euler_log_gap t ht (M := 1) le_rfl
  have e1 : eulerP t 1 = 1 + t ^ 2 := by simp [eulerP]
  have hl : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t ^ 2 by positivity)
    linarith only [this]
  have h0 : 0 ≤ Real.log (eulerP t 1) := Real.log_nonneg (eulerP_ge_one t 1)
  rw [e1] at g h0
  simp only [Nat.cast_one, div_one] at g
  constructor <;> linarith only [g.1, g.2, hl, h0]

/-- Splitting `∑_{k ∈ [2,L] \ {n}}` into the sites `n ± m` (`1 ≤ m ≤ M`) and the rest (`2 ≤ n - M`, `n + M ≤ L`). -/
lemma sum_erase_split (f : ℕ → ℝ) {n M L : ℕ} (h1 : 2 ≤ n - M) (h2 : n + M ≤ L) (hM : M ≤ n) :
    ∑ k ∈ (Icc 2 L).erase n, f k = ∑ m ∈ Icc 1 M, (f (n + m) + f (n - m)) +
      ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)), f k := by
  rw [← sum_filter_add_sum_filter_not ((Icc 2 L).erase n) (fun k => n ≤ k + M ∧ k ≤ n + M)]
  congr 1
  have hA : ((Icc 2 L).erase n).filter (fun k => n ≤ k + M ∧ k ≤ n + M) =
      (Icc 1 M).image (fun m => n + m) ∪ (Icc 1 M).image (fun m => n - m) := by
    ext k
    simp only [mem_filter, mem_erase, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hkn, hk2, hkL⟩, hk3, hk4⟩
      by_cases hk : n < k
      · exact Or.inl ⟨k - n, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨n - k, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  rw [hA, sum_union, sum_image, sum_image, sum_add_distrib]
  · intro a ha b hb h
    simp only [mem_coe, mem_Icc] at ha hb
    simp only at h; omega
  · intro a _ b _ h; simpa using h
  · rw [disjoint_left]
    intro k hk hk'
    simp only [mem_image, mem_Icc] at hk hk'
    obtain ⟨m, hm, rfl⟩ := hk
    obtain ⟨m', hm', h⟩ := hk'
    omega

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
