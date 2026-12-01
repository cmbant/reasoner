module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogSplit

/-!
# FIVE-U package E6, step S8 (N1b): index bookkeeping for the width-correction series

`tau_split`: `∑'_k τ(k+2) = ∑_{[klow, n-j-1]} τ + ∑_{[n-j, n+j]} τ + ∑'_m τ(n+j+1+m)` when `τ = 0` below `klow`;
`hole_reindex`: `∑_{k=n-j}^{n+j} f k = f n + ∑_{m=1}^{j} (f(n+m) + f(n-m))`.  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma hole_reindex (f : ℕ → ℝ) (n : ℕ) : ∀ j : ℕ, j ≤ n →
    ∑ k ∈ Finset.Icc (n - j) (n + j), f k = f n + ∑ m ∈ Finset.Icc 1 j, (f (n + m) + f (n - m)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have e : Finset.Icc (n - (j + 1)) (n + (j + 1)) =
        insert (n - (j + 1)) (insert (n + (j + 1)) (Finset.Icc (n - j) (n + j))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : n + (j + 1) ∉ Finset.Icc (n - j) (n + j) := by simp only [Finset.mem_Icc]; omega
    have h2 : n - (j + 1) ∉ insert (n + (j + 1)) (Finset.Icc (n - j) (n + j)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [e, Finset.sum_insert h2, Finset.sum_insert h1, h, Finset.sum_Icc_succ_top (by omega)]
    ring

lemma Icc_split3 (g : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (hbc : b ≤ c + 1) :
    ∑ k ∈ Finset.Icc a c, g k = ∑ k ∈ Finset.Icc a (b - 1), g k + ∑ k ∈ Finset.Icc b c, g k := by
  rw [show Finset.Icc a c = Finset.Ico a (c + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    show Finset.Icc a (b - 1) = Finset.Ico a b by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    show Finset.Icc b c = Finset.Ico b (c + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_consecutive _ hab hbc]

lemma tau_split {τ : ℕ → ℝ} (hτ : Summable fun k : ℕ => τ (k + 2)) {n j klow : ℕ} (hk2 : 2 ≤ klow)
    (hkn : klow ≤ n - j) (hjn : j + 1 ≤ n) (hz : ∀ k, 2 ≤ k → k < klow → τ k = 0) :
    ∑' k : ℕ, τ (k + 2) = ∑ k ∈ Finset.Icc klow (n - j - 1), τ k + ∑ k ∈ Finset.Icc (n - j) (n + j), τ k +
      ∑' m : ℕ, τ (n + j + 1 + m) := by
  have h1 := tsum_shift_split hτ (M := n + j) (by omega)
  have h2 := Icc_split3 τ (a := 2) (b := klow) (c := n + j) hk2 (by omega) (by omega)
  have h3 := Icc_split3 τ (a := klow) (b := n - j) (c := n + j) hkn (by omega) (by omega)
  have h4 : ∑ k ∈ Finset.Icc 2 (klow - 1), τ k = 0 :=
    Finset.sum_eq_zero (fun k hk => hz k (by simp only [Finset.mem_Icc] at hk; omega) (by simp only [Finset.mem_Icc] at hk; omega))
  rw [h1, h2, h4, zero_add, h3]

lemma tau_split' {τ : ℕ → ℝ} (hτ : Summable fun k : ℕ => τ (k + 2)) {n j klow : ℕ} (hk2 : 2 ≤ klow)
    (hkn : klow ≤ n - j) (hjn : j + 1 ≤ n) :
    ∑' k : ℕ, τ (k + 2) = ∑ k ∈ Finset.Icc 2 (klow - 1), τ k + ∑ k ∈ Finset.Icc klow (n - j - 1), τ k +
      ∑ k ∈ Finset.Icc (n - j) (n + j), τ k + ∑' m : ℕ, τ (n + j + 1 + m) := by
  have h1 := tsum_shift_split hτ (M := n + j) (by omega)
  have h2 := Icc_split3 τ (a := 2) (b := klow) (c := n + j) hk2 (by omega) (by omega)
  have h3 := Icc_split3 τ (a := klow) (b := n - j) (c := n + j) hkn (by omega) (by omega)
  rw [h1, h2, h3]; ring

lemma log_ratio_close {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a - b| ≤ δ * b) (hδ : δ ≤ 1 / 2) :
    |Real.log a - Real.log b| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := by
    have := (abs_nonneg (a - b)).trans h
    by_contra hneg
    push Not at hneg
    nlinarith only [this, hneg, hb]
  have h1 := abs_le.mp h
  have e1 : Real.log a - Real.log b = Real.log (a / b) := (Real.log_div ha.ne' hb.ne').symm
  have e2 : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hab : 0 < a / b := div_pos ha hb
  have hba : 0 < b / a := div_pos hb ha
  have c1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos hab
  have c2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hba
  have d1 : a / b - 1 ≤ δ := by
    rw [div_sub_one hb.ne', div_le_iff₀ hb]; linarith
  have d2 : b / a - 1 ≤ 2 * δ := by
    rw [div_sub_one ha.ne', div_le_iff₀ ha]
    nlinarith only [h1.1, h1.2, hb, hδ, hδ0]
  rw [abs_le]
  constructor
  · have : Real.log b - Real.log a ≤ 2 * δ := by rw [e2]; linarith
    linarith
  · have : Real.log a - Real.log b ≤ δ := by rw [e1]; linarith
    linarith

lemma tau_pt {L F e d S Cq : ℝ} (hCq : 0 ≤ Cq) (hd : d ≠ 0)
    (h : |L - 2 * F - Real.log (1 + e ^ 2 / d ^ 2)| ≤ Cq * (e ^ 2 / (1 + d ^ 2))) (he : e ^ 2 ≤ 16 * S ^ 2) :
    |L - 2 * F| ≤ (1 + Cq) * 16 * (S ^ 2 / d ^ 2) := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hu : 0 ≤ e ^ 2 / d ^ 2 := by positivity
  have hl : Real.log (1 + e ^ 2 / d ^ 2) ≤ e ^ 2 / d ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + e ^ 2 / d ^ 2 by positivity); linarith
  have hl0 : 0 ≤ Real.log (1 + e ^ 2 / d ^ 2) := Real.log_nonneg (by linarith)
  have h1 : e ^ 2 / (1 + d ^ 2) ≤ e ^ 2 / d ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hd2 (by linarith)
  have h2 : e ^ 2 / d ^ 2 ≤ 16 * (S ^ 2 / d ^ 2) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right he hd2.le
  have h3 := abs_le.mp h
  have h4 : Cq * (e ^ 2 / (1 + d ^ 2)) ≤ Cq * (16 * (S ^ 2 / d ^ 2)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) hCq
  rw [abs_le]
  constructor <;> nlinarith only [h3.1, h3.2, hl, hl0, h2, h4]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
