module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidProd
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellComb

/-!
# FIVE-U assembly A4: the point comb with the jump data of a cell `n_0 < n ≤ N`

`comb_prod_cell`: `comb_prod_pt` (curve cell, centre `n`) with the jump bookkeeping of `comb_cell_low`: the weight `w` equals `ε²`
on `(n_0, N]`, jumps `J_0` below `n_0` and `J_b` above `N`; then
`Eul(ς, W) · exp(-(C (W_b/n + 2J_b/(N-n+1) + 2J_0/(n-n_0)) + 12 W_b/n)) ≤ ∏_{k ∈ [2,2N]} (1 + ε_k²/(-v - a_k)²)`.
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.Special

theorem comb_prod_cell {C0 c0 : ℝ} (hC0 : 400000 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (w w1 w2 : ℝ → ℝ) (ε : ℕ → ℝ), WeightHyp w w1 w2 C0 →
      ∀ (n N n0 : ℕ) (Wb Jb J0 v : ℝ), n1 ≤ (n : ℝ) → n ≤ N → n0 < n → 0 ≤ Jb → 0 ≤ J0 →
        w n / (kappaComb * airySite1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        airySite ((n : ℝ) - 1 / 2) ≤ v / kappaComb → v / kappaComb ≤ airySite ((n : ℝ) + 1 / 2) →
        (∀ k : ℕ, n0 < k → n - n / 3 ≤ k → k ≤ N → w k = ε k ^ 2) →
        (∀ k : ℕ, k ≤ n0 → n - n / 3 ≤ k → |ε k ^ 2 - w k| ≤ J0 * (kappaComb * airySite1 n) ^ 2) →
        (∀ k : ℕ, N < k → k ≤ n + n / 3 → |ε k ^ 2 - w k| ≤ Jb * (kappaComb * airySite1 n) ^ 2) →
        ε n ^ 2 = w n →
        (∀ m : ℤ, (|airyZero n| - v) / (kappaComb * airySite1 n) ≠ m) →
        |(|airyZero n| - v) / (kappaComb * airySite1 n)| ≤ 3 / 4 →
        (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 *
          Real.exp (-(C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) + 12 * Wb / n)) ≤
        ∏ k ∈ Icc 2 (2 * N), (1 + ε k ^ 2 / (-v - airyZero k) ^ 2) := by
  obtain ⟨C, n1, hC, h⟩ := comb_prod_pt (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C, max n1 11, hC, fun w w1 w2 ε hw n N n0 Wb Jb J0 v hn hnN hnn0 hJb hJ0 hW hWc hx1 hx2 hex hex0 hJ hεn hςn
    hςb => ?_⟩
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn11 : (11 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn11' : 11 ≤ n := by exact_mod_cast hn11
  have hn0 : (0 : ℝ) < n := by linarith only [hn11]
  set M : ℕ := n / 3 with hM
  have hMn' : n < 3 * (M + 1) := by omega
  have hM1 : (n : ℝ) / 3 ≤ (M : ℝ) + 1 := by
    have : (n : ℝ) < 3 * ((M : ℝ) + 1) := by exact_mod_cast hMn'
    linarith only [this]
  have hWb0 : 0 ≤ Wb := le_trans (div_nonneg (hw.pos n (by linarith only [hn11])).le (sq_nonneg _)) hW
  set Jf : ℕ → ℝ := fun m => (if N < n + m then Jb else 0) + (if n - m ≤ n0 then J0 else 0) with hJf
  have hJf0 : ∀ m ∈ Icc 1 M, 0 ≤ Jf m := fun m _ => by
    simp only [hJf]
    have h1 : 0 ≤ (if N < n + m then Jb else 0) := by split_ifs <;> linarith only [hJb]
    have h2 : 0 ≤ (if n - m ≤ n0 then J0 else 0) := by split_ifs <;> linarith only [hJ0]
    linarith only [h1, h2]
  have hσ2 : 0 ≤ (kappaComb * airySite1 n) ^ 2 := sq_nonneg _
  have hcomb := h w w1 w2 ε hw n M (2 * N) Wb v Jf hn1 (by omega) (by omega) (by omega) hW hWc hx1 hx2 hJf0
    (fun m hm => by
    simp only [mem_Icc] at hm
    have hiL : (if n - m ≤ n0 then J0 else 0) * (kappaComb * airySite1 n) ^ 2 ≥ 0 := by
      split_ifs <;> [exact mul_nonneg hJ0 hσ2; simp]
    have hiR : (if N < n + m then Jb else 0) * (kappaComb * airySite1 n) ^ 2 ≥ 0 := by
      split_ifs <;> [exact mul_nonneg hJb hσ2; simp]
    have hsplit : Jf m * (kappaComb * airySite1 n) ^ 2 =
        (if N < n + m then Jb else 0) * (kappaComb * airySite1 n) ^ 2 +
          (if n - m ≤ n0 then J0 else 0) * (kappaComb * airySite1 n) ^ 2 := by
      simp only [hJf]; ring
    rw [hsplit]
    constructor
    · by_cases hm' : N < n + m
      · have := hJ (n + m) hm' (by omega)
        simp only [hm', ite_true] at hiR ⊢
        linarith only [this, hiL]
      · have := hex (n + m) (by omega) (by omega) (by omega)
        rw [this]; simp only [sub_self, abs_zero]
        linarith only [hiL, hiR]
    · by_cases hm' : n - m ≤ n0
      · have := hex0 (n - m) hm' (by omega)
        simp only [hm', ite_true] at hiL ⊢
        linarith only [this, hiR]
      · have := hex (n - m) (by omega) (by omega) (by omega)
        rw [this]; simp only [sub_self, abs_zero]
        linarith only [hiL, hiR]) hεn hςn hςb
  -- the jump sum
  have hsumJ : ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2 ≤
      2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0) := by
    have hsplit : ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2 =
        ∑ m ∈ Icc 1 M, (if N < n + m then Jb else 0) / (m : ℝ) ^ 2 +
          ∑ m ∈ Icc 1 M, (if n - m ≤ n0 then J0 else 0) / (m : ℝ) ^ 2 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_
      simp only [hJf]; ring
    have hR : ∑ m ∈ Icc 1 M, (if N < n + m then Jb else 0) / (m : ℝ) ^ 2 ≤
        2 * Jb / ((N : ℝ) - n + 1) := by
      have hsub : ∑ m ∈ Icc 1 M, (if N < n + m then Jb else 0) / (m : ℝ) ^ 2 ≤
          ∑ m ∈ Icc (N - n + 1) M, Jb * (1 / (m : ℝ) ^ 2) := by
        calc ∑ m ∈ Icc 1 M, (if N < n + m then Jb else 0) / (m : ℝ) ^ 2
            = ∑ m ∈ (Icc 1 M).filter (fun m => N < n + m), Jb * (1 / (m : ℝ) ^ 2) := by
              rw [sum_filter]
              refine sum_congr rfl fun m _ => ?_
              split_ifs <;> ring
          _ ≤ _ := by
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
              intro m hm
              simp only [mem_filter, mem_Icc] at hm ⊢
              omega
      refine hsub.trans ?_
      rw [← mul_sum]
      have h1 := inv_sq_tail_le (a := N - n + 1) (b := M) (by omega)
      have hcast : ((N - n + 1 : ℕ) : ℝ) = (N : ℝ) - n + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hnN]; push_cast; ring
      rw [hcast] at h1
      calc Jb * ∑ m ∈ Icc (N - n + 1) M, 1 / (m : ℝ) ^ 2 ≤ Jb * (2 / ((N : ℝ) - n + 1)) :=
            mul_le_mul_of_nonneg_left h1 hJb
        _ = _ := by ring
    have hL : ∑ m ∈ Icc 1 M, (if n - m ≤ n0 then J0 else 0) / (m : ℝ) ^ 2 ≤
        2 * J0 / ((n : ℝ) - n0) := by
      have hsub : ∑ m ∈ Icc 1 M, (if n - m ≤ n0 then J0 else 0) / (m : ℝ) ^ 2 ≤
          ∑ m ∈ Icc (n - n0) M, J0 * (1 / (m : ℝ) ^ 2) := by
        calc ∑ m ∈ Icc 1 M, (if n - m ≤ n0 then J0 else 0) / (m : ℝ) ^ 2
            = ∑ m ∈ (Icc 1 M).filter (fun m => n - m ≤ n0), J0 * (1 / (m : ℝ) ^ 2) := by
              rw [sum_filter]
              refine sum_congr rfl fun m _ => ?_
              split_ifs <;> ring
          _ ≤ _ := by
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
              intro m hm
              simp only [mem_filter, mem_Icc] at hm ⊢
              omega
      refine hsub.trans ?_
      rw [← mul_sum]
      have h1 := inv_sq_tail_le (a := n - n0) (b := M) (by omega)
      have hcast : ((n - n0 : ℕ) : ℝ) = (n : ℝ) - n0 := by
        rw [Nat.cast_sub hnn0.le]
      rw [hcast] at h1
      calc J0 * ∑ m ∈ Icc (n - n0) M, 1 / (m : ℝ) ^ 2 ≤ J0 * (2 / ((n : ℝ) - n0)) :=
            mul_le_mul_of_nonneg_left h1 hJ0
        _ = _ := by ring
    rw [hsplit]; linarith only [hR, hL]
  -- `2 W/(M - 3/4) ≤ 12 Wb/n`
  have hW0 : 0 ≤ w n / (kappaComb * airySite1 n) ^ 2 := div_nonneg (hw.pos n (by linarith only [hn11])).le (sq_nonneg _)
  have hMge : (n : ℝ) / 6 ≤ (M : ℝ) - 3 / 4 := by
    have h3 : 3 * M ≤ n := by omega
    have : (n : ℝ) < 3 * ((M : ℝ) + 1) := by exact_mod_cast hMn'
    have h4 : (11 : ℝ) ≤ n := hn11
    linarith only [this, h4]
  have hdiv : 2 * (w n / (kappaComb * airySite1 n) ^ 2) / ((M : ℝ) - 3 / 4) ≤ 12 * Wb / n := by
    rw [div_le_div_iff₀ (by linarith only [hMge, hn0]) hn0]
    have h1 : (n : ℝ) ≤ 6 * ((M : ℝ) - 3 / 4) := by linarith only [hMge]
    nlinarith only [mul_le_mul_of_nonneg_right hW hn0.le, mul_le_mul_of_nonneg_left h1 hWb0]
  have hsum0 : 0 ≤ ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2 :=
    sum_nonneg fun m hm => div_nonneg (hJf0 m hm) (by positivity)
  set Eul := (Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 +
            Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) ^ 2) /
            Real.sin (π * ((|airyZero n| - v) / (kappaComb * airySite1 n))) ^ 2 with hEul
  have hEul0 : 0 ≤ Eul := by rw [hEul]; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hEul0) hcomb
  have := mul_le_mul_of_nonneg_left hsumJ hC
  have e : C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) =
      C * (Wb / n) + C * (2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) := by ring
  have e2 : C * (Wb / n + ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2) =
      C * (Wb / n) + C * ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2 := by ring
  have e3 : 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0) =
      2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0) := rfl
  have e4 : C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) =
      C * (Wb / n + (2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0))) := by ring
  have key : C * (Wb / n + ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2) ≤
      C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) := by
    rw [e4]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsumJ) hC
  have hmain : C * (Wb / n + ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2) +
      2 * (w n / (kappaComb * airySite1 n) ^ 2) / ((M : ℝ) - 3 / 4) ≤
      C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) + 12 * Wb / n := by
    linarith only [key, hdiv]
  linarith only [hmain]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_prod_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_prod_cell

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
