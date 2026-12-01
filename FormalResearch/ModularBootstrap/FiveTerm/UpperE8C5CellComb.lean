module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAiry
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Far
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellAux

/-!
# FIVE-U package E8, part 93: the comb of a cell `n ≤ N` (step C5.3 (3))

`comb_cell_low`: `comb_airy` with window `M = ⌊n/3⌋` and `L = 2N`, for `n ≤ N`.  The weight is exact (`w_k = ε_k²`) on the
sites `n - M ≤ k ≤ N` and `|ε_k² - w_k| ≤ J_b σ²` for `k > N` (`σ = κ s_Ai'(n)`), so only the sites `n + m > N`, i.e.
`m ≥ N - n + 1`, contribute to the jump sum: `∑ J_m/m² ≤ 2 J_b/(N - n + 1)` (`inv_sq_tail_le`).  The far sites are bounded by
`far_airy_sum_le` with `ε_k² ≤ A`.  Result: `|log comb - 2 log S(√W)| ≤ C (W_b/n + 2 J_b/(N-n+1)) + 12 W_b/n + 11 A n^{-1/3}`.
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.Special

theorem comb_cell_low {C0 c0 : ℝ} (hC0 : 400000 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (w w1 w2 : ℝ → ℝ) (ε : ℕ → ℝ), WeightHyp w w1 w2 C0 →
      ∀ (n N n0 : ℕ) (Wb Jb J0 A : ℝ), n1 ≤ (n : ℝ) → n ≤ N → n0 < n → 0 ≤ Jb → 0 ≤ J0 →
        w n / (kappaComb * airySite1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        (∀ k : ℕ, n0 < k → n - n / 3 ≤ k → k ≤ N → w k = ε k ^ 2) →
        (∀ k : ℕ, k ≤ n0 → n - n / 3 ≤ k → |ε k ^ 2 - w k| ≤ J0 * (kappaComb * airySite1 n) ^ 2) →
        (∀ k : ℕ, N < k → k ≤ n + n / 3 → |ε k ^ 2 - w k| ≤ Jb * (kappaComb * airySite1 n) ^ 2) →
        (∀ k : ℕ, ε k ^ 2 ≤ A) →
        |∑ k ∈ (Icc 2 (2 * N)).erase n, Real.log (1 + ε k ^ 2 / (airyZero n - airyZero k) ^ 2) -
            2 * Real.log (Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) /
              (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)))| ≤
          C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) + 12 * Wb / n +
            11 * A * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C, n1, hC, h⟩ := comb_airy (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C, max n1 4, hC, fun w w1 w2 ε hw n N n0 Wb Jb J0 A hn hnN hnn0 hJb hJ0 hW hWc hex hex0 hJ hA => ?_⟩
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  set M : ℕ := n / 3 with hM
  have hMn : 3 * M ≤ n := by omega
  have hMn' : n < 3 * (M + 1) := by omega
  have hM1 : (n : ℝ) / 3 ≤ (M : ℝ) + 1 := by
    have : (n : ℝ) < 3 * ((M : ℝ) + 1) := by exact_mod_cast hMn'
    linarith only [this]
  have hWb0 : 0 ≤ Wb := le_trans (div_nonneg (hw.pos n (by linarith only [hn4])).le (sq_nonneg _)) hW
  set Jf : ℕ → ℝ := fun m => (if N < n + m then Jb else 0) + (if n - m ≤ n0 then J0 else 0) with hJf
  have hJf0 : ∀ m ∈ Icc 1 M, 0 ≤ Jf m := fun m _ => by
    simp only [hJf]
    have h1 : 0 ≤ (if N < n + m then Jb else 0) := by split_ifs <;> linarith only [hJb]
    have h2 : 0 ≤ (if n - m ≤ n0 then J0 else 0) := by split_ifs <;> linarith only [hJ0]
    linarith only [h1, h2]
  have hσ2 : 0 ≤ (kappaComb * airySite1 n) ^ 2 := sq_nonneg _
  have hcomb := h w w1 w2 ε hw n M (2 * N) Wb Jf hn1 (by omega) (by omega) hW hWc hJf0 (fun m hm => by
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
        rw [show ((n + m : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) from rfl, this]; simp only [sub_self, abs_zero]
        linarith only [hiL, hiR]
    · by_cases hm' : n - m ≤ n0
      · have := hex0 (n - m) hm' (by omega)
        simp only [hm', ite_true] at hiL ⊢
        linarith only [this, hiR]
      · have := hex (n - m) (by omega) (by omega) (by omega)
        rw [this]; simp only [sub_self, abs_zero]
        linarith only [hiL, hiR])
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
  -- the far sum
  have hfar := far_airy_sum_le n M (2 * N) (by omega) (f := fun k => ε k ^ 2) (A := A)
    (fun k => sq_nonneg _) hA
  have hpow : 6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) + 8 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤
      34 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    have hq : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
    have e1 : (n : ℝ) ^ (2 / 3 : ℝ) = n * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
    have h1 : 6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) ≤ 18 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [div_le_iff₀ (by positivity), e1]
      nlinarith only [hM1, hq, hn0, mul_pos hn0 hq]
    have h2 : ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      calc ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ ((n : ℝ) / 3) ^ (-(1 / 3) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM1 (by norm_num)
        _ = 3 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
            rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hn0.le, Real.inv_rpow (by norm_num),
              Real.rpow_neg (by norm_num), inv_inv]
        _ ≤ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hq.le
            calc (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 8 ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 2 := by
                  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have hA0 : 0 ≤ A := (sq_nonneg (ε 0)).trans (hA 0)
  have hfar' : ∑ k ∈ ((Icc 2 (2 * N)).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
      ε k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ 11 * A * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    refine hfar.trans ?_
    have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ A / 3.24)
    have h34 : A / 3.24 * (34 * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ 11 * A * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
      have hq : 0 ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
      rw [show (3.24 : ℝ) = 81 / 25 by norm_num]
      nlinarith only [mul_nonneg hA0 hq]
    linarith only [this, h34]
  -- the term 4 Wb/(M+1)
  have h4 : 4 * Wb / ((M : ℝ) + 1) ≤ 12 * Wb / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith only [hM1, hWb0]
  have hCs : C * (Wb / n + ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2) ≤
      C * (Wb / n + 2 * Jb / ((N : ℝ) - n + 1) + 2 * J0 / ((n : ℝ) - n0)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hsumJ]) hC
  linarith only [hcomb, hfar', h4, hCs]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_cell_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_cell_low

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
