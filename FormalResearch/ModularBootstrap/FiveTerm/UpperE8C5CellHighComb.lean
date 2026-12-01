module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellComb

/-!
# FIVE-U package E8, part 95: the comb of a cell `N < n ≤ 2N - 1` (step C5.3 (3))

`comb_cell_high`: `comb_airy` with `L = 2N` and the window `M = min(⌊n/3⌋, 2N - n)`.  The weight `w` is `ε_k²`-close on the whole window:
`|ε_k² - w_k| ≤ J_h σ²` for `k > N`, and `≤ (J_h + J_t) σ²` for the left sites `N/2 < k ≤ N`; the latter have `m = n - k ≥ n - N`, so
`∑ J_m/m² ≤ 2 J_h + 2 J_t/(n - N)`.  The terms from the window size are `4 W_b/(M+1) ≤ 12 W_b/n + 4 W_b/(2N - n + 1)`; the far sum is
bounded by `11 A n^{-1/3} + 5 A n^{2/3}/(2N - n + 1)`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.Special

theorem comb_cell_high {C0 c0 : ℝ} (hC0 : 400000 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (w w1 w2 : ℝ → ℝ) (ε : ℕ → ℝ), WeightHyp w w1 w2 C0 →
      ∀ (n N : ℕ) (Wb Jh Jt A : ℝ), n1 ≤ (n : ℝ) → N < n → n + 1 ≤ 2 * N → 0 ≤ Jh → 0 ≤ Jt →
        w n / (kappaComb * airySite1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        (∀ k : ℕ, N < k → k ≤ 2 * N → k ≤ n + n / 3 →
          |ε k ^ 2 - w k| ≤ Jh * (kappaComb * airySite1 n) ^ 2) →
        (∀ k : ℕ, N < 2 * k → k ≤ N → n - n / 3 ≤ k →
          |ε k ^ 2 - w k| ≤ (Jh + Jt) * (kappaComb * airySite1 n) ^ 2) →
        (∀ k : ℕ, ε k ^ 2 ≤ A) →
        |∑ k ∈ (Icc 2 (2 * N)).erase n, Real.log (1 + ε k ^ 2 / (airyZero n - airyZero k) ^ 2) -
            2 * Real.log (Real.sinh (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)) /
              (π * Real.sqrt (w n / (kappaComb * airySite1 n) ^ 2)))| ≤
          C * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - N)) + 12 * Wb / n + 4 * Wb / (2 * (N : ℝ) - n + 1) +
            11 * A * (n : ℝ) ^ (-(1 / 3) : ℝ) + 5 * A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1) := by
  obtain ⟨C, n1, hC, h⟩ := comb_airy (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C, max n1 4, hC, fun w w1 w2 ε hw n N Wb Jh Jt A hn hNn hnN hJh hJt hW hWc hJ1 hJ2 hA => ?_⟩
  have hn1 : n1 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn4 : (4 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  set M : ℕ := min (n / 3) (2 * N - n) with hM
  have hM1' : M ≤ n / 3 := min_le_left _ _
  have hM2' : M ≤ 2 * N - n := min_le_right _ _
  have hMn : 3 * M ≤ n := by omega
  have hnML : n + M ≤ 2 * N := by omega
  have hWb0 : 0 ≤ Wb := le_trans (div_nonneg (hw.pos n (by linarith only [hn4])).le (sq_nonneg _)) hW
  have hσ2 : 0 ≤ (kappaComb * airySite1 n) ^ 2 := sq_nonneg _
  set Jf : ℕ → ℝ := fun m => Jh + (if n - m ≤ N then Jt else 0) with hJf
  have hit : ∀ m, 0 ≤ (if n - m ≤ N then Jt else 0) := fun m => by split_ifs <;> linarith only [hJt]
  have hJf0 : ∀ m ∈ Icc 1 M, 0 ≤ Jf m := fun m _ => by
    simp only [hJf]; linarith only [hJh, hit m]
  have hcomb := h w w1 w2 ε hw n M (2 * N) Wb Jf hn1 (by omega) hnML hW hWc hJf0 (fun m hm => by
    simp only [mem_Icc] at hm
    have hsplit : Jf m * (kappaComb * airySite1 n) ^ 2 =
        Jh * (kappaComb * airySite1 n) ^ 2 + (if n - m ≤ N then Jt else 0) * (kappaComb * airySite1 n) ^ 2 := by
      simp only [hJf]; ring
    have hi : 0 ≤ (if n - m ≤ N then Jt else 0) * (kappaComb * airySite1 n) ^ 2 :=
      mul_nonneg (hit m) hσ2
    have hh : 0 ≤ Jh * (kappaComb * airySite1 n) ^ 2 := mul_nonneg hJh hσ2
    rw [hsplit]
    constructor
    · have := hJ1 (n + m) (by omega) (by omega) (by omega)
      linarith only [this, hi]
    · by_cases hm' : n - m ≤ N
      · have := hJ2 (n - m) (by omega) hm' (by omega)
        have e : (Jh + Jt) * (kappaComb * airySite1 n) ^ 2 =
            Jh * (kappaComb * airySite1 n) ^ 2 + Jt * (kappaComb * airySite1 n) ^ 2 := by ring
        simp only [hm', ite_true] at hi ⊢
        linarith only [this, e]
      · have := hJ1 (n - m) (by omega) (by omega) (by omega)
        linarith only [this, hi])
  -- the jump sum
  have hsumJ : ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2 ≤ 2 * Jh + 2 * Jt / ((n : ℝ) - N) := by
    have hsplit : ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2 =
        ∑ m ∈ Icc 1 M, Jh * (1 / (m : ℝ) ^ 2) +
          ∑ m ∈ Icc 1 M, (if n - m ≤ N then Jt else 0) / (m : ℝ) ^ 2 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_
      simp only [hJf]; ring
    have hR : ∑ m ∈ Icc 1 M, Jh * (1 / (m : ℝ) ^ 2) ≤ 2 * Jh := by
      rw [← mul_sum]
      have h1 := inv_sq_tail_le (a := 1) (b := M) le_rfl
      calc Jh * ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 ≤ Jh * (2 / ((1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hJh
        _ = 2 * Jh := by norm_num; ring
    have hL : ∑ m ∈ Icc 1 M, (if n - m ≤ N then Jt else 0) / (m : ℝ) ^ 2 ≤ 2 * Jt / ((n : ℝ) - N) := by
      have hsub : ∑ m ∈ Icc 1 M, (if n - m ≤ N then Jt else 0) / (m : ℝ) ^ 2 ≤
          ∑ m ∈ Icc (n - N) M, Jt * (1 / (m : ℝ) ^ 2) := by
        calc ∑ m ∈ Icc 1 M, (if n - m ≤ N then Jt else 0) / (m : ℝ) ^ 2
            = ∑ m ∈ (Icc 1 M).filter (fun m => n - m ≤ N), Jt * (1 / (m : ℝ) ^ 2) := by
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
      have h1 := inv_sq_tail_le (a := n - N) (b := M) (by omega)
      have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - N := by rw [Nat.cast_sub hNn.le]
      rw [hcast] at h1
      calc Jt * ∑ m ∈ Icc (n - N) M, 1 / (m : ℝ) ^ 2 ≤ Jt * (2 / ((n : ℝ) - N)) :=
            mul_le_mul_of_nonneg_left h1 hJt
        _ = _ := by ring
    rw [hsplit]; linarith only [hR, hL]
  -- the far sum
  have hfar := far_airy_sum_le n M (2 * N) (by omega) (f := fun k => ε k ^ 2) (A := A)
    (fun k => sq_nonneg _) hA
  have hA0 : 0 ≤ A := (sq_nonneg (ε 0)).trans (hA 0)
  have hq : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  have e1 : (n : ℝ) ^ (2 / 3 : ℝ) = n * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
  have hd0 : (0 : ℝ) < 2 * (N : ℝ) - n + 1 := by
    have : (n : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hnN
    linarith only [this]
  have hfar' : ∑ k ∈ ((Icc 2 (2 * N)).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
      ε k ^ 2 / (airyZero n - airyZero k) ^ 2 ≤
        11 * A * (n : ℝ) ^ (-(1 / 3) : ℝ) + 5 * A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1) := by
    refine hfar.trans ?_
    have hn23 : 0 ≤ A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1) :=
      div_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hn0.le _)) hd0.le
    have hq0 : 0 ≤ A * (n : ℝ) ^ (-(1 / 3) : ℝ) := mul_nonneg hA0 hq.le
    rcases le_total (n / 3) (2 * N - n) with hcase | hcase
    · -- `M = n/3`
      have hMe : M = n / 3 := by omega
      have hMn' : n < 3 * (M + 1) := by omega
      have hM1 : (n : ℝ) / 3 ≤ (M : ℝ) + 1 := by
        have : (n : ℝ) < 3 * ((M : ℝ) + 1) := by exact_mod_cast hMn'
        linarith only [this]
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
      have hpow : 6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) + 8 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤
          34 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by linarith only [h1, h2]
      have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ A / 3.24)
      have h34 : A / 3.24 * (34 * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤ 11 * A * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [show (3.24 : ℝ) = 81 / 25 by norm_num]
        nlinarith only [hq0]
      have h5 : 0 ≤ 5 * A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1) := by
        rw [mul_assoc]; positivity
      linarith only [this, h34, h5]
    · -- `M = 2N - n`
      have hMe : M = 2 * N - n := by omega
      have hMc : (M : ℝ) + 1 = 2 * (N : ℝ) - n + 1 := by
        rw [hMe, Nat.cast_sub (by omega)]; push_cast; ring
      have hMn1 : (M : ℝ) + 1 ≤ n := by
        have : M + 1 ≤ n := by omega
        exact_mod_cast this
      have hM0 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) M; linarith only [this]
      -- `(M+1)^{-1/3} ≤ n^{2/3}/(M+1)`
      have h2 : ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) := by
        have hm0 : (0 : ℝ) < (M : ℝ) + 1 := by linarith only [hM0]
        have e2 : ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) = ((M : ℝ) + 1) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) := by
          rw [eq_div_iff hm0.ne', ← Real.rpow_add_one hm0.ne']; congr 1; norm_num
        rw [e2]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hm0.le hMn1 (by norm_num)) hm0.le
      have hpow : 6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) + 8 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤
          14 * ((n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1)) := by
        have : 6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1)) := by ring
        linarith only [this, h2]
      have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ A / 3.24)
      have h34 : A / 3.24 * (14 * ((n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1))) ≤
          5 * A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1) := by
        rw [hMc, show (3.24 : ℝ) = 81 / 25 by norm_num]
        have e : A / (81 / 25) * (14 * ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1))) =
            (350 / 81) * (A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1)) := by ring
        rw [e]
        have : 5 * A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1) =
            5 * (A * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * (N : ℝ) - n + 1)) := by ring
        rw [this]
        nlinarith only [hn23]
      linarith only [this, h34, hq0]
  -- the window terms
  have h4 : 4 * Wb / ((M : ℝ) + 1) ≤ 12 * Wb / n + 4 * Wb / (2 * (N : ℝ) - n + 1) := by
    have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) M; linarith only [this]
    have h12 : 0 ≤ 12 * Wb / n := by positivity
    have h13 : 0 ≤ 4 * Wb / (2 * (N : ℝ) - n + 1) := div_nonneg (by linarith only [hWb0]) hd0.le
    rcases le_total (n / 3) (2 * N - n) with hcase | hcase
    · have hMe : M = n / 3 := by omega
      have hMn' : n < 3 * (M + 1) := by omega
      have hM1 : (n : ℝ) / 3 ≤ (M : ℝ) + 1 := by
        have : (n : ℝ) < 3 * ((M : ℝ) + 1) := by exact_mod_cast hMn'
        linarith only [this]
      have : 4 * Wb / ((M : ℝ) + 1) ≤ 12 * Wb / n := by
        rw [div_le_div_iff₀ hM0 hn0]
        nlinarith only [hM1, hWb0]
      linarith only [this, h13]
    · have hMe : M = 2 * N - n := by omega
      have hMc : (M : ℝ) + 1 = 2 * (N : ℝ) - n + 1 := by
        rw [hMe, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hMc]; linarith only [h12]
  have hCs : C * (Wb / n + ∑ m ∈ Icc 1 M, Jf m / (m : ℝ) ^ 2) ≤
      C * (Wb / n + 2 * Jh + 2 * Jt / ((n : ℝ) - N)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hsumJ]) hC
  linarith only [hcomb, hfar', h4, hCs]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.comb_cell_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_cell_high

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
