module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Far
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Alg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidTerms
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# FIVE-U package E8, part 90: the defect sum over `k > N` (step C5.3 (3), Finding 1 of run 12)

`defect_term_le`: for `N < k ≠ n ≤ 2N`, `|a_k - u_k| ≤ D k^{-2/3}`: `defectTerm u n k ≤ (5/2) D k^{-1/3}/|n-k| + 2D²/(n-k)²`
(`airyZero_abs_sub_ge` and `max(n,k) ≤ 2k`).  `defect_sum_le`: if `u_k = a_k` for `2 ≤ k ≤ N` then `defectTerm u n` is summable
with `∑' ≤ 5 D N^{-1/3}(5 + log 2N) + 40 D²`.  There is no `log n` loss from the sites `k ≤ N` because the displacement vanishes there.
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

lemma defect_term_le {N n k : ℕ} {u : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (_hN : 1 ≤ N) (hn : 2 ≤ n) (hnN : n ≤ 2 * N)
    (hk : N < k) (hkn : k ≠ n) (hu : |airyZero k - u k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ)) :
    defectTerm u n k ≤ 5 / 2 * D * (k : ℝ) ^ (-(1 / 3) : ℝ) / |(n : ℝ) - k| + 2 * D ^ 2 / ((n : ℝ) - k) ^ 2 := by
  have hk2 : 2 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnk : (n : ℝ) ≠ k := by exact_mod_cast hkn.symm
  have hm : 0 < |(n : ℝ) - k| := abs_pos.mpr (sub_ne_zero.mpr hnk)
  have hsep := airyZero_abs_sub_ge (by omega : 1 ≤ k) (by omega : 1 ≤ n) hkn
  set q : ℝ := ((max n k : ℕ) : ℝ) with hq
  have hqk : (k : ℝ) ≤ q := by rw [hq]; exact_mod_cast le_max_right n k
  have hq2 : q ≤ 2 * k := by
    rw [hq]
    have : max n k ≤ 2 * k := by omega
    exact_mod_cast this
  have hq0 : 0 < q := lt_of_lt_of_le hk0 hqk
  -- `q^{-1/3} ≥ k^{-1/3}/2`
  set s : ℝ := (k : ℝ) ^ (-(1 / 3) : ℝ) with hs
  set t : ℝ := q ^ (-(1 / 3) : ℝ) with ht
  have hs0 : 0 < s := Real.rpow_pos_of_pos hk0 _
  have ht0 : 0 < t := Real.rpow_pos_of_pos hq0 _
  have hs3 : s ^ 3 * k = 1 := by
    have h := Real.rpow_add hk0 (-1 : ℝ) 1
    rw [Real.rpow_one] at h
    rw [hs, ← UpperE1.rpow_eq_pow hk0.le _ 3 (-1) (by norm_num), ← h]; norm_num
  have ht3 : t ^ 3 * q = 1 := by
    have h := Real.rpow_add hq0 (-1 : ℝ) 1
    rw [Real.rpow_one] at h
    rw [ht, ← UpperE1.rpow_eq_pow hq0.le _ 3 (-1) (by norm_num), ← h]; norm_num
  have hts : s / 2 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : t ^ 3 < (s / 2) ^ 3 := pow_lt_pow_left₀ hlt ht0.le (by norm_num)
    have h2 : t ^ 3 * q < (s / 2) ^ 3 * q := mul_lt_mul_of_pos_right h1 hq0
    have h3 : (s / 2) ^ 3 * q ≤ (s / 2) ^ 3 * (2 * k) := mul_le_mul_of_nonneg_left hq2 (by positivity)
    nlinarith only [h2, h3, ht3, hs3, hs0]
  set m : ℝ := |(n : ℝ) - k| with hmdef
  have hlow : 1.8 * m * (s / 2) ≤ |airyZero n - airyZero k| := by
    refine le_trans ?_ hsep
    have := mul_le_mul_of_nonneg_left hts (by positivity : (0 : ℝ) ≤ 1.8 * m)
    nlinarith only [this]
  have hd0 : 0 < 0.9 * m * s := by positivity
  have hden : 0.9 * m * s ≤ |airyZero n - airyZero k| := by nlinarith only [hlow]
  have hden0 : 0 < |airyZero n - airyZero k| := lt_of_lt_of_le hd0 hden
  have hδ0 := (abs_nonneg _).trans hu
  have hrp : 0 < (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  -- `k^{-2/3} = s^2`
  have e2 : (k : ℝ) ^ (-(2 / 3) : ℝ) = s ^ 2 := UpperE1.rpow_eq_pow hk0.le _ 2 _ (by norm_num)
  rw [e2] at hu
  have hms : (n - k : ℝ) ^ 2 = m ^ 2 := by rw [hmdef, sq_abs]
  unfold defectTerm
  rw [ite_eq_left ⟨hk2, hkn⟩]
  have hA : 2 * |airyZero k - u k| / |airyZero n - airyZero k| ≤ 5 / 2 * D * s / m := by
    rw [div_le_div_iff₀ hden0 hm]
    have h1 : 2 * |airyZero k - u k| * m ≤ 2 * (D * s ^ 2) * m := by
      have := mul_le_mul_of_nonneg_right hu hm.le
      linarith only [this]
    have h2 : 5 / 2 * D * s * |airyZero n - airyZero k| ≥ 5 / 2 * D * s * (0.9 * m * s) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have hp : 0 ≤ D * s ^ 2 * m := by positivity
    nlinarith only [h1, h2, hp]
  have hB : (airyZero k - u k) ^ 2 / (airyZero n - airyZero k) ^ 2 ≤ 2 * D ^ 2 / m ^ 2 := by
    have hden2 : 0 < (airyZero n - airyZero k) ^ 2 := by
      have := abs_pos.mp hden0
      positivity
    rw [div_le_div_iff₀ hden2 (by positivity)]
    have h1 : (airyZero k - u k) ^ 2 ≤ (D * s ^ 2) ^ 2 := by
      rw [← sq_abs (airyZero k - u k)]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h2 : (0.9 * m * s) ^ 2 ≤ (airyZero n - airyZero k) ^ 2 := by
      rw [← sq_abs (airyZero n - airyZero k)]; exact pow_le_pow_left₀ hd0.le hden 2
    have hs1 : s ≤ 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hs]; exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
    have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs1, hs0]
    have h6 := mul_le_mul_of_nonneg_right h1 (sq_nonneg m)
    have h7 : (D * s ^ 2) ^ 2 * m ^ 2 ≤ D ^ 2 * (m * s) ^ 2 := by
      have e : (D * s ^ 2) ^ 2 * m ^ 2 = D ^ 2 * (m * s) ^ 2 * s ^ 2 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (sq_nonneg D) (sq_nonneg (m * s)))
      linarith only [this]
    have h8 : 0.81 * (m * s) ^ 2 ≤ (airyZero n - airyZero k) ^ 2 := by
      have e : (0.9 * m * s) ^ 2 = 0.81 * (m * s) ^ 2 := by ring
      linarith only [h2, e]
    have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg D)
    have h10 : 0 ≤ D ^ 2 * (m * s) ^ 2 := by positivity
    nlinarith only [h6, h7, h9, h10, mul_nonneg (sq_nonneg D) hden2.le]
  rw [hms]
  linarith only [hA, hB]

lemma sum_inv_le_log (n : ℕ) : ∑ m ∈ Icc 1 n, 1 / (m : ℝ) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-- The bound `h(m) = (5/2) D N^{-1/3}/m + 2 D²/m²` summed over `m ∈ [1,n]`. -/
lemma sum_h_le {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (n : ℕ) :
    ∑ m ∈ Icc 1 n, (5 / 2 * D * a / (m : ℝ) + 2 * D ^ 2 / (m : ℝ) ^ 2) ≤
      5 / 2 * D * a * (1 + Real.log n) + 4 * D ^ 2 := by
  have h1 := sum_inv_le_log n
  have h2 := sum_inv_sq_le_two n
  have e : ∑ m ∈ Icc 1 n, (5 / 2 * D * a / (m : ℝ) + 2 * D ^ 2 / (m : ℝ) ^ 2) =
      5 / 2 * D * a * ∑ m ∈ Icc 1 n, 1 / (m : ℝ) + 2 * D ^ 2 * ∑ m ∈ Icc 1 n, 1 / (m : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 5 / 2 * D * a)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * D ^ 2)
  linarith only [h3, h4]

lemma sum_shift_le_inj {n : ℕ} (S : Finset ℕ) (φ : ℕ → ℕ) (hinj : Set.InjOn φ S) (hsub : ∀ k ∈ S, φ k ∈ Icc 1 n)
    (h F : ℕ → ℝ) (hh0 : ∀ m, 0 ≤ h m) (hF : ∀ k ∈ S, F k ≤ h (φ k)) :
    ∑ k ∈ S, F k ≤ ∑ m ∈ Icc 1 n, h m := by
  calc ∑ k ∈ S, F k ≤ ∑ k ∈ S, h (φ k) := sum_le_sum hF
    _ = ∑ m ∈ S.image φ, h m := (sum_image hinj).symm
    _ ≤ ∑ m ∈ Icc 1 n, h m := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hh0 m)
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        exact hsub k hk

lemma sum_tail_43 {N : ℕ} (hN : 1 ≤ N) (T : ℕ) :
    ∑ k ∈ Icc (N + 1) T, (k : ℝ) ^ (-(4 / 3) : ℝ) ≤ 4 * (N : ℝ) ^ (-(1 / 3) : ℝ) := by
  have h := tail_rpow_le (p := 4 / 3) (by norm_num) N T
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ((N : ℝ) + 1) ^ (-(4 / 3) : ℝ) ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := by
    calc ((N : ℝ) + 1) ^ (-(4 / 3) : ℝ) ≤ (N : ℝ) ^ (-(4 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      _ ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le hN0 (by norm_num)
  have h2 : ((N : ℝ) + 1) ^ (1 - 4 / 3 : ℝ) / (4 / 3 - 1) ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) := by
    have : ((N : ℝ) + 1) ^ (1 - 4 / 3 : ℝ) ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [show (1 : ℝ) - 4 / 3 = -(1 / 3) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num, div_div_eq_mul_div, div_one]
    linarith only [this]
  linarith only [h, h1, h2]

theorem defect_sum_le {N n : ℕ} {u : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N) (hn : 2 ≤ n) (hnN : n ≤ 2 * N)
    (hu0 : ∀ k : ℕ, 2 ≤ k → k ≤ N → u k = airyZero k)
    (hu : ∀ k : ℕ, N < k → |airyZero k - u k| ≤ D * (k : ℝ) ^ (-(2 / 3) : ℝ)) :
    Summable (defectTerm u n) ∧
      ∑' k, defectTerm u n k ≤ 5 * D * (N : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * N)) + 40 * D ^ 2 := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := (N : ℝ) ^ (-(1 / 3) : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hN0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  have hlogn : Real.log n ≤ Real.log (2 * N) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) ?_
    exact_mod_cast hnN
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set g : ℕ → ℝ := fun k => 5 / 2 * D * (k : ℝ) ^ (-(1 / 3) : ℝ) / |(n : ℝ) - k| + 2 * D ^ 2 / ((n : ℝ) - k) ^ 2 with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by simp only [hg]; positivity
  -- zero off the support
  have hzero : ∀ k, ¬ (N < k ∧ k ≠ n) → defectTerm u n k = 0 := fun k hk => by
    unfold defectTerm
    split_ifs with h
    · have hkN : k ≤ N := by
        by_contra hc
        exact hk ⟨by omega, h.2⟩
      rw [hu0 k h.1 hkN, sub_self, abs_zero]; simp
    · rfl
  have hle : ∀ k, N < k → k ≠ n → defectTerm u n k ≤ g k := fun k hk hkn =>
    defect_term_le hD hN hn hnN hk hkn (hu k hk)
  -- the finite bound
  have hfin : ∀ T : ℕ, ∑ k ∈ (range (T + 1)).filter (fun k => N < k ∧ k ≠ n), g k ≤
      5 * D * a * (5 + Real.log (2 * N)) + 40 * D ^ 2 := by
    intro T
    set A : Finset ℕ := (range (T + 1)).filter (fun k => N < k ∧ k ≠ n) with hA
    set h : ℕ → ℝ := fun m => 5 / 2 * D * a / (m : ℝ) + 2 * D ^ 2 / (m : ℝ) ^ 2 with hh
    have hh0 : ∀ m, 0 ≤ h m := fun m => by simp only [hh]; positivity
    have hak : ∀ k : ℕ, N < k → (k : ℝ) ^ (-(1 / 3) : ℝ) ≤ a := fun k hk =>
      Real.rpow_le_rpow_of_nonpos hN0 (by exact_mod_cast hk.le) (by norm_num)
    have hsh := sum_h_le hD ha0.le n
    have hsplit1 : ∑ k ∈ A, g k = ∑ k ∈ A.filter (fun k => k < n), g k + ∑ k ∈ A.filter (fun k => ¬ k < n), g k :=
      (sum_filter_add_sum_filter_not A (fun k => k < n) g).symm
    have hsplit2 : ∑ k ∈ A.filter (fun k => ¬ k < n), g k =
        ∑ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => k ≤ 2 * n), g k +
          ∑ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => ¬ k ≤ 2 * n), g k :=
      (sum_filter_add_sum_filter_not _ (fun k => k ≤ 2 * n) g).symm
    -- left of `n`
    have hL : ∑ k ∈ A.filter (fun k => k < n), g k ≤
        5 / 2 * D * a * (1 + Real.log n) + 4 * D ^ 2 := by
      refine le_trans (sum_shift_le_inj (n := n) _ (fun k => n - k) ?_ ?_ h g hh0 ?_) hsh
      · intro k hk k' hk' hkk
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, hA, mem_range] at hk hk'
        simp only at hkk
        omega
      · intro k hk
        simp only [mem_filter, hA, mem_range] at hk
        simp only [mem_Icc]; omega
      · intro k hk
        simp only [mem_filter, hA, mem_range] at hk
        have hkn : k < n := hk.2
        have hNk : N < k := hk.1.2.1
        have hc : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn.le]
        have hpos : (0 : ℝ) < (n : ℝ) - k := by
          have : (k : ℝ) < n := by exact_mod_cast hkn
          linarith
        simp only [hg, hh]
        rw [hc, abs_of_pos hpos]
        have := hak k hNk
        have h1 : 5 / 2 * D * (k : ℝ) ^ (-(1 / 3) : ℝ) / ((n : ℝ) - k) ≤ 5 / 2 * D * a / ((n : ℝ) - k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hpos.le
        linarith only [h1]
    -- right of `n`, near
    have hR1 : ∑ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => k ≤ 2 * n), g k ≤
        5 / 2 * D * a * (1 + Real.log n) + 4 * D ^ 2 := by
      refine le_trans (sum_shift_le_inj (n := n) _ (fun k => k - n) ?_ ?_ h g hh0 ?_) hsh
      · intro k hk k' hk' hkk
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, hA, mem_range] at hk hk'
        simp only at hkk
        omega
      · intro k hk
        simp only [mem_filter, hA, mem_range] at hk
        simp only [mem_Icc]; omega
      · intro k hk
        simp only [mem_filter, hA, mem_range] at hk
        have hkn : n < k := lt_of_le_of_ne (not_lt.mp hk.1.2) (Ne.symm hk.1.1.2.2)
        have hNk : N < k := hk.1.1.2.1
        have hc : ((k - n : ℕ) : ℝ) = (k : ℝ) - n := by rw [Nat.cast_sub hkn.le]
        have hpos : (0 : ℝ) < (k : ℝ) - n := by
          have : (n : ℝ) < k := by exact_mod_cast hkn
          linarith
        have hab : |(n : ℝ) - k| = (k : ℝ) - n := by rw [abs_sub_comm, abs_of_pos hpos]
        have hsq : ((n : ℝ) - k) ^ 2 = ((k : ℝ) - n) ^ 2 := by ring
        simp only [hg, hh]
        rw [hc, hab, hsq]
        have := hak k hNk
        have h1 : 5 / 2 * D * (k : ℝ) ^ (-(1 / 3) : ℝ) / ((k : ℝ) - n) ≤ 5 / 2 * D * a / ((k : ℝ) - n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hpos.le
        linarith only [h1]
    -- right of `n`, far
    have hR2 : ∑ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => ¬ k ≤ 2 * n), g k ≤
        (5 * D + 8 * D ^ 2) * (4 * a) := by
      have hpt : ∀ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => ¬ k ≤ 2 * n),
          g k ≤ (5 * D + 8 * D ^ 2) * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        intro k hk
        simp only [mem_filter, hA, mem_range] at hk
        have hNk : N < k := hk.1.1.2.1
        have hk2n : 2 * n < k := not_le.mp hk.2
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hkn' : (2 : ℝ) * n < k := by exact_mod_cast hk2n
        have hpos : (0 : ℝ) < (k : ℝ) - n := by
          have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          linarith
        have hab : |(n : ℝ) - k| = (k : ℝ) - n := by rw [abs_sub_comm, abs_of_pos hpos]
        have hsq : ((n : ℝ) - k) ^ 2 = ((k : ℝ) - n) ^ 2 := by ring
        set b : ℝ := (k : ℝ) ^ (-(1 / 3) : ℝ) with hb
        have hb0 : 0 < b := Real.rpow_pos_of_pos hk0 _
        have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
        have hb3 : b ^ 3 * k = 1 := by
          have h := Real.rpow_add hk0 (-1 : ℝ) 1
          rw [Real.rpow_one] at h
          rw [hb, ← UpperE1.rpow_eq_pow hk0.le _ 3 (-1) (by norm_num), ← h]; norm_num
        have e4 : (k : ℝ) ^ (-(4 / 3) : ℝ) = b ^ 4 := UpperE1.rpow_eq_pow hk0.le _ 4 _ (by norm_num)
        rw [e4]
        simp only [hg]
        rw [hab, hsq]
        have hkk : (k : ℝ) ≤ 2 * ((k : ℝ) - n) := by linarith
        have h1 : 5 / 2 * D * b / ((k : ℝ) - n) ≤ 5 * D * b ^ 4 := by
          rw [div_le_iff₀ hpos]
          have e : 5 * D * b ^ 4 * ((k : ℝ) - n) * 2 = 5 * D * b * (b ^ 3 * (2 * ((k : ℝ) - n))) := by ring
          have h2 : b ^ 3 * k ≤ b ^ 3 * (2 * ((k : ℝ) - n)) := mul_le_mul_of_nonneg_left hkk (by positivity)
          have h3 : 0 ≤ 5 * D * b := by positivity
          have h4 := mul_le_mul_of_nonneg_left h2 h3
          have e1 : 5 * D * b * (b ^ 3 * (k : ℝ)) = 5 * D * b := by rw [hb3]; ring
          linarith only [h4, e1, e]
        have h2 : 2 * D ^ 2 / ((k : ℝ) - n) ^ 2 ≤ 8 * D ^ 2 * b ^ 4 := by
          rw [div_le_iff₀ (by positivity)]
          have hq : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - n) ^ 2 := by nlinarith only [hkk, hk0]
          have e6 : b ^ 4 * (k : ℝ) ^ 2 * b ^ 2 = 1 := by
            have : (b ^ 3 * k) ^ 2 = 1 := by rw [hb3]; norm_num
            nlinarith only [this]
          have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb1, hb0]
          have h41 : 1 ≤ b ^ 4 * (k : ℝ) ^ 2 := by
            by_contra hlt
            push Not at hlt
            have h0 : 0 ≤ b ^ 4 * (k : ℝ) ^ 2 := by positivity
            nlinarith only [e6, hlt, hb2, h0, sq_nonneg b]
          have h5 : b ^ 4 * (k : ℝ) ^ 2 ≤ 4 * (b ^ 4 * ((k : ℝ) - n) ^ 2) := by
            nlinarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ b ^ 4)]
          nlinarith only [mul_le_mul_of_nonneg_left (h41.trans h5) (sq_nonneg D)]
        linarith only [h1, h2]
      calc _ ≤ ∑ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => ¬ k ≤ 2 * n),
            (5 * D + 8 * D ^ 2) * (k : ℝ) ^ (-(4 / 3) : ℝ) := sum_le_sum hpt
        _ = (5 * D + 8 * D ^ 2) * ∑ k ∈ (A.filter (fun k => ¬ k < n)).filter (fun k => ¬ k ≤ 2 * n),
            (k : ℝ) ^ (-(4 / 3) : ℝ) := by rw [mul_sum]
        _ ≤ (5 * D + 8 * D ^ 2) * ∑ k ∈ Icc (N + 1) T, (k : ℝ) ^ (-(4 / 3) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
            intro k hk
            simp only [mem_filter, hA, mem_range] at hk
            simp only [mem_Icc]; omega
        _ ≤ (5 * D + 8 * D ^ 2) * (4 * a) := mul_le_mul_of_nonneg_left (sum_tail_43 hN T) (by positivity)
    rw [hsplit1, hsplit2]
    have hlg : 1 + Real.log n ≤ 1 + Real.log (2 * N) := by linarith only [hlogn]
    have h5 := mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ 5 / 2 * D * a)
    have h6 : (5 * D + 8 * D ^ 2) * (4 * a) ≤ 20 * D * a + 32 * D ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left ha1 (sq_nonneg D), hD, ha0]
    nlinarith only [hL, hR1, hR2, h5, h6, hlog0]
  have hnn : ∀ k, 0 ≤ defectTerm u n k := defectTerm_nonneg u n
  have hsum : ∀ s : Finset ℕ, ∑ k ∈ s, defectTerm u n k ≤
      5 * D * a * (5 + Real.log (2 * N)) + 40 * D ^ 2 := by
    intro s
    set T := s.sup id with hT
    have hs : s ⊆ range (T + 1) := fun k hk => mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f := id) hk))
    calc ∑ k ∈ s, defectTerm u n k = ∑ k ∈ s.filter (fun k => N < k ∧ k ≠ n), defectTerm u n k := by
          rw [sum_filter_of_ne]
          intro k _ hne
          by_contra hc
          exact hne (hzero k hc)
      _ ≤ ∑ k ∈ (range (T + 1)).filter (fun k => N < k ∧ k ≠ n), defectTerm u n k := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hnn k)
          intro k hk
          simp only [mem_filter] at hk ⊢
          exact ⟨hs hk.1, hk.2⟩
      _ ≤ ∑ k ∈ (range (T + 1)).filter (fun k => N < k ∧ k ≠ n), g k :=
          sum_le_sum fun k hk => by
            simp only [mem_filter] at hk
            exact hle k hk.2.1 hk.2.2
      _ ≤ _ := hfin T
  have hS : Summable (defectTerm u n) := summable_of_sum_le hnn hsum
  exact ⟨hS, hS.tsum_le_of_sum_le hsum⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.defect_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_sum_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
