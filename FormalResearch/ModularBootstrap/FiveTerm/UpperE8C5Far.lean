module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Sums
public import FormalResearch.Special.AiryZeroSpacing

/-!
# FIVE-U package E8, part 49: far sites of the comb (step C5.3, 2b)

`far_sum_le`: for `n ≥ 2`, `M`, `L`, the sites `k ∈ [2, L] ∖ {n}` outside the window `|k - n| ≤ M` satisfy
`∑ max(n,k)^{2/3} / (n - k)² ≤ 6 n^{2/3}/(M+1) + 8 (M+1)^{-1/3}` (centred at `n`, unlike `sum_weighted`, which is centred at `N`).
`far_airy_sum_le`: combined with `airyZero_abs_sub_ge`, for `0 ≤ f_k ≤ A`:
`∑_{far} f_k/(a_n - a_k)² ≤ (A/3.24)(6 n^{2/3}/(M+1) + 8 (M+1)^{-1/3})`.  Class: proved.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

lemma tail_rpow_le {p : ℝ} (hp : 1 < p) (M T : ℕ) :
    ∑ m ∈ Icc (M + 1) T, (m : ℝ) ^ (-p) ≤ ((M : ℝ) + 1) ^ (-p) + ((M : ℝ) + 1) ^ (1 - p) / (p - 1) := by
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h1 : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ (-p) := Real.rpow_nonneg hM0.le _
  have h2 : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ (1 - p) / (p - 1) :=
    div_nonneg (Real.rpow_nonneg hM0.le _) (by linarith)
  rcases le_or_gt (M + 1) T with hT | hT
  · have e : Icc (M + 1) T = insert (M + 1) (Ioc (M + 1) T) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [e, sum_insert (by simp)]
    have := sum_Ioc_rpow_neg_gt_one hp (a := M + 1) (by omega) T
    push_cast at this ⊢
    linarith only [this]
  · rw [Icc_eq_empty (by omega), sum_empty]; linarith only [h1, h2]

lemma rpow_add_two_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 * (a ^ p + b ^ p) := by
  have h2 : (2 : ℝ) ^ p ≤ 2 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  have ha' := Real.rpow_nonneg ha p
  have hb' := Real.rpow_nonneg hb p
  rcases le_total b a with h | h
  · have : (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0
    rw [Real.mul_rpow (by norm_num) ha] at this
    nlinarith only [this, h2, ha', hb']
  · have : (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0
    rw [Real.mul_rpow (by norm_num) hb] at this
    nlinarith only [this, h2, ha', hb']

lemma far_sum_le (n M L : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
        (((max n k : ℕ) : ℝ)) ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2 ≤
      6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) + 8 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
  classical
  set F : ℕ → ℝ := fun k => (((max n k : ℕ) : ℝ)) ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2 with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by positivity
  set S := ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)) with hS
  set Sl := S.filter (fun k => k < n) with hSl
  set Sr := S.filter (fun k => ¬ k < n) with hSr
  have hsplit : ∑ k ∈ S, F k = ∑ k ∈ Sl, F k + ∑ k ∈ Sr, F k :=
    (sum_filter_add_sum_filter_not S (fun k => k < n) F).symm
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
  -- left
  have hleft : ∑ k ∈ Sl, F k ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) := by
    have e : ∀ k ∈ Sl, F k = (n : ℝ) ^ (2 / 3 : ℝ) * ((n - k : ℕ) : ℝ) ^ (-2 : ℝ) := by
      intro k hk
      simp only [hSl, hS, mem_filter, mem_erase, mem_Icc] at hk
      have hkn : k < n := hk.2
      rw [hF]; simp only
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
      have hnk : (0 : ℝ) ≤ (n : ℝ) - k := by linarith
      rw [max_eq_left hkn.le, Nat.cast_sub hkn.le, Real.rpow_neg hnk, Real.rpow_two, div_eq_mul_inv]
    rw [sum_congr rfl e, ← mul_sum]
    have hinj : Set.InjOn (fun k : ℕ => n - k) (Sl : Set ℕ) := by
      intro a ha b hb h
      simp only [hSl, mem_coe, mem_filter] at ha hb
      simp only at h; omega
    rw [← sum_image (f := fun m : ℕ => ((m : ℕ) : ℝ) ^ (-2 : ℝ)) hinj]
    have hsub : Sl.image (fun k => n - k) ⊆ Icc (M + 1) n := by
      intro m hm
      simp only [mem_image, hSl, hS, mem_filter, mem_erase, mem_Icc] at hm
      obtain ⟨k, ⟨⟨⟨hkn, hk2, hkL⟩, hfar⟩, hkn'⟩, rfl⟩ := hm
      simp only [mem_Icc]; omega
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) (-2 : ℝ))
    have h2 := tail_rpow_le (p := 2) (by norm_num) M n
    have h3 : ((M : ℝ) + 1) ^ (-2 : ℝ) + ((M : ℝ) + 1) ^ (1 - 2 : ℝ) / (2 - 1) ≤ 2 / ((M : ℝ) + 1) := by
      have a1 : ((M : ℝ) + 1) ^ (-2 : ℝ) = 1 / ((M : ℝ) + 1) ^ 2 := by
        rw [Real.rpow_neg hM0.le, Real.rpow_two, one_div]
      have a2 : ((M : ℝ) + 1) ^ (1 - 2 : ℝ) = 1 / ((M : ℝ) + 1) := by
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      rw [a1, a2]
      have : 1 / ((M : ℝ) + 1) ^ 2 ≤ 1 / ((M : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith only [hM0, (by positivity : (0:ℝ) ≤ M)]
      have e3 : 1 / ((M : ℝ) + 1) / (2 - 1) = 1 / ((M : ℝ) + 1) := by norm_num
      have e4 : 2 / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) := by ring
      linarith only [this, e3, e4]
    calc (n : ℝ) ^ (2 / 3 : ℝ) * ∑ m ∈ Sl.image (fun k => n - k), ((m : ℕ) : ℝ) ^ (-2 : ℝ)
        ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (2 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hnp
      _ = 2 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) := by ring
  -- right
  have hright : ∑ k ∈ Sr, F k ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) +
      8 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
    have hmem : ∀ k ∈ Sr, n < k := by
      intro k hk
      simp only [hSr, hS, mem_filter, mem_erase, mem_Icc] at hk
      omega
    have e : ∀ k ∈ Sr, F k ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) +
        2 * ((k - n : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by
      intro k hk
      have hkn : n < k := hmem k hk
      have hkn' : (n : ℝ) < k := by exact_mod_cast hkn
      have hm0 : (0 : ℝ) < ((k - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkn.le]; linarith
      have hmk : ((k - n : ℕ) : ℝ) = (k : ℝ) - n := by rw [Nat.cast_sub hkn.le]
      have h1 := rpow_add_two_le (p := 2 / 3) (by norm_num) (by norm_num) hn0.le hm0.le
      have h2 : (k : ℝ) = (n : ℝ) + ((k - n : ℕ) : ℝ) := by rw [hmk]; ring
      have h3 : (((k - n : ℕ) : ℝ)) ^ (-2 : ℝ) = 1 / ((k : ℝ) - n) ^ 2 := by
        rw [hmk, Real.rpow_neg (by linarith), Real.rpow_two, one_div]
      have h4 : ((k - n : ℕ) : ℝ) ^ (2 / 3 : ℝ) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) =
          ((k - n : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [← Real.rpow_add hm0]; norm_num
      have h5 : F k = (k : ℝ) ^ (2 / 3 : ℝ) * (((k - n : ℕ) : ℝ) ^ (-2 : ℝ)) := by
        rw [hF]; simp only
        have hsq : ((n : ℝ) - k) ^ 2 = ((k : ℝ) - n) ^ 2 := by ring
        rw [max_eq_right hkn.le, h3, hsq]; ring
      rw [h5]
      have h6 : (k : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * ((n : ℝ) ^ (2 / 3 : ℝ) + ((k - n : ℕ) : ℝ) ^ (2 / 3 : ℝ)) := by
        calc (k : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) + ((k - n : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by rw [← h2]
          _ ≤ _ := h1
      have hmp : 0 ≤ ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hm0.le _
      calc (k : ℝ) ^ (2 / 3 : ℝ) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ)
          ≤ 2 * ((n : ℝ) ^ (2 / 3 : ℝ) + ((k - n : ℕ) : ℝ) ^ (2 / 3 : ℝ)) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right h6 hmp
        _ = 2 * (n : ℝ) ^ (2 / 3 : ℝ) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) +
            2 * (((k - n : ℕ) : ℝ) ^ (2 / 3 : ℝ) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ)) := by ring
        _ = _ := by rw [h4]
    have hinj : Set.InjOn (fun k : ℕ => k - n) (Sr : Set ℕ) := by
      intro a ha b hb h
      have h1 := hmem a ha
      have h2 := hmem b hb
      simp only at h; omega
    have hsub : Sr.image (fun k => k - n) ⊆ Icc (M + 1) L := by
      intro m hm
      simp only [mem_image, hSr, hS, mem_filter, mem_erase, mem_Icc] at hm
      obtain ⟨k, ⟨⟨⟨hkn, hk2, hkL⟩, hfar⟩, hkn'⟩, rfl⟩ := hm
      simp only [mem_Icc]; omega
    have hs1 := tail_rpow_le (p := 2) (by norm_num) M L
    have hs2 := tail_rpow_le (p := 4 / 3) (by norm_num) M L
    have hnn1 := sum_le_sum_of_subset_of_nonneg hsub (f := fun m : ℕ => (m : ℝ) ^ (-2 : ℝ))
      (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) (-2 : ℝ))
    have hnn2 := sum_le_sum_of_subset_of_nonneg hsub (f := fun m : ℕ => (m : ℝ) ^ (-(4 / 3) : ℝ))
      (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    rw [sum_image (f := fun m : ℕ => (m : ℝ) ^ (-2 : ℝ)) hinj] at hnn1
    rw [sum_image (f := fun m : ℕ => (m : ℝ) ^ (-(4 / 3) : ℝ)) hinj] at hnn2
    have h3 : ((M : ℝ) + 1) ^ (-2 : ℝ) + ((M : ℝ) + 1) ^ (1 - 2 : ℝ) / (2 - 1) ≤ 2 / ((M : ℝ) + 1) := by
      have a1 : ((M : ℝ) + 1) ^ (-2 : ℝ) = 1 / ((M : ℝ) + 1) ^ 2 := by
        rw [Real.rpow_neg hM0.le, Real.rpow_two, one_div]
      have a2 : ((M : ℝ) + 1) ^ (1 - 2 : ℝ) = 1 / ((M : ℝ) + 1) := by
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      rw [a1, a2]
      have : 1 / ((M : ℝ) + 1) ^ 2 ≤ 1 / ((M : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith only [hM0, (by positivity : (0:ℝ) ≤ M)]
      have e3 : 1 / ((M : ℝ) + 1) / (2 - 1) = 1 / ((M : ℝ) + 1) := by norm_num
      have e4 : 2 / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) := by ring
      linarith only [this, e3, e4]
    have h4 : ((M : ℝ) + 1) ^ (-(4 / 3) : ℝ) + ((M : ℝ) + 1) ^ (1 - 4 / 3 : ℝ) / (4 / 3 - 1) ≤
        4 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
      have a1 : ((M : ℝ) + 1) ^ (-(4 / 3) : ℝ) ≤ ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(by positivity : (0:ℝ) ≤ M)]) (by norm_num)
      have a2 : ((M : ℝ) + 1) ^ (1 - 4 / 3 : ℝ) = ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by norm_num
      rw [a2]
      have a3 : ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) / (4 / 3 - 1) = 3 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
        norm_num; ring
      linarith only [a1, a3]
    calc ∑ k ∈ Sr, F k ≤ ∑ k ∈ Sr, (2 * (n : ℝ) ^ (2 / 3 : ℝ) * ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) +
          2 * ((k - n : ℕ) : ℝ) ^ (-(4 / 3) : ℝ)) := sum_le_sum e
      _ = 2 * (n : ℝ) ^ (2 / 3 : ℝ) * ∑ k ∈ Sr, ((k - n : ℕ) : ℝ) ^ (-2 : ℝ) +
          2 * ∑ k ∈ Sr, ((k - n : ℕ) : ℝ) ^ (-(4 / 3) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) * (2 / ((M : ℝ) + 1)) + 2 * (4 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by
          gcongr
          · exact hnn1.trans (hs1.trans h3)
          · exact hnn2.trans (hs2.trans h4)
      _ = _ := by ring
  rw [hsplit]
  have : 2 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) + 4 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) =
      6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) := by ring
  linarith only [hleft, hright, this]

/-- **Far sites** (step 2b): sites bounded by `A` and outside the window `|k - n| ≤ M`. -/
theorem far_airy_sum_le (n M L : ℕ) (hn : 2 ≤ n) {f : ℕ → ℝ} {A : ℝ} (hf0 : ∀ k, 0 ≤ f k) (hfA : ∀ k, f k ≤ A) :
    ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
        f k / (airyZero n - airyZero k) ^ 2 ≤
      A / 3.24 * (6 * (n : ℝ) ^ (2 / 3 : ℝ) / ((M : ℝ) + 1) + 8 * ((M : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by
  have hA : 0 ≤ A := (hf0 0).trans (hfA 0)
  have h := far_sum_le n M L hn
  calc _ ≤ ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
        A / 3.24 * ((((max n k : ℕ) : ℝ)) ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2) := by
        refine sum_le_sum fun k hk => ?_
        simp only [mem_filter, mem_erase, mem_Icc] at hk
        have hk1 : 1 ≤ k := by omega
        have hkn : k ≠ n := hk.1.1
        have hsep := airyZero_abs_sub_ge hk1 (by omega : 1 ≤ n) hkn
        have hmax : (0 : ℝ) < ((max n k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n k)
        have hnk : (0 : ℝ) < ((n : ℝ) - k) ^ 2 := by
          have : (n : ℝ) ≠ k := by exact_mod_cast hkn.symm
          have := sub_ne_zero.mpr this
          positivity
        set q : ℝ := ((max n k : ℕ) : ℝ) with hq
        have hqp : 0 < q ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hmax _
        have hsq : (q ^ (-(1 / 3) : ℝ)) ^ 2 * q ^ (2 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmax.le, ← Real.rpow_add hmax]; norm_num
        have hlow : (1.8 * |(n : ℝ) - k| * q ^ (-(1 / 3) : ℝ)) ^ 2 ≤ (airyZero n - airyZero k) ^ 2 := by
          rw [← sq_abs (airyZero n - airyZero k)]
          exact pow_le_pow_left₀ (by positivity) hsep 2
        have hlow' : 3.24 * ((n : ℝ) - k) ^ 2 * (q ^ (-(1 / 3) : ℝ)) ^ 2 ≤ (airyZero n - airyZero k) ^ 2 := by
          refine le_trans (le_of_eq ?_) hlow
          rw [mul_pow, mul_pow, sq_abs]; norm_num
        have hden : 0 < (airyZero n - airyZero k) ^ 2 := lt_of_lt_of_le (by positivity) hlow'
        rw [div_le_iff₀ hden]
        have e : A / 3.24 * (q ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2) * (airyZero n - airyZero k) ^ 2 ≥
            A / 3.24 * (q ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2) * (3.24 * ((n : ℝ) - k) ^ 2 * (q ^ (-(1 / 3) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlow' (by positivity)
        have e2 : A / 3.24 * (q ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2) *
            (3.24 * ((n : ℝ) - k) ^ 2 * (q ^ (-(1 / 3) : ℝ)) ^ 2) = A := by
          have hne : (n : ℝ) - k ≠ 0 := fun h0 => by rw [h0] at hnk; simp at hnk
          calc _ = A * ((q ^ (-(1 / 3) : ℝ)) ^ 2 * q ^ (2 / 3 : ℝ)) := by field_simp
            _ = A := by rw [hsq, mul_one]
        linarith only [e, e2, hfA k]
    _ = A / 3.24 * ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ (n ≤ k + M ∧ k ≤ n + M)),
          (((max n k : ℕ) : ℝ)) ^ (2 / 3 : ℝ) / ((n : ℝ) - k) ^ 2 := by rw [← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.far_airy_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_airy_sum_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
