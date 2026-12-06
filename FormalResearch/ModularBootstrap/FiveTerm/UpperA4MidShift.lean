module

public import FormalResearch.Special.AiryZeroSpacing

/-!
# FIVE-U assembly A4: shifting the node product by a small displacement

`prod_shift_airy`: for two points `v, v'` with `|v - v'| ≤ δ`, both at distance `≥ ρ` from `|a_n|` and at distance `≥ Δ_k/4` from
`|a_k|` (`Δ_k = ||a_k| - |a_n||`, `k ≠ n`), and `0 ≤ ε_k² ≤ E_b`:
`∏_{k ∈ [2,L]} (1 + ε_k²/(-v' - a_k)²) ≤ exp(2 δ ε_n²/ρ³ + 128 E_b δ (n+1)) ∏_{k ∈ [2,L]} (1 + ε_k²/(-v - a_k)²)`.
The far sum uses `|a_n - a_k| ≥ 1.8 |n - k| max(n,k)^{-1/3}` (`airyZero_abs_sub_ge`).  Class: proved.
-/

@[expose] public section

open Finset FormalResearch.Special
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShift

/-- A product of `1 + u'` against the product of `1 + u`, with all `u, u' ≥ 0`. -/
lemma prod_ratio_le {ι : Type*} (S : Finset ι) (e D D' : ι → ℝ) (he : ∀ k ∈ S, 0 ≤ e k) :
    ∏ k ∈ S, (1 + e k / D' k ^ 2) ≤
      Real.exp (∑ k ∈ S, |e k / D' k ^ 2 - e k / D k ^ 2|) * ∏ k ∈ S, (1 + e k / D k ^ 2) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  have hnn : ∀ k ∈ S, 0 ≤ 1 + e k / D' k ^ 2 := fun k hk => by have := he k hk; positivity
  have hle : ∀ k ∈ S, 1 + e k / D' k ^ 2 ≤ Real.exp |e k / D' k ^ 2 - e k / D k ^ 2| * (1 + e k / D k ^ 2) := by
    intro k hk
    have h0 : 0 ≤ e k / D k ^ 2 := by have := he k hk; positivity
    have h1 := Real.add_one_le_exp |e k / D' k ^ 2 - e k / D k ^ 2|
    have h2 : e k / D' k ^ 2 - e k / D k ^ 2 ≤ |e k / D' k ^ 2 - e k / D k ^ 2| := le_abs_self _
    nlinarith only [h0, h1, h2, abs_nonneg (e k / D' k ^ 2 - e k / D k ^ 2)]
  exact Finset.prod_le_prod₀ hnn hle

/-- `|1/D'² - 1/D²| ≤ 2δ/ρ³` when `|D|, |D'| ≥ ρ > 0` and `|D - D'| ≤ δ`. -/
lemma inv_sq_diff_le {D D' ρ δ : ℝ} (hρ : 0 < ρ) (hD : ρ ≤ |D|) (hD' : ρ ≤ |D'|) (hδ : |D - D'| ≤ δ) :
    |1 / D' ^ 2 - 1 / D ^ 2| ≤ 2 * δ / ρ ^ 3 := by
  set x := |D| with hx
  set y := |D'| with hy
  have hx0 : 0 < x := lt_of_lt_of_le hρ hD
  have hy0 : 0 < y := lt_of_lt_of_le hρ hD'
  have hxy : |x - y| ≤ δ := (abs_abs_sub_abs_le_abs_sub D D').trans hδ
  have e1 : 1 / D ^ 2 = 1 / x ^ 2 := by rw [hx, sq_abs]
  have e2 : 1 / D' ^ 2 = 1 / y ^ 2 := by rw [hy, sq_abs]
  rw [e1, e2]
  have e3 : 1 / y ^ 2 - 1 / x ^ 2 = (x - y) * (x + y) / (x ^ 2 * y ^ 2) := by
    field_simp; ring
  rw [e3, abs_div, abs_mul, abs_of_pos (by positivity : 0 < x + y), abs_of_pos (by positivity : 0 < x ^ 2 * y ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ρ ^ 3 * x ≤ x ^ 2 * y ^ 2 := by
    have : ρ ^ 3 ≤ x * y ^ 2 := by
      have := pow_le_pow_left₀ hρ.le hD' 2
      calc ρ ^ 3 = ρ * ρ ^ 2 := by ring
        _ ≤ x * y ^ 2 := mul_le_mul hD this (by positivity) hx0.le
    nlinarith only [this, hx0]
  have h2 : ρ ^ 3 * y ≤ x ^ 2 * y ^ 2 := by
    have : ρ ^ 3 ≤ x ^ 2 * y := by
      have := pow_le_pow_left₀ hρ.le hD 2
      calc ρ ^ 3 = ρ ^ 2 * ρ := by ring
        _ ≤ x ^ 2 * y := mul_le_mul this hD' hρ.le (by positivity)
    nlinarith only [this, hy0]
  have h3 : |x - y| * (x + y) * ρ ^ 3 ≤ δ * (x + y) * ρ ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (by positivity)) (by positivity)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hxy
  nlinarith only [h3, mul_le_mul_of_nonneg_left (add_le_add h1 h2) hδ0]

lemma airy_dist_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≠ n) : 0 < |airyZero k - airyZero n| := by
  have h := airyZero_abs_sub_ge (k := k) (n := n) hk hn hkn
  have hj : 0 < |(n : ℝ) - k| := by
    apply abs_pos.2; intro h0; apply hkn; have : (k : ℝ) = n := by linarith only [h0]
    exact_mod_cast this
  have hM0 : 0 < ((max n k : ℕ) : ℝ) := by
    have : 0 < max n k := lt_of_lt_of_le hn (le_max_left _ _)
    exact_mod_cast this
  rw [abs_sub_comm (airyZero k)]
  exact lt_of_lt_of_le (by positivity) h

/-- The reciprocal cube of the distance of two Airy zeros. -/
lemma inv_dist_cube_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≠ n) :
    1 / |airyZero k - airyZero n| ^ 3 ≤ ((n : ℝ) + |(n : ℝ) - k|) / (5 * |(n : ℝ) - k| ^ 3) := by
  have h := airyZero_abs_sub_ge (k := k) (n := n) hk hn hkn
  have hj : 0 < |(n : ℝ) - k| := by
    apply abs_pos.2; intro h0; apply hkn; have : (k : ℝ) = n := by linarith only [h0]
    exact_mod_cast this
  set M : ℝ := ((max n k : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by
    have : 0 < max n k := lt_of_lt_of_le hn (le_max_left _ _)
    rw [hM]; exact_mod_cast this
  have hMle : M ≤ n + |(n : ℝ) - k| := by
    rw [hM]
    rcases le_total k n with h' | h'
    · rw [max_eq_left h']; linarith only [abs_nonneg ((n : ℝ) - k)]
    · rw [max_eq_right h']
      have : (k : ℝ) - n ≤ |(n : ℝ) - k| := by rw [abs_sub_comm]; exact le_abs_self _
      have hkr : (k : ℝ) ≤ n + |(n : ℝ) - k| := by
        have hh : (k : ℝ) - n ≤ |(n : ℝ) - k| := this
        linarith only [hh]
      exact_mod_cast hkr
  have hM3 : (M ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num [Real.rpow_neg_one]
  set a : ℝ := M ^ (-(1 / 3) : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hM0 _
  have hd : 1.8 * |(n : ℝ) - k| * a ≤ |airyZero k - airyZero n| := by
    rw [abs_sub_comm (airyZero k)]; exact h
  have hd3 : (1.8 * |(n : ℝ) - k| * a) ^ 3 ≤ |airyZero k - airyZero n| ^ 3 :=
    pow_le_pow_left₀ (by positivity) hd 3
  have hpos : 0 < (1.8 * |(n : ℝ) - k| * a) ^ 3 := by positivity
  calc 1 / |airyZero k - airyZero n| ^ 3 ≤ 1 / (1.8 * |(n : ℝ) - k| * a) ^ 3 :=
        one_div_le_one_div_of_le hpos hd3
    _ = M / (1.8 ^ 3 * |(n : ℝ) - k| ^ 3) := by
        rw [mul_pow, mul_pow, hM3]; field_simp
    _ ≤ ((n : ℝ) + |(n : ℝ) - k|) / (5 * |(n : ℝ) - k| ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h18 : (5 : ℝ) ≤ 1.8 ^ 3 := by norm_num
        have hj3 : 0 < |(n : ℝ) - k| ^ 3 := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hMle hj3.le, mul_le_mul_of_nonneg_left h18 hj3.le, hM0, hj3]

/-- `∑_{j=1}^{J} 1/j² ≤ 2`. -/
lemma sum_inv_sq_le (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
  have e : Ioo 0 (J + 1) = Icc 1 J := by ext j; simp only [mem_Ioo, mem_Icc]; omega
  rw [e] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  simpa [one_div] using h

/-- The far sum: `∑_{k ∈ [2,L], k ≠ n} 1/|a_k - a_n|³ ≤ (4n+4)/5`. -/
lemma far_sum_le {n L : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ (Icc 2 L).erase n, 1 / |airyZero k - airyZero n| ^ 3 ≤ (4 * (n : ℝ) + 4) / 5 := by
  set φ : ℕ → ℝ := fun j => ((n : ℝ) + j) / (5 * (j : ℝ) ^ 3) with hφ
  have hφ0 : ∀ j, 0 ≤ φ j := fun j => by simp only [hφ]; positivity
  have hterm : ∀ k ∈ (Icc 2 L).erase n, 1 / |airyZero k - airyZero n| ^ 3 ≤
      (if k < n then φ (n - k) else φ (k - n)) := by
    intro k hk
    rw [mem_erase, mem_Icc] at hk
    have h := inv_dist_cube_le (n := n) (k := k) (by omega) (by omega) hk.1
    refine h.trans ?_
    by_cases hkn : k < n
    · rw [ite_eq_left hkn]
      have hkr : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
      have : |(n : ℝ) - k| = ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkn.le]; exact abs_of_nonneg (by linarith only [hkr])
      simp only [hφ]; rw [this]
    · rw [ite_eq_right hkn]
      have hk' : n < k := lt_of_le_of_ne (not_lt.1 hkn) (Ne.symm hk.1)
      have hkr : (n : ℝ) ≤ k := by exact_mod_cast hk'.le
      have : |(n : ℝ) - k| = ((k - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk'.le, abs_sub_comm]; exact abs_of_nonneg (by linarith only [hkr])
      simp only [hφ]; rw [this]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite]
  have hA : ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => k < n), φ (n - k) ≤ ∑ j ∈ Icc 1 n, φ j := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := (Icc 1 n).image (fun j => n - j))
      (f := fun k => φ (n - k)) ?_ (fun _ _ _ => hφ0 _)) ?_
    · intro k hk
      simp only [mem_filter, mem_erase, mem_Icc] at hk
      simp only [mem_image, mem_Icc]
      exact ⟨n - k, ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.sum_image (fun a ha b hb h => by simp only [coe_Icc, Set.mem_Icc] at ha hb; omega)]
      refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
      simp only [mem_Icc] at hj
      congr 1; omega
  have hB : ∑ k ∈ ((Icc 2 L).erase n).filter (fun k => ¬ k < n), φ (k - n) ≤ ∑ j ∈ Icc 1 L, φ j := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := (Icc 1 L).image (fun j => n + j))
      (f := fun k => φ (k - n)) ?_ (fun _ _ _ => hφ0 _)) ?_
    · intro k hk
      simp only [mem_filter, mem_erase, mem_Icc] at hk
      simp only [mem_image, mem_Icc]
      exact ⟨k - n, ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.sum_image (fun a ha b hb h => by simp only [coe_Icc, Set.mem_Icc] at ha hb; omega)]
      refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
      congr 1; omega
  have hsum : ∀ J : ℕ, ∑ j ∈ Icc 1 J, φ j ≤ (2 * n + 2) / 5 := by
    intro J
    have h1 : ∀ j ∈ Icc 1 J, φ j ≤ (n / 5) * (1 / (j : ℝ) ^ 2) + (1 / 5) * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      simp only [mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
      simp only [hφ]
      rw [div_le_iff₀ (by positivity)]
      have e : ((n : ℝ) / 5 * (1 / (j : ℝ) ^ 2) + 1 / 5 * (1 / (j : ℝ) ^ 2)) * (5 * (j : ℝ) ^ 3) =
          (n + 1) * j := by field_simp
      rw [e]
      nlinarith only [hj1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have := sum_inv_sq_le J
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith only [this, hn0]
  have := hsum n
  have := hsum L
  linarith only [hA, hB, hsum n, hsum L]

/-- **The shifted node product.** -/
theorem prod_shift_airy {n L : ℕ} (hn : 2 ≤ n) {e : ℕ → ℝ} {v v' δ ρ Eb : ℝ} (he : ∀ k, 0 ≤ e k)
    (hEb : ∀ k, e k ≤ Eb) (hρ : 0 < ρ) (hδ : |v - v'| ≤ δ) (hv : ρ ≤ abs (v - |airyZero n|))
    (hv' : ρ ≤ abs (v' - |airyZero n|))
    (hk : ∀ k : ℕ, 2 ≤ k → k ≠ n → |airyZero k - airyZero n| ≤ 4 * abs (v - |airyZero k|))
    (hk' : ∀ k : ℕ, 2 ≤ k → k ≠ n → |airyZero k - airyZero n| ≤ 4 * abs (v' - |airyZero k|)) :
    ∏ k ∈ Icc 2 L, (1 + e k / (-v' - airyZero k) ^ 2) ≤
      Real.exp (2 * δ * e n / ρ ^ 3 + 128 * Eb * δ * ((n : ℝ) + 1)) *
        ∏ k ∈ Icc 2 L, (1 + e k / (-v - airyZero k) ^ 2) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hEb0 : 0 ≤ Eb := (he 0).trans (hEb 0)
  refine (prod_ratio_le (Icc 2 L) e (fun k => -v - airyZero k) (fun k => -v' - airyZero k)
    (fun k _ => he k)).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun k _ => by
    have := he k; positivity)
  -- the per-node bound
  have hnode : ∀ k ∈ Icc 2 L, |e k / (-v' - airyZero k) ^ 2 - e k / (-v - airyZero k) ^ 2| ≤
      (if k = n then 2 * δ * e n / ρ ^ 3 else 0) +
        (if k = n then 0 else 128 * Eb * δ * (1 / |airyZero k - airyZero n| ^ 3)) := by
    intro k hkm
    have hkm' := mem_Icc.1 hkm
    have hD : |(-v - airyZero k) - (-v' - airyZero k)| ≤ δ := by
      have : (-v - airyZero k) - (-v' - airyZero k) = -(v - v') := by ring
      rw [this, abs_neg]; exact hδ
    have eq : e k / (-v' - airyZero k) ^ 2 - e k / (-v - airyZero k) ^ 2 =
        e k * (1 / (-v' - airyZero k) ^ 2 - 1 / (-v - airyZero k) ^ 2) := by ring
    rw [eq, abs_mul, abs_of_nonneg (he k)]
    have abs1 : ∀ x : ℝ, abs (-x - airyZero k) = abs (x - |airyZero k|) := fun x => by
      rw [abs_of_neg (airyZero_neg k), sub_neg_eq_add, ← abs_neg]; congr 1; ring
    by_cases hkn : k = n
    · subst hkn
      have h1 := inv_sq_diff_le (D := -v - airyZero k) (D' := -v' - airyZero k) hρ
        (by rw [abs1]; exact hv) (by rw [abs1]; exact hv') hD
      simp only [ite_true]
      calc e k * |1 / (-v' - airyZero k) ^ 2 - 1 / (-v - airyZero k) ^ 2| ≤ e k * (2 * δ / ρ ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (he k)
        _ = 2 * δ * e k / ρ ^ 3 + 0 := by ring
    · have hd0 : 0 < |airyZero k - airyZero n| := airy_dist_pos (by omega) (by omega) hkn
      have hρk : |airyZero k - airyZero n| / 4 ≤ |-v - airyZero k| := by
        rw [abs1]; linarith only [hk k hkm'.1 hkn]
      have hρk' : |airyZero k - airyZero n| / 4 ≤ |-v' - airyZero k| := by
        rw [abs1]; linarith only [hk' k hkm'.1 hkn]
      have h1 := inv_sq_diff_le (D := -v - airyZero k) (D' := -v' - airyZero k) (by positivity) hρk hρk' hD
      simp only [hkn, ite_false, zero_add]
      calc e k * |1 / (-v' - airyZero k) ^ 2 - 1 / (-v - airyZero k) ^ 2|
          ≤ Eb * (2 * δ / (|airyZero k - airyZero n| / 4) ^ 3) := by
            refine mul_le_mul (hEb k) h1 (abs_nonneg _) hEb0
        _ = 128 * Eb * δ * (1 / |airyZero k - airyZero n| ^ 3) := by
            field_simp; ring
  refine (Finset.sum_le_sum hnode).trans ?_
  rw [Finset.sum_add_distrib]
  have hnI : n ∈ Icc 2 L ∨ n ∉ Icc 2 L := em _
  have h1 : ∑ k ∈ Icc 2 L, (if k = n then 2 * δ * e n / ρ ^ 3 else 0) ≤ 2 * δ * e n / ρ ^ 3 := by
    rw [Finset.sum_ite_eq' (Icc 2 L) n (fun _ => 2 * δ * e n / ρ ^ 3)]
    split_ifs
    · exact le_rfl
    · positivity [he n]
  have h2 : ∑ k ∈ Icc 2 L, (if k = n then 0 else 128 * Eb * δ * (1 / |airyZero k - airyZero n| ^ 3)) ≤
      128 * Eb * δ * ((n : ℝ) + 1) := by
    have e2 : ∑ k ∈ Icc 2 L, (if k = n then 0 else 128 * Eb * δ * (1 / |airyZero k - airyZero n| ^ 3)) =
        ∑ k ∈ (Icc 2 L).erase n, 128 * Eb * δ * (1 / |airyZero k - airyZero n| ^ 3) := by
      rw [← Finset.sum_erase (Icc 2 L) (f := fun k => if k = n then (0 : ℝ) else
        128 * Eb * δ * (1 / |airyZero k - airyZero n| ^ 3)) (a := n) (by simp)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [e2, ← Finset.mul_sum]
    have := far_sum_le (n := n) (L := L) hn
    have h128 : 0 ≤ 128 * Eb * δ := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this h128, h128]
  linarith only [h1, h2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShift.prod_shift_airy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prod_shift_airy

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShift
