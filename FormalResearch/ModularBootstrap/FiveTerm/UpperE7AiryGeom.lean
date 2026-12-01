module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearSite
public import FormalResearch.Special.AiryZeroSpacing

/-!
# FIVE-U package E7, part 66: geometry of the Airy cells

For `n ≥ 2` and `v` in the Airy cell of `a_n`: `|v - |a_n|| ≤ 3 n^{-1/3}` (`airy_cell_near`), the cell has `v`-width at most
`5 n^{-1/3}` (`airy_cell_width`), and `v` is at distance `≥ (2/5) n^{-1/3}` from the neighbouring zeros `|a_{n±1}|`
(`airy_cell_far`).  Inputs: `airyZero_gap_bounds`, `airyZero_abs_sub_ge`, `cell_half`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special
  FormalResearch.ModularBootstrap.FiveTerm.UpperA4Wpt

lemma rpow_half_le {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ ((2 * n : ℝ)) ^ (-(1 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.mul_rpow (by norm_num) hn0.le]
  have : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : 0 ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hn0.le _
  nlinarith only [this, h2]

lemma rpow_pred_le {n : ℕ} (hn : 3 ≤ n) :
    ((n - 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm : (n : ℝ) / 8 ≤ ((n - 1 : ℕ) : ℝ) := by
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [this]; linarith
  have h1 : ((n - 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) ≤ ((n : ℝ) / 8) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hm (by norm_num)
  rw [Real.div_rpow hn0.le (by norm_num)] at h1
  have h8 : (8 : ℝ) ^ (-(1 / 3) : ℝ) = 1 / 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  rw [h8] at h1
  calc _ ≤ (n : ℝ) ^ (-(1 / 3) : ℝ) / (1 / 2) := h1
    _ = _ := by ring

/-- `|a_{n+1}| - |a_n| ≤ 2.05 n^{-1/3}` and `|a_n| - |a_{n-1}| ≤ 6 n^{-1/3}` for `n ≥ 2`. -/
lemma airy_gaps_le {n : ℕ} (hn : 2 ≤ n) :
    airyZero n - airyZero (n + 1) ≤ 2.05 * (n : ℝ) ^ (-(1 / 3) : ℝ) ∧
      airyZero (n - 1) - airyZero n ≤ 6 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
  refine ⟨(airyZero_gap_bounds hn).2, ?_⟩
  rcases (show n = 2 ∨ 3 ≤ n by omega) with h2 | h3
  · subst h2
    have h1 := airyZero_one
    have h22 := airyZero_two
    have hh : (1 / 2 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num
    norm_num at h1 h22 ⊢
    norm_num at hh
    linarith [h1.1, h1.2, h22.1, h22.2]
  · have hb := (airyZero_gap_bounds (by omega : 2 ≤ n - 1)).2
    have e : n - 1 + 1 = n := by omega
    rw [e] at hb
    have := rpow_pred_le h3
    have hp' : 0 ≤ ((n - 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith only [hb, this, hp, hp']

theorem airy_cell_near {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hc : AiryCell n v) :
    |v - (|airyZero n|)| ≤ 3 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨g1, g2⟩ := airy_gaps_le hn
  have han : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg _)
  have han1 : |airyZero (n - 1)| = -airyZero (n - 1) := abs_of_neg (airyZero_neg _)
  have han2 : |airyZero (n + 1)| = -airyZero (n + 1) := abs_of_neg (airyZero_neg _)
  rw [han1, han] at h1; rw [han, han2] at h2
  rw [han, abs_le]
  have hp := Real.rpow_pos_of_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)) (-(1 / 3) : ℝ)
  constructor <;> nlinarith only [h1, h2, g1, g2, hp]

theorem airy_cell_width {n : ℕ} (hn : 2 ≤ n) :
    (|airyZero n| + |airyZero (n + 1)|) / 2 - (|airyZero (n - 1)| + |airyZero n|) / 2 ≤ 5 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨g1, g2⟩ := airy_gaps_le hn
  have han : |airyZero n| = -airyZero n := abs_of_neg (airyZero_neg _)
  have han1 : |airyZero (n - 1)| = -airyZero (n - 1) := abs_of_neg (airyZero_neg _)
  have han2 : |airyZero (n + 1)| = -airyZero (n + 1) := abs_of_neg (airyZero_neg _)
  rw [han1, han, han2]
  have hp := Real.rpow_pos_of_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)) (-(1 / 3) : ℝ)
  nlinarith only [g1, g2, hp]

theorem airy_cell_far {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hc : AiryCell n v) {k : ℕ} (hk : 1 ≤ k) (hkn : k = n + 1 ∨ k + 1 = n) :
    (2 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ |-v - airyZero k| := by
  have hne : k ≠ n := by omega
  have h1 := cell_half hn hc hk hne
  have h2 := airyZero_abs_sub_ge (k := k) (n := n) hk (by omega) hne
  have hab : |(n : ℝ) - k| = 1 := by
    rcases hkn with h | h
    · subst h; push_cast; rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring]; simp
    · have : (n : ℝ) = k + 1 := by exact_mod_cast h.symm
      rw [this]; simp
  rw [hab] at h2
  have hmax : ((max n k : ℕ) : ℝ) ≤ 2 * n := by
    have : max n k ≤ 2 * n := by omega
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hmpos : (0 : ℝ) < ((max n k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n k)
  have h3 : (2 * (n : ℝ)) ^ (-(1 / 3) : ℝ) ≤ ((max n k : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hmpos hmax (by norm_num)
  have h4 := rpow_half_le hn1
  have hp := Real.rpow_pos_of_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)) (-(1 / 3) : ℝ)
  nlinarith only [h1, h2, h3, h4, hp]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airy_cell_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_cell_far

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airy_cell_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_cell_near

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airy_cell_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_cell_width

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
