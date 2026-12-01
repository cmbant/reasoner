module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellCrude
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CellHigh
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5VPrime

/-!
# FIVE-U package E8, part 98: data for the uniform assembly of clause (iii)

* `inv_airyAi'_sq_lower`: `∃ V_l > 0, ∀ n ≥ 1, V_l n^{-1/3} ≤ 1/Ai'(a_n)²` (for large `n` from `inv_airyAi'_sq_close` and
  `airySite1_lower`; the finitely many remaining `n` by positivity of `1/Ai'(a_n)²`);
* `abs_sub_le_gate`: the gate dichotomy: if `0 ≤ Π ≤ C_r T` and `X ≥ 0` bounds `|Π - T|/T` by `2X` whenever `X ≤ 1`, then
  `|Π - T| ≤ (C_r + 2) X T` unconditionally.

Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

lemma inv_airyAi'_sq_pos (n : ℕ) : 0 < 1 / airyAi' (airyZero n) ^ 2 := by
  have hderiv : airyAi' (airyZero n) ≠ 0 := fun h0 =>
    airyAi_ne_zero_of_deriv_zero h0 (airyAi_airyZero n)
  positivity

theorem inv_airyAi'_sq_lower : ∃ Vl : ℝ, 0 < Vl ∧ ∀ n : ℕ, 1 ≤ n →
    Vl * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2 := by
  obtain ⟨Ca, hCa, na, hna⟩ := inv_airyAi'_sq_close
  have hκ : 0 < kappaComb := kappaComb_pos
  -- the large range
  set B : ℕ := max na (⌈Real.sqrt (2 * Ca)⌉₊ + 1) with hB
  have hlarge : ∀ n : ℕ, B ≤ n → kappaComb / 16 * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2 := by
    intro n hn
    have hnna : na ≤ n := (le_max_left _ _).trans hn
    have hnC : ⌈Real.sqrt (2 * Ca)⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hn0 : (0 : ℝ) < n := by linarith only [hn1]
    have hsq : Real.sqrt (2 * Ca) ≤ n := by
      have h1 : Real.sqrt (2 * Ca) ≤ (⌈Real.sqrt (2 * Ca)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈Real.sqrt (2 * Ca)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnC
      push_cast at h2
      linarith only [h1, h2]
    have hCn : Ca * (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [rpow_neg_two_eq hn0, mul_one_div, div_le_iff₀ (by positivity)]
      have h1 : 2 * Ca ≤ (n : ℝ) ^ 2 := by
        have := Real.sq_sqrt (show 0 ≤ 2 * Ca by positivity)
        nlinarith only [this, hsq, Real.sqrt_nonneg (2 * Ca)]
      linarith only [h1]
    have hs := airySite1_lower (t := (n : ℝ)) hn1
    have hcl := hna n hnna
    have hσ : 0 ≤ kappaComb * airySite1 n := by
      have : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
      have : 0 < airySite1 n := lt_of_lt_of_le (by positivity) hs
      positivity
    have h2 := (abs_le.mp hcl).1
    have h3 : (1 / 2) * (kappaComb * airySite1 n) ≤ 1 / airyAi' (airyZero n) ^ 2 := by
      nlinarith only [h2, mul_le_mul_of_nonneg_right hCn hσ]
    have h4 : kappaComb / 16 * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ (1 / 2) * (kappaComb * airySite1 n) := by
      nlinarith only [mul_le_mul_of_nonneg_left hs hκ.le]
    exact h4.trans h3
  -- the finite range
  have hfin : ∃ m : ℝ, 0 < m ∧ ∀ n ∈ Finset.Icc 1 B, m ≤ 1 / airyAi' (airyZero n) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hne : (Finset.Icc 1 B).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨n0, hn0m, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 B)
      (fun n : ℕ => 1 / airyAi' (airyZero n) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) hne
    refine ⟨_, ?_, hmin⟩
    have h1 : 1 ≤ n0 := (Finset.mem_Icc.mp hn0m).1
    have : (0 : ℝ) < n0 := by exact_mod_cast (by omega : 0 < n0)
    have := inv_airyAi'_sq_pos n0
    positivity
  obtain ⟨m, hm0, hm⟩ := hfin
  refine ⟨min m (kappaComb / 16), lt_min hm0 (by positivity), fun n hn1 => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases le_or_gt B n with hB' | hB'
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn0.le _)).trans (hlarge n hB')
  · have h := hm n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
    have e : (n : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have hp : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
    have h2 : min m (kappaComb / 16) * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ m * (n : ℝ) ^ (-(1 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
    have h3 : m * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h hp.le
      calc m * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / airyAi' (airyZero n) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) := this
        _ = 1 / airyAi' (airyZero n) ^ 2 := by rw [mul_assoc, mul_comm ((n : ℝ) ^ (1 / 3 : ℝ)), e, mul_one]
    exact h2.trans h3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.inv_airyAi'_sq_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_airyAi'_sq_lower

/-- **The gate dichotomy.** -/
lemma abs_sub_le_gate {Pi T Cr X : ℝ} (h0 : 0 ≤ Pi) (hT : 0 ≤ T) (hX : 0 ≤ X) (hcr : Pi ≤ Cr * T)
    (hg : X ≤ 1 → |Pi - T| ≤ 2 * X * T) : |Pi - T| ≤ (|Cr| + 2) * X * T := by
  rcases le_or_gt X 1 with h | h
  · refine (hg h).trans ?_
    have : 0 ≤ |Cr| := abs_nonneg _
    nlinarith only [mul_nonneg hX hT, this]
  · have h1 := abs_sub_le_of_crude h0 hT hcr
    refine h1.trans ?_
    have h2 : (Cr + 1) * T ≤ (|Cr| + 2) * T := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self Cr]) hT
    have h3 : (|Cr| + 2) * T ≤ (|Cr| + 2) * X * T := by
      have : 0 ≤ (|Cr| + 2) * T := by have := abs_nonneg Cr; positivity
      nlinarith only [this, h]
    linarith only [h2, h3]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
