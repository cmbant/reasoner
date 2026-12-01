module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Delta
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAlg

/-!
# FIVE-U package E8, part 91: size bookkeeping for the cell estimate (step C5.3 (3))

With `N = N_split`, `λ = (k_tip c)^{-2/3}`, `ε = c⁻¹ log c`:
* `lam_Npow_le`: `λ n^{2/3} ≤ 1` for `n ≤ N` (`ν_0 ≤ k_tip`);
* `lam_eps_bounds`: `λ N^{-1/3} (5 + log 2N) ≤ K ε` and `λ² ≤ K ε` for `c ≥ max 3 (2/ν_0)` (the size of the defect sum);
* `inv_sq_tail_le`: `∑_{m=a}^{b} 1/m² ≤ 2/a` for `a ≥ 1`.

Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Comb

lemma lam_eq_rpow {c : ℝ} (hc : 0 < c) : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := by
  unfold lam lambdaComb
  rw [Real.mul_rpow kTip_pos.le hc.le]

lemma lam_Npow_le (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip) {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : (n : ℝ) ≤ Nsplit P0 c) : lam c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
  have hk := kTip_pos
  have hN : (Nsplit P0 c : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by have := P0.ν0_pos; positivity)
  have h1 : (n : ℝ) ≤ kTip * c := by
    have : P0.ν0 * c ≤ kTip * c := mul_le_mul_of_nonneg_right hν hc.le
    linarith only [hn, hN, this]
  unfold lam lambdaComb
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, ← Real.div_rpow hn0 (by positivity)]
  exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr h1) (by norm_num)

lemma lam_eps_bounds (P0 : CutoffParams) : ∃ K c1 : ℝ, 0 ≤ K ∧ 3 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    lam c * (Nsplit P0 c : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * Nsplit P0 c)) ≤ K * (c⁻¹ * Real.log c) ∧
      lam c ^ 2 ≤ K * (c⁻¹ * Real.log c) := by
  have hν := P0.ν0_pos
  have hk := kTip_pos
  set K1 : ℝ := (2 / P0.ν0) ^ (1 / 3 : ℝ) * kTip ^ (-(2 / 3) : ℝ) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set K2 : ℝ := kTip ^ (-(4 / 3) : ℝ) with hK2
  refine ⟨K1 * (5 / Real.log 2 + 2) + K2, max 3 (2 / P0.ν0), by positivity, le_max_left _ _, fun c hc => ?_⟩
  have hc3 : 3 ≤ c := (le_max_left _ _).trans hc
  have hcN : 2 / P0.ν0 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc3]
  have h2 : 2 ≤ P0.ν0 * c := by rw [div_le_iff₀ hν, mul_comm] at hcN; linarith only [hcN]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlc : Real.log 2 ≤ Real.log c := Real.log_le_log (by norm_num) (by linarith only [hc3])
  have hlc1 : 1 ≤ Real.log c := by
    have h3 : Real.exp 1 ≤ c := by
      have := Real.exp_one_lt_d9; linarith only [this, hc3]
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have hN : P0.ν0 * c / 2 ≤ (Nsplit P0 c : ℝ) := by
    have := Nat.lt_floor_add_one (P0.ν0 * c)
    unfold Nsplit; linarith only [this, h2]
  have hNu : (Nsplit P0 c : ℝ) ≤ c := by
    have := Nat.floor_le (show 0 ≤ P0.ν0 * c by positivity)
    have h4 := P0.ν0_lt_one
    unfold Nsplit
    nlinarith only [this, h4, hc0]
  have hN0 : 0 < (Nsplit P0 c : ℝ) := by
    have : 0 < P0.ν0 * c / 2 := by positivity
    linarith only [hN, this]
  -- N^{-1/3} ≤ (2/ν0)^{1/3} c^{-1/3}
  have hN13 : (Nsplit P0 c : ℝ) ^ (-(1 / 3) : ℝ) ≤ (2 / P0.ν0) ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ) := by
    calc (Nsplit P0 c : ℝ) ^ (-(1 / 3) : ℝ) ≤ (P0.ν0 * c / 2) ^ (-(1 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN (by norm_num)
      _ = _ := by
          rw [show P0.ν0 * c / 2 = (P0.ν0 / 2) * c by ring, Real.mul_rpow (by positivity) hc0.le,
            Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
          congr 2
          field_simp
  have hlam : lam c * c ^ (-(1 / 3) : ℝ) = kTip ^ (-(2 / 3) : ℝ) * c⁻¹ := by
    rw [lam_eq_rpow hc0, mul_assoc, ← Real.rpow_add hc0, show (-(2 / 3) + -(1 / 3) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hlog : 5 + Real.log (2 * Nsplit P0 c) ≤ (5 / Real.log 2 + 2) * Real.log c := by
    have h5 : Real.log (2 * Nsplit P0 c) ≤ 2 * Real.log c := by
      rw [Real.log_mul (by norm_num) hN0.ne']
      have := Real.log_le_log hN0 hNu
      linarith only [this, hlc]
    have h6 : 5 ≤ 5 / Real.log 2 * Real.log c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith only [hlc]
    nlinarith only [h5, h6]
  have hlogN : 0 ≤ Real.log (2 * Nsplit P0 c) :=
    Real.log_nonneg (by have := (UpperE1.nsplit_ge P0 hcN).1; linarith only [this])
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hlam0 : 0 ≤ lam c := (lam_pos' hc0).le
  constructor
  · calc lam c * (Nsplit P0 c : ℝ) ^ (-(1 / 3) : ℝ) * (5 + Real.log (2 * Nsplit P0 c))
        ≤ lam c * ((2 / P0.ν0) ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ)) * ((5 / Real.log 2 + 2) * Real.log c) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hN13 hlam0) hlog (by linarith only [hlogN])
            (by positivity)
      _ = K1 * (5 / Real.log 2 + 2) * (c⁻¹ * Real.log c) := by
          have : lam c * ((2 / P0.ν0) ^ (1 / 3 : ℝ) * c ^ (-(1 / 3) : ℝ)) =
              (2 / P0.ν0) ^ (1 / 3 : ℝ) * (lam c * c ^ (-(1 / 3) : ℝ)) := by ring
          rw [this, hlam, hK1]; ring
      _ ≤ _ := by
          have : 0 ≤ K1 * (5 / Real.log 2 + 2) * (c⁻¹ * Real.log c) := by positivity
          have h7 : 0 ≤ K2 * (c⁻¹ * Real.log c) := by positivity
          nlinarith only [this, h7]
  · have e : lam c ^ 2 = K2 * c ^ (-(4 / 3) : ℝ) := by
      rw [lam_eq_rpow hc0, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (c ^ (-(2 / 3) : ℝ)),
        ← Real.rpow_mul hc0.le, ← Real.rpow_mul hk.le, hK2]
      norm_num
    have h8 : c ^ (-(4 / 3) : ℝ) ≤ c⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hc3]) (by norm_num)
    have h9 : c⁻¹ ≤ c⁻¹ * Real.log c := by nlinarith only [hlc1, hci]
    have hK2p : 0 ≤ K2 := by positivity
    have h10 : K2 * c ^ (-(4 / 3) : ℝ) ≤ K2 * (c⁻¹ * Real.log c) :=
      mul_le_mul_of_nonneg_left (h8.trans h9) hK2p
    have : 0 ≤ K1 * (5 / Real.log 2 + 2) * (c⁻¹ * Real.log c) := by positivity
    rw [e]
    nlinarith only [h10, this]

lemma inv_sq_tail_le {a b : ℕ} (ha : 1 ≤ a) : ∑ m ∈ Icc a b, 1 / (m : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  by_cases hab : a ≤ b
  · have key : ∀ b : ℕ, a ≤ b → ∑ m ∈ Icc a b, 1 / (m : ℝ) ^ 2 ≤ 2 * (1 / (a : ℝ) - 1 / ((b : ℝ) + 1)) := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base =>
        simp only [Icc_self, sum_singleton]
        rw [show 2 * (1 / (a : ℝ) - 1 / ((a : ℝ) + 1)) = 2 / ((a : ℝ) * ((a : ℝ) + 1)) by
          field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith only [ha0, ha1, mul_pos ha0 ha0]
      | succ k hk ih =>
        rw [sum_Icc_succ_top (by omega)]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have h1 : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1)) := by
          push_cast
          rw [show 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1)) = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) by
            field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hk0]
        push_cast at ih h1 ⊢
        linarith only [ih, h1]
    have := key b hab
    have h2 : 0 ≤ 1 / ((b : ℝ) + 1) := by positivity
    calc _ ≤ _ := this
      _ ≤ 2 / (a : ℝ) := by
          have : 2 / (a : ℝ) = 2 * (1 / (a : ℝ)) := by ring
          rw [this]; nlinarith only [h2]
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.lam_Npow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_Npow_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.lam_eps_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_eps_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.inv_sq_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_sq_tail_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
