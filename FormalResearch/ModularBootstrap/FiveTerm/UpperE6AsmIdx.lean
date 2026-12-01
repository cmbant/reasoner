module

public import Mathlib

/-!
# FIVE-U package E6, step S8 (N3): the tip index `K₁`

For the assembly `K₁ = ⌊N/R'⌋ - 1`, `N = N_split ≈ ν₀ c`.  `k1_params`: for `c` large (depending on `ν₀, R', M`), with
`R' ≥ 4`, `2 R' ≤ M ν₀`, the index `K₁` satisfies the arithmetic side conditions of `tip_sum_core`, `s5_chiTilde` (`q = 2R'`) and
`hole_stitch` (`k₀ = K₁ + 1`).  Class: proved (pure real/nat arithmetic).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

theorem k1_params (ν0 R' M : ℝ) (hν0 : 0 < ν0) (hR : 4 ≤ R') (hM : 1 ≤ M) (hMR : 2 * R' ≤ M * ν0) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ N : ℕ, ν0 * c - 1 < N → (N : ℝ) ≤ ν0 * c →
      ∃ K1 : ℕ, 2 ≤ K1 ∧ R' * ((K1 : ℝ) + 1) ≤ N ∧ c ≤ M * K1 ∧ ν0 * c / (2 * R') ≤ K1 + 1 / 2 ∧
        (K1 : ℝ) + 1 / 2 ≤ N ∧ c / Real.log c ≤ K1 ∧ 4 * (K1 + 1) ≤ N := by
  refine ⟨max (max 1 (3 * M)) (max ((5 * R' + 2 + 4 * R') / ν0 + 1) (Real.exp (2 * R' / ν0))), le_max_of_le_left (le_max_left _ _),
    fun c hc N hN1 hN2 => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hc3⟩, hc4, hc5⟩ := hc
  have hc0 : 0 < c := by linarith
  have hR0 : 0 < R' := by linarith
  have hνc : 5 * R' + 2 + 4 * R' ≤ ν0 * c := by
    have := (div_le_iff₀ hν0).1 (by linarith : (5 * R' + 2 + 4 * R') / ν0 ≤ c)
    linarith
  set q : ℝ := (N : ℝ) / R' with hq
  have hq0 : 0 ≤ q := by positivity
  have hqN : R' * q = N := by rw [hq]; field_simp
  have hfq := Nat.floor_le hq0
  have hfq1 := Nat.lt_floor_add_one q
  set f : ℕ := ⌊q⌋₊ with hf
  have hq5 : 5 ≤ q := by
    rw [hq, le_div_iff₀ hR0]; nlinarith only [hN1, hνc, hR0]
  have hf4 : 4 ≤ f := by
    have : (4 : ℝ) < f + 1 := lt_of_le_of_lt (by linarith) hfq1
    have h2 : (3 : ℝ) < f := by linarith
    exact_mod_cast (by linarith : (4 : ℝ) ≤ f)
  have hf1 : 1 ≤ f := by omega
  refine ⟨f - 1, by omega, ?_⟩
  have hK1 : ((f - 1 : ℕ) : ℝ) = (f : ℝ) - 1 := by
    rw [Nat.cast_sub hf1]; simp
  rw [hK1]
  have hRf : R' * (f : ℝ) ≤ N := by rw [← hqN]; exact mul_le_mul_of_nonneg_left hfq hR0.le
  have hqlow : (ν0 * c - 1) / R' < q := by rw [hq]; exact div_lt_div_of_pos_right hN1 hR0
  have hqlow' : ν0 * c - 1 < R' * q := by
    have := (div_lt_iff₀ hR0).1 hqlow; linarith
  have hRq := mul_lt_mul_of_pos_left hfq1 hR0
  have hge1 : ν0 * c / (2 * R') ≤ (f : ℝ) - 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hRq, hqlow', hνc, hR0]
  have hlog : 2 * R' / ν0 ≤ Real.log c := (Real.le_log_iff_exp_le hc0).2 hc5
  have hlogpos : 0 < 2 * R' / ν0 := by positivity
  have hfr : (4 : ℝ) * f ≤ N := by nlinarith only [hRf, hR, hf4]
  have hf0 : (0 : ℝ) ≤ f := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (f : ℝ) - 1 + 1 = f := by ring
    rw [this]; exact hRf
  · have h1 := mul_lt_mul_of_pos_left hqlow' (by linarith : 0 < M)
    have h2 : 2 * R' * c ≤ M * ν0 * c := by nlinarith only [hMR, hc0]
    have h3 : R' * (M * (((f : ℝ) - 1))) ≥ R' * c := by
      nlinarith only [h1, h2, hRq, hc3, hR, hM, hc0, hR0]
    have := le_of_mul_le_mul_left h3 hR0
    exact this
  · linarith only [hge1]
  · nlinarith only [hRf, hR, hf0]
  · calc c / Real.log c ≤ c / (2 * R' / ν0) := by
          apply div_le_div_of_nonneg_left hc0.le hlogpos hlog
      _ = ν0 * c / (2 * R') := by field_simp
      _ ≤ (f : ℝ) - 1 := hge1
  · have : ((4 * (f - 1 + 1) : ℕ) : ℝ) ≤ N := by
      have e : f - 1 + 1 = f := by omega
      rw [e]; push_cast; exact hfr
    exact_mod_cast this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.k1_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k1_params

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
