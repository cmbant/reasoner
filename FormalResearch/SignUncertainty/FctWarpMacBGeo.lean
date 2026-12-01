/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacRSharp
public import FormalResearch.SignUncertainty.FctWarpMacRBounds
public import FormalResearch.SignUncertainty.FctMLarge
public import FormalResearch.SignUncertainty.FctWarpMacBIbp

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: derivative bounds of the dispersion `R` on the saddle range

`R = farR`, `m = uctM`, `τ₁ = c^{-1/4}`.  For a fixed `τ_a > 0` and `τ_a/2 ≤ t ≤ 4 c^{1/4}`:
`q / t ≤ R'(t) ≤ 2 / t`, `|R''(t)| ≤ K₂ t⁻²`, `|R'''(t)| ≤ K₃ t⁻³` (`R_window`), and for `t ≥ 1`, `|R^{(j)}(t)| ≤ K_g` (`R_glob`).
These are `m^{(j)} ≍ t^{-j}` (`uctM_deriv_symbol`, `mPrime_bounds`) plus the sharp error `farR_err_sharp`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma deriv_uctM_eq {t : ℝ} (ht : 0 < t) : deriv uctM t = mPrime t :=
  (FctSym.hasDerivAt_uctM' ht).deriv

lemma deriv_uctM_le {t : ℝ} (ht : 0 < t) : deriv uctM t ≤ 1 / t := by
  rw [deriv_uctM_eq ht]
  unfold mPrime
  have : 0 < π / Real.sinh (π * t) := div_pos Real.pi_pos (Real.sinh_pos_iff.mpr (by positivity))
  linarith only [this]

lemma deriv_uctM_ge {t : ℝ} (ht : 0 < t) : t / (1 + t ^ 2) ≤ deriv uctM t := by
  rw [deriv_uctM_eq ht]; exact (mPrime_bounds ht).1

/-- `|m^{(j)}(t)| ≤ A_{j-1} t^{-j}` for `j ≥ 1`. -/
lemma iteratedDeriv_uctM_le : ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧
    ∀ j t, 1 ≤ j → 0 < t → |iteratedDeriv j uctM t| ≤ A j / t ^ j := by
  obtain ⟨A, hA0, hA⟩ := FctSym.uctM_deriv_symbol
  refine ⟨fun j => A (j - 1), fun k => hA0 _, fun j t hj ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_succ']
  have := hA k t ht
  simpa [div_eq_mul_inv] using this

/-- **Error of `R` against `m` on the saddle range.** -/
lemma R_err_window (kind : StripKernelChoice) {τa : ℝ} (hτa : 0 < τa) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ {ε c α : ℝ}, (ε = 1 ∨ ε = -1) → 16 ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ t : ℝ, τa / 2 ≤ t → t ≤ 4 * c ^ (1 / 4 : ℝ) →
        |iteratedDeriv j (farRK kind K4 ε c α) t - iteratedDeriv j uctM t| ≤ Ke * c ^ (-(1 / 4 : ℝ)) / t ^ j := by
  obtain ⟨D, hD0, hD⟩ := farR_err_sharp kind
  refine ⟨(D 1 + D 2 + D 3) * (1 + K4) * (64 + 2 / τa), by
    have := hD0 1; have := hD0 2; have := hD0 3
    positivity, ?_⟩
  intro ε c α hε hc hτD hK4τ hα j hj1 hj3 t ht ht4
  have hc0 : 0 < c := by linarith only [hc]
  have hXdef : c ^ (-(1 / 4 : ℝ)) = (c ^ (1 / 4 : ℝ))⁻¹ := by rw [Real.rpow_neg hc0.le]
  have hX4 : (c ^ (1 / 4 : ℝ)) ^ 4 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hX2 : 2 ≤ c ^ (1 / 4 : ℝ) := by
    have : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]; exact Real.rpow_le_rpow (by norm_num) hc (by norm_num)
  set X := c ^ (1 / 4 : ℝ) with hXd
  have hX0 : 0 < X := by linarith only [hX2]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hmain := hD hK4 hε hc hτD hK4τ hα j t ht0
  have hc4 : c⁻¹ = (X ^ 4)⁻¹ := by rw [hX4]
  rw [hXdef] at hmain ⊢
  have hcinv : ((X⁻¹) ^ 4) = (X ^ 4)⁻¹ := inv_pow X 4
  have hDj : D j ≤ D 1 + D 2 + D 3 := by
    have := hD0 1; have := hD0 2; have := hD0 3; have := hD0 0
    interval_cases j <;> linarith
  have htj : 0 < t ^ j := pow_pos ht0 j
  have hXj : X ^ j ≤ X ^ 3 := pow_le_pow_right₀ (by linarith only [hX2]) hj3
  have h4j : (4 : ℝ) ^ j ≤ 64 := by
    calc (4 : ℝ) ^ j ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hj3
      _ = 64 := by norm_num
  have hA : (X⁻¹) ^ 4 * t ^ j ≤ 64 * X⁻¹ := by
    have h1 : t ^ j ≤ (4 * X) ^ j := pow_le_pow_left₀ ht0.le ht4 j
    have h2 : (4 * X) ^ j ≤ 64 * X ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul h4j hXj (by positivity) (by norm_num)
    have h3 : (X⁻¹) ^ 4 * (64 * X ^ 3) = 64 * X⁻¹ := by
      field_simp
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans h3.le
  have hB : (X⁻¹) ^ 6 * ((t ^ (j + 1))⁻¹) * t ^ j ≤ (2 / τa) * X⁻¹ := by
    have hXi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hX2])
    have hXi0 : 0 < X⁻¹ := inv_pos.mpr hX0
    have h5 : (X⁻¹) ^ 5 ≤ 1 := pow_le_one₀ hXi0.le hXi
    have : (t ^ (j + 1))⁻¹ * t ^ j = t⁻¹ := by
      rw [pow_succ]; field_simp
    have h6 : t⁻¹ ≤ 2 / τa := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht0 hτa]; linarith only [ht]
    calc (X⁻¹) ^ 6 * ((t ^ (j + 1))⁻¹) * t ^ j = (X⁻¹) ^ 6 * ((t ^ (j + 1))⁻¹ * t ^ j) := by ring
      _ = (X⁻¹) ^ 6 * t⁻¹ := by rw [this]
      _ ≤ (X⁻¹) * (2 / τa) := by
          have : (X⁻¹) ^ 6 ≤ X⁻¹ := by
            calc (X⁻¹) ^ 6 = X⁻¹ * (X⁻¹) ^ 5 := by ring
              _ ≤ X⁻¹ * 1 := mul_le_mul_of_nonneg_left h5 hXi0.le
              _ = X⁻¹ := mul_one _
          exact mul_le_mul this h6 (inv_nonneg.mpr ht0.le) hXi0.le
      _ = (2 / τa) * X⁻¹ := by ring
  have hK : 0 ≤ (1 + K4) := by linarith only [hK4]
  calc _ ≤ D j * (1 + K4) * ((X⁻¹) ^ 4 + (X⁻¹) ^ 6 * (t ^ (j + 1))⁻¹) := hmain
    _ ≤ (D 1 + D 2 + D 3) * (1 + K4) * ((X⁻¹) ^ 4 + (X⁻¹) ^ 6 * (t ^ (j + 1))⁻¹) := by
        have h0 : 0 ≤ (X⁻¹) ^ 4 + (X⁻¹) ^ 6 * (t ^ (j + 1))⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDj hK) h0
    _ = (D 1 + D 2 + D 3) * (1 + K4) * (((X⁻¹) ^ 4 * t ^ j + (X⁻¹) ^ 6 * ((t ^ (j + 1))⁻¹) * t ^ j) / t ^ j) := by
        field_simp
    _ ≤ (D 1 + D 2 + D 3) * (1 + K4) * ((64 * X⁻¹ + (2 / τa) * X⁻¹) / t ^ j) := by
        have hD123 : 0 ≤ (D 1 + D 2 + D 3) * (1 + K4) := by
          have := hD0 1; have := hD0 2; have := hD0 3
          positivity
        refine mul_le_mul_of_nonneg_left ?_ hD123
        exact div_le_div_of_nonneg_right (add_le_add hA hB) htj.le
    _ = (D 1 + D 2 + D 3) * (1 + K4) * (64 + 2 / τa) * X⁻¹ / t ^ j := by ring

/-- **Derivative bounds of `R` on the saddle range** (see the module docstring). -/
theorem R_window (kind : StripKernelChoice) {τa : ℝ} (hτa : 0 < τa) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ q K2 K3 c₀ : ℝ, 0 < q ∧ 0 ≤ K2 ∧ 0 ≤ K3 ∧ 16 ≤ c₀ ∧
      ∀ {ε c α : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        ∀ t : ℝ, τa / 2 ≤ t → t ≤ 4 * c ^ (1 / 4 : ℝ) →
          q / t ≤ iteratedDeriv 1 (farRK kind K4 ε c α) t ∧ iteratedDeriv 1 (farRK kind K4 ε c α) t ≤ 2 / t ∧
          |iteratedDeriv 2 (farRK kind K4 ε c α) t| ≤ K2 / t ^ 2 ∧ |iteratedDeriv 3 (farRK kind K4 ε c α) t| ≤ K3 / t ^ 3 := by
  obtain ⟨Ke, hKe0, hKe⟩ := R_err_window kind hτa hK4
  obtain ⟨A, hA0, hA⟩ := iteratedDeriv_uctM_le
  set q0 : ℝ := (τa / 2) ^ 2 / (1 + (τa / 2) ^ 2) with hq0
  have hq0pos : 0 < q0 := by positivity
  -- the smallness threshold
  obtain ⟨c₁, hc₁1, hc₁⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := q0 / (2 * (Ke + 1)) / 2) (by norm_num) (by positivity)
  refine ⟨q0 / 2, A 2 + 1, A 3 + 1, max c₁ 16, by positivity, by linarith [hA0 2], by linarith [hA0 3],
    le_max_right _ _, ?_⟩
  intro ε c α hε hc hτD hK4τ hα t ht ht4
  have hc16 : 16 ≤ c := (le_max_right _ _).trans hc
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans hc
  have hτ₁le := hc₁ c hcc₁
  have hc0 : 0 < c := by linarith only [hc16]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hτ₁0 : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have herr : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDeriv j (farRK kind K4 ε c α) t - iteratedDeriv j uctM t| ≤ q0 / 2 / t ^ j := by
    intro j hj1 hj3
    refine (hKe hε hc16 hτD hK4τ hα j hj1 hj3 t ht ht4).trans ?_
    have htj : 0 < t ^ j := pow_pos ht0 j
    rw [div_le_div_iff_of_pos_right htj]
    have : Ke * c ^ (-(1 / 4 : ℝ)) ≤ Ke * (q0 / (2 * (Ke + 1)) / 2) := mul_le_mul_of_nonneg_left hτ₁le hKe0
    have h2 : Ke * (q0 / (2 * (Ke + 1)) / 2) ≤ q0 / 2 := by
      have : Ke / (Ke + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc Ke * (q0 / (2 * (Ke + 1)) / 2) = q0 / 4 * (Ke / (Ke + 1)) := by field_simp; ring
        _ ≤ q0 / 4 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ q0 / 2 := by linarith
    linarith only [this, h2]
  have h1 := herr 1 le_rfl (by norm_num)
  have h2 := herr 2 (by norm_num) (by norm_num)
  have h3 := herr 3 (by norm_num) (by norm_num)
  simp only [iteratedDeriv_one, pow_one] at h1 ⊢
  have hm1 : deriv uctM t ≤ 1 / t := deriv_uctM_le ht0
  have hq1le : q0 ≤ 1 := by
    rw [hq0, div_le_one (by positivity)]; linarith [sq_nonneg (τa / 2)]
  have hqe : q0 * (1 + (τa / 2) ^ 2) = (τa / 2) ^ 2 := by
    rw [hq0]; field_simp
  have hm1' : q0 / t ≤ deriv uctM t := by
    refine le_trans ?_ (deriv_uctM_ge ht0)
    rw [div_le_div_iff₀ ht0 (by positivity)]
    have ht2 : (τa / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
    have hp := mul_nonneg (sub_nonneg.2 hq1le) (sub_nonneg.2 ht2)
    nlinarith only [hp, hqe, hq0pos]
  have hd1 := (abs_le.mp h1)
  have hq2 : q0 / 2 / t ≤ q0 / t := by
    rw [div_le_div_iff_of_pos_right ht0]; linarith
  have hq3 : q0 / 2 / t ≤ 1 / t := by
    rw [div_le_div_iff_of_pos_right ht0]
    linarith only [hq1le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : q0 / t - q0 / 2 / t ≤ deriv (farRK kind K4 ε c α) t := by linarith only [hd1.1, hm1']
    have e : q0 / t - q0 / 2 / t = q0 / 2 / t := by ring
    linarith only [this, e]
  · have : deriv (farRK kind K4 ε c α) t ≤ 1 / t + q0 / 2 / t := by linarith only [hd1.2, hm1]
    have e : 1 / t + q0 / 2 / t ≤ 2 / t := by
      have : q0 / 2 / t ≤ 1 / t := hq3
      have e2 : 2 / t = 1 / t + 1 / t := by ring
      linarith only [this, e2]
    linarith only [this, e]
  · have hm2 := hA 2 t (by norm_num) ht0
    have hab := abs_sub_abs_le_abs_sub (iteratedDeriv 2 (farRK kind K4 ε c α) t) (iteratedDeriv 2 uctM t)
    have hq1 : q0 / 2 / t ^ 2 ≤ 1 / t ^ 2 := by
      rw [div_le_div_iff_of_pos_right (pow_pos ht0 2)]
      linarith only [hq1le]
    have : (A 2 + 1) / t ^ 2 = A 2 / t ^ 2 + 1 / t ^ 2 := by ring
    linarith only [hab, h2, hm2, hq1, this]
  · have hm3 := hA 3 t (by norm_num) ht0
    have hab := abs_sub_abs_le_abs_sub (iteratedDeriv 3 (farRK kind K4 ε c α) t) (iteratedDeriv 3 uctM t)
    have hq1 : q0 / 2 / t ^ 3 ≤ 1 / t ^ 3 := by
      rw [div_le_div_iff_of_pos_right (pow_pos ht0 3)]
      linarith only [hq1le]
    have : (A 3 + 1) / t ^ 3 = A 3 / t ^ 3 + 1 / t ^ 3 := by ring
    linarith only [hab, h3, hm3, hq1, this]

/-- Bundled hypotheses on the zero pair data. -/
structure Zp (kind : StripKernelChoice) (K4 ε c α : ℝ) : Prop where
  hK4 : 1 ≤ K4
  hε : ε = 1 ∨ ε = -1
  hc : 16 ≤ c
  hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose
  hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1
  hα : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2

/-- **Global derivative bounds of `R`**: `|R^{(i)}(t)| ≤ K_g edgeW(t)^{-i}` for `1 ≤ i ≤ n`, `t > 0`. -/
theorem R_glob (kind : StripKernelChoice) (n : ℕ) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ Kg c₀ : ℝ, 0 ≤ Kg ∧ 16 ≤ c₀ ∧ ∀ {ε c α : ℝ}, Zp kind K4 ε c α → c₀ ≤ c →
      ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ t : ℝ, 0 < t →
        |iteratedDeriv i (farRK kind K4 ε c α) t| ≤ Kg * edgeW t ^ (-(i : ℤ)) := by
  obtain ⟨KR, D, c₁, hKR0, hD0, hc₁, hrel⟩ := farR_rel_bounds kind n
  obtain ⟨D', hD'0, hD'⟩ := farR_err_sharp kind
  obtain ⟨A, hA0, hA⟩ := iteratedDeriv_uctM_le
  set f : ℕ → ℝ := fun i => 3 * KR i + A i + 2 * D' i * (1 + K4) with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    have := hKR0 i; have := hA0 i; have := hD'0 i
    simp only [hf]; positivity
  refine ⟨∑ i ∈ Finset.range (n + 1), f i, c₁, Finset.sum_nonneg fun i _ => hf0 i, hc₁, ?_⟩
  intro ε c α hZ hc i hi1 hin t ht
  have hc16 : 16 ≤ c := by linarith only [hc₁, hc]
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by nlinarith only [hZ.hα, sq_nonneg τ₁]
  have hsum : f i ≤ ∑ j ∈ Finset.range (n + 1), f j :=
    Finset.single_le_sum (f := f) (fun j _ => hf0 j) (Finset.mem_range.mpr (by omega))
  have hw : 0 ≤ edgeW t ^ (-(i : ℤ)) := zpow_nonneg (edgeW_pos ht.ne').le _
  have hw1 : 1 ≤ edgeW t ^ (-(i : ℤ)) := one_le_edgeW_inv ht.ne' i
  obtain ⟨-, hbd⟩ := hrel hZ.hK4 hZ.hε hc hZ.hτD hZ.hK4τ hα2
  rcases le_or_gt t 1 with h1 | h1
  · refine (hbd i hin t ht).trans ?_
    have hm : uctM t ≤ 2 := by
      have := uctM_le_log_one_add ht
      have h2 : Real.log (1 + π * t / 2) ≤ π * t / 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + π * t / 2 by positivity)
        linarith only [this]
      have : π * t / 2 ≤ 2 := by nlinarith only [Real.pi_lt_four, ht, h1]
      linarith only [h2, this, ‹uctM t ≤ Real.log (1 + π * t / 2)›]
    have h3 : τ₁ ^ 3 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
    have h4 : KR i * (uctM t + τ₁ ^ 3) ≤ f i := by
      have := hKR0 i; have := hA0 i; have := hD'0 i
      have h5 : KR i * (uctM t + τ₁ ^ 3) ≤ KR i * 3 := mul_le_mul_of_nonneg_left (by linarith only [hm, h3]) (hKR0 i)
      simp only [hf]
      nlinarith only [h5, hKR0 i, hA0 i, hD'0 i, hK4]
    calc KR i * (uctM t + τ₁ ^ 3) * edgeW t ^ (-(i : ℤ)) ≤ f i * edgeW t ^ (-(i : ℤ)) :=
          mul_le_mul_of_nonneg_right h4 hw
      _ ≤ (∑ j ∈ Finset.range (n + 1), f j) * edgeW t ^ (-(i : ℤ)) := mul_le_mul_of_nonneg_right hsum hw
  · have he : edgeW t = 1 := edgeW_eq_one_of_one_le h1.le
    rw [he, one_zpow, mul_one]
    have hm := hA i t hi1 ht
    have hmi : A i / t ^ i ≤ A i := by
      rw [div_le_iff₀ (pow_pos ht i)]
      have : 1 ≤ t ^ i := one_le_pow₀ h1.le
      nlinarith only [hA0 i, this]
    have herr := hD' hZ.hK4 hZ.hε hc16 hZ.hτD hZ.hK4τ hZ.hα i t ht
    have hτ4 : τ₁ ^ 4 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
    have hτ6 : τ₁ ^ 6 * (t ^ (i + 1))⁻¹ ≤ 1 := by
      have : (t ^ (i + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1.le)
      calc τ₁ ^ 6 * (t ^ (i + 1))⁻¹ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hτ₁.le hτ₁1) this (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have herr2 : |iteratedDeriv i (farRK kind K4 ε c α) t - iteratedDeriv i uctM t| ≤ 2 * D' i * (1 + K4) := by
      refine herr.trans ?_
      have := hD'0 i
      have h0 : 0 ≤ D' i * (1 + K4) := by positivity
      nlinarith only [h0, hτ4, hτ6]
    have hab := abs_sub_abs_le_abs_sub (iteratedDeriv i (farRK kind K4 ε c α) t) (iteratedDeriv i uctM t)
    have : f i = 3 * KR i + A i + 2 * D' i * (1 + K4) := rfl
    have := hKR0 i
    linarith only [hab, herr2, hm, hmi, hsum, this, ‹f i = 3 * KR i + A i + 2 * D' i * (1 + K4)›]

/-- info: 'FormalResearch.SignUncertainty.R_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms R_window

/-- info: 'FormalResearch.SignUncertainty.R_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms R_glob

end FormalResearch.SignUncertainty
