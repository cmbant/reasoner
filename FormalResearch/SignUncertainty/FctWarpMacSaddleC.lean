/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSaddleB
public import FormalResearch.SignUncertainty.FctWarpMacRBounds

/-!
# Macroscopic band `fct:warp-asymp` (3): existence of the saddle

`saddle_exists`: if `3 δ_L ≤ L ≤ R̃(s_A)` (`δ_L = physDelta c = m(τ₁)`, `τ₁ = c^{-1/4} ≤ s_A`), the equation `R̃(s) = L` has a solution
`s ∈ [τ₁, s_A]` (intermediate value theorem: `R̃(τ₁) ≤ m(τ₁) + D τ₁³ + c⁻² ≤ 2 δ_L`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- **Existence of the saddle** (see the module docstring). -/
theorem saddle_exists (kind : StripKernelChoice) (K4 : ℝ) (hK4 : 1 ≤ K4) :
    ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {ε c α sA L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      c ^ (-(1 / 4 : ℝ)) ≤ sA → L ≤ farRt kind K4 ε c α sA → 3 * physDelta c ≤ L →
      ∃ s ∈ Icc (c ^ (-(1 / 4 : ℝ))) sA, farRt kind K4 ε c α s = L := by
  obtain ⟨_, cR, _, hcR16, hRb⟩ := farR_boundsK kind 0
  obtain ⟨KR, D, cD, -, hD0, hcD16, hRrel⟩ := farR_rel_bounds kind 0
  obtain ⟨a₀, a₁, cδ, ha₀, ha₁, hcδ1, hδ⟩ := physDelta_bounds
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := min 1 (a₀ / (D + 1))) (by norm_num)
    (lt_min one_pos (by positivity))
  refine ⟨max (max (max 16 cR) (max cD cδ)) (max M1 (max M2 M3)), le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ε c α sA L hε hc hα hτs hLs hL3
  have hc16 : 16 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hc
  have hcRc : cR ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hc
  have hcDc : cD ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hc
  have hcδc : cδ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hc
  have hM1c : M1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hM2c : M2 ≤ c := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hM3c : M3 ≤ c := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁8 : τ₁ ^ 8 = (c⁻¹) ^ 2 := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτD : τ₁ ≤ (fct_comp_D_part1 kind).choose := hM1 c hM1c
  have hK4τ : K4 * τ₁ ^ 2 ≤ 1 := by
    have := hM2 c hM2c
    rw [← hτ₁2] at this
    calc K4 * τ₁ ^ 2 ≤ K4 * (1 / K4) := mul_le_mul_of_nonneg_left this hK40.le
      _ = 1 := by field_simp
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by nlinarith only [hα, sq_nonneg τ₁]
  have hτ₁sm := hM3 c hM3c
  have hτ₁1 : τ₁ ≤ 1 := hτ₁sm.trans (min_le_left _ _)
  have hτ₁a : τ₁ ≤ a₀ / (D + 1) := hτ₁sm.trans (min_le_right _ _)
  -- continuity of `R̃` on `(0, ∞)`
  obtain ⟨hR_cd, -, -⟩ := hRb hK4 hε hcRc hτD hK4τ hα2
  have hRt_c : ContinuousOn (farRt kind K4 ε c α) (Ioi 0) := by
    have h2 : ContinuousOn (fun t => c⁻¹ * deriv (binetPhase c) t) (Ioi 0) :=
      (continuous_const.mul ((contDiff_infty_iff_deriv.mp (binetPhase_contDiff kind hc1)).2.continuous)).continuousOn
    exact hR_cd.continuousOn.sub h2
  have hsA0 : τ₁ ≤ sA := hτs
  have hcont : ContinuousOn (farRt kind K4 ε c α) (Icc τ₁ sA) :=
    hRt_c.mono fun t ht => lt_of_lt_of_le hτ₁0 ht.1
  -- the value at `τ₁`
  obtain ⟨hRm, -⟩ := hRrel hK4 hε hcDc hτD hK4τ hα2
  have h1 := hRm τ₁ hτ₁0
  have hB1 : |deriv (binetPhase c) τ₁| ≤ 1 / (12 * c) := by
    have := iteratedDeriv_binetPhase_le kind hc1 (le_refl 1) τ₁
    rw [iteratedDeriv_one] at this
    simpa using this
  have hδL := (hδ c hcδc).1
  rw [← hτ₁2] at hδL
  have hδdef : physDelta c = uctM τ₁ := rfl
  have hfτ : farRt kind K4 ε c α τ₁ ≤ 2 * physDelta c := by
    have h3 : farRt kind K4 ε c α τ₁ ≤ uctM τ₁ + D * τ₁ ^ 3 + c⁻¹ * (1 / (12 * c)) := by
      unfold farRt
      have h4 := (abs_le.mp h1).2
      have h5 : -(c⁻¹ * deriv (binetPhase c) τ₁) ≤ c⁻¹ * (1 / (12 * c)) := by
        have := (abs_le.mp hB1).1
        have hci : 0 < c⁻¹ := inv_pos.mpr hc0
        nlinarith only [this, hci]
      linarith only [h4, h5]
    have h6 : D * τ₁ ^ 3 + c⁻¹ * (1 / (12 * c)) ≤ a₀ * τ₁ ^ 2 := by
      have e1 : c⁻¹ * (1 / (12 * c)) = τ₁ ^ 8 / 12 := by rw [hτ₁8]; field_simp
      rw [e1]
      have h7 : (D + 1) * τ₁ ≤ a₀ := by
        rw [le_div_iff₀ (by linarith only [hD0] : (0 : ℝ) < D + 1)] at hτ₁a
        linarith only [hτ₁a]
      have h8 : τ₁ ^ 8 / 12 ≤ τ₁ ^ 2 * τ₁ := by
        have : τ₁ ^ 6 ≤ τ₁ := by
          calc τ₁ ^ 6 ≤ τ₁ ^ 1 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
            _ = τ₁ := pow_one _
        nlinarith only [this, sq_nonneg τ₁, hτ₁0]
      nlinarith only [h7, h8, hD0, hτ₁0, sq_nonneg τ₁, mul_nonneg (sq_nonneg τ₁) hτ₁0.le]
    have h9 : uctM τ₁ = physDelta c := rfl
    nlinarith only [h3, h6, hδL, h9]
  -- the value at `s_A`
  have hlow : farRt kind K4 ε c α τ₁ ≤ L := by
    have hpos : 0 < a₀ * τ₁ ^ 2 := by positivity
    linarith only [hfτ, hL3, hδL, hpos]
  have hmem : L ∈ Icc (farRt kind K4 ε c α τ₁) (farRt kind K4 ε c α sA) := ⟨hlow, hLs⟩
  obtain ⟨s, hs, hsL⟩ := intermediate_value_Icc hsA0 hcont hmem
  exact ⟨s, hs, hsL⟩

/-- info: 'FormalResearch.SignUncertainty.saddle_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_exists

end FormalResearch.SignUncertainty
