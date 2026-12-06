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
      c ^ (-(1 / 4 : ℝ)) ≤ 2 * sA → L ≤ farRt kind K4 ε c α sA → 3 / 4 * physDelta c ≤ L →
      ∃ s ∈ Icc (c ^ (-(1 / 4 : ℝ)) / 2) sA, farRt kind K4 ε c α s = L ∧
        (3 * physDelta c ≤ L → c ^ (-(1 / 4 : ℝ)) ≤ s) := by
  obtain ⟨_, cR, _, hcR16, hRb⟩ := farR_boundsK kind 0
  obtain ⟨KR, D, cD, -, hD0, hcD16, hRrel⟩ := farR_rel_bounds kind 0
  obtain ⟨a₀, a₁, cδ, ha₀, ha₁, hcδ1, hδ⟩ := physDelta_bounds
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ))
    (η := min (min (1 / 8) (a₀ / (D + 1))) (1 / (10 * (D + 1)))) (by norm_num)
    (lt_min (lt_min (by norm_num) (by positivity)) (by have := hD0; positivity))
  obtain ⟨Kq, hKq⟩ := uctM_sub_quad_symW
  have hK00 : 0 ≤ Kq 0 := hKq.K_nonneg 0
  have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 / 8 → |uctM t - π ^ 2 / 12 * t ^ 2| ≤ Kq 0 * t ^ 4 := by
    intro t ht ht8
    have := hKq.bound 0 t ⟨ht, ht8⟩
    simpa using this
  obtain ⟨M4, -, hM4⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / (100 * (Kq 0 + 1))) (by norm_num)
    (by positivity)
  refine ⟨max (max (max 16 cR) (max cD cδ)) (max (max M1 M4) (max M2 M3)), le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ε c α sA L hε hc hα hτs hLs hL3
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc16, hcRc⟩, hcDc, hcδc⟩, ⟨hM1c, hM4c⟩, hM2c, hM3c⟩ := hc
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
  have hτ₁8' : τ₁ ≤ 1 / 8 := hτ₁sm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτ₁8']
  have hτ₁a : τ₁ ≤ a₀ / (D + 1) := hτ₁sm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ₁b : τ₁ ≤ 1 / (10 * (D + 1)) := hτ₁sm.trans (min_le_right _ _)
  -- continuity of `R̃` on `(0, ∞)`
  obtain ⟨hR_cd, -, -⟩ := hRb hK4 hε hcRc hτD hK4τ hα2
  have hRt_c : ContinuousOn (farRt kind K4 ε c α) (Ioi 0) := by
    have h2 : ContinuousOn (fun t => c⁻¹ * deriv (binetPhase c) t) (Ioi 0) :=
      (continuous_const.mul ((contDiff_infty_iff_deriv.mp (binetPhase_contDiff kind hc1)).2.continuous)).continuousOn
    exact hR_cd.continuousOn.sub h2
  have hsA0 : τ₁ / 2 ≤ sA := by linarith only [hτs]
  have hτ₂0 : 0 < τ₁ / 2 := by positivity
  have hcont : ContinuousOn (farRt kind K4 ε c α) (Icc (τ₁ / 2) sA) :=
    hRt_c.mono fun t ht => lt_of_lt_of_le hτ₂0 ht.1
  obtain ⟨hRm, -⟩ := hRrel hK4 hε hcDc hτD hK4τ hα2
  have hB1 : ∀ t : ℝ, |deriv (binetPhase c) t| ≤ 1 / (12 * c) := by
    intro t
    have := iteratedDeriv_binetPhase_le kind hc1 (le_refl 1) t
    rw [iteratedDeriv_one] at this
    simpa using this
  have hδL := (hδ c hcδc).1
  rw [← hτ₁2] at hδL
  have hδdef : physDelta c = uctM τ₁ := rfl
  -- `R̃ t ≤ m(t) + D τ₁³ + τ₁⁸/12`
  have hfarle : ∀ t : ℝ, 0 < t → farRt kind K4 ε c α t ≤ uctM t + D * τ₁ ^ 3 + τ₁ ^ 8 / 12 := by
    intro t ht
    have h1 := hRm t ht
    have e1 : c⁻¹ * (1 / (12 * c)) = τ₁ ^ 8 / 12 := by rw [hτ₁8]; field_simp
    unfold farRt
    have h4 := (abs_le.mp h1).2
    have h5 : -(c⁻¹ * deriv (binetPhase c) t) ≤ c⁻¹ * (1 / (12 * c)) := by
      have := (abs_le.mp (hB1 t)).1
      have hci : 0 < c⁻¹ := inv_pos.mpr hc0
      nlinarith only [this, hci]
    linarith only [h4, h5, e1]
  have h6 : D * τ₁ ^ 3 + τ₁ ^ 8 / 12 ≤ a₀ * τ₁ ^ 2 := by
    have h7 : (D + 1) * τ₁ ≤ a₀ := by
      rw [le_div_iff₀ (by linarith only [hD0] : (0 : ℝ) < D + 1)] at hτ₁a
      linarith only [hτ₁a]
    have h8 : τ₁ ^ 8 / 12 ≤ τ₁ ^ 2 * τ₁ := by
      have : τ₁ ^ 6 ≤ τ₁ := by
        calc τ₁ ^ 6 ≤ τ₁ ^ 1 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
          _ = τ₁ := pow_one _
      nlinarith only [this, sq_nonneg τ₁, hτ₁0]
    nlinarith only [h7, h8, hD0, hτ₁0, sq_nonneg τ₁, mul_nonneg (sq_nonneg τ₁) hτ₁0.le]
  have hδpos : 0 < physDelta c := lt_of_lt_of_le (by positivity) hδL
  -- below `τ₁` the value of `R̃` is at most `2 δ_L`
  have hF2 : ∀ t : ℝ, 0 < t → t ≤ τ₁ → farRt kind K4 ε c α t ≤ 2 * physDelta c := by
    intro t ht htτ
    have hm := uctM_strictMonoOn.monotoneOn ht hτ₁0 htτ
    have := hfarle t ht
    nlinarith only [this, hm, h6, hδL, hδdef]
  -- at `τ₁ / 2` it is at most `3 δ_L / 4`
  have hF1 : farRt kind K4 ε c α (τ₁ / 2) ≤ 3 / 4 * physDelta c := by
    have hq := hquad (τ₁ / 2) hτ₂0 (by linarith only [hτ₁8'])
    have hq1 := hquad τ₁ hτ₁0 hτ₁8'
    have hK0τ : Kq 0 * τ₁ ^ 2 ≤ 1 / 100 := by
      have h := hM4 c hM4c
      rw [← hτ₁2] at h
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith only [h, hK00]
    have hfr := hfarle (τ₁ / 2) hτ₂0
    have hDτ : D * τ₁ ^ 3 ≤ 1 / 10 * τ₁ ^ 2 := by
      have : D * τ₁ ≤ 1 / 10 := by
        rw [le_div_iff₀ (by linarith only [hD0] : (0 : ℝ) < 10 * (D + 1))] at hτ₁b
        nlinarith only [hτ₁b, hτ₁0, hD0]
      nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg τ₁)]
    have hτ8 : τ₁ ^ 8 / 12 ≤ 1 / 12 * τ₁ ^ 2 := by
      have : τ₁ ^ 6 ≤ 1 := pow_le_one₀ hτ₁0.le hτ₁1
      nlinarith only [this, sq_nonneg τ₁, pow_nonneg hτ₁0.le 6]
    have hpi2 : π < (3.15 : ℝ) := Real.pi_lt_d2
    have hpi1 : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hπ2 : π ^ 2 ≤ 9.93 := by nlinarith only [hpi2, Real.pi_pos]
    have hπ1 : 9.85 ≤ π ^ 2 := by nlinarith only [hpi1]
    have hq4 : Kq 0 * τ₁ ^ 4 ≤ 1 / 100 * τ₁ ^ 2 := by
      have : τ₁ ^ 4 = τ₁ ^ 2 * τ₁ ^ 2 := by ring
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK0τ (sq_nonneg τ₁)
    have hq2 : Kq 0 * (τ₁ / 2) ^ 4 ≤ 1 / 100 * τ₁ ^ 2 := by
      have : (τ₁ / 2) ^ 4 = τ₁ ^ 4 / 16 := by ring
      rw [this]
      nlinarith only [hq4, hK00, pow_nonneg hτ₁0.le 4, mul_nonneg hK00 (pow_nonneg hτ₁0.le 4)]
    have hqa := (abs_le.mp hq).2
    have hqb := (abs_le.mp hq1).1
    have hsq : π ^ 2 / 12 * (τ₁ / 2) ^ 2 = π ^ 2 * τ₁ ^ 2 / 48 := by ring
    have hτsq : 0 ≤ τ₁ ^ 2 := sq_nonneg τ₁
    have hδd : physDelta c = uctM τ₁ := rfl
    nlinarith only [hfr, hqa, hqb, hq2, hq4, hDτ, hτ8, hsq, hπ1, hπ2, hτsq, hδd]
  have hlow : farRt kind K4 ε c α (τ₁ / 2) ≤ L := hF1.trans hL3
  have hmem : L ∈ Icc (farRt kind K4 ε c α (τ₁ / 2)) (farRt kind K4 ε c α sA) := ⟨hlow, hLs⟩
  obtain ⟨s, hs, hsL⟩ := intermediate_value_Icc hsA0 hcont hmem
  refine ⟨s, hs, hsL, fun h3 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hs0 : 0 < s := lt_of_lt_of_le hτ₂0 hs.1
  have := hF2 s hs0 hlt.le
  rw [hsL] at this
  linarith only [this, h3, hδpos]

/-- info: 'FormalResearch.SignUncertainty.saddle_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_exists

end FormalResearch.SignUncertainty
