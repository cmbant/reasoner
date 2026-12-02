/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSaddleC
public import FormalResearch.SignUncertainty.FctWarpMacGeoA
public import FormalResearch.SignUncertainty.FctWarpMacMQuad

/-!
# Macroscopic band `fct:warp-asymp` (3): geometry of `R` around the saddle

`saddle_geo`: for a fixed `w ∈ (0, 1/48]`, there are `s_B ≤ 1/10`, `c₀` such that for `τ₁ ≤ s ≤ s_B`, with `L = R̃(s)` (`farRt`):
* `0.8 s² ≤ L ≤ 0.84 s²` and `|L - π² s²/12| ≤ 3 (w/200) s²`;
* for `0 < t ≤ s (1 - w/2)`: `R(t) ≤ L - w L / 2` and `m(t) + τ₁³ ≤ 2 L` (hypotheses of `macP_surgery` with `Lm = 2 w L`);
* for `t ≥ s (1 + w)`: `w L ≤ R(t) - L` and `m(t) + τ₁³ ≤ (3/w) (R(t) - L)` (right-piece symbol ratio).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

theorem saddle_geo (kind : StripKernelChoice) (K4 : ℝ) (hK4 : 1 ≤ K4) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1 / 48) :
    ∃ sB c₀ : ℝ, 0 < sB ∧ sB ≤ 1 / 10 ∧ 16 ≤ c₀ ∧
      ∀ {ε c α s : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sB →
        (0.8 * s ^ 2 ≤ farRt kind K4 ε c α s ∧ farRt kind K4 ε c α s ≤ 0.84 * s ^ 2) ∧
        (∀ t : ℝ, 0 < t → t ≤ s * (1 - w / 2) →
          farRK kind K4 ε c α t ≤ farRt kind K4 ε c α s - w * farRt kind K4 ε c α s / 2 ∧
          uctM t + (c ^ (-(1 / 4 : ℝ))) ^ 3 ≤ 2 * farRt kind K4 ε c α s) ∧
        (∀ t : ℝ, s * (1 + w) ≤ t →
          w * farRt kind K4 ε c α s ≤ farRK kind K4 ε c α t - farRt kind K4 ε c α s ∧
          uctM t + (c ^ (-(1 / 4 : ℝ))) ^ 3 ≤ 3 / w * (farRK kind K4 ε c α t - farRt kind K4 ε c α s)) := by
  obtain ⟨KR, D, cD, -, hD0, hcD16, hRrel⟩ := farR_rel_bounds kind 0
  obtain ⟨Kq, hKq⟩ := uctM_sub_quad_symW
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  set ε2 : ℝ := w / 200 with hε2
  have hε20 : 0 < ε2 := by positivity
  have hε21 : ε2 ≤ 1 := by rw [hε2]; linarith only [hw1]
  set K0 : ℝ := Kq 0 with hK0
  have hK00 : 0 ≤ K0 := hKq.K_nonneg 0
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := min 1 (min (ε2 / (4 * (D + 1))) (3 * ε2)))
    (by norm_num) (lt_min one_pos (lt_min (by positivity) (by positivity)))
  have hsB : 0 < min (1 / 10 : ℝ) (ε2 / (2 * (K0 + 1))) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 10 : ℝ) (ε2 / (2 * (K0 + 1))), max (max 16 cD) (max M1 (max M2 M3)), hsB, min_le_left _ _,
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro ε c α s hε hc hα hτs hsB'
  have hc16 : 16 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcDc : cD ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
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
  have hτ₁a : τ₁ ≤ ε2 / (4 * (D + 1)) := hτ₁sm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₁b : τ₁ ≤ 3 * ε2 := hτ₁sm.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hRm0, -⟩ := hRrel hK4 hε hcDc hτD hK4τ hα2
  have hRm : ∀ t : ℝ, 0 < t → |farRK kind K4 ε c α t - uctM t| ≤ D * τ₁ ^ 3 := hRm0
  have hB : ∀ t : ℝ, |c⁻¹ * deriv (binetPhase c) t| ≤ τ₁ ^ 8 / 12 := by
    intro t
    have := iteratedDeriv_binetPhase_le kind hc1 (le_refl 1) t
    rw [iteratedDeriv_one] at this
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc0), hτ₁8]
    calc c⁻¹ * |deriv (binetPhase c) t| ≤ c⁻¹ * (1 / (12 * c)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hc0).le
          simpa using this
      _ = (c⁻¹) ^ 2 / 12 := by field_simp
  -- the basic smallness facts, with `x = s²`
  set x : ℝ := s ^ 2 with hx
  have hs0 : 0 < s := by linarith only [hτ₁0, hτs]
  have hx0 : 0 < x := by positivity
  have hτ₁sq : τ₁ ^ 2 ≤ 4 * x := by
    rw [hx]; nlinarith only [pow_le_pow_left₀ hτ₁0.le hτs 2]
  have hDτ : D * τ₁ ≤ ε2 / 4 := by
    rw [le_div_iff₀ (by linarith only [hD0] : (0 : ℝ) < 4 * (D + 1))] at hτ₁a
    nlinarith only [hτ₁a, hτ₁0]
  have h1 : D * τ₁ ^ 3 ≤ ε2 * x := by
    have : D * τ₁ ^ 3 = (D * τ₁) * τ₁ ^ 2 := by ring
    rw [this]
    have := mul_le_mul hDτ hτ₁sq (sq_nonneg _) (by positivity)
    linarith only [this]
  have hτ₁ε : τ₁ ≤ ε2 / 4 := by
    have : ε2 / (4 * (D + 1)) ≤ ε2 / 4 :=
      div_le_div_of_nonneg_left hε20.le (by norm_num) (by linarith only [hD0])
    exact hτ₁a.trans this
  have h2 : τ₁ ^ 3 ≤ ε2 * x := by
    have : τ₁ ^ 3 = τ₁ * τ₁ ^ 2 := by ring
    rw [this]
    have := mul_le_mul hτ₁ε hτ₁sq (sq_nonneg _) (by positivity)
    linarith only [this]
  have h3 : τ₁ ^ 8 / 12 ≤ ε2 * x := by
    have h6 : τ₁ ^ 6 ≤ τ₁ := by
      calc τ₁ ^ 6 ≤ τ₁ ^ 1 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
        _ = τ₁ := pow_one _
    have : τ₁ ^ 8 = τ₁ ^ 6 * τ₁ ^ 2 := by ring
    rw [this]
    nlinarith only [h6, hτ₁b, hτ₁sq, sq_nonneg τ₁, pow_nonneg hτ₁0.le 6, mul_le_mul hτ₁b hτ₁sq (sq_nonneg _) (by positivity : (0:ℝ) ≤ 3 * ε2)]
  have hs1 : s ≤ 1 / 10 := hsB'.trans (min_le_left _ _)
  have hK0s : K0 * s ^ 2 ≤ ε2 / 2 := by
    have h4 : s ≤ ε2 / (2 * (K0 + 1)) := hsB'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith only [hK00] : (0 : ℝ) < 2 * (K0 + 1))] at h4
    have hs2 : s ^ 2 ≤ s := by nlinarith only [hs0, hs1]
    nlinarith only [h4, hs2, hK00, hs0, mul_le_mul_of_nonneg_left hs2 hK00]
  have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 / 8 → |uctM t - π ^ 2 / 12 * t ^ 2| ≤ K0 * t ^ 4 := by
    intro t ht ht8
    have := hKq.bound 0 t ⟨ht, ht8⟩
    simpa using this
  have hpi1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi2 : π < (3.15 : ℝ) := Real.pi_lt_d2
  have ha1 : 0.8216 ≤ π ^ 2 / 12 := by nlinarith only [hpi1]
  have ha2 : π ^ 2 / 12 ≤ 0.827 := by nlinarith only [hpi2, Real.pi_pos]
  set a : ℝ := π ^ 2 / 12 with ha
  have hK4s : K0 * s ^ 4 ≤ ε2 / 2 * x := by
    have : s ^ 4 = s ^ 2 * x := by rw [hx]; ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK0s hx0.le
  -- `L`
  have hL : |farRt kind K4 ε c α s - a * x| ≤ 3 * ε2 * x := by
    have hq := hquad s hs0 (by linarith only [hs1])
    have hr := hRm s hs0
    have hb := hB s
    have hq' : |uctM s - a * x| ≤ ε2 / 2 * x := by
      refine hq.trans ?_
      rw [hx]; exact hK4s
    unfold farRt
    rw [abs_le] at hq' hr hb ⊢
    constructor <;> nlinarith only [hq', hr, hb, h1, h3]
  have hε2s : 3 * ε2 * x ≤ 0.01 * x := by
    have : 3 * ε2 ≤ 0.01 := by rw [hε2]; linarith only [hw1]
    nlinarith only [this, hx0]
  have hLb := abs_le.mp hL
  refine ⟨⟨by nlinarith only [hLb.1, hε2s, ha1, hx0], by nlinarith only [hLb.2, hε2s, ha2, hx0]⟩, ?_, ?_⟩
  · intro t ht0 hts
    have hts0 : t ≤ s := by nlinarith only [hts, hs0, hw, hw1]
    have ht8 : t ≤ 1 / 8 := by linarith only [hts0, hs1]
    have hq := hquad t ht0 ht8
    have ht2 : t ^ 2 ≤ x * (1 - w / 2) ^ 2 := by
      rw [hx, ← mul_pow]
      exact pow_le_pow_left₀ ht0.le (by linarith only [hts]) 2
    have ht4 : K0 * t ^ 4 ≤ ε2 / 2 * x := by
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hts0 4) hK00) hK4s
    have hr := hRm t ht0
    have hmt : uctM t ≤ a * t ^ 2 + K0 * t ^ 4 := by
      have := (abs_le.mp hq).2
      linarith only [this]
    have hmt2 : uctM t ≤ a * x + ε2 / 2 * x := by
      have : a * t ^ 2 ≤ a * x := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [ha1])
        have : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht0.le hts0 2
        exact this
      linarith only [hmt, this, ht4]
    refine ⟨?_, ?_⟩
    · refine geo_arith_left hx0 hw hw1 ha1 ha2 hL ?_
      show _ ≤ a * (x * (1 - w / 2) ^ 2) + 2 * ε2 * x
      have := (abs_le.mp hr).2
      have h5 : a * t ^ 2 ≤ a * (x * (1 - w / 2) ^ 2) := mul_le_mul_of_nonneg_left ht2 (by linarith only [ha1])
      linarith only [this, hmt, h5, ht4, h1, mul_pos hε20 hx0]
    · nlinarith only [hmt2, h2, hLb.1, hε2s, ha1, ha2, hx0, hε20]
  · intro t hts
    have hst : 0 < s * (1 + w) := by positivity
    have ht0 : 0 < t := lt_of_lt_of_le hst hts
    have hm := uctM_strictMonoOn.monotoneOn hst ht0 hts
    have hs8 : s * (1 + w) ≤ 1 / 8 := by nlinarith only [hs1, hs0, hw1, hw]
    have hq := hquad (s * (1 + w)) hst hs8
    have hq4 : K0 * (s * (1 + w)) ^ 4 ≤ ε2 * x := by
      have h14 : (1 + w) ^ 4 ≤ 2 := by nlinarith only [hw, hw1, mul_pos hw hw, pow_pos hw 3, pow_pos hw 4]
      have : K0 * (s * (1 + w)) ^ 4 = (K0 * s ^ 4) * (1 + w) ^ 4 := by ring
      rw [this]
      have h5 : (K0 * s ^ 4) * (1 + w) ^ 4 ≤ (ε2 / 2 * x) * 2 :=
        mul_le_mul hK4s h14 (by positivity) (by positivity)
      linarith only [h5]
    have hMge : a * (x * (1 + w) ^ 2) - ε2 * x ≤ uctM t := by
      have h5 := (abs_le.mp hq).1
      have : a * (s * (1 + w)) ^ 2 = a * (x * (1 + w) ^ 2) := by rw [hx]; ring
      linarith only [h5, hm, hq4, this]
    have hr := (abs_le.mp (hRm t ht0)).1
    exact geo_arith_right hx0 hw hw1 ha1 ha2 hL hMge h1 h2 (by linarith only [hr])

/-- info: 'FormalResearch.SignUncertainty.saddle_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_geo

end FormalResearch.SignUncertainty
