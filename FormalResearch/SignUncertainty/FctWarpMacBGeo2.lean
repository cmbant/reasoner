/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBSaddle
public import FormalResearch.SignUncertainty.FctWarpFarPhase

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the geometry package

`R_geom`: for `R(τ_a) ≤ L ≤ ¼ log c` the saddle `s` (`R(s) = L`, `τ_a ≤ s ≤ 2 c^{1/4}`) has, with constants `q, D, K₂, K₃` depending only on `(τ_a, K₄)`:

* the window bounds `q/t ≤ R' ≤ 2/t`, `|R''| ≤ K₂/t²`, `|R'''| ≤ K₃/t³` on `[τ_a/2, 4c^{1/4}]`;
* the left gap `(q/4)(s - t)/s ≤ L - R(t)` for `0 < t ≤ s`, and `q/4 ≤ L`;
* the right gap `min(q(t - s)/t, 1/2) ≤ R(t) - L` for `t ≥ s`;
* the size bound `|R(t)| ≤ log(1 + π s/2) + D` for `0 < t ≤ s`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

theorem R_geom (kind : StripKernelChoice) {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ q D K2 K3 c₀ : ℝ, 0 < q ∧ 0 ≤ D ∧ 0 ≤ K2 ∧ 0 ≤ K3 ∧ 16 ≤ c₀ ∧
      ∀ {ε c α L : ℝ}, Zp kind K4 ε c α → c₀ ≤ c → farRK kind K4 ε c α τa ≤ L → L ≤ 1 / 4 * Real.log c →
        ∃ s : ℝ, τa ≤ s ∧ s ≤ 2 * c ^ (1 / 4 : ℝ) ∧ farRK kind K4 ε c α s = L ∧
          (∀ t : ℝ, τa / 2 ≤ t → t ≤ 4 * c ^ (1 / 4 : ℝ) →
            q / t ≤ iteratedDeriv 1 (farRK kind K4 ε c α) t ∧ iteratedDeriv 1 (farRK kind K4 ε c α) t ≤ 2 / t ∧
            |iteratedDeriv 2 (farRK kind K4 ε c α) t| ≤ K2 / t ^ 2 ∧ |iteratedDeriv 3 (farRK kind K4 ε c α) t| ≤ K3 / t ^ 3) ∧
          (∀ t : ℝ, 0 < t → t ≤ s → q * (s - t) / s / 4 ≤ L - farRK kind K4 ε c α t) ∧ q / 4 ≤ L ∧
          (∀ t : ℝ, s ≤ t → min (q * (t - s) / t) (1 / 2) ≤ farRK kind K4 ε c α t - L) ∧
          (∀ t : ℝ, 0 < t → t ≤ s → |farRK kind K4 ε c α t| ≤ Real.log (1 + π * s / 2) + D) := by
  obtain ⟨q1, K2, K3, c₁, hq1, hK2, hK3, hc₁, hwin⟩ := R_window kind hτa hK4
  obtain ⟨q2, c₂, hq2, hc₂, hsad⟩ := R_saddle kind hτa hτa8 hK4
  obtain ⟨KR, D, c₃, hKR0, hD0, hc₃, hrel⟩ := farR_rel_bounds kind 0
  set q := min q1 q2 with hq
  have hq0 : 0 < q := lt_min hq1 hq2
  have hη : 0 < q / (8 * (D + 1)) := by positivity
  obtain ⟨c₄, hc₄1, hc₄⟩ := FctSym.exists_rpow_neg_le (p := 3 / 4) (η := q / (8 * (D + 1))) (by norm_num) hη
  refine ⟨q, D, K2, K3, max c₁ (max c₂ (max c₃ c₄)), hq0, hD0, hK2, hK3, ?_, ?_⟩
  · exact le_max_of_le_left hc₁
  intro ε c α L hZ hc hRτa hL
  obtain ⟨hcc₁, hcc₂, hcc₃, hcc₄⟩ : c₁ ≤ c ∧ c₂ ≤ c ∧ c₃ ≤ c ∧ c₄ ≤ c := by
    simpa [max_le_iff] using hc
  have hc16 : 16 ≤ c := by linarith only [hc₁, hcc₁]
  have hc0 : 0 < c := by linarith only [hc16]
  obtain ⟨s, hsa, hs2, hsL, hmono, hbig⟩ := hsad hZ hcc₂ hRτa hL
  have hX2 := rpow_quarter_ge_two hc16
  set X := c ^ (1 / 4 : ℝ) with hXd
  have hs0 : 0 < s := lt_of_lt_of_le hτa hsa
  have hα2 : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have := hZ.hα; nlinarith only [this, sq_nonneg (c ^ (-(1 / 4 : ℝ)))]
  obtain ⟨hRm, -⟩ := hrel hZ.hK4 hZ.hε hcc₃ hZ.hτD hZ.hK4τ hα2
  have hτ3 : (c ^ (-(1 / 4 : ℝ))) ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hDτ : D * (c ^ (-(1 / 4 : ℝ))) ^ 3 ≤ q / 8 := by
    rw [hτ3]
    have h1 := hc₄ c hcc₄
    calc D * c ^ (-(3 / 4 : ℝ)) ≤ D * (q / (8 * (D + 1))) := mul_le_mul_of_nonneg_left h1 hD0
      _ ≤ q / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hD0, hq0]
  have hτ3le : (c ^ (-(1 / 4 : ℝ))) ^ 3 ≤ 1 := by
    have : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hc16]) (by norm_num)
    exact pow_le_one₀ (Real.rpow_nonneg hc0.le _) this
  have hDD : D * (c ^ (-(1 / 4 : ℝ))) ^ 3 ≤ D := by
    calc _ ≤ D * 1 := mul_le_mul_of_nonneg_left hτ3le hD0
      _ = D := mul_one _
  have hRm' : ∀ t : ℝ, 0 < t → |farRK kind K4 ε c α t - uctM t| ≤ D * (c ^ (-(1 / 4 : ℝ))) ^ 3 := hRm
  have hmono' : ∀ x y : ℝ, τa / 2 ≤ x → x ≤ y → y ≤ 4 * X →
      q * (y - x) / y ≤ farRK kind K4 ε c α y - farRK kind K4 ε c α x := fun x y hx hxy hy => by
    refine le_trans ?_ (hmono x y hx hxy hy)
    have hy0 : 0 < y := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hx) hxy
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hxy])) hy0.le
  -- a lower bound on `R` near `τ_a/2` and the value `L`
  have hmτ : 0 < uctM (τa / 2) := uctM_pos (by positivity)
  have hRlow : -(q / 8) ≤ farRK kind K4 ε c α (τa / 2) := by
    have := (abs_le.mp (hRm' (τa / 2) (by positivity))).1
    linarith only [this, hmτ, hDτ]
  have hgapτ : q / 2 ≤ L - farRK kind K4 ε c α (τa / 2) := by
    have h1 := hmono' (τa / 2) s le_rfl (by linarith only [hsa, hτa]) (by linarith only [hs2, hX2])
    rw [hsL] at h1
    have h2 : q / 2 ≤ q * (s - τa / 2) / s := by
      rw [le_div_iff₀ hs0]; nlinarith only [hsa, hq0]
    linarith only [h1, h2]
  refine ⟨s, hsa, hs2, hsL, fun t ht1 ht2 => ?_, fun t ht hts => ?_, ?_, fun t hts => ?_, fun t ht hts => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hwin hZ.hε (le_trans (le_max_left _ _) hc) hZ.hτD hZ.hK4τ hZ.hα t ht1 ht2
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
    exact ⟨le_trans (div_le_div_of_nonneg_right (min_le_left _ _) ht0.le) h1, h2, h3, h4⟩
  · -- left gap
    rcases le_or_gt (τa / 2) t with ht2 | ht2
    · have h1 := hmono' t s ht2 hts (by linarith only [hs2, hX2])
      rw [hsL] at h1
      have h2 : q * (s - t) / s / 4 ≤ q * (s - t) / s := by
        have : 0 ≤ q * (s - t) / s := div_nonneg (mul_nonneg hq0.le (by linarith only [hts])) hs0.le
        linarith only [this]
      linarith only [h1, h2]
    · have hm := uctM_strictMonoOn.monotoneOn (show t ∈ Set.Ioi (0 : ℝ) from ht)
        (show τa / 2 ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by positivity)) ht2.le
      have h1 := (abs_le.mp (hRm' t ht)).2
      have h2 := (abs_le.mp (hRm' (τa / 2) (by positivity))).1
      have h3 : q * (s - t) / s / 4 ≤ q / 4 := by
        have : q * (s - t) / s ≤ q := by
          rw [div_le_iff₀ hs0]; nlinarith only [hq0, ht]
        linarith only [this]
      linarith only [h1, h2, hm, hDτ, hgapτ, h3]
  · linarith only [hgapτ, hRlow, hq0]
  · rcases le_or_gt t (4 * X) with ht4 | ht4
    · have ht0 : 0 < t := lt_of_lt_of_le hs0 hts
      have := hmono' s t (by linarith only [hsa, hτa]) hts ht4
      rw [hsL] at this
      linarith only [this, min_le_left (q * (t - s) / t) (1 / 2 : ℝ)]
    · have := hbig t ht4.le
      linarith only [this, min_le_right (q * (t - s) / t) (1 / 2 : ℝ)]
  · have hm := uctM_strictMonoOn.monotoneOn (show t ∈ Set.Ioi (0 : ℝ) from ht) (show s ∈ Set.Ioi (0 : ℝ) from hs0) hts
    have h1 := (abs_le.mp (hRm' t ht)).2
    have h2 := (abs_le.mp (hRm' t ht)).1
    have h3 := uctM_le_log_one_add hs0
    have h4 := uctM_pos ht
    have h5 : 0 ≤ Real.log (1 + π * s / 2) := Real.log_nonneg (by have := Real.pi_pos; nlinarith only [this, hs0])
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4, h5, hm, hDD]

/-- info: 'FormalResearch.SignUncertainty.R_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms R_geom

end FormalResearch.SignUncertainty
