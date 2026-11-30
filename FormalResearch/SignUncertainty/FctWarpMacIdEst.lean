/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdRel
public import FormalResearch.SignUncertainty.FctWarpMacIdLip

/-!
# Macroscopic band `fct:warp-asymp` (3): first estimates at the saddle

With `u = R̃(s) - θ₁^ε/c` and `τ₁ = c^{-1/4} ≤ s ≤ 1/10`:

* `sad_est1`: `|u - m(s)| ≤ C c⁻¹ (s² + τ₁²/s)` and `|R̃'(s) - m'(s)| ≤ C c⁻¹ (s + τ₁²/s²)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

lemma sad_est1 (K4 : ℝ) (hK4 : 1 ≤ K4) : ∃ C c₀ : ℝ, 0 ≤ C ∧ 16 ≤ c₀ ∧
    ∀ {ε c α s : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      c ^ (-(1 / 4 : ℝ)) ≤ s → s ≤ 1 / 10 →
      |(farRt K4 ε c α s - ctTheta1 ε / c) - uctM s| ≤ C * c⁻¹ * (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 / s) ∧
      |deriv (farRt K4 ε c α) s - uctMderiv s| ≤ C * c⁻¹ * (s + (c ^ (-(1 / 4 : ℝ))) ^ 2 / s ^ 2) := by
  obtain ⟨c₀, hc₀, hrel⟩ := sad_rel
  obtain ⟨M, hM0, hM⟩ := thetaD_sharp
  obtain ⟨Bs, hBs0, hBs⟩ := mid_outerTheta_small
  have hM1n : 0 ≤ M 1 * (1 + K4) := mul_nonneg (hM0 1) (by linarith)
  have hM2n : 0 ≤ M 2 * (1 + K4) := mul_nonneg (hM0 2) (by linarith)
  refine ⟨Bs + M 1 * (1 + K4) + M 2 * (1 + K4) + 1, c₀, by linarith, hc₀, ?_⟩
  intro ε c α s hε hc hτD hK4τ hα hτs hs
  have hc1 : 1 ≤ c := by linarith only [hc₀, hc]
  have hc0 : 0 < c := by linarith only [hc1]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcτ : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc0.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have hs0 : 0 < s := lt_of_lt_of_le hτ₁0 hτs
  obtain ⟨hR0, hR1⟩ := hrel hK4 hε hc hτD hK4τ hα hs0
  obtain ⟨hθ1, hθ2⟩ := hBs hε hs0 (by linarith only [hs])
  have h1 := hM hK4 hc0 hτD hK4τ hα 1 s hs0
  have h2 := hM hK4 hc0 hτD hK4τ hα 2 s hs0
  rw [iteratedDeriv_one] at h1
  have hb1 : |deriv (binetPhase c) s| ≤ c⁻¹ / 12 := by
    have := iteratedDeriv_binetPhase_le hc1 (k := 1) le_rfl s
    rw [iteratedDeriv_one] at this
    have e : ((Nat.factorial 1 : ℕ) : ℝ) / (12 * c) = c⁻¹ / 12 := by norm_num [Nat.factorial]; field_simp
    rwa [e] at this
  have hb2 : |iteratedDeriv 2 (binetPhase c) s| ≤ c⁻¹ / 6 := by
    have := iteratedDeriv_binetPhase_le hc1 (k := 2) (by norm_num) s
    have e : ((Nat.factorial 2 : ℕ) : ℝ) / (12 * c) = c⁻¹ / 6 := by norm_num [Nat.factorial]; field_simp; ring
    rwa [e] at this
  have hτ₁s : τ₁ ≤ s := hτs
  have hτ2s : τ₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hτ₁0.le hτs 2
  have hc_s2 : c⁻¹ ≤ s ^ 2 := by
    rw [hcinv]
    calc τ₁ ^ 4 ≤ τ₁ ^ 2 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
      _ ≤ s ^ 2 := hτ2s
  have hc_s : c⁻¹ ≤ s := by nlinarith only [hc_s2, hs0, hs]
  refine ⟨?_, ?_⟩
  · have e : (farRt K4 ε c α s - ctTheta1 ε / c) - uctM s =
        c⁻¹ * ((deriv (outerTheta ε) s - ctTheta1 ε) -
          deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) s - deriv (binetPhase c) s) := by
      rw [hR0]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    have a1 : |(deriv (outerTheta ε) s - ctTheta1 ε) -
          deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) s - deriv (binetPhase c) s| ≤
        (Bs + M 1 * (1 + K4) + 1 / 12) * (s ^ 2 + τ₁ ^ 2 / s) := by
      refine (abs_sub _ _).trans ?_
      refine (add_le_add ((abs_sub _ _).trans (add_le_add hθ1 h1)) hb1).trans ?_
      have hq : 0 ≤ τ₁ ^ 2 / s := by positivity
      have hqs : M 1 * (1 + K4) * τ₁ ^ 2 * (s ^ 1)⁻¹ = M 1 * (1 + K4) * (τ₁ ^ 2 / s) := by field_simp
      rw [hqs]
      have : c⁻¹ / 12 ≤ s ^ 2 / 12 := by linarith only [hc_s2]
      nlinarith only [mul_nonneg hBs0 hq, mul_nonneg hM1n (sq_nonneg s), this, hq]
    calc c⁻¹ * _ ≤ c⁻¹ * ((Bs + M 1 * (1 + K4) + 1 / 12) * (s ^ 2 + τ₁ ^ 2 / s)) :=
          mul_le_mul_of_nonneg_left a1 (inv_pos.mpr hc0).le
      _ ≤ _ := by
          have : 0 ≤ c⁻¹ * (s ^ 2 + τ₁ ^ 2 / s) := by positivity
          nlinarith only [mul_nonneg this hM2n, this]
  · have e : deriv (farRt K4 ε c α) s - uctMderiv s =
        c⁻¹ * (iteratedDeriv 2 (outerTheta ε) s -
          iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) s -
          iteratedDeriv 2 (binetPhase c) s) := by
      rw [hR1]; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    have a1 : |iteratedDeriv 2 (outerTheta ε) s -
          iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) s -
          iteratedDeriv 2 (binetPhase c) s| ≤
        (Bs + M 2 * (1 + K4) + 1 / 6) * (s + τ₁ ^ 2 / s ^ 2) := by
      refine (abs_sub _ _).trans ?_
      refine (add_le_add ((abs_sub _ _).trans (add_le_add hθ2 h2)) hb2).trans ?_
      have hq : 0 ≤ τ₁ ^ 2 / s ^ 2 := by positivity
      have hqs : M 2 * (1 + K4) * τ₁ ^ 2 * (s ^ 2)⁻¹ = M 2 * (1 + K4) * (τ₁ ^ 2 / s ^ 2) := by field_simp
      rw [hqs]
      nlinarith only [mul_nonneg hBs0 hq, mul_nonneg hM2n hs0.le, hc_s, hq]
    calc c⁻¹ * _ ≤ c⁻¹ * ((Bs + M 2 * (1 + K4) + 1 / 6) * (s + τ₁ ^ 2 / s ^ 2)) :=
          mul_le_mul_of_nonneg_left a1 (inv_pos.mpr hc0).le
      _ ≤ _ := by
          have : 0 ≤ c⁻¹ * (s + τ₁ ^ 2 / s ^ 2) := by positivity
          nlinarith only [mul_nonneg this hM1n, this]

end FormalResearch.SignUncertainty
