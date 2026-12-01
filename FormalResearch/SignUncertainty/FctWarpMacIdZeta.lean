/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdLip

/-!
# Macroscopic band `fct:warp-asymp` (3): the amplitude factor `‖1 + ζ‖` across the saddle window

`zeta_ratio`: for `s ≤ s₀`, `τ ∈ (3s/4, 5s/4)`: `‖1 + ζ(τ)‖ ≥ 1/2` and `|‖1 + ζ(s)‖ / ‖1 + ζ(τ)‖ - 1| ≤ K_ζ |s - τ|`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

lemma zeta_ratio (KL : ℝ) (hKL : 0 ≤ KL) : ∃ s₀ Kz c₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 / 10 ∧ 0 ≤ Kz ∧ 1 ≤ c₀ ∧
    ∀ {c L1 s τ : ℝ}, c₀ ≤ c → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → 0 < s → s ≤ s₀ →
      3 * s / 4 < τ → τ < 5 * s / 4 →
      1 / 2 ≤ ‖1 + zetaM c L1 τ‖ ∧ ‖1 + zetaM c L1 τ‖ ≤ 3 / 2 ∧ |‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖ - 1| ≤ Kz * |s - τ| := by
  obtain ⟨A, cz, hA0, hcz, hz⟩ := zetaM_dev
  have hA00 := hA0 0
  have hA10 := hA0 1
  have hpos : 0 < 2 * (KL * A 0 + 1) := by positivity
  refine ⟨min (1 / 10) (1 / (2 * (KL * A 0 + 1))), 2 * KL * A 1, cz, lt_min (by norm_num) (by positivity),
    min_le_left _ _, by positivity, hcz, ?_⟩
  intro c L1 s τ hc hL1 hs hss hτ1 hτ2
  have hs10 : s ≤ 1 / 10 := hss.trans (min_le_left _ _)
  have hs1 : s ≤ 1 / (2 * (KL * A 0 + 1)) := hss.trans (min_le_right _ _)
  obtain ⟨hcd, hb⟩ := hz hc hKL hL1 hs hs10
  have hwin : ∀ x ∈ Icc (3 * s / 4) (5 * s / 4), x ∈ Ioo (0 : ℝ) (1 / 4) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsw : s ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨by linarith, by linarith⟩
  have hτw : τ ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨hτ1.le, hτ2.le⟩
  -- smallness of `ζ`
  have hs6 : s ^ 6 ≤ s := by
    have : s ^ 6 ≤ s ^ 1 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    simpa using this
  have hζ0 : ‖zetaM c L1 τ‖ ≤ 1 / 2 := by
    have := hb 0 τ hτw
    rw [iteratedDeriv_zero] at this
    refine this.trans ?_
    simp only [pow_zero, inv_one, mul_one]
    have h1 : KL * s ^ 6 * A 0 ≤ KL * s * A 0 := by gcongr
    have h2 : KL * A 0 * s ≤ KL * A 0 * (1 / (2 * (KL * A 0 + 1))) := by gcongr
    have h3 : KL * A 0 * (1 / (2 * (KL * A 0 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hpos]
      nlinarith [mul_nonneg hKL hA00]
    nlinarith only [h1, h2, h3]
  have hN : 1 / 2 ≤ ‖1 + zetaM c L1 τ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-zetaM c L1 τ)
    rw [norm_neg, sub_neg_eq_add] at this
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    linarith only [this, h1, hζ0]
  have hNu : ‖1 + zetaM c L1 τ‖ ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) (zetaM c L1 τ)
    rw [norm_one] at this
    linarith only [this, hζ0]
  refine ⟨hN, hNu, ?_⟩
  -- Lipschitz bound of `ζ` on the window
  have hdiff : ∀ x ∈ Icc (3 * s / 4) (5 * s / 4), DifferentiableAt ℝ (zetaM c L1) x := fun x hx =>
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds (hwin x hx))).differentiableAt (by simp))
  have hder : ∀ x ∈ Icc (3 * s / 4) (5 * s / 4), ‖deriv (zetaM c L1) x‖ ≤ KL * s ^ 6 * A 1 * (s ^ 1)⁻¹ := by
    intro x hx
    have := hb 1 x hx
    rwa [iteratedDeriv_one] at this
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder (convex_Icc _ _) hτw hsw
  have hd1 : KL * s ^ 6 * A 1 * (s ^ 1)⁻¹ ≤ KL * A 1 := by
    have : KL * s ^ 6 * A 1 * (s ^ 1)⁻¹ = KL * A 1 * s ^ 5 := by field_simp
    rw [this]
    have h5 : s ^ 5 ≤ 1 := pow_le_one₀ hs.le (by linarith)
    nlinarith [mul_nonneg hKL hA10]
  have hz1 : ‖zetaM c L1 s - zetaM c L1 τ‖ ≤ KL * A 1 * |s - τ| := by
    have := hlip
    rw [Real.norm_eq_abs] at this
    calc ‖zetaM c L1 s - zetaM c L1 τ‖ ≤ (KL * s ^ 6 * A 1 * (s ^ 1)⁻¹) * ‖s - τ‖ := hlip
      _ ≤ (KL * A 1) * ‖s - τ‖ := by gcongr
      _ = _ := by rw [Real.norm_eq_abs]
  have hdiffN : |‖1 + zetaM c L1 s‖ - ‖1 + zetaM c L1 τ‖| ≤ KL * A 1 * |s - τ| := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : (1 + zetaM c L1 s) - (1 + zetaM c L1 τ) = zetaM c L1 s - zetaM c L1 τ := by ring
    rw [e]; exact hz1
  have hNpos : 0 < ‖1 + zetaM c L1 τ‖ := by linarith
  have e2 : ‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖ - 1 =
      (‖1 + zetaM c L1 s‖ - ‖1 + zetaM c L1 τ‖) / ‖1 + zetaM c L1 τ‖ := by field_simp
  rw [e2, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  nlinarith [abs_nonneg (s - τ), mul_nonneg hKL hA10, mul_nonneg (mul_nonneg hKL hA10) (abs_nonneg (s - τ))]

end FormalResearch.SignUncertainty
