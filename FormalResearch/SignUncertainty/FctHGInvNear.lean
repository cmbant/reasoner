/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingHol
public import FormalResearch.SignUncertainty.FctWarpAdmiss

/-!
# `(H_*/G_ε)⁻¹ = O(‖ζ‖^{5/2})` at the corner

`ctHG_inv_near_zero` (the numerator `Z_ε e^{-h}` of `H_*/G_ε` is zero-free on `0 ≤ Re ζ < 1/2`).  It lives upstream of the splitting layer so that the
star bundle `starBandFacts` (`FctKernelBandStar`) does not depend on the star splitting modules.  Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **`(H_*/G_ε)⁻¹ = O(‖ζ‖^{5/2})` at the corner**: `Z_ε e^{-h}` is zero-free and continuous on `S̄ ∩ {‖ζ‖ ≤ 1/4}`. -/
lemma ctHG_inv_near_zero (ε : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 4 →
    ‖(ctHG ε ζ)⁻¹‖ ≤ M * ‖ζ‖ ^ (5 / 2 : ℝ) := by
  have hZ : ContinuousOn (uctSeedZ ε) closedStrip :=
    (differentiableOn_uctSeedZ ε).continuousOn.mono fun ζ (hζ : ζ ∈ closedStrip) =>
      (⟨by linarith [hζ.1], by linarith [hζ.2]⟩ : -1 < ζ.re ∧ ζ.re < 2)
  have hH : ContinuousOn outerHbar closedStrip := continuousOn_outerHbar
  have hcl : IsClosed closedStrip :=
    (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)
  set K : Set ℂ := closedStrip ∩ Metric.closedBall (0 : ℂ) (1 / 4) with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) (1 / 4)).inter_left hcl
  have hre : ∀ ζ ∈ K, 0 ≤ ζ.re ∧ ζ.re < 1 / 2 := fun ζ hζ => by
    have : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    have h2 : ‖ζ‖ ≤ 1 / 4 := by simpa using hζ.2
    exact ⟨hζ.1.1, by linarith⟩
  have hf : ContinuousOn (fun ζ => uctSeedZ ε ζ * Complex.exp (-outerHbar ζ)) K :=
    (hZ.mul hH.neg.cexp).mono Set.inter_subset_left
  have h1ζ : ∀ ζ ∈ K, 0 < ‖1 - ζ‖ := fun ζ hζ => by
    have h2 : ‖ζ‖ ≤ 1 / 4 := by simpa using hζ.2
    have := norm_sub_norm_le (1 : ℂ) ζ
    simp at this
    linarith
  have hg : ContinuousOn (fun ζ : ℂ => ‖1 - ζ‖ ^ (5 / 2 : ℝ) * ‖uctSeedZ ε ζ * Complex.exp (-outerHbar ζ)‖⁻¹) K := by
    refine ContinuousOn.mul ?_ (hf.norm.inv₀ fun ζ hζ => norm_ne_zero_iff.mpr
      (uctSeedZ_mul_exp_ne_zero ε (hre ζ hζ).1 (hre ζ hζ).2))
    exact ContinuousOn.rpow_const (continuous_norm.comp_continuousOn (continuousOn_const.sub continuousOn_id))
      fun ζ hζ => Or.inl (h1ζ ζ hζ).ne'
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hg
  refine ⟨|M|, abs_nonneg _, fun ζ hζ hζ0 hb => ?_⟩
  have hmem : ζ ∈ K := ⟨hζ, by simpa using hb⟩
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have h1ne : 1 - ζ ≠ 0 := norm_pos_iff.mp (h1ζ ζ hmem)
  rw [norm_inv, ctHG_norm_eq ε hζ0 h1ne, inv_div]
  have := hM ζ hmem
  rw [Real.norm_of_nonneg (by positivity)] at this
  calc ‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ) / ‖uctSeedZ ε ζ * Complex.exp (-outerHbar ζ)‖
      = ‖ζ‖ ^ (5 / 2 : ℝ) * (‖1 - ζ‖ ^ (5 / 2 : ℝ) * ‖uctSeedZ ε ζ * Complex.exp (-outerHbar ζ)‖⁻¹) := by ring
    _ ≤ ‖ζ‖ ^ (5 / 2 : ℝ) * |M| := by
        gcongr
        exact this.trans (le_abs_self _)
    _ = _ := by ring

end FormalResearch.SignUncertainty
