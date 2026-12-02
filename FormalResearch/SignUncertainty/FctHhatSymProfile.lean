/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatProfileSqrt
public import FormalResearch.SignUncertainty.FctWarpFarAmp

/-!
# All-order symbol bound of the square-root profile (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`hhatSqrtProfile_symbol`: on `τ > 0`, `hhatSqrtProfile` is smooth and `|∂^k hhatSqrtProfile τ| ≤ K_k (1 + τ)` for every `k`
(`τ ≥ 1/8`: the `SymW` calculus of `hhatSqrtProfile_symW`; `0 < τ ≤ 1/8`: smoothness at the origin and compactness).
Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

/-- **All-order bound of the profile on `τ > 0`.** -/
lemma hhatSqrtProfile_symbol : ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ContDiffOn ℝ ∞ hhatSqrtProfile (Ioi 0) ∧
    ∀ (k : ℕ) (τ : ℝ), 0 < τ → |iteratedDeriv k hhatSqrtProfile τ| ≤ K k * (1 + τ) := by
  obtain ⟨Kf, hKf⟩ := hhatSqrtProfile_symW
  have hnear : ContDiffOn ℝ ∞ hhatSqrtProfile (Ioo (-1 / 4) (1 / 4)) := by
    exact_mod_cast hhatSqrtProfile_contDiffOn_near
  have hcpt : ∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ Icc (-1 / 8 : ℝ) (1 / 8), ‖iteratedDeriv k hhatSqrtProfile x‖ ≤ C := by
    intro k
    have hcd := contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo hnear k
    have hsub : Icc (-1 / 8 : ℝ) (1 / 8) ⊆ Ioo (-1 / 4) (1 / 4) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact isCompact_Icc.exists_bound_of_continuousOn (hcd.continuousOn.mono hsub)
  choose C hC using hcpt
  refine ⟨fun k => |π / Real.sqrt 6| * Kf k * 8 ^ k + |C k|, fun k => by
    have := hKf.K_nonneg k; positivity, ?_, fun k τ hτ => ?_⟩
  · obtain ⟨U, hU, hSU, hcU⟩ := hKf.smooth
    have hfar : ContDiffOn ℝ ∞ hhatSqrtProfile (Ioi (1 / 8)) := hcU.mono (fun x hx => hSU (le_of_lt hx))
    have hnr : ContDiffOn ℝ ∞ hhatSqrtProfile (Ioo (-1 / 4) (1 / 4)) := hnear
    intro x hx
    have hx0 : 0 < x := hx
    by_cases h : x < 1 / 4
    · exact (hnr.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, h⟩)).contDiffWithinAt
    · exact (hfar.contDiffAt (isOpen_Ioi.mem_nhds (by simp only [mem_Ioi]; linarith [not_lt.mp h]))).contDiffWithinAt
  · by_cases h : 1 / 8 ≤ τ
    · have hb := hKf.bound k τ h
      simp only [abs_one, Real.rpow_one, one_mul, mul_one] at hb
      have hinv : (τ ^ k)⁻¹ ≤ 8 ^ k := by
        have : ((1 : ℝ) / 8) ^ k ≤ τ ^ k := pow_le_pow_left₀ (by norm_num) h k
        have h2 : (τ ^ k)⁻¹ ≤ (((1 : ℝ) / 8) ^ k)⁻¹ := inv_anti₀ (by positivity) this
        simpa [one_div, inv_pow] using h2
      have hKj := hKf.K_nonneg k
      have hA : 0 ≤ |π / Real.sqrt 6| := abs_nonneg _
      have h1 : |iteratedDeriv k hhatSqrtProfile τ| ≤ Kf k * (|π / Real.sqrt 6| * τ) * 8 ^ k :=
        hb.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
      refine h1.trans ?_
      have hτ1 : τ ≤ 1 + τ := by linarith
      have hC0 : 0 ≤ |C k| := abs_nonneg _
      have h8 : 0 ≤ 8 ^ k := by positivity
      have e : Kf k * (|π / Real.sqrt 6| * τ) * 8 ^ k = (|π / Real.sqrt 6| * Kf k * 8 ^ k) * τ := by ring
      rw [e]
      have : (|π / Real.sqrt 6| * Kf k * 8 ^ k) * τ ≤ (|π / Real.sqrt 6| * Kf k * 8 ^ k) * (1 + τ) :=
        mul_le_mul_of_nonneg_left hτ1 (by positivity)
      nlinarith [this, mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ 1 + τ), abs_nonneg (C k)]
    · have hτ8 : τ ≤ 1 / 8 := (not_le.mp h).le
      have := hC k τ ⟨by linarith, hτ8⟩
      rw [Real.norm_eq_abs] at this
      have hK0 : 0 ≤ |π / Real.sqrt 6| * Kf k * 8 ^ k := by have := hKf.K_nonneg k; positivity
      nlinarith [le_abs_self (C k), mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 1 + τ), abs_nonneg (C k)]

/-- info: 'FormalResearch.SignUncertainty.hhatSqrtProfile_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatSqrtProfile_symbol

end FormalResearch.SignUncertainty
