/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctBhatProfile
public import FormalResearch.SignUncertainty.FctVacuumCancelBounds
public import FormalResearch.SignUncertainty.FctWarpZeroDefs

/-!
# Size of the compensator `v = vTotal` at the Cohn--Elkies zero value (component (E), origin matching, item (b))

`ceV_small`: for `K₄ ≥ 1`, `h : FctWarpSolveStmtK .ce K₄` and large `c`, with `α = fctWarpAlphaK .ce h (-1) c` and `τ₁ = c^{-1/4}`,
`v = vTotal .ce K₄ c α τ₁` is continuous, `|v| ≤ M c^{-1/2}` everywhere and `v = 0` for `t ≥ 10 c^{-1/4}`
(`vTotal_bounds`, `|α| ≤ C c^{-2/3} ≤ τ₁²` from `fct:warp-asymp` (1)).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

lemma ceV_small {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      Continuous (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ)))) ∧
      (∀ t, |vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) t| ≤ M * c ^ (-(1 / 2 : ℝ))) ∧
      ∀ t, 10 * c ^ (-(1 / 4 : ℝ)) ≤ t → vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) t = 0 := by
  obtain ⟨τ₀, hτ₀, hV⟩ := FctSym.vTotal_bounds .ce
  obtain ⟨M, hM0, hMb⟩ := hV K4 hK4
  obtain ⟨Cα, c₁, hwz⟩ := fctWarpZeroK_of_solve .ce h
  refine ⟨M, max (max c₁ 1) (max ((τ₀⁻¹) ^ 4) ((|Cα| + 1) ^ 6)), hM0, le_max_of_le_left (le_max_right _ _), fun {c} hc => ?_⟩
  have hc₁ : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcτ : (τ₀⁻¹) ^ 4 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcC : (|Cα| + 1) ^ 6 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c ^ (-(1 : ℝ)) := by
      rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [this, Real.rpow_neg hc0.le, Real.rpow_one]; field_simp
  have hτle : τ₁ ≤ τ₀ := by
    have h1 : τ₁ ^ 4 ≤ τ₀ ^ 4 := by
      have : τ₁ ^ 4 = c⁻¹ := by
        have h4 : τ₁ ^ 4 * c = 1 := hτ₁4
        field_simp at h4 ⊢; linarith
      rw [this]
      have h2 : 0 < (τ₀⁻¹) ^ 4 := by positivity
      calc c⁻¹ ≤ ((τ₀⁻¹) ^ 4)⁻¹ := inv_anti₀ h2 hcτ
        _ = τ₀ ^ 4 := by rw [inv_pow, inv_inv]
    exact le_of_pow_le_pow_left₀ (by norm_num) hτ₀.le h1
  have hα : |fctWarpAlphaK .ce h (-1) c| ≤ τ₁ ^ 2 := by
    refine (hwz (-1) c rfl hc₁).2.trans ?_
    rw [hτ₁sq]
    have h6 : |Cα| + 1 ≤ c ^ (1 / 6 : ℝ) := by
      have : ((|Cα| + 1) ^ 6) ^ (1 / 6 : ℝ) ≤ c ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hcC (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num,
        Real.rpow_one] at this
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * (c ^ (1 / 6 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
    rw [e]
    have hp : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hq : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
    have : Cα * (c ^ (-(1 / 2 : ℝ)) * (c ^ (1 / 6 : ℝ))⁻¹) ≤ |Cα| * (c ^ (-(1 / 2 : ℝ)) * (c ^ (1 / 6 : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    refine this.trans ?_
    have h7 : |Cα| * (c ^ (1 / 6 : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hq]; linarith
    calc |Cα| * (c ^ (-(1 / 2 : ℝ)) * (c ^ (1 / 6 : ℝ))⁻¹) = c ^ (-(1 / 2 : ℝ)) * (|Cα| * (c ^ (1 / 6 : ℝ))⁻¹) := by ring
      _ ≤ c ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left h7 hp.le
      _ = _ := mul_one _
  obtain ⟨hcont, hb, hz⟩ := hMb hc0 hτ₁pos hτle hτ₁4 hα
  refine ⟨hcont, fun t => ?_, hz⟩
  rw [← hτ₁sq]; exact hb t

/-- info: 'FormalResearch.SignUncertainty.ceV_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceV_small

end FormalResearch.SignUncertainty
