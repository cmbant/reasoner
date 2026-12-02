/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeMidPos
public import FormalResearch.SignUncertainty.WindowTranslation
public import FormalResearch.SignUncertainty.UctPosFloorWpos

/-!
# The floor multipliers are uniformly bounded on the closed right half-plane (component (E), origin matching, item (d))

`ctWflMain_norm_le`, `ctWflRefl_norm_le`: there is `C` with `‖W_fl(ζ)‖ ≤ C` for all `K ≥ 0`, `c > 0` and `Re ζ ≥ 0`
(`W_fl = ctWflMain K c = liftSymbol uctSpos (β₁ K ε_c / 2) 4 (c^{1/3} ζ)`, `W_fl^{refl} = W_fl(1 - ζ)`).  In particular the
floor values `W_fl(0)` and `W_fl(1)` entering the origin matching of `fct:ce-band` are `O(1)` uniformly in `c` and `K`
(`W_fl(0) = k ∫ uctSpos` exactly by `liftSymbol_zero_eq`, not needed here).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

/-- **Uniform bound of the main floor multiplier on `Re ζ ≥ 0`** (the `U.2` right-half-plane bound of `uctSpos`, uniform in the
Beurling parameter). -/
lemma ctWflMain_norm_le : ∃ C : ℝ, 0 < C ∧ ∀ {K c : ℝ} {ζ : ℂ}, 0 ≤ K → 0 < c → 0 ≤ ζ.re → ‖ctWflMain K c ζ‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := hasU2_norm_liftSymbol_le_unif hasU2_uctSpos
  refine ⟨C, hC, fun {K c ζ} hK hc hζ => ?_⟩
  have hδ : 0 ≤ ceBeta1 * K * liftEps c / 2 := by
    have := ceBeta1_pos; have := liftEps_pos hc; positivity
  have hw : 0 ≤ (((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ζ).re := by
    rw [Complex.re_ofReal_mul]; exact mul_nonneg (Real.rpow_nonneg hc.le _) hζ
  have := hb 4 hδ hw
  unfold ctWflMain
  refine this.trans ?_
  have h1 : (1 : ℝ) ≤ 1 + |(((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ζ).im| := by linarith [abs_nonneg (((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ζ).im]
  have h2 : (1 + |(((c ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ζ).im|) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  nlinarith

/-- The reflected floor multiplier `W_fl(1 - ζ)` is bounded on `Re ζ ≤ 1`. -/
lemma ctWflRefl_norm_le : ∃ C : ℝ, 0 < C ∧ ∀ {K c : ℝ} {ζ : ℂ}, 0 ≤ K → 0 < c → ζ.re ≤ 1 → ‖ctWflRefl K c ζ‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := ctWflMain_norm_le
  exact ⟨C, hC, fun {K c ζ} hK hc hζ => hb hK hc (by simpa using hζ)⟩

/-- info: 'FormalResearch.SignUncertainty.ctWflMain_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctWflMain_norm_le

/-- info: 'FormalResearch.SignUncertainty.ctWflRefl_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctWflRefl_norm_le

end FormalResearch.SignUncertainty
