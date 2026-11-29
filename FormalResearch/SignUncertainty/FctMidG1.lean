/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpAsympWin
public import FormalResearch.SignUncertainty.FctWarpMidAiry

/-!
# Square inequality for `g₁` on the middle band (`fct:physical-positive` (ii))

`g1_mid_square`: for `v ≥ 100` and `|Δ| ≤ v/4`,
`ceG1 (a₁) (-v + Δ) ≤ 8 Ai(-v)²/(v - |a₁|)² + C_g √v Δ²/(v - |a₁|)²`
(the elementary square inequality with the Airy energy bound `Ai'(-x)² ≤ C_A √x`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special

namespace FormalResearch.SignUncertainty

theorem g1_mid_square :
    ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ {v Δ : ℝ}, 100 ≤ v → |Δ| ≤ v / 4 →
      ceG1 (airyZero 1) (-v + Δ) ≤
        8 * airyAi (-v) ^ 2 / (v - |airyZero 1|) ^ 2 +
          C_g * Real.sqrt v * Δ ^ 2 / (v - |airyZero 1|) ^ 2 := by
  obtain ⟨cA, CA, hcA, hcACA, hE⟩ := airyEnergy_two_sided
  have hCA0 : 0 ≤ CA := hcA.le.trans hcACA
  refine ⟨16 * CA, by positivity, fun {v Δ} hv hΔ => ?_⟩
  have ha1 := airyZero_one
  have ha1_abs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith only [ha1.2])
  have hv0 : 0 < v := by linarith only [hv]
  have hΔ' := abs_le.mp hΔ
  have hden : 0 < v - |airyZero 1| := by rw [ha1_abs]; linarith only [hv, ha1.1]
  have hu_lt : -v + Δ < airyZero 1 := by linarith only [hv, hΔ'.2, ha1.1]
  have hne : -v + Δ ≠ airyZero 1 := hu_lt.ne
  have hsq := ceG1_mul_sub_sq (-v + Δ)
  have hgap : (v - |airyZero 1|) / 2 ≤ airyZero 1 - (-v + Δ) := by
    rw [ha1_abs]; linarith only [hv, hΔ'.2, ha1.1]
  have hgap_sq : ((v - |airyZero 1|) / 2) ^ 2 ≤ (-v + Δ - airyZero 1) ^ 2 := by
    have : (-v + Δ - airyZero 1) ^ 2 = (airyZero 1 - (-v + Δ)) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ (by positivity) hgap 2
  -- mean value bound for `Ai`
  have hmvt : |airyAi (-v + Δ) - airyAi (-v)| ≤ Real.sqrt (CA * Real.sqrt (2 * v)) * |Δ| := by
    have hsub : uIcc (-v) (-v + Δ) ⊆ Icc (-(5 * v / 4)) (-(3 * v / 4)) := fun x hx => by
      rw [Set.mem_uIcc] at hx
      constructor <;> rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith only [h1, h2, hΔ'.1, hΔ'.2, hv]
    have hbd : ∀ x ∈ uIcc (-v) (-v + Δ), ‖airyAi' x‖ ≤ Real.sqrt (CA * Real.sqrt (2 * v)) := fun x hx => by
      have hxm := hsub hx
      have hy1 : 1 ≤ -x := by linarith only [hxm.2, hv]
      have hE1 := (hE hy1).2
      have hne' : -(-x) = x := neg_neg x
      rw [hne'] at hE1
      have hAi'_sq : airyAi' x ^ 2 ≤ CA * Real.sqrt (-x) := by
        have : 0 ≤ (-x) * airyAi x ^ 2 := by positivity
        linarith only [hE1, this]
      have hsqrt_le : Real.sqrt (-x) ≤ Real.sqrt (2 * v) := Real.sqrt_le_sqrt (by linarith only [hxm.1, hv])
      rw [Real.norm_eq_abs]
      calc |airyAi' x| = Real.sqrt (airyAi' x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (CA * Real.sqrt (2 * v)) :=
            Real.sqrt_le_sqrt (hAi'_sq.trans (mul_le_mul_of_nonneg_left hsqrt_le hCA0))
    have hm := (convex_uIcc (-v) (-v + Δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_airyAi z).hasDerivWithinAt) hbd left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show -v + Δ - -v = Δ by ring] at hm
    exact hm
  have hAi_sq : airyAi (-v + Δ) ^ 2 ≤ 2 * airyAi (-v) ^ 2 + 4 * CA * Real.sqrt v * Δ ^ 2 := by
    have h1 : airyAi (-v + Δ) = airyAi (-v) + (airyAi (-v + Δ) - airyAi (-v)) := by ring
    have h2 : (airyAi (-v + Δ) - airyAi (-v)) ^ 2 ≤ CA * Real.sqrt (2 * v) * Δ ^ 2 := by
      calc (airyAi (-v + Δ) - airyAi (-v)) ^ 2 = |airyAi (-v + Δ) - airyAi (-v)| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (CA * Real.sqrt (2 * v)) * |Δ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
        _ = CA * Real.sqrt (2 * v) * Δ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have h3 : Real.sqrt (2 * v) ≤ 2 * Real.sqrt v := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt hv0.le
      nlinarith only [this, Real.sqrt_nonneg v]
    have h4 : CA * Real.sqrt (2 * v) * Δ ^ 2 ≤ 2 * CA * Real.sqrt v * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 hCA0
      nlinarith only [this, sq_nonneg Δ]
    set a := airyAi (-v)
    set d := airyAi (-v + Δ) - airyAi (-v)
    have h5 : airyAi (-v + Δ) = a + d := h1
    rw [h5]
    nlinarith only [h2, h4, sq_nonneg (a - d)]
  -- assemble
  have hg_eq : ceG1 (airyZero 1) (-v + Δ) = airyAi (-v + Δ) ^ 2 / (-v + Δ - airyZero 1) ^ 2 := by
    have hpos : 0 < (-v + Δ - airyZero 1) ^ 2 := by
      have : -v + Δ - airyZero 1 ≠ 0 := sub_ne_zero.mpr hne
      positivity
    field_simp; linarith only [hsq]
  have hq4 : 0 < ((v - |airyZero 1|) / 2) ^ 2 := by positivity
  rw [hg_eq]
  calc airyAi (-v + Δ) ^ 2 / (-v + Δ - airyZero 1) ^ 2
      ≤ airyAi (-v + Δ) ^ 2 / ((v - |airyZero 1|) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) hq4 hgap_sq
    _ ≤ (2 * airyAi (-v) ^ 2 + 4 * CA * Real.sqrt v * Δ ^ 2) / ((v - |airyZero 1|) / 2) ^ 2 := by
        gcongr
    _ = 8 * airyAi (-v) ^ 2 / (v - |airyZero 1|) ^ 2 + 16 * CA * Real.sqrt v * Δ ^ 2 / (v - |airyZero 1|) ^ 2 := by
        field_simp; ring

/-- info: 'FormalResearch.SignUncertainty.g1_mid_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g1_mid_square

end FormalResearch.SignUncertainty
