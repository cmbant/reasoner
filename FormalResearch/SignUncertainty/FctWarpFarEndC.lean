/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarEndB
public import FormalResearch.SignUncertainty.FctWarpFarModel
public import FormalResearch.SignUncertainty.FctWarpFarAmp

/-!
# Far band `fct:warp-asymp` (4): the endpoint expansion of the edge amplitude and phase

For `0 < τ ≤ c^{-1/2}` (`c ≥ c₀`, `|L₁| ≤ 3 c^{-1/2}`, `|α| ≤ τ₁²`, `τ₁ = c^{-1/4}`):

* `farEnd_amp`: `‖a(τ) - (π²/12) τ^{-1/2}‖ ≤ C τ^{-1/2} (τ/c + τ²)` and `‖a(τ)‖ ≤ C τ^{-1/2}`,
  `a = concreteEdgeAmp K4 c L₁ α`;
* `farEnd_phase`: `|c Φ(τ) - c u τ| ≤ C (c τ³ + τ²)`, `Φ = Φ̃(·; L₁, α) + (L - L₁) τ`, `u = L - θ₁^ε/c`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- The exact phase deviation at the cusp: `c Φ(τ) - c u τ = -c ∫₀^τ m - (θ_ε(τ) - θ₁ τ) + ϑ_D(τ)`. -/
lemma farEnd_phase_eqK (kind : StripKernelChoice) {K4 ε c L1 α L τ : ℝ} (hc : 0 < c) :
    c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - c * ((L - ctTheta1 ε / c) * τ) =
      -(c * ∫ u in (0 : ℝ)..τ, uctM u) - (outerTheta ε τ - ctTheta1 ε * τ) +
        fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ := by
  unfold concretePhiTildeK concretePhiLambdaK concretePhiPh
  change c * (L1 * τ - (∫ u in (0 : ℝ)..τ, uctM u) - c⁻¹ * outerTheta ε τ +
    1 * c⁻¹ * fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ + (L - L1) * τ) -
    c * ((L - ctTheta1 ε / c) * τ) = _
  field_simp
  ring

/-- `|c Φ - c u τ| ≤ C (c τ³ + τ²)` for `0 ≤ τ ≤ c^{-1/2}`. -/
lemma farEnd_phaseK (kind : StripKernelChoice) : ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
      |c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - c * ((L - ctTheta1 ε / c) * τ)| ≤
        C * (c * τ ^ 3 + τ ^ 2) := by
  obtain ⟨Bm, hBm0, hBm⟩ := farEnd_intM
  obtain ⟨Cθ, hCθ0, hθ⟩ := farEnd_theta
  obtain ⟨M, hM0, hM⟩ := farEnd_vThetaK kind
  refine ⟨Bm + Cθ + M, 64, by positivity, by norm_num, ?_⟩
  intro K4 ε c L1 α L hK4 hε hc hτD hK4τ hα τ hτ0 hτc
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hτ₁ : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hτc2 : c ^ (-(1 / 2 : ℝ)) = (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁1 : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hτ18 : τ ≤ 1 / 8 := by
    have h1 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 := by
      have : (c ^ (-(1 / 2 : ℝ))) = (c ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
      rw [this]
      have h64 : (8 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        have : (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
        exact Real.rpow_le_rpow (by norm_num) (by linarith only [hc]) (by norm_num)
      calc (c ^ (1 / 2 : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h64
        _ = 1 / 8 := by norm_num
    linarith only [hτc, h1]
  have hτ₁τ : τ ≤ c ^ (-(1 / 4 : ℝ)) := by
    refine hτc.trans ?_
    rw [hτc2]
    calc (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ c ^ (-(1 / 4 : ℝ)) * 1 := by
          rw [_root_.sq]; exact mul_le_mul_of_nonneg_left hτ₁1 hτ₁.le
      _ = _ := mul_one _
  rw [farEnd_phase_eqK kind hc0]
  obtain ⟨-, hϑ⟩ := hM hK4 hc0 hτD hK4τ hα τ hτ0 hτ₁τ
  have hI := hBm τ hτ0 hτ18
  have hT := hθ hε τ hτ0 (by linarith only [hτ18])
  have hτ3 : 0 ≤ c * τ ^ 3 := by positivity
  have hτ3' : τ ^ 3 ≤ c * τ ^ 3 := le_mul_of_one_le_left (by positivity) hc1
  have h1 : |c * ∫ u in (0 : ℝ)..τ, uctM u| ≤ c * (Bm * τ ^ 3) := by
    rw [abs_mul, abs_of_pos hc0]; exact mul_le_mul_of_nonneg_left hI hc0.le
  calc |-(c * ∫ u in (0 : ℝ)..τ, uctM u) - (outerTheta ε τ - ctTheta1 ε * τ) +
          fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ|
      ≤ |c * ∫ u in (0 : ℝ)..τ, uctM u| + |outerTheta ε τ - ctTheta1 ε * τ| +
          |fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ| := by
        have h3 := abs_add_three (-(c * ∫ u in (0 : ℝ)..τ, uctM u)) (-(outerTheta ε τ - ctTheta1 ε * τ))
          (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ)
        rw [abs_neg, abs_neg] at h3
        have e : -(c * ∫ u in (0 : ℝ)..τ, uctM u) - (outerTheta ε τ - ctTheta1 ε * τ) +
            fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ =
            -(c * ∫ u in (0 : ℝ)..τ, uctM u) + -(outerTheta ε τ - ctTheta1 ε * τ) +
            fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ := by ring
        rw [e]; exact h3
    _ ≤ c * (Bm * τ ^ 3) + Cθ * τ ^ 3 + M * τ ^ 2 := add_le_add (add_le_add h1 hT) hϑ
    _ ≤ (Bm + Cθ + M) * (c * τ ^ 3 + τ ^ 2) := by
        have e1 : c * (Bm * τ ^ 3) = Bm * (c * τ ^ 3) := by ring
        have e2 : Cθ * τ ^ 3 ≤ Cθ * (c * τ ^ 3) := mul_le_mul_of_nonneg_left hτ3' hCθ0
        have e3 : 0 ≤ M * τ ^ 2 := by positivity
        have e4 : 0 ≤ Bm * τ ^ 2 := by positivity
        have e5 : 0 ≤ Cθ * τ ^ 2 := by positivity
        have e6 : 0 ≤ M * (c * τ ^ 3) := by positivity
        nlinarith only [e1, e2, e3, e4, e5, e6]



/-- The exact phase deviation at the cusp: `c Φ(τ) - c u τ = -c ∫₀^τ m - (θ_ε(τ) - θ₁ τ) + ϑ_D(τ)`. -/
lemma farEnd_phase_eq {K4 ε c L1 α L τ : ℝ} (hc : 0 < c) :
    c * (concretePhiTilde K4 ε c τ (L1, α) + (L - L1) * τ) - c * ((L - ctTheta1 ε / c) * τ) =
      -(c * ∫ u in (0 : ℝ)..τ, uctM u) - (outerTheta ε τ - ctTheta1 ε * τ) +
        fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) τ :=
  farEnd_phase_eqK StripKernelChoice.star hc


/-- `|c Φ - c u τ| ≤ C (c τ³ + τ²)` for `0 ≤ τ ≤ c^{-1/2}`. -/
lemma farEnd_phase : ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
      |c * (concretePhiTilde K4 ε c τ (L1, α) + (L - L1) * τ) - c * ((L - ctTheta1 ε / c) * τ)| ≤
        C * (c * τ ^ 3 + τ ^ 2) :=
  farEnd_phaseK StripKernelChoice.star 

end FormalResearch.SignUncertainty
