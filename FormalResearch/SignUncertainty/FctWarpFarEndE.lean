/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarEndD

/-!
# Far band `fct:warp-asymp` (4): the endpoint hypothesis of the cusp estimate

`farEnd_pointwise`: for `0 < τ ≤ c^{-1/2}`, with `Φ = Φ̃(·; L₁, α) + (L - L₁) τ`, `u = L - θ₁^ε/c`
and the model amplitude `farModelAmp τ = (π²/12) τ^{-1/2} (2 e^{-τ} - e^{-2τ})`,

`‖a(τ) e^{i c Φ(τ)} - farModelAmp τ e^{i c u τ}‖ ≤ τ^{-1/2} C (c τ³ + τ² + τ/c)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `fct:warp-asymp` (4): the endpoint expansion of `a e^{icΦ}` against the model amplitude for `τ ≤ c^{-1/2}`. -/
lemma farEnd_pointwiseK (kind : StripKernelChoice) : ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
      ‖concreteEdgeAmpK kind K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          farModelAmp τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (C * (c * τ ^ 3 + τ ^ 2 + τ / c)) := by
  obtain ⟨C1, c1, hC10, hc1, hamp⟩ := farEnd_ampK kind
  obtain ⟨Cph, c2, hCph0, hc2, hph⟩ := farEnd_phaseK kind
  refine ⟨C1 * Cph + C1 + π ^ 2 / 12, max c1 c2, by positivity, hc1.trans (le_max_left _ _), ?_⟩
  intro K4 ε c L1 α L hK4 hε hc hτD hK4τ hL1 hα τ hτ hτc
  have hc0 : 0 < c := by linarith only [hc1, le_max_left c1 c2, hc]
  obtain ⟨hna, hda⟩ := hamp hK4 ((le_max_left _ _).trans hc) hτD hK4τ hL1 hα τ hτ hτc
  have hx := hph hK4 hε ((le_max_right _ _).trans hc) hτD hK4τ hα (L := L) (L1 := L1) τ hτ.le hτc
  set x : ℝ := c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - c * ((L - ctTheta1 ε / c) * τ) with hxdef
  set q := τ ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hτ _
  set a := concreteEdgeAmpK kind K4 c L1 α τ with ha
  set W0 : ℂ := (((π ^ 2 / 12) * q : ℝ) : ℂ) with hW0
  have hexp : Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; rw [hxdef]; push_cast; ring
  have hmod := farModel_sub_cusp_le hτ
  set u := Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, Complex.norm_exp]; simp
  have hdecomp : a * (u * Complex.exp (Complex.I * (x : ℂ))) - farModelAmp τ * u =
      u * (a * (Complex.exp (Complex.I * (x : ℂ)) - 1) + (a - W0) + (W0 - farModelAmp τ)) := by ring
  rw [hexp, hdecomp, norm_mul, hun, one_mul]
  have he : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    rw [Real.norm_eq_abs] at this; exact this
  have h1 : ‖a * (Complex.exp (Complex.I * (x : ℂ)) - 1)‖ ≤ q * (C1 * (Cph * (c * τ ^ 3 + τ ^ 2))) := by
    rw [norm_mul]
    calc ‖a‖ * ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ (q * C1) * (Cph * (c * τ ^ 3 + τ ^ 2)) :=
          mul_le_mul hna (he.trans hx) (norm_nonneg _) (by positivity)
      _ = q * (C1 * (Cph * (c * τ ^ 3 + τ ^ 2))) := by ring
  have h3 : ‖W0 - farModelAmp τ‖ ≤ q * ((π ^ 2 / 12) * τ ^ 2) := by
    rw [norm_sub_rev]
    refine hmod.trans (le_of_eq ?_)
    rw [hq]; ring
  have hsum : ‖a * (Complex.exp (Complex.I * (x : ℂ)) - 1) + (a - W0) + (W0 - farModelAmp τ)‖ ≤
      q * (C1 * (Cph * (c * τ ^ 3 + τ ^ 2))) + q * (C1 * (τ / c + τ ^ 2)) + q * ((π ^ 2 / 12) * τ ^ 2) :=
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hda)) h3))
  refine hsum.trans ?_
  have hτc0 : 0 ≤ τ / c := by positivity
  have hτ0 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hcτ3 : 0 ≤ c * τ ^ 3 := by positivity
  have hfin : C1 * (Cph * (c * τ ^ 3 + τ ^ 2)) + C1 * (τ / c + τ ^ 2) + (π ^ 2 / 12) * τ ^ 2 ≤
      (C1 * Cph + C1 + π ^ 2 / 12) * (c * τ ^ 3 + τ ^ 2 + τ / c) := by
    have e1 : 0 ≤ C1 * Cph := by positivity
    nlinarith only [mul_nonneg e1 hcτ3, mul_nonneg e1 hτ0, mul_nonneg hC10 hτc0, mul_nonneg hC10 hτ0,
      mul_nonneg hC10 hcτ3, mul_nonneg (by positivity : (0 : ℝ) ≤ π ^ 2 / 12) hτ0,
      mul_nonneg (by positivity : (0 : ℝ) ≤ π ^ 2 / 12) hcτ3, mul_nonneg (by positivity : (0 : ℝ) ≤ π ^ 2 / 12) hτc0,
      mul_nonneg e1 hτc0]
  nlinarith only [mul_le_mul_of_nonneg_left hfin hq0.le]




/-- `fct:warp-asymp` (4): the endpoint expansion of `a e^{icΦ}` against the model amplitude for `τ ≤ c^{-1/2}`. -/
lemma farEnd_pointwise : ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
      ‖concreteEdgeAmp K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTilde K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          farModelAmp τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (C * (c * τ ^ 3 + τ ^ 2 + τ / c)) :=
  farEnd_pointwiseK StripKernelChoice.star 


/-- info: 'FormalResearch.SignUncertainty.farEnd_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farEnd_pointwise
end FormalResearch.SignUncertainty
