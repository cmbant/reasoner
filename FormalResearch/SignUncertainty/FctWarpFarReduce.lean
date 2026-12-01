/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctExactIbp
public import FormalResearch.SignUncertainty.FctInnerPhase

/-!
# Far band `fct:warp-asymp` (4): reduction of `warpMainNoRightDensity` to the half-line phase integral

For the zero pair `(L₁, α)` of `h : FctWarpSolveStmt K4` and `L = log(π² ξ) ≠ L₁`:

`warpMainNoRightDensity h ε c ξ
   = (1/N_c) (|C_Ai| c^{-5/6} / (L - L₁)) (c^{1/3}/π) Re ∫₀^∞ exp(i (c Φ_L(τ) - π/4)) a(τ) dτ`,

with `Φ_L(τ) := Φ̃(τ; L₁, α) + (L - L₁) τ` (`concretePhiTilde`) and `a := concreteEdgeAmp K4 c L₁ α`.
This combines the exact IBP identity `(fct:exact-ibp)` (`warpMainNoRightDensity_exact_ibp`), the exact
imaginary-axis factorisation `(fct:K0A-edge)` (`fctWarpIntegrand_eq_edge`) and the phase shift
`mellinK0_imag_shift`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The half-line phase integral `J_L := ∫₀^∞ exp(i (c Φ_L(τ) - π/4)) a(τ) dτ`,
`Φ_L = Φ̃(·; L₁, α) + (L - L₁) τ`, `a = concreteEdgeAmp K4 c L₁ α`. -/
noncomputable def warpPhaseIntegral (K4 ε c L1 α L : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ),
    Complex.exp (Complex.I * ((c * (concretePhiTilde K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
      concreteEdgeAmp K4 c L1 α τ

/-- `h_sq(L)` in phase form: `warpSqDensity = (c^{1/3}/π) Re J_L`. -/
theorem warpSqDensity_eq_phaseIntegral {K4 ε c L1 α ξ : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hξ : 0 < ξ) :
    warpSqDensity K4 ε c L1 α ξ =
      (c ^ (1 / 3 : ℝ) / π) * (warpPhaseIntegral K4 ε c L1 α (Real.log (π ^ 2 * ξ))).re := by
  unfold warpSqDensity warpPhaseIntegral
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have hτ0 : 0 < τ := mem_Ioi.mp hτ
  have h1 : mellinK0 c ((τ : ℂ) * Complex.I) ξ * fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((c * (Real.log (π ^ 2 * ξ) - L1) * τ : ℝ) : ℂ)) *
        fctWarpIntegrand K4 ε c L1 α τ := by
    rw [mellinK0_imag_shift hξ]
    unfold fctWarpIntegrand
    ring
  rw [h1, fctWarpIntegrand_eq_edge hε hc hτ0, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Far-band reduction.**  For `c ≥ c₀`, `ξ > 0`, `L = log(π² ξ) ≠ L₁`:
`warpMainNoRightDensity = (1/N_c)(|C_Ai| c^{-5/6}/(L - L₁)) (c^{1/3}/π) Re J_L`. -/
theorem warpMainNoRight_eq_phaseIntegral {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ c₀ : ℝ, 8 ≤ c₀ ∧ ∀ ε c ξ : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
      Real.log (π ^ 2 * ξ) ≠ fctWarpL1 h ε c →
      warpMainNoRightDensity h ε c ξ =
        (1 / fctNc h ε c) * (|uctCAi| * c ^ (-(5 / 6 : ℝ)) / (Real.log (π ^ 2 * ξ) - fctWarpL1 h ε c)) *
          ((c ^ (1 / 3 : ℝ) / π) *
            (warpPhaseIntegral K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) (Real.log (π ^ 2 * ξ))).re) := by
  obtain ⟨c₀, hc₀, hibp⟩ := warpMainNoRightDensity_exact_ibp hK4 h
  refine ⟨c₀, hc₀, fun ε c ξ hε hc hξ hne => ?_⟩
  have hc0 : 0 < c := by linarith [hc₀.trans hc]
  rw [(hibp ε c ξ hε hc hξ hne).2, warpSqDensity_eq_phaseIntegral hε hc0 hξ]


/-- The kind-indexed half-line phase integral (star: `warpPhaseIntegral`). -/
noncomputable def warpPhaseIntegralK (kind : StripKernelChoice) (K4 ε c L1 α L : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ),
    Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
      concreteEdgeAmpK kind K4 c L1 α τ

lemma warpPhaseIntegralK_star (K4 ε c L1 α L : ℝ) :
    warpPhaseIntegralK .star K4 ε c L1 α L = warpPhaseIntegral K4 ε c L1 α L := rfl

end FormalResearch.SignUncertainty
