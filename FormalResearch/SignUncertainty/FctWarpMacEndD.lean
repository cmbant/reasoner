/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndB
public import FormalResearch.SignUncertainty.FctWarpMacEndC
public import FormalResearch.SignUncertainty.FctWarpFarEndC

/-!
# Macroscopic band `fct:warp-asymp` (3): exact factorisation of the endpoint integrand

For `0 < τ < 1/4`, `τ ≤ 2τ₁` (`τ₁ = c^{-1/4}`), `u = L - θ₁^ε/c`, the integrand `a(τ) e^{icΦ(τ)}` equals

`(π²/12) τ^{-1/2} · g₁(τ) · Q(τ) · e^{-iζ} · e^{w} · e^{icuτ}`,

`ζ = (π²/36) c τ³`, `Q = 1 - L₁ φ_kill(iτ; c^{-1/12})/m`, `w = -K₄τ⁴ + v₁ + ατ² + B_c(iτ) + iδ`,
`δ = -c(∫₀^τ m - (π²/36)τ³) - (θ_ε(τ) - θ₁^ετ) + ϑ_D(τ)` (`concreteEdgeAmp_inner`, `farEnd_phase_eq`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- The real phase defect `δ`. -/
noncomputable def macDelta (kind : StripKernelChoice) (K4 ε c α τ : ℝ) : ℝ :=
  -(c * ((∫ u in (0 : ℝ)..τ, uctM u) - (π ^ 2 / 36) * τ ^ 3)) - (outerTheta ε τ - ctTheta1 ε * τ) +
    fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) τ

/-- The complex defect exponent `w`. -/
noncomputable def macW (kind : StripKernelChoice) (K4 ε c α τ : ℝ) : ℂ :=
  -((K4 * τ ^ 4 : ℝ) : ℂ) + (v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) τ : ℂ) + ((α * τ ^ 2 : ℝ) : ℂ) +
    FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) + Complex.I * ((macDelta kind K4 ε c α τ : ℝ) : ℂ)

/-- **Exact factorisation of the endpoint integrand.** -/
lemma macEnd_decomp (kind : StripKernelChoice) {K4 ε c L1 α L τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose)
    (hα : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4) (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    concreteEdgeAmpK kind K4 c L1 α τ *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) =
      ((π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((g1Fun τ : ℝ) : ℂ) *
          ((1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) *
          Complex.exp (-(Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ))) * Complex.exp (macW kind K4 ε c α τ)) *
        Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) := by
  rw [concreteEdgeAmpK_inner kind hK4 hc hτ₁ hα hτ0 hτ2]
  have hph := farEnd_phase_eqK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) (τ := τ) hc
  have hfull : c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) =
      c * ((L - ctTheta1 ε / c) * τ) + (-(π ^ 2 / 36 * c * τ ^ 3) + macDelta kind K4 ε c α τ) := by
    have : c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) = c * ((L - ctTheta1 ε / c) * τ) +
        (c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - c * ((L - ctTheta1 ε / c) * τ)) := by ring
    rw [this, hph]
    unfold macDelta
    ring
  rw [hfull]
  rw [sqrt_mderiv_div hτ0 hτ4]
  unfold macW
  have e1 : Complex.exp (Complex.I * (((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ) +
      (((-(π ^ 2 / 36 * c * τ ^ 3) + macDelta kind K4 ε c α τ : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((macDelta kind K4 ε c α τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  push_cast at e1 ⊢
  rw [e1]
  simp only [Complex.exp_add]
  ring

/-- info: 'FormalResearch.SignUncertainty.macEnd_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_decomp

end FormalResearch.SignUncertainty
