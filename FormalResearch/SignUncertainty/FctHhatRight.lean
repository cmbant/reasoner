/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacRight
public import FormalResearch.SignUncertainty.FctHhatMacFamily

/-!
# `ĥ` macroscopic band: the right piece (`fct:hhat-mac`)

`hhatRight`: the right piece `∫₀^∞ ρR(τ) e^{i(cΦ_L - π/4)} hhatMacAmp dτ` (cutoff `cutR s ρ`, supported on `τ ≥ s(1 + w)`) of the `ĥ` half-line phase integral is
`O(c^{-3/2})` (regime of `L = R̃(s)`, `c^{-1/4} ≤ s ≤ sB`).  It is the amplitude-generic `macRight` at the CE kernel with the edge-amplitude family
`hhatEdgeAmpFamily` (`hhatMacAmp_symbol_ce`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **The `ĥ` right piece** (see the module docstring). -/
theorem hhatRight {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 48)
    (Kρ : ℕ → ℝ) (hKρ : ∀ j, 0 ≤ Kρ j) (KL : ℝ) :
    ∃ C sB c₀ : ℝ, 0 ≤ C ∧ 0 < sB ∧ sB ≤ 1 / 10 ∧ 16 ≤ c₀ ∧
      ∀ {c L1 α s L : ℝ} {ρ : ℝ → ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α →
        |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sB → L = farRt .ce K4 (-1) c α s →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) →
        (∀ τ, s / 8 < |τ - s| → ρ τ = 0) → (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
        ‖∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                hhatMacAmp K4 c L1 α τ)‖ ≤ C * c ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, sB, c₀, hC, hsB, hsB1, hc₀, H⟩ :=
    macRight .ce hhatMacAmp (hhatAdm h) (hhatEdgeAmpFamily hK4 h 81) K4 hK4 w hw0 hw1 Kρ hKρ KL
  exact ⟨C, sB, c₀, hC, hsB, hsB1, hc₀, fun hc hadm hL1 hα hτs hsB' hL hρcd hρ01 hρ1 hρ0 hρb =>
    H (Or.inr rfl) hc hadm hL1 hα hτs hsB' hL hρcd hρ01 hρ1 hρ0 hρb⟩

/-- info: 'FormalResearch.SignUncertainty.hhatRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatRight

end FormalResearch.SignUncertainty
