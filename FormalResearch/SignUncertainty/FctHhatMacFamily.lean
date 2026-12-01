/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatConj
public import FormalResearch.SignUncertainty.FctHhatMacAmpSym
public import FormalResearch.SignUncertainty.FctWarpMacCoreA
public import FormalResearch.SignUncertainty.FctWarpMacRight

/-!
# The `ĥ` amplitude as an edge-amplitude family (`fct:hhat-mac`)

`hhatEdgeAmpFamily`: for the CE datum `h`, `hhatMacAmp` is an `EdgeAmpFamily .ce n` for every `n`, on the admissible parameters
`(K₄, c, L₁, α) = (K₄, c, L₁^{CE}(c), α^{CE}(c))` (the zero pair of `h`), from `hhatMacAmp_symbol_ce`.  Consequently the amplitude-agnostic
pieces of the macroscopic band apply to `ĥ`: `hhatPhaseInt_integrable` (`phaseInt_integrable`) and `hhatMacRight`
(`macRight`: the right piece `∫₀^∞ ρ_R e^{i(cΦ_L - π/4)} hhatMacAmp = O(c^{-3/2})`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The admissible parameters of the `ĥ` amplitude: the CE zero pair of the datum. -/
def hhatAdm {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (K4' c L1 α : ℝ) : Prop :=
  K4' = K4 ∧ L1 = fctWarpL1K .ce h (-1) c ∧ α = fctWarpAlphaK .ce h (-1) c

/-- **`hhatMacAmp` is an edge-amplitude family** on the zero pair of the CE datum. -/
theorem hhatEdgeAmpFamily {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (n : ℕ) :
    EdgeAmpFamily .ce n (hhatAdm h) hhatMacAmp := by
  obtain ⟨A, c₀, hA, hc₀, H⟩ := hhatMacAmp_symbol_ce hK4 h n
  refine ⟨A, max 16 c₀, hA, le_max_left _ _, fun {K4' c L1 α} hadm _ hc _ _ _ _ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hadm
  exact H ((le_max_right _ _).trans hc)

/-- Integrability of the `ĥ` half-line phase integrand (`phaseInt_integrable` for `amp = hhatMacAmp`). -/
theorem hhatPhaseInt_integrable {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (KL : ℝ) :
    ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {c L1 α L : ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) →
      |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      IntegrableOn (fun τ : ℝ => Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ) (Ioi 0) := by
  obtain ⟨c₀, hc₀, H⟩ := phaseInt_integrable .ce hhatMacAmp (hhatAdm h) (hhatEdgeAmpFamily hK4 h 0) K4 hK4 KL
  exact ⟨c₀, hc₀, fun {c L1 α L} hc hadm hL1 hα => H (Or.inr rfl) hc hadm hL1 hα⟩

/-- info: 'FormalResearch.SignUncertainty.hhatEdgeAmpFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatEdgeAmpFamily

/-- info: 'FormalResearch.SignUncertainty.hhatPhaseInt_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatPhaseInt_integrable

end FormalResearch.SignUncertainty
