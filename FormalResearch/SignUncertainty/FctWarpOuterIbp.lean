/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpDerivEdgeK
public import FormalResearch.SignUncertainty.FctWarpOuterPhi
public import FormalResearch.SignUncertainty.FctPhiKillSymbol
public import FormalResearch.SignUncertainty.FctInnerSymbols

public import FormalResearch.SignUncertainty.FctWarpOuterIbpK

/-!
# Outer shoulder integration by parts for `fct:warp-asymp` (1): star wrapper

The kind-generic proof is `fctWarpOuter_shoulder_boundsK` in `FctWarpOuterIbpK.lean`; this file keeps
the star statement `fctWarpOuter_shoulder_bounds` (`fctWarpOuter_shoulder_boundsK .star`).
The cutoff `outerChiOut c τ = 1 - outerChiIn (τ / τ₁)` and its edge bounds live in the K module.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- Uniform outer shoulder IBP bounds for `fctWarpIntegrand`, `fctWarpIntegrandDerivL`, and
`fctWarpIntegrandDerivAlpha` on `(0, ∞)` using `outerChiOut c` (star case of
`fctWarpOuter_shoulder_boundsK`). -/
theorem fctWarpOuter_shoulder_bounds :
    ∃ (C c₀ : ℝ), 0 ≤ C ∧ 16 ≤ c₀ ∧
      ∀ {K4 ε c L1 α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        concreteEll1 ε c L1 ∈ Set.Ioo (0 : ℝ) 2.55 →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrand K4 ε c L1 α τ) (Ioi 0) ∧
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrandDerivL K4 ε c L1 α τ) (Ioi 0) ∧
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrandDerivAlpha K4 ε c L1 α τ) (Ioi 0) ∧
        ‖∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrand K4 ε c L1 α τ‖ ≤ C * c ^ (-(31 / 8 : ℝ)) ∧
        ‖∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrandDerivL K4 ε c L1 α τ‖ ≤ C * c ^ (-(23 / 8 : ℝ)) ∧
        ‖∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrandDerivAlpha K4 ε c L1 α τ‖ ≤ C * c ^ (-(31 / 8 : ℝ)) :=
  fctWarpOuter_shoulder_boundsK .star

/-- info: 'FormalResearch.SignUncertainty.fctWarpOuter_shoulder_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpOuter_shoulder_bounds

end FormalResearch.SignUncertainty
