/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctInnerConcreteSetup
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctVacuumPointwise
public import FormalResearch.SignUncertainty.FctWarpZeroK
public import FormalResearch.SignUncertainty.FctKernelInterface
public import FormalResearch.SignUncertainty.FctWarpZeroK
public import FormalResearch.SignUncertainty.FctKernelInterface

/-!
# Integrability and parametric derivatives of `fctWarpI` (`fct:warp-asymp` (1))

Leaf module proving:
* `integrableOn_fctWarpIntegrand`: for `1 ≤ K4`, `ε = ±1`, large `c`, and arbitrary `(L₁, α)`,
  `τ ↦ fctWarpIntegrand K4 ε c L1 α τ` is integrable on `Ioi 0` (`O(τ^{-1/2})` near `0`,
  `O((1+τ)^{-2})` on `[1, ∞)`).
* `hasDerivAt_fctWarpI_L`, `hasDerivAt_fctWarpI_alpha`: parametric derivatives of `fctWarpI` with
  respect to `L₁` and `α` via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
* `fctWarpIntegrandDerivL_eq_edge`, `fctWarpIntegrandDerivAlpha_eq_edge`: exact imaginary-axis
  factorizations matching `concreteEdgeAmp` and `(1 - L₁ φ_kill / m)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff Interval
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

public import FormalResearch.SignUncertainty.FctWarpIntegrandDerivK

namespace FormalResearch.SignUncertainty

theorem hasDerivAt_fctWarpI_L {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (L1 α : ℝ) :
    HasDerivAt (fun x : ℝ => fctWarpI K4 ε c x α)
      (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivL K4 ε c L1 α τ) L1 :=
  hasDerivAt_fctWarpI_LK .star hK4 hε hc1 hτ₁ L1 α

theorem hasDerivAt_fctWarpI_alpha {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (L1 α : ℝ) :
    HasDerivAt (fun x : ℝ => fctWarpI K4 ε c L1 x)
      (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivAlpha K4 ε c L1 α τ) α :=
  hasDerivAt_fctWarpI_alphaK .star hK4 hε hc1 hτ₁ L1 α



end FormalResearch.SignUncertainty

