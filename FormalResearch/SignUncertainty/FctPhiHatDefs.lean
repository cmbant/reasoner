/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingDefs
public import FormalResearch.SignUncertainty.FctWarpPairKDefs

/-!
# The kind-generic splitting function `Φ̂_c`: definitions (`(fct:Phihat-def)`)

`fctNcCK`, `fctBetaCK`, `fctPhiHatAtK`, `fctPhiHatK` (star cases `rfl`).  Upstream of the splitting layer; re-used by `FctHhatDefs`.  Class: definitions only.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `N_c = Φ^warp_c(1)` (complex form) for the kernel `kind` (`fctNcC` is the star case). -/
noncomputable def fctNcCK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) : ℂ :=
  fctPhiWarpK kind K4 ε c L1 α 1

/-- `β_c = Φ^warp_c'(1)/N_c` for the kernel `kind` (`fctBetaC` is the star case). -/
noncomputable def fctBetaCK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) : ℂ :=
  deriv (fctPhiWarpK kind K4 ε c L1 α) 1 / fctNcCK kind K4 ε c L1 α

/-- `Φ̂_c = Φ^warp_c/N_c + β_c q₁` (`(fct:Phihat-def)`) for the kernel `kind`; `fctPhiHatAt` is the case `kind = .star`. -/
noncomputable def fctPhiHatAtK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) (ζ : ℂ) : ℂ :=
  fctPhiWarpK kind K4 ε c L1 α ζ / fctNcCK kind K4 ε c L1 α + fctBetaCK kind K4 ε c L1 α * fctQ1 ζ

/-- The star case of `fctNcCK` is `fctNcC` (definitional). -/
theorem fctNcCK_star (K4 ε c L1 α : ℝ) : fctNcCK .star K4 ε c L1 α = fctNcC K4 ε c L1 α := rfl

/-- The star case of `fctBetaCK` is `fctBetaC` (definitional). -/
theorem fctBetaCK_star (K4 ε c L1 α : ℝ) : fctBetaCK .star K4 ε c L1 α = fctBetaC K4 ε c L1 α := rfl

/-- The star case of `fctPhiHatAtK` is `fctPhiHatAt` (definitional). -/
theorem fctPhiHatAtK_star (K4 ε c L1 α : ℝ) (ζ : ℂ) :
    fctPhiHatAtK .star K4 ε c L1 α ζ = fctPhiHatAt K4 ε c L1 α ζ := rfl


/-- **`Φ̂_c`** of `fct:splitting` for the chosen zero pair of the kernel `kind` (`fctPhiHat h` is the star case). -/
noncomputable def fctPhiHatK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : ℝ → ℝ → ℂ → ℂ :=
  fun ε c => fctPhiHatAtK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)

end FormalResearch.SignUncertainty
