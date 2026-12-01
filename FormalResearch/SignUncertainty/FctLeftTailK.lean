/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingEdgeDeriv
public import FormalResearch.SignUncertainty.FctPhiHatDefs

/-!
# Kind-indexed left-edge tail `fctLeftTailK` (`fct:fhat-left-tail`)

`fctLeftTailK kind K4 ε c L₁ α τ = -(Cauchy_{7/16}(iτ) / N_c) + β_c q₁(iτ)` for the kernel `kind`, with
`fctCauchyK`, `fctNcCK`, `fctBetaCK` of the kind-indexed splitting layer and the kind-free `fctQ1`.
The star case is `fctLeftTail` (`fctLeftTailK_star`, by `rfl`).

Class: definitions only.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The left-edge tail `Φ̂_c(iτ) - Φ_c(iτ)/N_c` for the kernel `kind` (star: `fctLeftTail`). -/
noncomputable def fctLeftTailK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) (τ : ℝ) : ℂ :=
  -(fctCauchyK kind K4 ε c L1 α (7 / 16) ((τ : ℂ) * Complex.I) / fctNcCK kind K4 ε c L1 α) +
    fctBetaCK kind K4 ε c L1 α * fctQ1 ((τ : ℂ) * Complex.I)

lemma fctLeftTailK_star (K4 ε c L1 α τ : ℝ) :
    fctLeftTailK StripKernelChoice.star K4 ε c L1 α τ = fctLeftTail K4 ε c L1 α τ := rfl

end FormalResearch.SignUncertainty
