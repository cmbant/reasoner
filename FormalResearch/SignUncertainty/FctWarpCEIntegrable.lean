/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpIntegrand

/-!
# Integrability of the Cohn--Elkies warp integrand (`fct:warp-asymp` (1), CE kernel)

Paper I, `constant_terms_five.tex`, Section 3: the integrand `τ ↦ K₀(iτ, ξ₁) A^{CE}_{-1}(iτ)` of `I_{-1}(L₁, α)` for `H_0 = H_CE`.
This is the kind-instance of `integrableOn_fctWarpIntegrandK` (`FctWarpIntegrand`, generalised over `kind` in place) with the
`.ce` kernel facts `KernelHBounds .ce (-1)` (`FctKernelInterface`, from `FctKernelCEBounds`). The star statement is the wrapper
`integrableOn_fctWarpIntegrand`.

Class: proved, unconditional, under the compensator hypothesis `hτ₁` for the CE data (`(fct_comp_D_part1 .ce).choose`, `fct_comp_D_part1`
is proved for every kernel).
-/
@[expose] public section

open Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The Cohn--Elkies warp integrand is integrable on `(0, ∞)` (kind-instance of `integrableOn_fctWarpIntegrandK`). -/
theorem integrableOn_fctWarpIntegrand_ce {K4 c : ℝ} (hK4 : 1 ≤ K4) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose) (L1 α : ℝ) :
    IntegrableOn (fctWarpIntegrandK StripKernelChoice.ce K4 (-1) c L1 α) (Ioi (0 : ℝ)) :=
  integrableOn_fctWarpIntegrandK StripKernelChoice.ce hK4 (Or.inr rfl) hc1 hτ₁ L1 α

/-- info: 'FormalResearch.SignUncertainty.integrableOn_fctWarpIntegrand_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_fctWarpIntegrand_ce

end FormalResearch.SignUncertainty
