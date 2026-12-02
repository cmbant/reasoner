/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctRayAmp
public import FormalResearch.SignUncertainty.FctSplittingPsiFarBase
public import FormalResearch.SignUncertainty.FctSplittingPsiNear
public import FormalResearch.SignUncertainty.FctSplittingLeftC2
public import FormalResearch.SignUncertainty.CtOuterU2
public import FormalResearch.SignUncertainty.UctSeedEdgeZT
public import FormalResearch.SignUncertainty.UctSeedEdgeE
public import FormalResearch.SignUncertainty.FctCuspEdgeIbp
public import FormalResearch.SignUncertainty.FctEJCE

/-!
# Imaginary-axis facts for the left-edge bound (`fct:splitting` (2))

Helpers of the uniform left-edge bound `fctPhiC_left_edge_bound` (proved in `FctLeftEdgeBound`):
the purely imaginary `Φ_Mel`/`K₀` bounds, the imaginary-axis derivative and near bounds of the star factor
`ctHG ε` (`ctHG_imag_far_deriv_le`, `ctHG_imag_near_bounds`), the edge estimates, and the kind-indexed
imaginary-axis facts `ctHGk_imag_far_deriv_leK`, `ctHGk_imag_near_boundsK` of `ctHGk kind ε`.

For `H_CE` (`ε = -1` only) the factor is `ctHGk .ce (-1) (τ i) = ctHG (-1) (τ i) · ρ(τ)` with `ρ = rhoCE`
(`ctHGk_ce_imag_eq`, from `ctZK_ce_imag`); the derivative and near bounds then follow by the product rule,
using `1/2 ≤ ρ ≤ 1` and the global bound on `ρ'` (`rhoCE_iteratedDeriv_bdd`). No derivative fields are added to
`KernelBandFacts`.

Class: proved, no hypotheses (the star inputs are the proved star lemmas of this file).
-/

