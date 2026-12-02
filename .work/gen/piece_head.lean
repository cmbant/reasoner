/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctLeftEdgeAxis
public import FormalResearch.SignUncertainty.FctKernelBandStar
public import FormalResearch.SignUncertainty.FctSplittingConj
public import FormalResearch.SignUncertainty.FctSplittingCont
public import FormalResearch.SignUncertainty.FctWarpPairKDefs

/-!
# Uniform left-edge bound `|Φ_c(iτ)| ≤ C(K₄)` (`fct:splitting` (2)), for every kernel

Proves `fctPhiC_left_edge_boundK kind` (the kind-indexed form) and its star case `fctPhiC_left_edge_bound`:
uniformly for `c ≥ c₀`, admitted signs `ε` (`kindEps kind`), and `τ ∈ ℝ`,
`‖fctPhiCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (iτ)‖ ≤ M` (`M` independent of `c`).

Follows Paper I (`constant_terms_five.tex`, proof of Lemma FCT.6(2), left-boundary bullet):
* On `t = iτ`, `Re Φ_Mel(iτ; ξ₁) = 0` (`re_mellinPhi_imag_eq_zero`), so `‖K₀(iτ, ξ₁)‖ ≍ (1 + τ²)^{-1/4}`.
* For `0 < τ ≤ K₀ c^{-1/3}`: direct integration on `[0, τ]` gives `‖Φ_c(iτ)‖ ≲ c τ³ ≤ K₀³`.
* For `τ ≥ K₀ c^{-1/3}`: `fctWarpI = 0` and one integration by parts on `[τ, ∞)` cancel `c` and yield
  `‖Φ_c(iτ)‖ ≤ C(K₄)` uniformly. The imaginary-axis derivative and near bounds of `ctHGk kind ε` are the
  kind-indexed facts of `FctLeftEdgeAxis` (`.ce`: the product rule with `ρ = rhoCE`).

The helper lemmas (imaginary-axis facts of the star and CE factors, the edge estimates) live in `FctLeftEdgeAxis`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.Asymptotics FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

