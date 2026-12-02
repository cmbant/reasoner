/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctEdgeIbp

/-!
# The amplitude symbol class of `fct:edge-ibp` (2)

`EdgeAmpSymbol n A amp`: `amp` is `C^n` on `τ > 0` and `‖∂^k amp τ‖ ≤ A · edgeW(τ)^{-k} · τ^{-1/2} · (1 + τ)^{-2}` for `k ≤ n`
(`edgeW τ = min(|τ|, 1)`): the amplitude hypothesis of the shoulder estimate on the half line, the conclusion of `warpEdgeAmp_symbol`
for `concreteEdgeAmp`.  The macroscopic-band machinery takes the amplitude as an argument with this hypothesis.
Class: definition.
-/

@[expose] public section

open Set
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctEdgeIbp

/-- **Amplitude symbol hypothesis** (`fct:edge-ibp` (2)): `C^n` on `τ > 0` and `‖∂^k amp τ‖ ≤ A edgeW(τ)^{-k} τ^{-1/2} (1+τ)^{-2}`, `k ≤ n`. -/
def EdgeAmpSymbol (n : ℕ) (A : ℝ) (amp : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ n amp (Ioi 0) ∧ ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
    ‖iteratedDeriv k amp τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)

end FormalResearch.SignUncertainty
