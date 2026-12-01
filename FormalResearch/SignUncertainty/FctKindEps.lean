/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCompDTargets

/-!
# The sign set of each kernel

`kindEps kind ε` is the admissible sign set of the zero datum for the strip kernel `kind`: `ε = ±1` for `H_*` (`StripKernelChoice.star`),
`ε = -1` for `H_CE` (`StripKernelChoice.ce`), as in the paper (`fct:s3-warp`: "ε = −1 when H_0 = H_CE").  It is a leaf module, so that the
sign-generic statements below `FctWarpZeroK` can take it without an import cycle.

Class: definitions (no mathematical content).
-/

@[expose] public section

open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The sign convention of each kernel: `ε = ±1` for `H_*`, `ε = -1` for `H_CE` (`fct:s3-warp`). -/
def kindEps : StripKernelChoice → ℝ → Prop
  | .star, ε => ε = 1 ∨ ε = -1
  | .ce, ε => ε = -1

/-- `kindEps` gives the disjunction used by the sign-generic statements. -/
lemma kindEps_disj (kind : StripKernelChoice) {ε : ℝ} (h : kindEps kind ε) : ε = 1 ∨ ε = -1 := by
  cases kind
  · exact h
  · exact Or.inr h

/-- Every kernel has an admissible sign: used to take a witness in sign-generic bounds. -/
lemma kindEps_wit (kind : StripKernelChoice) : ∃ ε : ℝ, kindEps kind ε := by
  cases kind
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨-1, rfl⟩

end FormalResearch.SignUncertainty
