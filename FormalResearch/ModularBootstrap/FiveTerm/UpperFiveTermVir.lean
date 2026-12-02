module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFinalUncond
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs

/-! # FIVE-U: the Virasoro five-term upper bound

The spinless Virasoro gap satisfies the five-term upper bound
`Δ_best(c) ≤ c/λ_V + A c^{1/3} + c₀* + c₁ c^{-1/3} + d₂* c^{-2/3} + C c^{-1} log c` for all large `c`
(Paper II, the upper half of the five-term expansion; `UpperMainInputs.spinless_upper_of_inputs` is the consumer).

The record `UpperMainInputs` is built by `UpperFinalUncond.upperAssemblyConclusion` from the proved estimate contracts
E0–E10 and the assembly packages A1–A5 at one common parameter choice `P`.  The only remaining input is the contract `E4cAll`
(`UpperEstimatesA5`: the variable-`τ` primitive `P = Pprim` on all of `ℝ`).

Class: proved modulo `E4cAll`. -/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.Crossing UpperDesign

/-- **FIVE-U, Virasoro five-term upper bound, modulo `E4cAll`.** -/
theorem five_term_upper_vir (h4cA : E4cAll) :
    ∃ Cp c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → virasoroProblem.Delta_best c ≤
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0Star + c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Star * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  obtain ⟨_, I, -⟩ := UpperFinalUncond.upperAssemblyConclusion h4cA
  exact spinless_upper_of_inputs I

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir.five_term_upper_vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_term_upper_vir

end FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir
