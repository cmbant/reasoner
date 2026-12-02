module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFinalUncond
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4cAll
public import FormalResearch.ModularBootstrap.FiveTerm.LowerMainVirasoro

/-! # FIVE-U: the Virasoro five-term upper bound

The spinless Virasoro gap satisfies the five-term upper bound
`Δ_best(c) ≤ c/λ_V + A c^{1/3} + c₀* + c₁ c^{-1/3} + d₂* c^{-2/3} + C c^{-1} log c` for all large `c`
(Paper II `modular_bootstrap_gap_proof.tex` `thm:spinless-expansion`, upper inequality; `UpperMainInputs.spinless_upper_of_inputs` is the consumer).
As in `LowerMainVirasoro.spinless_lower_of_inputs`, Lean's `c` is the paper's `c' = c - 1` and `FixedWeightProblem.Delta_best c` is the paper's
`Δ_best(c + 1)`.  `spinless_expansion` combines both halves into the corollary as stated.

The record `UpperMainInputs` is built by `UpperFinalUncond.upperAssemblyConclusion` from the proved estimate contracts
E0–E10 and the assembly packages A1–A5 at one common parameter choice `P`.  `five_term_upper_vir` takes the contract `E4cAll` (`UpperEstimatesA5`: the variable-`τ` primitive `P = Pprim` on all of `ℝ`) as
hypothesis; it is proved in `UpperE4cAll.e4cAll`, so `five_term_upper_vir_uncond` is unconditional.

Class: proved. -/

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

/-- **FIVE-U, Virasoro five-term upper bound** (unconditional). -/
theorem five_term_upper_vir_uncond :
    ∃ Cp c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → virasoroProblem.Delta_best c ≤
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0Star + c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Star * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c :=
  five_term_upper_vir e4cAll

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir.five_term_upper_vir_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_term_upper_vir_uncond

/-- **`thm:spinless-expansion`** (Paper II, Corollary "Spinless Virasoro expansion"), both inequalities, unconditional:
for `c'` large, `-C₋ c'^{-1} ≤ Δ_best − (c'/Λ_V + A_opt c'^{1/3} + c₀* + c₁^Langer c'^{-1/3} + d₂* c'^{-2/3}) ≤ C₊ c'^{-1} log c'`
(Lean's `c` is `c'`, `virasoroProblem.Delta_best c` is the paper's `Δ_best(c' + 1)`). -/
theorem spinless_expansion :
    ∃ Cm Cp c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0Star + c1Langer * c ^ (-(1 / 3) : ℝ) +
          d2Star * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤ virasoroProblem.Delta_best c ∧
      virasoroProblem.Delta_best c ≤
        c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0Star + c1Langer * c ^ (-(1 / 3) : ℝ) +
          d2Star * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  obtain ⟨Cm, c₁, hL⟩ := spinless_lower_of_inputs
  obtain ⟨Cp, c₂, hU⟩ := five_term_upper_vir_uncond
  exact ⟨Cm, Cp, max c₁ c₂, fun c hc => ⟨hL c (le_trans (le_max_left _ _) hc), hU c (le_trans (le_max_right _ _) hc)⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir.spinless_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinless_expansion

end FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir
