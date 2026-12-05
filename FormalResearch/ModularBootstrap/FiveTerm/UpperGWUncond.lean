module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowGW
public import FormalResearch.ModularBootstrap.FiveTerm.CtuMainGW

/-!
# General-weight `ctu:main`: the unconditional upper bound and the two-sided theorem

The A5 vacuum estimate `UpperA5WindowGW.gw_c14_vacuum` (Lemma C14, `cts:upper-vac`) discharges the hypothesis `hV` of
`UpperAssemblyGW.five_term_upper_gw_of_vacuum` and `CtuMainGW.ctu_main_gw_of_vacuum`:

* `five_term_upper_gw_uncond`: the general-weight five-term upper bound (`ctu:main` upper half, `ctu:upper-transfer`);
* `ctu_main_gw_uncond`: the two-sided general-weight `ctu:main` (`ctu:five`).

Both hold for every `prob : FixedWeightProblem` with no further hypothesis.  Class: proved.
-/

@[expose] public section

open scoped Real
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond

/-- **General-weight FIVE-U upper bound, unconditional** (`ctu:main` upper half, `ctu:upper-transfer`; Lemma C14 `cts:upper-vac`):
for every `prob : FixedWeightProblem` and `c` large, `Δ_best(c) ≤ P5(c) + C c^{-1} log c`, with the paper's constants
`c₀^* = Mixtures.c0StarOf` and `γ₀ = GeneralWeight.gamma0WA`. -/
theorem five_term_upper_gw_uncond (prob : FixedWeightProblem) :
    ∃ Cp c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → prob.Delta_best c ≤
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + Mixtures.c0StarOf prob.w prob.hw prob +
        c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Of (Mixtures.c0StarOf prob.w prob.hw prob)
          (GeneralWeight.gamma0WA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)) *
          c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c :=
  UpperAssemblyGW.five_term_upper_gw_of_vacuum prob (UpperA5WindowGW.gw_c14_vacuum prob)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond.five_term_upper_gw_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_term_upper_gw_uncond

/-- **`ctu:main` (`ctu:five`), general weight, two-sided, unconditional** (Lemma C14 `cts:upper-vac` and `ctu:upper-transfer`):
for every `prob : FixedWeightProblem` there are positive constants `C₋, C₊` and a threshold `c₀` such that for all `c ≥ c₀`,
`-C₋ c^{-1} ≤ Δ_best(c) - (c/Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂* c^{-2/3}) ≤ C₊ c^{-1} log c`, with
`g₁ = g1OutWA`, `g₃ = g3OutWA` of `jetAmplitude_nullAmp prob`, `c₀* = c0StarOf g₁`, `d₂* = d2StarOf g₁ g₃`. -/
theorem ctu_main_gw_uncond (prob : FixedWeightProblem) :
    let g1 := Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    let g3 := Mixtures.g3OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    ∃ Cm Cp c₀ : ℝ, 0 < Cm ∧ 0 < Cp ∧ ∀ c : ℝ, c₀ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤
          prob.Delta_best c ∧
      prob.Delta_best c ≤
        c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c :=
  CtuMainGW.ctu_main_gw_of_vacuum prob (UpperA5WindowGW.gw_c14_vacuum prob)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond.ctu_main_gw_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_main_gw_uncond

end FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond
