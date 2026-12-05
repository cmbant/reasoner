module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAssemblyGW
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedAssembly

/-!
# The two-sided general-weight `ctu:main` (`constant_term_universality.tex`, `ctu:main`, `ctu:five`)

For every `prob : FixedWeightProblem` (the paper's `(H_w)`, integer weight `w ≥ 1` and null shifts `μ_ℓ > 0`), with
`g₁ = g1OutWA`, `g₃ = g3OutWA` the odd jets of `jetAmplitude_nullAmp prob` (`ctu:g13`), `c₀* = α_tip g₁ = c0StarOf g₁`,
`γ₀ = (3π/32)(g₃ - (7/15) g₁) = gamma0Of g₁ g₃` and `d₂* = d2StarOf g₁ g₃` (`ctu:consts`):
there are `C₋, C₊ > 0` and `c₀` such that for all `c ≥ c₀`

  `-C₋ c^{-1} ≤ Δ_best(c) - c/Λ_V - A_opt c^{1/3} - c₀* - c₁^Langer c^{-1/3} - d₂* c^{-2/3} ≤ C₊ c^{-1} log c`.

The lower side is `LowerCombinedAssembly.generalWeight_ctu_five_lower` (unconditional, error `-C c^{-1}`, no logarithm, as in
the paper's `ctu:main` Step 4); the upper side is `UpperAssemblyGW.five_term_upper_gw_of_vacuum` (error `C c^{-1} log c`).
The upper side takes the A5 vacuum estimate `hV` (`cts:upper-vac`, the general-weight `C14VacuumOf`) as a hypothesis; it is proved
by `UpperA5WindowGW.gw_c14_vacuum`, and `UpperGWUncond.ctu_main_gw_uncond` is the unconditional theorem.
The two sides' constants agree by `rfl` (`Mixtures.c0StarOf = FiveTerm.c0StarOf g₁`, `gamma0WA = gamma0Of g₁ g₃`,
`d2Of (c0StarOf g₁) (gamma0Of g₁ g₃) = d2StarOf g₁ g₃`).

Class: proved given `hV` (the A5 vacuum expansion, `cts:upper-vac`; discharged in `UpperGWUncond`); every other input is unconditional.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuMainGW

/-- **`ctu:main` (`ctu:five`), general weight, two-sided, from the A5 vacuum estimate** (`hV`).
For every `prob : FixedWeightProblem` there are positive constants `C₋, C₊` and a threshold `c₀` such that for all `c ≥ c₀`,
`-C₋ c^{-1} ≤ Δ_best(c) - (c/Λ_V + A_opt c^{1/3} + c₀* + c₁^Langer c^{-1/3} + d₂* c^{-2/3}) ≤ C₊ c^{-1} log c`, with
`g₁ = g1OutWA`, `g₃ = g3OutWA` of `jetAmplitude_nullAmp prob`, `c₀* = c0StarOf g₁`, `d₂* = d2StarOf g₁ g₃`. The lower bound
is unconditional (`generalWeight_ctu_five_lower`); the upper bound is `five_term_upper_gw_of_vacuum`, given `hV`. -/
theorem ctu_main_gw_of_vacuum (prob : FixedWeightProblem)
    (hV : UniformEstBuf fun _ _ CV P c d =>
      UpperA5Assemble.C14VacuumOf (OuterStrip.gwUpperDatum prob) CV P c d) :
    let g1 := Mixtures.g1OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    let g3 := Mixtures.g3OutWA prob.w prob.hw (Mixtures.jetAmplitude_nullAmp prob)
    ∃ Cm Cp c₀ : ℝ, 0 < Cm ∧ 0 < Cp ∧ ∀ c : ℝ, c₀ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤
          prob.Delta_best c ∧
      prob.Delta_best c ≤
        c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 + c1Langer * c ^ (-(1 / 3) : ℝ) +
            FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) + Cp * c ^ (-1 : ℝ) * Real.log c := by
  intro g1 g3
  obtain ⟨Cp, c₀, hU⟩ := UpperAssemblyGW.five_term_upper_gw_of_vacuum prob hV
  obtain ⟨Cm, c₁, hL⟩ := FiveTerm.generalWeight_ctu_five_lower prob
  refine ⟨max Cm 1, max Cp 1, max (max c₀ c₁) 1, by positivity, by positivity, fun c hc => ?_⟩
  have hcU : c₀ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcL : c₁ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 ≤ c := by linarith only [hc1]
  have hinv : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0 _
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
  -- the two one-sided bounds, restated in the paper-named constants (`rfl` identifications)
  have hL' : c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 +
        c1Langer * c ^ (-(1 / 3) : ℝ) + FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) -
          Cm * c ^ (-1 : ℝ) ≤ prob.Delta_best c :=
    hL c hcL
  have hU' : prob.Delta_best c ≤
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + FiveTerm.c0StarOf g1 +
        c1Langer * c ^ (-(1 / 3) : ℝ) + FiveTerm.d2StarOf g1 g3 * c ^ (-(2 / 3) : ℝ) +
          Cp * c ^ (-1 : ℝ) * Real.log c :=
    hU c hcU
  have hmL : Cm * c ^ (-1 : ℝ) ≤ max Cm 1 * c ^ (-1 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left Cm 1) hinv
  have hmU : Cp * c ^ (-1 : ℝ) * Real.log c ≤ max Cp 1 * c ^ (-1 : ℝ) * Real.log c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cp 1) hinv) hlog
  exact ⟨by linarith only [hL', hmL], by linarith only [hU', hmU]⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuMainGW.ctu_main_gw_of_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_main_gw_of_vacuum

end FormalResearch.ModularBootstrap.FiveTerm.CtuMainGW
