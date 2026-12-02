module

public import FormalResearch.SignUncertainty.FctCeMainCE
public import FormalResearch.SignUncertainty.Headlines

/-!
# Headline `thm:intro-radii`: the five-term radii of Paper I

Source: `CFT/sign_uncertainty/paper/general_theorems.tex`, `thm:ct-upper` (aliases `thm:intro-radii`, `thm:ct-lower`,
`gt:7.9`, `cor:fourier-radii`, `gt:7.12`, `thm:ce-radius`), parts (i)-(iii).

* Parts (i)-(ii), the two-sided five-term bounds for `T_c^{±1}`, `T_c^{CE}` at real `c` and for the integer-`d` radii,
  are the theorem `ct_upper` (`FctCeMainCE.lean`), unconditional: `ct_lower` (log-free lower remainder `C c^{-1}`) and the
  upper bounds `fct_main_hankel_of_positive` / `ctUpperCEInputs` are proved.
* Part (iii), the `O(1)` Airy-order law in every integer dimension `d ≥ 2` and the volume of the Cohn-Elkies ball, is the
  theorem `thm_intro_radii` (`Headlines.lean`), unconditional.

`thm_intro_radii_five_term` is the conjunction of the two, with the statements written out as in the paper. It does not
repeat the second clause of part (iii) (`A_sign(d)/√d`, `r_CE(d)/√d` at order `d^{-2/3}`), which is not restated in
`thm_intro_radii`. The density formulas of the introduction (`gt:7.12a`, `eq:ce-density-exact`) are in `CeDensity.lean`.

Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctSym FormalResearch.CohnElkies FormalResearch.Special
open scoped Real

/-- **`thm:intro-radii`** (`thm:ct-upper`, parts (i)-(iii); `general_theorems.tex`), unconditional.

(i) For `ε = ±1` and real `c ≥ c₀`: `Δ₅^ε(c) - C c^{-1} ≤ T_c^ε ≤ Δ₅^ε(c) + C c^{-3/4}`; the same two-sided bound for the
Cohn-Elkies threshold `T_c^{CE}` (`ε = -1`), `0 ≤ T_c^{CE} - T_c^- ≤ C c^{-3/4}`, and
`|T_c^{+1} - T_c^{-1} - (-1/π + π A c^{-2/3})| ≤ C c^{-3/4}`.
(ii) For integer `d ≥ 2c₀` with `c = d/2`: the same bounds for `A_sign^ε(d)²/2` and `r_CE(d)²/2`, the Schwartz and `L¹`
Cohn-Elkies radii agree, and `0 ≤ r_CE(d)² - A_sign^-(d)² ≤ C d^{-3/4}`, `0 ≤ r_CE(d) - A_sign^-(d) ≤ C d^{-5/4}`.
(iii) For every integer `d ≥ 2`: `A_sign^±(d)²/2` and `r_CE(d)²/2` equal `d/(2π²) + A (d/2)^{1/3} + O(1)`, and the Cohn-Elkies
ball volume has the Airy-order expansion of `thm_intro_radii_ce`.

Here `Δ₅^ε(c) = c/π² + A c^{1/3} + c₀^ε + c₁^{Langer} c^{-1/3} + d₂^{*,ε} c^{-2/3}` (`ctDelta5`), `A = |a₁|/β₁`. -/
theorem thm_intro_radii_five_term :
    (
    ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 < C ∧
    (∀ c : ℝ, c₀ ≤ c →
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        ctDelta5 ε c - C * c⁻¹ ≤ hankelT ε c ∧
          hankelT ε c ≤ ctDelta5 ε c + C * c ^ (-(3 / 4 : ℝ))) ∧
      (ctDelta5 (-1) c - C * c⁻¹ ≤ hankelTCE c ∧
        hankelTCE c ≤ ctDelta5 (-1) c + C * c ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ hankelTCE c - hankelT (-1) c ∧ hankelTCE c - hankelT (-1) c ≤ C * c ^ (-(3 / 4 : ℝ))) ∧
      |hankelT 1 c - hankelT (-1) c - (-(1 / π) + π * airyOrderCoeff * c ^ (-(2 / 3 : ℝ)))|
        ≤ C * c ^ (-(3 / 4 : ℝ))) ∧
    (∀ d : ℕ, 2 * c₀ ≤ (d : ℝ) →
      |aSignPos d ^ 2 / 2 - ctDelta5 1 ((d : ℝ) / 2)| ≤ C * (d : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      |aSignNeg d ^ 2 / 2 - ctDelta5 (-1) ((d : ℝ) / 2)| ≤ C * (d : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      |optimalL1CERadius d ^ 2 / 2 - ctDelta5 (-1) ((d : ℝ) / 2)| ≤ C * (d : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      (0 ≤ optimalL1CERadius d ^ 2 - aSignNeg d ^ 2 ∧
        optimalL1CERadius d ^ 2 - aSignNeg d ^ 2 ≤ C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ optimalL1CERadius d - aSignNeg d ∧
        optimalL1CERadius d - aSignNeg d ≤ C * (d : ℝ) ^ (-(5 / 4 : ℝ))) ∧
      optimalSchwartzCERadius d = optimalL1CERadius d)) ∧
    (
    ((∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |aSignPos d ^ 2 / 2 - airyOrderModel d| ≤ C) ∧
      (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |aSignNeg d ^ 2 / 2 - airyOrderModel d| ≤ C)) ∧

      (∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → |optimalL1CERadius d ^ 2 / 2 - airyOrderModel d| ≤ C) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ d : ℕ, 2 ≤ d →
        c₁ * ((π * (d : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.exp 1 / (2 * π)) ^ ((d : ℝ) / 2) *
            Real.exp (π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ))) ≤
          (volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) ∧
        (volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2)) ≤
          c₂ * ((π * (d : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.exp 1 / (2 * π)) ^ ((d : ℝ) / 2) *
            Real.exp (π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ)))) ∧
      (∃ C' : ℝ, ∀ d : ℕ, 2 ≤ d →
        |Real.log ((volume : Measure (Euc d)).real (Metric.ball 0 (optimalL1CERadius d / 2))) -
          (((d : ℝ) / 2) * Real.log (Real.exp 1 / (2 * π)) +
            π ^ 2 * airyOrderCoeff * ((d : ℝ) / 2) ^ (1 / 3 : ℝ) - (1 / 2 : ℝ) * Real.log (d : ℝ))| ≤ C')) :=
  ⟨ct_upper, thm_intro_radii⟩

/-- info: 'FormalResearch.SignUncertainty.thm_intro_radii_five_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.thm_intro_radii_five_term

end FormalResearch.SignUncertainty
