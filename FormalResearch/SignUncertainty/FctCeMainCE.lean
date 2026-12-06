module

public import FormalResearch.SignUncertainty.FctCeNeghMac
public import FormalResearch.SignUncertainty.FctCeOriginAssemble
public import FormalResearch.SignUncertainty.FctCeAssemblySplit
public import FormalResearch.SignUncertainty.FctCePreEdge

/-!
# `main_ce` from `ĥ_c ≥ 0`

With the band cover of `−h_c` (`fct_ce_negh_mac_pos`, which closes `ceNegh_pos_of_mac`) and the origin matching
(`ceOriginPart`), the Cohn–Elkies input `CtUpperCEInputs` of `thm:ct-upper` reduces to the single statement
`CeHhatPos χ` (`ĥ_c ≥ 0` on `[0, ∞)`: the `ĥ_c` bands of Proposition FCT.8 `fct:ce-band` and the pre-edge positivity of
Proposition FCT.9 `fct:ce-preedge`), which is `ceHhatPos_proved`; `ctUpperCEInputs` is unconditional.
-/

@[expose] public section

open FormalResearch.SignUncertainty.FctSym FormalResearch.CohnElkies FormalResearch.Special
open scoped Real

namespace FormalResearch.SignUncertainty

/-- **`main_ce` from `ĥ_c ≥ 0`** (`thm:ct-upper`, Cohn–Elkies input): for any cutoff `χ`, `CeHhatPos χ` implies
`CtUpperCEInputs`. The `−h_c` bands (`fct_ce_negh_mac_pos` with the window, middle and far bands) and the origin
matching (`ceOriginPart`) are proved; `CeHhatPos χ` is the only hypothesis. -/
theorem ctUpperCEInputs_of_hhatPos {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hP : CeHhatPos χ) : CtUpperCEInputs :=
  ctUpperCEInputs_of_parts hχ (fct_ce_negh_mac_pos hχ) (ceOriginPart hχ) hP

/-- info: 'FormalResearch.SignUncertainty.ctUpperCEInputs_of_hhatPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctUpperCEInputs_of_hhatPos

/-- **`main_ce`, unconditional** (`thm:ct-upper`, Cohn–Elkies input): `CtUpperCEInputs` holds, from
`ctUpperCEInputs_of_hhatPos` at the cutoff `fctChi` and `ceHhatPos_proved` (`ĥ_c ≥ 0`: Propositions FCT.8 and FCT.9). -/
theorem ctUpperCEInputs : CtUpperCEInputs :=
  ctUpperCEInputs_of_hhatPos fctChi_isCutoff (ceHhatPos_proved fctChi_isCutoff)

/-- info: 'FormalResearch.SignUncertainty.ctUpperCEInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctUpperCEInputs

/-- **`thm:ct-upper`** (i)-(ii) (`general_theorems.tex`; = `thm:intro-radii`, `thm:ct-lower`, `gt:7.9`, `cor:fourier-radii`,
`gt:7.12`, `thm:ce-radius`, parts (i), (ii)), **unconditional**: `ct_upper_of_inputs` with the proved Cohn–Elkies input
`ctUpperCEInputs`. See `ct_upper_of_inputs` (`CtUpper`) for the statement in words. -/
theorem ct_upper :
    (∀ d : ℕ, 1 ≤ d → optimalSchwartzCERadius d = optimalL1CERadius d) ∧
    (∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 < C ∧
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
      (ctDelta5 1 ((d : ℝ) / 2) - C * (d : ℝ)⁻¹ ≤ aSignPos d ^ 2 / 2 ∧
        aSignPos d ^ 2 / 2 ≤ ctDelta5 1 ((d : ℝ) / 2) + C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (ctDelta5 (-1) ((d : ℝ) / 2) - C * (d : ℝ)⁻¹ ≤ aSignNeg d ^ 2 / 2 ∧
        aSignNeg d ^ 2 / 2 ≤ ctDelta5 (-1) ((d : ℝ) / 2) + C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (ctDelta5 (-1) ((d : ℝ) / 2) - C * (d : ℝ)⁻¹ ≤ optimalL1CERadius d ^ 2 / 2 ∧
        optimalL1CERadius d ^ 2 / 2 ≤ ctDelta5 (-1) ((d : ℝ) / 2) + C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ optimalL1CERadius d ^ 2 - aSignNeg d ^ 2 ∧
        optimalL1CERadius d ^ 2 - aSignNeg d ^ 2 ≤ C * (d : ℝ) ^ (-(3 / 4 : ℝ))) ∧
      (0 ≤ optimalL1CERadius d - aSignNeg d ∧
        optimalL1CERadius d - aSignNeg d ≤ C * (d : ℝ) ^ (-(5 / 4 : ℝ))))) :=
  ct_upper_of_inputs ctUpperCEInputs

/-- info: 'FormalResearch.SignUncertainty.ct_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ct_upper

end FormalResearch.SignUncertainty
