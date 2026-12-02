module

public import FormalResearch.SignUncertainty.FctCeNeghMac
public import FormalResearch.SignUncertainty.FctCeOriginAssemble
public import FormalResearch.SignUncertainty.FctCeAssemblySplit
public import FormalResearch.SignUncertainty.FctCePreEdge

/-!
# `main_ce` from `ĥ_c ≥ 0`

With the band cover of `−h_c` (`fct_ce_negh_mac_pos`, which closes `ceNegh_pos_of_mac`) and the origin matching
(`ceOriginPart`) proved, the Cohn–Elkies input `CtUpperCEInputs` of `thm:ct-upper` reduces to the single open statement
`CeHhatPos χ` (`ĥ_c ≥ 0` on `[0, ∞)`: the `ĥ_c` bands of Proposition FCT.8 `fct:ce-band` and the pre-edge positivity of
Proposition FCT.9 `fct:ce-preedge`).
-/

@[expose] public section

open FormalResearch.SignUncertainty.FctSym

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

end FormalResearch.SignUncertainty
