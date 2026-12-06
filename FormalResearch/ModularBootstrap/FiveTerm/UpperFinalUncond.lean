module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFinalAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfE4b
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimitiveBounds
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Complete
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8vi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo

/-!
# FIVE-U final assembly, step 3: `UpperAssemblyConclusion` modulo `E4cAll`

`upperAssemblyConclusion (h4cA : E4cAll) : UpperAssemblyConclusion` is `upperAssemblyGoalA5` with every E-contract
instantiated by its proof: `E0` (`UpperE0.e0`), `E0ii'` (`UpperE0.e0ii'`), `E1` (`UpperE1.e1`), `E3` (`e3_final`), `E4` (`e4_final`),
`E4b` (`e4b`), `E4bLobe` (`e4bLobe`), `E4c` (`e4c`), `E5` (`e5_of_e6`), `E6` (`UpperE6.e6`), `E7` (`UpperE7.e7`), `E8`
(`UpperE8.e8`), `E8vi` (`UpperE8.e8vi`), `E9` (`UpperE9.e9`), `E10` (`UpperE10.e10`), `ETauReg` (`etauReg_of_E1 e1`), `ECsubReg`
(`ecsubReg`).  The only hypothesis of this step is `E4cAll`, which is proved as `UpperE4cAll.e4cAll`; the unconditional
upper bound is `five_term_upper_vir_uncond` (`UpperFiveTermVir`).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperFinalUncond

open UpperDesign

/-- **The sharp-upper-bound inputs, modulo `E4cAll` only.** -/
theorem upperAssemblyConclusion (h4cA : E4cAll) : UpperAssemblyConclusion :=
  UpperFinalAssembly.upperAssemblyGoalA5 UpperE0.e0 UpperE0.e0ii' UpperE1.e1 e3_final e4_final e4b e4bLobe e4c h4cA
    (e5_of_e6 UpperE1.e1 UpperE2.e2 UpperE6.e6) UpperE6.e6 UpperE7.e7 UpperE8.e8 UpperE8.e8vi UpperE9.e9
    UpperE10.e10 (etauReg_of_E1 UpperE1.e1) ecsubReg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFinalUncond.upperAssemblyConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAssemblyConclusion

end FormalResearch.ModularBootstrap.FiveTerm.UpperFinalUncond
