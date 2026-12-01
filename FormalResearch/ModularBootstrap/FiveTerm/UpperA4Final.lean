module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final

/-!
# FIVE-U package A4: the Region I conclusion modulo `E7` alone

`a4_of_e7` discharges the `E4` hypothesis of `UpperA4MidFinal.a4_regionI'` by the proved packages
`E0` (`UpperE0.e0`), `E0ii'` (`UpperE0.e0ii'`), `E1` (`UpperE1.e1`), `E2` (`UpperE2.e2`) and `e4`.
Class: proved modulo `E7`.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal

open UpperDesign

/-- **A4 (Region I) modulo `E7`.** -/
theorem a4_of_e7 (h7 : E7) : UpperA4.A4Concl :=
  a4_regionI' (e4 UpperE0.e0 UpperE1.e1 UpperE2.e2 UpperE0.e0ii') h7

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal.a4_of_e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_of_e7

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal
