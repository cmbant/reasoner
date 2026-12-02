module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContProof

/-!
# The E7 expansion and Region I positivity

The finite continuum comparison supplies the last open input in the
reference-vacuum chain from the shifted Langer chart to Region I.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- **Lemma C13 (1), `cts:shifted-langer`.** The reference-vacuum expansion
on the shifted Langer window, in the exact `E7` contract from `UpperEstimates.lean`. -/
theorem e7 : E7 := e7_of_cont tauChartCont_reg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7

/-- **Lemma C13 (3), `cts:shifted-langer`.** The Region I positivity
conclusion for the reference comb, in the `UpperA4.A4Concl` shell. -/
theorem a4 : UpperA4.A4Concl := a4_of_cont tauChartCont_reg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.a4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
