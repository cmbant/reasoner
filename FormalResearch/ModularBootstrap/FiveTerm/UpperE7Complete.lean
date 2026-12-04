module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContProof
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7MainOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartNodeLoc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartAssembly

/-!
# The E7 expansion and Region I positivity

The finite continuum comparison supplies the last open input in the
reference-vacuum chain from the shifted Langer chart to Region I.
`e7Of D` is the datum form (`FIVE-W` U9): for every `D : UpperDatum`, `TauChartKernelOf D` and `TauChartContOf D` are proved
(`tauChartKernel_regOf`, `tauChartCont_regOf`), hence `TauCoreChartOf D` and `E7Of D` (`e7Of_of_tauCoreChartOf`).  The Virasoro `e7` is
its instance at `virasoroUpperDatum` (`e7_of_virasoro`).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- **Lemma C13 (1) over a datum (`cts:shifted-langer`, `ctu:tip-kernel`).** The reference-vacuum expansion on the shifted Langer window,
`E7Of D`, holds for every `D : UpperDatum`: the tip-kernel chart `TauCoreChartOf D` follows from `TauChartKernelOf D` (Euler-Maclaurin for the
smooth chart kernel) and `TauChartContOf D` (the continuum comparison). -/
theorem e7Of (D : UpperDatum) : E7Of D :=
  e7Of_of_tauCoreChartOf D (tauCoreChart_of_kernel_contOf D (tauChartKernel_regOf D) (tauChartCont_regOf D))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Of

/-- **Lemma C13 (1), `cts:shifted-langer`.** The reference-vacuum expansion
on the shifted Langer window, in the exact `E7` contract from `UpperEstimates.lean`. -/
theorem e7 : E7 := e7_of_virasoro (e7Of virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7

/-- **Lemma C13 (3), `cts:shifted-langer`.** The Region I positivity
conclusion for the reference comb, in the `UpperA4.A4Concl` shell. -/
theorem a4 : UpperA4.A4Concl := UpperA4MidFinal.a4_of_e7 e7

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.a4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
