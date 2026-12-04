module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidBand

/-!
# FIVE-U package E1: the final statement (Lemma C11 (1), `cts:design`)

`e1 : E1`, with no hypotheses: `e1_of_hyps` applied to the taper derivative clauses (`taper_deriv`) and the middle-band
heights (`e1MiddleBand`).  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign

/-- **`E1` over any `D : UpperDatum`** (`cts:design`, `ctu:tip-window`): the near-tip estimates of the
design, proved unconditionally from `taper_derivOf D.toOuterTipDatum` and `e1MiddleBandOf D`.
Class: proved. -/
theorem e1Of (D : UpperDatum) : E1Of D :=
  e1_of_hypsOf D (taper_derivOf D.toOuterTipDatum) (e1MiddleBandOf D)

/-- **`E1`** (`UpperDesign`/`UpperEstimates`): the near-tip estimates of the Virasoro design, re-derived
unconditionally from `e1Of virasoroUpperDatum`.  Class: proved. -/
theorem e1 : E1 := e1_of_virasoro (e1Of virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
