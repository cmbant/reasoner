module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauRegOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW

/-!
# `ETauRegOf` at general weight (FIVE-W, package U9-B0; `cts:regI-vdC`, C14 (d))

`gw_etauReg prob : ETauRegOf (gwUpperDatum prob)` for every fixed-weight problem, from `gw_e1` through `etauRegOf_of_E1Of`
(the regularisation scale `σ_δ(a(x))` is `(w, Q)`-free geometry; only the split point reads the datum).  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm

open OuterStrip Crossing

/-- **`ETauReg` at general weight**: for every `prob : FixedWeightProblem`, `ETauRegOf (gwUpperDatum prob)`
(`cts:regI-vdC`, C14 (d)).  Class: proved (from `gw_e1`). -/
theorem gw_etauReg (prob : FixedWeightProblem) : ETauRegOf (gwUpperDatum prob) :=
  etauRegOf_of_E1Of _ (gw_e1 prob)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_etauReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_etauReg

end FormalResearch.ModularBootstrap.FiveTerm
