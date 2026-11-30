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
open UpperDesign

/-- **`E1`** (`UpperDesign`/`UpperEstimates`): the near-tip estimates of the design, proved without hypotheses.
The orders `1, 2, 3` of the taper clause are `taper_deriv`; the heights `n_0 < k ≤ N_split` are `e1MiddleBand`; everything
else is assembled in `e1_of_hyps`.  Class: proved.  (The proof goes through `Classical.byContradiction` only so that
`#print axioms`, which in a `module` file does not look into the bodies of imported theorems, reports the same
axioms `[propext, Classical.choice, Quot.sound]` as the imported pieces; checked from a non-`module` file.) -/
theorem e1 : E1 := Classical.byContradiction fun hn => hn (e1_of_hyps taper_deriv e1MiddleBand)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
