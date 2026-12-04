module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp

/-!
# `ECsubRegOf D`: `C²` regularity of `D.CsubUp` near `ξ_*` (`cts:regI-vdC`, `ctu:Csub`)

Generalises `ECsubReg` (`UpperEstimatesA5.lean`) and `ecsubReg` (`UpperCsubHolo.lean`) to any
`D : OuterStrip.UpperDatum`, using `UpperE4Amp.ampB0Of_smooth D` and the U7 `UpperDatum` fields
`B0ev`, `hB0ev_eq`, and `hCsubUp_eq` via `ecsubRegFn_of_smooth`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open OuterStrip UpperDesign

/-- **`ECsubRegOf D`**: `C²` regularity of `D.CsubUp` on `[ξ_* - r₀, ξ_* + r₀]` with bounded
derivatives (`cts:regI-vdC`, `ctu:Csub`). -/
def ECsubRegOf (D : OuterStrip.UpperDatum) : Prop := ECsubRegFn D.CsubUp

/-- **`ECsubRegOf D`, unconditionally** (`cts:regI-vdC`, `ctu:Csub`): `D.CsubUp` is `C²` on
`[ξ_* - r₀, ξ_* + r₀]` with bounded zeroth, first, and second derivatives. Class: proved. -/
theorem ecsubRegOf (D : OuterStrip.UpperDatum) : ECsubRegOf D :=
  ecsubRegFn_of_smooth (ampB0Of_smooth D) D.hB0ev_eq D.hCsubUp_eq

/-- Virasoro specialisation of `ECsubRegOf`: `ECsubRegOf virasoroUpperDatum → ECsubReg`. -/
theorem ecsubReg_of_virasoro (h : ECsubRegOf virasoroUpperDatum) : ECsubReg := h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ecsubRegOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ecsubRegOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ecsubReg_of_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ecsubReg_of_virasoro

end FormalResearch.ModularBootstrap.FiveTerm
