module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3

/-!
# FIVE-U packages E3 and E4, unconditional

`e3_final : E3` and `e4_final : E4`: the packages E3 (`cts:SDV-upper`) and E4 (`cts:regI-vdC`) of Lemma C11 (2) with all
their inputs (`E0`, `E0ii'`, `E1`, `E2`) discharged.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

/-- **`E3`, unconditional** (`constant_term_slit_strip.tex` Lemma C11 (2), `cts:SDV-upper`): `UpperE3.e3` with `E1`, `E2`
discharged by `UpperE1.e1`, `UpperE2.e2`. Class: proved. -/
theorem e3_final : E3 := UpperE3.e3 UpperE1.e1 UpperE2.e2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e3_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e3_final

/-- **General-weight `E4`, unconditional** (`constant_term_universality.tex`, `ctu:upper-transfer`;
`constant_term_slit_strip.tex`, Lemma C11 (2), `cts:regI-vdC`): `e4Of_of_inputs D` with `E0Of`, `E1Of`, `E2Of`,
`E0ii'Of` discharged by `UpperE0.e0Of`, `UpperE1.e1Of`, `UpperE2.e2Of`, `UpperE0.e0ii'Of`. Class: proved. -/
theorem e4Of (D : OuterStrip.UpperDatum) : E4Of D :=
  e4Of_of_inputs D (UpperE0.e0Of D.toOuterTipDatum) (UpperE1.e1Of D) (UpperE2.e2Of D)
    (UpperE0.e0ii'Of D.toOuterTipDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4Of

/-- **`E4`, unconditional** (`constant_term_slit_strip.tex` Lemma C11 (2), `cts:regI-vdC`): re-derived as an instance
of `e4Of virasoroUpperDatum` via `e4_of_virasoro`. Class: proved. -/
theorem e4_final : E4 := e4_of_virasoro (e4Of OuterStrip.virasoroUpperDatum)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_final

end FormalResearch.ModularBootstrap.FiveTerm
