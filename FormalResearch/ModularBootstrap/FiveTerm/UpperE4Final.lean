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

/-- **`E4`, unconditional** (`constant_term_slit_strip.tex` Lemma C11 (2), `cts:regI-vdC`): `e4` with `E0`, `E1`, `E2`,
`E0ii'` discharged by `UpperE0.e0`, `UpperE1.e1`, `UpperE2.e2`, `UpperE0.e0ii'`. Class: proved. -/
theorem e4_final : E4 := e4 UpperE0.e0 UpperE1.e1 UpperE2.e2 UpperE0.e0ii'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_final

end FormalResearch.ModularBootstrap.FiveTerm
