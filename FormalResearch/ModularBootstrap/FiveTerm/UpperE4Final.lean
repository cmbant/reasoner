module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Of
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Main
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0ii
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final

/-!
# FIVE-U package E4 from E2 alone

`e4_of_e2 : E2 → E4`: the package E4 (`cts:regI-vdC`, Lemma C11 (2)) with its inputs `e0 : E0`, `e1 : E1`,
`e0ii' : E0ii'` discharged; `e4_final : E4` discharges `E2` by `UpperE2.e2`.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

/-- **`E4` from `E2`** (`constant_term_slit_strip.tex` Lemma C11 (2), `cts:regI-vdC`): `e4` with `E0`, `E1`, `E0ii'`
discharged by `UpperE0.e0`, `UpperE1.e1`, `UpperE0.e0ii'`. Class: proved under the hypothesis `E2`. -/
theorem e4_of_e2 (h2 : E2) : E4 := e4 UpperE0.e0 UpperE1.e1 h2 UpperE0.e0ii'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_of_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_of_e2

/-- **`E4`, unconditional** (`constant_term_slit_strip.tex` Lemma C11 (2), `cts:regI-vdC`). Class: proved. -/
theorem e4_final : E4 := e4_of_e2 UpperE2.e2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4_final

end FormalResearch.ModularBootstrap.FiveTerm
