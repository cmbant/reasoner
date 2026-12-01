module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl4
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl6
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7

/-!
# FIVE-U package E8, part 101: the final assembly `E8`

`e8`: `e8_of_clauses` applied to the seven proved clause estimates `e8cl1 … e8cl7` (clause (iii) as `e8cl5P`, the
conjunction of `e8cl5` and the positivity `e8cl5pos` of the heights).  No clause theorem takes a hypothesis.

Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- **`E8`: the tapered Airy product** (Lemma C13 (2) of CFT Paper II), from its seven clauses. -/
theorem e8 : E8 := e8_of_clauses e8cl1 e8cl2 e8cl3 e8cl4 e8cl5P e8cl6 e8cl7

/-- **`E8`, unconditionally.** -/
theorem e8_final : E8 := e8

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8_final

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
