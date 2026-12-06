module

public import FormalResearch.SignUncertainty.CeHbLift

/-!
# `thm:ce-hb-lift` with strict shell signs (Paper I; `ce_radius.tex`, `cor:ce-schwartz-shells` (2))

Thin re-export. The strict-sign classes `IsShellStrictAdmissible`, `ceShellStrictRadiusSet`,
`ceShellStrictRadiusSet_subset`, the statement `CeHbLiftStrict D` (`h < 0` at every prescribed shell) and its proof
`ce_hb_lift_strict_proved` are in `CeHbLift.lean`, where the weak theorem `ce_hb_lift_proved` is derived from them.
This module keeps the import path for existing importers.
-/
