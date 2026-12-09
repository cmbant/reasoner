module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.ThmAiLoc
public import FormalResearch.JacobiEigenvectors.Assembly.M2Eigenvalues

/-!
# Paper J, Milestone M2: `thm:A` (i) with the localisation clause

`ThmAiFull` (`TheoremA/ThmAiLoc.lean`) is `ThmAi` plus "every eigenvalue lies in `[X_s^- - delta, X_s^+ + delta]` for `h <= h_M`", with the `delta` of the extensions.  It follows from `ThmAi`
(`thmAiFull_of_thmAi`), so the `ThmAi` headline of `M2Eigenvalues.lean` has its `ThmAiFull` form here.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open FormalResearch.JacobiEigenvectors.Setting

variable {Par : Type*} [TopologicalSpace Par]

/-- **Milestone M2 headline with the localisation clause: `thm:A` (i) at `M = 1`** (`ThmAiFull G K 1`), from `[RegularSpace Par]`, `BulkActionBddM1 G K` and `SoftPhaseRegM1 G K`. -/
theorem thmAiFull_m2_one [RegularSpace Par] {G : SymbolFamily Par} {K : Set Par}
    (hBulk : BulkActionBddM1 G K) (hSoft : SoftPhaseRegM1 G K) : ThmAiFull G K 1 :=
  thmAiFull_of_thmAi (thmAi_m2_one hBulk hSoft)

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.thmAiFull_m2_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.thmAiFull_m2_one

end FormalResearch.JacobiEigenvectors.TheoremA

end
