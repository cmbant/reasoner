module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.ChartCores
public import FormalResearch.JacobiEigenvectors.Assembly.ThmA
public import FormalResearch.JacobiEigenvectors.TheoremB.CorThbFinal

/-!
# Paper J: the headline theorems from the chart cores

`ChartCores` (`Charts/ChartCores.lean`) is the chart data with every derivable field removed (the envelope constants are the fixed `pcCs`); `ChartInputs.ofCore` builds the chart
inputs. The headlines keep their statements (on `ChartInputs`); the `_of_core` forms below state them for the charts of the cores.

* `thmAii_of_core`: `ThmAii` (thm:A (ii)) for `ChartInputs.ofCore D`. No premise beyond the statement's own (`D` carries the core
  data and the standing assumptions `SoftEdgeCore.FamilyInputs` of the soft families).
* `thmB_of_core`, `corFermions_of_core`: `ThmB` (thm:B) and `CorFermions` (cor:fermions) for `ChartInputs.ofCore D`, given
  `TrackBInputs (ChartInputs.ofCore D)` and `EigGapBound F K` (no order-`(m+1)` core `D1` or `ChartPairCores` needed).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA FormalResearch.JacobiEigenvectors.TheoremB

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily Par} {K : Set Par} {Kidx : ℕ} {t0 : ℝ} {m q : ℕ}

/-- **thm:A (ii) from the chart cores**: `ThmAii` for the charts `ChartInputs.ofCore D`. -/
theorem thmAii_of_core (D : ChartCores F K Kidx t0 m (2 * Kidx)) :
    ThmAii F K m Kidx t0 pcU pcV pcCs.1 pcCs.2 (ChartInputs.ofCore D) :=
  thmAii_proved (ChartInputs.ofCore D)

/-- **thm:B from the chart cores**: `ThmB` for `ChartInputs.ofCore D`, given `TrackBInputs` and `EigGapBound`. -/
theorem thmB_of_core (D : ChartCores F K Kidx t0 m q)
    (hTB : TrackBInputs (ChartInputs.ofCore D)) (hgap : EigGapBound F K)
    (spl : Fin (ChartInputs.ofCore D).nb → ℝ) :
    ThmB (ChartInputs.ofCore D) spl :=
  thmB_proved (ChartInputs.ofCore D) spl hTB hgap

/-- **cor:fermions from the chart cores**. -/
theorem corFermions_of_core (D : ChartCores F K Kidx t0 m q)
    (hTB : TrackBInputs (ChartInputs.ofCore D)) (hgap : EigGapBound F K)
    (spl : Fin (ChartInputs.ofCore D).nb → ℝ) :
    CorFermions (ChartInputs.ofCore D) spl :=
  corFermions_proved (ChartInputs.ofCore D) hTB hgap spl

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.ChartInputs.ofCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.ChartInputs.ofCore

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thmAii_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.thmAii_of_core

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thmB_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.thmB_of_core

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.corFermions_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.corFermions_of_core

end FormalResearch.JacobiEigenvectors.Charts
