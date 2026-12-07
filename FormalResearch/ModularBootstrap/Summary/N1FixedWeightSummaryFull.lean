module

public import Mathlib
public import FormalResearch.ModularBootstrap.Summary.N1FixedWeightSummary
public import FormalResearch.ModularBootstrap.Summary.GtHbOneFixedWeight

/-!
# `n1:T5` and `n1:T3`, every clause: `N1FixedWeightSummary` plus `gt:hb` (1)

Source: `CFT/modular_bootstrap/paper/n1_super_virasoro.tex`, Theorem 5 (`n1:T5`) and Theorem 3 (`n1:T3`).

`Summary/N1FixedWeightSummary` assembles every clause of `n1:T5` except the part (1) of `gt:hb` (the canonical Airy
level), which the paper's (2) cites together with part (2).  `Summary/GtHbOneFixedWeight` proves part (1) at every
`FixedWeightProblem`.  `N1T5Full prob` is the conjunction.

Which citations `n1:T5` needs:

* `int:obstr` in item (1) of `n1:T5` is the attainment statement for the thermal setting `(H_w)`, which is part (a) of
  `int:obstr` (`Integrality.int_obstr_a`, a field of `N1T5`).  Part (b) of `int:obstr` concerns the spin-resolving cones
  `Ω ⊂ [-B, ∞)²` and is not a clause of `n1:T5`; it is the open part `int_obstr_b` (INT-S) and does not enter here.
* `gt:hb` in item (2): part (2) at every strict level is `gt_hb_levels_fixedWeight` (field `hb` of `N1T5`) and part (1)
  is `gt_hb_1_fixedWeight`; of `rig:R` it uses only the qualitative (R1)-(R3), of `sr:Sigma` only the vague limit for
  (Gap) measures, and of `sr:single-level` the cluster, first-atom and near-optimal-mass clauses.

Class: proved (a repackaging).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Summary

open FormalResearch.ModularBootstrap

/-- Every clause of `n1:T5` at one fixed-weight problem: `N1T5` and `gt:hb` (1). -/
structure N1T5Full.{u, v} (prob : Crossing.FixedWeightProblem) : Prop where
  /-- All clauses of `N1FixedWeightSummary.N1T5`. -/
  base : N1T5.{u, v} prob
  /-- `gt:hb` (1), the canonical Airy level. -/
  hb_one : GtHb1.{u} prob

/-- **`n1:T5`, every clause**, at every fixed-weight problem `(w, Q)`. -/
theorem n1_T5_full.{u, v} (prob : Crossing.FixedWeightProblem) : N1T5Full.{u, v} prob :=
  ⟨n1_T5.{u, v} prob, gt_hb_1_fixedWeight.{u} prob⟩

/-- **`n1:T3`, every clause**: `n1:T5` at the `𝒩 = 1` NS problem. -/
theorem n1_T3_full.{u, v} : N1T5Full.{u, v} Crossing.n1SuperVirasoroProblem :=
  n1_T5_full.{u, v} Crossing.n1SuperVirasoroProblem

/-- info: 'FormalResearch.ModularBootstrap.Summary.n1_T5_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms n1_T5_full

/-- info: 'FormalResearch.ModularBootstrap.Summary.n1_T3_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms n1_T3_full

end FormalResearch.ModularBootstrap.Summary
