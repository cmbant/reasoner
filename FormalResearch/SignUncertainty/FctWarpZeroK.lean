/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctWarpZeroDefs
public import FormalResearch.SignUncertainty.FctKernelCE
public import FormalResearch.SignUncertainty.FctKindEps

/-!
# Kind-indexed warp zero functional `I^{(H_0)}_ε(L₁, α)` (`fct:s3-warp`, `fct:warp-asymp` (1))

Paper I, `constant_terms_five.tex`, Section 3: `A_ε` and `I_ε(L₁, α)` are defined for `H_0 ∈ {H_*, H_CE}`, with `ε = ±1` for
`H_0 = H_*` and `ε = -1` for `H_0 = H_CE`.  The Lean declarations of `FctWarpZero` are the `H_*` case.

This file adds the kind-indexed versions (suffix `K`, `kind` first), built on `ctHGk` (`FctKernelCE`):
* `fctWarpAK kind K4 ε c L1 α t`, `fctWarpIntegrandK`, `fctWarpIK`, `FctWarpZeroK`, `FctWarpSolveStmtK`;
* `kindEps kind ε`: the sign convention (`ε = ±1` for `.star`, `ε = -1` for `.ce`).

**Proved here.** The star instances are definitional: `fctWarpAK_star`, `fctWarpIntegrandK_star`, `fctWarpIK_star`, `FctWarpZeroK_star`,
`FctWarpSolveStmtK_star` (all `rfl`/`Iff.rfl`), so every existing `H_*` statement is the `.star` instance.

**Not proved here.** `FctWarpSolveStmtK .ce K4` (the CE zero solve, `fct:warp-asymp` (1) for `H_CE`) is not proved; see
`haiku_maince_report.md`, Addendum, the classes (c) of the inventory. The `H_*` zero solve `fctWarpSolve_uncond` is unchanged.

Class: definitional layer; no analytic claim is made for `.ce`.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The star instance of the kernel-indexed amplitude is `fctWarpA`. -/
theorem fctWarpAK_star (K4 ε c L1 α : ℝ) (t : ℂ) : fctWarpAK .star K4 ε c L1 α t = fctWarpA K4 ε c L1 α t := rfl

/-- The star instance of the kernel-indexed integrand is `fctWarpIntegrand`. -/
theorem fctWarpIntegrandK_star (K4 ε c L1 α : ℝ) (τ : ℝ) :
    fctWarpIntegrandK .star K4 ε c L1 α τ = fctWarpIntegrand K4 ε c L1 α τ := rfl

/-- The star instance of the kernel-indexed zero functional is `fctWarpI`. -/
theorem fctWarpIK_star (K4 ε c L1 α : ℝ) : fctWarpIK .star K4 ε c L1 α = fctWarpI K4 ε c L1 α := rfl

/-- The star instance of `FctWarpZeroK` is `FctWarpZero`. -/
theorem FctWarpZeroK_star (K4 ε c L1 α : ℝ) : FctWarpZeroK .star K4 ε c L1 α ↔ FctWarpZero K4 ε c L1 α := Iff.rfl

/-- The star instance of `FctWarpSolveStmtK` is `FctWarpSolveStmt`. -/
theorem FctWarpSolveStmtK_star (K4 : ℝ) : FctWarpSolveStmtK .star K4 ↔ FctWarpSolveStmt K4 := Iff.rfl

/-- `kindEps` for the star kernel is the paper's `ε ∈ {±1}`. -/
theorem kindEps_star (ε : ℝ) : kindEps .star ε ↔ (ε = 1 ∨ ε = -1) := Iff.rfl

/-- `kindEps` for the CE kernel is the paper's `ε = -1`. -/
theorem kindEps_ce (ε : ℝ) : kindEps .ce ε ↔ ε = -1 := Iff.rfl

/-- info: 'FormalResearch.SignUncertainty.fctWarpAK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpAK_star

/-- info: 'FormalResearch.SignUncertainty.fctWarpIntegrandK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpIntegrandK_star

/-- info: 'FormalResearch.SignUncertainty.fctWarpIK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpIK_star

/-- info: 'FormalResearch.SignUncertainty.FctWarpZeroK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FctWarpZeroK_star

/-- info: 'FormalResearch.SignUncertainty.kindEps_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kindEps_star

/-- info: 'FormalResearch.SignUncertainty.kindEps_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kindEps_ce

/-- info: 'FormalResearch.SignUncertainty.FctWarpSolveStmtK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FctWarpSolveStmtK_star

end FormalResearch.SignUncertainty
