/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctMainHankel
public import FormalResearch.SignUncertainty.FctWarpSolveK
public import FormalResearch.SignUncertainty.FctWarpZeroKSize

/-!
# `fct:main-ce`, leaf: the physical bump of the Cohn--Elkies construction

Paper I, `constant_terms_five.tex`, Section 5 (proof of `fct:main-ce`, `Theorem FCT.2`). The Cohn--Elkies pair is built from the
strip kernel `H₀ = H_CE` (`StripKernelChoice.ce`, `fct:comp-D`), with `ε = -1` only (`fct:s3-warp`: "ε = −1 when H_0 = H_CE") and the same
physical bump `(fct:B-physical)` as `fct:main-hankel`, with `H₀` replaced by `H_CE` in `physOscDatum` (the origin and floor data of `fct:ce-band`).

This module is the macroscopic-independent part of the bump: the two bump fields of the Hankel skeleton (`FctBumpProfileStmtK .ce`, `fct:bump-5` (1),
and `FctPhysicalBudgetStmtK .ce`, `fct:physical-budget`) are proved for the Cohn--Elkies datum by the kind-generic lemma
`fctMainHankel_bump_fields_concrete_of_factors` (`FctRSymbol`) instantiated at `StripKernelChoice.ce`.  The zero pair `(T₁, α)` is the CE zero solve
`fctWarpSolveStmtK_ce` (`FctWarpSolveK`), whose size statement `fctWarpZeroStmtK_ce` discharges the former input `hwarp`.

**Named input (not discharged here).** The normalisation `hNc : FctSplittingNormStmtK .ce Nc`: `fct:splitting` (2) for `H_CE`, `N_c = 1 + O(c⁻¹)`.

Class: proved under the explicit hypothesis `hNc` (leaf of `fct:main-ce`; no macroscopic input).
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **The physical bump of the Cohn--Elkies pair** (`(fct:B-physical)` with `H₀ = H_CE`, `physOscDatum` of the strip kernel `StripKernelChoice.ce`).
The argument order is `(ε, c, K₁)`, as in `fctBphys`. -/
noncomputable def fctBphysCE (χ : ℝ → ℝ) (K4 : ℝ) (T1 alpha Nc : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun ε c K1 => physBump χ (1 / Nc ε c) c (physDelta c) (physShift ε c) K1 K4
    (physOscDatum StripKernelChoice.ce K4 T1 alpha ε c) (physF (physShift ε c) (physL1 T1 ε c))
    (fun L => tau0 L ^ 4 * uctIfl L)

/-- **Leaf of `fct:main-ce`: the bump fields for the Cohn--Elkies datum.**  The zero pair is the CE zero solve (`fctWarpT1K`, `fctWarpAlphaK` of
`fctWarpSolveStmtK_ce`), so `FctBumpProfileStmtK .ce` (`fct:bump-5` (1)) and `FctPhysicalBudgetStmtK .ce` (`fct:physical-budget`) hold for
`fctBphysCE` from the normalisation `hNc` only. -/
theorem fctBphysCE_bump_fields {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) {Nc : ℝ → ℝ → ℝ}
    (hNc : FctSplittingNormStmtK StripKernelChoice.ce Nc) :
    FctBumpProfileStmtK StripKernelChoice.ce
        (fctBphysCE χ K4 (fctWarpT1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4)) Nc) ∧
      FctPhysicalBudgetStmtK StripKernelChoice.ce
        (fctBphysCE χ K4 (fctWarpT1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4)) Nc) :=
  fctMainHankel_bump_fields_concrete_of_factors hχ StripKernelChoice.ce hK4 _ _ Nc _ (fctWarpZeroStmtK_ce hK4) hNc (fun _ _ _ => rfl)

/-- info: 'FormalResearch.SignUncertainty.fctBphysCE_bump_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctBphysCE_bump_fields

end FormalResearch.SignUncertainty
