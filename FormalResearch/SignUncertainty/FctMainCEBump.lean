/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctMainHankel
public import FormalResearch.SignUncertainty.FctWarpSolveK
public import FormalResearch.SignUncertainty.FctWarpZeroKSize
public import FormalResearch.SignUncertainty.FctRayShift
public import FormalResearch.SignUncertainty.FctKernelCEBand

/-!
# `fct:main-ce`, leaf: the physical bump of the Cohn--Elkies construction

Paper I, `constant_terms_five.tex`, Section 5 (proof of `fct:main-ce`, `Theorem FCT.2`). The Cohn--Elkies pair is built from the
strip kernel `H₀ = H_CE` (`StripKernelChoice.ce`, `fct:comp-D`), with `ε = -1` only (`fct:s3-warp`: "ε = −1 when H_0 = H_CE") and the same
physical bump `(fct:B-physical)` as `fct:main-hankel`, with `H₀` replaced by `H_CE` in `physOscDatum` (the origin and floor data of `fct:ce-band`).

This module is the macroscopic-independent part of the bump: the two bump fields of the Hankel skeleton (`FctBumpProfileStmtK .ce`, `fct:bump-5` (1),
and `FctPhysicalBudgetStmtK .ce`, `fct:physical-budget`) are proved for the Cohn--Elkies datum by the kind-generic lemma
`fctMainHankel_bump_fields_concrete_of_factors` (`FctRSymbol`) instantiated at `StripKernelChoice.ce`.  The zero pair `(T₁, α)` is the CE zero solve
`fctWarpSolveStmtK_ce` (`FctWarpSolveK`), whose size statement `fctWarpZeroStmtK_ce` discharges the former input `hwarp`.

The normalisation `hNc : FctSplittingNormStmtK .ce Nc` (`fct:splitting` (2) for `H_CE`, `N_c = 1 + O(c⁻¹)`) is discharged here: the
`(fct:F-38-bnd)` descent for `H_CE` (`fctDescent_uncondK .ce`, from the kind-generic ray estimates and the CE kernel band facts `ceBandFacts`)
gives `fctSplittingNorm_of_descentK .ce`, for the CE normalisation `fctNcRealK .ce` of the CE zero pair.

Class: proved (leaf of `fct:main-ce`; no macroscopic input, no named input).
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

/-- **Leaf of `fct:main-ce`: the bump fields for the Cohn--Elkies datum (unconditional).**  The zero pair is the CE zero solve
(`fctWarpT1K`, `fctWarpAlphaK` of `fctWarpSolveStmtK_ce`), the normalisation is `N_c = fctNcRealK .ce` of that pair, and the
`(fct:F-38-bnd)` descent for `H_CE` supplies `FctSplittingNormStmtK .ce` (`fctSplittingNorm_of_descentK`). So `FctBumpProfileStmtK .ce`
(`fct:bump-5` (1)) and `FctPhysicalBudgetStmtK .ce` (`fct:physical-budget`) hold for `fctBphysCE` with no hypothesis. -/
theorem fctBphysCE_bump_fields {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    FctBumpProfileStmtK StripKernelChoice.ce
        (fctBphysCE χ K4 (fctWarpT1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4))
          (fctNcRealK .ce K4 (fctWarpL1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4)))) ∧
      FctPhysicalBudgetStmtK StripKernelChoice.ce
        (fctBphysCE χ K4 (fctWarpT1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4))
          (fctNcRealK .ce K4 (fctWarpL1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4)))) :=
  fctMainHankel_bump_fields_concrete_of_factors hχ StripKernelChoice.ce hK4 _ _ _ _ (fctWarpZeroStmtK_ce hK4)
    (fctSplittingNorm_of_descentK StripKernelChoice.ce (fctDescent_uncondK StripKernelChoice.ce hK4 (fctWarpSolveStmtK_ce hK4)))
    (fun _ _ _ => rfl)

/-- info: 'FormalResearch.SignUncertainty.fctBphysCE_bump_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctBphysCE_bump_fields

end FormalResearch.SignUncertainty
