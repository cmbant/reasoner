/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpZeroK
public import FormalResearch.SignUncertainty.FctMainHankelDefs
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctWarpZeroDefs

/-!
# The chosen zero pair of `FctWarpSolveStmtK kind`: definitions and specification

`fctWarpPairK`, `fctWarpT1K`, `fctWarpL1K`, `fctWarpAlphaK`, `fctWarpPairK_spec`.  Split off `FctWarpZeroKSize` so that the kind-generic splitting layer
(which needs `fctWarpL1K`) can sit upstream of the size theorems.  Class: definitions and a choice-specification lemma.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The star instance of `fctWarpL1K` is the star `fctWarpL1` (definitional). -/
theorem fctWarpL1K_star {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c : ℝ) :
    fctWarpL1K StripKernelChoice.star h ε c = fctWarpL1 h ε c := rfl

/-- The star instance of `fctWarpAlphaK` is the star `fctWarpAlpha` (definitional). -/
theorem fctWarpAlphaK_star {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c : ℝ) :
    fctWarpAlphaK StripKernelChoice.star h ε c = fctWarpAlpha h ε c := rfl

end FormalResearch.SignUncertainty
