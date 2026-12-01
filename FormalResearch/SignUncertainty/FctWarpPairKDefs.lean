/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpZeroK
public import FormalResearch.SignUncertainty.FctMainHankelDefs
public import FormalResearch.SignUncertainty.FctWarpZero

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

/-- The zero pair `(L₁, α)(ε, c)` chosen from `FctWarpSolveStmtK` (junk value outside `c ≥ c₀`, never used). -/
noncomputable def fctWarpPairK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) :
    ℝ × ℝ :=
  Classical.epsilon fun p : ℝ × ℝ => FctWarpClass h.choose ε c p.1 p.2 ∧ FctWarpZeroK kind K4 ε c p.1 p.2

/-- `T₁ = (c/π²) e^{L₁}` of the zero pair of the kernel `kind`. -/
noncomputable def fctWarpT1K (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) : ℝ :=
  c / π ^ 2 * Real.exp (fctWarpPairK kind h ε c).1

/-- `L₁(c)` of the zero pair of the kernel `kind` (`T₁ = (c/π²) e^{L₁}`). -/
noncomputable def fctWarpL1K (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) : ℝ :=
  (fctWarpPairK kind h ε c).1

/-- `α(c)` of the zero pair of the kernel `kind`. -/
noncomputable def fctWarpAlphaK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) : ℝ :=
  (fctWarpPairK kind h ε c).2

/-- The star instance of `fctWarpL1K` is the star `fctWarpL1` (definitional). -/
theorem fctWarpL1K_star {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c : ℝ) :
    fctWarpL1K StripKernelChoice.star h ε c = fctWarpL1 h ε c := rfl

/-- The star instance of `fctWarpAlphaK` is the star `fctWarpAlpha` (definitional). -/
theorem fctWarpAlphaK_star {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c : ℝ) :
    fctWarpAlphaK StripKernelChoice.star h ε c = fctWarpAlpha h ε c := rfl

/-- For an admitted sign and `c ≥ c₀` the chosen pair is in the class and is a zero. -/
theorem fctWarpPairK_spec (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) {ε c : ℝ}
    (hε : kindEps kind ε) (hc : h.choose_spec.choose ≤ c) :
    FctWarpClass h.choose ε c (fctWarpPairK kind h ε c).1 (fctWarpPairK kind h ε c).2 ∧
      FctWarpZeroK kind K4 ε c (fctWarpPairK kind h ε c).1 (fctWarpPairK kind h ε c).2 := by
  obtain ⟨p, hp, -⟩ := h.choose_spec.choose_spec ε c hε hc
  exact Classical.epsilon_spec (p := fun p : ℝ × ℝ => FctWarpClass h.choose ε c p.1 p.2 ∧
    FctWarpZeroK kind K4 ε c p.1 p.2) ⟨p, hp⟩

/-- The size statement for the chosen zero pair of any kind (the kind-indexed `fctWarpZero_of_solve`). -/
theorem fctWarpZeroK_of_solve (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) :
    FctWarpZeroStmtK kind (fctWarpT1K kind h) (fctWarpAlphaK kind h) :=
  ⟨h.choose, h.choose_spec.choose, fun _ _ hε hc =>
    ⟨(fctWarpPairK_spec kind h hε hc).1.2.1, (fctWarpPairK_spec kind h hε hc).1.2.2⟩⟩

end FormalResearch.SignUncertainty
