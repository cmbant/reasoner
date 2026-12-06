/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingWarp
public import FormalResearch.SignUncertainty.FctSplittingConj
public import FormalResearch.SignUncertainty.FctRayShift
public import FormalResearch.SignUncertainty.FctPhiHatDefs

/-!
# Real normalisation `N_c` for every kernel kind (`fct:splitting` (2))

`fctNcCK_eq_real kind`: for the kind-indexed warp solution `h` and `c` large (`kindEps kind ε`), the
complex normalisation `fctNcCK kind K4 ε c L₁ α` at the solved zero pair `(L₁, α) = (fctWarpL1K kind h,
fctWarpAlphaK kind h)` equals the real number `fctNcRealK kind K4 L₁ α ε c`. The star case is
`fctNcC_eq_fctNc` (`FctWarpSplitErrors`); here the realness is the conjugation symmetry of
`Φ^warp_c` on the closed strip (`fctPhiWarpK` with `fctPhiWarp_conjK`), from the kind-generic setup
`fctSplitting_setupK`.

Class: proved (from `KernelBandFacts kind`, `FctDescentStmtP` via `fctDescent_uncondK`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Realness of `N_c` for the kernel `kind`.** For `c` large, `fctNcCK kind K4 ε c L₁ α` (at the
solved zero pair of `h`) equals the real `fctNcRealK kind K4 L₁ α ε c`. -/
theorem fctNcCK_eq_real (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) =
        ((fctNcRealK kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h) ε c : ℝ) : ℂ) := by
  obtain ⟨c0s, _, hSetup⟩ := fctSplitting_setupK kind hK4 (fctDescent_uncondK kind hK4 h)
  refine ⟨max c0s 1, le_max_right _ _, fun ε c hε hc => ?_⟩
  obtain ⟨_, _, _, _, _, hDconj⟩ := hSetup ε c hε ((le_max_left _ _).trans hc)
  have hconj := fctPhiWarp_conjK kind (K4 := K4) (ε := ε) (c := c)
    (L1 := fctWarpL1K kind h ε c) (α := fctWarpAlphaK kind h ε c) hDconj (ζ := 1) (by simp)
  rw [map_one] at hconj
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact Complex.conj_eq_iff_im.mp hconj.symm

/-- The kind-indexed real normalisation `N_c` of the zero pair (star: `fctNc h`). -/
noncomputable def fctNcK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : ℝ → ℝ → ℝ :=
  fctNcRealK kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)

/-- **Normalisation** (proved as `fctNcBoundsK`, `FctNcBoundsK`). For `c` large, `1/2 ≤ N_c ≤ 3/2` for the kind `kind` (star: `fctNcC_eq_fctNc`). -/
def FctNcBoundsStmtK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : Prop :=
  ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → 1 / 2 ≤ fctNcK kind h ε c ∧ fctNcK kind h ε c ≤ 3 / 2


end FormalResearch.SignUncertainty

/-- info: 'FormalResearch.SignUncertainty.fctNcCK_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctNcCK_eq_real
