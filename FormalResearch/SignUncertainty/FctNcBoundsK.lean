/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctNcCK
public import FormalResearch.SignUncertainty.FctRayShift
public import FormalResearch.SignUncertainty.FctSplittingDescent
public import FormalResearch.SignUncertainty.FctKernelCEBand

/-!
# Normalisation bounds `1/2 ≤ N_c ≤ 3/2` for every kernel kind

`fctNcBoundsK kind`: for the kind-indexed warp solution `h` and `c` large, `1/2 ≤ N_c ≤ 3/2`, where
`N_c = fctNcK kind h ε c` is the kind-indexed normalisation. It discharges the named input
`FctNcBoundsStmtK` (`fct:splitting` (2) for the kernel `kind`), from the kind-generic descent
`fctDescent_uncondK` (which needs the band facts `KernelBandFacts kind`) and the kind-generic
normalisation estimate `fctSplittingNorm_of_descentK` (`|N_c - 1| ≤ C c⁻¹`).

Instances: `kind = .star` (the star case `fctNcBoundsK_star` of `FctWarpFarFinal` remains as it was) and
`kind = .ce` (`fctNcBoundsK_ce`, with `ceBandFacts`).

Class: proved (from the descent and norm estimates of the kind-generic splitting layer).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open FormalResearch.SignUncertainty.FctCompD
open scoped Real

namespace FormalResearch.SignUncertainty

/-- **Normalisation bounds for the kernel `kind`.** For `c` large, `1/2 ≤ N_c ≤ 3/2`
(`FctNcBoundsStmtK kind h`), from the kind-generic descent and norm estimate. -/
theorem fctNcBoundsK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) : FctNcBoundsStmtK kind h := by
  obtain ⟨C, c₀, hC⟩ := fctSplittingNorm_of_descentK kind (fctDescent_uncondK kind hK4 h)
  refine ⟨max (max c₀ (2 * |C|)) 1, le_max_right _ _, fun ε c hε hc => ?_⟩
  have hc₀ : c₀ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hC2 : 2 * |C| ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hcpos : 0 < c := by linarith only [hc1]
  have hbd : |fctNcRealK kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h) ε c - 1| ≤ C * c⁻¹ :=
    hC ε c hε hc₀
  have hCc : C * c⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hcpos]
    linarith only [le_abs_self C, hC2]
  have h2 := abs_le.mp (hbd.trans hCc)
  have hN : fctNcK kind h ε c = fctNcRealK kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h) ε c := rfl
  rw [hN]
  exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩

/-- The normalisation bounds for the CE kernel (`ε = -1`, `kind = .ce`). -/
theorem fctNcBoundsK_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) : FctNcBoundsStmtK .ce h :=
  fctNcBoundsK .ce hK4 h

/-- The kind-indexed normalisation facts of a zero pair (the kind-indexed form of `fctNcC_eq_fctNc`): the equality of
`fctNcCK` with the real `N_c`, the bounds `1/2 ≤ N_c ≤ 3/2`, and `N_c ≠ 0`. -/
lemma fctNcK_facts (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) = ((fctNcK kind h ε c : ℝ) : ℂ) ∧
        1 / 2 ≤ fctNcK kind h ε c ∧ fctNcK kind h ε c ≤ 3 / 2 ∧ ((fctNcK kind h ε c : ℝ) : ℂ) ≠ 0 := by
  obtain ⟨c1, hc1, heq⟩ := fctNcCK_eq_real kind hK4 h
  obtain ⟨c2, hc2, hb⟩ := fctNcBoundsK kind hK4 h
  refine ⟨max c1 c2, le_max_of_le_left hc1, fun ε c hε hc => ?_⟩
  obtain ⟨hlo, hhi⟩ := hb ε c hε ((le_max_right _ _).trans hc)
  refine ⟨heq ε c hε ((le_max_left _ _).trans hc), hlo, hhi, ?_⟩
  have hpos : (0 : ℝ) < fctNcK kind h ε c := by linarith
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

end FormalResearch.SignUncertainty

/-- info: 'FormalResearch.SignUncertainty.fctNcBoundsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctNcBoundsK

/-- info: 'FormalResearch.SignUncertainty.fctNcBoundsK_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctNcBoundsK_ce
