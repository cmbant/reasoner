/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatEndTaylor
public import FormalResearch.SignUncertainty.FctHhatPhiSym
public import FormalResearch.SignUncertainty.FctHhatPhiBand
public import FormalResearch.SignUncertainty.FctSplittingConj

/-!
# `ĥ` macroscopic band: the second-order expansion of `Φ̂_c^{CE}(1 - iτ)` (`fct:hhat-mac`)

`hhatF_second_order`: for `c ≥ c₀`, `F(τ) = Φ̂_c^{CE}(1 - iτ) = 1 + b_F τ² + O(Mτ³)` on `|τ| ≤ 1` with a *real* `b_F`, `|b_F| ≤ M`, uniformly in `c`
(`F(0) = 1`, `F'(0) = 0`, `F(-τ) = conj F(τ)`, all derivatives of order `≤ 3` bounded: `fctPhiHat_edge_symbolK`, `fctPhiHat_band_taylorK`,
`fctPhiHat_conjK`, `hhatF_expansion`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Second-order expansion of the `ĥ` edge trace** (see the module docstring). -/
theorem hhatF_second_order {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c → ∃ bF : ℝ, |bF| ≤ M ∧ ∀ τ : ℝ, |τ| ≤ 1 →
      ‖fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - (τ : ℂ) * Complex.I) -
          (1 + ((bF * τ ^ 2 : ℝ) : ℂ))‖ ≤ M * |τ| ^ 3 := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨M1, c1, hM1, hsym⟩ := fctPhiHat_edge_symbolK .ce hK4 hD
  obtain ⟨M2, c2, hM2, hband⟩ := fctPhiHat_band_taylorK .ce hK4 hD
  obtain ⟨c3, hconj⟩ := fctPhiHat_conjK .ce hK4 hD
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set Mb : ℝ := max (6 * 512 * M1 * 3) (2 * 64 * M1 * 2) with hMb
  have hMb0 : 0 ≤ Mb := le_trans (by positivity) (le_max_left _ _)
  refine ⟨Mb, max (max (max c1 c2) c3) 1, hMb0, le_max_right _ _, fun {c} hc => ?_⟩
  have hc1 : c1 ≤ c := hc.trans' (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hc2 : c2 ≤ c := hc.trans' (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hc3 : c3 ≤ c := hc.trans' (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨hcd, hbd⟩ := hsym (-1) c hε hc1
  obtain ⟨hdiff, h1, hd1, -⟩ := hband (-1) c hε hc2
  set F : ℝ → ℂ := fun t : ℝ => fctPhiHatK .ce h (-1) c (1 - (t : ℂ) * Complex.I) with hF
  have hF0 : F 0 = 1 := by simp only [hF]; simpa using h1
  have hF1 : deriv F 0 = 0 := by
    have hΦ : HasDerivAt (fctPhiHatK .ce h (-1) c) (deriv (fctPhiHatK .ce h (-1) c) 1) (1 - (0 : ℂ) * Complex.I) := by
      have hat : DifferentiableAt ℂ (fctPhiHatK .ce h (-1) c) 1 :=
        hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
      simpa using hat.hasDerivAt
    have hin : HasDerivAt (fun z : ℂ => 1 - z * Complex.I) (-Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).const_sub 1
    have hcomp := hΦ.comp (0 : ℂ) hin
    have := hcomp.comp_ofReal
    rw [hd1, zero_mul] at this
    exact this.deriv
  have hFc : ∀ τ : ℝ, F (-τ) = starRingEnd ℂ (F τ) := by
    intro τ
    have := hconj (-1) c hε hc3 (1 - (τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
    simp only [hF]
    rw [show 1 - ((-τ : ℝ) : ℂ) * Complex.I = starRingEnd ℂ (1 - (τ : ℂ) * Complex.I) by simp [Complex.conj_ofReal]]
    exact this
  have hM3 : ∀ x : ℝ, |x| ≤ 1 → ‖iteratedDeriv 3 F x‖ ≤ Mb := by
    intro x hx
    refine (hbd 3 x).trans ?_
    have : (2 + |x|) ≤ 3 := by linarith only [hx]
    calc ((3 : ℕ).factorial : ℝ) * 8 ^ 3 * M1 * (2 + |x|) ≤ ((3 : ℕ).factorial : ℝ) * 8 ^ 3 * M1 * 3 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 6 * 512 * M1 * 3 := by norm_num [Nat.factorial]
      _ ≤ Mb := le_max_left _ _
  have hM2' : ‖deriv (deriv F) 0‖ ≤ Mb := by
    have := hbd 2 0
    have e : iteratedDeriv 2 F 0 = deriv (deriv F) 0 := by
      simp [iteratedDeriv_succ]
    rw [e] at this
    refine this.trans ?_
    calc ((2 : ℕ).factorial : ℝ) * 8 ^ 2 * M1 * (2 + |(0 : ℝ)|) = 2 * 64 * M1 * 2 := by norm_num [Nat.factorial]
      _ ≤ Mb := le_max_right _ _
  obtain ⟨bF, hbF, hexp⟩ := hhatF_expansion (F := F) (M := Mb) (hcd.of_le (by simp)) hF0 hF1 hFc hM3 hM2'
  refine ⟨bF, hbF, fun τ hτ => ?_⟩
  have := hexp τ hτ
  have e : F τ - (1 + ((bF * τ ^ 2 : ℝ) : ℂ)) = F τ - 1 - (bF : ℂ) * (τ : ℂ) ^ 2 := by push_cast; ring
  rw [show fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - (τ : ℂ) * Complex.I) = F τ from rfl, e]
  exact this

/-- info: 'FormalResearch.SignUncertainty.hhatF_second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatF_second_order

end FormalResearch.SignUncertainty
