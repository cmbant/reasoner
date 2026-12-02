/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCEPairWarp
public import FormalResearch.SignUncertainty.FctHhatW

/-!
# `W̃_ĥ^{warp}` of `(fct:Wce-warp)` equals the regularised multiplier `whatMul` (`fct:ce-band`, component (D))

The literal expression `ceWwarpHat h c ζ = -ceWwarpNegh h c (1 - ζ)` carries the factor `(H_CE/G_-)(1-ζ) q_λ(ζ)`, which is a junk value at the corner `ζ = 0`
(`G_-` has the branch `ζ^{-5/2}`, `q_λ(ζ) = O(ζ^{1/2})`).  `ceWwarpHat_eq_whatMul` shows that on `{ζ ∈ S̄ | ζ ≠ 0, 1}` it agrees with `whatMul` (`FctHhatW`),
the regularised form used for the Airy window (`StripM1`, `whatMul_stripM1`), for `c ≥ c₀`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **`W̃_ĥ^{warp}` is `whatMul` off the corners** (for `c ≥ c₀`, the symmetry `D(1-ζ) = D(ζ)` of the compensator). -/
theorem ceWwarpHat_eq_whatMul {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ ζ ∈ closedStrip, ζ ≠ 0 → ζ ≠ 1 →
      ceWwarpHat h c ζ = whatMul c (fctPhiHatK .ce h (-1) c) (fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c) ζ := by
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨c0, hD⟩ := fctDcomp_compDataK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  refine ⟨max c0 1, le_max_right _ _, fun c hc ζ hζ h0 h1 => ?_⟩
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hc0 : 0 < c := by linarith [le_max_right c0 1]
  have hsym := (hD (-1) c hε ((le_max_left _ _).trans hc)).sym ζ hζ
  rw [whatMul_eq hc0 _ _ hζ h0 h1]
  unfold ceWwarpHat ceWwarpNegh qLam qLamC
  rw [sub_sub_cancel]
  have : fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) (1 - ζ) = fctDcompK .ce K4 (fctWarpAlphaK .ce h) (-1) c ζ := hsym
  rw [this]
  ring

/-- info: 'FormalResearch.SignUncertainty.ceWwarpHat_eq_whatMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceWwarpHat_eq_whatMul

end FormalResearch.SignUncertainty
