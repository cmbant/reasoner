/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatDefs
public import FormalResearch.SignUncertainty.FctKernelBandClass
public import FormalResearch.SignUncertainty.FctQLam
public import FormalResearch.SignUncertainty.FctWinDefsK

/-!
# The Langer-warped Cohn--Elkies seed pair `W̃_{-h}^{warp}`, `W̃_ĥ^{warp}` (`(fct:Wce-warp)`, `fct:sec5`)

Source: `constant_terms_five.tex`, `fct:sec5`, eq. `(fct:Wce-warp)`:
`W̃_{-h}^{warp}(ζ) := -|C_Ai| c^{-5/6} Φ̂_c^{CE}(ζ) D_{τ₁}^{CE}(ζ) (H_CE/G_-)(ζ) q_λ(1-ζ)`, `W̃_ĥ^{warp}(ζ) := -W̃_{-h}^{warp}(1-ζ)`,
with `λ = 1/c` and `q_λ(w) = √(w/(λ+w))`.

* `qLam c w`: `q_λ(w)` (principal branch).
* `ceWwarpNegh h c ζ`, `ceWwarpHat h c ζ`: the pair, for the CE datum `h : FctWarpSolveStmtK .ce K4` (`ε = -1`, `Φ̂_c^{CE} = fctPhiHatK .ce h`,
  `D^{CE} = fctDcompAtK .ce`, `H_CE/G_- = ctHGk .ce (-1)`).

Class: definitions only.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `W̃_{-h}^{warp}` of `(fct:Wce-warp)` for the CE datum (`ε = -1`). -/
noncomputable def ceWwarpNegh {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  -((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * fctPhiHatK .ce h (-1) c ζ *
    (fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ζ * ctHGk .ce (-1) ζ) * qLam c (1 - ζ)

/-- `W̃_ĥ^{warp}(ζ) = -W̃_{-h}^{warp}(1-ζ)` of `(fct:Wce-warp)`. -/
noncomputable def ceWwarpHat {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  -ceWwarpNegh h c (1 - ζ)

/-- `C_Ai = -|C_Ai|`. -/
lemma uctCAi_eq_neg_abs : uctCAi = -|uctCAi| := by
  have hneg : uctCAi < 0 := by
    unfold uctCAi
    have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have hc : 0 < ceCs ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos ceCs_pos _
    have : 0 < (2 : ℝ) ^ (5 / 3 : ℝ) := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos this) (by positivity)
  rw [abs_of_neg hneg, neg_neg]

/-- **The CE object is the paper's.** `ctWwarpK .ce` (right factor `q_λ(1-ζ)`) is `W̃_{-h}^{warp}` of `(fct:Wce-warp)` off the corner `ζ = 1` (where `ctWwarpK` carries the
continuous extension `ctWceCorner` and the literal product is `0 · ∞`). -/
theorem ctWwarpK_ce {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) {ζ : ℂ} (hζ : ζ ≠ 1) :
    ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c ζ = ceWwarpNegh h c ζ := by
  rw [ctWwarpK_of_ne_one _ _ _ _ _ hζ]
  unfold ceWwarpNegh ctRightK fctDcompK
  rw [show uctCAi * c ^ (-(5 / 6 : ℝ)) = -(|uctCAi| * c ^ (-(5 / 6 : ℝ))) by rw [← neg_mul, ← uctCAi_eq_neg_abs]]
  push_cast
  ring

/-- info: 'FormalResearch.SignUncertainty.ctWwarpK_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ctWwarpK_ce

end FormalResearch.SignUncertainty
