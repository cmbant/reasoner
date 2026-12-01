/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatDefs
public import FormalResearch.SignUncertainty.FctKernelBandClass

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

/-- `q_λ(w) = √(w/(λ+w))`, `λ = 1/c` (principal branch). -/
noncomputable def qLam (c : ℝ) (w : ℂ) : ℂ := (w / ((1 / c : ℝ) + w)) ^ (1 / 2 : ℂ)

/-- `W̃_{-h}^{warp}` of `(fct:Wce-warp)` for the CE datum (`ε = -1`). -/
noncomputable def ceWwarpNegh {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  -((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * fctPhiHatK .ce h (-1) c ζ *
    (fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ζ * ctHGk .ce (-1) ζ) * qLam c (1 - ζ)

/-- `W̃_ĥ^{warp}(ζ) = -W̃_{-h}^{warp}(1-ζ)` of `(fct:Wce-warp)`. -/
noncomputable def ceWwarpHat {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) (ζ : ℂ) : ℂ :=
  -ceWwarpNegh h c (1 - ζ)

end FormalResearch.SignUncertainty
