/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.UctStripSplit

/-!
# Far band `fct:warp-asymp` (4): the constant identity `|C_Ai| π^{3/2} / 12 = α_fl`

`uctIfl L = α_fl L^{-3/2}` and `|C_Ai| = (12/π^{3/2}) α_fl`, from `uctAlphaOsc = |C_Ai| √(π/3) = (4√3/π) α_fl`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.SignUncertainty

/-- `fct:warp-asymp` (4): the constant identity `|C_Ai| π^{3/2}/12 = α_fl` (`uctAlphaFl`). -/
lemma farConst : |uctCAi| * (π * Real.sqrt π) / 12 = uctAlphaFl := by
  have h := uctAlphaOsc_eq
  unfold uctAlphaOsc at h
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hpi := Real.pi_pos
  rw [Real.sqrt_div Real.pi_pos.le 3] at h
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : |uctCAi| * Real.sqrt π = 12 * uctAlphaFl / π := by
    field_simp at h
    have : |uctCAi| * Real.sqrt π * π = 4 * Real.sqrt 3 * Real.sqrt 3 * uctAlphaFl := by linarith only [h]
    rw [eq_div_iff hpi.ne']
    have e : 4 * Real.sqrt 3 * Real.sqrt 3 * uctAlphaFl = 12 * uctAlphaFl := by
      have : 4 * Real.sqrt 3 * Real.sqrt 3 * uctAlphaFl = 4 * (Real.sqrt 3 * Real.sqrt 3) * uctAlphaFl := by ring
      rw [this, h33]; ring
    linarith only [this, e]
  calc |uctCAi| * (π * Real.sqrt π) / 12 = (|uctCAi| * Real.sqrt π) * π / 12 := by ring
    _ = uctAlphaFl := by rw [h1]; field_simp

/-- info: 'FormalResearch.SignUncertainty.farConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farConst

end FormalResearch.SignUncertainty
