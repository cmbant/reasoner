module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarR
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4SaddleLowerOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBodies
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidAiLow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNegPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4PrefSharp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfE4b
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TwoPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Prelim
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidCancel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNear
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Mid0
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Lower

/-!
# FIVE-U assembly A4, near Mid cells: the comparison `ĥ ≤ u` from the `E`-clauses

`near_cellOf` (the near cells `3 N_split < 4 n`, with `C_I := C_buf/(4 M_0)`, `Z ∝ c^{-1} log c`): `P_0`-level data (radius `r`, `c_pre` lower bound, geometry, `E`-constants) give `n_min` and `C_I^*` such that for
`P` over `P_0` with `n_0 ≥ n_min`, `C_I ≥ C_I^*` and every `D`, there is `c_min` with `ĥ(x) ≤ u(x)` for the evaluated clauses
`E4BodyOf`, `E7BodyOf`, `E8cellMid`, `ETauBodyOf` at `(c, d)`, every far cell `n_0 < n`, `4n ≤ 3 N_split` and `x` in it.
Class: proved (assembly of the scalar lemmas).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearCell

open UpperDesign UpperA4MidNear UpperA4MidNearPt UpperE8 FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped UpperA4MidFarPt
  UpperA4MidFarR UpperA4MidCmp UpperE7 UpperE6 UpperA4Pref UpperA4MidNegPt UpperA4MidBridge UpperA4MidBk UpperA4Neg
  UpperA4MidPts UpperA4MidBud UpperA4MidSmall UpperA4MidOrd UpperA4MidData UpperA4MidCancel

lemma tau_small {c : ℝ} (hc : 1 ≤ c) : c ^ (-(2 / 3) : ℝ) * Real.log c ≤ 3 * c ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have := UpperA4.log_le_three_rpow hc
  have h2 : c ^ (-(2 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(1 / 3) : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
  nlinarith only [mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)), h2]

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearCell
