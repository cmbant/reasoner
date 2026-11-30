/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Macroscopic band `fct:warp-asymp` (3): arithmetic of the saddle geometry

Pure real arithmetic for `FctWarpMacGeo`: with `x = s²`, `a = π²/12 ∈ [0.8216, 0.827]`, `ε = w/200`, `|L - a x| ≤ 3 ε x`:

* `geo_arith_left`: `R̃(t) ≤ a (1 - w/2)² x + 2 ε x` implies `R̃(t) ≤ L - w L/2`;
* `geo_arith_right`: `M ≥ a (1+w)² x - 1.1 ε x`, `Rt ≥ M - ε x` imply `Rt - L ≥ w L` and `M + τ₁³ ≤ (3/w)(Rt - L)`.

Class: proved.
-/

@[expose] public section

namespace FormalResearch.SignUncertainty

lemma geo_arith_left {x w a L Rt : ℝ} (hx : 0 < x) (hw : 0 < w) (hw1 : w ≤ 1 / 48) (ha1 : 0.8216 ≤ a)
    (ha2 : a ≤ 0.827) (hL : |L - a * x| ≤ 3 * (w / 200) * x)
    (hRt : Rt ≤ a * (x * (1 - w / 2) ^ 2) + 2 * (w / 200) * x) : Rt ≤ L - w * L / 2 := by
  have hL1 := (abs_le.mp hL).1
  have hwx : 0 < w * x := mul_pos hw hx
  have h1 : (a * x - 3 * (w / 200) * x) * (1 - w / 2) ≤ L * (1 - w / 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hL1]) (by linarith only [hw1])
  nlinarith only [h1, hRt, hwx, ha1, ha2, hw1, hw, hx, mul_pos hwx hw,
    mul_nonneg hwx.le (sub_nonneg.mpr ha1), mul_nonneg (mul_pos hwx hw).le (sub_nonneg.mpr ha1)]

lemma geo_arith_right {x w a L M Rt E T : ℝ} (hx : 0 < x) (hw : 0 < w) (hw1 : w ≤ 1 / 48)
    (ha1 : 0.8216 ≤ a) (ha2 : a ≤ 0.827) (hL : |L - a * x| ≤ 3 * (w / 200) * x)
    (hM : a * (x * (1 + w) ^ 2) - (w / 200) * x ≤ M) (hE : E ≤ (w / 200) * x)
    (hT : T ≤ (w / 200) * x) (hRt : M - E ≤ Rt) :
    w * L ≤ Rt - L ∧ M + T ≤ 3 / w * (Rt - L) := by
  have hL2 := (abs_le.mp hL).2
  have hL1 := (abs_le.mp hL).1
  have hwx : 0 < w * x := mul_pos hw hx
  have hw2 : 0 < w * (w * x) := mul_pos hw hwx
  have hc : w * L ≤ M - E - L := by
    have h1 : w * L ≤ w * (a * x + 3 * (w / 200) * x) := mul_le_mul_of_nonneg_left (by linarith only [hL2]) hw.le
    nlinarith only [h1, hM, hE, hwx, hw2, ha1, ha2, hw1, hw, hx, mul_nonneg hwx.le (sub_nonneg.mpr ha1),
      mul_nonneg hw2.le (sub_nonneg.mpr ha1), hL2]
  refine ⟨by linarith only [hc, hRt], ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  have hd : w * (M + T) ≤ 3 * (M - E - L) := by
    nlinarith only [hM, hE, hT, hL2, hwx, hw2, ha1, ha2, hw1, hw, hx,
      mul_nonneg hwx.le (sub_nonneg.mpr ha1), mul_nonneg hw2.le (sub_nonneg.mpr ha1),
      mul_nonneg hw.le (sub_nonneg.mpr hM), mul_pos hw2 hw]
  nlinarith only [hd, hRt, hw]

end FormalResearch.SignUncertainty
