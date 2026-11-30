module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The `v > -1` bound for `Ẽ` from the four named inputs (arithmetic of `E4`, `cts:regI-vdC`)

**Proved (real arithmetic).**  `upperIbp_etilde_decomp` writes `Ẽ = T_P + T_S + T_O + R` with
`T_P = (P₀ - C_pre) c^{1/3} I`, `T_S = (S₀ - C_sub) c^{-1/3} J`, `T_O = O₀ B₁ (K₁ - 2π Ai Ai' 1_{1 ≤ v})`.  With `q = c^{-1/3}`,
`W₋ = (1 + v₊)^{-1/2}`, `W₊ = (1 + v₊)^{1/2}`, `E = e^{-2^{2/3} τ v₊}`, `L = log c`, the named inputs

* `|P₀ - C_pre| ≤ C q³` (the `C_pre` link and `â`-precision),
* `|S₀ - C_sub| ≤ C (δ + q³)`, `δ ≤ C q³ L` (secant precision of `C_sub`),
* `|B₁| ≤ C q²`, `|K₁ - 2π Ai Ai' 1_{1≤v}| ≤ C W₋` (the `K₁` bounds, `τ ≤ 1`),
* `|I| ≤ C W₋`, `|J| ≤ C (W₊ E + W₋²)` (special-function bounds from `E4b`),
* `|R| ≤ C (q² W₋ + q³ + q⁴ L W₊ E)` (S7: the remainder bound),

give the `v > -1` bound `|Ẽ| ≤ C' (q² W₋ + q³ + q⁴ L W₊ E)` of `E4` (`q² = c^{-2/3}`, `q³ = c^{-1}`, `q⁴ = c^{-4/3}`).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm

/-- Arithmetic of the `v > -1` clause of `E4`.  Class: proved. -/
theorem etilde_bound_arith {C Cx q Wm Wp E L δ dP dS B Kd I J R Ox Ee : ℝ} (hC : 1 ≤ C) (hCx : 0 ≤ Cx)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hWm0 : 0 < Wm) (hWm1 : Wm ≤ 1) (hWp : 0 ≤ Wp) (hE : 0 ≤ E) (hL : 1 ≤ L)
    (hLq : L * q ^ 2 ≤ 2)
    (hδ : δ ≤ C * q ^ 3 * L)
    (hP : |dP| ≤ C * q ^ 3) (hS : |dS| ≤ C * (δ + q ^ 3)) (hB : |B| ≤ C * q ^ 2) (hK : |Kd| ≤ C * Wm)
    (hI : |I| ≤ C * Wm) (hJ : |J| ≤ C * (Wp * E + Wm * Wm)) (hR : |R| ≤ C * (q ^ 2 * Wm + q ^ 3 + q ^ 4 * L * Wp * E))
    (hOx : |Ox| ≤ Cx) (hEe : Ee = dP * q⁻¹ * I + dS * q * J + Ox * B * Kd + R) :
    |Ee| ≤ (C * C + C * C * (3 * C + 2) + Cx * C * C + C) * (q ^ 2 * Wm + q ^ 3 + q ^ 4 * L * Wp * E) := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hq3 : 0 < q ^ 3 := by positivity
  have hq4 : 0 < q ^ 4 := by positivity
  set Z : ℝ := q ^ 2 * Wm + q ^ 3 + q ^ 4 * L * Wp * E with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hq3le : q ^ 3 ≤ q ^ 2 := by nlinarith only [hq1, hq2]
  -- T_P
  have hTP : |dP * q⁻¹ * I| ≤ C * C * (q ^ 2 * Wm) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hq0)]
    have : q⁻¹ * (C * q ^ 3) = C * q ^ 2 := by field_simp
    calc |dP| * q⁻¹ * |I| = (|dP| * q⁻¹) * |I| := by ring
      _ ≤ (C * q ^ 3 * q⁻¹) * (C * Wm) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP (inv_pos.mpr hq0).le) hI (abs_nonneg _) (by positivity)
      _ = C * C * (q ^ 2 * Wm) := by field_simp
  -- T_S
  have hPm : q ^ 2 * Wm ≤ Z := by
    rw [hZ]; nlinarith only [hq3, mul_nonneg (mul_nonneg (mul_nonneg hq4.le (by linarith only [hL] : (0 : ℝ) ≤ L)) hWp) hE]
  have hTS : |dS * q * J| ≤ C * C * (3 * C + 2) * Z := by
    rw [abs_mul, abs_mul, abs_of_pos hq0]
    have hC0 : 0 < C := by linarith only [hC]
    have hL0 : 0 ≤ L := by linarith only [hL]
    have h1 : |dS| ≤ C * (C * L + 1) * q ^ 3 := by
      refine hS.trans ?_
      have : δ + q ^ 3 ≤ (C * L + 1) * q ^ 3 := by nlinarith only [hδ, hq3]
      calc C * (δ + q ^ 3) ≤ C * ((C * L + 1) * q ^ 3) := mul_le_mul_of_nonneg_left this (by linarith only [hC])
        _ = C * (C * L + 1) * q ^ 3 := by ring
    have h2 : |dS| * q ≤ C * (C * L + 1) * q ^ 4 := by
      calc |dS| * q ≤ (C * (C * L + 1) * q ^ 3) * q := mul_le_mul_of_nonneg_right h1 hq0.le
        _ = C * (C * L + 1) * q ^ 4 := by ring
    have h3 : |J| ≤ C * (Wp * E + Wm * Wm) := hJ
    have hcl : 0 ≤ C * (C * L + 1) := by positivity
    have hstep : |dS| * q * |J| ≤ C * C * ((C * L + 1) * q ^ 4 * (Wp * E + Wm * Wm)) := by
      calc |dS| * q * |J| ≤ (C * (C * L + 1) * q ^ 4) * (C * (Wp * E + Wm * Wm)) :=
            mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
        _ = C * C * ((C * L + 1) * q ^ 4 * (Wp * E + Wm * Wm)) := by ring
    have a1 : L * q ^ 4 * Wp * E ≤ Z := by
      rw [hZ]; nlinarith only [hq3, mul_pos hq2 hWm0, (by positivity : 0 ≤ q ^ 4 * L * Wp * E)]
    have a2 : q ^ 4 * Wp * E ≤ Z := by
      have : q ^ 4 * Wp * E ≤ q ^ 4 * L * Wp * E := by
        have := mul_nonneg (mul_nonneg hq4.le hWp) hE
        nlinarith only [this, hL]
      rw [hZ]; nlinarith only [this, mul_pos hq2 hWm0, hq3]
    have hWW : Wm * Wm ≤ Wm := by nlinarith only [hWm0, hWm1]
    have a3 : L * q ^ 4 * (Wm * Wm) ≤ 2 * Z := by
      have e1 : L * q ^ 4 * (Wm * Wm) = (L * q ^ 2) * (q ^ 2 * (Wm * Wm)) := by ring
      have e2 : q ^ 2 * (Wm * Wm) ≤ q ^ 2 * Wm := mul_le_mul_of_nonneg_left hWW hq2.le
      have e3 : (L * q ^ 2) * (q ^ 2 * (Wm * Wm)) ≤ 2 * (q ^ 2 * Wm) :=
        mul_le_mul hLq (e2) (by positivity) (by norm_num)
      linarith only [e1, e3, hPm]
    have a4 : q ^ 4 * (Wm * Wm) ≤ Z := by
      have e2 : q ^ 4 * (Wm * Wm) ≤ q ^ 2 * Wm := by
        have : q ^ 2 ≤ 1 := by nlinarith only [hq1, hq0]
        nlinarith only [mul_nonneg (mul_nonneg hq2.le hWm0.le) (sub_nonneg.mpr hWm1),
          mul_nonneg (mul_nonneg hq2.le (mul_nonneg hWm0.le hWm0.le)) (sub_nonneg.mpr this), hq2, hWm0]
      linarith only [e2, hPm]
    have hsum : (C * L + 1) * q ^ 4 * (Wp * E + Wm * Wm) ≤ (3 * C + 2) * Z := by
      have e : (C * L + 1) * q ^ 4 * (Wp * E + Wm * Wm) =
          C * (L * q ^ 4 * Wp * E) + q ^ 4 * Wp * E + C * (L * q ^ 4 * (Wm * Wm)) + q ^ 4 * (Wm * Wm) := by ring
      rw [e]
      nlinarith only [mul_le_mul_of_nonneg_left a1 hC0.le, mul_le_mul_of_nonneg_left a3 hC0.le, a2, a4]
    calc |dS| * q * |J| ≤ C * C * ((C * L + 1) * q ^ 4 * (Wp * E + Wm * Wm)) := hstep
      _ ≤ C * C * ((3 * C + 2) * Z) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C * C * (3 * C + 2) * Z := by ring
  -- T_O
  have hTO : |Ox * B * Kd| ≤ Cx * C * C * (q ^ 2 * Wm) := by
    rw [abs_mul, abs_mul]
    calc |Ox| * |B| * |Kd| ≤ Cx * (C * q ^ 2) * (C * Wm) :=
          mul_le_mul (mul_le_mul hOx hB (abs_nonneg _) hCx) hK (abs_nonneg _) (by positivity)
      _ = Cx * C * C * (q ^ 2 * Wm) := by ring
  have hTR : |R| ≤ C * Z := hR
  rw [hEe]
  calc |dP * q⁻¹ * I + dS * q * J + Ox * B * Kd + R|
      ≤ |dP * q⁻¹ * I| + |dS * q * J| + |Ox * B * Kd| + |R| := by
        have a := abs_add_le (dP * q⁻¹ * I + dS * q * J + Ox * B * Kd) R
        have b := abs_add_le (dP * q⁻¹ * I + dS * q * J) (Ox * B * Kd)
        have c := abs_add_le (dP * q⁻¹ * I) (dS * q * J)
        linarith only [a, b, c]
    _ ≤ C * C * (q ^ 2 * Wm) + C * C * (3 * C + 2) * Z + Cx * C * C * (q ^ 2 * Wm) + C * Z := by
        gcongr
    _ ≤ (C * C + C * C * (3 * C + 2) + Cx * C * C + C) * Z := by
        have h1 := mul_le_mul_of_nonneg_left hPm (by positivity : 0 ≤ C * C)
        have h2 := mul_le_mul_of_nonneg_left hPm (by positivity : 0 ≤ Cx * C * C)
        nlinarith only [h1, h2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etilde_bound_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_bound_arith

end FormalResearch.ModularBootstrap.FiveTerm
