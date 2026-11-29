/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidCoeffA

/-!
# Middle band, coefficient bounds: abstract curvature-cancellation estimate (`fct:warp-mid`)

Leaf module for `mid_bleistein_coeff_bounds`.  `mid_v1_logJ_cancel` is the abstract form of the
cancellation `v₁ + log J = O(secondary)`: with `A = M + c⁻¹(p₁ - u₁ - w₁)`, `B = M' + c⁻¹(p₂ - u₂ - w₂)`,
`J = √(A/M) √(M'/B)` and `v₁ = -(1/2c)(u₂/M' - u₁/M)` (the primary phase `u = ϑ_{D₀}` cancels
exactly against `v₁`; `w = ϑ_{D₁} + ϑ_{D_α}` is the secondary phase),
`|v₁ + log J| ≤ C_θ τ²/(2c) + W τ⁸/(c m₀) + 2 X²`, `X = B_θ/c + (P₀ + W) τ⁸/(c m₀)`.

Class: proved.
-/

@[expose] public section

namespace FormalResearch.SignUncertainty

/-- Abstract curvature cancellation `v₁ + log J` (see the module docstring). -/
lemma mid_v1_logJ_cancel {c τ M M' m0 Bθ Cθ P0 W p1 p2 u1 u2 w1 w2 : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hm0 : 0 < m0) (hM : m0 * τ ^ 2 ≤ M) (hM' : m0 * τ ≤ M')
    (hp1 : |p1| ≤ Bθ * M) (hp2 : |p2| ≤ Bθ * M')
    (hcurv : |p1 / M - p2 / M'| ≤ Cθ * τ ^ 2)
    (hu1 : |u1| ≤ P0 * τ ^ 10) (hu2 : |u2| ≤ P0 * τ ^ 9)
    (hw1 : |w1| ≤ W * τ ^ 10) (hw2 : |w2| ≤ W * τ ^ 9) (hP0 : 0 ≤ P0) (hW : 0 ≤ W)
    (hX : Bθ / c + (P0 + W) * τ ^ 8 / (c * m0) ≤ 1 / 2) :
    |-(1 / (2 * c)) * (u2 / M' - u1 / M) +
        Real.log (Real.sqrt ((M + c⁻¹ * (p1 - (u1 + w1))) / M) *
          Real.sqrt (M' / (M' + c⁻¹ * (p2 - (u2 + w2)))))| ≤
      Cθ * τ ^ 2 / (2 * c) + W * τ ^ 8 / (c * m0) +
        2 * (Bθ / c + (P0 + W) * τ ^ 8 / (c * m0)) ^ 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM'pos : 0 < M' := lt_of_lt_of_le (by positivity) hM'
  set X : ℝ := Bθ / c + (P0 + W) * τ ^ 8 / (c * m0) with hXdef
  set pp : ℝ := c⁻¹ * (p1 - (u1 + w1)) with hpp
  set qq : ℝ := c⁻¹ * (p2 - (u2 + w2)) with hqq
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  -- bound on `|pp / M|` and `|qq / M'|`
  have hx : |pp / M| ≤ X := by
    have h1 : |p1 / M| ≤ Bθ := by
      rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]; exact hp1
    have h2 : |(u1 + w1) / M| ≤ (P0 + W) * τ ^ 8 / m0 := by
      rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
      have : |u1 + w1| ≤ (P0 + W) * τ ^ 10 := by
        calc |u1 + w1| ≤ |u1| + |w1| := abs_add_le _ _
          _ ≤ P0 * τ ^ 10 + W * τ ^ 10 := add_le_add hu1 hw1
          _ = (P0 + W) * τ ^ 10 := by ring
      calc |u1 + w1| ≤ (P0 + W) * τ ^ 10 := this
        _ = (P0 + W) * τ ^ 8 / m0 * (m0 * τ ^ 2) := by field_simp
        _ ≤ (P0 + W) * τ ^ 8 / m0 * M := by gcongr
    have : pp / M = c⁻¹ * (p1 / M - (u1 + w1) / M) := by rw [hpp]; field_simp
    rw [this, abs_mul, abs_of_pos hc']
    calc c⁻¹ * |p1 / M - (u1 + w1) / M| ≤ c⁻¹ * (Bθ + (P0 + W) * τ ^ 8 / m0) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add h1 h2)
      _ = X := by rw [hXdef]; field_simp
  have hy : |qq / M'| ≤ X := by
    have h1 : |p2 / M'| ≤ Bθ := by
      rw [abs_div, abs_of_pos hM'pos, div_le_iff₀ hM'pos]; exact hp2
    have h2 : |(u2 + w2) / M'| ≤ (P0 + W) * τ ^ 8 / m0 := by
      rw [abs_div, abs_of_pos hM'pos, div_le_iff₀ hM'pos]
      have : |u2 + w2| ≤ (P0 + W) * τ ^ 9 := by
        calc |u2 + w2| ≤ |u2| + |w2| := abs_add_le _ _
          _ ≤ P0 * τ ^ 9 + W * τ ^ 9 := add_le_add hu2 hw2
          _ = (P0 + W) * τ ^ 9 := by ring
      calc |u2 + w2| ≤ (P0 + W) * τ ^ 9 := this
        _ = (P0 + W) * τ ^ 8 / m0 * (m0 * τ) := by field_simp
        _ ≤ (P0 + W) * τ ^ 8 / m0 * M' := by gcongr
    have : qq / M' = c⁻¹ * (p2 / M' - (u2 + w2) / M') := by rw [hqq]; field_simp
    rw [this, abs_mul, abs_of_pos hc']
    calc c⁻¹ * |p2 / M' - (u2 + w2) / M'| ≤ c⁻¹ * (Bθ + (P0 + W) * τ ^ 8 / m0) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add h1 h2)
      _ = X := by rw [hXdef]; field_simp
  have hx2 : |pp / M| ≤ 1 / 2 := hx.trans hX
  have hy2 : |qq / M'| ≤ 1 / 2 := hy.trans hX
  have hcancel := mid_logJ_cancel hMpos hM'pos hx2 hy2
  -- algebraic identity for the main terms
  have hid : -(1 / (2 * c)) * (u2 / M' - u1 / M) + (pp / M - qq / M') / 2 =
      (1 / (2 * c)) * (p1 / M - p2 / M') + (1 / (2 * c)) * (w2 / M' - w1 / M) := by
    rw [hpp, hqq]; field_simp; ring
  have hsec : |(1 / (2 * c)) * (w2 / M' - w1 / M)| ≤ W * τ ^ 8 / (2 * c * m0) * 2 := by
    have e1 : |w1 / M| ≤ W * τ ^ 8 / m0 := by
      rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
      calc |w1| ≤ W * τ ^ 10 := hw1
        _ = W * τ ^ 8 / m0 * (m0 * τ ^ 2) := by field_simp
        _ ≤ W * τ ^ 8 / m0 * M := by gcongr
    have e2 : |w2 / M'| ≤ W * τ ^ 8 / m0 := by
      rw [abs_div, abs_of_pos hM'pos, div_le_iff₀ hM'pos]
      calc |w2| ≤ W * τ ^ 9 := hw2
        _ = W * τ ^ 8 / m0 * (m0 * τ) := by field_simp
        _ ≤ W * τ ^ 8 / m0 * M' := by gcongr
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * c))]
    calc 1 / (2 * c) * |w2 / M' - w1 / M| ≤ 1 / (2 * c) * (W * τ ^ 8 / m0 + W * τ ^ 8 / m0) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add e2 e1)
      _ = W * τ ^ 8 / (2 * c * m0) * 2 := by field_simp; ring
  have hcurv' : |(1 / (2 * c)) * (p1 / M - p2 / M')| ≤ Cθ * τ ^ 2 / (2 * c) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * c))]
    calc 1 / (2 * c) * |p1 / M - p2 / M'| ≤ 1 / (2 * c) * (Cθ * τ ^ 2) := by gcongr
      _ = Cθ * τ ^ 2 / (2 * c) := by field_simp
  have hsq : (pp / M) ^ 2 + (qq / M') ^ 2 ≤ 2 * X ^ 2 := by
    have a1 : (pp / M) ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have a2 : (qq / M') ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith only [a1, a2]
  set Lg := Real.log (Real.sqrt ((M + pp) / M) * Real.sqrt (M' / (M' + qq)))
  have hLg : |Lg - (pp / M - qq / M') / 2| ≤ (pp / M) ^ 2 + (qq / M') ^ 2 := hcancel
  have hfinal : -(1 / (2 * c)) * (u2 / M' - u1 / M) + Lg =
      ((1 / (2 * c)) * (p1 / M - p2 / M') + (1 / (2 * c)) * (w2 / M' - w1 / M)) +
        (Lg - (pp / M - qq / M') / 2) := by linarith only [hid]
  rw [hfinal]
  have hW' : W * τ ^ 8 / (2 * c * m0) * 2 = W * τ ^ 8 / (c * m0) := by field_simp
  calc |((1 / (2 * c)) * (p1 / M - p2 / M') + (1 / (2 * c)) * (w2 / M' - w1 / M)) +
        (Lg - (pp / M - qq / M') / 2)|
      ≤ |(1 / (2 * c)) * (p1 / M - p2 / M')| + |(1 / (2 * c)) * (w2 / M' - w1 / M)| +
        |Lg - (pp / M - qq / M') / 2| := by
        refine (abs_add_le _ _).trans ?_
        gcongr; exact abs_add_le _ _
    _ ≤ Cθ * τ ^ 2 / (2 * c) + W * τ ^ 8 / (c * m0) + 2 * X ^ 2 := by
        rw [← hW'] ; linarith only [hcurv', hsec, hLg, hsq]

/-- info: 'FormalResearch.SignUncertainty.mid_v1_logJ_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_v1_logJ_cancel

end FormalResearch.SignUncertainty
