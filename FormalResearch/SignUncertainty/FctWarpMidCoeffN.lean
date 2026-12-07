/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidCoeffB

/-!
# Middle band, coefficient bounds: numerics of the cancellation estimate (`fct:warp-mid`)

Pure-real leaf lemma for `mid_bleistein_coeff_bounds`.  With `c⁻¹ = τ₁⁴`, `0 < τ ≤ 2τ₁`, `τ² ≤ 4L`,
`N = C_b1 τ₁ + K₄ C_m1 τ₁³ + C_a |α|`, `P₀ = (C_b0 + K₄ C_m0 τ₁²)/τ₁⁹`, `W = N/τ₁⁹`, the right-hand side
`C_θ τ²/(2c) + W τ⁸/(c m₀) + 2 X²` of `mid_v1_logJ_cancel` is at most
`(16 C_b1/m₀ + τ₁ K_s) τ⁴ + 2 C_θ L τ₁⁴ + 4 B_θ² τ₁⁸`, where the `K₄`-free coefficient of `τ⁴` is
`16 C_b1/m₀`, and `K_s` depends on `K₄` through `P_max`.

Class: proved.
-/

@[expose] public section

namespace FormalResearch.SignUncertainty

lemma mid_F_numeric {τ₁ τ c m0 Cθ Bθ Cb0 Cm0 Ca Cb1 Cm1 K4 α L : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁1 : τ₁ ≤ 1) (hc : 0 < c) (hcτ : τ₁ ^ 4 * c = 1) (hτ : 0 < τ)
    (hτ2 : τ ≤ 2 * τ₁) (hτL : τ ^ 2 ≤ 4 * L) (hm0 : 0 < m0) (hCθ : 0 ≤ Cθ) (_hBθ : 0 ≤ Bθ)
    (hCb0 : 0 ≤ Cb0) (hCm0 : 0 ≤ Cm0) (hCa : 0 ≤ Ca) (hCb1 : 0 ≤ Cb1) (hCm1 : 0 ≤ Cm1)
    (hK4 : 0 ≤ K4) (hα : |α| ≤ τ₁ ^ 2) :
    Cθ * τ ^ 2 / (2 * c) +
        ((Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9) * τ ^ 8 / (c * m0) +
        2 * (Bθ / c + ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 +
          (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9) * τ ^ 8 / (c * m0)) ^ 2 ≤
      (16 * Cb1 / m0 + τ₁ * ((16 / m0) * (K4 * Cm1 + Ca) +
        16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2)) * τ ^ 4 +
        2 * Cθ * L * τ₁ ^ 4 + 4 * Bθ ^ 2 * τ₁ ^ 8 := by
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    rw [inv_eq_iff_eq_inv]; field_simp [hc.ne'] at hcτ ⊢; linarith only [hcτ]
  have hc_eq : c = (τ₁ ^ 4)⁻¹ := by rw [← hcinv, inv_inv]
  have hτ₁4 : 0 < τ₁ ^ 4 := by positivity
  have hτ₁9 : 0 < τ₁ ^ 9 := by positivity
  set N : ℝ := Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α| with hN
  set Ph : ℝ := Cb0 + K4 * Cm0 * τ₁ ^ 2 + N with hPh
  have hN0 : 0 ≤ N := by positivity
  have hPh0 : 0 ≤ Ph := by positivity
  have hτ4 : τ ^ 4 ≤ 16 * τ₁ ^ 4 := by
    have := pow_le_pow_left₀ hτ.le hτ2 4
    nlinarith only [this]
  have hτ8 : τ ^ 8 ≤ 16 * τ₁ ^ 4 * τ ^ 4 := by
    have : τ ^ 8 = τ ^ 4 * τ ^ 4 := by ring
    rw [this]; nlinarith only [hτ4, pow_pos hτ 4]
  have hτ12 : τ ^ 12 ≤ 4096 * τ₁ ^ 12 := by
    have := pow_le_pow_left₀ hτ.le hτ2 12
    nlinarith only [this]
  -- the three terms
  have T1 : Cθ * τ ^ 2 / (2 * c) ≤ 2 * Cθ * L * τ₁ ^ 4 := by
    rw [div_eq_mul_inv, mul_inv, hcinv]
    have : Cθ * τ ^ 2 * ((2 : ℝ)⁻¹ * τ₁ ^ 4) = (Cθ * τ ^ 2) * τ₁ ^ 4 / 2 := by ring
    rw [this]
    have h1 : Cθ * τ ^ 2 ≤ Cθ * (4 * L) := mul_le_mul_of_nonneg_left hτL hCθ
    have h2 : (Cθ * τ ^ 2) * τ₁ ^ 4 ≤ (Cθ * (4 * L)) * τ₁ ^ 4 := mul_le_mul_of_nonneg_right h1 hτ₁4.le
    nlinarith only [h2]
  have hNτ : N / τ₁ ≤ Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁ := by
    have h1 : Ca * |α| / τ₁ ≤ Ca * τ₁ := by
      rw [div_le_iff₀ hτ₁]
      have : Ca * |α| ≤ Ca * τ₁ ^ 2 := mul_le_mul_of_nonneg_left hα hCa
      nlinarith only [this]
    have : N / τ₁ = Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * |α| / τ₁ := by
      rw [hN]; field_simp
    rw [this]; linarith only [h1]
  have T2 : (N / τ₁ ^ 9) * τ ^ 8 / (c * m0) ≤
      (16 / m0) * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * τ ^ 4 := by
    have e1 : (N / τ₁ ^ 9) * τ ^ 8 / (c * m0) = N * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0) := by
      rw [hc_eq]; field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have h1 : N * τ ^ 8 * τ₁ ^ 4 ≤ N * (16 * τ₁ ^ 4 * τ ^ 4) * τ₁ ^ 4 := by
      gcongr
    have h2 : N ≤ τ₁ * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) := by
      have := (div_le_iff₀ hτ₁).mp hNτ
      linarith only [this]
    have h3 : N * (16 * τ₁ ^ 4 * τ ^ 4) * τ₁ ^ 4 ≤
        τ₁ * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * (16 * τ₁ ^ 4 * τ ^ 4) * τ₁ ^ 4 := by
      gcongr
    calc N * τ ^ 8 * τ₁ ^ 4 ≤ _ := h1.trans h3
      _ = 16 / m0 * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * τ ^ 4 * (τ₁ ^ 9 * m0) := by
          field_simp
  -- `X ≤ ` and its square
  have hX2 : ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 + N / τ₁ ^ 9) * τ ^ 8 / (c * m0) =
      Ph * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0) := by
    rw [hc_eq, hPh]; field_simp
  have hsq : (Ph * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0)) ^ 2 ≤ 4096 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 := by
    have e : (Ph * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0)) ^ 2 =
        Ph ^ 2 * τ ^ 4 * τ ^ 12 / (τ₁ ^ 10 * m0 ^ 2) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Ph ^ 2 * τ ^ 4 * τ ^ 12 ≤ Ph ^ 2 * τ ^ 4 * (4096 * τ₁ ^ 12) := by gcongr
    calc Ph ^ 2 * τ ^ 4 * τ ^ 12 * m0 ^ 2 ≤ Ph ^ 2 * τ ^ 4 * (4096 * τ₁ ^ 12) * m0 ^ 2 := by gcongr
      _ = 4096 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 * (τ₁ ^ 10 * m0 ^ 2) := by ring
  have hX_le : 2 * (Bθ / c + ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 + N / τ₁ ^ 9) * τ ^ 8 / (c * m0)) ^ 2 ≤
      4 * Bθ ^ 2 * τ₁ ^ 8 + 16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 := by
    rw [hX2]
    have hB : Bθ / c = Bθ * τ₁ ^ 4 := by rw [div_eq_mul_inv, hcinv]
    rw [hB]
    set Y := Ph * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0)
    have e1 : 2 * (Bθ * τ₁ ^ 4 + Y) ^ 2 ≤ 4 * (Bθ * τ₁ ^ 4) ^ 2 + 4 * Y ^ 2 := by
      nlinarith only [sq_nonneg (Bθ * τ₁ ^ 4 - Y)]
    have e2 : 4 * Y ^ 2 ≤ 16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 := by
      have h4 : 16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 = 4 * (4096 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2) := by
        ring
      rw [h4]; linarith only [hsq]
    have e3 : 4 * (Bθ * τ₁ ^ 4) ^ 2 = 4 * Bθ ^ 2 * τ₁ ^ 8 := by ring
    linarith only [e1, e2, e3]
  -- bound `Ph ≤ Pmax`
  have hPhmax : Ph ≤ Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca := by
    have h1 : K4 * Cm0 * τ₁ ^ 2 ≤ K4 * Cm0 := by
      have : τ₁ ^ 2 ≤ 1 := by nlinarith only [hτ₁, hτ₁1]
      nlinarith only [mul_nonneg hK4 hCm0, this]
    have h2 : Cb1 * τ₁ ≤ Cb1 := by nlinarith only [hCb1, hτ₁1]
    have h3 : K4 * Cm1 * τ₁ ^ 3 ≤ K4 * Cm1 := by
      have : τ₁ ^ 3 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
      nlinarith only [mul_nonneg hK4 hCm1, this]
    have h4 : Ca * |α| ≤ Ca := by
      have : |α| ≤ 1 := hα.trans (by nlinarith only [hτ₁, hτ₁1])
      nlinarith only [hCa, this]
    rw [hPh, hN]; linarith only [h1, h2, h3, h4]
  have hPhsq : Ph ^ 2 ≤ (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 :=
    pow_le_pow_left₀ hPh0 hPhmax 2
  -- assemble
  have hτ₁2 : τ₁ ^ 2 ≤ τ₁ := by nlinarith only [hτ₁, hτ₁1]
  have hτ4n : 0 ≤ τ ^ 4 := by positivity
  have hsum :
      (16 / m0) * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * τ ^ 4 +
        16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 ≤
      (16 * Cb1 / m0 + τ₁ * ((16 / m0) * (K4 * Cm1 + Ca) +
        16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2)) * τ ^ 4 := by
    have e1 : (16 / m0) * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) =
        16 * Cb1 / m0 + (16 / m0) * (K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) := by ring
    have h1 : (16 / m0) * (K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) ≤ τ₁ * ((16 / m0) * (K4 * Cm1 + Ca)) := by
      have : K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁ ≤ τ₁ * (K4 * Cm1 + Ca) := by
        nlinarith only [mul_nonneg hK4 hCm1, hτ₁2, hCa, hτ₁]
      have h16 : 0 ≤ 16 / m0 := by positivity
      calc (16 / m0) * (K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) ≤ (16 / m0) * (τ₁ * (K4 * Cm1 + Ca)) :=
            mul_le_mul_of_nonneg_left this h16
        _ = τ₁ * ((16 / m0) * (K4 * Cm1 + Ca)) := by ring
    have h2 : 16384 * Ph ^ 2 * τ₁ ^ 2 / m0 ^ 2 ≤
        τ₁ * (16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2) := by
      have hm02 : 0 < m0 ^ 2 := by positivity
      rw [div_le_iff₀ hm02]
      have : 16384 * Ph ^ 2 * τ₁ ^ 2 ≤ τ₁ * (16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2) := by
        have a1 : Ph ^ 2 * τ₁ ^ 2 ≤ Ph ^ 2 * τ₁ := mul_le_mul_of_nonneg_left hτ₁2 (sq_nonneg Ph)
        have a2 : Ph ^ 2 * τ₁ ≤ (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 * τ₁ :=
          mul_le_mul_of_nonneg_right hPhsq hτ₁.le
        nlinarith only [a1, a2]
      calc 16384 * Ph ^ 2 * τ₁ ^ 2 ≤ _ := this
        _ = τ₁ * (16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2) * m0 ^ 2 := by
          field_simp
    have h2' : 16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 ≤
        τ₁ * (16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2) * τ ^ 4 := by
      have : 16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2 = (16384 * Ph ^ 2 * τ₁ ^ 2 / m0 ^ 2) * τ ^ 4 := by
        ring
      rw [this]; exact mul_le_mul_of_nonneg_right h2 hτ4n
    have h1' := mul_le_mul_of_nonneg_right h1 hτ4n
    have e1' : (16 / m0) * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * τ ^ 4 =
        16 * Cb1 / m0 * τ ^ 4 + (16 / m0) * (K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * τ ^ 4 := by ring
    have e2' : (16 * Cb1 / m0 + τ₁ * ((16 / m0) * (K4 * Cm1 + Ca) +
        16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2)) * τ ^ 4 =
        16 * Cb1 / m0 * τ ^ 4 + τ₁ * ((16 / m0) * (K4 * Cm1 + Ca)) * τ ^ 4 +
          τ₁ * (16384 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) ^ 2 / m0 ^ 2) * τ ^ 4 := by ring
    rw [e2']
    linarith only [e1', h1', h2']
  calc _ ≤ 2 * Cθ * L * τ₁ ^ 4 + (16 / m0) * (Cb1 + K4 * Cm1 * τ₁ ^ 2 + Ca * τ₁) * τ ^ 4 +
        (4 * Bθ ^ 2 * τ₁ ^ 8 + 16384 * Ph ^ 2 * τ₁ ^ 2 * τ ^ 4 / m0 ^ 2) := by
        linarith only [T1, T2, hX_le]
    _ ≤ _ := by linarith only [hsum]

/-- `X ≤ B_θ τ₁⁴ + 256 P_max τ₁³ / m₀` for the quantity `X` of `mid_v1_logJ_cancel`. -/
lemma mid_X_le {τ₁ τ c m0 Bθ Cb0 Cm0 Ca Cb1 Cm1 K4 α : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁1 : τ₁ ≤ 1) (hc : 0 < c) (hcτ : τ₁ ^ 4 * c = 1) (hτ : 0 < τ)
    (hτ2 : τ ≤ 2 * τ₁) (hm0 : 0 < m0) (_hBθ : 0 ≤ Bθ)
    (hCb0 : 0 ≤ Cb0) (hCm0 : 0 ≤ Cm0) (hCa : 0 ≤ Ca) (hCb1 : 0 ≤ Cb1) (hCm1 : 0 ≤ Cm1)
    (hK4 : 0 ≤ K4) (hα : |α| ≤ τ₁ ^ 2) :
    Bθ / c + ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 +
          (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9) * τ ^ 8 / (c * m0) ≤
      Bθ * τ₁ ^ 4 + 256 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) * τ₁ ^ 3 / m0 := by
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    rw [inv_eq_iff_eq_inv]; field_simp [hc.ne'] at hcτ ⊢; linarith only [hcτ]
  have hc_eq : c = (τ₁ ^ 4)⁻¹ := by rw [← hcinv, inv_inv]
  have hτ₁9 : 0 < τ₁ ^ 9 := by positivity
  have hτ8 : τ ^ 8 ≤ 256 * τ₁ ^ 8 := by
    have := pow_le_pow_left₀ hτ.le hτ2 8
    nlinarith only [this]
  set N : ℝ := Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α| with hN
  set Ph : ℝ := Cb0 + K4 * Cm0 * τ₁ ^ 2 + N with hPh
  have hPhmax : Ph ≤ Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca := by
    have h1 : K4 * Cm0 * τ₁ ^ 2 ≤ K4 * Cm0 := by
      have : τ₁ ^ 2 ≤ 1 := by nlinarith only [hτ₁, hτ₁1]
      nlinarith only [mul_nonneg hK4 hCm0, this]
    have h2 : Cb1 * τ₁ ≤ Cb1 := by nlinarith only [hCb1, hτ₁1]
    have h3 : K4 * Cm1 * τ₁ ^ 3 ≤ K4 * Cm1 := by
      have : τ₁ ^ 3 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
      nlinarith only [mul_nonneg hK4 hCm1, this]
    have h4 : Ca * |α| ≤ Ca := by
      have : |α| ≤ 1 := hα.trans (by nlinarith only [hτ₁, hτ₁1])
      nlinarith only [hCa, this]
    rw [hPh, hN]; linarith only [h1, h2, h3, h4]
  have hPh0 : 0 ≤ Ph := by positivity
  have hX2 : ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 + N / τ₁ ^ 9) * τ ^ 8 / (c * m0) =
      Ph * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0) := by
    rw [hc_eq, hPh]; field_simp
  rw [hX2, div_eq_mul_inv Bθ c, hcinv]
  have : Ph * τ ^ 8 * τ₁ ^ 4 / (τ₁ ^ 9 * m0) ≤
      256 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) * τ₁ ^ 3 / m0 := by
    rw [div_le_div_iff₀ (by positivity) hm0]
    have h1 : Ph * τ ^ 8 ≤ (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) * (256 * τ₁ ^ 8) :=
      mul_le_mul hPhmax hτ8 (by positivity) (by positivity)
    calc Ph * τ ^ 8 * τ₁ ^ 4 * m0 ≤ (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) * (256 * τ₁ ^ 8) * τ₁ ^ 4 * m0 := by
          gcongr
      _ = 256 * (Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca) * τ₁ ^ 3 * (τ₁ ^ 9 * m0) := by ring
  linarith only [this]

/-- Band numerics: with `r = c^{-1/3}` (so `c⁻¹ = r³`, `c^{-2/3} = r²`) and `L ≥ 900 r²`:
`√L / c ≤ c^{-2/3} L / 30` and `c⁻² ≤ c^{-2/3} L / 900`. -/
lemma mid_band_numeric {r L : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hL : 900 * r ^ 2 ≤ L) :
    Real.sqrt L * r ^ 3 ≤ r ^ 2 * L / 30 ∧ r ^ 6 ≤ r ^ 2 * L / 900 := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hs : 30 * r ≤ Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le; nlinarith only [hL]
  have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
  constructor
  · have : r ^ 2 * L / 30 = r ^ 2 * (Real.sqrt L * Real.sqrt L) / 30 := by rw [hss]
    rw [this]
    have h1 : r * (30 * r) ≤ r * Real.sqrt L := mul_le_mul_of_nonneg_left hs hr.le
    nlinarith only [h1, Real.sqrt_nonneg L, hr, mul_pos hr hr, mul_nonneg (Real.sqrt_nonneg L) (pow_pos hr 2).le]
  · have h4 : r ^ 6 ≤ r ^ 4 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
    have : r ^ 2 * (900 * r ^ 2) ≤ r ^ 2 * L := mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith only [h4, this]

/-- info: 'FormalResearch.SignUncertainty.mid_F_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_F_numeric

end FormalResearch.SignUncertainty
