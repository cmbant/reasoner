module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FIVE-U package E6, step S1h: the algebra of the height comparison (Lemma C12 (1))

`height_alg`: in the middle band `K_1 < k ≤ N_split` the pair height of `cts:design`,
`cosh(2πη_k) - 1 = Υ (R Θ - q + C_I R Θ S_1 + C_I S_2)`, dominates `R/(1+ε) + C_buf R ℓ` (`ℓ = c^{-1} log c`,
the `cosh(2πη_II) - 1` of Region II evaluated at the same point) once `Υ ≥ (1-η)/(1+ε)`, `Θ ≥ 1-θ`, `|q| ≤ θ' R`, `S_1 ≥ ℓ` and
`η, θ, θ' ≤ ℓ/8`, `C_I ≥ 2C_buf + 8`, `C_I ℓ ≤ 1`.  Pure real arithmetic.  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma height_alg {R Υ ε η Θ q CI Cb ℓ S1 S2 θ θ' : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) (hCb : 1 ≤ Cb)
    (hCI : 2 * Cb + 8 ≤ CI) (hCIℓ : CI * ℓ ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hΥ : (1 - η) / (1 + ε) ≤ Υ) (hη0 : 0 ≤ η) (hηℓ : η ≤ ℓ / 8) (hΘ : 1 - θ ≤ Θ) (hθ0 : 0 ≤ θ)
    (hθℓ : θ ≤ ℓ / 8) (hq : |q| ≤ θ' * R) (hθ'0 : 0 ≤ θ') (hθ'ℓ : θ' ≤ ℓ / 8) (hS1 : ℓ ≤ S1)
    (hS2 : 0 ≤ S2) :
    R / (1 + ε) + Cb * R * ℓ ≤ Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) := by
  have hCI0 : 10 ≤ CI := by linarith
  have hℓ1 : ℓ ≤ 1 / 10 := by nlinarith only [hCIℓ, hCI0, hℓ]
  have hθ1 : θ ≤ 1 / 80 := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have hCI' : 0 ≤ CI := by linarith
  have hq' := (abs_le.mp hq).2
  -- the bracket
  have hB : R * ((1 - θ) * (1 + CI * ℓ) - θ') ≤ R * Θ - q + CI * R * Θ * S1 + CI * S2 := by
    have h1 : (1 - θ) * (1 + CI * ℓ) ≤ Θ * (1 + CI * ℓ) :=
      mul_le_mul_of_nonneg_right hΘ (by positivity)
    have h2 : CI * R * Θ * ℓ ≤ CI * R * Θ * S1 := by gcongr
    have h3 : 0 ≤ CI * S2 := by positivity
    have h1' := mul_le_mul_of_nonneg_left h1 hR.le
    nlinarith only [h1', h2, h3, hq']
  set X : ℝ := (1 - θ) * (1 + CI * ℓ) - θ' with hX
  have hX1 : 1 + CI * ℓ * (1 - θ) - θ - θ' ≤ X := by rw [hX]; nlinarith only [hCI', hℓ]
  have hX2 : X ≤ 2 := by
    rw [hX]; nlinarith only [hθ0, hθ'0, hCIℓ, hθ1]
  have hXpos : 0 < X := by
    have : 0 < 1 + CI * ℓ * (1 - θ) - θ - θ' := by
      have : 0 ≤ CI * ℓ * (1 - θ) := by
        have : 0 ≤ 1 - θ := by linarith
        positivity
      linarith
    linarith
  have hBpos : 0 ≤ R * X := by positivity
  have h1 : (1 - η) / (1 + ε) * (R * X) ≤ Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) := by
    calc (1 - η) / (1 + ε) * (R * X) ≤ Υ * (R * X) := mul_le_mul_of_nonneg_right hΥ hBpos
      _ ≤ Υ * (R * Θ - q + CI * R * Θ * S1 + CI * S2) := by
        refine mul_le_mul_of_nonneg_left hB ?_
        have : 0 ≤ (1 - η) / (1 + ε) := div_nonneg (by linarith) (by linarith)
        exact this.trans hΥ
  refine le_trans ?_ h1
  have hε1' : 0 < 1 + ε := by linarith
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have e : (1 - η) * (R * X) / (1 + ε) - (R / (1 + ε) + Cb * R * ℓ) =
      R * ((1 - η) * X - 1 - Cb * ℓ * (1 + ε)) / (1 + ε) := by
    field_simp
    ring
  rw [e]
  apply div_nonneg _ hε1'.le
  apply mul_nonneg hR.le
  have h2 : (1 - η) * X ≥ X - 2 * η := by nlinarith only [hη0, hX2, hXpos]
  have h3 : Cb * ℓ * (1 + ε) ≤ Cb * ℓ * (3 / 2) := by
    have : 0 ≤ Cb * ℓ := by positivity
    nlinarith only [this, hε1]
  have h4 : CI * ℓ * (1 - θ) ≥ (79 / 80) * (CI * ℓ) := by
    have : 0 ≤ CI * ℓ := by positivity
    nlinarith only [this, hθ1]
  have h5 : 2 * Cb * ℓ + 8 * ℓ ≤ CI * ℓ := by nlinarith only [hCI, hℓ]
  nlinarith only [h2, h3, h4, h5, hX1, hηℓ, hθℓ, hθ'ℓ, hℓ, hCb]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
