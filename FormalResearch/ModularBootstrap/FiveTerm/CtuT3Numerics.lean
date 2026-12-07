module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `ctu:tip-kernel` (3): the size of the error bracket (piece 6c)

`bracket_bound`: the bracket of `CtuT3Core.core_finite_part` is `O(c̃^{-4/3} log c̃)` for the scalings of the paper
(`u = c̃^{-1/3}`: `B ≲ u⁴`, `ε₀ ≲ u`, `ε₁ ≲ u³`, `√b ≍ u⁻¹`, `1/(κT)² ≲ u⁴`, `|Ā₁| ≲ u²`).  Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Numerics

lemma bracket_bound {β γ δ η σ₁ σ₂ Λ lΛ u ℓt B ε₀ ε₁ a0 a1 lb s A2 r2 r32 r12 ib : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hσ₁ : 0 < σ₁) (hσ₂ : 0 ≤ σ₂) (hΛ : 0 < Λ)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hℓt : 0 ≤ ℓt)
    (hB0 : 0 ≤ B) (hB : B ≤ β * u ^ 4) (hε0n : 0 ≤ ε₀) (hε0 : ε₀ ≤ γ * u) (hε1n : 0 ≤ ε₁) (hε1 : ε₁ ≤ δ * u ^ 3)
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ η * u ^ 2) (hs0 : 0 ≤ s) (hsσ : s * u ≤ σ₂) (hlb : lb ≤ lΛ + 2 * ℓt)
    (hA2 : 0 ≤ A2) (hA2' : A2 ≤ u ^ 4 / Λ ^ 2) (hr2n : 0 ≤ r2) (hr2 : r2 ≤ u ^ 4 / σ₁ ^ 4)
    (hr32n : 0 ≤ r32) (hr32 : r32 ≤ u ^ 3 / σ₁ ^ 3) (hr12n : 0 ≤ r12) (hr12 : r12 ≤ u / σ₁)
    (hibn : 0 ≤ ib) (hib : ib ≤ u ^ 2 / σ₁ ^ 2) :
    B * (1 + lb + ε₀ * s) + |a0| * (r2 + ε₀ * r32 + A2) + |a1| * (ib + ε₀ * r12 + ε₁ * (1 + s) + A2) ≤
      (β * (3 + |lΛ| + γ * σ₂) + (1 / σ₁ ^ 4 + γ / σ₁ ^ 3 + 1 / Λ ^ 2) +
        η * (1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2)) * (u ^ 4 * (1 + ℓt)) := by
  have hu4 : 0 < u ^ 4 := by positivity
  have hL : 1 ≤ 1 + ℓt := by linarith
  have hεs : ε₀ * s ≤ γ * σ₂ := by
    calc ε₀ * s ≤ (γ * u) * s := mul_le_mul_of_nonneg_right hε0 hs0
      _ = γ * (s * u) := by ring
      _ ≤ γ * σ₂ := mul_le_mul_of_nonneg_left hsσ hγ
  have hε1s : ε₁ * s ≤ δ * σ₂ * u ^ 2 := by
    calc ε₁ * s ≤ (δ * u ^ 3) * s := mul_le_mul_of_nonneg_right hε1 hs0
      _ = δ * u ^ 2 * (s * u) := by ring
      _ ≤ δ * u ^ 2 * σ₂ := mul_le_mul_of_nonneg_left hsσ (by positivity)
      _ = δ * σ₂ * u ^ 2 := by ring
  -- first term
  have hT1 : B * (1 + lb + ε₀ * s) ≤ β * (3 + |lΛ| + γ * σ₂) * (u ^ 4 * (1 + ℓt)) := by
    have h1 : 1 + lb + ε₀ * s ≤ (3 + |lΛ| + γ * σ₂) * (1 + ℓt) := by
      have := le_abs_self lΛ
      have h0 : 0 ≤ γ * σ₂ := by positivity
      nlinarith only [hlb, hεs, this, hℓt, abs_nonneg lΛ, h0]
    calc B * (1 + lb + ε₀ * s) ≤ B * ((3 + |lΛ| + γ * σ₂) * (1 + ℓt)) := mul_le_mul_of_nonneg_left h1 hB0
      _ ≤ (β * u ^ 4) * ((3 + |lΛ| + γ * σ₂) * (1 + ℓt)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring
  -- second term
  have hT2 : |a0| * (r2 + ε₀ * r32 + A2) ≤ (1 / σ₁ ^ 4 + γ / σ₁ ^ 3 + 1 / Λ ^ 2) * (u ^ 4 * (1 + ℓt)) := by
    have h1 : r2 + ε₀ * r32 + A2 ≤ (1 / σ₁ ^ 4 + γ / σ₁ ^ 3 + 1 / Λ ^ 2) * u ^ 4 := by
      have e1 : ε₀ * r32 ≤ (γ * u) * (u ^ 3 / σ₁ ^ 3) :=
        mul_le_mul hε0 hr32 hr32n (by positivity)
      have e2 : (γ * u) * (u ^ 3 / σ₁ ^ 3) = γ / σ₁ ^ 3 * u ^ 4 := by ring
      have e3 : u ^ 4 / σ₁ ^ 4 = 1 / σ₁ ^ 4 * u ^ 4 := by ring
      have e4 : u ^ 4 / Λ ^ 2 = 1 / Λ ^ 2 * u ^ 4 := by ring
      nlinarith only [hr2, hA2', e1, e2, e3, e4]
    have h0 : 0 ≤ 1 / σ₁ ^ 4 + γ / σ₁ ^ 3 + 1 / Λ ^ 2 := by positivity
    calc |a0| * (r2 + ε₀ * r32 + A2) ≤ 1 * ((1 / σ₁ ^ 4 + γ / σ₁ ^ 3 + 1 / Λ ^ 2) * u ^ 4) :=
          mul_le_mul ha0 h1 (by positivity) zero_le_one
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg h0 hu4.le) hℓt]
  -- third term
  have hT3 : |a1| * (ib + ε₀ * r12 + ε₁ * (1 + s) + A2) ≤
      η * (1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2) * (u ^ 4 * (1 + ℓt)) := by
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
    have hu4' : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
    have h1 : ib + ε₀ * r12 + ε₁ * (1 + s) + A2 ≤ (1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2) * u ^ 2 := by
      have e1 : ε₀ * r12 ≤ (γ * u) * (u / σ₁) := mul_le_mul hε0 hr12 hr12n (by positivity)
      have e2 : (γ * u) * (u / σ₁) = γ / σ₁ * u ^ 2 := by ring
      have e3 : ε₁ * (1 + s) = ε₁ + ε₁ * s := by ring
      have e4 : ε₁ ≤ δ * u ^ 2 := hε1.trans (mul_le_mul_of_nonneg_left hu3 hδ)
      have e5 : u ^ 2 / σ₁ ^ 2 = 1 / σ₁ ^ 2 * u ^ 2 := by ring
      have e6 : u ^ 4 / Λ ^ 2 ≤ 1 / Λ ^ 2 * u ^ 2 := by
        have : u ^ 4 / Λ ^ 2 = 1 / Λ ^ 2 * u ^ 4 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hu4' (by positivity)
      nlinarith only [hib, hA2', e1, e2, e3, e4, e5, e6, hε1s]
    have h0 : 0 ≤ 1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2 := by positivity
    calc |a1| * (ib + ε₀ * r12 + ε₁ * (1 + s) + A2)
        ≤ (η * u ^ 2) * ((1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2) * u ^ 2) :=
          mul_le_mul ha1 h1 (by positivity) (by positivity)
      _ = η * (1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2) * u ^ 4 := by ring
      _ ≤ _ := by
          have : 0 ≤ η * (1 / σ₁ ^ 2 + γ / σ₁ + δ + δ * σ₂ + 1 / Λ ^ 2) * u ^ 4 := by positivity
          nlinarith only [mul_nonneg this hℓt]
  nlinarith only [hT1, hT2, hT3]

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Numerics
