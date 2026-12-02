module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget1

/-! # A5 assembly: size of the `fp_instance` budget

With `t = c^{1/3}`, `ℓ = log c ∈ [1, t]`, `s' ≤ σ₀/t²`, `δ = K_δ ℓ/t³`, `η = K_η ℓ/t³`, `p₁ = C_sb/t` and `W ∈ [w t², 7 t²]`: the budget of `fp_instance` is `≤ K_b ℓ / t⁴`.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget2

open UpperA5FPBudget1

theorem rpow_half {W : ℝ} (hW : 0 < W) : W ^ (-(1 / 2) : ℝ) = (√W)⁻¹ := by
  rw [Real.rpow_neg hW.le, ← Real.sqrt_eq_rpow]

theorem tail5 {c0 t ℓ : ℝ} (h0 : 0 ≤ c0) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) : c0 / t ^ 5 ≤ c0 * ℓ / t ^ 4 := by
  have ht0 : 0 < t := by linarith only [ht]
  calc c0 / t ^ 5 ≤ c0 / t ^ 4 := div_le_div_of_nonneg_left h0 (by positivity) (pow_le_pow_right₀ ht (by norm_num))
    _ ≤ c0 * ℓ / t ^ 4 := div_le_div_of_nonneg_right (by nlinarith only [h0, hℓ]) (by positivity)

theorem fp_budget {a L σ0 Kδ Kη Csb wlo : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L) (hσ : 0 ≤ σ0) (hKδ : 0 ≤ Kδ) (hKη : 0 ≤ Kη)
    (hCsb : 0 ≤ Csb) (hw : 0 < wlo) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ {t ℓ W s' δ η sb : ℝ}, 1 ≤ t → 1 ≤ ℓ → ℓ ≤ t → 0 ≤ s' → s' ≤ σ0 / t ^ 2 → δ = Kδ * ℓ / t ^ 3 →
      η = Kη * ℓ / t ^ 3 → sb = Csb / t → wlo * t ^ 2 ≤ W → W ≤ 7 * t ^ 2 → 0 < W →
      2 * a * (55 * L ^ 2 * s' ^ 2) + 2 * a * (30 * L ^ 3 * s' ^ 2) + 2 * a * (15 * L ^ 3 * δ * s') * Real.sqrt W +
        η * (4 * sb) + 2 / 3 * (a * (4 * L ^ 3 * s')) * W ^ (-(3 / 2) : ℝ) +
        2 * (a * (15 * L ^ 3 * s' ^ 2)) * W ^ (-(1 / 2) : ℝ) ≤ Kb * ℓ / t ^ 4 := by
  set wq : ℝ := √wlo with hwq
  have hwq0 : 0 < wq := Real.sqrt_pos.mpr hw
  have hL0 : 0 ≤ L := by linarith only [hL]
  refine ⟨110 * a * L ^ 2 * σ0 ^ 2 + 60 * a * L ^ 3 * σ0 ^ 2 + 90 * a * L ^ 3 * Kδ * σ0 + 4 * Kη * Csb +
    8 / 3 * a * L ^ 3 * σ0 / (wlo * wq) + 30 * a * L ^ 3 * σ0 ^ 2 / wq, by positivity, ?_⟩
  intro t ℓ W s' δ η sb ht hℓ hℓt hs0 hs hδ hη hsb hWlo hWhi hW0
  have ht0 : 0 < t := by linarith only [ht]
  have ht4 : 0 < t ^ 4 := by positivity
  set q : ℝ := √W with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hW0
  have hq2 : q * q = W := Real.mul_self_sqrt hW0.le
  have hqhi : q ≤ 3 * t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [hq2, hWhi, ht0]
  have hqlo : wq * t ≤ q := by
    refine le_of_sq_le_sq ?_ hq0.le
    have : wq * wq = wlo := Real.mul_self_sqrt hw.le
    nlinarith only [hq2, hWlo, this, ht0]
  rw [rpow_three_half hW0, rpow_half hW0, ← hq]
  have hs2 : s' ^ 2 ≤ σ0 ^ 2 / t ^ 4 := by
    have := pow_le_pow_left₀ hs0 hs 2
    calc s' ^ 2 ≤ (σ0 / t ^ 2) ^ 2 := this
      _ = _ := by field_simp
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  -- the six terms
  have A1 : 2 * a * (55 * L ^ 2 * s' ^ 2) ≤ 110 * a * L ^ 2 * σ0 ^ 2 * ℓ / t ^ 4 := by
    have h1 : 2 * a * (55 * L ^ 2 * s' ^ 2) ≤ 110 * a * L ^ 2 * (σ0 ^ 2 / t ^ 4) := by
      have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 110 * a * L ^ 2 by positivity)
      nlinarith only [this]
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ ht4 ht4]
    have : 0 ≤ 110 * a * L ^ 2 * σ0 ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hℓ this, ht4]
  have A2 : 2 * a * (30 * L ^ 3 * s' ^ 2) ≤ 60 * a * L ^ 3 * σ0 ^ 2 * ℓ / t ^ 4 := by
    have h1 : 2 * a * (30 * L ^ 3 * s' ^ 2) ≤ 60 * a * L ^ 3 * (σ0 ^ 2 / t ^ 4) := by
      have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 60 * a * L ^ 3 by positivity)
      nlinarith only [this]
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ ht4 ht4]
    have : 0 ≤ 60 * a * L ^ 3 * σ0 ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hℓ this, ht4]
  have A3 : 2 * a * (15 * L ^ 3 * δ * s') * q ≤ 90 * a * L ^ 3 * Kδ * σ0 * ℓ / t ^ 4 := by
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    have h1 : δ * s' ≤ Kδ * ℓ / t ^ 3 * (σ0 / t ^ 2) := mul_le_mul (le_of_eq hδ) hs hs0 (by positivity)
    have h2 : 2 * a * (15 * L ^ 3 * δ * s') * q ≤ 30 * a * L ^ 3 * (Kδ * ℓ / t ^ 3 * (σ0 / t ^ 2)) * (3 * t) := by
      have h3 : 0 ≤ 30 * a * L ^ 3 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h3
      have h5 : 0 ≤ δ * s' := by positivity
      calc 2 * a * (15 * L ^ 3 * δ * s') * q = (30 * a * L ^ 3 * (δ * s')) * q := by ring
        _ ≤ (30 * a * L ^ 3 * (Kδ * ℓ / t ^ 3 * (σ0 / t ^ 2))) * (3 * t) :=
            mul_le_mul h4 hqhi hq0.le (by positivity)
        _ = _ := by ring
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring
  have A4 : η * (4 * sb) = 4 * Kη * Csb * ℓ / t ^ 4 := by
    rw [hη, hsb]; field_simp
  have A5 : 2 / 3 * (a * (4 * L ^ 3 * s')) * (W * q)⁻¹ ≤ 8 / 3 * a * L ^ 3 * σ0 / (wlo * wq) * ℓ / t ^ 4 := by
    have hWq : wlo * t ^ 2 * (wq * t) ≤ W * q := mul_le_mul hWlo hqlo (by positivity) hW0.le
    have h1 : (W * q)⁻¹ ≤ (wlo * t ^ 2 * (wq * t))⁻¹ := inv_anti₀ (by positivity) hWq
    have h2 : 2 / 3 * (a * (4 * L ^ 3 * s')) * (W * q)⁻¹ ≤ 2 / 3 * (a * (4 * L ^ 3 * (σ0 / t ^ 2))) * (wlo * t ^ 2 * (wq * t))⁻¹ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) ha) (by norm_num)) h1 (by positivity) (by positivity)
    refine h2.trans ?_
    have e : 2 / 3 * (a * (4 * L ^ 3 * (σ0 / t ^ 2))) * (wlo * t ^ 2 * (wq * t))⁻¹ =
        8 / 3 * a * L ^ 3 * σ0 / (wlo * wq) / t ^ 5 := by field_simp; ring
    rw [e]
    exact tail5 (by positivity) ht hℓ
  have A6 : 2 * (a * (15 * L ^ 3 * s' ^ 2)) * q⁻¹ ≤ 30 * a * L ^ 3 * σ0 ^ 2 / wq * ℓ / t ^ 4 := by
    have h1 : q⁻¹ ≤ (wq * t)⁻¹ := inv_anti₀ (by positivity) hqlo
    have h2 : 2 * (a * (15 * L ^ 3 * s' ^ 2)) * q⁻¹ ≤ 2 * (a * (15 * L ^ 3 * (σ0 ^ 2 / t ^ 4))) * (wq * t)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 (by positivity)) ha) (by norm_num))
        h1 (by positivity) (by positivity)
    refine h2.trans ?_
    have e : 2 * (a * (15 * L ^ 3 * (σ0 ^ 2 / t ^ 4))) * (wq * t)⁻¹ = 30 * a * L ^ 3 * σ0 ^ 2 / wq / t ^ 5 := by
      field_simp; ring
    rw [e]
    exact tail5 (by positivity) ht hℓ
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add A1 A2) A3) (le_of_eq A4)) A5) A6
  refine hsum.trans (le_of_eq ?_)
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget2.fp_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp_budget

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget2
