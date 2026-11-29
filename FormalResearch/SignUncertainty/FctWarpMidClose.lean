/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Middle band: the size calculus (`fct:warp-mid`)

Pure real arithmetic.  With `t = c^{1/12}`, `x = u₀ = 2√v ∈ [20, 3t]` and `L ≥ x² t⁻⁸/(4 m)` (`v ≍ c^{2/3} L`),
the Newton remainder `x·Cn(Cu t⁻¹⁷ x⁴ + C t⁻¹⁶ x² + C t⁻²⁰ x⁴)` plus an extra `Ce t⁻¹⁷ x` is dominated by half of the
`K₄`-gain `γ K₄ L²` once `K₄ ≥ K₄^{(0)}` (`Cn Cu` is `K₄`-independent: the stiff `p = 8` compensator class of the paper)
and by `Cm c^{-2/3} L` otherwise (weighted AM–GM for the `p = 6` piece).

Class: proved.
-/

@[expose] public section

namespace FormalResearch.SignUncertainty

/-- **Size calculus of the middle band.** -/
theorem mid_closure {m g0 Cn Cu : ℝ} (hm : 0 < m) (hg0 : 0 < g0) (hCn : 0 ≤ Cn) (hCu : 0 ≤ Cu) :
    ∃ K4z : ℝ, 1 ≤ K4z ∧ ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ {C Ce : ℝ}, 0 ≤ C → 0 ≤ Ce →
      ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ {ti x L : ℝ}, 0 < ti → 20 ≤ x → x * ti ≤ 3 → ti ≤ 1 →
        x ^ 2 * ti ^ 8 ≤ 4 * m * L →
        x * (Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4) + Ce * ti ^ 17) ≤
          g0 * K4 * L ^ 2 / 2 + Cm * (ti ^ 8 * L) := by
  set γ : ℝ := g0 / (32 * m ^ 2) with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨max 1 (12 * Cn * Cu / γ), le_max_left _ _, fun {K4} hK4 {C Ce} hC hCe => ?_⟩
  have hK1 : 1 ≤ K4 := (le_max_left _ _).trans hK4
  have hK4γ : 12 * Cn * Cu ≤ γ * K4 := by
    have := (le_max_right _ _).trans hK4
    rw [div_le_iff₀ hγ0] at this
    linarith only [this]
  have hK0 : 0 < K4 := by linarith
  set A : ℝ := Cn * C with hA
  have hA0 : 0 ≤ A := by positivity
  set q : ℝ := 3 * A ^ 2 / (4 * γ * K4) with hq_def
  have hq0 : 0 ≤ q := by positivity
  refine ⟨4 * m * (q + 27 * A) + 3 * Ce * m / 100 * 4 + 1, by positivity,
    fun {ti x L} hti hx20 hx3 hti1 hxL => ?_⟩
  -- consequences
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ L := by
    have : 0 ≤ 4 * m * L := le_trans (by positivity) hxL
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < 4 * m)
  -- `L ≥ x² ti⁸ / (4 m)`; the gain `L² ≥ x⁴ ti¹⁶ / (16 m²)`
  have hL2 : x ^ 4 * ti ^ 16 ≤ 16 * m ^ 2 * L ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hxL 2
    nlinarith only [h]
  have hgain : γ * K4 * (x ^ 4 * ti ^ 16) ≤ g0 * K4 * L ^ 2 / 2 := by
    have : γ * (x ^ 4 * ti ^ 16) ≤ g0 * L ^ 2 / 2 := by
      rw [hγ]
      have h1 : g0 / (32 * m ^ 2) * (x ^ 4 * ti ^ 16) ≤ g0 / (32 * m ^ 2) * (16 * m ^ 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      have h2 : g0 / (32 * m ^ 2) * (16 * m ^ 2 * L ^ 2) = g0 * L ^ 2 / 2 := by
        field_simp; ring
      linarith only [h1, h2]
    nlinarith only [this, hK0]
  -- the budget: `ti⁸ L ≥ x² ti¹⁶ / (4 m)`
  have hB : x ^ 2 * ti ^ 16 ≤ 4 * m * (ti ^ 8 * L) := by
    have : x ^ 2 * ti ^ 8 * ti ^ 8 ≤ 4 * m * L * ti ^ 8 :=
      mul_le_mul_of_nonneg_right hxL (by positivity)
    nlinarith only [this]
  have hB0 : 0 ≤ ti ^ 8 * L := by positivity
  have hxt : x * ti ^ 17 ≤ 3 * ti ^ 16 := by
    have : x * ti * ti ^ 16 ≤ 3 * ti ^ 16 := mul_le_mul_of_nonneg_right hx3 (by positivity)
    nlinarith only [this]
  -- term 1
  have hT1 : x * (Cn * (Cu * ti ^ 17 * x ^ 4)) ≤ 3 * Cn * Cu * (x ^ 4 * ti ^ 16) := by
    have h1 : x * ti ^ 17 ≤ 3 * ti ^ 16 := hxt
    have h2 : 0 ≤ Cn * Cu * x ^ 4 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h1 h2]
  -- term 2 (AM–GM)
  have hT2 : x * (Cn * (C * ti ^ 16 * x ^ 2)) ≤
      (γ * K4 / 3) * (x ^ 4 * ti ^ 16) + q * (x ^ 2 * ti ^ 16) := by
    have hε : 0 < γ * K4 / 3 := by positivity
    have key : A * x ^ 3 ≤ (γ * K4 / 3) * x ^ 4 + q * x ^ 2 := by
      have h := sq_nonneg ((γ * K4 / 3 * x ^ 2) ^ (1 : ℕ) - A * x / 2 * 1)
      have e : q * x ^ 2 = A ^ 2 * x ^ 2 / (4 * (γ * K4 / 3)) := by
        rw [hq_def]; field_simp
      rw [e]
      have : A * x ^ 3 ≤ (γ * K4 / 3) * x ^ 4 + A ^ 2 * x ^ 2 / (4 * (γ * K4 / 3)) := by
        rw [← sub_nonneg]
        have : (γ * K4 / 3) * x ^ 4 + A ^ 2 * x ^ 2 / (4 * (γ * K4 / 3)) - A * x ^ 3 =
            (x * ((γ * K4 / 3) * x - A / 2)) ^ 2 / (γ * K4 / 3) := by
          field_simp; ring
        rw [this]; positivity
      exact this
    have h16 : 0 ≤ ti ^ 16 := by positivity
    calc x * (Cn * (C * ti ^ 16 * x ^ 2)) = (A * x ^ 3) * ti ^ 16 := by rw [hA]; ring
      _ ≤ ((γ * K4 / 3) * x ^ 4 + 3 * A ^ 2 / (4 * γ * K4) * x ^ 2) * ti ^ 16 :=
          mul_le_mul_of_nonneg_right key h16
      _ = _ := by ring
  -- term 3
  have hT3 : x * (Cn * (C * ti ^ 20 * x ^ 4)) ≤ 27 * A * (x ^ 2 * ti ^ 16) := by
    have h3 : x ^ 3 * ti ^ 3 ≤ 27 := by
      have := pow_le_pow_left₀ (by positivity) hx3 3
      nlinarith only [this]
    have h4 : ti ^ 20 * x ^ 5 = (x ^ 3 * ti ^ 3) * (x ^ 2 * ti ^ 17) := by ring
    have h5 : x ^ 2 * ti ^ 17 ≤ x ^ 2 * ti ^ 16 := by
      have : ti ^ 17 ≤ ti ^ 16 := pow_le_pow_of_le_one hti.le hti1 (by norm_num)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc x * (Cn * (C * ti ^ 20 * x ^ 4)) = A * (ti ^ 20 * x ^ 5) := by rw [hA]; ring
      _ = A * ((x ^ 3 * ti ^ 3) * (x ^ 2 * ti ^ 17)) := by rw [h4]
      _ ≤ A * (27 * (x ^ 2 * ti ^ 16)) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0
          exact mul_le_mul h3 h5 (by positivity) (by norm_num)
      _ = _ := by ring
  -- extra term
  have hT4 : x * (Ce * ti ^ 17) ≤ 3 * Ce * m / 100 * (4 * (ti ^ 8 * L)) := by
    have h1 : x * (Ce * ti ^ 17) ≤ Ce * (3 * ti ^ 16) := by
      have := mul_le_mul_of_nonneg_left hxt hCe
      nlinarith only [this]
    have h2 : ti ^ 16 * 400 ≤ x ^ 2 * ti ^ 16 := by
      have : (20 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx20 2
      nlinarith only [this, (by positivity : 0 ≤ ti ^ 16)]
    have h3 : ti ^ 16 * 400 ≤ 4 * m * (ti ^ 8 * L) := h2.trans hB
    have h4 : ti ^ 16 ≤ m / 100 * (ti ^ 8 * L) := by nlinarith only [h3]
    calc x * (Ce * ti ^ 17) ≤ Ce * (3 * ti ^ 16) := h1
      _ ≤ Ce * (3 * (m / 100 * (ti ^ 8 * L))) := by gcongr
      _ = 3 * Ce * m / 100 * (ti ^ 8 * L) := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Ce) hm.le) hB0]
  -- assemble
  have hsum : x * (Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4) + Ce * ti ^ 17) =
      x * (Cn * (Cu * ti ^ 17 * x ^ 4)) + x * (Cn * (C * ti ^ 16 * x ^ 2)) +
        x * (Cn * (C * ti ^ 20 * x ^ 4)) + x * (Ce * ti ^ 17) := by ring
  rw [hsum]
  have hK4g : 3 * Cn * Cu * (x ^ 4 * ti ^ 16) ≤ (γ * K4 / 3) * (x ^ 4 * ti ^ 16) := by
    have hp := mul_pos hγ0 hK0
    have : 3 * Cn * Cu ≤ γ * K4 / 3 := by linarith only [hK4γ, hp]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hmain : γ * K4 * (x ^ 4 * ti ^ 16) ≤ g0 * K4 * L ^ 2 / 2 := hgain
  have hq : q * (x ^ 2 * ti ^ 16) ≤ q * (4 * m * (ti ^ 8 * L)) :=
    mul_le_mul_of_nonneg_left hB hq0
  have hq27 : 27 * A * (x ^ 2 * ti ^ 16) ≤ 27 * A * (4 * m * (ti ^ 8 * L)) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hx4 : 0 ≤ x ^ 4 * ti ^ 16 := by positivity
  have hG : 0 ≤ γ * K4 * (x ^ 4 * ti ^ 16) := mul_nonneg (mul_pos hγ0 hK0).le hx4
  nlinarith only [hT1, hT2, hT3, hT4, hK4g, hmain, hq, hq27, hB0, hG,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * m) hB0]

/-- **Rescaling of the Bleistein coefficients by `e^{-s₀}`** (`|s₀| ≤ σ ≤ 1/8`): if `X = Re ρ₊ - 1`, `Y = Im ρ₊` satisfy
`X ≤ -P + E₁`, `|X| ≤ 1/4` (`0 ≤ P ≤ 1`, `0 ≤ E₁ ≤ 1`), then `X' = e^{-s₀}(1 + X) - 1`, `Y' = e^{-s₀} Y` satisfy
`P - (E₁ + 5σ) ≤ -X'`, `-1/2 ≤ X'`, `|Y'| ≤ 2|Y|`. -/
theorem mid_scale_bounds {X Y s σ P E1 : ℝ} (hs : |s| ≤ σ) (hσ : σ ≤ 1 / 8) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hE0 : 0 ≤ E1) (hE1 : E1 ≤ 1) (hX : X ≤ -P + E1) (hX4 : |X| ≤ 1 / 4) :
    P - (E1 + 5 * σ) ≤ -(Real.exp (-s) * (1 + X) - 1) ∧ -(1 / 2 : ℝ) ≤ Real.exp (-s) * (1 + X) - 1 ∧
      |Real.exp (-s) * Y| ≤ 2 * |Y| := by
  have hσ0 : 0 ≤ σ := (abs_nonneg s).trans hs
  have hs1 : |-s| ≤ 1 := by rw [abs_neg]; linarith
  have hw := Real.abs_exp_sub_one_le hs1
  rw [abs_neg] at hw
  set w : ℝ := Real.exp (-s) with hwdef
  have hwpos : 0 < w := Real.exp_pos _
  have hw1 : |w - 1| ≤ 2 * σ := hw.trans (by linarith)
  obtain ⟨hw_lo, hw_hi⟩ := abs_le.mp hw1
  obtain ⟨hX_lo, hX_hi⟩ := abs_le.mp hX4
  have hw_lo' : 1 - 2 * σ ≤ w := by linarith only [hw_lo]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : w * (P - E1) ≥ (P - E1) - 2 * σ := by
      rcases le_total 0 (P - E1) with hpe | hpe
      · have h1 := mul_nonneg (by linarith only [hw_lo] : 0 ≤ w - (1 - 2 * σ)) hpe
        have h2 := mul_nonneg hσ0 (by linarith only [hP1, hE0] : 0 ≤ 1 - (P - E1))
        nlinarith only [h1, h2]
      · have h1 := mul_nonneg (by linarith only [hw_hi] : 0 ≤ 1 + 2 * σ - w) (by linarith only [hpe] : 0 ≤ -(P - E1))
        have h2 := mul_nonneg hσ0 (by linarith only [hP0, hE1] : 0 ≤ 1 + (P - E1))
        nlinarith only [h1, h2]
    have h2 : w * (-X) ≥ w * (P - E1) := mul_le_mul_of_nonneg_left (by linarith only [hX]) hwpos.le
    have h3 : (1 - w) ≥ -(2 * σ) := by linarith only [hw_hi]
    nlinarith only [h1, h2, h3, hσ0]
  · have := mul_le_mul hw_lo' (by linarith only [hX_lo] : (3 / 4 : ℝ) ≤ 1 + X) (by norm_num) hwpos.le
    nlinarith only [this, hσ, hw_lo]
  · rw [abs_mul, abs_of_pos hwpos]
    have : w ≤ 2 := by linarith only [hw_hi, hσ]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

end FormalResearch.SignUncertainty
