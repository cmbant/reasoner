/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatCuspExact
public import FormalResearch.SignUncertainty.FctWarpMacEndJ

/-!
# `ĥ` macroscopic band: the exact model transform (`fct:hhat-mac`)

For `c ≥ 1`, `2c^{-1/2} ≤ u ≤ 1`, `y = cu`, `L_j = hhatLim j c⁻¹ y` (the full-line moments `∫ τ^j (c⁻¹ + iτ)^{-1/2} e^{iyτ}`),
the endpoint model `Z + bτ²`, `Z = 1 - iζ - ζ²/2`, `ζ = (π²/36) cτ³`, integrates against the regularised branch to

`L_0 - i (π²/36) c L_3 - (π⁴/2592) c² L_6 + b L_2 = 2√π y^{-1/2} e^{-u} (1 - (5π²/96) c y^{-3}) + O((1+|b|) y^{-1/2}(c⁻¹ + y^{-2}))`.

Inputs: the recurrence `hhatLim_rec`, `L_0` (`hhatLim_zero`) and the bound `hhatLim_bound` for `L_6`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.SignUncertainty

/-- Real algebra for the third moment: `c (t₃ + (15/8) x³)` is `O(x²)` for `x = (cu)⁻¹`, `0 < u ≤ 1`. -/
lemma hhat_t3_close {c u x : ℝ} (hc : 0 < c) (hu0 : 0 < u) (hu1 : u ≤ 1) (hx : c * u * x = 1) (hx0 : 0 < x) :
    |c * (((5 / 2 + u) * ((-(3 / 2 + u) * ((1 / 2 + u) * x) + 1 / c) * x) + 2 * (1 / c) * ((1 / 2 + u) * x)) * x) +
        15 / 8 * c * x ^ 3| ≤ 19 * x ^ 2 := by
  have hcc : c * (1 / c) = 1 := by field_simp
  have e : c * (((5 / 2 + u) * ((-(3 / 2 + u) * ((1 / 2 + u) * x) + 1 / c) * x) + 2 * (1 / c) * ((1 / 2 + u) * x)) * x) +
        15 / 8 * c * x ^ 3 =
      -(c * x ^ 3 * (((5 / 2 + u) * (3 / 2 + u) * (1 / 2 + u)) - 15 / 8)) + (7 / 2 + 3 * u) * x ^ 2 * (c * (1 / c)) := by
    ring
  rw [e, hcc, mul_one]
  have hcx : c * x ^ 3 * u = x ^ 2 := by
    have : c * x ^ 3 * u = x ^ 2 * (c * u * x) := by ring
    rw [this, hx, mul_one]
  have hp0 : 0 ≤ ((5 / 2 + u) * (3 / 2 + u) * (1 / 2 + u)) - 15 / 8 := by
    nlinarith only [hu0, mul_pos hu0 hu0, mul_pos (mul_pos hu0 hu0) hu0]
  have hp1 : ((5 / 2 + u) * (3 / 2 + u) * (1 / 2 + u)) - 15 / 8 ≤ 12 * u := by
    nlinarith only [hu0, hu1, mul_pos hu0 hu0, mul_pos (mul_pos hu0 hu0) hu0, mul_nonneg hu0.le (sub_nonneg.2 hu1),
      mul_nonneg (mul_pos hu0 hu0).le (sub_nonneg.2 hu1)]
  have hq0 : 0 ≤ c * x ^ 3 := by positivity
  have h1 : c * x ^ 3 * (((5 / 2 + u) * (3 / 2 + u) * (1 / 2 + u)) - 15 / 8) ≤ 12 * x ^ 2 := by
    calc c * x ^ 3 * (((5 / 2 + u) * (3 / 2 + u) * (1 / 2 + u)) - 15 / 8) ≤ c * x ^ 3 * (12 * u) :=
          mul_le_mul_of_nonneg_left hp1 hq0
      _ = 12 * (c * x ^ 3 * u) := by ring
      _ = 12 * x ^ 2 := by rw [hcx]
  have h2 : 0 ≤ c * x ^ 3 * (((5 / 2 + u) * (3 / 2 + u) * (1 / 2 + u)) - 15 / 8) := mul_nonneg hq0 hp0
  have h3 : (7 / 2 + 3 * u) * x ^ 2 ≤ 7 * x ^ 2 := by nlinarith only [hu1, sq_nonneg x]
  have h4 : 0 ≤ (7 / 2 + 3 * u) * x ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, h3, h4]

/-- Real algebra for the second moment: `|t₂| ≤ 4x² + c⁻¹`. -/
lemma hhat_t2_bound {c u x : ℝ} (hc : 0 < c) (hu0 : 0 < u) (hu1 : u ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |(-(3 / 2 + u) * ((1 / 2 + u) * x) + 1 / c) * x| ≤ 4 * x ^ 2 + c⁻¹ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have e : (-(3 / 2 + u) * ((1 / 2 + u) * x) + 1 / c) * x =
      -((3 / 2 + u) * (1 / 2 + u)) * x ^ 2 + c⁻¹ * x := by rw [one_div]; ring
  rw [e]
  have h1 : (3 / 2 + u) * (1 / 2 + u) ≤ 15 / 4 := by nlinarith only [hu0, hu1]
  have h2 : 0 ≤ (3 / 2 + u) * (1 / 2 + u) := by positivity
  have h3 : c⁻¹ * x ≤ c⁻¹ := by nlinarith only [hci, hx1, hx0]
  have h4 : ((3 / 2 + u) * (1 / 2 + u)) * x ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [h1, sq_nonneg x]
  rw [abs_le]
  constructor <;> nlinarith only [h2, h3, h4, mul_nonneg h2 (sq_nonneg x), mul_nonneg hci.le hx0.le]


/-- The recurrence in solved form: `L_{k+1} = (cu)⁻¹ (i (k + 1/2 + u) L_k + k c⁻¹ L_{k-1})`. -/
lemma hhatLim_succ_eq {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (k : ℕ) :
    hhatLim (k + 1) (1 / c) (c * u) = (((c * u)⁻¹ : ℝ) : ℂ) *
      (Complex.I * ((k : ℂ) + 1 / 2 + (u : ℂ)) * hhatLim k (1 / c) (c * u) +
        (k : ℂ) * (((1 / c : ℝ)) : ℂ) * hhatLim (k - 1) (1 / c) (c * u)) := by
  have hl : 0 < 1 / c := by positivity
  have hy : 0 < c * u := by positivity
  have hr := hhatLim_rec hl hy k
  have hyl : (((c * u : ℝ)) : ℂ) * (((1 / c : ℝ)) : ℂ) = (u : ℂ) := by
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast; field_simp
  rw [hyl] at hr
  have hyC : (((c * u : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hinv : (((c * u)⁻¹ : ℝ) : ℂ) * ((c * u : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hy.ne', Complex.ofReal_one]
  calc hhatLim (k + 1) (1 / c) (c * u) = ((((c * u)⁻¹ : ℝ) : ℂ) * ((c * u : ℝ) : ℂ)) * hhatLim (k + 1) (1 / c) (c * u) := by
        rw [hinv, one_mul]
    _ = _ := by rw [mul_assoc, hr]

/-- **The exact model transform for `ĥ`.** -/
theorem hhatModel_close : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c u b : ℝ}, 4 ≤ c → c ^ (-(1 / 2 : ℝ)) / 2 ≤ u → u ≤ 1 →
    ‖(hhatLim 0 (1 / c) (c * u) - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * hhatLim 3 (1 / c) (c * u) -
          ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * hhatLim 6 (1 / c) (c * u) + (b : ℂ) * hhatLim 2 (1 / c) (c * u)) -
        ((2 * Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) : ℝ) : ℂ)‖ ≤
      K * (1 + |b|) * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) := by
  have hB60 := hhatB_nonneg 6
  refine ⟨2 * Real.sqrt π * (π ^ 2 / 36 * 19 + 4 + 1) + 4096 * (π ^ 4 / 2592) * hhatB 6 + 1, by positivity, ?_⟩
  intro c u b hc1 hu2 hu1
  have hc0 : 0 < c := by linarith only [hc1]
  have hc1' : 1 ≤ c := by linarith only [hc1]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu2
  have hl : 0 < 1 / c := by positivity
  have hy : 0 < c * u := by positivity
  set y : ℝ := c * u with hydef
  set x : ℝ := y⁻¹ with hxdef
  have hx0 : 0 < x := inv_pos.mpr hy
  have hxy : c * u * x = 1 := by rw [hxdef, ← hydef, mul_inv_cancel₀ hy.ne']
  obtain ⟨m4, m6⟩ := model_pow_le hc1' hu2
  have hy1 : 1 ≤ y := by
    have h1 : c ^ (-(1 / 2 : ℝ)) / 2 * c ≤ u * c := mul_le_mul_of_nonneg_right hu2 hc0.le
    have h2 : c ^ (-(1 / 2 : ℝ)) * c = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hc0.ne']; norm_num
    have h3 : 2 ≤ c ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow (by norm_num) hc1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [this, e]
    rw [hydef]; nlinarith only [h1, h2, h3]
  have hx1 : x ≤ 1 := by rw [hxdef]; exact inv_le_one_of_one_le₀ hy1
  set ℓ : ℝ := 2 * Real.sqrt π * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) with hℓ
  have hL0 : hhatLim 0 (1 / c) y = (ℓ : ℂ) := by
    rw [hhatLim_zero hl hy, hℓ]
    congr 2
    have : 1 / c * y = u := by rw [hydef]; field_simp
    rw [neg_mul, this, mul_comm]
  have s1 := hhatLim_succ_eq hc0 hu0 0
  have s2 := hhatLim_succ_eq hc0 hu0 1
  have s3 := hhatLim_succ_eq hc0 hu0 2
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, Nat.zero_sub, Nat.cast_ofNat] at s1 s2 s3
  rw [← hydef, ← hxdef, hL0] at s1
  set a1 : ℝ := (1 / 2 + u) * x with ha1
  have hL1 : hhatLim 1 (1 / c) y = Complex.I * (a1 : ℂ) * (ℓ : ℂ) := by
    rw [s1, ha1]; push_cast; ring
  rw [← hydef, ← hxdef, hL1, hL0] at s2
  set a2 : ℝ := (-(3 / 2 + u) * a1 + 1 / c) * x with ha2
  have hL2 : hhatLim 2 (1 / c) y = (a2 : ℂ) * (ℓ : ℂ) := by
    rw [s2, ha2]; push_cast
    have := Complex.I_sq
    linear_combination (((x : ℂ)) * ((3 / 2 + (u : ℂ)) * (a1 : ℂ) * (ℓ : ℂ))) * this
  rw [← hydef, ← hxdef, hL2, hL1] at s3
  set a3 : ℝ := ((5 / 2 + u) * a2 + 2 * (1 / c) * a1) * x with ha3
  have hL3 : hhatLim 3 (1 / c) y = Complex.I * (a3 : ℂ) * (ℓ : ℂ) := by
    rw [s3, ha3]; push_cast; ring
  have hB := hhatLim_bound hl hy 6
  have hW6 : hhatW 6 (1 / c) y ≤ 64 * (y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹) := by
    unfold hhatW
    have h1 : (1 + y * (1 / c)) ^ 6 ≤ 2 ^ 6 := by
      have : 1 + y * (1 / c) ≤ 2 := by
        have : y * (1 / c) = u := by rw [hydef]; field_simp
        rw [this]; linarith only [hu1]
      exact pow_le_pow_left₀ (by positivity) this 6
    have h2 : 0 ≤ y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹ := by positivity
    calc y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹ * (1 + y * (1 / c)) ^ 6 ≤ y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹ * 2 ^ 6 :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = 64 * (y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹) := by ring
  set L6 := hhatLim 6 (1 / c) y with hL6
  -- the algebraic decomposition
  set D : ℝ := π ^ 2 / 36 * (c * (a3 + 15 / 8 * x ^ 3)) + b * a2 with hD
  have hdec : (hhatLim 0 (1 / c) y - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * hhatLim 3 (1 / c) y -
          ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6 + (b : ℂ) * hhatLim 2 (1 / c) y) -
        ((2 * Real.sqrt π * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ)) : ℝ) : ℂ) =
      (D : ℂ) * (ℓ : ℂ) - ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6 := by
    have hy3 : y ^ (-3 : ℝ) = x ^ 3 := by
      rw [hxdef, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hy.le]; norm_num
    rw [hL0, hL3, hL2, hy3, hD]
    have := Complex.I_sq
    rw [← hℓ]
    push_cast
    linear_combination (-((π : ℂ) ^ 2 / 36 * (c : ℂ)) * (a3 : ℂ) * (ℓ : ℂ)) * this
  rw [hdec]
  -- the bounds
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have hℓb : ℓ ≤ 2 * Real.sqrt π * y ^ (-(1 / 2 : ℝ)) := by
    rw [hℓ]
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu0])
    have h2 : 0 ≤ 2 * Real.sqrt π * y ^ (-(1 / 2 : ℝ)) := by positivity
    calc 2 * Real.sqrt π * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) = (2 * Real.sqrt π * y ^ (-(1 / 2 : ℝ))) * Real.exp (-u) := by ring
      _ ≤ (2 * Real.sqrt π * y ^ (-(1 / 2 : ℝ))) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  have h3 : |c * (a3 + 15 / 8 * x ^ 3)| ≤ 19 * x ^ 2 := by
    have e : c * (a3 + 15 / 8 * x ^ 3) = c * (((5 / 2 + u) * ((-(3 / 2 + u) * ((1 / 2 + u) * x) + 1 / c) * x) +
        2 * (1 / c) * ((1 / 2 + u) * x)) * x) + 15 / 8 * c * x ^ 3 := by rw [ha3, ha2, ha1]; ring
    rw [e]; exact hhat_t3_close hc0 hu0 hu1 hxy hx0
  have h2 : |a2| ≤ 4 * x ^ 2 + c⁻¹ := by
    rw [ha2, ha1]; exact hhat_t2_bound hc0 hu0 hu1 hx0 hx1
  have hpi0 : 0 ≤ π ^ 2 / 36 := by positivity
  have hDb : |D| ≤ π ^ 2 / 36 * (19 * x ^ 2) + |b| * (4 * x ^ 2 + c⁻¹) := by
    rw [hD]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hpi0]; exact mul_le_mul_of_nonneg_left h3 hpi0
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hL6b : ‖L6‖ ≤ hhatB 6 * (64 * (y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹)) :=
    hB.trans (mul_le_mul_of_nonneg_left hW6 (hhatB_nonneg 6))
  have hm6 : c ^ 2 * (y ^ 6)⁻¹ ≤ 64 * c⁻¹ := by
    have : y ^ (-6 : ℝ) = (y ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hy.le]; norm_num
    rw [← this]; exact m6
  have hA0 : 0 ≤ y ^ (-(1 / 2 : ℝ)) := by positivity
  have hs : (y ^ 2)⁻¹ = x ^ 2 := by rw [hxdef, inv_pow]
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  have hκ : ‖((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6‖ ≤ 4096 * (π ^ 4 / 2592) * hhatB 6 * (y ^ (-(1 / 2 : ℝ)) * c⁻¹) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h6 := mul_le_mul_of_nonneg_left hL6b (by positivity : (0 : ℝ) ≤ π ^ 4 / 2592 * c ^ 2)
    refine h6.trans ?_
    have hB0 := hhatB_nonneg 6
    have : π ^ 4 / 2592 * c ^ 2 * (hhatB 6 * (64 * (y ^ (-(1 / 2 : ℝ)) * (y ^ 6)⁻¹))) =
        64 * (π ^ 4 / 2592) * hhatB 6 * (y ^ (-(1 / 2 : ℝ)) * (c ^ 2 * (y ^ 6)⁻¹)) := by ring
    rw [this]
    have hp : 0 ≤ 64 * (π ^ 4 / 2592) * hhatB 6 := by positivity
    calc 64 * (π ^ 4 / 2592) * hhatB 6 * (y ^ (-(1 / 2 : ℝ)) * (c ^ 2 * (y ^ 6)⁻¹))
        ≤ 64 * (π ^ 4 / 2592) * hhatB 6 * (y ^ (-(1 / 2 : ℝ)) * (64 * c⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm6 hA0) hp
      _ = 4096 * (π ^ 4 / 2592) * hhatB 6 * (y ^ (-(1 / 2 : ℝ)) * c⁻¹) := by ring
  have hD1 : ‖(D : ℂ) * (ℓ : ℂ)‖ ≤ (π ^ 2 / 36 * (19 * x ^ 2) + |b| * (4 * x ^ 2 + c⁻¹)) *
      (2 * Real.sqrt π * y ^ (-(1 / 2 : ℝ))) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hℓ0]
    exact mul_le_mul hDb hℓb hℓ0 (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add hD1 hκ).trans ?_)
  rw [hs]
  have hsq : 0 ≤ Real.sqrt π := Real.sqrt_nonneg _
  have hb0 := abs_nonneg b
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hpp : 0 ≤ 4096 * (π ^ 4 / 2592) * hhatB 6 := by positivity
  set s : ℝ := x ^ 2 with hsdef
  set t : ℝ := c⁻¹ with htdef
  set A : ℝ := y ^ (-(1 / 2 : ℝ)) with hAdef
  set P : ℝ := π ^ 2 / 36 with hPdef
  set Q : ℝ := 4096 * (π ^ 4 / 2592) * hhatB 6 with hQdef
  set W : ℝ := A * ((1 + |b|) * (s + t)) with hWdef
  have hW0 : 0 ≤ W := by positivity
  have key : P * (19 * s) + |b| * (4 * s + t) ≤ (19 * P + 4) * ((1 + |b|) * (s + t)) := by
    have := mul_nonneg hb0 hx2
    have h2 := mul_nonneg hpi0 hx2
    have h3 := mul_nonneg hb0 hci.le
    nlinarith only [this, h2, h3, hx2, hci.le, mul_nonneg hpi0 hci.le, mul_nonneg hpi0 (mul_nonneg hb0 hx2),
      mul_nonneg hpi0 (mul_nonneg hb0 hci.le), hb0]
  have e1 : (P * (19 * s) + |b| * (4 * s + t)) * (2 * Real.sqrt π * A) ≤ (19 * P + 4) * ((1 + |b|) * (s + t)) * (2 * Real.sqrt π * A) :=
    mul_le_mul_of_nonneg_right key (by positivity)
  have e2 : Q * (A * t) ≤ Q * W := by
    refine mul_le_mul_of_nonneg_left ?_ hpp
    rw [hWdef]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    nlinarith only [hb0, hx2, hci.le, mul_nonneg hb0 hx2, mul_nonneg hb0 hci.le]
  have e3 : (19 * P + 4) * ((1 + |b|) * (s + t)) * (2 * Real.sqrt π * A) = 2 * Real.sqrt π * (19 * P + 4) * W := by
    rw [hWdef]; ring
  have e4 : (2 * Real.sqrt π * (π ^ 2 / 36 * 19 + 4 + 1) + 4096 * (π ^ 4 / 2592) * hhatB 6 + 1) * (1 + |b|) * (A * (t + s)) =
      (2 * Real.sqrt π * (19 * P + 4 + 1) + Q + 1) * W := by
    rw [hWdef, hPdef, hQdef]; ring
  rw [e4]
  have hS0 : 0 ≤ 2 * Real.sqrt π * W := by positivity
  nlinarith only [e1, e2, e3, hS0, hW0]

/-- info: 'FormalResearch.SignUncertainty.hhatModel_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatModel_close

end FormalResearch.SignUncertainty
