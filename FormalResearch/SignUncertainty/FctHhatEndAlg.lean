/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndE

/-!
# `ĥ` macroscopic band: the algebra of the endpoint comparison (`fct:hhat-mac`)

`hhat_alg`: the four-factor comparison `F · S · e^{-iζ} · e^{w}` against `Z + (b_F + b_S) τ²`, `Z = 1 - iζ - ζ²/2`, given the
second-order expansions `F = 1 + b_F τ² + O(e_F)`, `S = 1 + b_S τ² + O(e_S)`, `e^{-iζ} = Z + O(ζ³)`, `e^{w} = 1 + O(e_w)`.

Class: proved.
-/

@[expose] public section

open Complex

namespace FormalResearch.SignUncertainty

/-- **Four-factor endpoint comparison for `ĥ`.** -/
lemma hhat_alg {τ ζ bF bS eF eS ew : ℝ} {F Sc E rw : ℂ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hbF : |bF| * τ ^ 2 ≤ 1 / 2) (hbS : |bS| * τ ^ 2 ≤ 1 / 2) (hF : ‖F - (1 + ((bF * τ ^ 2 : ℝ) : ℂ))‖ ≤ eF)
    (hS : ‖Sc - (1 + ((bS * τ ^ 2 : ℝ) : ℂ))‖ ≤ eS) (hE : ‖E - (1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ ζ ^ 3)
    (hrw : ‖rw‖ ≤ ew) (heS : eS ≤ 1 / 2) (hew : ew ≤ 1) :
    ‖F * Sc * E * (1 + rw) - ((1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ)) + (((bF + bS) * τ ^ 2 : ℝ) : ℂ))‖ ≤
      64 * (eF + eS + ζ ^ 3 + ew) + (|bF| + |bS|) * (2 * ζ * τ ^ 2) + 3 * (|bF| * |bS|) * τ ^ 4 := by
  set Z : ℂ := 1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ) with hZ
  have hZn : ‖Z‖ ≤ 5 / 2 := by
    have h1 : ‖Z‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (ζ : ℂ)‖ + ‖((ζ ^ 2 / 2 : ℝ) : ℂ)‖ := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hζ0,
      Real.norm_of_nonneg (by positivity), norm_one] at h1
    nlinarith only [h1, hζ0, hζ1]
  have hZ1 : ‖Z - 1‖ ≤ 3 / 2 * ζ := by
    have e : Z - 1 = -(Complex.I * (ζ : ℂ)) - ((ζ ^ 2 / 2 : ℝ) : ℂ) := by rw [hZ]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hζ0,
      Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith only [hζ0, hζ1]
  have nA : ∀ b : ℝ, |b| * τ ^ 2 ≤ 1 / 2 → ‖(1 : ℂ) + ((b * τ ^ 2 : ℝ) : ℂ)‖ ≤ 3 / 2 := by
    intro b hb
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    linarith only [hb]
  have hA1 := nA bF hbF
  have hA2 := nA bS hbS
  have hz3 : ζ ^ 3 ≤ 1 := pow_le_one₀ hζ0 hζ1
  have nb : ∀ x y : ℂ, ‖x‖ ≤ ‖x - y‖ + ‖y‖ := fun x y => by simpa using norm_add_le (x - y) y
  have hprod := norm_mul4_sub_le (a1 := F) (a2 := Sc) (a3 := E) (a4 := 1 + rw)
    (b1 := 1 + ((bF * τ ^ 2 : ℝ) : ℂ)) (b2 := 1 + ((bS * τ ^ 2 : ℝ) : ℂ)) (b3 := Z) (b4 := 1) (R := 4) (by norm_num)
    (by linarith only [nb Sc (1 + ((bS * τ ^ 2 : ℝ) : ℂ)), hS, hA2, heS])
    (by linarith only [nb E Z, hE, hZn, hz3])
    (by linarith only [hA2]) (by linarith only [hZn]) (by linarith only [hA1])
    (by refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith only [hrw, hew])
  have d4 : ‖(1 + rw) - 1‖ = ‖rw‖ := by rw [add_sub_cancel_left]
  rw [d4] at hprod
  have hU : ‖F * Sc * E * (1 + rw) - (1 + ((bF * τ ^ 2 : ℝ) : ℂ)) * (1 + ((bS * τ ^ 2 : ℝ) : ℂ)) * Z * 1‖ ≤
      64 * (eF + eS + ζ ^ 3 + ew) := by
    refine hprod.trans ?_
    have : (4 : ℝ) ^ 3 = 64 := by norm_num
    rw [this]
    gcongr
  have hB : ‖(1 + ((bF * τ ^ 2 : ℝ) : ℂ)) * (1 + ((bS * τ ^ 2 : ℝ) : ℂ)) * Z * 1 -
      (Z + (((bF + bS) * τ ^ 2 : ℝ) : ℂ))‖ ≤ (|bF| + |bS|) * (2 * ζ * τ ^ 2) + 3 * (|bF| * |bS|) * τ ^ 4 := by
    have e : (1 + ((bF * τ ^ 2 : ℝ) : ℂ)) * (1 + ((bS * τ ^ 2 : ℝ) : ℂ)) * Z * 1 - (Z + (((bF + bS) * τ ^ 2 : ℝ) : ℂ)) =
        (((bF + bS) * τ ^ 2 : ℝ) : ℂ) * (Z - 1) + (((bF * bS * τ ^ 4 : ℝ) : ℂ)) * Z := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 4)]
    have hb1 : |bF + bS| ≤ |bF| + |bS| := abs_add_le _ _
    have e1 : |bF + bS| * τ ^ 2 * ‖Z - 1‖ ≤ (|bF| + |bS|) * (2 * ζ * τ ^ 2) := by
      calc |bF + bS| * τ ^ 2 * ‖Z - 1‖ ≤ |bF + bS| * τ ^ 2 * (3 / 2 * ζ) :=
            mul_le_mul_of_nonneg_left hZ1 (by positivity)
        _ = |bF + bS| * (3 / 2 * ζ * τ ^ 2) := by ring
        _ ≤ (|bF| + |bS|) * (2 * ζ * τ ^ 2) := by
            have : 3 / 2 * ζ * τ ^ 2 ≤ 2 * ζ * τ ^ 2 := by nlinarith only [mul_nonneg hζ0 (sq_nonneg τ)]
            exact mul_le_mul hb1 this (by positivity) (by positivity)
    have e2 : |bF| * |bS| * τ ^ 4 * ‖Z‖ ≤ 3 * (|bF| * |bS|) * τ ^ 4 := by
      have : 0 ≤ |bF| * |bS| * τ ^ 4 := by positivity
      have h5 := mul_le_mul_of_nonneg_left hZn this
      nlinarith only [h5, this]
    linarith only [e1, e2]
  have e : F * Sc * E * (1 + rw) - (Z + (((bF + bS) * τ ^ 2 : ℝ) : ℂ)) =
      (F * Sc * E * (1 + rw) - (1 + ((bF * τ ^ 2 : ℝ) : ℂ)) * (1 + ((bS * τ ^ 2 : ℝ) : ℂ)) * Z * 1) +
        ((1 + ((bF * τ ^ 2 : ℝ) : ℂ)) * (1 + ((bS * τ ^ 2 : ℝ) : ℂ)) * Z * 1 - (Z + (((bF + bS) * τ ^ 2 : ℝ) : ℂ))) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add hU hB |>.trans (by linarith only))

end FormalResearch.SignUncertainty
