/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacModel

/-!
# Macroscopic band `fct:warp-asymp` (3): model moments

`farModelMoment_le m`: for `y > 0` the moment `∫₀^∞ τ^m farModelAmp(τ) e^{iyτ} dτ` exists and has norm `≤ K_m y^{-(m+1/2)}`
(exact Gamma values at the complex rates `1 - iy`, `2 - iy`: `∫ t^{m-1/2} e^{-bt} = c_m b^{-m} √(π/b)`).  This gives the
`(β+1) τ²` and `ζ²/2` terms of the endpoint model of `FctWarpMacEndE` as absolute errors `y^{-5/2}`, `c² y^{-13/2}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

/-- `c_0 = 1`, `c_{n+1} = c_n (n + 1/2)`. -/
noncomputable def halfIntCoef : ℕ → ℝ
  | 0 => 1
  | n + 1 => halfIntCoef n * ((n : ℝ) + 1 / 2)

lemma halfIntCoef_nonneg (n : ℕ) : 0 ≤ halfIntCoef n := by
  induction n with
  | zero => simp [halfIntCoef]
  | succ n ih => simp only [halfIntCoef]; positivity

/-- `∫ t^{n - 1/2} e^{-bt} = c_n b^{-n} √(π/b)`. -/
lemma integral_halfint_exp {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ((t ^ ((n : ℝ) - 1 / 2) : ℝ) : ℂ) * Complex.exp (-(b * t)) =
      (halfIntCoef n : ℂ) * (b ^ n)⁻¹ * sqrtPiDiv b := by
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  induction n with
  | zero =>
    have := integral_rpow_neg_half_exp hb
    simp only [Nat.cast_zero, zero_sub, halfIntCoef, Complex.ofReal_one, pow_zero, inv_one, one_mul]
    rw [this]; rfl
  | succ n ih =>
    have r := integral_rpow_exp_recur hb (s := ((n + 1 : ℕ) : ℝ) - 1 / 2) (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [show ((n + 1 : ℕ) : ℝ) - 1 / 2 - 1 = (n : ℝ) - 1 / 2 by push_cast; ring] at r
    rw [r, ih]
    simp only [halfIntCoef]
    push_cast
    field_simp
    ring

lemma norm_halfint_exp_le {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ‖(halfIntCoef n : ℂ) * (b ^ n)⁻¹ * sqrtPiDiv b‖ ≤ halfIntCoef n * Real.sqrt π * ‖b‖ ^ (-((n : ℝ) + 1 / 2)) := by
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (halfIntCoef_nonneg n),
    norm_sqrtPiDiv_of_ne hb0]
  have : ‖b‖ ^ (-((n : ℝ) + 1 / 2)) = (‖b‖ ^ n)⁻¹ * ‖b‖ ^ (-(1 / 2 : ℝ)) := by
    rw [show -((n : ℝ) + 1 / 2) = -(n : ℝ) + -(1 / 2) by ring, Real.rpow_add hbn, Real.rpow_neg hbn.le,
      Real.rpow_natCast]
  rw [this]
  ring_nf
  exact le_rfl

lemma norm_ge_of_im {y : ℝ} (hy : 0 < y) {lam : ℝ} : y ≤ ‖(lam : ℂ) - Complex.I * y‖ := by
  have := Complex.abs_im_le_norm ((lam : ℂ) - Complex.I * y)
  simp at this
  rw [abs_of_pos hy] at this
  exact this

theorem farModelMoment_le (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {y : ℝ}, 0 < y →
    IntegrableOn (fun τ : ℝ => ((τ ^ m : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) (Ioi 0) ∧
    ‖∫ τ in Ioi (0 : ℝ), ((τ ^ m : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))‖ ≤
      K * y ^ (-((m : ℝ) + 1 / 2)) := by
  refine ⟨(π ^ 2 / 12) * (3 * halfIntCoef m * Real.sqrt π), by
    have := halfIntCoef_nonneg m; positivity, fun {y} hy => ?_⟩
  have hb1 : 0 < ((1 : ℂ) - Complex.I * y).re := by simp
  have hb2 : 0 < ((2 : ℂ) - Complex.I * y).re := by simp
  have hi1 := integrableOn_rpow_exp hb1 (s := (m : ℝ) - 1 / 2) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hi2 := integrableOn_rpow_exp hb2 (s := (m : ℝ) - 1 / 2) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), ((τ ^ m : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * (((τ ^ ((m : ℝ) - 1 / 2) : ℝ) : ℂ) * Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ))) -
        (((τ ^ ((m : ℝ) - 1 / 2) : ℝ) : ℂ) * Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)))) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ
    unfold farModelAmp
    have e1 : Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ)) =
        Complex.exp (-(τ : ℂ)) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e2 : Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)) =
        Complex.exp (-(2 * (τ : ℂ))) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e3 : ((τ ^ ((m : ℝ) - 1 / 2) : ℝ) : ℂ) = ((τ ^ m : ℝ) : ℂ) * ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add hτ0]
      rw [sub_eq_add_neg]
    rw [e1, e2, e3]
    push_cast
    ring
  have hint : IntegrableOn (fun τ : ℝ => ((τ ^ m : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) (Ioi 0) :=
    IntegrableOn.congr_fun (((hi1.const_mul 2).sub hi2).const_mul (((π ^ 2 / 12 : ℝ)) : ℂ) : IntegrableOn _ (Ioi (0 : ℝ)) volume)
      (fun τ hτ => (hpt τ hτ).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_sub (hi1.const_mul 2) hi2, integral_const_mul,
    integral_halfint_exp hb1, integral_halfint_exp hb2]
  have n1 := norm_halfint_exp_le hb1 m
  have n2 := norm_halfint_exp_le hb2 m
  have hy1 : ‖((1 : ℂ) - Complex.I * y)‖ ^ (-((m : ℝ) + 1 / 2)) ≤ y ^ (-((m : ℝ) + 1 / 2)) :=
    Real.rpow_le_rpow_of_nonpos hy (by simpa using norm_ge_of_im hy (lam := 1)) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hy2 : ‖((2 : ℂ) - Complex.I * y)‖ ^ (-((m : ℝ) + 1 / 2)) ≤ y ^ (-((m : ℝ) + 1 / 2)) :=
    Real.rpow_le_rpow_of_nonpos hy (by simpa using norm_ge_of_im hy (lam := 2)) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hc0 := halfIntCoef_nonneg m
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdiff : ‖2 * ((halfIntCoef m : ℂ) * (((1 : ℂ) - Complex.I * y) ^ m)⁻¹ * sqrtPiDiv (1 - Complex.I * y)) -
      (halfIntCoef m : ℂ) * (((2 : ℂ) - Complex.I * y) ^ m)⁻¹ * sqrtPiDiv (2 - Complex.I * y)‖ ≤
      3 * halfIntCoef m * Real.sqrt π * y ^ (-((m : ℝ) + 1 / 2)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have a1 : ‖(halfIntCoef m : ℂ) * (((1 : ℂ) - Complex.I * y) ^ m)⁻¹ * sqrtPiDiv (1 - Complex.I * y)‖ ≤
        halfIntCoef m * Real.sqrt π * y ^ (-((m : ℝ) + 1 / 2)) :=
      n1.trans (mul_le_mul_of_nonneg_left hy1 (by positivity))
    have a2 : ‖(halfIntCoef m : ℂ) * (((2 : ℂ) - Complex.I * y) ^ m)⁻¹ * sqrtPiDiv (2 - Complex.I * y)‖ ≤
        halfIntCoef m * Real.sqrt π * y ^ (-((m : ℝ) + 1 / 2)) :=
      n2.trans (mul_le_mul_of_nonneg_left hy2 (by positivity))
    nlinarith only [a1, a2]
  calc π ^ 2 / 12 * _ ≤ π ^ 2 / 12 * (3 * halfIntCoef m * Real.sqrt π * y ^ (-((m : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.farModelMoment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModelMoment_le

end FormalResearch.SignUncertainty
