/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarModel

/-!
# Far band `fct:warp-asymp` (4): the exact half-line Fourier transform of the model amplitude

`farModel_integral`: `∫₀^∞ farModelAmp(τ) e^{iyτ} dτ = (π²/12) (2 √(π/(1 - iy)) - √(π/(2 - iy)))`
(`CohnElkies.integral_rpow_neg_half_exp` at the two complex rates `1 - iy`, `2 - iy`), and
`farModel_integral_close`: this is within `(π²/6) √π y^{-3/2}` of `(π²/12) e^{iπ/4} √(π/y)`
(`sqrtPiDiv_sub_le_lam`, the mean value bound of `CohnElkies.norm_sqrtPiDiv_sub_le` for rate `λ`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

/-- `‖√(π/(λ - ia)) - √(π/(-ia))‖ ≤ ½ √π λ |a|^{-3/2}` for `λ ≥ 0`, real `a ≠ 0`
(the rate-`λ` form of `CohnElkies.norm_sqrtPiDiv_sub_le`, same proof). -/
theorem sqrtPiDiv_sub_le_lam {lam a : ℝ} (hlam : 0 ≤ lam) (ha : a ≠ 0) :
    ‖sqrtPiDiv ((lam : ℂ) - Complex.I * a) - sqrtPiDiv (-(Complex.I * a))‖ ≤
      (1 / 2) * Real.sqrt Real.pi * lam * |a| ^ (-(3 / 2 : ℝ)) := by
  have hapos : 0 < |a| := abs_pos.mpr ha
  let s : Set ℂ := {z | z.im = -a ∧ 0 ≤ z.re ∧ z.re ≤ lam}
  have hconv : Convex ℝ s := by
    intro x hx y hy p q hp hq hpq
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hx.1, hy.1]; linear_combination (-a) * hpq
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1]
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]
  have hz0 : (-(Complex.I * a) : ℂ) ∈ s := ⟨by simp, by simp, by simpa using hlam⟩
  have hz1 : ((lam : ℂ) - Complex.I * a : ℂ) ∈ s := ⟨by simp, by simpa using hlam, by simp⟩
  have hd : ∀ z ∈ s, HasDerivWithinAt sqrtPiDiv (-(1 / 2 : ℂ) * sqrtPiDiv z / z) s z := fun z hz =>
    (hasDerivAt_sqrtPiDiv (by rw [hz.1]; simpa using ha)).hasDerivWithinAt
  have hb : ∀ z ∈ s, ‖-(1 / 2 : ℂ) * sqrtPiDiv z / z‖ ≤ (1 / 2) * Real.sqrt Real.pi * |a| ^ (-(3 / 2 : ℝ)) := fun z hz => by
    have hz_ge : |a| ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      rwa [hz.1, abs_neg] at this
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hapos hz_ge
    have hnorm : ‖sqrtPiDiv z‖ = Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      unfold sqrtPiDiv
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.div_rpow Real.pi_pos.le hzpos.le, ← Real.sqrt_eq_rpow,
        Real.rpow_neg hzpos.le, div_eq_mul_inv]
    rw [norm_div, norm_mul, hnorm]
    have : ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ = ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_iff hzpos.ne', ← Real.rpow_add_one hzpos.ne']; norm_num
    have hle : ‖z‖ ^ (-(3 / 2 : ℝ)) ≤ |a| ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hapos hz_ge (by norm_num)
    calc ‖(-(1 / 2 : ℂ))‖ * (Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ))) / ‖z‖ =
        (1 / 2) * Real.sqrt Real.pi * (‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖) := by
          rw [norm_neg]; simp; ring
      _ = (1 / 2) * Real.sqrt Real.pi * ‖z‖ ^ (-(3 / 2 : ℝ)) := by rw [this]
      _ ≤ _ := by gcongr
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hconv hz0 hz1
  have hdist : ‖((lam : ℂ) - Complex.I * a : ℂ) - (-(Complex.I * a))‖ = lam := by
    rw [show ((lam : ℂ) - Complex.I * a : ℂ) - (-(Complex.I * a)) = ((lam : ℝ) : ℂ) by ring, Complex.norm_real,
      Real.norm_of_nonneg hlam]
  rw [hdist] at this
  calc _ ≤ (1 / 2) * Real.sqrt Real.pi * |a| ^ (-(3 / 2 : ℝ)) * lam := this
    _ = _ := by ring

/-- Integrability of `t^{-1/2} e^{-bt}` on `(0, ∞)` for `Re b > 0`. -/
lemma integrableOn_cusp_exp {b : ℂ} (hb : 0 < b.re) :
    IntegrableOn (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(b * t))) (Ioi 0) := by
  have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (p := 1) (b := b.re) (by norm_num)
    one_pos hb
  refine hg.integrable.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact Complex.continuous_ofReal.comp_continuousOn
      (fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (mem_Ioi.mp ht)))).continuousWithinAt)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_exp]
    rw [Real.rpow_one]
    simp [Complex.mul_re]

/-- **The exact half-line Fourier transform of `farModelAmp`.** -/
theorem farModel_integral {y : ℝ} :
    ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * sqrtPiDiv (1 - Complex.I * y) - sqrtPiDiv (2 - Complex.I * y)) := by
  have hb1 : 0 < ((1 : ℂ) - Complex.I * y).re := by simp
  have hb2 : 0 < ((2 : ℂ) - Complex.I * y).re := by simp
  have hi1 := integrableOn_cusp_exp hb1
  have hi2 := integrableOn_cusp_exp hb2
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ))) -
        (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)))) := by
    intro τ _
    unfold farModelAmp
    have e1 : Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ)) =
        Complex.exp (-(τ : ℂ)) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e2 : Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)) =
        Complex.exp (-(2 * (τ : ℂ))) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [e1, e2]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_sub (hi1.const_mul 2) hi2, integral_const_mul,
    integral_rpow_neg_half_exp hb1, integral_rpow_neg_half_exp hb2]
  rfl

/-- **The model integral is the cusp value up to `O(y^{-3/2})`:**
`‖∫₀^∞ farModelAmp(τ) e^{iyτ} dτ - (π²/12) e^{iπ/4} √(π/y)‖ ≤ (π²/6) √π y^{-3/2}`. -/
theorem farModel_integral_close {y : ℝ} (hy : 0 < y) :
    ‖(∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
        ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ))‖ ≤
      (π ^ 2 / 6) * Real.sqrt π * y ^ (-(3 / 2 : ℝ)) := by
  rw [farModel_integral]
  have hs0 := sqrtPiDiv_pos hy
  have h1 := sqrtPiDiv_sub_le_lam (lam := 1) (a := y) zero_le_one hy.ne'
  have h2 := sqrtPiDiv_sub_le_lam (lam := 2) (a := y) (by norm_num) hy.ne'
  push_cast at h1 h2
  set s0 := sqrtPiDiv (-(Complex.I * (y : ℂ))) with hs0def
  set s1 := sqrtPiDiv (1 - Complex.I * y)
  set s2 := sqrtPiDiv (2 - Complex.I * y)
  have heq : ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * s1 - s2) -
      ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * (s1 - s0) - (s2 - s0)) := by
    rw [← hs0]; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpos : 0 ≤ y ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hy.le _
  have hsq : 0 ≤ Real.sqrt π := Real.sqrt_nonneg _
  calc π ^ 2 / 12 * ‖2 * (s1 - s0) - (s2 - s0)‖
      ≤ π ^ 2 / 12 * (2 * ‖s1 - s0‖ + ‖s2 - s0‖) := by
        gcongr
        calc ‖2 * (s1 - s0) - (s2 - s0)‖ ≤ ‖2 * (s1 - s0)‖ + ‖s2 - s0‖ := norm_sub_le _ _
          _ = 2 * ‖s1 - s0‖ + ‖s2 - s0‖ := by rw [norm_mul]; simp
    _ ≤ π ^ 2 / 12 * (2 * ((1 / 2) * Real.sqrt π * 1 * y ^ (-(3 / 2 : ℝ))) +
          (1 / 2) * Real.sqrt π * 2 * y ^ (-(3 / 2 : ℝ))) := by
        gcongr
        · simpa [abs_of_pos hy] using h1
        · simpa [abs_of_pos hy] using h2
    _ = (π ^ 2 / 6) * Real.sqrt π * y ^ (-(3 / 2 : ℝ)) := by ring

/-- info: 'FormalResearch.SignUncertainty.farModel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModel_integral

/-- info: 'FormalResearch.SignUncertainty.farModel_integral_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModel_integral_close

end FormalResearch.SignUncertainty
