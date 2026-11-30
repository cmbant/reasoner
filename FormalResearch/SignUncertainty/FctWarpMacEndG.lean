/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndE
public import FormalResearch.SignUncertainty.FctWarpMacEndF

/-!
# Macroscopic band `fct:warp-asymp` (3): the endpoint model transform

`macEndAmp_integral_close`: for `y = cu > 0`,
`‖∫₀^∞ macEndAmp c τ e^{iyτ} dτ - (π²/12) e^{iπ/4} √(π/y) (1 - (5π²/96) c y^{-3})‖ ≤ K (y^{-5/2} + |c| y^{-9/2} + c² y^{-13/2})`:
`farModelCubic_integral_close` for `1 - iζ`, and the moments `farModelMoment_le` for the `(β+1)τ²` and `-ζ²/2` terms.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

lemma farModelMoment_integrable (m : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun τ : ℝ => ((τ ^ m : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) (Ioi 0) :=
  (farModelMoment_le m).choose_spec.2 hy |>.1

theorem macEndAmp_integral_close : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c y : ℝ}, 0 < y →
    ‖(∫ τ in Ioi (0 : ℝ), macEndAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
        ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ)) *
          (1 - ((5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ) : ℝ) : ℂ))‖ ≤
      K * (y ^ (-(5 / 2 : ℝ)) + |c| * y ^ (-(9 / 2 : ℝ)) + c ^ 2 * y ^ (-(13 / 2 : ℝ))) := by
  obtain ⟨K2, hK2, h2⟩ := farModelMoment_le 2
  obtain ⟨K6, hK6, h6⟩ := farModelMoment_le 6
  refine ⟨((π ^ 2 / 16) * Real.sqrt π) + ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π)) +
      (|macB2 + 1| * K2) + ((π ^ 2 / 36) ^ 2 / 2 * K6), by positivity, fun {c y} hy => ?_⟩
  obtain ⟨hi2, hb2⟩ := h2 hy
  obtain ⟨hi6, hb6⟩ := h6 hy
  have hpt : ∀ τ : ℝ, macEndAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) +
        (((macB2 + 1 : ℝ) : ℂ) * (((τ ^ 2 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
          (((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) *
            (((τ ^ 6 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)))) := by
    intro τ
    unfold macEndAmp farModelCubicAmp
    push_cast
    ring
  have hicub : IntegrableOn (fun τ : ℝ => farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) (Ioi 0) := by
    have : ∀ τ : ℝ, farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
        farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) -
          (Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ)) *
            (((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) := fun τ => by
      unfold farModelCubicAmp; push_cast; ring
    simp_rw [this]
    exact (farModel_integrableOn y).sub ((farModel3_integrableOn y).const_mul _)
  have hint : (∫ τ in Ioi (0 : ℝ), macEndAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) =
      (∫ τ in Ioi (0 : ℝ), farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) +
        (((macB2 + 1 : ℝ) : ℂ) * (∫ τ in Ioi (0 : ℝ), ((τ ^ 2 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
          (((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) * (∫ τ in Ioi (0 : ℝ), ((τ ^ 6 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)))) := by
    simp_rw [hpt]
    have j2 := hi2.const_mul ((macB2 + 1 : ℝ) : ℂ)
    have j6 := hi6.const_mul (((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ)
    have j26 : Integrable (fun τ : ℝ => ((macB2 + 1 : ℝ) : ℂ) * (((τ ^ 2 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
        (((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) * (((τ ^ 6 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))))
        (volume.restrict (Ioi 0)) := j2.sub j6
    rw [integral_add hicub j26, integral_sub j2 j6, integral_const_mul, integral_const_mul]
  rw [hint]
  have hcl := farModelCubic_integral_close (c := c) hy
  set A := ∫ τ in Ioi (0 : ℝ), farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) with hA
  set M2 := ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) with hM2
  set M6 := ∫ τ in Ioi (0 : ℝ), ((τ ^ 6 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) with hM6
  set Mn := ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ)) *
          (1 - ((5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ) : ℝ) : ℂ)) with hMn
  have e : A + (((macB2 + 1 : ℝ) : ℂ) * M2 - (((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) * M6) - Mn =
      (A - Mn) + (((macB2 + 1 : ℝ) : ℂ) * M2) - (((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) * M6 := by ring
  rw [e]
  have n2 : ‖((macB2 + 1 : ℝ) : ℂ) * M2‖ ≤ |macB2 + 1| * K2 * y ^ (-((2 : ℕ) + 1 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
  have n6 : ‖(((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) * M6‖ ≤ ((π ^ 2 / 36) ^ 2 / 2 * K6) * c ^ 2 * y ^ (-((6 : ℕ) + 1 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (π ^ 2 / 36) ^ 2 / 2 * c ^ 2 * ‖M6‖ ≤ (π ^ 2 / 36) ^ 2 / 2 * c ^ 2 * (K6 * y ^ (-((6 : ℕ) + 1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb6 (by positivity)
      _ = _ := by ring
  have y5 : y ^ (-((2 : ℕ) + 1 / 2 : ℝ)) = y ^ (-(5 / 2 : ℝ)) := by norm_num
  have y13 : y ^ (-((6 : ℕ) + 1 / 2 : ℝ)) = y ^ (-(13 / 2 : ℝ)) := by norm_num
  rw [y5] at n2
  rw [y13] at n6
  have s2 := norm_add_le (A - Mn) (((macB2 + 1 : ℝ) : ℂ) * M2)
  have s3 := norm_sub_le ((A - Mn) + (((macB2 + 1 : ℝ) : ℂ) * M2)) ((((π ^ 2 / 36) ^ 2 / 2 * c ^ 2 : ℝ) : ℂ) * M6)
  set Kc := ((π ^ 2 / 16) * Real.sqrt π) + ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π)) +
      (|macB2 + 1| * K2) + ((π ^ 2 / 36) ^ 2 / 2 * K6) with hKc
  have q1 : 0 ≤ (π ^ 2 / 16) * Real.sqrt π := by positivity
  have q2 : 0 ≤ (π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π) := by positivity
  have q3 : 0 ≤ |macB2 + 1| * K2 := by positivity
  have q4 : 0 ≤ (π ^ 2 / 36) ^ 2 / 2 * K6 := by positivity
  have p5 : 0 ≤ y ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hy.le _
  have p9 : 0 ≤ |c| * y ^ (-(9 / 2 : ℝ)) := by positivity
  have p13 : 0 ≤ c ^ 2 * y ^ (-(13 / 2 : ℝ)) := by positivity
  have t2 : |c| * ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π) * y ^ (-(9 / 2 : ℝ))) =
      ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π)) * (|c| * y ^ (-(9 / 2 : ℝ))) := by ring
  have t4 : ((π ^ 2 / 36) ^ 2 / 2 * K6) * c ^ 2 * y ^ (-(13 / 2 : ℝ)) =
      ((π ^ 2 / 36) ^ 2 / 2 * K6) * (c ^ 2 * y ^ (-(13 / 2 : ℝ))) := by ring
  have hc' : ‖A - Mn‖ ≤ (π ^ 2 / 16) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) +
      |c| * ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π) * y ^ (-(9 / 2 : ℝ))) := hcl
  have u5 : ((π ^ 2 / 16) * Real.sqrt π + |macB2 + 1| * K2) * y ^ (-(5 / 2 : ℝ)) ≤ Kc * y ^ (-(5 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by rw [hKc]; linarith only [q2, q4]) p5
  have u9 : ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π)) * (|c| * y ^ (-(9 / 2 : ℝ))) ≤
      Kc * (|c| * y ^ (-(9 / 2 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by rw [hKc]; linarith only [q1, q3, q4]) p9
  have u13 : ((π ^ 2 / 36) ^ 2 / 2 * K6) * (c ^ 2 * y ^ (-(13 / 2 : ℝ))) ≤ Kc * (c ^ 2 * y ^ (-(13 / 2 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by rw [hKc]; linarith only [q1, q2, q3]) p13
  nlinarith only [s2, s3, hc', n2, n6, t2, t4, u5, u9, u13]

/-- info: 'FormalResearch.SignUncertainty.macEndAmp_integral_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEndAmp_integral_close

end FormalResearch.SignUncertainty
