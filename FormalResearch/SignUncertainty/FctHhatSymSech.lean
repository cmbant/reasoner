/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatLine
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# All-order bounds of `cosh⁻²(πτ/2)` (`fct:ce-band`, factor of the combined amplitude `A`)

`sechSq_symbol`: `‖∂_τ^k cosh⁻²(πτ/2)‖ ≤ k! 2^k · 8 e^{π/2} · e^{-π|τ|}` for all `k` and real `τ` (Cauchy's estimate on the discs of radius `1/2`,
on which `|cosh(πz/2)|² ≥ cosh²(π Re z/2)/2`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty

/-- The analytic continuation `z ↦ cosh(πz/2)⁻²`. -/
noncomputable def sechSqC (z : ℂ) : ℂ := (Complex.cosh ((π : ℂ) * z / 2) ^ 2)⁻¹

lemma norm_cosh_sq_eq (z : ℂ) :
    ‖Complex.cosh ((π : ℂ) * z / 2)‖ ^ 2 =
      Real.cosh (π * z.re / 2) ^ 2 * Real.cos (π * z.im / 2) ^ 2 +
        Real.sinh (π * z.re / 2) ^ 2 * Real.sin (π * z.im / 2) ^ 2 := by
  have hz' : (π : ℂ) * z / 2 = ((π * z.re / 2 : ℝ) : ℂ) + ((π * z.im / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hc : Complex.cosh ((π : ℂ) * z / 2) =
      ((Real.cosh (π * z.re / 2) * Real.cos (π * z.im / 2) : ℝ) : ℂ) +
        ((Real.sinh (π * z.re / 2) * Real.sin (π * z.im / 2) : ℝ) : ℂ) * Complex.I := by
    rw [hz', Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast
    ring
  rw [hc, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

lemma norm_cosh_sq_ge {z : ℂ} (hy : |z.im| ≤ 1 / 2) :
    Real.cosh (π * z.re / 2) ^ 2 / 2 ≤ ‖Complex.cosh ((π : ℂ) * z / 2)‖ ^ 2 := by
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (π * z.im / 2) ^ 2 := by
    have h1 : |π * z.im / 2| ≤ π / 4 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
      have : |(2 : ℝ)| = 2 := by norm_num
      rw [this]
      nlinarith [Real.pi_pos, hy]
    have h2 : Real.cos (π / 4) ≤ Real.cos (π * z.im / 2) := by
      rw [← Real.cos_abs (π * z.im / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
    have h3 : Real.cos (π / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have h4 : 0 ≤ Real.cos (π / 4) := by rw [h3]; positivity
    have h5 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc (1 / 2 : ℝ) = Real.cos (π / 4) ^ 2 := by rw [h3, h5]
      _ ≤ Real.cos (π * z.im / 2) ^ 2 := pow_le_pow_left₀ h4 h2 2
  rw [norm_cosh_sq_eq]
  have h6 : 0 ≤ Real.sinh (π * z.re / 2) ^ 2 * Real.sin (π * z.im / 2) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcos (sq_nonneg (Real.cosh (π * z.re / 2)))]

lemma cosh_ne_zero_of_im_lt {z : ℂ} (hz : |z.im| < 1) : Complex.cosh ((π : ℂ) * z / 2) ≠ 0 := by
  intro h0
  have hn := norm_cosh_sq_eq z
  rw [h0, norm_zero] at hn
  have hcos : 0 < Real.cos (π * z.im / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp hz
    constructor <;> nlinarith [Real.pi_pos]
  have h1 : 0 < Real.cosh (π * z.re / 2) ^ 2 * Real.cos (π * z.im / 2) ^ 2 := by positivity
  have h2 : 0 ≤ Real.sinh (π * z.re / 2) ^ 2 * Real.sin (π * z.im / 2) ^ 2 := by positivity
  nlinarith

lemma sechSqC_differentiableOn : DifferentiableOn ℂ sechSqC {z : ℂ | |z.im| < 1} := by
  intro z hz
  have hz' : |z.im| < 1 := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold sechSqC
  have hcosh : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh ((π : ℂ) * w / 2)) z :=
    DifferentiableAt.ccosh (by fun_prop)
  exact (hcosh.pow 2).inv (pow_ne_zero 2 (cosh_ne_zero_of_im_lt hz'))

lemma sechSq_eq_sechSqC (t : ℝ) :
    (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ) = sechSqC ((0 : ℂ) + 1 * (t : ℂ)) := by
  unfold sechSqC
  simp only [zero_add, one_mul]
  push_cast
  rfl

/-- `cosh⁻²(πτ/2)` is smooth. -/
lemma sechSq_contDiff_infty : ContDiff ℝ ∞ (fun t : ℝ => (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have hU : IsOpen {z : ℂ | |z.im| < 1} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have h := contDiffOn_line_ofReal hU sechSqC_differentiableOn 0 1 (S := (univ : Set ℝ))
    (fun t _ => by show |((0 : ℂ) + 1 * (t : ℂ)).im| < 1; simp)
  have hfun : (fun t : ℝ => (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ)) =
      fun t : ℝ => sechSqC ((0 : ℂ) + 1 * (t : ℂ)) := funext sechSq_eq_sechSqC
  rw [hfun]
  exact contDiffOn_univ.mp h

/-- **All-order bound of `cosh⁻²(πτ/2)`.** -/
lemma sechSq_symbol (k : ℕ) (τ : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ)) τ‖ ≤
      (k.factorial * 2 ^ k * (8 * Real.exp (π / 2))) * Real.exp (-(π * |τ|)) := by
  have hU : IsOpen {z : ℂ | |z.im| < 1} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hmem : ∀ t ∈ (univ : Set ℝ), (0 : ℂ) + 1 * (t : ℂ) ∈ {z : ℂ | |z.im| < 1} := fun t _ => by
    show |((0 : ℂ) + 1 * (t : ℂ)).im| < 1; simp
  have hfun : (fun t : ℝ => (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ)) =
      fun t : ℝ => sechSqC ((0 : ℂ) + 1 * (t : ℂ)) := funext sechSq_eq_sechSqC
  rw [hfun, iteratedDeriv_line_ofReal hU sechSqC_differentiableOn 0 1 isOpen_univ hmem k (mem_univ τ), one_pow, one_mul]
  set z0 : ℂ := (0 : ℂ) + 1 * (τ : ℂ) with hz0
  have hz0' : z0 = (τ : ℂ) := by simp [hz0]
  have hclosed : closedBall z0 (1 / 2) ⊆ {z : ℂ | |z.im| < 1} := fun z hz => by
    have h1 : ‖z - z0‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have h2 := abs_le.mp ((Complex.abs_im_le_norm (z - z0)).trans h1)
    have h4 : (z - z0).im = z.im := by simp [hz0']
    show |z.im| < 1
    rw [abs_lt]; constructor <;> linarith
  have hball : DiffContOnCl ℂ sechSqC (ball z0 (1 / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z0 (by norm_num)]
    exact sechSqC_differentiableOn.mono hclosed
  have hC : ∀ z ∈ sphere z0 (1 / 2), ‖sechSqC z‖ ≤ 8 * Real.exp (π / 2) * Real.exp (-(π * |τ|)) := fun z hz => by
    have h1 : ‖z - z0‖ = 1 / 2 := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have h2 := abs_le.mp ((Complex.abs_im_le_norm (z - z0)).trans h1.le)
    have h2r := abs_le.mp ((Complex.abs_re_le_norm (z - z0)).trans h1.le)
    have h4 : (z - z0).im = z.im := by simp [hz0']
    have h4r : (z - z0).re = z.re - τ := by simp [hz0']
    have hy : |z.im| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hge := norm_cosh_sq_ge hy
    have hcpos : 0 < Real.cosh (π * z.re / 2) := Real.cosh_pos _
    have hnorm : ‖sechSqC z‖ = (‖Complex.cosh ((π : ℂ) * z / 2)‖ ^ 2)⁻¹ := by
      unfold sechSqC; rw [norm_inv, norm_pow]
    rw [hnorm]
    have hcne : 0 < ‖Complex.cosh ((π : ℂ) * z / 2)‖ ^ 2 := by
      have := cosh_ne_zero_of_im_lt (z := z) (by linarith [abs_nonneg z.im])
      positivity
    have hstep : (‖Complex.cosh ((π : ℂ) * z / 2)‖ ^ 2)⁻¹ ≤ (Real.cosh (π * z.re / 2) ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) hge
    refine hstep.trans ?_
    -- `cosh² u / 2 ≥ e^{2|u|}/8`
    have hcosh : Real.exp (|π * z.re / 2|) / 2 ≤ Real.cosh (π * z.re / 2) := by
      rcases le_total 0 (π * z.re / 2) with h0 | h0
      · rw [abs_of_nonneg h0, Real.cosh_eq]
        have : 0 < Real.exp (-(π * z.re / 2)) := Real.exp_pos _
        linarith
      · rw [abs_of_nonpos h0, Real.cosh_eq]
        have : 0 < Real.exp (π * z.re / 2) := Real.exp_pos _
        have e : Real.exp (-(π * z.re / 2)) = Real.exp (-(π * z.re / 2)) := rfl
        linarith [this]
    have hsq : (Real.exp (|π * z.re / 2|) / 2) ^ 2 ≤ Real.cosh (π * z.re / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcosh 2
    have hlow : Real.exp (|π * z.re / 2|) ^ 2 / 8 ≤ Real.cosh (π * z.re / 2) ^ 2 / 2 := by
      nlinarith [hsq]
    have hpos8 : 0 < Real.exp (|π * z.re / 2|) ^ 2 / 8 := by positivity
    refine (inv_anti₀ hpos8 hlow).trans ?_
    rw [inv_div]
    have hx : |τ| - 1 / 2 ≤ |z.re| := by
      have := abs_sub_abs_le_abs_sub τ z.re
      have h5 : |τ - z.re| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      have h6 : |τ| - |z.re| ≤ 1 / 2 := (abs_sub_abs_le_abs_sub τ z.re).trans h5
      linarith
    have habs : |π * z.re / 2| = π * |z.re| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; norm_num
    have hu : Real.exp (|π * z.re / 2|) ^ 2 = Real.exp (π * |z.re|) := by
      rw [pow_two, ← Real.exp_add, habs]; congr 1; ring
    rw [hu, div_eq_mul_inv, ← Real.exp_neg]
    have hexp : Real.exp (-(π * |z.re|)) ≤ Real.exp (π / 2) * Real.exp (-(π * |τ|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, hx]
    nlinarith [hexp]
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num : (0 : ℝ) < 1 / 2) hball hC
  refine hcau.trans (le_of_eq ?_)
  rw [div_pow, one_pow]
  field_simp

end FormalResearch.SignUncertainty
