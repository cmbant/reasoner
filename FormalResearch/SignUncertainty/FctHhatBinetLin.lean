/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.Asymptotics.BinetRemainder
public import FormalResearch.SignUncertainty.FctCompDPart2a

/-!
# Linear vanishing of the Binet factor at `ζ = 0` (`fct:ce-band`, half-disc extension of `A`)

`‖B_c(ζ)‖ ≤ ‖ζ‖/(3c)` for `Re ζ ≤ 1/2` (`B_c(0) = 0`, `‖B_c'‖ ≤ 1/(12 c (1 - Re ζ)²)`), hence `‖e^{B_c(ζ)} - 1‖ ≤ e^{1/12}‖ζ‖/(3c)` on `Re ζ ≤ 1/2`, `‖ζ‖ ≤ 1/4`, `c ≥ 1`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Asymptotics

lemma binetDiff_zero' (c : ℝ) : binetDiff c 0 = 0 := by unfold binetDiff; simp

lemma hasDerivAt_binetDiff {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ.re < 1) :
    HasDerivAt (binetDiff c) (deriv binetRem ((c : ℂ) * (1 - ζ)) * (-(c : ℂ))) ζ := by
  have hw : 0 < ((c : ℂ) * (1 - ζ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
    exact mul_pos hc (sub_pos.mpr hζ)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd_aff : HasDerivAt (fun z : ℂ => (c : ℂ) * (1 - z)) (-(c : ℂ)) ζ := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1) ζ := by simpa using (hasDerivAt_id ζ).const_sub (1 : ℂ)
    exact (h1.const_mul (c : ℂ)).congr_deriv (by ring)
  have h1 := ((binetRem_differentiableOn.differentiableAt (hopen.mem_nhds hw)).hasDerivAt).comp ζ hd_aff
  exact (h1.sub_const (binetRem (c : ℂ)))

lemma norm_deriv_binetDiff_le {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ.re ≤ 1 / 2) :
    ‖deriv (binetDiff c) ζ‖ ≤ 1 / (3 * c) := by
  have hζ1 : ζ.re < 1 := by linarith
  have hw : 0 < ((c : ℂ) * (1 - ζ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
    exact mul_pos hc (sub_pos.mpr hζ1)
  rw [(hasDerivAt_binetDiff hc hζ1).deriv, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h1 := binetRem_iteratedDeriv_norm_le 1 hw
  rw [iteratedDeriv_one] at h1
  have hre : ((c : ℂ) * (1 - ζ)).re = c * (1 - ζ.re) := by
    simp [Complex.mul_re]
  rw [hre] at h1
  have h2 : (1 - ζ.re) ≥ 1 / 2 := by linarith
  have hcpos : 0 < c * (1 - ζ.re) := mul_pos hc (by linarith)
  calc ‖deriv binetRem ((c : ℂ) * (1 - ζ))‖ * c ≤ ((1 : ℕ).factorial : ℝ) / (12 * (c * (1 - ζ.re)) ^ (1 + 1)) * c :=
        mul_le_mul_of_nonneg_right h1 hc.le
    _ ≤ 1 / (3 * c) := by
        have : (c * (1 - ζ.re)) ^ 2 ≥ (c / 2) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
        simp only [Nat.factorial_one, Nat.cast_one]
        rw [show (1 : ℕ) + 1 = 2 by rfl, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg c, mul_pos hc hc]

lemma norm_binetDiff_le_lin {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ.re ≤ 1 / 2) :
    ‖binetDiff c ζ‖ ≤ ‖ζ‖ / (3 * c) := by
  have hconv : Convex ℝ {z : ℂ | z.re ≤ 1 / 2} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at *
    nlinarith
  have hdiff : ∀ x ∈ {z : ℂ | z.re ≤ 1 / 2}, DifferentiableAt ℂ (binetDiff c) x := fun x hx =>
    (hasDerivAt_binetDiff hc (by have : x.re ≤ 1 / 2 := hx; linarith)).differentiableAt
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := binetDiff c) (s := {z : ℂ | z.re ≤ 1 / 2}) (C := 1 / (3 * c))
    hdiff (fun x hx => norm_deriv_binetDiff_le hc hx) hconv (show (0 : ℂ) ∈ {z : ℂ | z.re ≤ 1 / 2} by simp) hζ
  rw [binetDiff_zero', sub_zero, sub_zero] at this
  calc ‖binetDiff c ζ‖ ≤ 1 / (3 * c) * ‖ζ‖ := this
    _ = ‖ζ‖ / (3 * c) := by ring

/-- `‖e^{B_c(ζ)} - 1‖ ≤ e^{1/12} ‖ζ‖ / (3c)` for `Re ζ ≤ 1/2`, `‖ζ‖ ≤ 1/4`, `c ≥ 1`. -/
lemma norm_exp_binetDiff_sub_one_le {c : ℝ} (hc : 1 ≤ c) {ζ : ℂ} (hζ : ζ.re ≤ 1 / 2) (hn : ‖ζ‖ ≤ 1 / 4) :
    ‖Complex.exp (binetDiff c ζ) - 1‖ ≤ Real.exp (1 / 12) * (‖ζ‖ / (3 * c)) := by
  have hc0 : 0 < c := by linarith
  have h1 := norm_binetDiff_le_lin hc0 hζ
  have h2 : ‖binetDiff c ζ‖ ≤ 1 / 12 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact (FormalResearch.SignUncertainty.FctCompD.norm_cexp_sub_one_le h2).trans
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

/-- info: 'FormalResearch.SignUncertainty.norm_exp_binetDiff_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_exp_binetDiff_sub_one_le

end FormalResearch.SignUncertainty
