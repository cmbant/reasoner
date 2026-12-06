/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelCE
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.UctOuterGrowth

/-!
# Analytic bounds for the Cohn--Elkies kernel factor `ctHGk .ce (-1)` (inputs of `fct:warp-asymp` (1))

Paper I, `constant_terms_five.tex`, Section 3: for `H_0 = H_CE` and `ε = -1` the integrand of `I_ε(L₁, α)` contains
`H_CE(ζ)/G_-(ζ)`, which is `ctHGk .ce (-1) ζ` (`FctKernelCE`). This file proves the kernel-level analogues of the `H_*` bounds of
`FctWarpAdmiss` (`ctHG_continuousOn`, `ctHG_far`) for the CE kernel:

* `ctZK_ce_norm_far`: `‖ζ²(1-ζ)² H_CE(ζ)‖ ≤ 4π²(1+|Im ζ|)⁴ e^{-π|Im ζ|}` on the closed strip for `|Im ζ| ≥ 1/2`;
* `ctHGk_ce_far`: `‖ctHGk .ce (-1) ζ‖ ≤ K (1+|Im ζ|)⁶ e^{-π|Im ζ|}` on the closed strip for `|Im ζ| ≥ 1/2`;
* `ctHGk_ce_continuousOn`: continuity on `closedStrip ∖ {0, 1}`.

Not in this file: the near-zero bound `‖ctHGk .ce (-1) ζ‖ ≤ M ‖ζ‖^{-5/2}` (needed for integrability at `0`; `ctHGk_ce_norm_near_closed`, `FctCePreEdgePsiPrep`).

Class: proved, unconditional; no numerical input.
-/
@[expose] public section

open Set Filter Topology
open scoped Real
open FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- `sinh(π|Im ζ|/2)² ≤ |sin(πζ/2)|²`. -/
lemma ce_sinh_sq_le_norm_sin (ζ : ℂ) :
    Real.sinh (π * |ζ.im| / 2) ^ 2 ≤ ‖Complex.sin (π * ζ / 2)‖ ^ 2 := by
  have h := norm_sin_pi_sq_ge (ζ / 2)
  have e1 : (π : ℂ) * (ζ / 2) = π * ζ / 2 := by ring
  have e2 : (ζ / 2).im = ζ.im / 2 := by simp
  rw [e1, e2] at h
  have e3 : Real.sinh (π * (ζ.im / 2)) ^ 2 = Real.sinh (π * |ζ.im| / 2) ^ 2 := by
    rcases abs_cases ζ.im with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; ring_nf
    · rw [h1, show π * (-ζ.im) / 2 = -(π * ζ.im / 2) by ring, Real.sinh_neg, neg_sq]
      ring_nf
  rw [← e3]
  exact h

/-- `e^{2a}/16 ≤ sinh(a)²` for `a ≥ 1/2`. -/
lemma exp_two_mul_div_sixteen_le_sinh_sq {a : ℝ} (ha : 1 / 2 ≤ a) :
    Real.exp (2 * a) / 16 ≤ Real.sinh a ^ 2 := by
  have hpos : 0 < Real.exp a := Real.exp_pos a
  have hE : 2 ≤ Real.exp a * Real.exp a := by
    have h1 : 1 + 2 * a ≤ Real.exp (2 * a) := by linarith [Real.add_one_le_exp (2 * a)]
    have h2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hinv : (Real.exp a)⁻¹ ≤ Real.exp a / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  have hsh : Real.exp a / 4 ≤ Real.sinh a := by
    rw [Real.sinh_eq, Real.exp_neg]
    linarith
  have hsq : (Real.exp a / 4) ^ 2 ≤ Real.sinh a ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsh 2
  have h2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  nlinarith [hsq]

/-- Lower bound `e^{π|Im ζ|}/16 ≤ |sin(πζ/2)|²` for `|Im ζ| ≥ 1/2`. -/
lemma exp_pi_div_sixteen_le_norm_sin_sq {ζ : ℂ} (hτ : 1 / 2 ≤ |ζ.im|) :
    Real.exp (π * |ζ.im|) / 16 ≤ ‖Complex.sin (π * ζ / 2)‖ ^ 2 := by
  have ha1 : 1 / 2 ≤ π * |ζ.im| / 2 := by
    have := Real.pi_gt_three
    nlinarith [abs_nonneg ζ.im]
  have h1 := exp_two_mul_div_sixteen_le_sinh_sq ha1
  have h2 := ce_sinh_sq_le_norm_sin ζ
  have h3 : Real.exp (2 * (π * |ζ.im| / 2)) = Real.exp (π * |ζ.im|) := by
    congr 1; ring
  rw [h3] at h1
  exact h1.trans h2

/-- `‖ζ²(1-ζ)² H_CE(ζ)‖ ≤ 4π²(1+|Im ζ|)⁴ e^{-π|Im ζ|}` on the closed strip, `|Im ζ| ≥ 1/2`. -/
theorem ctZK_ce_norm_far {ζ : ℂ} (hζ : ζ ∈ closedStrip) (hτ : 1 / 2 ≤ |ζ.im|) :
    ‖ctZK .ce (-1) ζ‖ ≤ 4 * π ^ 2 * (1 + |ζ.im|) ^ 4 * Real.exp (-(π * |ζ.im|)) := by
  have hlow := exp_pi_div_sixteen_le_norm_sin_sq hτ
  have hexpPos : 0 < Real.exp (π * |ζ.im|) := Real.exp_pos _
  have hsinSq : 0 < ‖Complex.sin (π * ζ / 2)‖ ^ 2 := lt_of_lt_of_le (by positivity) hlow
  -- the norm of `H_CE`
  have hH : ‖uctHCE ζ‖ ≤ 4 * π ^ 2 * Real.exp (-(π * |ζ.im|)) := by
    have hn : ‖uctHCE ζ‖ = π ^ 2 / (4 * ‖Complex.sin (π * ζ / 2)‖ ^ 2) := by
      unfold uctHCE
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      simp [abs_of_pos Real.pi_pos]
    rw [hn, div_le_iff₀ (by positivity)]
    have hexp_neg : Real.exp (-(π * |ζ.im|)) * Real.exp (π * |ζ.im|) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : π ^ 2 ≤ 4 * π ^ 2 * Real.exp (-(π * |ζ.im|)) * (4 * ‖Complex.sin (π * ζ / 2)‖ ^ 2) := by
      have h4 : 4 * ‖Complex.sin (π * ζ / 2)‖ ^ 2 ≥ Real.exp (π * |ζ.im|) / 4 := by linarith
      have h5 : 4 * π ^ 2 * Real.exp (-(π * |ζ.im|)) * (4 * ‖Complex.sin (π * ζ / 2)‖ ^ 2) ≥
          4 * π ^ 2 * Real.exp (-(π * |ζ.im|)) * (Real.exp (π * |ζ.im|) / 4) := by
        apply mul_le_mul_of_nonneg_left h4; positivity
      have h6 : 4 * π ^ 2 * Real.exp (-(π * |ζ.im|)) * (Real.exp (π * |ζ.im|) / 4) = π ^ 2 := by
        have : 4 * π ^ 2 * Real.exp (-(π * |ζ.im|)) * (Real.exp (π * |ζ.im|) / 4) =
            π ^ 2 * (Real.exp (-(π * |ζ.im|)) * Real.exp (π * |ζ.im|)) := by ring
        rw [this, hexp_neg, mul_one]
      linarith
    exact hsq
  -- the norms of `ζ`, `1-ζ`
  have hζre0 : 0 ≤ ζ.re := hζ.1
  have hζre1 : ζ.re ≤ 1 := hζ.2
  have hn1 : ‖ζ‖ ≤ 1 + |ζ.im| := by
    have := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_nonneg hζre0] at this
    linarith
  have hn2 : ‖1 - ζ‖ ≤ 1 + |ζ.im| := by
    have := Complex.norm_le_abs_re_add_abs_im (1 - ζ)
    have hr : |(1 - ζ).re| ≤ 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      rw [abs_le]; constructor <;> linarith
    have hi : |(1 - ζ).im| = |ζ.im| := by simp
    linarith
  have hZ : ‖ctZK .ce (-1) ζ‖ = ‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 * ‖uctHCE ζ‖ := by
    unfold ctZK
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
  rw [hZ]
  have hA : ‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 ≤ (1 + |ζ.im|) ^ 2 * (1 + |ζ.im|) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn1 2) (pow_le_pow_left₀ (norm_nonneg _) hn2 2)
      (by positivity) (by positivity)
  calc ‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 * ‖uctHCE ζ‖
      ≤ (1 + |ζ.im|) ^ 2 * (1 + |ζ.im|) ^ 2 * (4 * π ^ 2 * Real.exp (-(π * |ζ.im|))) :=
        mul_le_mul hA hH (norm_nonneg _) (by positivity)
    _ = 4 * π ^ 2 * (1 + |ζ.im|) ^ 4 * Real.exp (-(π * |ζ.im|)) := by ring


/-- `ctHGk .ce (-1)` far bound: `‖ctHGk .ce (-1) ζ‖ ≤ K (1+|Im ζ|)⁶ e^{-π|Im ζ|}` on the closed strip, `|Im ζ| ≥ 1/2`. -/
theorem ctHGk_ce_far : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ closedStrip, 1 / 2 ≤ |ζ.im| →
    ‖ctHGk .ce (-1) ζ‖ ≤ K * ((1 + |ζ.im|) ^ 6 * Real.exp (-(π * |ζ.im|))) := by
  obtain ⟨Ce, hCe⟩ := norm_exp_neg_outerHbar_le
  have hCe0 : 0 ≤ max Ce 0 := le_max_right _ _
  have hq : (0 : ℝ) < (1 / 2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  refine ⟨4 * π ^ 2 * max Ce 0 / ((1 / 2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)),
    by positivity, fun ζ hζ hτ => ?_⟩
  set x : ℝ := |ζ.im| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hZ := ctZK_ce_norm_far hζ hτ
  have hE : ‖Complex.exp (-outerHbar ζ)‖ ≤ max Ce 0 * (1 + x) ^ 2 := by
    refine (hCe ζ hζ).trans ?_
    have h1 : 1 + ζ.im ^ 2 ≤ (1 + x) ^ 2 := by
      have := sq_abs ζ.im
      nlinarith
    calc Ce * (1 + ζ.im ^ 2) ≤ max Ce 0 * (1 + ζ.im ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max Ce 0 * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h1 hCe0
  have hnζ : (1 / 2 : ℝ) ≤ ‖ζ‖ := hτ.trans (Complex.abs_im_le_norm ζ)
  have hn1 : (1 / 2 : ℝ) ≤ ‖1 - ζ‖ := by
    have := Complex.abs_im_le_norm (1 - ζ)
    simp at this; exact hτ.trans this
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hnζ)
  have h1ne : 1 - ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn1)
  have e2 : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ ‖ζ‖ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hnζ (by norm_num)
  have e3 : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ ‖1 - ζ‖ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hn1 (by norm_num)
  have hden : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ ‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ) :=
    mul_le_mul e2 e3 hq.le (lt_of_lt_of_le hq e2).le
  have hnum : ‖ctZK .ce (-1) ζ‖ * ‖Complex.exp (-outerHbar ζ)‖ ≤
      (4 * π ^ 2 * (1 + x) ^ 4 * Real.exp (-(π * x))) * (max Ce 0 * (1 + x) ^ 2) := by
    gcongr
  have hpos : 0 ≤ (4 * π ^ 2 * (1 + x) ^ 4 * Real.exp (-(π * x))) * (max Ce 0 * (1 + x) ^ 2) := by positivity
  have hrw : ‖ctHGk .ce (-1) ζ‖ = ‖ctZK .ce (-1) ζ‖ * ‖Complex.exp (-outerHbar ζ)‖ /
      (‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ)) := by
    unfold ctHGk
    rw [norm_div, norm_mul (ζ ^ (5 / 2 : ℂ)), norm_mul (ctZK .ce (-1) ζ), ctHG_norm_cpow hζ0,
      ctHG_norm_cpow h1ne]
  rw [hrw, div_le_iff₀ (lt_of_lt_of_le (mul_pos hq hq) hden)]
  calc ‖ctZK .ce (-1) ζ‖ * ‖Complex.exp (-outerHbar ζ)‖
      ≤ (4 * π ^ 2 * (1 + x) ^ 4 * Real.exp (-(π * x))) * (max Ce 0 * (1 + x) ^ 2) := hnum
    _ = 4 * π ^ 2 * max Ce 0 / ((1 / 2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) * ((1 + x) ^ 6 * Real.exp (-(π * x))) *
          ((1 / 2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) := by field_simp
    _ ≤ _ := by gcongr

/-- `ctHGk .ce (-1)` is continuous on `closedStrip ∖ {0, 1}` (the CE analogue of `ctHG_continuousOn`). -/
lemma ctHGk_ce_continuousOn :
    ContinuousOn (ctHGk .ce (-1)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} := by
  have hsinne : ∀ ζ ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}, Complex.sin (π * ζ / 2) ≠ 0 := by
    intro ζ hζ hs
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hs
    have hζn : ζ = 2 * (n : ℂ) := by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      apply mul_right_cancel₀ hπ
      linear_combination 2 * hn
    have hre : ζ.re = 2 * (n : ℝ) := by rw [hζn]; simp
    have hr0 := hζ.1.1
    have hr1 := hζ.1.2
    have hn1 : (n : ℝ) < 1 := by linarith
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have hn1' : n < 1 := by exact_mod_cast hn1
    have hn0' : 0 ≤ n := by exact_mod_cast hn0
    have : n = 0 := by omega
    apply hζ.2.1
    rw [hζn, this]; simp
  have hZ : ContinuousOn (fun ζ : ℂ => ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ)
      {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} := by
    have hs : ContinuousOn (fun ζ : ℂ => Complex.sin (π * ζ / 2)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} :=
      (by fun_prop : Continuous fun ζ : ℂ => Complex.sin (π * ζ / 2)).continuousOn
    have hH : ContinuousOn uctHCE {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} := by
      unfold uctHCE
      refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (hs.pow 2)) fun ζ hζ => ?_
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsinne ζ hζ))
    exact ((by fun_prop : Continuous fun ζ : ℂ => ζ ^ 2).continuousOn.mul
      ((by fun_prop : Continuous fun ζ : ℂ => (1 - ζ) ^ 2).continuousOn)).mul hH
  have hH : ContinuousOn outerHbar closedStrip := continuousOn_outerHbar
  have hmem1 : ∀ ζ : ℂ, ζ ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} → 1 - ζ ∈ closedStrip := fun ζ hζ =>
    ⟨by simp [hζ.1.2], by simp [hζ.1.1]⟩
  have hslit : ∀ ζ ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}, ζ ∈ Complex.slitPlane := fun ζ hζ =>
    mem_slit_of_closedStrip hζ.1 hζ.2.1
  have hslit1 : ∀ ζ ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}, 1 - ζ ∈ Complex.slitPlane := fun ζ hζ =>
    mem_slit_of_closedStrip (hmem1 ζ hζ) (fun h => hζ.2.2 (by linear_combination -h))
  have hp : DifferentiableOn ℂ (fun ζ : ℂ => ζ ^ (5 / 2 : ℂ)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} :=
    DifferentiableOn.cpow differentiableOn_id (differentiableOn_const _) hslit
  have hq : DifferentiableOn ℂ (fun ζ : ℂ => (1 - ζ) ^ (5 / 2 : ℂ)) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.sub differentiableOn_id) (differentiableOn_const _) hslit1
  unfold ctHGk ctZK
  have hsub : {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} ⊆ closedStrip := fun ζ hζ => hζ.1
  refine (hZ.mul (hH.mono hsub).neg.cexp).div (hp.continuousOn.mul hq.continuousOn) fun ζ hζ => ?_
  have h1 : ζ ^ (5 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩; exact hζ.2.1 h
  have h2 : (1 - ζ) ^ (5 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩; exact hζ.2.2 (by linear_combination -h)
  exact mul_ne_zero h1 h2


/-- `sin(πζ/2) ≠ 0` for `ζ ≠ 0` with `‖ζ‖ < 2`. -/
lemma ce_sin_ne_zero_of_small {ζ : ℂ} (h0 : ζ ≠ 0) (hn : ‖ζ‖ < 2) : Complex.sin (π * ζ / 2) ≠ 0 := by
  intro hs
  obtain ⟨n, hn'⟩ := Complex.sin_eq_zero_iff.mp hs
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hζn : ζ = 2 * (n : ℂ) := by
    apply mul_right_cancel₀ hπ
    linear_combination 2 * hn'
  have hnI : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
  have hnorm : ‖ζ‖ = 2 * |(n : ℝ)| := by
    rw [hζn, norm_mul, hnI]
    norm_num
  have hn1 : |(n : ℝ)| < 1 := by linarith
  have hn2 : n = 0 := by
    have h' : |n| < 1 := by exact_mod_cast hn1
    have h'' := abs_lt.mp h'
    omega
  apply h0
  rw [hζn, hn2]; simp

/-- Near-zero bound for the CE kernel: `‖ctHGk .ce (-1) ζ‖ ≤ MH ‖ζ‖^{-5/2}` for `0 < ‖ζ‖ ≤ 1/2` on the closed strip. -/
theorem ctHGk_ce_near : ∃ MH : ℝ, 0 ≤ MH ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 2 →
    ‖ctHGk .ce (-1) ζ‖ ≤ MH * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := by
  set F : ℂ → ℂ := fun ζ => (1 - ζ) ^ 2 * sincInv (π * ζ / 2) ^ 2 with hF
  set K : Set ℂ := closedStrip ∩ Metric.closedBall (0 : ℂ) (1 / 2) with hKdef
  have hcl : IsClosed closedStrip :=
    (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const)
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) (1 / 2)).inter_left hcl
  have hd : ∀ ζ ∈ K, DifferentiableAt ℂ (fun ζ : ℂ => sincInv (π * ζ / 2)) ζ := by
    intro ζ hζ
    have hb : ‖ζ‖ ≤ 1 / 2 := by simpa using hζ.2
    have hz : ∀ n : ℤ, n ≠ 0 → π * ζ / 2 ≠ n * π := by
      intro n hn heq
      have hnorm : ‖(π : ℂ) * ζ / 2‖ ≤ π / 4 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        norm_num
        nlinarith [Real.pi_pos]
      have hnI : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
      rw [heq, norm_mul, hnI, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hnorm
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have : 0 < |(n : ℝ)| := abs_pos.mpr this
        have hint : (0 : ℤ) < |n| := by exact_mod_cast this
        have : (1 : ℤ) ≤ |n| := hint
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    have hinner : DifferentiableAt ℂ (fun ζ : ℂ => π * ζ / 2) ζ := by fun_prop
    exact DifferentiableAt.comp (g := sincInv) (f := fun ζ : ℂ => π * ζ / 2) ζ (differentiableAt_sincInv hz) hinner
  have hFc : ContinuousOn F K := by
    intro ζ hζ
    have h1 : ContinuousWithinAt (fun ζ : ℂ => (1 - ζ) ^ 2) K ζ := by fun_prop
    have h2 : ContinuousWithinAt (fun ζ : ℂ => sincInv (π * ζ / 2) ^ 2) K ζ :=
      ((hd ζ hζ).continuousAt.pow 2).continuousWithinAt
    exact h1.mul h2
  have hGc : ContinuousOn (fun ζ : ℂ => F ζ * Complex.exp (-outerHbar ζ)) K :=
    hFc.mul ((continuousOn_outerHbar.mono Set.inter_subset_left).neg.cexp)
  obtain ⟨MG, hMG⟩ := hKc.exists_bound_of_continuousOn hGc
  have hq : (0 : ℝ) < (1 / 2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  refine ⟨|MG| / (1 / 2 : ℝ) ^ (5 / 2 : ℝ), by positivity, fun ζ hζ hζ0 hb => ?_⟩
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hζK : ζ ∈ K := ⟨hζ, by simpa using hb⟩
  have h1ζ : (1 / 2 : ℝ) ≤ ‖1 - ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ζ
    simp at this; linarith
  have h1ne : (1 - ζ) ≠ 0 := by intro h; rw [h] at h1ζ; simp at h1ζ; linarith
  have hsin : Complex.sin (π * ζ / 2) ≠ 0 := ce_sin_ne_zero_of_small hζ0 (by linarith)
  have hclosed : ctZK .ce (-1) ζ = F ζ := by
    show ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ = F ζ
    rw [ctZK_ce_closed hsin, hF]
  have hG : ‖F ζ * Complex.exp (-outerHbar ζ)‖ ≤ |MG| := (hMG ζ hζK).trans (le_abs_self _)
  have e3 : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ ‖1 - ζ‖ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1ζ (by norm_num)
  have hp1 : 0 < ‖ζ‖ ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
  have hrw : ‖ctHGk .ce (-1) ζ‖ = ‖F ζ * Complex.exp (-outerHbar ζ)‖ / (‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ)) := by
    unfold ctHGk
    rw [hclosed, norm_div, norm_mul (ζ ^ (5 / 2 : ℂ)), norm_mul (F ζ), ctHG_norm_cpow hζ0, ctHG_norm_cpow h1ne,
      norm_mul]
  rw [hrw, Real.rpow_neg hn.le, div_le_iff₀ (mul_pos hp1 (lt_of_lt_of_le hq e3))]
  calc ‖F ζ * Complex.exp (-outerHbar ζ)‖ ≤ |MG| := hG
    _ = |MG| / (1 / 2 : ℝ) ^ (5 / 2 : ℝ) * (‖ζ‖ ^ (5 / 2 : ℝ))⁻¹ * ((1 / 2 : ℝ) ^ (5 / 2 : ℝ) * ‖ζ‖ ^ (5 / 2 : ℝ)) := by
        field_simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [hp1]

/-- info: 'FormalResearch.SignUncertainty.ctZK_ce_norm_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_ce_norm_far

/-- info: 'FormalResearch.SignUncertainty.ctHGk_ce_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctHGk_ce_far

/-- info: 'FormalResearch.SignUncertainty.ctHGk_ce_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctHGk_ce_continuousOn

/-- info: 'FormalResearch.SignUncertainty.ctHGk_ce_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctHGk_ce_near


/-- Imaginary-axis near bound for the CE kernel on `(0, 2]`: `‖ctHGk .ce (-1) (τ i)‖ ≤ Cn τ^{-5/2}`. -/
theorem ctHGk_ce_imag_near : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 2 →
    ‖ctHGk .ce (-1) ((τ : ℂ) * Complex.I)‖ ≤ Cn * τ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨MH, hMH0, hnear⟩ := ctHGk_ce_near
  -- compact middle range τ ∈ [1/2, 2] on the imaginary axis (away from 0 and 1)
  have hseg : ContinuousOn (fun τ : ℝ => ctHGk .ce (-1) ((τ : ℂ) * Complex.I)) (Icc (1 / 2 : ℝ) 2) := by
    have hmaps : ∀ τ ∈ Icc (1 / 2 : ℝ) 2, ((τ : ℂ) * Complex.I) ∈ {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1} := by
      intro τ hτ
      refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
      · intro h; have := congrArg Complex.im h; simp at this; linarith [hτ.1]
      · intro h; have := congrArg Complex.im h; simp at this; linarith [hτ.1]
    have hc : ContinuousOn (fun τ : ℝ => ((τ : ℂ) * Complex.I)) (Icc (1 / 2 : ℝ) 2) :=
      (by fun_prop : Continuous fun τ : ℝ => ((τ : ℂ) * Complex.I)).continuousOn
    exact ctHGk_ce_continuousOn.comp hc hmaps
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hseg
  refine ⟨max MH (|M| * 2 ^ (5 / 2 : ℝ)), le_trans hMH0 (le_max_left _ _), ?_⟩
  intro τ hτ0 hτ2
  by_cases hsm : τ ≤ 1 / 2
  · have hn : ‖(τ : ℂ) * Complex.I‖ = τ := by simp [abs_of_pos hτ0]
    have hζ : (τ : ℂ) * Complex.I ∈ closedStrip := ⟨by simp, by simp⟩
    have hζ0 : (τ : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have := hnear ((τ : ℂ) * Complex.I) hζ hζ0 (by rw [hn]; exact hsm)
    rw [hn] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push_neg at hsm
    have hpos : 0 < τ ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ0 _
    have hτpow : (2 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ τ ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hτ0 hτ2 (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ (5 / 2 : ℝ) * τ ^ (-(5 / 2 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(5 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have := mul_le_mul_of_nonneg_left hτpow (by positivity : (0 : ℝ) ≤ 2 ^ (5 / 2 : ℝ))
      linarith
    have hfin : ‖ctHGk .ce (-1) ((τ : ℂ) * Complex.I)‖ ≤ |M| * 2 ^ (5 / 2 : ℝ) * τ ^ (-(5 / 2 : ℝ)) := by
      have := hM τ ⟨hsm.le, hτ2⟩
      have hMabs : ‖ctHGk .ce (-1) ((τ : ℂ) * Complex.I)‖ ≤ |M| := this.trans (le_abs_self _)
      have : |M| ≤ |M| * (2 ^ (5 / 2 : ℝ) * τ ^ (-(5 / 2 : ℝ))) := by
        have := mul_le_mul_of_nonneg_left h2 (abs_nonneg M); linarith
      nlinarith [abs_nonneg M, hMabs, this]
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end FormalResearch.SignUncertainty
