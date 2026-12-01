/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctRayAmp
public import FormalResearch.SignUncertainty.FctSplittingPsiFarBase
public import FormalResearch.SignUncertainty.FctSplittingPsiNear
public import FormalResearch.SignUncertainty.FctSplittingLeftC2
public import FormalResearch.SignUncertainty.CtOuterU2
public import FormalResearch.SignUncertainty.UctSeedEdgeZT
public import FormalResearch.SignUncertainty.UctSeedEdgeE
public import FormalResearch.SignUncertainty.FctCuspEdgeIbp
public import FormalResearch.SignUncertainty.FctEJCE

/-!
# Imaginary-axis facts for the left-edge bound (`fct:splitting` (2))

Helpers of the uniform left-edge bound `fctPhiC_left_edge_bound` (proved in `FctLeftEdgeBound`):
the purely imaginary `Φ_Mel`/`K₀` bounds, the imaginary-axis derivative and near bounds of the star factor
`ctHG ε` (`ctHG_imag_far_deriv_le`, `ctHG_imag_near_bounds`), the edge estimates, and the kind-indexed
imaginary-axis facts `ctHGk_imag_far_deriv_leK`, `ctHGk_imag_near_boundsK` of `ctHGk kind ε`.

For `H_CE` (`ε = -1` only) the factor is `ctHGk .ce (-1) (τ i) = ctHG (-1) (τ i) · ρ(τ)` with `ρ = rhoCE`
(`ctHGk_ce_imag_eq`, from `ctZK_ce_imag`); the derivative and near bounds then follow by the product rule,
using `1/2 ≤ ρ ≤ 1` and the global bound on `ρ'` (`rhoCE_iteratedDeriv_bdd`). No derivative fields are added to
`KernelBandFacts`.

Class: proved, no hypotheses (the star inputs are the proved star lemmas of this file).
-/


@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.Asymptotics FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Purely imaginary `Φ_Mel` and `K₀` two-sided bounds -/

lemma stripG_imag_im_eq_zero {v : ℝ} (hv : v ≠ 0) :
    (stripG ((v : ℂ) * Complex.I)).im = 0 := by
  have hv_ne : ((v : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
  unfold stripG
  simp only [hv_ne, ↓reduceIte]
  set r : ℝ := Real.pi * v / 2
  have hr : r ≠ 0 := by positivity
  have hr_eq : (π : ℂ) * ((v : ℂ) * Complex.I) / 2 = (r : ℂ) * Complex.I := by
    simp only [r]; push_cast; ring
  have hcos_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hq : 0 < Real.sinh r / (Real.cosh r * r) := by
    rcases lt_or_gt_of_ne hv with h | h
    · have hr0 : r < 0 := by simp only [r]; nlinarith [Real.pi_pos]
      exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr hr0)
        (mul_neg_of_pos_of_neg (Real.cosh_pos r) hr0)
    · have hr0 : 0 < r := by simp only [r]; nlinarith [Real.pi_pos]
      exact div_pos (Real.sinh_pos_iff.mpr hr0) (mul_pos (Real.cosh_pos r) hr0)
  have htan : Complex.tan ((π : ℂ) * ((v : ℂ) * Complex.I) / 2) /
      ((π : ℂ) * ((v : ℂ) * Complex.I) / 2) =
      ((Real.sinh r / (Real.cosh r * r) : ℝ) : ℂ) := by
    rw [hr_eq, Complex.tan_eq_sin_div_cos, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hchc : (Real.cosh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hchc, hrc, hI]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    field_simp [hcos_ne, hr]
  rw [htan, ← Complex.ofReal_log hq.le, Complex.ofReal_im]

lemma stripG_imag_eq_neg_m {v : ℝ} (hv : v ≠ 0) :
    stripG ((v : ℂ) * Complex.I) = (-(hankelEdgeM |v| : ℝ) : ℂ) := by
  have him : (stripG ((v : ℂ) * Complex.I)).im = 0 := stripG_imag_im_eq_zero hv
  have hre : (stripG ((v : ℂ) * Complex.I)).re = -hankelEdgeM |v| := by
    rcases lt_or_gt_of_ne hv with h | h
    · have hpos : 0 < -v := by linarith
      have heq : ((0 : ℝ) : ℂ) + ((-(-v) : ℝ) : ℂ) * Complex.I = (v : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have hn := re_stripG_neg_im (s := 0) (τ := -v) hpos.ne'
      rw [heq] at hn
      rw [hn, re_stripG_imag hpos, abs_of_neg h]
    · have heq : ((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I = (v : ℂ) * Complex.I := by simp
      rw [← heq, re_stripG_imag h, abs_of_pos h]
  apply Complex.ext <;> simp [hre, him]

lemma re_mellinPhi_imag_eq_zero {ξ : ℝ} (hξ : 0 < ξ) (u : ℝ) :
    (mellinPhi ((u : ℂ) * Complex.I) ξ).re = 0 := by
  let ψ : ℝ → ℝ := fun t => (mellinPhi ((t : ℂ) * Complex.I) ξ).re
  have hderiv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t => by
    have ht_abs : |((t : ℂ) * Complex.I).re| < 1 := by simp
    have hmp : HasDerivAt (fun t : ℂ => mellinPhi t ξ)
        (stripG ((t : ℂ) * Complex.I) + Complex.log ((Real.pi : ℂ) ^ 2 * (ξ : ℂ))) ((t : ℂ) * Complex.I) := by
      have hS := hasDerivAt_stripS0Tilde (ζ₀ := (t : ℂ) * Complex.I) ht_abs
      have hl := ((hasDerivAt_id ((t : ℂ) * Complex.I)).mul_const
        (Complex.log ((Real.pi : ℂ) ^ 2 * (ξ : ℂ)))).congr_deriv (one_mul _)
      have hfn : (fun y : ℂ => mellinPhi y ξ) =
          stripS0Tilde + fun y => y * Complex.log ((Real.pi : ℂ) ^ 2 * (ξ : ℂ)) := rfl
      rw [hfn]
      exact hS.add hl
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hmp.comp t hline)
    have hzero : (Complex.reCLM ((stripG ((t : ℂ) * Complex.I) +
        Complex.log ((Real.pi : ℂ) ^ 2 * (ξ : ℂ))) * Complex.I)) = 0 := by
      have him_g : (stripG ((t : ℂ) * Complex.I)).im = 0 := by
        by_cases ht0 : t = 0
        · subst ht0; simp [stripG]
        · exact stripG_imag_im_eq_zero ht0
      have him_log : (Complex.log ((Real.pi : ℂ) ^ 2 * (ξ : ℂ))).im = 0 := by
        have hpos : (0 : ℝ) < Real.pi ^ 2 * ξ := by positivity
        rw [show (Real.pi : ℂ) ^ 2 * (ξ : ℂ) = ((Real.pi ^ 2 * ξ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log hpos.le, Complex.ofReal_im]
      simp [Complex.reCLM_apply, Complex.mul_re, him_g, him_log]
    rw [hzero] at hcomp
    exact hcomp
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) u 0
  simpa [ψ, mellinPhi, stripS0Tilde] using hconst

lemma mellinK0_imag_bounds {c : ℝ} (hc1 : 1 ≤ c) (L1 u : ℝ) :
    Real.exp (-(1 / 6)) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) ≤ ‖mellinK0 c ((u : ℂ) * Complex.I) (fctXi1 L1)‖ ∧
      ‖mellinK0 c ((u : ℂ) * Complex.I) (fctXi1 L1)‖ ≤ Real.exp (1 / 6) := by
  have hcpos : 0 < c := by linarith
  have hre : (mellinPhi ((u : ℂ) * Complex.I) (fctXi1 L1)).re = 0 :=
    re_mellinPhi_imag_eq_zero (fctXi1_pos L1) u
  have hb := binetDiff_norm_le hcpos (ζ := (u : ℂ) * Complex.I) (by simp)
  have hbd : ‖binetDiff c ((u : ℂ) * Complex.I)‖ ≤ 1 / 6 := by
    have h0 : 1 / (12 * c) * (1 / (1 - ((u : ℂ) * Complex.I).re) + 1) ≤ 1 / (12 * 1) * (1 / 1 + 1) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      have h12 : (1 : ℝ) / (12 * c) ≤ 1 / (12 * 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    linarith [hb, h0]
  have hbre : -(1 / 6 : ℝ) ≤ (binetDiff c ((u : ℂ) * Complex.I)).re ∧
      (binetDiff c ((u : ℂ) * Complex.I)).re ≤ 1 / 6 :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans hbd)
  have hnorm_base : ‖1 - (u : ℂ) * Complex.I‖ = Real.sqrt (1 + u ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp [Complex.sub_re, Complex.sub_im]
  have hcpow : ‖(1 - (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ = (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hneg_half : -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hneg_half, Complex.norm_cpow_real, hnorm_base, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have h1u : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hcp_le : (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1u (by norm_num)
  unfold mellinK0
  rw [norm_mul, norm_mul, hcpow, Complex.norm_exp, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre, mul_zero, Real.exp_zero, mul_one]
  constructor
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbre.1) (by positivity)).trans_eq (mul_comm _ _)
  · calc (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) * Real.exp (binetDiff c ((u : ℂ) * Complex.I)).re
        ≤ 1 * Real.exp (1 / 6) := mul_le_mul hcp_le (Real.exp_le_exp.mpr hbre.2) (by positivity) zero_le_one
      _ = Real.exp (1 / 6) := one_mul _

/-! ### 2. Bounded derivative of `outerHbar(iτ)` and near/far bounds on `ctHG(iτ)` -/

lemma uR1_abs_le_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |uR1 t| ≤ C := by
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_uR1.continuousOn
  have hB0_nn : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0 ⟨by norm_num, by norm_num⟩)
  have hw_far : ∀ t : ℝ, 1 ≤ t → |w1 t| ≤ 2 * π + 2 := fun t ht => by
    have ht0 : 0 < t := by linarith
    have hpt : 0 ≤ π * t := by positivity
    have hsh_ge : π * t ≤ Real.sinh (π * t) := Real.self_le_sinh_iff.mpr hpt
    have hsh_pos : 0 < Real.sinh (π * t) := lt_of_lt_of_le (by positivity) hsh_ge
    have hcosh_le : Real.cosh (π * t) ≤ 2 * Real.sinh (π * t) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have he1 : (4 : ℝ) ≤ Real.exp (2 * (π * t)) := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hesq : (4 : ℝ) ≤ Real.exp 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        exact hesq.trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three]))
      have hexp : Real.exp (-(π * t)) ≤ (1 / 4 : ℝ) * Real.exp (π * t) := by
        have hm : Real.exp (-(π * t)) * Real.exp (2 * (π * t)) = Real.exp (π * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hm]
        calc Real.exp (-(π * t)) = Real.exp (-(π * t)) * (1 / 4 * 4) := by ring
          _ ≤ Real.exp (-(π * t)) * (1 / 4 * Real.exp (2 * (π * t))) := by gcongr
          _ = 1 / 4 * (Real.exp (-(π * t)) * Real.exp (2 * (π * t))) := by ring
      have := Real.exp_pos (π * t)
      linarith
    have hpi_term : |π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2| ≤ 2 * π / t := by
      rw [abs_of_pos (by positivity)]
      calc π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2
          ≤ π ^ 2 * (2 * Real.sinh (π * t)) / Real.sinh (π * t) ^ 2 := by gcongr
        _ = 2 * π ^ 2 / Real.sinh (π * t) := by
            have := hsh_pos.ne'; field_simp
        _ ≤ 2 * π ^ 2 / (π * t) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_ge
        _ = 2 * π / t := by
            have := Real.pi_pos.ne'; field_simp
    have hmP : |mP1 t| ≤ (1 + 2 * π) / t := by
      unfold mP1
      have ht1 : 1 / t ^ 2 ≤ 1 / t := one_div_le_one_div_of_le ht0 (by nlinarith)
      calc |-1 / t ^ 2 + π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2|
          ≤ |-1 / t ^ 2| + |π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2| := abs_add_le _ _
        _ = 1 / t ^ 2 + |π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2| := by
            rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
        _ ≤ 1 / t + 2 * π / t := by linarith [ht1, hpi_term]
        _ = (1 + 2 * π) / t := by ring
    have ha : |mP1 t / mPrime t| ≤ 2 * (1 + 2 * π) := by
      rw [abs_div, abs_of_pos (mPrime_pos ht0), div_eq_mul_one_div]
      calc |mP1 t| * (1 / mPrime t) ≤ ((1 + 2 * π) / t) * (2 * t) :=
            mul_le_mul hmP (inv_mPrime_le ht) (one_div_nonneg.mpr (mPrime_pos ht0).le) (by positivity)
        _ = 2 * (1 + 2 * π) := by field_simp [ht0.ne']
    have h2 : |1 / t| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one ht0]; exact ht
    have h3 : |2 * t / (1 + t ^ 2)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg (t - 1)]
    unfold w1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htr1 := abs_sub (mP1 t / mPrime t - 1 / t) (2 * t / (1 + t ^ 2))
    have htr2 := abs_sub (mP1 t / mPrime t) (1 / t)
    linarith
  refine ⟨max B0 (2 * π + 2), by positivity, fun t => ?_⟩
  rcases le_or_gt 1 |t| with h1 | h1
  · rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h1
      rw [uR1_eq (by linarith)]
      exact (hw_far t h1).trans (le_max_right _ _)
    · rw [abs_of_nonpos h0] at h1
      have e : uR1 t = -uR1 (-t) := by rw [uR1_neg]; ring
      rw [e, abs_neg, uR1_eq (by linarith)]
      exact (hw_far (-t) h1).trans (le_max_right _ _)
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    have hb := hB0 t hmem
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)

lemma outerHbar_imag_deriv_le : ∃ C_h : ℝ, 0 ≤ C_h ∧
    ContDiff ℝ 2 (fun τ : ℝ => Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) ∧
    ∀ τ : ℝ, ‖deriv (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) τ‖ ≤ C_h := by
  obtain ⟨Cu, hCu0, hu1⟩ := uR1_abs_le_const
  obtain ⟨Cθ, hCθ0, _, ht1, _⟩ := theta_env
  obtain ⟨_, ha1, _⟩ := arctan_env
  have hθcd : ContDiff ℝ 2 (outerTheta (-1)) := (contDiff_outerTheta (-1)).of_le (by simp)
  have hucd : ContDiff ℝ 2 uR := contDiff_uR.of_le (by simp)
  have hfun : (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) = fun s : ℝ =>
      ((uR s : ℝ) : ℂ) + Complex.I * ((outerTheta (-1) s : ℝ) : ℂ) + Complex.I * ((Real.arctan s : ℝ) : ℂ) := by
    funext s; rw [mul_comm (s : ℂ) Complex.I, outerHbar_edge]
  have hcd : ContDiff ℝ 2 (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) := by
    rw [hfun]
    have h1 : ContDiff ℝ 2 (fun s : ℝ => ((uR s : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hucd
    have h2 : ContDiff ℝ 2 (fun s : ℝ => ((outerTheta (-1) s : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hθcd
    have h3 : ContDiff ℝ 2 (fun s : ℝ => ((Real.arctan s : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp Real.contDiff_arctan
    exact (h1.add (contDiff_const.mul h2)).add (contDiff_const.mul h3)
  refine ⟨Cu + Cθ + 1, by positivity, hcd.neg.cexp, fun τ => ?_⟩
  have hdu : HasDerivAt (fun s : ℝ => ((uR s : ℝ) : ℂ)) ((uR1 τ : ℝ) : ℂ) τ :=
    (hasDerivAt_uR τ).ofReal_comp
  have hdθ : HasDerivAt (fun s : ℝ => Complex.I * ((outerTheta (-1) s : ℝ) : ℂ))
      (Complex.I * ((deriv (outerTheta (-1)) τ : ℝ) : ℂ)) τ :=
    (((hθcd.differentiable (by simp)) τ).hasDerivAt.ofReal_comp).const_mul Complex.I
  have hda : HasDerivAt (fun s : ℝ => Complex.I * ((Real.arctan s : ℝ) : ℂ))
      (Complex.I * ((deriv Real.arctan τ : ℝ) : ℂ)) τ :=
    (((Real.contDiff_arctan (n := 2)).differentiable (by simp) τ).hasDerivAt.ofReal_comp).const_mul Complex.I
  have hdsum : HasDerivAt (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I))
      (((uR1 τ : ℝ) : ℂ) + Complex.I * ((deriv (outerTheta (-1)) τ : ℝ) : ℂ) +
        Complex.I * ((deriv Real.arctan τ : ℝ) : ℂ)) τ := by
    rw [hfun]; exact (hdu.add hdθ).add hda
  rw [hdsum.deriv]
  calc ‖((uR1 τ : ℝ) : ℂ) + Complex.I * ((deriv (outerTheta (-1)) τ : ℝ) : ℂ) +
          Complex.I * ((deriv Real.arctan τ : ℝ) : ℂ)‖
      ≤ ‖((uR1 τ : ℝ) : ℂ) + Complex.I * ((deriv (outerTheta (-1)) τ : ℝ) : ℂ)‖ +
          ‖Complex.I * ((deriv Real.arctan τ : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖((uR1 τ : ℝ) : ℂ)‖ + ‖Complex.I * ((deriv (outerTheta (-1)) τ : ℝ) : ℂ)‖ +
          ‖Complex.I * ((deriv Real.arctan τ : ℝ) : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = |uR1 τ| + |deriv (outerTheta (-1)) τ| + |deriv Real.arctan τ| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    _ ≤ Cu + Cθ + 1 := add_le_add (add_le_add (hu1 τ) (ht1 τ)) (ha1 τ)

lemma ctHG_imag_far_deriv_le (ε : ℝ) : ∃ C_d : ℝ, 0 ≤ C_d ∧
    ContDiffOn ℝ 2 (fun τ : ℝ => ctHG ε ((τ : ℂ) * Complex.I)) {τ : ℝ | τ ≠ 0} ∧
    ∀ τ : ℝ, 1 ≤ |τ| →
      ‖ctHG ε ((τ : ℂ) * Complex.I)‖ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) ∧
      ‖deriv (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) τ‖ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
  obtain ⟨CZ, hCZ0, hZ⟩ := env2_seedZi ε
  obtain ⟨Ch, hCh0, hE_cd, hOh_d⟩ := outerHbar_imag_deriv_le
  obtain ⟨CE, hCE⟩ := norm_exp_neg_outerHbar_le
  set CE' := max CE 0
  have hCE'_0 : 0 ≤ CE' := le_max_right _ _
  have hZ_fun : (fun τ : ℝ => uctSeedZ ε ((τ : ℂ) * Complex.I)) =
      fun τ : ℝ => uctSeedZ ε (0 + Complex.I * (τ : ℂ)) := by funext τ; congr 1; ring
  have hE_ub : ∀ τ : ℝ, ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ ≤ CE' * (1 + |τ|) ^ 2 := fun τ => by
    have h1 := hCE ((τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
    have h1' : ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ ≤ CE * (1 + |τ| ^ 2) := by
      rw [sq_abs]; simpa using h1
    have hle1 : CE * (1 + |τ| ^ 2) ≤ CE' * (1 + |τ| ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hle2 : CE' * (1 + |τ| ^ 2) ≤ CE' * (1 + |τ|) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg τ]) hCE'_0
    exact h1'.trans (hle1.trans hle2)
  have hE_d1 : ∀ τ : ℝ, ‖deriv (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ‖ ≤
      Ch * CE' * (1 + |τ|) ^ 2 := fun τ => by
    have hfun : (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) = fun s : ℝ =>
        ((uR s : ℝ) : ℂ) + Complex.I * ((outerTheta (-1) s : ℝ) : ℂ) + Complex.I * ((Real.arctan s : ℝ) : ℂ) := by
      funext s; rw [mul_comm (s : ℂ) Complex.I, outerHbar_edge]
    have hd_cd : ContDiff ℝ 2 (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) := by
      rw [hfun]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_uR.of_le (by simp))).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_outerTheta (-1)).of_le (by simp))))).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_arctan))
    have hd : HasDerivAt (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I))
        (deriv (fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) τ) τ :=
      ((hd_cd.differentiable (by simp)) τ).hasDerivAt
    have he := hd.neg.cexp
    have he_eq : (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) =
        (fun x : ℝ => Complex.exp ((-fun s : ℝ => outerHbar ((s : ℂ) * Complex.I)) x)) := rfl
    rw [he_eq, he.deriv, norm_mul, norm_neg]
    exact (mul_le_mul (hE_ub τ) (hOh_d τ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hRS_c2 : ContDiffOn ℝ 2 (fun τ : ℝ => edgeR τ * edgeS τ) {τ : ℝ | τ ≠ 0} :=
    edgeR_EJ.c2.mul edgeS_EJ.c2
  have hRS_bd : ∀ τ : ℝ, 1 ≤ |τ| →
      ‖edgeR τ * edgeS τ‖ ≤ 32 * (1 + |τ|) ^ (-5 : ℝ) ∧
      ‖deriv (fun s : ℝ => edgeR s * edgeS s) τ‖ ≤ 320 * (1 + |τ|) ^ (-5 : ℝ) := fun τ hτ => by
    have hτ0 : τ ≠ 0 := fun h => by rw [h, abs_zero] at hτ; norm_num at hτ
    have hτpos : 0 < |τ| := abs_pos.mpr hτ0
    have h1τ : (0 : ℝ) < 1 + |τ| := by linarith
    have hτ_ge : (1 / 2 : ℝ) * (1 + |τ|) ≤ |τ| := by linarith
    have hS0 : ‖edgeS τ‖ = |τ| ^ (-(5 / 2 : ℝ)) := norm_cpow_line_I hτ0 (-(5 / 2))
    have hR0 : ‖edgeR τ‖ ≤ |τ| ^ (-(5 / 2 : ℝ)) := by
      have hz0 : (1 : ℂ) + (-Complex.I) * (τ : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      unfold edgeR
      rw [Complex.norm_cpow_of_ne_zero hz0]
      simp only [Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      have him_ge : |τ| ≤ ‖(1 : ℂ) + (-Complex.I) * (τ : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm ((1 : ℂ) + (-Complex.I) * (τ : ℂ))
      exact Real.rpow_le_rpow_of_nonpos hτpos him_ge (by norm_num)
    have hS1 : ‖deriv edgeS τ‖ ≤ (5 / 2 : ℝ) * |τ| ^ (-(5 / 2 : ℝ)) := by
      have hd := (cpow_line_deriv (0 : ℂ) Complex.I (((-(5 / 2) : ℝ)) : ℂ) isOpen_ne
        (fun t ht => slit_I ht) hτ0).1
      have e : (((-(5 / 2) : ℝ) : ℂ) - 1) = (((-(7 / 2) : ℝ)) : ℂ) := by push_cast; ring
      show ‖deriv edgeS τ‖ ≤ _
      unfold edgeS
      rw [hd, e, norm_mul, norm_mul, norm_cpow_line_I hτ0]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, Complex.norm_I, mul_one]
      have hsub : |τ| ^ (-(7 / 2 : ℝ)) ≤ |τ| ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
      calc |(5 / 2 : ℝ)| * |τ| ^ (-(7 / 2 : ℝ)) = (5 / 2 : ℝ) * |τ| ^ (-(7 / 2 : ℝ)) := by norm_num
        _ ≤ (5 / 2 : ℝ) * |τ| ^ (-(5 / 2 : ℝ)) := by gcongr
    have hR1 : ‖deriv edgeR τ‖ ≤ (5 / 2 : ℝ) * |τ| ^ (-(5 / 2 : ℝ)) := by
      have hd := (cpow_line_deriv (1 : ℂ) (-Complex.I) (((-(5 / 2) : ℝ)) : ℂ) isOpen_ne
        (fun t _ => slit_one_sub t) hτ0).1
      have e : (((-(5 / 2) : ℝ) : ℂ) - 1) = (((-(7 / 2) : ℝ)) : ℂ) := by push_cast; ring
      have hz0 : (1 : ℂ) + (-Complex.I) * (τ : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      have him_ge : |τ| ≤ ‖(1 : ℂ) + (-Complex.I) * (τ : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm ((1 : ℂ) + (-Complex.I) * (τ : ℂ))
      show ‖deriv edgeR τ‖ ≤ _
      unfold edgeR
      rw [hd, e, norm_mul, norm_mul, Complex.norm_cpow_of_ne_zero hz0]
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, mul_one,
        Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      have hpow : ‖(1 : ℂ) + (-Complex.I) * (τ : ℂ)‖ ^ (-(7 / 2 : ℝ)) ≤ |τ| ^ (-(7 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hτpos him_ge (by norm_num)
      have hsub : |τ| ^ (-(7 / 2 : ℝ)) ≤ |τ| ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
      calc |(5 / 2 : ℝ)| * ‖(1 : ℂ) + (-Complex.I) * (τ : ℂ)‖ ^ (-(7 / 2 : ℝ))
          = (5 / 2 : ℝ) * ‖(1 : ℂ) + (-Complex.I) * (τ : ℂ)‖ ^ (-(7 / 2 : ℝ)) := by norm_num
        _ ≤ (5 / 2 : ℝ) * |τ| ^ (-(7 / 2 : ℝ)) := by gcongr
        _ ≤ (5 / 2 : ℝ) * |τ| ^ (-(5 / 2 : ℝ)) := by gcongr
    have hpow_cmp : |τ| ^ (-(5 / 2 : ℝ)) ≤ 2 ^ (5 / 2 : ℝ) * (1 + |τ|) ^ (-(5 / 2 : ℝ)) := by
      have h1 : |τ| ^ (-(5 / 2 : ℝ)) ≤ ((1 / 2 : ℝ) * (1 + |τ|)) ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hτ_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) h1τ.le,
        show (1 / 2 : ℝ) ^ (-(5 / 2 : ℝ)) = 2 ^ (5 / 2 : ℝ) by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]] at h1
      exact h1
    have h25_sq : (2 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 32 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hadd52 : (1 + |τ|) ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ (-(5 / 2 : ℝ)) = (1 + |τ|) ^ (-5 : ℝ) := by
      rw [← Real.rpow_add h1τ]; congr 1; norm_num
    constructor
    · calc ‖edgeR τ * edgeS τ‖ = ‖edgeR τ‖ * ‖edgeS τ‖ := norm_mul _ _
        _ ≤ |τ| ^ (-(5 / 2 : ℝ)) * |τ| ^ (-(5 / 2 : ℝ)) := by rw [hS0]; gcongr
        _ ≤ ((2 : ℝ) ^ (5 / 2 : ℝ) * (1 + |τ|) ^ (-(5 / 2 : ℝ))) *
              ((2 : ℝ) ^ (5 / 2 : ℝ) * (1 + |τ|) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul hpow_cmp hpow_cmp (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ)) *
              ((1 + |τ|) ^ (-(5 / 2 : ℝ)) * (1 + |τ|) ^ (-(5 / 2 : ℝ))) := by ring
        _ ≤ 32 * (1 + |τ|) ^ (-5 : ℝ) := by rw [hadd52]; gcongr
    · have hnh : {t : ℝ | t ≠ 0} ∈ 𝓝 τ := isOpen_ne.mem_nhds hτ0
      have hdR : DifferentiableAt ℝ edgeR τ := ((edgeR_EJ.c2.differentiableOn (by norm_num)).differentiableAt hnh)
      have hdS : DifferentiableAt ℝ edgeS τ := ((edgeS_EJ.c2.differentiableOn (by norm_num)).differentiableAt hnh)
      have hderiv_eq : deriv (fun s : ℝ => edgeR s * edgeS s) τ = deriv edgeR τ * edgeS τ + edgeR τ * deriv edgeS τ :=
        deriv_mul hdR hdS
      rw [hderiv_eq]
      calc ‖deriv edgeR τ * edgeS τ + edgeR τ * deriv edgeS τ‖
          ≤ ‖deriv edgeR τ‖ * ‖edgeS τ‖ + ‖edgeR τ‖ * ‖deriv edgeS τ‖ := by
              simpa [norm_mul] using norm_add_le (deriv edgeR τ * edgeS τ) (edgeR τ * deriv edgeS τ)
        _ ≤ ((5 / 2 : ℝ) * |τ| ^ (-(5 / 2 : ℝ))) * |τ| ^ (-(5 / 2 : ℝ)) +
              |τ| ^ (-(5 / 2 : ℝ)) * ((5 / 2 : ℝ) * |τ| ^ (-(5 / 2 : ℝ))) := by
              rw [hS0]; exact add_le_add (mul_le_mul_of_nonneg_right hR1 (by positivity))
                (mul_le_mul hR0 hS1 (norm_nonneg _) (by positivity))
        _ = 5 * (|τ| ^ (-(5 / 2 : ℝ)) * |τ| ^ (-(5 / 2 : ℝ))) := by ring
        _ ≤ 5 * (32 * (1 + |τ|) ^ (-5 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc |τ| ^ (-(5 / 2 : ℝ)) * |τ| ^ (-(5 / 2 : ℝ))
                  ≤ ((2 : ℝ) ^ (5 / 2 : ℝ) * (1 + |τ|) ^ (-(5 / 2 : ℝ))) *
                      ((2 : ℝ) ^ (5 / 2 : ℝ) * (1 + |τ|) ^ (-(5 / 2 : ℝ))) :=
                    mul_le_mul hpow_cmp hpow_cmp (by positivity) (by positivity)
                _ = ((2 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ)) * (1 + |τ|) ^ (-5 : ℝ) := by
                    rw [← hadd52]; ring
                _ ≤ 32 * (1 + |τ|) ^ (-5 : ℝ) := by gcongr
        _ ≤ 320 * (1 + |τ|) ^ (-5 : ℝ) := by linarith [Real.rpow_pos_of_pos h1τ (-5)]
  have hHG_c2 : ContDiffOn ℝ 2 (fun τ : ℝ => ctHG ε ((τ : ℂ) * Complex.I)) {τ : ℝ | τ ≠ 0} := by
    have hZ_cd : ContDiff ℝ 2 (fun τ : ℝ => uctSeedZ ε ((τ : ℂ) * Complex.I)) := by
      rw [hZ_fun]; exact hZ.1
    exact (((hZ_cd.contDiffOn).mul hE_cd.contDiffOn).mul hRS_c2).congr fun τ _ => by
      rw [ctHG_edge]; ring
  set C_d : ℝ := max (CZ * CE' * 32) (CZ * CE' * 320 + CZ * (Ch * CE') * 32 + CZ * CE' * 32)
  refine ⟨C_d, by positivity, hHG_c2, fun τ hτ => ?_⟩
  have hτ0 : τ ≠ 0 := fun h => by rw [h, abs_zero] at hτ; norm_num at hτ
  have h1τ : (0 : ℝ) < 1 + |τ| := by linarith
  have hZ_01 := hZ.2 τ
  rw [← hZ_fun] at hZ_01
  have hZ0 : ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ ≤ CZ * ((1 + |τ|) ^ 4 * Real.exp (-(π * |τ|))) := hZ_01.1
  have hZ1 : ‖deriv (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ‖ ≤
      CZ * ((1 + |τ|) ^ 4 * Real.exp (-(π * |τ|))) := by
    simpa [hZ_fun] using hZ_01.2.1
  obtain ⟨hRS0, hRS1⟩ := hRS_bd τ hτ
  have hpow425 : (1 + |τ|) ^ 4 * (1 + |τ|) ^ 2 * (1 + |τ|) ^ (-5 : ℝ) = 1 + |τ| := by
    rw [show (1 + |τ|) ^ 4 * (1 + |τ|) ^ 2 = (1 + |τ|) ^ ((6 : ℝ)) by norm_cast; ring]
    rw [← Real.rpow_add h1τ]; norm_num
  have hct_eq : (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) =
      fun s : ℝ => (uctSeedZ ε ((s : ℂ) * Complex.I) * Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) *
        (edgeR s * edgeS s) := funext fun s => by rw [ctHG_edge]; ring
  constructor
  · change ‖(fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) τ‖ ≤ _
    rw [hct_eq, norm_mul, norm_mul]
    calc ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ * ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ * ‖edgeR τ * edgeS τ‖
        ≤ (CZ * ((1 + |τ|) ^ 4 * Real.exp (-(π * |τ|)))) * (CE' * (1 + |τ|) ^ 2) * (32 * (1 + |τ|) ^ (-5 : ℝ)) :=
          mul_le_mul (mul_le_mul hZ0 (hE_ub τ) (norm_nonneg _) (by positivity)) hRS0 (norm_nonneg _) (by positivity)
      _ = (CZ * CE' * 32) * ((1 + |τ|) ^ 4 * (1 + |τ|) ^ 2 * (1 + |τ|) ^ (-5 : ℝ)) * Real.exp (-(π * |τ|)) := by ring
      _ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
          rw [hpow425]; gcongr; exact le_max_left _ _
  · have hZ_cd : ContDiff ℝ 2 (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) := by
      rw [hZ_fun]; exact hZ.1
    have hdZ : DifferentiableAt ℝ (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ :=
      (hZ_cd.differentiable (by simp)) τ
    have hdE : DifferentiableAt ℝ (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ :=
      (hE_cd.differentiable (by simp)) τ
    have hdRS : DifferentiableAt ℝ (fun s : ℝ => edgeR s * edgeS s) τ :=
      ((hRS_c2.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hτ0))
    have hder : deriv (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) τ =
        (deriv (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) +
          uctSeedZ ε ((τ : ℂ) * Complex.I) * deriv (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ) *
          (edgeR τ * edgeS τ) +
        (uctSeedZ ε ((τ : ℂ) * Complex.I) * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) *
          deriv (fun s : ℝ => edgeR s * edgeS s) τ := by
      have hct_mul : (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) =
          ((fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) *
            (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I)))) *
          (fun s : ℝ => edgeR s * edgeS s) :=
        funext fun s => by simp only [Pi.mul_apply]; exact congrFun hct_eq s
      rw [hct_mul, deriv_mul (hdZ.mul hdE) hdRS, deriv_mul hdZ hdE, Pi.mul_apply]
    rw [hder]
    have ht1 : ‖deriv (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ‖ *
          ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ * ‖edgeR τ * edgeS τ‖ ≤
        (CZ * CE' * 32) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
      calc _ ≤ (CZ * ((1 + |τ|) ^ 4 * Real.exp (-(π * |τ|)))) * (CE' * (1 + |τ|) ^ 2) * (32 * (1 + |τ|) ^ (-5 : ℝ)) :=
            mul_le_mul (mul_le_mul hZ1 (hE_ub τ) (norm_nonneg _) (by positivity)) hRS0 (norm_nonneg _) (by positivity)
        _ = (CZ * CE' * 32) * ((1 + |τ|) ^ 4 * (1 + |τ|) ^ 2 * (1 + |τ|) ^ (-5 : ℝ)) * Real.exp (-(π * |τ|)) := by ring
        _ = (CZ * CE' * 32) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by rw [hpow425]
    have ht2 : ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ *
          ‖deriv (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ‖ * ‖edgeR τ * edgeS τ‖ ≤
        (CZ * (Ch * CE') * 32) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
      calc _ ≤ (CZ * ((1 + |τ|) ^ 4 * Real.exp (-(π * |τ|)))) * (Ch * CE' * (1 + |τ|) ^ 2) * (32 * (1 + |τ|) ^ (-5 : ℝ)) :=
            mul_le_mul (mul_le_mul hZ0 (hE_d1 τ) (norm_nonneg _) (by positivity)) hRS0 (norm_nonneg _) (by positivity)
        _ = (CZ * (Ch * CE') * 32) * ((1 + |τ|) ^ 4 * (1 + |τ|) ^ 2 * (1 + |τ|) ^ (-5 : ℝ)) * Real.exp (-(π * |τ|)) := by ring
        _ = (CZ * (Ch * CE') * 32) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by rw [hpow425]
    have ht3 : ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ *
          ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ * ‖deriv (fun s : ℝ => edgeR s * edgeS s) τ‖ ≤
        (CZ * CE' * 320) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
      calc _ ≤ (CZ * ((1 + |τ|) ^ 4 * Real.exp (-(π * |τ|)))) * (CE' * (1 + |τ|) ^ 2) * (320 * (1 + |τ|) ^ (-5 : ℝ)) :=
            mul_le_mul (mul_le_mul hZ0 (hE_ub τ) (norm_nonneg _) (by positivity)) hRS1 (norm_nonneg _) (by positivity)
        _ = (CZ * CE' * 320) * ((1 + |τ|) ^ 4 * (1 + |τ|) ^ 2 * (1 + |τ|) ^ (-5 : ℝ)) * Real.exp (-(π * |τ|)) := by ring
        _ = (CZ * CE' * 320) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by rw [hpow425]
    refine (norm_add_le _ _).trans ?_
    calc ‖(deriv (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ *
            Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) +
            uctSeedZ ε ((τ : ℂ) * Complex.I) *
              deriv (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ) *
            (edgeR τ * edgeS τ)‖ +
          ‖uctSeedZ ε ((τ : ℂ) * Complex.I) *
            Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) * deriv (fun s : ℝ => edgeR s * edgeS s) τ‖
        ≤ (‖deriv (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ‖ *
              ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ +
            ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ *
              ‖deriv (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ‖) *
            ‖edgeR τ * edgeS τ‖ +
          ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ *
            ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ *
            ‖deriv (fun s : ℝ => edgeR s * edgeS s) τ‖ := by
          refine add_le_add ?_ (by simp only [norm_mul]; exact le_rfl)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (by simp only [norm_mul]; exact le_rfl)) (norm_nonneg _)
      _ = (‖deriv (fun s : ℝ => uctSeedZ ε ((s : ℂ) * Complex.I)) τ‖ *
            ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ * ‖edgeR τ * edgeS τ‖ +
          ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ *
            ‖deriv (fun s : ℝ => Complex.exp (-outerHbar ((s : ℂ) * Complex.I))) τ‖ * ‖edgeR τ * edgeS τ‖) +
          ‖uctSeedZ ε ((τ : ℂ) * Complex.I)‖ *
            ‖Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))‖ * ‖deriv (fun s : ℝ => edgeR s * edgeS s) τ‖ := by ring
      _ ≤ ((CZ * CE' * 32) * (1 + |τ|) * Real.exp (-(π * |τ|)) +
            (CZ * (Ch * CE') * 32) * (1 + |τ|) * Real.exp (-(π * |τ|))) +
            (CZ * CE' * 320) * (1 + |τ|) * Real.exp (-(π * |τ|)) := add_le_add (add_le_add ht1 ht2) ht3
      _ = (CZ * CE' * 320 + CZ * (Ch * CE') * 32 + CZ * CE' * 32) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by ring
      _ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) := by gcongr; exact le_max_right _ _

lemma ctHG_imag_near_bounds (ε : ℝ) : ∃ C_n C_inv : ℝ, 0 ≤ C_n ∧ 0 ≤ C_inv ∧
    (∀ τ : ℝ, 0 < τ → τ ≤ 2 →
      ‖ctHG ε ((τ : ℂ) * Complex.I)‖ ≤ C_n * τ ^ (-(5 / 2 : ℝ)) ∧
      ‖deriv (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) τ‖ ≤ C_n * τ ^ (-(7 / 2 : ℝ)) ∧
      ‖(ctHG ε ((τ : ℂ) * Complex.I))⁻¹‖ ≤ C_inv * τ ^ (5 / 2 : ℝ)) := by
  obtain ⟨MZ, hZE⟩ := ejZE ε
  have hprod : EJ (fun τ : ℝ => ctHG ε ((τ : ℂ) * Complex.I))
      (-(5 / 2 : ℝ)) 10 1 (4 * (4 * MZ * 9) * 9) := by
    have hp := (hZE.mul edgeR_EJ).mul edgeS_EJ
    have heq : (fun τ : ℝ =>
        uctSeedZ ε ((τ : ℂ) * Complex.I) * Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) *
          edgeR τ * edgeS τ) = fun τ : ℝ => ctHG ε ((τ : ℂ) * Complex.I) :=
      funext fun τ => (ctHG_edge ε τ).symm
    rw [heq] at hp
    exact hp.cast (a' := -(5 / 2 : ℝ)) (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨MH, hMH0, hMH⟩ := ctHG_inv_near_zero ε
  have hcont : ContinuousOn (fun τ : ℝ => (ctHG ε ((τ : ℂ) * Complex.I))⁻¹) (Icc (1 / 4 : ℝ) 2) := by
    refine ((ctHG_continuousOn ε).comp (by fun_prop) fun τ hτ => ?_).inv₀ fun τ hτ => ?_
    · refine ⟨⟨by simp, by simp⟩, by simp; linarith [hτ.1], ?_⟩
      intro h1; have := congrArg Complex.re h1; simp at this
    · exact ctHG_ne_zero_of_closed_band ε (by simp) (by simp) (by simp; linarith [hτ.1])
  obtain ⟨Mmid, hMmid⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C_n : ℝ := 4 * (4 * MZ * 9) * 9 * 3 ^ 11
  set C_inv : ℝ := max MH (32 * |Mmid|)
  refine ⟨C_n, C_inv, mul_nonneg hprod.hM (by positivity), le_max_of_le_left hMH0, fun τ hτ0 hτ2 => ?_⟩
  have hτ_abs : |τ| = τ := abs_of_pos hτ0
  have h1τ : 1 + τ ≤ 3 := by linarith
  have hexp : Real.exp (-(π * 1 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hb0 : ‖ctHG ε ((τ : ℂ) * Complex.I)‖ ≤ C_n * τ ^ (-(5 / 2 : ℝ)) := by
    have h := hprod.b0 τ hτ0.ne'
    unfold ejW at h
    simp only [Nat.cast_zero, sub_zero, add_zero, hτ_abs] at h
    have hpow : (1 + τ) ^ 10 ≤ 3 ^ 11 :=
      (pow_le_pow_left₀ (by positivity) h1τ 10).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc ‖ctHG ε ((τ : ℂ) * Complex.I)‖
        ≤ (4 * (4 * MZ * 9) * 9) * (τ ^ (-(5 / 2 : ℝ)) * (1 + τ) ^ 10 * Real.exp (-(π * 1 * τ))) := h
      _ ≤ (4 * (4 * MZ * 9) * 9) * (τ ^ (-(5 / 2 : ℝ)) * 3 ^ 11 * 1) := by
          have := hprod.hM; gcongr
      _ = C_n * τ ^ (-(5 / 2 : ℝ)) := by simp only [C_n]; ring
  have hb1 : ‖deriv (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) τ‖ ≤ C_n * τ ^ (-(7 / 2 : ℝ)) := by
    have h := hprod.b1 τ hτ0.ne'
    unfold ejW at h
    simp only [Nat.cast_one, hτ_abs] at h
    have hpow : (1 + τ) ^ 11 ≤ 3 ^ 11 := pow_le_pow_left₀ (by positivity) h1τ 11
    calc ‖deriv (fun s : ℝ => ctHG ε ((s : ℂ) * Complex.I)) τ‖
        ≤ (4 * (4 * MZ * 9) * 9) * (τ ^ (-(5 / 2 : ℝ) - 1) * (1 + τ) ^ (10 + 1) * Real.exp (-(π * 1 * τ))) := h
      _ ≤ (4 * (4 * MZ * 9) * 9) * (τ ^ (-(7 / 2 : ℝ)) * 3 ^ 11 * 1) := by
          rw [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by ring]; have := hprod.hM; gcongr
      _ = C_n * τ ^ (-(7 / 2 : ℝ)) := by simp only [C_n]; ring
  have hinv : ‖(ctHG ε ((τ : ℂ) * Complex.I))⁻¹‖ ≤ C_inv * τ ^ (5 / 2 : ℝ) := by
    rcases le_or_gt τ (1 / 4) with hsmall | hbig
    · have hn : ‖(τ : ℂ) * Complex.I‖ = τ := by simp [hτ_abs]
      have h1 := hMH ((τ : ℂ) * Complex.I) ⟨by simp, by simp⟩ (by simp [hτ0.ne']) (by rw [hn]; exact hsmall)
      rw [hn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have h1 := (hMmid τ ⟨hbig.le, hτ2⟩).trans (le_abs_self Mmid)
      have hpow : (1 : ℝ) ≤ 32 * τ ^ (5 / 2 : ℝ) := by
        have hq : (1 / 4 : ℝ) ^ (5 / 2 : ℝ) ≤ τ ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hbig.le (by norm_num)
        have h2 : (1 / 32 : ℝ) = (1 / 4 : ℝ) ^ (5 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      calc ‖(ctHG ε ((τ : ℂ) * Complex.I))⁻¹‖ ≤ |Mmid| := h1
        _ ≤ |Mmid| * (32 * τ ^ (5 / 2 : ℝ)) := le_mul_of_one_le_right (abs_nonneg _) hpow
        _ = 32 * |Mmid| * τ ^ (5 / 2 : ℝ) := by ring
        _ ≤ C_inv * τ ^ (5 / 2 : ℝ) := by gcongr; exact le_max_right _ _
  exact ⟨hb0, hb1, hinv⟩

/-! ### 3. Phase `m(t)` lower bounds and derivative of `W_edge` -/

lemma hankelEdgeM_ge_sq_tenth {τ : ℝ} (h0 : 0 ≤ τ) (h2 : τ ≤ 2) : τ ^ 2 / 10 ≤ hankelEdgeM τ := by
  let g : ℝ → ℝ := fun t => hankelEdgeM t - t ^ 2 / 10
  have hg_cont : ContinuousOn g (Icc 0 2) :=
    (hankelEdgeM_continuousOn.mono Icc_subset_Ici_self).sub (continuousOn_pow 2 |>.div_const 10)
  have hg_deriv : ∀ t ∈ interior (Icc (0 : ℝ) 2), 0 ≤ deriv g t := fun t ht => by
    rw [interior_Icc] at ht
    have hd1 := hankelEdgeM_hasDerivAt ht.1
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 10) (t / 5) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 10).congr_deriv (by ring)
    have hdg : HasDerivAt g (hankelEdgeM' t - t / 5) t := hd1.sub hd2
    rw [hdg.deriv]
    have hm' := (FctCuspEdge.hankelEdgeM'_bounds ht.1).1
    have h1t2 : 1 + t ^ 2 ≤ 5 := by nlinarith [ht.1, ht.2]
    have ht5 : t / 5 ≤ t / (1 + t ^ 2) := div_le_div_of_nonneg_left ht.1.le (by positivity) h1t2
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 2) hg_cont
    (fun t ht => by
      rw [interior_Icc] at ht
      exact ((hankelEdgeM_hasDerivAt ht.1).sub ((hasDerivAt_pow 2 t).div_const 10)).differentiableAt.differentiableWithinAt)
    hg_deriv
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨h0, h2⟩ h0
  simpa [g, hankelEdgeM_zero] using hle

lemma hankelEdgeM_ge_two_fifths {τ : ℝ} (h2 : 2 ≤ τ) : (2 / 5 : ℝ) ≤ hankelEdgeM τ := by
  have hm2 : (2 / 5 : ℝ) ≤ hankelEdgeM 2 := by
    have h := hankelEdgeM_ge_sq_tenth (by norm_num) le_rfl
    linarith
  exact hm2.trans (hankelEdgeM_strictMonoOn.monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) h2)

lemma hankelEdgeM_deriv_div_le {t : ℝ} (ht : 0 < t) : hankelEdgeM' t / hankelEdgeM t ≤ 20 / t := by
  have hmpos : 0 < hankelEdgeM t := hankelEdgeM_pos ht
  have hb := FctCuspEdge.hankelEdgeM'_bounds ht
  rcases le_or_gt t 2 with hle | hgt
  · have hlo := hankelEdgeM_ge_sq_tenth ht.le hle
    calc hankelEdgeM' t / hankelEdgeM t
        ≤ (π ^ 2 / 6 * t) / (t ^ 2 / 10) := div_le_div₀ (by positivity) hb.2.1 (by positivity) hlo
      _ = (5 * π ^ 2 / 3) / t := by field_simp [ht.ne']; ring
      _ ≤ 20 / t := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, Real.pi_lt_d2]) ht.le
  · have hlo := hankelEdgeM_ge_two_fifths hgt.le
    calc hankelEdgeM' t / hankelEdgeM t
        ≤ (1 / t) / (2 / 5) := div_le_div₀ (by positivity) hb.2.2 (by norm_num) hlo
      _ = (5 / 2) / t := by ring
      _ ≤ 20 / t := div_le_div_of_nonneg_right (by norm_num) ht.le

lemma phiKill_imag_deriv_le : ∃ Ckd ≥ (0 : ℝ), ∀ {a t : ℝ}, 0 < a → 0 < t →
    ‖deriv (fun s : ℝ => FctPhiKill.phiKill a ((s : ℂ) * Complex.I)) t‖ ≤ Ckd / t := by
  obtain ⟨C, hC0, hC⟩ := FctPhiKill.norm_iteratedDeriv_phiPQ_le 8 8 1 (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC0, fun {a t} ha ht => ?_⟩
  have hza : ((t : ℂ) * Complex.I) + (a : ℂ) ≠ 0 :=
    FctPhiKill.add_ofReal_ne_zero_of_re_nonneg ha (by simp)
  have hd_c := (FctPhiKill.hasDerivAt_phiPQ (p := 8) (q := 8) (by norm_num) (by norm_num) hza).differentiableAt
  have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have hc := hd_c.hasDerivAt.comp t hl
  have heq : deriv (fun s : ℝ => FctPhiKill.phiKill a ((s : ℂ) * Complex.I)) t =
      Complex.I * deriv (FctPhiKill.phiPQ 8 8 a) ((t : ℂ) * Complex.I) := by
    rw [show (fun s : ℝ => FctPhiKill.phiKill a ((s : ℂ) * Complex.I)) =
        (FctPhiKill.phiPQ 8 8 a ∘ fun s : ℝ => (s : ℂ) * Complex.I) from rfl, hc.deriv]
    ring
  rw [heq, norm_mul, Complex.norm_I, one_mul]
  have h1 := hC (a := a) (z := (t : ℂ) * Complex.I) ha (by simp) (by simp [ht.ne'])
  rw [iteratedDeriv_one] at h1
  have hnt : ‖(t : ℂ) * Complex.I‖ = t := by simp [abs_of_pos ht]
  rw [hnt] at h1
  rcases le_or_gt t a with hta | hat
  · have hm : min (t ^ ((8 : ℤ) - 1) * a ^ (-(8 : ℤ))) (a ^ 8 * t ^ (-((8 + 1 : ℕ) : ℤ))) ≤
        t ^ ((8 : ℤ) - 1) * a ^ (-(8 : ℤ)) := min_le_left _ _
    have hbd : t ^ ((8 : ℤ) - 1) * a ^ (-(8 : ℤ)) ≤ t⁻¹ := by
      rw [show (8 : ℤ) - 1 = ((7 : ℕ) : ℤ) by rfl, show -(8 : ℤ) = -((8 : ℕ) : ℤ) by rfl,
        zpow_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ha 8)]
      have hpow : t ^ 8 ≤ a ^ 8 := pow_le_pow_left₀ ht.le hta 8
      calc t ^ 7 ≤ t ^ 7 * (t * t⁻¹) := by rw [mul_inv_cancel₀ ht.ne', mul_one]
        _ = t ^ 8 * t⁻¹ := by ring
        _ ≤ a ^ 8 * t⁻¹ := by gcongr
        _ = t⁻¹ * a ^ 8 := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_left (hm.trans hbd) hC0).trans_eq (by ring))
  · have hm : min (t ^ ((8 : ℤ) - 1) * a ^ (-(8 : ℤ))) (a ^ 8 * t ^ (-((8 + 1 : ℕ) : ℤ))) ≤
        a ^ 8 * t ^ (-((8 + 1 : ℕ) : ℤ)) := min_le_right _ _
    have hbd : a ^ 8 * t ^ (-((8 + 1 : ℕ) : ℤ)) ≤ t⁻¹ := by
      rw [show -((8 + 1 : ℕ) : ℤ) = -((9 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht 9)]
      have hpow : a ^ 8 ≤ t ^ 8 := pow_le_pow_left₀ ha.le hat.le 8
      calc a ^ 8 ≤ t ^ 8 := hpow
        _ = t⁻¹ * t ^ 9 := by field_simp [ht.ne']
    exact h1.trans ((mul_le_mul_of_nonneg_left (hm.trans hbd) hC0).trans_eq (by ring))

lemma fctPsiK_eq_integral_of_ne_zero (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    fctPsiK kind K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1))⁻¹ *
        (Complex.I * ∫ u in (0 : ℝ)..τ, fctWarpKAK kind K4 ε c L1 α ((u : ℂ) * Complex.I)) := by
  unfold fctPsiK fctWarpKAK
  congr 1
  have hc : (∫ s in (0 : ℝ)..1,
      mellinK0 c ((s : ℂ) * ((τ : ℂ) * Complex.I)) (fctXi1 L1) *
        fctWarpAK kind K4 ε c L1 α ((s : ℂ) * ((τ : ℂ) * Complex.I))) =
      τ⁻¹ • ∫ u in (0 : ℝ)..τ,
        mellinK0 c ((u : ℂ) * Complex.I) (fctXi1 L1) *
          fctWarpAK kind K4 ε c L1 α ((u : ℂ) * Complex.I) := by
    have h := intervalIntegral.integral_comp_mul_right
      (f := fun u : ℝ => mellinK0 c ((u : ℂ) * Complex.I) (fctXi1 L1) *
        fctWarpAK kind K4 ε c L1 α ((u : ℂ) * Complex.I)) hτ (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [zero_mul, one_mul, Complex.ofReal_mul, mul_assoc] at h ⊢
    exact h
  rw [hc, Complex.real_smul, Complex.ofReal_inv]
  have htc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  field_simp

lemma edge_subcase_B1 {τ C_W_n0 C_W_n1 C_W_f0 C_W_f1 I_tail lhs : ℝ}
    {W_edge : ℝ → ℂ} {tailTerm : ℝ → ℝ}
    (hτpos : 0 < τ) (hτ2 : τ ≤ 2)
    (hCWn1 : 0 ≤ C_W_n1) (hCWf1 : 0 ≤ C_W_f1) (hItail : 0 ≤ I_tail)
    (hI_tail_def : I_tail = C_W_f1 * (3 / π + 1 / π ^ 2) * Real.exp (-(2 * π)))
    (hW_cont : ContinuousOn (deriv W_edge) (Ici τ))
    (hW_near : ∀ t : ℝ, τ ≤ t → t ≤ 2 →
      ‖W_edge t‖ ≤ C_W_n0 * t ^ (-(5 / 2 : ℝ)) ∧ ‖deriv W_edge t‖ ≤ C_W_n1 * t ^ (-(7 / 2 : ℝ)))
    (hW_far : ∀ t : ℝ, 2 ≤ t →
      ‖deriv W_edge t‖ ≤ C_W_f1 * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + t) * Real.exp (-(π * t)))
    (hWT_bd : ∀ T : ℝ, 2 ≤ T → ‖W_edge T‖ ≤ C_W_f0 * (1 + T) * Real.exp (-(π * T)))
    (h_ibp : ∀ T : ℝ, max 2 (τ + 1) ≤ T →
      lhs ≤ (tailTerm T - C_W_f0 * (1 + T) * Real.exp (-(π * T))) +
        ‖W_edge T‖ + ‖W_edge τ‖ + ∫ t in τ..T, ‖deriv W_edge t‖)
    (hT_lim : Filter.Tendsto tailTerm Filter.atTop (𝓝 0))
    (hexp_tail : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 + t) * Real.exp (-(π * t)) ≤ ((1 + a) / π + 1 / π ^ 2) * Real.exp (-(π * a))) :
    lhs ≤ (C_W_n0 + (2 / 5) * C_W_n1 + 8 * I_tail) * τ ^ (-(5 / 2 : ℝ)) := by
  have h_const_bd : ∀ T : ℝ, max 2 (τ + 1) ≤ T →
      lhs ≤ tailTerm T + (C_W_n0 + (2 / 5) * C_W_n1 + 8 * I_tail) * τ ^ (-(5 / 2 : ℝ)) := by
    intro T hT
    have h2T : (2 : ℝ) ≤ T := (le_max_left 2 (τ + 1)).trans hT
    have hτT : τ ≤ T := by linarith
    have hU_cont : ContinuousOn (fun t : ℝ => ‖deriv W_edge t‖) (Icc τ T) :=
      hW_cont.norm.mono fun _ hs => hs.1
    have hint_τ2 : IntervalIntegrable (fun t : ℝ => ‖deriv W_edge t‖) volume τ 2 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ2]
      exact (hU_cont.mono (Icc_subset_Icc_right h2T)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_2T : IntervalIntegrable (fun t : ℝ => ‖deriv W_edge t‖) volume 2 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2T]
      exact (hU_cont.mono (Icc_subset_Icc_left hτ2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI1 : ∫ t in τ..2, ‖deriv W_edge t‖ ≤ (2 / 5 : ℝ) * C_W_n1 * τ ^ (-(5 / 2 : ℝ)) := by
      have hle : ∫ t in τ..2, ‖deriv W_edge t‖ ≤ ∫ t in τ..2, C_W_n1 * t ^ (-(7 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hτ2 hint_τ2
          ((intervalIntegral.intervalIntegrable_rpow
            (Or.inr (notMem_uIcc_of_lt hτpos (by norm_num)))).const_mul _)
          fun t ht => (hW_near t ht.1 ht.2).2
      refine hle.trans ?_
      have hint72 : ∫ t in τ..2, C_W_n1 * t ^ (-(7 / 2 : ℝ)) =
          C_W_n1 * ((2 ^ (-(7 / 2 : ℝ) + 1) - τ ^ (-(7 / 2 : ℝ) + 1)) / (-(7 / 2 : ℝ) + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, by
          intro h0; exact absurd h0 (notMem_uIcc_of_lt hτpos (by norm_num))⟩)]
      rw [hint72]
      have hnonneg2 : 0 ≤ (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
      have hexp : -(7 / 2 : ℝ) + 1 = -(5 / 2 : ℝ) := by norm_num
      rw [hexp]
      have hsub : (2 ^ (-(5 / 2 : ℝ)) - τ ^ (-(5 / 2 : ℝ))) / (-(5 / 2 : ℝ)) =
          (2 / 5 : ℝ) * (τ ^ (-(5 / 2 : ℝ)) - 2 ^ (-(5 / 2 : ℝ))) := by ring
      rw [hsub]
      calc C_W_n1 * ((2 / 5 : ℝ) * (τ ^ (-(5 / 2 : ℝ)) - 2 ^ (-(5 / 2 : ℝ))))
          ≤ C_W_n1 * ((2 / 5 : ℝ) * (τ ^ (-(5 / 2 : ℝ)) - 0)) := by gcongr
        _ = (2 / 5 : ℝ) * C_W_n1 * τ ^ (-(5 / 2 : ℝ)) := by ring
    have hI2 : ∫ t in (2 : ℝ)..T, ‖deriv W_edge t‖ ≤ I_tail := by
      have hint_exp : Continuous fun t : ℝ => C_W_f1 * (1 + t) * Real.exp (-(π * t)) :=
        (continuous_const.mul (continuous_const.add continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      have hle : ∫ t in (2 : ℝ)..T, ‖deriv W_edge t‖ ≤
          ∫ t in (2 : ℝ)..T, C_W_f1 * (1 + t) * Real.exp (-(π * t)) := by
        refine intervalIntegral.integral_mono_on h2T hint_2T (hint_exp.intervalIntegrable _ _) fun t ht => ?_
        have h1t : (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
        have h1tp : 0 ≤ 1 + t := by linarith [ht.1]
        have hep : 0 ≤ Real.exp (-(π * t)) := (Real.exp_pos _).le
        calc ‖deriv W_edge t‖
            ≤ C_W_f1 * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + t) * Real.exp (-(π * t)) := hW_far t ht.1
          _ ≤ C_W_f1 * 1 * (1 + t) * Real.exp (-(π * t)) := by gcongr
          _ = C_W_f1 * (1 + t) * Real.exp (-(π * t)) := by ring
      have hmul : ∫ t in (2 : ℝ)..T, C_W_f1 * (1 + t) * Real.exp (-(π * t)) =
          C_W_f1 * ∫ t in (2 : ℝ)..T, (1 + t) * Real.exp (-(π * t)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by ring
      have htail := hexp_tail 2 T le_rfl h2T
      refine hle.trans (hmul.le.trans ?_)
      calc C_W_f1 * ∫ t in (2 : ℝ)..T, (1 + t) * Real.exp (-(π * t))
          ≤ C_W_f1 * (((1 + 2) / π + 1 / π ^ 2) * Real.exp (-(π * 2))) :=
            mul_le_mul_of_nonneg_left htail hCWf1
        _ = I_tail := by rw [hI_tail_def]; ring_nf
    have hI12 : ∫ t in τ..T, ‖deriv W_edge t‖ ≤ (2 / 5 : ℝ) * C_W_n1 * τ ^ (-(5 / 2 : ℝ)) + I_tail := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_τ2 hint_2T]
      exact add_le_add hI1 hI2
    have h1_le_8 : 1 ≤ 8 * τ ^ (-(5 / 2 : ℝ)) := by
      have hpow : τ ^ (5 / 2 : ℝ) ≤ 8 := by
        calc τ ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hτpos.le hτ2 (by norm_num)
          _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      rw [Real.rpow_neg hτpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hτpos _)]
      linarith
    have hItail_bd : I_tail ≤ 8 * I_tail * τ ^ (-(5 / 2 : ℝ)) := by
      calc I_tail = I_tail * 1 := (mul_one _).symm
        _ ≤ I_tail * (8 * τ ^ (-(5 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h1_le_8 hItail
        _ = 8 * I_tail * τ ^ (-(5 / 2 : ℝ)) := by ring
    have hWτ := (hW_near τ le_rfl hτ2).1
    calc lhs
        ≤ (tailTerm T - C_W_f0 * (1 + T) * Real.exp (-(π * T))) +
            ‖W_edge T‖ + ‖W_edge τ‖ + ∫ t in τ..T, ‖deriv W_edge t‖ := h_ibp T hT
      _ ≤ (tailTerm T - C_W_f0 * (1 + T) * Real.exp (-(π * T))) +
            C_W_f0 * (1 + T) * Real.exp (-(π * T)) + C_W_n0 * τ ^ (-(5 / 2 : ℝ)) +
            ((2 / 5 : ℝ) * C_W_n1 * τ ^ (-(5 / 2 : ℝ)) + 8 * I_tail * τ ^ (-(5 / 2 : ℝ))) := by
          have := hWT_bd T h2T
          linarith
      _ = _ := by ring
  let B : ℝ := (C_W_n0 + (2 / 5) * C_W_n1 + 8 * I_tail) * τ ^ (-(5 / 2 : ℝ))
  have hT' : Filter.Tendsto (fun T : ℝ => tailTerm T + B) Filter.atTop (𝓝 (0 + B)) :=
    hT_lim.add tendsto_const_nhds
  rw [zero_add] at hT'
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hT'
    (Filter.eventually_atTop.mpr ⟨max 2 (τ + 1), h_const_bd⟩)

lemma edge_subcase_B2 {τ C_W_f0 C_W_f1 lhs : ℝ}
    {W_edge : ℝ → ℂ} {tailTerm : ℝ → ℝ}
    (h2τ : 2 < τ) (hCWf1 : 0 ≤ C_W_f1)
    (hW_cont : ContinuousOn (deriv W_edge) (Ici τ))
    (hW_far : ∀ t : ℝ, τ ≤ t →
      ‖W_edge t‖ ≤ C_W_f0 * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + t) * Real.exp (-(π * t)) ∧
      ‖deriv W_edge t‖ ≤ C_W_f1 * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + t) * Real.exp (-(π * t)))
    (hWT_bd : ∀ T : ℝ, 2 ≤ T → ‖W_edge T‖ ≤ C_W_f0 * (1 + T) * Real.exp (-(π * T)))
    (h_ibp : ∀ T : ℝ, max 2 (τ + 1) ≤ T →
      lhs ≤ (tailTerm T - C_W_f0 * (1 + T) * Real.exp (-(π * T))) +
        ‖W_edge T‖ + ‖W_edge τ‖ + ∫ t in τ..T, ‖deriv W_edge t‖)
    (hT_lim : Filter.Tendsto tailTerm Filter.atTop (𝓝 0))
    (hexp_tail : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, (1 + t) * Real.exp (-(π * t)) ≤ ((1 + a) / π + 1 / π ^ 2) * Real.exp (-(π * a))) :
    lhs ≤ (C_W_f0 + C_W_f1 * (1 / π + 1 / π ^ 2)) *
      ((1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + τ) * Real.exp (-(π * τ))) := by
  have h_const_bd : ∀ T : ℝ, max 2 (τ + 1) ≤ T →
      lhs ≤ tailTerm T + (C_W_f0 + C_W_f1 * (1 / π + 1 / π ^ 2)) *
        ((1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + τ) * Real.exp (-(π * τ))) := by
    intro T hT
    have h2T : (2 : ℝ) ≤ T := (le_max_left 2 (τ + 1)).trans hT
    have hτT : τ ≤ T := by linarith [le_max_right 2 (τ + 1)]
    have hU_cont : ContinuousOn (fun t : ℝ => ‖deriv W_edge t‖) (Icc τ T) :=
      hW_cont.norm.mono fun _ hs => hs.1
    have hint_τT : IntervalIntegrable (fun t : ℝ => ‖deriv W_edge t‖) volume τ T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτT]
      exact hU_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI_tail : ∫ t in τ..T, ‖deriv W_edge t‖ ≤
        C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + τ) * (1 / π + 1 / π ^ 2) * Real.exp (-(π * τ)) := by
      have hmaj_c : Continuous fun t : ℝ =>
          (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) * ((1 + t) * Real.exp (-(π * t))) :=
        continuous_const.mul ((continuous_const.add continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
      have hle : ∫ t in τ..T, ‖deriv W_edge t‖ ≤
          ∫ t in τ..T, (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) * ((1 + t) * Real.exp (-(π * t))) := by
        refine intervalIntegral.integral_mono_on hτT hint_τT (hmaj_c.intervalIntegrable _ _) fun t ht => ?_
        have hsq : (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) ≤ (1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
          nlinarith [ht.1]
        have h1tp : 0 ≤ 1 + t := by linarith [ht.1]
        have hep : 0 ≤ Real.exp (-(π * t)) := (Real.exp_pos _).le
        calc ‖deriv W_edge t‖
            ≤ C_W_f1 * (1 + t ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + t) * Real.exp (-(π * t)) := (hW_far t ht.1).2
          _ ≤ C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + t) * Real.exp (-(π * t)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCWf1) h1tp) hep
          _ = (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) * ((1 + t) * Real.exp (-(π * t))) := by ring
      have hmul : ∫ t in τ..T, (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) * ((1 + t) * Real.exp (-(π * t))) =
          (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) * ∫ t in τ..T, (1 + t) * Real.exp (-(π * t)) :=
        intervalIntegral.integral_const_mul _ _
      have htail := hexp_tail τ T h2τ.le hτT
      have h1τ_ge1 : (1 : ℝ) ≤ 1 + τ := by linarith
      have hsum_le : (1 + τ) / π + 1 / π ^ 2 ≤ (1 + τ) * (1 / π + 1 / π ^ 2) := by
        have : 1 / π ^ 2 ≤ (1 + τ) / π ^ 2 := div_le_div_of_nonneg_right h1τ_ge1 (by positivity)
        linarith [show (1 + τ) * (1 / π + 1 / π ^ 2) = (1 + τ) / π + (1 + τ) / π ^ 2 by ring]
      refine hle.trans (hmul.le.trans ?_)
      have hC_nn : 0 ≤ C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) := by positivity
      have hepτ : 0 ≤ Real.exp (-(π * τ)) := (Real.exp_pos _).le
      calc (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) * ∫ t in τ..T, (1 + t) * Real.exp (-(π * t))
          ≤ (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) *
              (((1 + τ) / π + 1 / π ^ 2) * Real.exp (-(π * τ))) :=
            mul_le_mul_of_nonneg_left htail hC_nn
        _ ≤ (C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ))) *
              ((1 + τ) * (1 / π + 1 / π ^ 2) * Real.exp (-(π * τ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hepτ) hC_nn
        _ = _ := by ring
    have hWτ := (hW_far τ le_rfl).1
    calc lhs
        ≤ (tailTerm T - C_W_f0 * (1 + T) * Real.exp (-(π * T))) +
            ‖W_edge T‖ + ‖W_edge τ‖ + ∫ t in τ..T, ‖deriv W_edge t‖ := h_ibp T hT
      _ ≤ (tailTerm T - C_W_f0 * (1 + T) * Real.exp (-(π * T))) +
            C_W_f0 * (1 + T) * Real.exp (-(π * T)) +
            C_W_f0 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + τ) * Real.exp (-(π * τ)) +
            C_W_f1 * (1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + τ) * (1 / π + 1 / π ^ 2) * Real.exp (-(π * τ)) := by
          have hwt := hWT_bd T h2T
          linarith [hI_tail]
      _ = _ := by ring
  let B : ℝ := (C_W_f0 + C_W_f1 * (1 / π + 1 / π ^ 2)) *
    ((1 + τ ^ 2) ^ (-(1 / 4 : ℝ)) * (1 + τ) * Real.exp (-(π * τ)))
  have hT' : Filter.Tendsto (fun T : ℝ => tailTerm T + B) Filter.atTop (𝓝 (0 + B)) :=
    hT_lim.add tendsto_const_nhds
  rw [zero_add] at hT'
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hT'
    (Filter.eventually_atTop.mpr ⟨max 2 (τ + 1), h_const_bd⟩)

/-! ### 4. Main uniform left-edge theorem -/

/-! ### 6. The kind-indexed imaginary-axis facts of `ctHGk kind ε` -/

open scoped ContDiff

/-- `ctHGk .ce (-1) (τ i) = ctHG (-1) (τ i) · ρ(τ)` for `τ ≠ 0` (`ctZK_ce_imag`). -/
lemma ctHGk_ce_imag_eq (τ : ℝ) (hτ : τ ≠ 0) :
    ctHGk .ce (-1) ((τ : ℂ) * Complex.I) = ctHG (-1) ((τ : ℂ) * Complex.I) * ((rhoCE τ : ℝ) : ℂ) := by
  unfold ctHGk ctHG
  rw [ctZK_ce_imag τ hτ]
  ring

lemma rhoCEc_contDiff : ContDiff ℝ ∞ (fun τ : ℝ => ((rhoCE τ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp rhoCE_contDiff

lemma rhoCE_ge_half (τ : ℝ) : 1 / 2 ≤ rhoCE τ := by
  rw [rhoCE_eq_half_add]
  have h0 : 0 ≤ rhoPhi (Real.exp (-π * τ)) := by unfold rhoPhi; positivity
  linarith

lemma rhoCE_le_one (τ : ℝ) : rhoCE τ ≤ 1 := (le_abs_self _).trans (rhoCE_abs_le_one τ)

/-- The derivative of `ρ` is bounded on `ℝ`. -/
lemma rhoCE_abs_deriv_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |deriv rhoCE s| ≤ B := by
  obtain ⟨B1, hB1⟩ := rhoCE_iteratedDeriv_bdd 1
  refine ⟨|B1|, abs_nonneg _, fun s => ?_⟩
  have h := hB1 s
  rw [iteratedDeriv_one] at h
  exact h.trans (le_abs_self B1)

/-- The CE factor on the imaginary axis is `C²` off the origin (product of the star `C²` with `ρ`). -/
lemma ctHGk_ce_imag_c2
    (hC : ContDiffOn ℝ 2 (fun t : ℝ => ctHG (-1) ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0}) :
    ContDiffOn ℝ 2 (fun t : ℝ => ctHGk .ce (-1) ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0} :=
  (hC.mul ((rhoCEc_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)).congr
    (fun t ht => ctHGk_ce_imag_eq t ht)

/-- The product rule for the CE factor on the imaginary axis, `τ ≠ 0`. -/
lemma ctHGk_ce_imag_deriv
    (hC : ContDiffOn ℝ 2 (fun t : ℝ => ctHG (-1) ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0})
    {τ : ℝ} (hτ : τ ≠ 0) :
    deriv (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) τ =
      deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ * ((rhoCE τ : ℝ) : ℂ) +
        ctHG (-1) ((τ : ℂ) * Complex.I) * ((deriv rhoCE τ : ℝ) : ℂ) := by
  have hev : (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) =ᶠ[nhds τ]
      (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I) * ((rhoCE s : ℝ) : ℂ)) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hτ) (fun s hs => ctHGk_ce_imag_eq s hs)
  have hd1 : DifferentiableAt ℝ (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ :=
    (hC.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hτ)
  have hd2 : DifferentiableAt ℝ (fun s : ℝ => ((rhoCE s : ℝ) : ℂ)) τ :=
    (rhoCEc_contDiff.differentiable (by simp)) τ
  rw [hev.deriv_eq, deriv_fun_mul hd1 hd2, cast_deriv_eq (rhoCE_contDiff.differentiable (by simp)) τ]

/-- `τ^{-5/2} ≤ 2 τ^{-7/2}` on `0 < τ ≤ 2`. -/
lemma rpow_neg_five_halves_le_seven_halves {τ : ℝ} (h0 : 0 < τ) (h2 : τ ≤ 2) :
    τ ^ (-(5 / 2 : ℝ)) ≤ 2 * τ ^ (-(7 / 2 : ℝ)) := by
  have hsplit : τ ^ (-(5 / 2 : ℝ)) = τ ^ (-(7 / 2 : ℝ)) * τ := by
    rw [show (-(5 / 2 : ℝ)) = -(7 / 2 : ℝ) + 1 by norm_num, Real.rpow_add h0, Real.rpow_one]
  have hp : 0 ≤ τ ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg h0.le _
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

/-- **Far bound of the CE factor** (`fct:splitting` (1), `H_CE` with `ε = -1`): the star far bound with derivative,
transported by the product rule. -/
lemma ctHGk_ce_imag_far_deriv_le : ∃ C_d : ℝ, 0 ≤ C_d ∧
    ContDiffOn ℝ 2 (fun τ : ℝ => ctHGk .ce (-1) ((τ : ℂ) * Complex.I)) {τ : ℝ | τ ≠ 0} ∧
    ∀ τ : ℝ, 1 ≤ |τ| →
      ‖ctHGk .ce (-1) ((τ : ℂ) * Complex.I)‖ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) ∧
      ‖deriv (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) τ‖ ≤
        C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
  obtain ⟨Cd, hCd0, hC2, hfar⟩ := ctHG_imag_far_deriv_le (-1 : ℝ)
  obtain ⟨B, hB0, hB⟩ := rhoCE_abs_deriv_le
  refine ⟨Cd * (1 + B), mul_nonneg hCd0 (by linarith), ctHGk_ce_imag_c2 hC2, fun τ hτ => ?_⟩
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    norm_num at hτ
  obtain ⟨hv, hd⟩ := hfar τ hτ
  have hw : 0 ≤ (1 + |τ|) * Real.exp (-(π * |τ|)) := by positivity
  have hρ0 : 0 ≤ rhoCE τ := by linarith [rhoCE_ge_half τ]
  have hρ1 : ‖((rhoCE τ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]; exact rhoCE_le_one τ
  have hρd : ‖((deriv rhoCE τ : ℝ) : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hB τ
  constructor
  · rw [ctHGk_ce_imag_eq τ hτ0, norm_mul]
    calc ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ * ‖((rhoCE τ : ℝ) : ℂ)‖
        ≤ (Cd * (1 + |τ|) * Real.exp (-(π * |τ|))) * 1 :=
          mul_le_mul hv hρ1 (norm_nonneg _) (by positivity)
      _ ≤ Cd * (1 + B) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
          rw [mul_one]
          have : Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) ≤
              Cd * (1 + B) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
            have hC : 0 ≤ Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) := by positivity
            nlinarith
          exact this
  · rw [ctHGk_ce_imag_deriv hC2 hτ0]
    have hA := hd
    calc _ ≤ ‖deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ * ((rhoCE τ : ℝ) : ℂ)‖ +
          ‖ctHG (-1) ((τ : ℂ) * Complex.I) * ((deriv rhoCE τ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ Cd * (1 + B) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
          rw [norm_mul, norm_mul]
          have h1 : ‖deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ‖ * ‖((rhoCE τ : ℝ) : ℂ)‖ ≤
              Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
            nlinarith [norm_nonneg (deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ), norm_nonneg ((rhoCE τ : ℝ) : ℂ)]
          have h2 : ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ * ‖((deriv rhoCE τ : ℝ) : ℂ)‖ ≤
              Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) * B := by
            have := mul_le_mul hv hρd (norm_nonneg _) (by positivity)
            linarith [this]
          have hC : 0 ≤ Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) := by positivity
          nlinarith [hB0, hC]

/-- **Near bounds of the CE factor** (`fct:splitting` (1)) on `0 < τ ≤ 2`: the value, the derivative and the inverse, by the
product rule with `ρ` (`1/2 ≤ ρ ≤ 1`, `|ρ'| ≤ B`). -/
lemma ctHGk_ce_imag_near_bounds : ∃ C_n C_inv : ℝ, 0 ≤ C_n ∧ 0 ≤ C_inv ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ 2 →
      ‖ctHGk .ce (-1) ((τ : ℂ) * Complex.I)‖ ≤ C_n * τ ^ (-(5 / 2 : ℝ)) ∧
      ‖deriv (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) τ‖ ≤ C_n * τ ^ (-(7 / 2 : ℝ)) ∧
      ‖(ctHGk .ce (-1) ((τ : ℂ) * Complex.I))⁻¹‖ ≤ C_inv * τ ^ (5 / 2 : ℝ) := by
  obtain ⟨-, -, hC2, -⟩ := ctHG_imag_far_deriv_le (-1 : ℝ)
  obtain ⟨Cn, Ci, hCn0, hCi0, hnear⟩ := ctHG_imag_near_bounds (-1 : ℝ)
  obtain ⟨B, hB0, hB⟩ := rhoCE_abs_deriv_le
  refine ⟨Cn * (1 + 2 * B), 2 * Ci, mul_nonneg hCn0 (by linarith), by linarith, fun τ hτ0 hτ2 => ?_⟩
  obtain ⟨hv, hd, hi⟩ := hnear τ hτ0 hτ2
  have hτ' : τ ≠ 0 := hτ0.ne'
  have hρ0 : 0 < rhoCE τ := by linarith [rhoCE_ge_half τ]
  have hρ1 := rhoCE_le_one τ
  have hpow := rpow_neg_five_halves_le_seven_halves hτ0 hτ2
  have hp5 : 0 ≤ τ ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hτ0.le _
  have hp7 : 0 ≤ τ ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg hτ0.le _
  have hpi : 0 ≤ τ ^ (5 / 2 : ℝ) := Real.rpow_nonneg hτ0.le _
  refine ⟨?_, ?_, ?_⟩
  · -- value: `|ρ| ≤ 1`
    rw [ctHGk_ce_imag_eq τ hτ', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    have h1 : ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ * rhoCE τ ≤ ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hρ1
    have h2 : Cn * τ ^ (-(5 / 2 : ℝ)) ≤ Cn * (1 + 2 * B) * τ ^ (-(5 / 2 : ℝ)) := by
      have : 0 ≤ Cn * (2 * B) * τ ^ (-(5 / 2 : ℝ)) := by positivity
      nlinarith
    linarith [hv]
  · -- derivative: the product rule, with `|ρ'| ≤ B` and `τ^{-5/2} ≤ 2 τ^{-7/2}`
    rw [ctHGk_ce_imag_deriv hC2 hτ']
    have hA : ‖deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ * ((rhoCE τ : ℝ) : ℂ)‖ ≤
        Cn * τ ^ (-(7 / 2 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      have h1 := mul_le_mul_of_nonneg_left hρ1 (norm_nonneg (deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ))
      linarith [hd]
    have hB' : ‖ctHG (-1) ((τ : ℂ) * Complex.I) * ((deriv rhoCE τ : ℝ) : ℂ)‖ ≤
        Cn * (2 * B) * τ ^ (-(7 / 2 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb : |deriv rhoCE τ| ≤ B := hB τ
      have h1 : ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ * |deriv rhoCE τ| ≤ (Cn * τ ^ (-(5 / 2 : ℝ))) * B :=
        mul_le_mul hv hb (abs_nonneg _) (by positivity)
      have h2 : (Cn * τ ^ (-(5 / 2 : ℝ))) * B ≤ Cn * (2 * B) * τ ^ (-(7 / 2 : ℝ)) := by
        have h3 : Cn * τ ^ (-(5 / 2 : ℝ)) ≤ Cn * (2 * τ ^ (-(7 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hCn0
        nlinarith [mul_le_mul_of_nonneg_right h3 hB0]
      linarith
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Cn * τ ^ (-(7 / 2 : ℝ)) + Cn * (2 * B) * τ ^ (-(7 / 2 : ℝ)) := add_le_add hA hB'
      _ = Cn * (1 + 2 * B) * τ ^ (-(7 / 2 : ℝ)) := by ring
  · -- inverse: `|ρ⁻¹| ≤ 2`
    rw [ctHGk_ce_imag_eq τ hτ', mul_inv, norm_mul]
    have hinv : ‖((rhoCE τ : ℝ) : ℂ)⁻¹‖ ≤ 2 := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hρ0), inv_le_comm₀ hρ0 (by norm_num)]
      linarith [rhoCE_ge_half τ, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    calc ‖(ctHG (-1) ((τ : ℂ) * Complex.I))⁻¹‖ * ‖((rhoCE τ : ℝ) : ℂ)⁻¹‖
        ≤ (Ci * τ ^ (5 / 2 : ℝ)) * 2 := mul_le_mul hi hinv (norm_nonneg _) (by positivity)
      _ = 2 * Ci * τ ^ (5 / 2 : ℝ) := by ring

/-- The far bound of `ctHGk kind ε` on the imaginary axis, for every admitted sign: the star lemma for `.star`, the
product rule for `.ce` (`ε = -1`). -/
lemma ctHGk_imag_far_deriv_leK (kind : StripKernelChoice) : ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ ε : ℝ, kindEps kind ε →
    ContDiffOn ℝ 2 (fun τ : ℝ => ctHGk kind ε ((τ : ℂ) * Complex.I)) {τ : ℝ | τ ≠ 0} ∧
    ∀ τ : ℝ, 1 ≤ |τ| →
      ‖ctHGk kind ε ((τ : ℂ) * Complex.I)‖ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) ∧
      ‖deriv (fun s : ℝ => ctHGk kind ε ((s : ℂ) * Complex.I)) τ‖ ≤
        C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
  cases kind with
  | star =>
    obtain ⟨Cp, hCp0, hCp2, hCp⟩ := ctHG_imag_far_deriv_le (1 : ℝ)
    obtain ⟨Cm, hCm0, hCm2, hCm⟩ := ctHG_imag_far_deriv_le (-1 : ℝ)
    refine ⟨max Cp Cm, le_max_of_le_left hCp0, fun ε hε => ?_⟩
    rcases kindEps_disj .star hε with rfl | rfl
    · refine ⟨hCp2, fun τ hτ => ⟨?_, ?_⟩⟩
      · exact (hCp τ hτ).1.trans (by gcongr; exact le_max_left _ _)
      · exact (hCp τ hτ).2.trans (by gcongr; exact le_max_left _ _)
    · refine ⟨hCm2, fun τ hτ => ⟨?_, ?_⟩⟩
      · exact (hCm τ hτ).1.trans (by gcongr; exact le_max_right _ _)
      · exact (hCm τ hτ).2.trans (by gcongr; exact le_max_right _ _)
  | ce =>
    obtain ⟨C, hC0, hC⟩ := ctHGk_ce_imag_far_deriv_le
    refine ⟨C, hC0, fun ε hε => ?_⟩
    have hε' : ε = -1 := hε
    subst hε'
    exact hC

/-- The near bounds of `ctHGk kind ε` on `0 < τ ≤ 2`, for every admitted sign (star lemma or the CE product rule). -/
lemma ctHGk_imag_near_boundsK (kind : StripKernelChoice) : ∃ C_n C_inv : ℝ, 0 ≤ C_n ∧ 0 ≤ C_inv ∧
    ∀ ε : ℝ, kindEps kind ε → ∀ τ : ℝ, 0 < τ → τ ≤ 2 →
      ‖ctHGk kind ε ((τ : ℂ) * Complex.I)‖ ≤ C_n * τ ^ (-(5 / 2 : ℝ)) ∧
      ‖deriv (fun s : ℝ => ctHGk kind ε ((s : ℂ) * Complex.I)) τ‖ ≤ C_n * τ ^ (-(7 / 2 : ℝ)) ∧
      ‖(ctHGk kind ε ((τ : ℂ) * Complex.I))⁻¹‖ ≤ C_inv * τ ^ (5 / 2 : ℝ) := by
  cases kind with
  | star =>
    obtain ⟨Cn_p, Ci_p, hCnp0, hCip0, hp⟩ := ctHG_imag_near_bounds (1 : ℝ)
    obtain ⟨Cn_m, Ci_m, hCnm0, hCim0, hm⟩ := ctHG_imag_near_bounds (-1 : ℝ)
    refine ⟨max Cn_p Cn_m, max Ci_p Ci_m, le_max_of_le_left hCnp0, le_max_of_le_left hCip0,
      fun ε hε τ hτ0 hτ2 => ?_⟩
    rcases kindEps_disj .star hε with rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := hp τ hτ0 hτ2
      exact ⟨h1.trans (by gcongr; exact le_max_left _ _), h2.trans (by gcongr; exact le_max_left _ _),
        h3.trans (by gcongr; exact le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := hm τ hτ0 hτ2
      exact ⟨h1.trans (by gcongr; exact le_max_right _ _), h2.trans (by gcongr; exact le_max_right _ _),
        h3.trans (by gcongr; exact le_max_right _ _)⟩
  | ce =>
    obtain ⟨Cn, Ci, hCn0, hCi0, hb⟩ := ctHGk_ce_imag_near_bounds
    refine ⟨Cn, Ci, hCn0, hCi0, fun ε hε τ hτ0 hτ2 => ?_⟩
    have hε' : ε = -1 := hε
    subst hε'
    exact hb τ hτ0 hτ2

end FormalResearch.SignUncertainty
