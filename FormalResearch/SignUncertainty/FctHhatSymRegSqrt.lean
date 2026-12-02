/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatLine
public import FormalResearch.SignUncertainty.UctCeBandFarRef
public import FormalResearch.SignUncertainty.FctEdgeIbp
public import FormalResearch.SignUncertainty.FctWarpOuterBase

/-!
# Symbol bounds of the regularised branch `(λ + iτ)^{-1/2}` (`fct:edge-ibp`, `fct:ce-band`)

For every real `λ`, `regSqrt λ τ = (λ + iτ)^{-1/2}` is smooth on `τ > 0` and
`‖∂_τ^k (λ + iτ)^{-1/2}‖ ≤ 2 · k! · 2^k · τ^{-1/2} · edgeW(τ)^{-k}`, uniformly in `λ`
(Cauchy's estimate on the disc of radius `τ/2`; `Im(λ + iz) = Re z > 0` keeps the principal branch holomorphic).
Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctEdgeIbp

/-- The analytic continuation `z ↦ (λ + iz)^{-1/2}` of `regSqrt λ` to the half-plane `Re z > 0`. -/
noncomputable def regSqrtC (lam : ℝ) (z : ℂ) : ℂ := ((lam : ℂ) + z * Complex.I) ^ (-(1 / 2 : ℂ))

lemma regSqrt_eq_regSqrtC (lam τ : ℝ) : regSqrt lam τ = regSqrtC lam ((0 : ℂ) + 1 * (τ : ℂ)) := by
  simp [regSqrt, regSqrtC]

lemma regSqrtC_differentiableOn (lam : ℝ) : DifferentiableOn ℂ (regSqrtC lam) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (lam : ℂ) + w * Complex.I) z := by fun_prop
  refine h1.cpow_const ?_
  rw [Complex.mem_slitPlane_iff]
  right
  simpa using hz'.ne'

/-- `regSqrt λ` is smooth on `τ > 0`. -/
lemma regSqrt_contDiffOn (lam : ℝ) : ContDiffOn ℝ ∞ (regSqrt lam) (Ioi 0) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h := contDiffOn_line_ofReal hU (regSqrtC_differentiableOn lam) 0 1 (S := Ioi (0 : ℝ))
    (fun t ht => by show 0 < ((0 : ℂ) + 1 * (t : ℂ)).re; simpa using ht)
  refine h.congr fun t _ => ?_
  exact regSqrt_eq_regSqrtC lam t

/-- **Symbol bounds of `(λ + iτ)^{-1/2}`**, uniform in `λ ≥ 0`. -/
lemma regSqrt_symbol (lam : ℝ) (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ‖iteratedDeriv k (regSqrt lam) τ‖ ≤ 2 * (k.factorial * 2 ^ k) * τ ^ (-(1 / 2 : ℝ)) * edgeW τ ^ (-(k : ℤ)) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : ∀ t ∈ Ioi (0 : ℝ), (0 : ℂ) + 1 * (t : ℂ) ∈ {z : ℂ | 0 < z.re} := fun t ht => by
    show 0 < ((0 : ℂ) + 1 * (t : ℂ)).re; simpa using ht
  have hfun : regSqrt lam = fun t : ℝ => regSqrtC lam ((0 : ℂ) + 1 * (t : ℂ)) := funext (regSqrt_eq_regSqrtC lam)
  rw [hfun, iteratedDeriv_line_ofReal hU (regSqrtC_differentiableOn lam) 0 1 isOpen_Ioi hmem k (mem_Ioi.mpr hτ),
    one_pow, one_mul]
  set z0 : ℂ := (0 : ℂ) + 1 * (τ : ℂ) with hz0
  have hz0' : z0 = (τ : ℂ) := by simp [hz0]
  have hclosed : closedBall z0 (τ / 2) ⊆ {z : ℂ | 0 < z.re} := fun z hz => by
    have h1 : ‖z - z0‖ ≤ τ / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm (z - z0)).trans h1)).1
    have h4 : (z - z0).re = z.re - τ := by simp [hz0']
    show 0 < z.re
    linarith
  have hhol : DifferentiableOn ℂ (regSqrtC lam) (closedBall z0 (τ / 2)) := (regSqrtC_differentiableOn lam).mono hclosed
  have hball : DiffContOnCl ℂ (regSqrtC lam) (ball z0 (τ / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z0 (by positivity)]
    exact hhol
  have hC : ∀ z ∈ sphere z0 (τ / 2), ‖regSqrtC lam z‖ ≤ 2 * τ ^ (-(1 / 2 : ℝ)) := fun z hz => by
    have h1 : ‖z - z0‖ = τ / 2 := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm (z - z0)).trans h1.le)).1
    have h4 : (z - z0).re = z.re - τ := by simp [hz0']
    have hre : τ / 2 ≤ z.re := by linarith
    have hbase : τ / 2 ≤ ‖(lam : ℂ) + z * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((lam : ℂ) + z * Complex.I)
      have him : ((lam : ℂ) + z * Complex.I).im = z.re := by simp
      rw [him] at this
      exact hre.trans ((le_abs_self _).trans this)
    have hne : (lam : ℂ) + z * Complex.I ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hbase; linarith
    unfold regSqrtC
    have hexp : -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.norm_cpow_real]
    have h3 : ‖(lam : ℂ) + z * Complex.I‖ ^ (-(1 / 2 : ℝ)) ≤ (τ / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
    refine h3.trans ?_
    rw [Real.div_rpow hτ.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h2s : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by simp
      have hp : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      have := inv_anti₀ hp h2
      simpa using this
    have hp : 0 < τ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
    calc τ ^ (-(1 / 2 : ℝ)) / (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ ^ (-(1 / 2 : ℝ)) / (1 / 2) :=
          div_le_div_of_nonneg_left hp.le (by norm_num) h2s
      _ = 2 * τ ^ (-(1 / 2 : ℝ)) := by ring
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity : (0 : ℝ) < τ / 2) hball hC
  refine hcau.trans ?_
  have hedge : (τ ^ k)⁻¹ ≤ edgeW τ ^ (-(k : ℤ)) := by
    have h1 := abs_inv_le_edgeW_inv hτ.ne' k
    rwa [zpow_neg, zpow_natCast, abs_of_pos hτ] at h1
  have hpow : k.factorial * (2 * τ ^ (-(1 / 2 : ℝ))) / (τ / 2) ^ k =
      2 * (k.factorial * 2 ^ k) * τ ^ (-(1 / 2 : ℝ)) * (τ ^ k)⁻¹ := by
    rw [div_pow, div_eq_mul_inv, inv_div]
    field_simp
  rw [hpow]
  gcongr

end FormalResearch.SignUncertainty
