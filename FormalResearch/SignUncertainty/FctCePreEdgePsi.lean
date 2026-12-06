/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCePreEdgePsiPrep
public import FormalResearch.SignUncertainty.FctRayShift
public import FormalResearch.SignUncertainty.FctRayAmp
public import FormalResearch.SignUncertainty.FctDescentIbp
public import FormalResearch.SignUncertainty.FctNcBoundsK
public import FormalResearch.SignUncertainty.FctSplittingConj

/-!
# Pre-edge bounds for `Ψ_c^{CE}` and `T₁` in Range (b) (`σ ∈ [5/8, 1)`) (`fct:ce-preedge`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.9
(`fct:ce-preedge`), Step 1 (`T₁`, item (b)) and Step 2 (small-argument bound for `Ψ_c^{CE}` on the
imaginary axis).

Main results:
* `fctPsiCE_real_bounds`: strictly absolute two-sided real-axis bounds `(fct:psi-real)` for
  `c^{1/6} Ψ_c^{CE}(s)` on `0 < s ≤ 3/8`: `≍ x^{1/2}` for `x = c^{1/3} s ≤ 2` and `≍ x^{-5/2}`
  for `x ≥ 2`.
* `fctPsiCE_segment_small_bound`: strictly absolute small-argument bound
  `c^{1/6} ‖Ψ_c^{CE}(w)‖ ≤ C_seg (c^{1/3} ‖w‖)^{1/2}` for `0 ≤ Re w ≤ 13/32`, `w ≠ 0`,
  `‖w‖ ≤ 5 c^{-1/3}` (including `Re w = 0`, used in Step 2).
* `fctPsiCE_ray_ibp_bound`: strictly absolute one-IBP ray bound on `0 < s ≤ 13/32, 0 ≤ y` in
  Case (I) (`c^{-1/3} ≤ s`) or Case (II) (`s ≤ 2 c^{-1/3}, 4 c^{-1/3} ≤ y`).
* `cePreEdge_T1_rangeB`: strictly absolute `(c₁b, C₁b, M₁b, Λ₁b, Λadd₁b)` for `T₁` on
  `σ ∈ [5/8, 1)` (`c(1 - σ) > π Δ₁`), with `Λadd = 0` when `c^{1/3}(1 - σ) > 2`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.Special
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctPhiKill

namespace FormalResearch.SignUncertainty

/-! ### 1. Elementary helpers for `stripGReal`, `mellinPhi`, and `mellinK0` -/

/-- Two-sided quadratic comparison `c_g u² ≤ stripGReal u ≤ C_g u²` on `0 < u ≤ 3/8`. -/
private lemma stripGReal_two_sided_38 :
    ∃ c_g C_g : ℝ, 0 < c_g ∧ 0 < C_g ∧
      ∀ {u : ℝ}, 0 < u → u ≤ 3 / 8 → c_g * u ^ 2 ≤ stripGReal u ∧ stripGReal u ≤ C_g * u ^ 2 := by
  have hpi := Real.pi_pos
  have hpi2 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hg38_pos : 0 < stripGReal (3 / 8) := stripGReal_pos (by norm_num) (by norm_num)
  have hmono : StrictMonoOn stripGReal (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · intro u hu; exact (hasDerivAt_stripGReal hu.1 hu.2).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ioo] at hu; rw [(hasDerivAt_stripGReal hu.1 hu.2).deriv]
      exact stripGDerivReal_pos hu.1 hu.2
  have hre_eq : ∀ {u : ℝ}, 0 < u → u < 1 → (stripG (u : ℂ)).re = stripGReal u := fun {u} hu0 hu1 => by
    unfold stripG stripGReal
    rw [ite_eq_right (Complex.ofReal_ne_zero.mpr hu0.ne')]
    have harg : (π : ℂ) * (u : ℂ) / 2 = ((π * u / 2 : ℝ) : ℂ) := by push_cast; ring
    have htan_pos : 0 < Real.tan (π * u / 2) / (π * u / 2) :=
      div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)) (by positivity)
    rw [ite_eq_right hu0.ne', harg, ← Complex.ofReal_tan, ← Complex.ofReal_div, ← Complex.ofReal_log htan_pos.le, Complex.ofReal_re]
  have hlo_small : ∀ {u : ℝ}, 0 < u → u ≤ 1 / 25 → (π ^ 2 / 24) * u ^ 2 ≤ stripGReal u := fun {u} hu0 hu1 => by
    have h1 := stripG_sub_le (z := (u : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]; linarith)
    have hre_sub := (Complex.abs_re_le_norm (stripG (u : ℂ) - (π : ℂ) ^ 2 / 12 * (u : ℂ) ^ 2)).trans h1
    rw [Complex.sub_re, hre_eq hu0 (by linarith), Complex.norm_real, Real.norm_of_nonneg hu0.le] at hre_sub
    have h2 : ((π : ℂ) ^ 2 / 12 * (u : ℂ) ^ 2).re = π ^ 2 / 12 * u ^ 2 := by
      rw [show (π : ℂ) ^ 2 / 12 * (u : ℂ) ^ 2 = ((π ^ 2 / 12 * u ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [h2] at hre_sub
    have h3 := (abs_le.mp hre_sub).1
    have hu4 : 10 * u ^ 4 ≤ (π ^ 2 / 24) * u ^ 2 := by
      have : u ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu1 2
      nlinarith [sq_nonneg u]
    linarith
  set c_g : ℝ := (π ^ 2 / 24) * (1 / 25 : ℝ) ^ 2 / (3 / 8 : ℝ) ^ 2
  set C_g : ℝ := max 2 (16 * stripGReal (3 / 8))
  refine ⟨c_g, C_g, by positivity, by positivity, fun {u} hu0 hu1 => ⟨?_, ?_⟩⟩
  · rcases le_or_gt u (1 / 25 : ℝ) with hsm | hlg
    · have hc_le : c_g ≤ π ^ 2 / 24 := by
        dsimp only [c_g]
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [sq_nonneg π]
      exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg u)).trans (hlo_small hu0 hsm)
    · have hgu : stripGReal (1 / 25) ≤ stripGReal u :=
        (hmono ⟨by norm_num, by norm_num⟩ ⟨hu0, by linarith⟩ hlg).le
      have hg25 : (π ^ 2 / 24) * (1 / 25 : ℝ) ^ 2 ≤ stripGReal (1 / 25) := hlo_small (by norm_num) le_rfl
      have hu_sq : u ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hu1 2
      calc c_g * u ^ 2 ≤ c_g * (3 / 8 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = (π ^ 2 / 24) * (1 / 25 : ℝ) ^ 2 := by dsimp only [c_g]; ring
        _ ≤ stripGReal u := hg25.trans hgu
  · rcases le_or_gt u (1 / 4 : ℝ) with hsm | hlg
    · have h1 := norm_stripG_le_sq (z := (u : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]; exact hsm)
      rw [Complex.norm_real, Real.norm_of_nonneg hu0.le] at h1
      have hre_le : stripGReal u ≤ ‖stripG (u : ℂ)‖ := by
        rw [← hre_eq hu0 (by linarith)]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      exact (hre_le.trans h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg u))
    · have hgu : stripGReal u ≤ stripGReal (3 / 8) := by
        rcases eq_or_lt_of_le hu1 with rfl | hlt
        · exact le_rfl
        · exact (hmono ⟨hu0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt).le
      have h16 : 1 ≤ 16 * u ^ 2 := by nlinarith
      calc stripGReal u ≤ stripGReal (3 / 8) * 1 := by linarith
        _ ≤ stripGReal (3 / 8) * (16 * u ^ 2) := mul_le_mul_of_nonneg_left h16 hg38_pos.le
        _ = 16 * stripGReal (3 / 8) * u ^ 2 := by ring
        _ ≤ C_g * u ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg u)

/-- Exact factorisation `mellinK0 c t ξ = (1 - t)^{-1/2} * exp(binetDiff c t) * exp(c * mellinPhi t ξ)`. -/
private lemma mellinK0_eq_factor' (c : ℝ) (t : ℂ) (ξ : ℝ) :
    mellinK0 c t ξ = (1 - t) ^ (-(1 / 2 : ℂ)) * Complex.exp (binetDiff c t) *
      Complex.exp ((c : ℂ) * mellinPhi t ξ) := by
  unfold mellinK0; ring

/-- `mellinK0 c (t : ℂ) (fctXi1 L1)` is real and strictly positive for `0 ≤ t ≤ 3/8`, with
`(1/4) exp(-c (Φ(s) - Φ(t))) ≤ K₀(t) / K₀(s) ≤ 2 exp(-c (Φ(s) - Φ(t)))` for `0 ≤ t ≤ s ≤ 3/8`. -/
private lemma mellinK0_real_ratio {c L1 t s : ℝ} (hc1 : 1 ≤ c) (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 3 / 8) :
    (mellinK0 c (t : ℂ) (fctXi1 L1)).im = 0 ∧ 0 < (mellinK0 c (t : ℂ) (fctXi1 L1)).re ∧
    (mellinK0 c (s : ℂ) (fctXi1 L1)).im = 0 ∧ 0 < (mellinK0 c (s : ℂ) (fctXi1 L1)).re ∧
    (1 / 4 : ℝ) * Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) ≤
      (mellinK0 c (t : ℂ) (fctXi1 L1)).re / (mellinK0 c (s : ℂ) (fctXi1 L1)).re ∧
    (mellinK0 c (t : ℂ) (fctXi1 L1)).re / (mellinK0 c (s : ℂ) (fctXi1 L1)).re ≤
      2 * Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) := by
  have hc0 : 0 < c := by linarith
  have hreal : ∀ {u : ℝ}, 0 ≤ u → u ≤ 3 / 8 →
      (mellinK0 c (u : ℂ) (fctXi1 L1)).im = 0 ∧
      (mellinK0 c (u : ℂ) (fctXi1 L1)).re =
        (1 - u) ^ (-(1 / 2 : ℝ)) * Real.exp (binetDiff c (u : ℂ)).re *
          Real.exp (c * (mellinPhi (u : ℂ) (fctXi1 L1)).re) := fun {u} hu0 hu1 => by
    have him_K : (mellinK0 c (u : ℂ) (fctXi1 L1)).im = 0 := by
      have h := mellinK0_conj c (fctXi1_pos L1) (ζ := (u : ℂ)) (by rw [Complex.ofReal_re, abs_of_nonneg hu0]; linarith)
      rw [Complex.conj_ofReal] at h
      have := congrArg Complex.im h; simp at this; linarith
    have him_b : (binetDiff c (u : ℂ)).im = 0 := by
      have h := binetDiff_conj c (u : ℂ); rw [Complex.conj_ofReal] at h
      have := congrArg Complex.im h; simp at this; linarith
    have him_phi : (mellinPhi (u : ℂ) (fctXi1 L1)).im = 0 := by
      have h := mellinPhi_conj (ζ := (u : ℂ)) (by rw [Complex.ofReal_re, abs_of_nonneg hu0]; linarith) (fctXi1_pos L1)
      rw [Complex.conj_ofReal] at h
      have := congrArg Complex.im h; simp at this; linarith
    refine ⟨him_K, ?_⟩
    rw [mellinK0_eq_factor']
    have h1 : (1 - (u : ℂ)) ^ (-(1 / 2 : ℂ)) = (((1 - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring,
        show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by linarith)]
    have h2 : Complex.exp (binetDiff c (u : ℂ)) = ((Real.exp (binetDiff c (u : ℂ)).re : ℝ) : ℂ) := by
      have hbe : binetDiff c (u : ℂ) = (((binetDiff c (u : ℂ)).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him_b]
      conv_lhs => rw [hbe]
      rw [Complex.ofReal_exp]
    have h3 : Complex.exp ((c : ℂ) * mellinPhi (u : ℂ) (fctXi1 L1)) =
        ((Real.exp (c * (mellinPhi (u : ℂ) (fctXi1 L1)).re) : ℝ) : ℂ) := by
      have hpe : (c : ℂ) * mellinPhi (u : ℂ) (fctXi1 L1) = ((c * (mellinPhi (u : ℂ) (fctXi1 L1)).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him_phi]
      conv_lhs => rw [hpe]
      rw [Complex.ofReal_exp]
    rw [h1, h2, h3]; norm_cast
  obtain ⟨ht_im, ht_re⟩ := hreal ht0 (hts.trans hs)
  obtain ⟨hs_im, hs_re⟩ := hreal (ht0.trans hts) hs
  have h1t_pos : 0 < 1 - t := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have ht_pos : 0 < (mellinK0 c (t : ℂ) (fctXi1 L1)).re := by rw [ht_re]; positivity
  have hs_pos : 0 < (mellinK0 c (s : ℂ) (fctXi1 L1)).re := by rw [hs_re]; positivity
  refine ⟨ht_im, ht_pos, hs_im, hs_pos, ?_, ?_⟩
  · -- Lower bound on ratio
    have h1s_ratio : (1 / 2 : ℝ) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) / (1 - s) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), inv_div_inv]
      have h1 : (1 - s) ^ (1 / 2 : ℝ) ≥ (5 / 8 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have h2 : (1 - t) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      have h58 : (1 / 2 : ℝ) ≤ (5 / 8 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (5 / 8) := Real.sqrt_le_sqrt (by norm_num)
        rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
      calc (1 / 2 : ℝ) ≤ (5 / 8 : ℝ) ^ (1 / 2 : ℝ) / 1 := by linarith
        _ ≤ (1 - s) ^ (1 / 2 : ℝ) / (1 - t) ^ (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) h1 (by positivity) h2
    have hb_diff : -(1 / 2 : ℝ) ≤ (binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re := by
      have hbt := (Complex.abs_re_le_norm _).trans (norm_binetDiff_le_uniform hc0 (by simp; linarith : (t : ℂ).re ≤ 1 / 2))
      have hbs := (Complex.abs_re_le_norm _).trans (norm_binetDiff_le_uniform hc0 (by simp; linarith : (s : ℂ).re ≤ 1 / 2))
      have h4c : 1 / (4 * c) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [(abs_le.mp hbt).1, (abs_le.mp hbs).2]
    have hexp_b : (1 / 2 : ℝ) ≤ Real.exp ((binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re) := by
      have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have h := Real.add_one_le_exp (1 / 2 : ℝ)
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        linarith
      exact h12.trans (Real.exp_le_exp.mpr hb_diff)
    rw [ht_re, hs_re]
    have hsplit : (1 - t) ^ (-(1 / 2 : ℝ)) * Real.exp (binetDiff c (t : ℂ)).re *
          Real.exp (c * (mellinPhi (t : ℂ) (fctXi1 L1)).re) /
          ((1 - s) ^ (-(1 / 2 : ℝ)) * Real.exp (binetDiff c (s : ℂ)).re *
          Real.exp (c * (mellinPhi (s : ℂ) (fctXi1 L1)).re)) =
        ((1 - t) ^ (-(1 / 2 : ℝ)) / (1 - s) ^ (-(1 / 2 : ℝ))) *
          Real.exp ((binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re) *
          Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) := by
      rw [Real.exp_sub, show -(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re)) =
        c * (mellinPhi (t : ℂ) (fctXi1 L1)).re - c * (mellinPhi (s : ℂ) (fctXi1 L1)).re by ring, Real.exp_sub]
      ring
    rw [hsplit]
    calc (1 / 4 : ℝ) * Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re)))
        = (1 / 2) * (1 / 2) * Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) := by ring
      _ ≤ ((1 - t) ^ (-(1 / 2 : ℝ)) / (1 - s) ^ (-(1 / 2 : ℝ))) *
            Real.exp ((binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re) *
            Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1s_ratio hexp_b (by norm_num) (by positivity)) (Real.exp_pos _).le
  · -- Upper bound on ratio
    have h1s_ratio : (1 - t) ^ (-(1 / 2 : ℝ)) / (1 - s) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), inv_div_inv,
        div_le_one (by positivity)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hb_diff : (binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re ≤ 1 / 2 := by
      have hbt := (Complex.abs_re_le_norm _).trans (norm_binetDiff_le_uniform hc0 (by simp; linarith : (t : ℂ).re ≤ 1 / 2))
      have hbs := (Complex.abs_re_le_norm _).trans (norm_binetDiff_le_uniform hc0 (by simp; linarith : (s : ℂ).re ≤ 1 / 2))
      have h4c : 1 / (4 * c) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [(abs_le.mp hbt).2, (abs_le.mp hbs).1]
    have hexp_b : Real.exp ((binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re) ≤ 2 := by
      refine (Real.exp_le_exp.mpr hb_diff).trans ?_
      have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    rw [ht_re, hs_re]
    have hsplit : (1 - t) ^ (-(1 / 2 : ℝ)) * Real.exp (binetDiff c (t : ℂ)).re *
          Real.exp (c * (mellinPhi (t : ℂ) (fctXi1 L1)).re) /
          ((1 - s) ^ (-(1 / 2 : ℝ)) * Real.exp (binetDiff c (s : ℂ)).re *
          Real.exp (c * (mellinPhi (s : ℂ) (fctXi1 L1)).re)) =
        ((1 - t) ^ (-(1 / 2 : ℝ)) / (1 - s) ^ (-(1 / 2 : ℝ))) *
          Real.exp ((binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re) *
          Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) := by
      rw [Real.exp_sub, show -(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re)) =
        c * (mellinPhi (t : ℂ) (fctXi1 L1)).re - c * (mellinPhi (s : ℂ) (fctXi1 L1)).re by ring, Real.exp_sub]
      ring
    rw [hsplit]
    calc ((1 - t) ^ (-(1 / 2 : ℝ)) / (1 - s) ^ (-(1 / 2 : ℝ))) *
            Real.exp ((binetDiff c (t : ℂ)).re - (binetDiff c (s : ℂ)).re) *
            Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re)))
        ≤ 1 * 2 * Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1s_ratio hexp_b (Real.exp_pos _).le zero_le_one) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) := by ring

/-- Derivative of `u ↦ (mellinPhi (u : ℂ) (fctXi1 L1)).re` on `(0, 1)` is `stripGReal u + L1`. -/
private lemma hasDerivAt_mellinPhi_re {L1 u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun r : ℝ => (mellinPhi (r : ℂ) (fctXi1 L1)).re) (stripGReal u + L1) u := by
  have h1 := (hasDerivAt_mellinPhi_fct L1 (t := (u : ℂ)) (by rw [Complex.ofReal_re, abs_of_pos hu0]; exact hu1)).comp_ofReal
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1
  refine h2.congr_deriv ?_
  simp only [Complex.reCLM_apply]
  unfold fctRayP stripG stripGReal
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [ite_eq_right (Complex.ofReal_ne_zero.mpr hu0.ne'), ite_eq_right hu0.ne']
  have harg : (π : ℂ) * (u : ℂ) / 2 = ((π * u / 2 : ℝ) : ℂ) := by push_cast; ring
  have htan_pos : 0 < Real.tan (π * u / 2) / (π * u / 2) :=
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])) (by positivity)
  rw [harg, ← Complex.ofReal_tan, ← Complex.ofReal_div, ← Complex.ofReal_log htan_pos.le, Complex.ofReal_re]

/-! ### 2. Real-axis two-sided bounds `(fct:psi-real)` -/

/-- Pure real-calculus helper for the `x = c^{1/3} s ≥ 2` branch of `fctPsiCE_real_bounds`. -/
private lemma fctPsiCE_real_large_aux {c_g C_g c_A C_A c L1 s P_re : ℝ} {f : ℝ → ℝ}
    (hcg_pos : 0 < c_g) (hCg_pos : 0 < C_g) (hcA_pos : 0 < c_A) (hCA_pos : 0 < C_A)
    (hc1 : 1 ≤ c) (hs0 : 0 < s) (hL1_pos : 0 < L1) (hL1_hi : L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)))
    (hx2 : 2 ≤ c ^ (1 / 3 : ℝ) * s)
    (hP_re_eq : P_re = ∫ t in (0 : ℝ)..s, f t)
    (hf_int : IntervalIntegrable f volume 0 s)
    (hf_nn : ∀ {t : ℝ}, 0 < t → t ≤ s → 0 ≤ f t)
    (hf_lo : ∀ {t : ℝ}, 0 < t → t ≤ s →
      (1 / 4 : ℝ) * Real.exp (-(c * ((C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)))) * (c_A * t ^ (-(1 / 2 : ℝ))) ≤ f t)
    (hf_hi : ∀ {t : ℝ}, 0 < t → t ≤ s →
      f t ≤ 2 * Real.exp (-(c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)))) * (C_A * t ^ (-(1 / 2 : ℝ)))) :
    let x := c ^ (1 / 3 : ℝ) * s
    let M_x := max (C_g + 4) 1
    (c_A / (4 * Real.exp 1 * M_x)) * x ^ (-(5 / 2 : ℝ)) ≤ c ^ (1 / 6 : ℝ) * P_re ∧
      c ^ (1 / 6 : ℝ) * P_re ≤ (2 * Real.sqrt 2 * C_A * (24 / (7 * c_g) + 4 / c_g)) * x ^ (-(5 / 2 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc1]
  set x : ℝ := c ^ (1 / 3 : ℝ) * s
  set M_x : ℝ := max (C_g + 4) 1
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hs0
  have hcs3 : c * s ^ 3 = x ^ 3 := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hc0.le]; norm_num
  have hc16s12 : c ^ (1 / 6 : ℝ) * s ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
    dsimp only [x]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le hs0.le, ← Real.rpow_mul hc0.le]; norm_num
  have hx3_ge8 : 8 ≤ x ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx2 3
  have hL1_le_s2 : L1 ≤ 4 * s ^ 2 := by
    have hc23_le : c ^ (-(2 / 3 : ℝ)) ≤ s ^ 2 := by
      have h1 : 1 ≤ x ^ 2 := by nlinarith only [hx2]
      have hx2_eq : x ^ 2 = c ^ (2 / 3 : ℝ) * s ^ 2 := by
        dsimp only [x]; rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc0.le]; norm_num
      rw [hx2_eq] at h1
      have := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))).le
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hc0, show -(2 / 3 : ℝ) + 2 / 3 = 0 by norm_num,
        Real.rpow_zero, one_mul] at this
      exact this
    linarith only [hL1_hi, hc23_le]
  refine ⟨?_, ?_⟩
  · -- Lower bound: restrict to `[s - δ, s]` with `δ = s / (M_x * x^3)`
    set δ : ℝ := s / (M_x * x ^ 3)
    have hMx_ge1 : 1 ≤ M_x := le_max_right _ _
    have hδ_pos : 0 < δ := by positivity
    have hMx_x3 : 8 ≤ M_x * x ^ 3 := by nlinarith only [hMx_ge1, hx3_ge8]
    have hδ_le : δ ≤ s / 8 := div_le_div_of_nonneg_left hs0.le (by norm_num) hMx_x3
    set a : ℝ := s - δ
    have ha_pos : 0 < a := by dsimp only [a]; linarith only [hs0, hδ_le]
    have has : a ≤ s := by dsimp only [a]; linarith only [hδ_pos]
    have ha_mem : a ∈ Set.uIcc 0 s := by rw [Set.uIcc_of_le hs0.le]; exact ⟨ha_pos.le, has⟩
    have hf_0a : IntervalIntegrable f volume 0 a := hf_int.mono_set (Set.uIcc_subset_uIcc_left ha_mem)
    have hf_as : IntervalIntegrable f volume a s := hf_int.mono_set (Set.uIcc_subset_uIcc_right ha_mem)
    have h0a_nn : 0 ≤ ∫ t in (0 : ℝ)..a, f t := by
      rw [intervalIntegral.integral_of_le ha_pos.le]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht => hf_nn ht.1 (ht.2.trans has)
    have hsplit : P_re = (∫ t in (0 : ℝ)..a, f t) + ∫ t in a..s, f t := by
      rw [hP_re_eq, intervalIntegral.integral_add_adjacent_intervals hf_0a hf_as]
    have hpt_as : ∀ t ∈ Icc a s, ((1 / 4 : ℝ) * Real.exp (-1) * c_A * s ^ (-(1 / 2 : ℝ))) ≤ f t := fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hphi_le1 : c * ((C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)) ≤ 1 := by
        have hs3t3 : s ^ 3 - t ^ 3 ≤ 3 * s ^ 2 * (s - t) := by
          have : s ^ 3 - t ^ 3 = (s - t) * (s ^ 2 + s * t + t ^ 2) := by ring
          rw [this]
          have : s ^ 2 + s * t + t ^ 2 ≤ 3 * s ^ 2 := by nlinarith only [ht.2, ht0]
          calc (s - t) * (s ^ 2 + s * t + t ^ 2) ≤ (s - t) * (3 * s ^ 2) :=
                mul_le_mul_of_nonneg_left this (by linarith only [ht.2])
            _ = 3 * s ^ 2 * (s - t) := by ring
        have hstep : (C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) ≤ M_x * s ^ 2 * δ := by
          have h1 : (C_g / 3) * (s ^ 3 - t ^ 3) ≤ C_g * s ^ 2 * (s - t) := by
            have := mul_le_mul_of_nonneg_left hs3t3 (by linarith only [hCg_pos] : 0 ≤ C_g / 3)
            linarith only [this]
          have h2 : L1 * (s - t) ≤ 4 * s ^ 2 * (s - t) := mul_le_mul_of_nonneg_right hL1_le_s2 (by linarith only [ht.2])
          have h3 : (C_g + 4) * s ^ 2 * (s - t) ≤ M_x * s ^ 2 * δ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)) (by dsimp only [a] at ht; linarith only [ht.1])
              (by linarith only [ht.2]) (by positivity)
          linarith only [h1, h2, h3]
        calc c * ((C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t))
            ≤ c * (M_x * s ^ 2 * δ) := mul_le_mul_of_nonneg_left hstep hc0.le
          _ = (c * s ^ 3) / x ^ 3 := by dsimp only [δ]; field_simp [hx_pos.ne', (show M_x ≠ 0 by linarith only [hMx_ge1])]
          _ = 1 := by rw [hcs3, div_self (pow_ne_zero 3 hx_pos.ne')]
      have hexp : Real.exp (-1) ≤ Real.exp (-(c * ((C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)))) :=
        Real.exp_le_exp.mpr (by linarith only [hphi_le1])
      have ht12 : s ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num)
      calc (1 / 4 : ℝ) * Real.exp (-1) * c_A * s ^ (-(1 / 2 : ℝ))
          = (1 / 4 : ℝ) * Real.exp (-1) * (c_A * s ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (1 / 4 : ℝ) * Real.exp (-(c * ((C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)))) * (c_A * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) (mul_le_mul_of_nonneg_left ht12 hcA_pos.le)
              (by positivity) (by positivity)
        _ ≤ f t := hf_lo ht0 ht.2
    have hint_as := intervalIntegral.integral_mono_on has intervalIntegrable_const hf_as hpt_as
    rw [intervalIntegral.integral_const, smul_eq_mul, show s - a = δ by dsimp only [a]; ring] at hint_as
    have hPre_lb : δ * ((1 / 4 : ℝ) * Real.exp (-1) * c_A * s ^ (-(1 / 2 : ℝ))) ≤ P_re := by linarith only [hsplit, h0a_nn, hint_as]
    have hmul := mul_le_mul_of_nonneg_left hPre_lb (Real.rpow_pos_of_pos hc0 (1 / 6 : ℝ)).le
    have hx_pow : x ^ (1 / 2 : ℝ) / x ^ 3 = x ^ (-(5 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast x 3, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]; congr 1; norm_num
    have hs_pow : s * s ^ (-(1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    calc (c_A / (4 * Real.exp 1 * M_x)) * x ^ (-(5 / 2 : ℝ))
        = c ^ (1 / 6 : ℝ) * (δ * ((1 / 4 : ℝ) * Real.exp (-1) * c_A * s ^ (-(1 / 2 : ℝ)))) := by
            dsimp only [δ]
            rw [← hx_pow, ← hc16s12, ← hs_pow, Real.exp_neg]
            field_simp [(Real.exp_pos 1).ne', hx_pos.ne', (show M_x ≠ 0 by linarith only [hMx_ge1])]
      _ ≤ c ^ (1 / 6 : ℝ) * P_re := hmul
  · -- Upper bound: split `[0, s]` into `[0, s/2]` and `[s/2, s]`
    set m : ℝ := s / 2
    have hm_pos : 0 < m := by positivity
    have hms : m ≤ s := by dsimp only [m]; linarith only [hs0]
    have hm_mem : m ∈ Set.uIcc 0 s := by rw [Set.uIcc_of_le hs0.le]; exact ⟨hm_pos.le, hms⟩
    have hf_0m : IntervalIntegrable f volume 0 m := hf_int.mono_set (Set.uIcc_subset_uIcc_left hm_mem)
    have hf_ms : IntervalIntegrable f volume m s := hf_int.mono_set (Set.uIcc_subset_uIcc_right hm_mem)
    have hsplit : P_re = (∫ t in (0 : ℝ)..m, f t) + ∫ t in m..s, f t := by
      rw [hP_re_eq, intervalIntegral.integral_add_adjacent_intervals hf_0m hf_ms]
    -- Piece 1: `∫ 0..(s/2)`
    have h_p1 : c ^ (1 / 6 : ℝ) * ∫ t in (0 : ℝ)..m, f t ≤
        2 * Real.sqrt 2 * C_A * (24 / (7 * c_g)) * x ^ (-(5 / 2 : ℝ)) := by
      have hpt : ∀ t ∈ Ioc (0 : ℝ) m, f t ≤ (2 * Real.exp (-((7 * c_g / 24) * x ^ 3)) * C_A) * t ^ (-(1 / 2 : ℝ)) :=
        fun t ht => by
          have ht0 : 0 < t := ht.1
          have hphi_lb : (7 * c_g / 24) * x ^ 3 ≤ c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)) := by
            have ht3 : t ^ 3 ≤ s ^ 3 / 8 := by
              have h := pow_le_pow_left₀ ht0.le ht.2 3
              have heq : m ^ 3 = s ^ 3 / 8 := by dsimp only [m]; ring
              linarith only [h, heq]
            have hL_nn : 0 ≤ L1 * (s - t) := mul_nonneg hL1_pos.le (by linarith only [ht.2, hms])
            have h1 : (c_g / 3) * (7 / 8 * s ^ 3) ≤ (c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) := by
              have := mul_le_mul_of_nonneg_left (show 7 / 8 * s ^ 3 ≤ s ^ 3 - t ^ 3 by linarith only [ht3]) (by linarith only [hcg_pos] : 0 ≤ c_g / 3)
              linarith only [this, hL_nn]
            calc (7 * c_g / 24) * x ^ 3 = c * ((c_g / 3) * (7 / 8 * s ^ 3)) := by rw [← hcs3]; ring
              _ ≤ c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)) := mul_le_mul_of_nonneg_left h1 hc0.le
          have hexp := Real.exp_le_exp.mpr (neg_le_neg hphi_lb)
          calc f t ≤ 2 * Real.exp (-(c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)))) * (C_A * t ^ (-(1 / 2 : ℝ))) :=
                hf_hi ht0 (ht.2.trans hms)
            _ ≤ 2 * Real.exp (-((7 * c_g / 24) * x ^ 3)) * (C_A * t ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
            _ = (2 * Real.exp (-((7 * c_g / 24) * x ^ 3)) * C_A) * t ^ (-(1 / 2 : ℝ)) := by ring
      have hm_int : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 m :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hm_val : ∫ t in (0 : ℝ)..m, t ^ (-(1 / 2 : ℝ)) = 2 * m ^ (1 / 2 : ℝ) := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))), Real.zero_rpow (by norm_num), sub_zero]
        norm_num; ring
      have hmono : ∫ t in (0 : ℝ)..m, f t ≤ ∫ t in (0 : ℝ)..m, (2 * Real.exp (-((7 * c_g / 24) * x ^ 3)) * C_A) * t ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le hm_pos.le, intervalIntegral.integral_of_le hm_pos.le]
        exact setIntegral_mono_on hf_0m.1 (hm_int.const_mul _).1 measurableSet_Ioc hpt
      rw [intervalIntegral.integral_const_mul, hm_val] at hmono
      have hm12 : 2 * m ^ (1 / 2 : ℝ) = Real.sqrt 2 * s ^ (1 / 2 : ℝ) := by
        dsimp only [m]
        rw [Real.div_rpow hs0.le (by norm_num), ← Real.sqrt_eq_rpow 2]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        linarith only [h2]
      have hexp_x : x ^ (1 / 2 : ℝ) * Real.exp (-((7 * c_g / 24) * x ^ 3)) ≤ (24 / (7 * c_g)) * x ^ (-(5 / 2 : ℝ)) := by
        have hu : (7 * c_g / 24) * x ^ 3 * Real.exp (-((7 * c_g / 24) * x ^ 3)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith only [Real.add_one_le_exp ((7 * c_g / 24) * x ^ 3)]
        have hpow : x ^ (-(5 / 2 : ℝ)) * x ^ 3 = x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx_pos]; congr 1; norm_num
        have hmul := mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hx_pos (-(5 / 2 : ℝ))).le
        have heq : (7 * c_g / 24) * (x ^ (1 / 2 : ℝ) * Real.exp (-((7 * c_g / 24) * x ^ 3))) ≤ x ^ (-(5 / 2 : ℝ)) := by
          calc (7 * c_g / 24) * (x ^ (1 / 2 : ℝ) * Real.exp (-((7 * c_g / 24) * x ^ 3)))
              = (7 * c_g / 24) * x ^ 3 * Real.exp (-((7 * c_g / 24) * x ^ 3)) * x ^ (-(5 / 2 : ℝ)) := by rw [← hpow]; ring
            _ ≤ 1 * x ^ (-(5 / 2 : ℝ)) := hmul
            _ = x ^ (-(5 / 2 : ℝ)) := one_mul _
        calc x ^ (1 / 2 : ℝ) * Real.exp (-((7 * c_g / 24) * x ^ 3))
            = (24 / (7 * c_g)) * ((7 * c_g / 24) * (x ^ (1 / 2 : ℝ) * Real.exp (-((7 * c_g / 24) * x ^ 3)))) := by
                field_simp [hcg_pos.ne']
          _ ≤ (24 / (7 * c_g)) * x ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left heq (by positivity)
      calc c ^ (1 / 6 : ℝ) * ∫ t in (0 : ℝ)..m, f t
          ≤ c ^ (1 / 6 : ℝ) * ((2 * Real.exp (-((7 * c_g / 24) * x ^ 3)) * C_A) * (2 * m ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 2 * Real.sqrt 2 * C_A * (x ^ (1 / 2 : ℝ) * Real.exp (-((7 * c_g / 24) * x ^ 3))) := by rw [hm12, ← hc16s12]; ring
        _ ≤ 2 * Real.sqrt 2 * C_A * ((24 / (7 * c_g)) * x ^ (-(5 / 2 : ℝ))) := by gcongr
        _ = 2 * Real.sqrt 2 * C_A * (24 / (7 * c_g)) * x ^ (-(5 / 2 : ℝ)) := by ring
    -- Piece 2: `∫ (s/2)..s`
    have h_p2 : c ^ (1 / 6 : ℝ) * ∫ t in m..s, f t ≤
        2 * Real.sqrt 2 * C_A * (4 / c_g) * x ^ (-(5 / 2 : ℝ)) := by
      set κ : ℝ := c * (c_g / 4) * s ^ 2
      have hκ_pos : 0 < κ := by positivity
      have hpt : ∀ t ∈ Icc m s, f t ≤ (2 * Real.sqrt 2 * C_A * s ^ (-(1 / 2 : ℝ))) * Real.exp (-(κ * (s - t))) :=
        fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le hm_pos ht.1
          have hphi_lb : κ * (s - t) ≤ c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)) := by
            have hs3t3 : (3 / 4 : ℝ) * s ^ 2 * (s - t) ≤ s ^ 3 - t ^ 3 := by
              have : s ^ 3 - t ^ 3 = (s - t) * (s ^ 2 + s * t + t ^ 2) := by ring
              rw [this]
              have hq : (3 / 4 : ℝ) * s ^ 2 ≤ s ^ 2 + s * t + t ^ 2 := by nlinarith only [ht.1, hs0, ht0]
              calc (3 / 4 : ℝ) * s ^ 2 * (s - t) = (s - t) * ((3 / 4 : ℝ) * s ^ 2) := by ring
                _ ≤ (s - t) * (s ^ 2 + s * t + t ^ 2) := mul_le_mul_of_nonneg_left hq (by linarith only [ht.2])
            have hL_nn : 0 ≤ L1 * (s - t) := mul_nonneg hL1_pos.le (by linarith only [ht.2])
            have h1 : (c_g / 3) * ((3 / 4 : ℝ) * s ^ 2 * (s - t)) ≤ (c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) := by
              have := mul_le_mul_of_nonneg_left hs3t3 (by linarith only [hcg_pos] : 0 ≤ c_g / 3)
              linarith only [this, hL_nn]
            calc κ * (s - t) = c * ((c_g / 3) * ((3 / 4 : ℝ) * s ^ 2 * (s - t))) := by dsimp only [κ]; ring
              _ ≤ c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)) := mul_le_mul_of_nonneg_left h1 hc0.le
          have hexp := Real.exp_le_exp.mpr (neg_le_neg hphi_lb)
          have ht12 : t ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * s ^ (-(1 / 2 : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos hm_pos ht.1 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
            have h2 : m ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * s ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg hm_pos.le]
              dsimp only [m]
              rw [Real.div_rpow hs0.le (by norm_num), inv_div, ← Real.sqrt_eq_rpow 2, Real.rpow_neg hs0.le, div_eq_mul_inv]
            rwa [h2] at h1
          calc f t ≤ 2 * Real.exp (-(c * ((c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)))) * (C_A * t ^ (-(1 / 2 : ℝ))) :=
                hf_hi ht0 ht.2
            _ ≤ 2 * Real.exp (-(κ * (s - t))) * (C_A * (Real.sqrt 2 * s ^ (-(1 / 2 : ℝ)))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) (mul_le_mul_of_nonneg_left ht12 hCA_pos.le)
                  (by positivity) (by positivity)
            _ = (2 * Real.sqrt 2 * C_A * s ^ (-(1 / 2 : ℝ))) * Real.exp (-(κ * (s - t))) := by ring
      have hint_exp : ∫ t in m..s, Real.exp (-(κ * (s - t))) ≤ 1 / κ := by
        have hF : ∀ t ∈ Set.uIcc m s,
            HasDerivAt (fun r : ℝ => (1 / κ) * Real.exp (-(κ * (s - r)))) (Real.exp (-(κ * (s - t)))) t :=
          fun t _ => by
            have h1 : HasDerivAt (fun r : ℝ => -(κ * (s - r))) κ t := by
              have := ((hasDerivAt_id t).const_sub s).const_mul κ |>.neg
              exact this.congr_deriv (by ring)
            exact (h1.exp.const_mul (1 / κ)).congr_deriv (by field_simp [hκ_pos.ne'])
        have hcont_e : Continuous (fun r : ℝ => Real.exp (-(κ * (s - r)))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_e.intervalIntegrable _ _)]
        simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
        linarith only [mul_pos (by positivity : 0 < 1 / κ) (Real.exp_pos (-(κ * (s - m))))]
      have hmono := intervalIntegral.integral_mono_on hms hf_ms
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg).intervalIntegrable _ _ |>.const_mul _)
        hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hpow_κ : c ^ (1 / 6 : ℝ) * (s ^ (-(1 / 2 : ℝ)) / (c * s ^ 2)) = x ^ (-(5 / 2 : ℝ)) := by
        dsimp only [x]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le hs0.le, ← Real.rpow_mul hc0.le,
          show (1 / 3 : ℝ) * -(5 / 2 : ℝ) = -(5 / 6 : ℝ) by norm_num]
        have hc_eq : c ^ (1 / 6 : ℝ) / c = c ^ (-(5 / 6 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
        have hs_eq : s ^ (-(1 / 2 : ℝ)) / s ^ 2 = s ^ (-(5 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]; congr 1; norm_num
        calc c ^ (1 / 6 : ℝ) * (s ^ (-(1 / 2 : ℝ)) / (c * s ^ 2))
            = (c ^ (1 / 6 : ℝ) / c) * (s ^ (-(1 / 2 : ℝ)) / s ^ 2) := by ring
          _ = c ^ (-(5 / 6 : ℝ)) * s ^ (-(5 / 2 : ℝ)) := by rw [hc_eq, hs_eq]
      calc c ^ (1 / 6 : ℝ) * ∫ t in m..s, f t
          ≤ c ^ (1 / 6 : ℝ) * ((2 * Real.sqrt 2 * C_A * s ^ (-(1 / 2 : ℝ))) * (1 / κ)) :=
            mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hint_exp (by positivity))) (by positivity)
        _ = 2 * Real.sqrt 2 * C_A * (4 / c_g) * (c ^ (1 / 6 : ℝ) * (s ^ (-(1 / 2 : ℝ)) / (c * s ^ 2))) := by
            dsimp only [κ]; field_simp [hc0.ne', hcg_pos.ne', hs0.ne']
        _ = 2 * Real.sqrt 2 * C_A * (4 / c_g) * x ^ (-(5 / 2 : ℝ)) := by rw [hpow_κ]
    rw [hsplit, mul_add]
    have heq : 2 * Real.sqrt 2 * C_A * (24 / (7 * c_g)) * x ^ (-(5 / 2 : ℝ)) +
        2 * Real.sqrt 2 * C_A * (4 / c_g) * x ^ (-(5 / 2 : ℝ)) =
        (2 * Real.sqrt 2 * C_A * (24 / (7 * c_g) + 4 / c_g)) * x ^ (-(5 / 2 : ℝ)) := by ring
    linarith only [h_p1, h_p2, heq]

/-- **Real-axis two-sided bounds for `c^{1/6} Ψ_c^{CE}(s)` (`(fct:psi-real)`)**:
with strictly absolute constants `c_re, C_re > 0`, for `c ≥ c₀(K₄)` and `0 < s ≤ 3/8`
(with `x = c^{1/3} s`):
* `Ψ_c^{CE}(s)` is real and strictly positive;
* `x ≤ 2 → c_re x^{1/2} ≤ c^{1/6} (Ψ_c^{CE}(s)).re ≤ C_re x^{1/2}`;
* `2 ≤ x → c_re x^{-5/2} ≤ c^{1/6} (Ψ_c^{CE}(s)).re ≤ C_re x^{-5/2}`. -/
theorem fctPsiCE_real_bounds :
    ∃ c_re C_re : ℝ, 0 < c_re ∧ 0 < C_re ∧
      ∀ {K4 : ℝ} (_hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4),
        ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c s : ℝ}, c₀ ≤ c → 0 < s → s ≤ 3 / 8 →
          let L1 := fctWarpL1K .ce h (-1) c
          let α := fctWarpAlphaK .ce h (-1) c
          let x := c ^ (1 / 3 : ℝ) * s
          let P := fctPsiK .ce K4 (-1) c L1 α (s : ℂ)
          P.im = 0 ∧ 0 < P.re ∧
          (x ≤ 2 → c_re * x ^ (1 / 2 : ℝ) ≤ c ^ (1 / 6 : ℝ) * P.re ∧
            c ^ (1 / 6 : ℝ) * P.re ≤ C_re * x ^ (1 / 2 : ℝ)) ∧
          (2 ≤ x → c_re * x ^ (-(5 / 2 : ℝ)) ≤ c ^ (1 / 6 : ℝ) * P.re ∧
            c ^ (1 / 6 : ℝ) * P.re ≤ C_re * x ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨c_g, C_g, hcg_pos, hCg_pos, hsg_2s⟩ := stripGReal_two_sided_38
  obtain ⟨C_φ, hCφ_pos, hLφ_sq⟩ := norm_L1_mul_phiKill_le_sq
  obtain ⟨c_H, C_H, hcH_pos, hCH_pos, hH_real, _⟩ := ctHGk_ce_strip_bounds
  set c_A : ℝ := (9 / 10 : ℝ) * c_g * c_H
  set C_A : ℝ := (11 / 10 : ℝ) * (C_g + C_φ) * C_H
  set M_x : ℝ := max (C_g + 4) 1
  set c_sm : ℝ := (1 / 2 : ℝ) * c_A * Real.exp (-((8 / 3 : ℝ) * C_g + 8))
  set C_sm : ℝ := 4 * C_A
  set c_lg : ℝ := c_A / (4 * Real.exp 1 * M_x)
  set C_lg : ℝ := 2 * Real.sqrt 2 * C_A * (24 / (7 * c_g) + 4 / c_g)
  refine ⟨min c_sm c_lg, max C_sm C_lg, by positivity, by positivity, fun {K4} hK4 h => ?_⟩
  obtain ⟨c_L1, hcL1_1, hL1_bds⟩ := fctWarpL1K_ce_bounds hK4 h
  obtain ⟨_, c_D, _, _, hD_bds⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  refine ⟨max (max c_L1 c_D) (max c_Dc 64), le_max_of_le_right (le_max_right _ _ |>.trans' (by norm_num)),
    fun {c s} hc hs0 hs1 => ?_⟩
  have hc1 : 1 ≤ c := (by norm_num : (1 : ℝ) ≤ 64).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hc0 : 0 < c := by linarith
  have hcL1' : c_L1 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcD' : c_D ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcDc' : c_Dc ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨hL1_lo, hL1_hi, hL1_pos, _⟩ := hL1_bds hcL1'
  obtain ⟨_, _, hD_real⟩ := hD_bds hcD'
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  set x : ℝ := c ^ (1 / 3 : ℝ) * s
  set P : ℂ := fctPsiK .ce K4 (-1) c L1 α (s : ℂ)
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hs0
  -- Conjugate symmetry gives `P.im = 0`
  have hP_im : P.im = 0 := by
    have hD_conj : ∀ ζ ∈ closedStrip,
        fctDcompAtK .ce K4 c α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctDcompAtK .ce K4 c α ζ) :=
      fun ζ hζ => hDc_c.conj ζ hζ
    have hH_conj : ∀ ζ ∈ closedStrip,
        ctHGk .ce (-1) (starRingEnd ℂ ζ) = starRingEnd ℂ (ctHGk .ce (-1) ζ) :=
      fun ζ hζ => ctHGk_ce_conj (-1) hζ
    have hconj := fctPsiK_conj .ce (L1 := L1) hD_conj hH_conj (ζ := (s : ℂ)) (by simpa using hs0.le) (by simp; linarith)
    rw [Complex.conj_ofReal] at hconj
    have := congrArg Complex.im hconj; simp at this; linarith
  -- Pointwise real integrand `f(t) = (K₀(t)/K₀(s)) * (A_-(t)).re` on `(0, s]`
  have hA_bds : ∀ {t : ℝ}, 0 < t → t ≤ 3 / 8 →
      (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).im = 0 ∧
      c_A * t ^ (-(1 / 2 : ℝ)) ≤ (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re ∧
      (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re ≤ C_A * t ^ (-(1 / 2 : ℝ)) := fun {t} ht0 ht1 => by
    have hH := hH_real t ht0 (by linarith)
    have hD := hD_real t ht0.le (by linarith)
    dsimp only [fctDcompK] at hD
    have hsg := hsg_2s ht0 ht1
    have hphi_real := phiPQ_pos_and_lt_one_real (p := 8) (q := 8) (by omega) (by omega)
      (by positivity : 0 < c ^ (-(1 / 12 : ℝ))) ht0
    have hphi_ofReal : phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ) =
        (((phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re : ℝ) : ℂ) := by
      have h := phiPQ_conj 8 8 (c ^ (-(1 / 12 : ℝ))) (t : ℂ)
      rw [Complex.conj_ofReal] at h
      have him : (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).im = 0 := by
        unfold phiKill; have := congrArg Complex.im h; simp at this; linarith
      apply Complex.ext
      · simp
      · simpa using him
    have hphi_pos : 0 < (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re := by
      unfold phiKill; exact hphi_real.1
    have hsg_real : stripG (t : ℂ) = (stripGReal t : ℂ) := by
      unfold stripG stripGReal
      rw [ite_eq_right (Complex.ofReal_ne_zero.mpr ht0.ne'), ite_eq_right ht0.ne']
      have harg : (π : ℂ) * (t : ℂ) / 2 = ((π * t / 2 : ℝ) : ℂ) := by push_cast; ring
      have htan_pos : 0 < Real.tan (π * t / 2) / (π * t / 2) :=
        div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])) (by positivity)
      rw [harg, ← Complex.ofReal_tan, ← Complex.ofReal_div, ← Complex.ofReal_log htan_pos.le]
    have hD_eq : fctDcompAtK .ce K4 c α (t : ℂ) = (((fctDcompAtK .ce K4 c α (t : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hD.1
    have hH_eq : ctHGk .ce (-1) (t : ℂ) = (((ctHGk .ce (-1) (t : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hH.1
    have hA_eq : fctWarpAK .ce K4 (-1) c L1 α (t : ℂ) =
        (((stripGReal t + L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re) *
          (fctDcompAtK .ce K4 c α (t : ℂ)).re * (ctHGk .ce (-1) (t : ℂ)).re : ℝ) : ℂ) := by
      unfold fctWarpAK
      conv_lhs => rw [hsg_real, hphi_ofReal, hD_eq, hH_eq]
      push_cast; ring
    rw [hA_eq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_⟩
    · have hfac1 : c_g * t ^ 2 ≤ stripGReal t + L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re := by
        nlinarith only [hsg.1, mul_pos hL1_pos hphi_pos]
      have hpow : t ^ 2 * t ^ (-(5 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; norm_num
      have hfac1_nn : 0 ≤ stripGReal t + L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re :=
        le_trans (by positivity) hfac1
      calc c_A * t ^ (-(1 / 2 : ℝ))
          = (c_g * t ^ 2) * (9 / 10) * (c_H * t ^ (-(5 / 2 : ℝ))) := by
              dsimp only [c_A]; rw [← hpow]; ring
        _ ≤ (stripGReal t + L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re) *
              (fctDcompAtK .ce K4 c α (t : ℂ)).re * (ctHGk .ce (-1) (t : ℂ)).re := by
              have h1 := mul_le_mul hfac1 hD.2.1 (by norm_num) hfac1_nn
              exact mul_le_mul h1 hH.2.1 (by positivity) (mul_nonneg hfac1_nn (by linarith only [hD.2.1]))
    · have hLphi : L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re ≤ C_φ * t ^ 2 := by
        have h1 := hLφ_sq (z := (t : ℂ)) hc1 hL1_pos.le hL1_hi (by simpa using ht0.le)
          (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith)
        rw [Complex.norm_real, Real.norm_of_nonneg ht0.le] at h1
        have h2 : (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re ≤ ‖phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        exact (mul_le_mul_of_nonneg_left h2 hL1_pos.le).trans h1
      have hfac1 : stripGReal t + L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re ≤ (C_g + C_φ) * t ^ 2 := by
        nlinarith only [hsg.2, hLphi]
      have hpow : t ^ 2 * t ^ (-(5 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; norm_num
      have hH_nn : 0 ≤ (ctHGk .ce (-1) (t : ℂ)).re := le_trans (by positivity) hH.2.1
      calc (stripGReal t + L1 * (phiKill (c ^ (-(1 / 12 : ℝ))) (t : ℂ)).re) *
              (fctDcompAtK .ce K4 c α (t : ℂ)).re * (ctHGk .ce (-1) (t : ℂ)).re
          ≤ ((C_g + C_φ) * t ^ 2) * (11 / 10) * (C_H * t ^ (-(5 / 2 : ℝ))) := by
              have h1 := mul_le_mul hfac1 hD.2.2 (by linarith only [hD.2.1]) (by positivity)
              exact mul_le_mul h1 hH.2.2 hH_nn (by positivity)
        _ = C_A * t ^ (-(1 / 2 : ℝ)) := by
              dsimp only [C_A]; rw [← hpow]; ring
  -- Rewrite `P.re` as a real integral `∫ t in (0 : ℝ)..s, f t`
  let f : ℝ → ℝ := fun t =>
    ((mellinK0 c (t : ℂ) (fctXi1 L1)).re / (mellinK0 c (s : ℂ) (fctXi1 L1)).re) *
      (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re
  have hKs_bds := mellinK0_real_ratio (c := c) (L1 := L1) hc1 hs0.le le_rfl hs1
  have hP_re_eq : P.re = ∫ t in (0 : ℝ)..s, f t := by
    have hseg : IntervalIntegrable (fun r : ℝ =>
        mellinK0 c ((r : ℂ) * (s : ℂ)) (fctXi1 L1) * fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * (s : ℂ)))
        volume 0 1 :=
      fctWarpKAK_segment_integrable .ce hc0 hDc_c.cont hDc_c.bd (KernelBandFacts.cont (-1))
        (kernelBand_hHb .ce (-1)) (by simpa using hs0.le) (by simp; linarith)
    have hP_def : P = (mellinK0 c (s : ℂ) (fctXi1 L1))⁻¹ *
        ((s : ℂ) * ∫ r in (0 : ℝ)..1,
          mellinK0 c ((r : ℂ) * (s : ℂ)) (fctXi1 L1) * fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * (s : ℂ))) := rfl
    have hre1 : P.re = ((mellinK0 c (s : ℂ) (fctXi1 L1)).re)⁻¹ *
        (s * ∫ r in (0 : ℝ)..1, (mellinK0 c ((r : ℂ) * (s : ℂ)) (fctXi1 L1) *
          fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * (s : ℂ))).re) := by
      have hKs_ofReal : mellinK0 c (s : ℂ) (fctXi1 L1) = (((mellinK0 c (s : ℂ) (fctXi1 L1)).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hKs_bds.1]
      rw [hP_def, hKs_ofReal, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      congr 2
      exact (Complex.reCLM.intervalIntegral_comp_comm hseg).symm
    rw [hre1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right f (a := (0 : ℝ)) (b := 1) (c := s)
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    have hcomp' : ∫ t in (0 : ℝ)..s, f t = ∫ r in (0 : ℝ)..1, s * f (r * s) := by
      rw [intervalIntegral.integral_const_mul, hcomp hs0.ne', ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
    rw [hcomp']
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr0 : 0 < r := hr.1
    have hrs0 : 0 < r * s := mul_pos hr0 hs0
    have hrs1 : r * s ≤ 3 / 8 := by nlinarith only [hr.1, hr.2, hs0, hs1]
    have hKrs := mellinK0_real_ratio (c := c) (L1 := L1) hc1 hrs0.le (by nlinarith only [hr.2, hs0]) hs1
    have hArs := hA_bds hrs0 hrs1
    dsimp only [f]
    have hcast : (r : ℂ) * (s : ℂ) = ((r * s : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.mul_re, hKrs.1, hArs.1, mul_zero, sub_zero]
    ring
  -- `IntervalIntegrable f volume 0 s`
  have hf_int : IntervalIntegrable f volume 0 s := by
    have hseg : IntervalIntegrable (fun r : ℝ =>
        mellinK0 c ((r : ℂ) * (s : ℂ)) (fctXi1 L1) * fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * (s : ℂ)))
        volume 0 1 :=
      fctWarpKAK_segment_integrable .ce hc0 hDc_c.cont hDc_c.bd (KernelBandFacts.cont (-1))
        (kernelBand_hHb .ce (-1)) (by simpa using hs0.le) (by simp; linarith)
    have hre_seg : IntervalIntegrable (fun r : ℝ =>
        (mellinK0 c ((r : ℂ) * (s : ℂ)) (fctXi1 L1) *
          fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * (s : ℂ))).re) volume 0 1 :=
      ⟨Complex.reCLM.integrable_comp hseg.1, Complex.reCLM.integrable_comp hseg.2⟩
    have hre_int : IntervalIntegrable (fun r : ℝ =>
        ((mellinK0 c (s : ℂ) (fctXi1 L1)).re)⁻¹ *
          (s * (mellinK0 c ((r : ℂ) * (s : ℂ)) (fctXi1 L1) *
            fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * (s : ℂ))).re)) volume 0 1 :=
      (hre_seg.const_mul s).const_mul _
    have hcongr : IntervalIntegrable (fun r : ℝ => s * f (r * s)) volume 0 1 := by
      refine hre_int.congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
      rw [Set.uIoc_of_le zero_le_one] at hr
      have hrs0 : 0 < r * s := mul_pos hr.1 hs0
      have hKrs := mellinK0_real_ratio (c := c) (L1 := L1) hc1 hrs0.le (by nlinarith only [hr.2, hs0]) hs1
      have hArs := hA_bds hrs0 (by nlinarith only [hr.1, hr.2, hs0, hs1])
      dsimp only [f]
      have hcast : (r : ℂ) * (s : ℂ) = ((r * s : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.mul_re, hKrs.1, hArs.1, mul_zero, sub_zero]
      ring
    have hfrs : IntervalIntegrable (fun r : ℝ => f (r * s)) volume 0 1 := by
      refine (hcongr.const_mul s⁻¹).congr_ae (ae_of_all _ fun r => ?_)
      field_simp [hs0.ne']
    have hcomp : IntervalIntegrable (fun t : ℝ => f ((t * s⁻¹) * s)) volume 0 s := by
      have h1 := hfrs.comp_mul_right (c := s⁻¹)
      simpa [zero_div, div_inv_eq_mul, one_mul] using h1
    exact hcomp.congr_ae (ae_of_all _ fun t => by simp [mul_assoc, inv_mul_cancel₀ hs0.ne'])
  -- Phase increment bounds `(mellinPhi s).re - (mellinPhi t).re` for `0 < t ≤ s`
  have hphi_inc : ∀ {t : ℝ}, 0 < t → t ≤ s →
      (c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) ≤
        (mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re ∧
      (mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re ≤
        (C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) := fun {t} ht0 hts => by
    have hd : ∀ u ∈ Set.uIcc t s,
        HasDerivAt (fun r : ℝ => (mellinPhi (r : ℂ) (fctXi1 L1)).re) (stripGReal u + L1) u := fun u hu => by
      rw [Set.uIcc_of_le hts] at hu
      exact hasDerivAt_mellinPhi_re (by linarith only [ht0, hu.1]) (by linarith only [hu.2, hs1])
    have hcont : ContinuousOn (fun u : ℝ => stripGReal u + L1) (Set.uIcc t s) := by
      intro u hu; rw [Set.uIcc_of_le hts] at hu
      exact ((hasDerivAt_stripGReal (by linarith only [ht0, hu.1]) (by linarith only [hu.2, hs1])).continuousAt.add
        continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
    rw [← hftc]
    have hlo_int : ∫ u in t..s, (c_g * u ^ 2 + L1) = (c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) := by
      have hF : ∀ u ∈ Set.uIcc t s, HasDerivAt (fun r : ℝ => (c_g / 3) * r ^ 3 + L1 * r) (c_g * u ^ 2 + L1) u :=
        fun u _ => by
          have h1 := ((hasDerivAt_pow 3 u).const_mul (c_g / 3)).add ((hasDerivAt_id u).const_mul L1)
          exact h1.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.mul (continuous_pow 2)).add continuous_const).intervalIntegrable _ _)]
      ring
    have hhi_int : ∫ u in t..s, (C_g * u ^ 2 + L1) = (C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) := by
      have hF : ∀ u ∈ Set.uIcc t s, HasDerivAt (fun r : ℝ => (C_g / 3) * r ^ 3 + L1 * r) (C_g * u ^ 2 + L1) u :=
        fun u _ => by
          have h1 := ((hasDerivAt_pow 3 u).const_mul (C_g / 3)).add ((hasDerivAt_id u).const_mul L1)
          exact h1.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.mul (continuous_pow 2)).add continuous_const).intervalIntegrable _ _)]
      ring
    refine ⟨?_, ?_⟩
    · rw [← hlo_int]
      exact intervalIntegral.integral_mono_on hts
        (((continuous_const.mul (continuous_pow 2)).add continuous_const).intervalIntegrable _ _)
        hcont.intervalIntegrable fun u hu => by
          have h1 := (hsg_2s (u := u) (by linarith only [ht0, hu.1]) (by linarith only [hu.2, hs1])).1
          linarith only [h1]
    · rw [← hhi_int]
      exact intervalIntegral.integral_mono_on hts hcont.intervalIntegrable
        (((continuous_const.mul (continuous_pow 2)).add continuous_const).intervalIntegrable _ _)
        fun u hu => by
          have h1 := (hsg_2s (u := u) (by linarith only [ht0, hu.1]) (by linarith only [hu.2, hs1])).2
          linarith only [h1]
  -- Useful identities: `c^{1/6} * s^{1/2} = x^{1/2}` and `c * s^3 = x^3`
  have hcs3 : c * s ^ 3 = x ^ 3 := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hc0.le]
    norm_num
  have hc16s12 : c ^ (1 / 6 : ℝ) * s ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
    dsimp only [x]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le hs0.le, ← Real.rpow_mul hc0.le]
    norm_num
  -- Integrability and value of `∫ t in (0 : ℝ)..b, t ^ (-(1/2 : ℝ)) = 2 * b ^ (1/2 : ℝ)`
  have hint_mhalf : ∀ {b : ℝ}, 0 < b →
      IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 b ∧
      ∫ t in (0 : ℝ)..b, t ^ (-(1 / 2 : ℝ)) = 2 * b ^ (1 / 2 : ℝ) := fun {b} hb => by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine ⟨hi, ?_⟩
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))), Real.zero_rpow (by norm_num), sub_zero]
    norm_num; ring
  -- Pointwise nonnegativity of `f` on `(0, s]`
  have hf_nn : ∀ {t : ℝ}, 0 < t → t ≤ s → 0 ≤ f t := fun {t} ht0 hts => by
    dsimp only [f]
    have hK := mellinK0_real_ratio (c := c) (L1 := L1) hc1 ht0.le hts hs1
    have hA := hA_bds ht0 (hts.trans hs1)
    have hApos : 0 ≤ (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re :=
      le_trans (by positivity) hA.2.1
    exact mul_nonneg (div_nonneg hK.2.1.le hK.2.2.2.1.le) hApos
  -- Prove both cases (`x ≤ 2` and `2 ≤ x`), which immediately gives `0 < P.re` as well!
  have hsmall : x ≤ 2 → c_sm * x ^ (1 / 2 : ℝ) ≤ c ^ (1 / 6 : ℝ) * P.re ∧
      c ^ (1 / 6 : ℝ) * P.re ≤ C_sm * x ^ (1 / 2 : ℝ) := fun hx2 => by
    have hphi_ub : ∀ {t : ℝ}, 0 < t → t ≤ s →
        c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re) ≤ (8 / 3 : ℝ) * C_g + 8 :=
      fun {t} ht0 hts => by
        have hinc := (hphi_inc ht0 hts).2
        have h1 : c * ((C_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t)) ≤ (C_g / 3) * x ^ 3 + 4 * x := by
          have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
          have hL_term : c * (L1 * (s - t)) ≤ 4 * x := by
            have hc13 : c * c ^ (-(2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one c]
              rw [← Real.rpow_add hc0]; congr 1; norm_num
            calc c * (L1 * (s - t)) ≤ c * (4 * c ^ (-(2 / 3 : ℝ)) * s) := by
                    have : L1 * (s - t) ≤ 4 * c ^ (-(2 / 3 : ℝ)) * s :=
                      mul_le_mul hL1_hi (by linarith only [ht0]) (by linarith only [hts]) (by positivity)
                    exact mul_le_mul_of_nonneg_left this hc0.le
              _ = 4 * (c * c ^ (-(2 / 3 : ℝ))) * s := by ring
              _ = 4 * x := by rw [hc13]; dsimp only [x]; ring
          have hg_term : c * ((C_g / 3) * (s ^ 3 - t ^ 3)) ≤ (C_g / 3) * x ^ 3 := by
            rw [← hcs3]
            have h0 : 0 ≤ c * (C_g / 3) * t ^ 3 := by positivity
            linarith only [h0]
          linarith only [hL_term, hg_term]
        have hx3 : x ^ 3 ≤ 8 := by
          calc x ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hx_pos.le hx2 3
            _ = 8 := by norm_num
        have hinc_c := mul_le_mul_of_nonneg_left hinc hc0.le
        have h3g := mul_le_mul_of_nonneg_left hx3 (by linarith only [hCg_pos] : 0 ≤ C_g / 3)
        linarith only [hinc_c, h1, h3g, hx2]
    have hphi_nn : ∀ {t : ℝ}, 0 < t → t ≤ s →
        0 ≤ c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re) := fun {t} ht0 hts => by
      have hinc := (hphi_inc ht0 hts).1
      have hst3 : 0 ≤ s ^ 3 - t ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ ht0.le hts 3)
      have h1 : 0 ≤ (c_g / 3) * (s ^ 3 - t ^ 3) + L1 * (s - t) :=
        add_nonneg (mul_nonneg (by positivity) hst3) (mul_nonneg hL1_pos.le (by linarith only [hts]))
      exact mul_nonneg hc0.le (h1.trans hinc)
    have h_lo_pt : ∀ t ∈ Ioc (0 : ℝ) s,
        ((1 / 4 : ℝ) * Real.exp (-((8 / 3 : ℝ) * C_g + 8)) * c_A) * t ^ (-(1 / 2 : ℝ)) ≤ f t := fun t ht => by
      have ht0 : 0 < t := ht.1
      have hK := mellinK0_real_ratio (c := c) (L1 := L1) hc1 ht0.le ht.2 hs1
      have hA := hA_bds ht0 (ht.2.trans hs1)
      have hexp := Real.exp_le_exp.mpr (neg_le_neg (hphi_ub ht0 ht.2))
      dsimp only [f]
      calc ((1 / 4 : ℝ) * Real.exp (-((8 / 3 : ℝ) * C_g + 8)) * c_A) * t ^ (-(1 / 2 : ℝ))
          = ((1 / 4 : ℝ) * Real.exp (-((8 / 3 : ℝ) * C_g + 8))) * (c_A * t ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ ((mellinK0 c (t : ℂ) (fctXi1 L1)).re / (mellinK0 c (s : ℂ) (fctXi1 L1)).re) *
              (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re :=
            mul_le_mul ((mul_le_mul_of_nonneg_left hexp (by norm_num)).trans hK.2.2.2.2.1)
              hA.2.1 (by positivity) (div_nonneg hK.2.1.le hK.2.2.2.1.le)
    have h_hi_pt : ∀ t ∈ Ioc (0 : ℝ) s, f t ≤ (2 * C_A) * t ^ (-(1 / 2 : ℝ)) := fun t ht => by
      have ht0 : 0 < t := ht.1
      have hK := mellinK0_real_ratio (c := c) (L1 := L1) hc1 ht0.le ht.2 hs1
      have hA := hA_bds ht0 (ht.2.trans hs1)
      have hexp : Real.exp (-(c * ((mellinPhi (s : ℂ) (fctXi1 L1)).re - (mellinPhi (t : ℂ) (fctXi1 L1)).re))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hphi_nn ht0 ht.2])
      have hA_nn : 0 ≤ (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re := le_trans (by positivity) hA.2.1
      dsimp only [f]
      calc ((mellinK0 c (t : ℂ) (fctXi1 L1)).re / (mellinK0 c (s : ℂ) (fctXi1 L1)).re) *
            (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re
          ≤ (2 * 1) * (C_A * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (hK.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
              hA.2.2 hA_nn (by norm_num)
        _ = (2 * C_A) * t ^ (-(1 / 2 : ℝ)) := by ring
    obtain ⟨hm_int, hm_val⟩ := hint_mhalf hs0
    refine ⟨?_, ?_⟩
    · have hmono : ∫ t in (0 : ℝ)..s, ((1 / 4 : ℝ) * Real.exp (-((8 / 3 : ℝ) * C_g + 8)) * c_A) * t ^ (-(1 / 2 : ℝ)) ≤
          ∫ t in (0 : ℝ)..s, f t := by
        rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
        exact setIntegral_mono_on (hm_int.const_mul _).1 hf_int.1 measurableSet_Ioc h_lo_pt
      rw [intervalIntegral.integral_const_mul, hm_val, ← hP_re_eq] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hc0 (1 / 6 : ℝ)).le
      calc c_sm * x ^ (1 / 2 : ℝ)
          = c ^ (1 / 6 : ℝ) * (((1 / 4 : ℝ) * Real.exp (-((8 / 3 : ℝ) * C_g + 8)) * c_A) * (2 * s ^ (1 / 2 : ℝ))) := by
              dsimp only [c_sm]; rw [← hc16s12]; ring
        _ ≤ c ^ (1 / 6 : ℝ) * P.re := hmul
    · have hmono : ∫ t in (0 : ℝ)..s, f t ≤ ∫ t in (0 : ℝ)..s, (2 * C_A) * t ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_of_le hs0.le]
        exact setIntegral_mono_on hf_int.1 (hm_int.const_mul _).1 measurableSet_Ioc h_hi_pt
      rw [intervalIntegral.integral_const_mul, hm_val, ← hP_re_eq] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hc0 (1 / 6 : ℝ)).le
      calc c ^ (1 / 6 : ℝ) * P.re
          ≤ c ^ (1 / 6 : ℝ) * ((2 * C_A) * (2 * s ^ (1 / 2 : ℝ))) := hmul
        _ = C_sm * x ^ (1 / 2 : ℝ) := by dsimp only [C_sm]; rw [← hc16s12]; ring
  have hlarge : 2 ≤ x → c_lg * x ^ (-(5 / 2 : ℝ)) ≤ c ^ (1 / 6 : ℝ) * P.re ∧
      c ^ (1 / 6 : ℝ) * P.re ≤ C_lg * x ^ (-(5 / 2 : ℝ)) := fun hx2 =>
    fctPsiCE_real_large_aux hcg_pos hCg_pos (by positivity) (by positivity) hc1 hs0 hL1_pos hL1_hi hx2
      hP_re_eq hf_int hf_nn
      (fun {t} ht0 hts => by
        have hK := mellinK0_real_ratio (c := c) (L1 := L1) hc1 ht0.le hts hs1
        have hA := hA_bds ht0 (hts.trans hs1)
        have hexp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hphi_inc ht0 hts).2 hc0.le))
        dsimp only [f]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left hexp (by norm_num)).trans hK.2.2.2.2.1)
          hA.2.1 (by positivity) (div_nonneg hK.2.1.le hK.2.2.2.1.le))
      (fun {t} ht0 hts => by
        have hK := mellinK0_real_ratio (c := c) (L1 := L1) hc1 ht0.le hts hs1
        have hA := hA_bds ht0 (hts.trans hs1)
        have hexp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hphi_inc ht0 hts).1 hc0.le))
        have hA_nn : 0 ≤ (fctWarpAK .ce K4 (-1) c L1 α (t : ℂ)).re := le_trans (by positivity) hA.2.1
        dsimp only [f]
        exact mul_le_mul (hK.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
          hA.2.2 hA_nn (by positivity))
  have hP_pos : 0 < P.re := by
    have hc16 : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
    rcases le_or_gt x 2 with hx2 | hx2
    · have h1 := (hsmall hx2).1
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h1) hc16.le
    · have h1 := (hlarge hx2.le).1
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h1) hc16.le
  refine ⟨hP_im, hP_pos, fun hx2 => ?_, fun hx2 => ?_⟩
  · obtain ⟨h1, h2⟩ := hsmall hx2
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨h1, h2⟩ := hlarge hx2
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-! ### 3. Complex small-argument segment bound (including `Re w = 0`) -/

/-- **Small-argument segment bound for `Ψ_c^{CE}`**:
with a strictly absolute constant `C_seg > 0`, for `c ≥ c₀(K₄)` and every `w : ℂ` with
`0 ≤ w.re ≤ 13/32`, `w ≠ 0`, and `‖w‖ ≤ 5 c^{-1/3}` (including the imaginary axis `w.re = 0`),
`c^{1/6} ‖Ψ_c^{CE}(w)‖ ≤ C_seg (c^{1/3} ‖w‖)^{1/2}`. -/
theorem fctPsiCE_segment_small_bound :
    ∃ C_seg : ℝ, 0 < C_seg ∧
      ∀ {K4 : ℝ} (_hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4),
        ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c : ℝ} {w : ℂ}, c₀ ≤ c →
          0 ≤ w.re → w.re ≤ 13 / 32 → w ≠ 0 → ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) →
          let L1 := fctWarpL1K .ce h (-1) c
          let α := fctWarpAlphaK .ce h (-1) c
          c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ C_seg * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_φ, hCφ_pos, hLφ_sq⟩ := norm_L1_mul_phiKill_le_sq
  obtain ⟨C_nc, hCnc_pos, hH_nc⟩ := ctHGk_ce_norm_near_closed
  set C_A : ℝ := (11 / 10 : ℝ) * (2 + C_φ) * C_nc
  set C_seg : ℝ := 2 * (4 * Real.exp 270) * C_A
  refine ⟨C_seg, by positivity, fun {K4} hK4 h => ?_⟩
  obtain ⟨c_L1, _, hL1_bds⟩ := fctWarpL1K_ce_bounds hK4 h
  obtain ⟨_, c_D, _, _, hD_bds⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  refine ⟨max (max c_L1 c_D) (max c_Dc 8000), le_max_of_le_right (le_max_right _ _ |>.trans' (by norm_num)),
    fun {c w} hc hw0 hw1 hwne hwn => ?_⟩
  have hc8000 : 8000 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hcL1' : c_L1 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcD' : c_D ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcDc' : c_Dc ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨_, hL1_hi, hL1_pos, _⟩ := hL1_bds hcL1'
  obtain ⟨hD_cs, _, _⟩ := hD_bds hcD'
  have hD_norm : ∀ ζ ∈ closedStrip, ‖fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ζ‖ ≤ 11 / 10 :=
    fun ζ hζ => (hD_cs ζ hζ).2
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hwn_q : ‖w‖ ≤ 1 / 4 := by
    have h20 : (20 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num) hc8000 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h8 : (8000 : ℝ) ^ (1 / 3 : ℝ) = 20 := by
        rw [show (8000 : ℝ) = 20 ^ 3 by norm_num, ← Real.rpow_natCast 20 3, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    refine hwn.trans ?_
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  -- Uniform ratio bound `‖K₀(r w) / K₀(w)‖ ≤ 4 * exp 270` for `r ∈ [0, 1]`
  have hK_ratio : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖(mellinK0 c w (fctXi1 L1))⁻¹ * mellinK0 c ((r : ℂ) * w) (fctXi1 L1)‖ ≤ 4 * Real.exp 270 := fun r hr => by
    have hrw_n : ‖(r : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left hwn_pos.le hr.2
    have hrw_re : ((r : ℂ) * w).re ≤ 1 / 2 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hr.1, hr.2]
    have h1w_lb : 1 / 2 ≤ ‖1 - w‖ := by
      have : (1 - w).re = 1 - w.re := by simp
      calc (1 / 2 : ℝ) ≤ (1 - w).re := by linarith
        _ ≤ |(1 - w).re| := le_abs_self _
        _ ≤ ‖1 - w‖ := Complex.abs_re_le_norm _
    have h1w_ub : ‖1 - w‖ ≤ 2 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 4 := by rw [norm_one]; linarith
        _ ≤ 2 := by norm_num
    have h1rw_lb : 1 / 2 ≤ ‖1 - (r : ℂ) * w‖ := by
      have : (1 - (r : ℂ) * w).re = 1 - r * w.re := by simp
      calc (1 / 2 : ℝ) ≤ (1 - (r : ℂ) * w).re := by nlinarith [hr.1, hr.2]
        _ ≤ |(1 - (r : ℂ) * w).re| := le_abs_self _
        _ ≤ ‖1 - (r : ℂ) * w‖ := Complex.abs_re_le_norm _
    -- Phase difference bound `c * ‖mellinPhi (r w) - mellinPhi w‖ ≤ 270`
    have hphi_diff : c * ‖mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1)‖ ≤ 270 := by
      have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) (5 * c ^ (-(1 / 3 : ℝ)))) := convex_closedBall _ _
      have hmem1 : w ∈ Metric.closedBall (0 : ℂ) (5 * c ^ (-(1 / 3 : ℝ))) := by simpa using hwn
      have hmem2 : (r : ℂ) * w ∈ Metric.closedBall (0 : ℂ) (5 * c ^ (-(1 / 3 : ℝ))) := by
        simpa using hrw_n.trans hwn
      have hdiff_on : ∀ z ∈ Metric.closedBall (0 : ℂ) (5 * c ^ (-(1 / 3 : ℝ))),
          DifferentiableAt ℂ (fun u => mellinPhi u (fctXi1 L1)) z := fun z hz => by
        rw [mem_closedBall_zero_iff] at hz
        have hzn : ‖z‖ ≤ 1 / 4 := hz.trans (by
          have : 5 * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
            have h20 : (20 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
              have h := Real.rpow_le_rpow (by norm_num) hc8000 (by norm_num : (0 : ℝ) ≤ 1 / 3)
              have h8 : (8000 : ℝ) ^ (1 / 3 : ℝ) = 20 := by
                rw [show (8000 : ℝ) = 20 ^ 3 by norm_num, ← Real.rpow_natCast 20 3, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
          exact this)
        exact (hasDerivAt_mellinPhi_fct L1 (t := z) ((Complex.abs_re_le_norm z).trans_lt (by linarith))).differentiableAt
      have hderiv_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (5 * c ^ (-(1 / 3 : ℝ))),
          ‖deriv (fun u => mellinPhi u (fctXi1 L1)) z‖ ≤ 54 * c ^ (-(2 / 3 : ℝ)) := fun z hz => by
        rw [mem_closedBall_zero_iff] at hz
        have hzn : ‖z‖ ≤ 1 / 4 := hz.trans (by
          have h20 : (20 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
            have h := Real.rpow_le_rpow (by norm_num) hc8000 (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have h8 : (8000 : ℝ) ^ (1 / 3 : ℝ) = 20 := by
              rw [show (8000 : ℝ) = 20 ^ 3 by norm_num, ← Real.rpow_natCast 20 3, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith)
        rw [(hasDerivAt_mellinPhi_fct L1 (t := z) ((Complex.abs_re_le_norm z).trans_lt (by linarith))).deriv]
        have hsg := norm_stripG_le_sq hzn
        have hz2 : ‖z‖ ^ 2 ≤ 25 * c ^ (-(2 / 3 : ℝ)) := by
          have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
          rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc0.le] at h
          have he : -(1 / 3 : ℝ) * (2 : ℕ) = -(2 / 3 : ℝ) := by norm_num
          rw [he] at h; norm_num at h; exact h
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hL1_pos.le]
        linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on hderiv_bd hconv hmem1 hmem2
      have hsub_n : ‖(r : ℂ) * w - w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) := by
        rw [show (r : ℂ) * w - w = (((r - 1 : ℝ) : ℂ) * w) by push_cast; ring, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hr.2]), neg_sub]
        calc (1 - r) * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith [hr.1]) hwn_pos.le
          _ = ‖w‖ := one_mul _
          _ ≤ 5 * c ^ (-(1 / 3 : ℝ)) := hwn
      have hcp : c * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) = 1 := by
        rw [← Real.rpow_add hc0, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hc0.ne']
      calc c * ‖mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1)‖
          ≤ c * (54 * c ^ (-(2 / 3 : ℝ)) * (5 * c ^ (-(1 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hmvt.trans (mul_le_mul_of_nonneg_left hsub_n (by positivity))) hc0.le
        _ = 270 * (c * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)))) := by ring
        _ = 270 := by rw [hcp, mul_one]
    rw [mellinK0_eq_factor', mellinK0_eq_factor']
    have hfac : ((1 - w) ^ (-(1 / 2 : ℂ)) * Complex.exp (binetDiff c w) * Complex.exp ((c : ℂ) * mellinPhi w (fctXi1 L1)))⁻¹ *
        ((1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ)) * Complex.exp (binetDiff c ((r : ℂ) * w)) *
          Complex.exp ((c : ℂ) * mellinPhi ((r : ℂ) * w) (fctXi1 L1))) =
        ((1 - w) ^ (1 / 2 : ℂ) * (1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w) *
        Complex.exp ((c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))) := by
      have h1w_ne : 1 - w ≠ 0 := fun h => by rw [h, norm_zero] at h1w_lb; linarith
      have hinv_cpow : ((1 - w) ^ (-(1 / 2 : ℂ)))⁻¹ = (1 - w) ^ (1 / 2 : ℂ) := by
        rw [Complex.cpow_neg, inv_inv]
      rw [mul_inv, mul_inv, hinv_cpow, ← Complex.exp_neg, ← Complex.exp_neg]
      have he1 : Complex.exp (-binetDiff c w) * Complex.exp (binetDiff c ((r : ℂ) * w)) =
          Complex.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (-((c : ℂ) * mellinPhi w (fctXi1 L1))) *
          Complex.exp ((c : ℂ) * mellinPhi ((r : ℂ) * w) (fctXi1 L1)) =
          Complex.exp ((c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (1 - w) ^ (1 / 2 : ℂ) * (1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-((c : ℂ) * mellinPhi w (fctXi1 L1))) *
        Complex.exp ((c : ℂ) * mellinPhi ((r : ℂ) * w) (fctXi1 L1)) * he1 +
        (1 - w) ^ (1 / 2 : ℂ) * (1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w) * he2
    rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have h1w_ne : 1 - w ≠ 0 := fun h => by rw [h, norm_zero] at h1w_lb; linarith
    have h1rw_ne : 1 - (r : ℂ) * w ≠ 0 := fun h => by rw [h, norm_zero] at h1rw_lb; linarith
    have hn1 : ‖(1 - w) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt 2 := by
      rw [Complex.norm_cpow_of_ne_zero h1w_ne]
      simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
        zero_div, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt h1w_ub
    have hn2 : ‖(1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := by
      rw [Complex.norm_cpow_of_ne_zero h1rw_ne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
        Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]
      rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
      have : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt ‖1 - (r : ℂ) * w‖ := Real.sqrt_le_sqrt h1rw_lb
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at this
      calc (Real.sqrt ‖1 - (r : ℂ) * w‖)⁻¹ ≤ (1 / Real.sqrt 2)⁻¹ := inv_anti₀ (by positivity) this
        _ = Real.sqrt 2 := by simp
    have hn3 : Real.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w).re ≤ 2 := by
      have hre : |(binetDiff c ((r : ℂ) * w) - binetDiff c w).re| ≤
          ‖binetDiff c ((r : ℂ) * w)‖ + ‖binetDiff c w‖ :=
        (Complex.abs_re_le_norm _).trans (norm_sub_le (binetDiff c ((r : ℂ) * w)) (binetDiff c w))
      have h1 := norm_binetDiff_le_uniform hc0 hrw_re
      have h2 := norm_binetDiff_le_uniform hc0 (by linarith : w.re ≤ 1 / 2)
      have h4c : 1 / (4 * c) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hle : (binetDiff c ((r : ℂ) * w) - binetDiff c w).re ≤ 1 / 2 := by linarith [(abs_le.mp hre).2]
      refine (Real.exp_le_exp.mpr hle).trans ?_
      have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    have hn4 : Real.exp ((c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))).re ≤ Real.exp 270 := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : |((c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))).re| ≤
          ‖(c : ℂ)‖ * ‖mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1)‖ :=
        (Complex.abs_re_le_norm _).trans (le_of_eq (norm_mul _ _))
      rw [Complex.norm_real, Real.norm_of_nonneg hc0.le] at h1
      exact (le_abs_self _).trans (h1.trans hphi_diff)
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ‖(1 - w) ^ (1 / 2 : ℂ)‖ * ‖(1 - (r : ℂ) * w) ^ (-(1 / 2 : ℂ))‖ *
          Real.exp (binetDiff c ((r : ℂ) * w) - binetDiff c w).re *
          Real.exp ((c : ℂ) * (mellinPhi ((r : ℂ) * w) (fctXi1 L1) - mellinPhi w (fctXi1 L1))).re
        ≤ (Real.sqrt 2 * Real.sqrt 2) * 2 * Real.exp 270 :=
          mul_le_mul (mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)) hn3 (Real.exp_pos _).le (by positivity))
            hn4 (Real.exp_pos _).le (by positivity)
      _ = 4 * Real.exp 270 := by rw [hsqrt2]; ring
  -- Pointwise bound on `‖A_-(r w)‖ ≤ C_A * r^{-1/2} * ‖w‖^{-1/2}` for `r ∈ (0, 1]`
  have hA_pt : ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w)‖ ≤ C_A * ‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := fun r hr => by
    set z : ℂ := (r : ℂ) * w
    have hzn_eq : ‖z‖ = r * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hzn_pos : 0 < ‖z‖ := by rw [hzn_eq]; exact mul_pos hr.1 hwn_pos
    have hzne : z ≠ 0 := norm_pos_iff.mp hzn_pos
    have hzn_q : ‖z‖ ≤ 1 / 4 := by rw [hzn_eq]; nlinarith [hr.2]
    have hz_re0 : 0 ≤ z.re := by simp [z]; exact mul_nonneg hr.1.le hw0
    have hz_re1 : z.re ≤ 1 / 2 := by simp [z]; nlinarith [hr.1, hr.2]
    have hz_im1 : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (by linarith)
    unfold fctWarpAK
    rw [norm_mul, norm_mul]
    have h1 : ‖stripG z + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) z‖ ≤ (2 + C_φ) * ‖z‖ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le]
      have ha := norm_stripG_le_sq hzn_q
      have hb := hLφ_sq hc1 hL1_pos.le hL1_hi hz_re0 (by linarith)
      linarith
    have h2 : ‖fctDcompAtK .ce K4 c α z‖ ≤ 11 / 10 := hD_norm z ⟨hz_re0, by linarith⟩
    have h3 : ‖ctHGk .ce (-1) z‖ ≤ C_nc * ‖z‖ ^ (-(5 / 2 : ℝ)) := hH_nc z hz_re0 hz_re1 hz_im1 hzne
    have hpow : ‖z‖ ^ 2 * ‖z‖ ^ (-(5 / 2 : ℝ)) = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzn_pos]; congr 1; norm_num
    calc ‖stripG z + (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) z‖ * ‖fctDcompAtK .ce K4 c α z‖ * ‖ctHGk .ce (-1) z‖
        ≤ ((2 + C_φ) * ‖z‖ ^ 2) * (11 / 10) * (C_nc * ‖z‖ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
      _ = C_A * (‖z‖ ^ 2 * ‖z‖ ^ (-(5 / 2 : ℝ))) := by dsimp only [C_A]; ring
      _ = C_A * ‖w‖ ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
          rw [hpow, hzn_eq, Real.mul_rpow hr.1.le hwn_pos.le]; ring
  -- Combine inside `fctPsiK`
  have hseg_int : IntervalIntegrable (fun r : ℝ =>
      (mellinK0 c w (fctXi1 L1))⁻¹ * (mellinK0 c ((r : ℂ) * w) (fctXi1 L1) *
        fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w))) volume 0 1 :=
    (fctWarpKAK_segment_integrable .ce hc0 hDc_c.cont hDc_c.bd (KernelBandFacts.cont (-1))
      (kernelBand_hHb .ce (-1)) hw0 (by linarith)).const_mul _
  have hPsi_eq : fctPsiK .ce K4 (-1) c L1 α w =
      w * ∫ r in (0 : ℝ)..1,
        (mellinK0 c w (fctXi1 L1))⁻¹ * (mellinK0 c ((r : ℂ) * w) (fctXi1 L1) *
          fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w)) := by
    unfold fctPsiK
    rw [intervalIntegral.integral_const_mul]; ring
  change c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ C_seg * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ)
  rw [hPsi_eq, norm_mul]
  have hdom_int : IntervalIntegrable (fun r : ℝ => (4 * Real.exp 270 * C_A * ‖w‖ ^ (-(1 / 2 : ℝ))) * r ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hnorm_le : ‖∫ r in (0 : ℝ)..1,
      (mellinK0 c w (fctXi1 L1))⁻¹ * (mellinK0 c ((r : ℂ) * w) (fctXi1 L1) *
        fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w))‖ ≤
      (4 * Real.exp 270 * C_A * ‖w‖ ^ (-(1 / 2 : ℝ))) * 2 := by
    have h1 : ‖∫ r in (0 : ℝ)..1,
        (mellinK0 c w (fctXi1 L1))⁻¹ * (mellinK0 c ((r : ℂ) * w) (fctXi1 L1) *
          fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w))‖ ≤
        ∫ r in (0 : ℝ)..1, (4 * Real.exp 270 * C_A * ‖w‖ ^ (-(1 / 2 : ℝ))) * r ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hseg_int.1.norm hdom_int.1 measurableSet_Ioc fun r hr => ?_)
      rw [← mul_assoc, norm_mul]
      exact (mul_le_mul (hK_ratio r ⟨hr.1.le, hr.2⟩) (hA_pt r hr) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hrhs : ∫ r in (0 : ℝ)..1, (4 * Real.exp 270 * C_A * ‖w‖ ^ (-(1 / 2 : ℝ))) * r ^ (-(1 / 2 : ℝ)) =
        (4 * Real.exp 270 * C_A * ‖w‖ ^ (-(1 / 2 : ℝ))) * 2 := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
      norm_num
    exact h1.trans_eq hrhs
  have hwn_pow : ‖w‖ * ‖w‖ ^ (-(1 / 2 : ℝ)) = ‖w‖ ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ‖w‖]
    rw [← Real.rpow_add hwn_pos]; congr 1; norm_num
  have hc_pow : c ^ (1 / 6 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) = (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le hwn_pos.le, ← Real.rpow_mul hc0.le]; norm_num
  calc c ^ (1 / 6 : ℝ) * (‖w‖ * ‖∫ r in (0 : ℝ)..1,
          (mellinK0 c w (fctXi1 L1))⁻¹ * (mellinK0 c ((r : ℂ) * w) (fctXi1 L1) *
            fctWarpAK .ce K4 (-1) c L1 α ((r : ℂ) * w))‖)
      ≤ c ^ (1 / 6 : ℝ) * (‖w‖ * ((4 * Real.exp 270 * C_A * ‖w‖ ^ (-(1 / 2 : ℝ))) * 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le hwn_pos.le) (by positivity)
    _ = C_seg * (c ^ (1 / 6 : ℝ) * (‖w‖ * ‖w‖ ^ (-(1 / 2 : ℝ)))) := by dsimp only [C_seg]; ring
    _ = C_seg * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) := by rw [hwn_pow, hc_pow]

/-! ### 4. One-IBP ray bound for `Ψ_c^{CE}` in Case (I) and Case (II) -/

/-- Elementary `Ioi 0` integral: `∫₀^∞ (a + s)^{-7/2} ds = (2/5) a^{-5/2}` for `a > 0`. -/
private lemma integral_add_rpow_neg_seven_halves {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (a + s) ^ (-(7 / 2 : ℝ))) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (a + s) ^ (-(7 / 2 : ℝ)) = (2 / 5 : ℝ) * a ^ (-(5 / 2 : ℝ)) := by
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(2 / 5 : ℝ) * (a + x) ^ (-(5 / 2 : ℝ))) ((a + s) ^ (-(7 / 2 : ℝ))) s := by
    intro s hs
    have hpos : 0 < a + s := by linarith [mem_Ici.mp hs]
    have h1 := ((hasDerivAt_id s).const_add a).rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hpos.ne')
    refine (h1.const_mul (-(2 / 5 : ℝ))).congr_deriv ?_
    dsimp only [id]; rw [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by norm_num]; ring
  have hF_cont : ContinuousOn (fun x : ℝ => -(2 / 5 : ℝ) * (a + x) ^ (-(5 / 2 : ℝ))) (Ici 0) :=
    fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
  have hF_lim : Tendsto (fun x : ℝ => -(2 / 5 : ℝ) * (a + x) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => a + x) atTop atTop := tendsto_atTop_add_const_left _ a tendsto_id
    have h2 : Tendsto (fun u : ℝ => u ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    simpa using (h2.comp h1).const_mul (-(2 / 5 : ℝ))
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (a + s) ^ (-(7 / 2 : ℝ)) := fun s hs => by
    have hpos : 0 < a + s := by linarith [mem_Ioi.mp hs]
    positivity
  have hint : IntegrableOn (fun x : ℝ => (a + x) ^ (-(7 / 2 : ℝ))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hF_cont 0 (le_refl 0)) (fun x hx => hF_deriv x (Ioi_subset_Ici_self hx)) hnn hF_lim
  refine ⟨hint, ?_⟩
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto (hF_cont 0 (le_refl 0)) (fun x hx => hF_deriv x (Ioi_subset_Ici_self hx)) hint hF_lim
  simpa [add_zero] using hval

/-- Elementary `Ioi 0` integral: `∫₀^∞ (1 + y + s) e^{-π(y+s)} ds ≤ 2 (1 + y) e^{-π y}` for `y ≥ 0`. -/
private lemma integral_lin_exp_Ioi {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ => (1 + y + s) * Real.exp (-(π * (y + s)))) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (1 + y + s) * Real.exp (-(π * (y + s))) ≤ 2 * (1 + y) * Real.exp (-(π * y)) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hdom : IntegrableOn (fun s : ℝ => (2 * (1 + y) * Real.exp (-(π * y))) * Real.exp (-(π / 2) * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(π / 2) < 0) 0).const_mul _
  have hcont : Continuous (fun s : ℝ => (1 + y + s) * Real.exp (-(π * (y + s)))) :=
    (continuous_const.add continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_id)).neg)
  have hpt : ∀ s ∈ Ioi (0 : ℝ), (1 + y + s) * Real.exp (-(π * (y + s))) ≤
      (2 * (1 + y) * Real.exp (-(π * y))) * Real.exp (-(π / 2) * s) := fun s hs => by
    have hs0 : 0 < s := hs
    have h1 : 1 + y + s ≤ 2 * (1 + y) * Real.exp ((π / 2) * s) := by
      have he := Real.add_one_le_exp ((π / 2) * s)
      have hm := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 2 * (1 + y))
      have hyx : 0 ≤ y * s := mul_nonneg hy hs0.le
      nlinarith
    have h2 : Real.exp (-(π * (y + s))) = Real.exp (-(π * y)) * Real.exp (-(π * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    calc (1 + y + s) * (Real.exp (-(π * y)) * Real.exp (-(π * s)))
        ≤ (2 * (1 + y) * Real.exp ((π / 2) * s)) * (Real.exp (-(π * y)) * Real.exp (-(π * s))) := by gcongr
      _ = (2 * (1 + y) * Real.exp (-(π * y))) * (Real.exp ((π / 2) * s) * Real.exp (-(π * s))) := by ring
      _ = (2 * (1 + y) * Real.exp (-(π * y))) * Real.exp (-(π / 2) * s) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint : IntegrableOn (fun s : ℝ => (1 + y + s) * Real.exp (-(π * (y + s)))) (Ioi 0) :=
    hdom.mono' hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
      rw [Real.norm_of_nonneg (by have : 0 < s := hs; positivity)]
      exact hpt s hs)
  refine ⟨hint, ?_⟩
  have hmono := setIntegral_mono_on hint hdom measurableSet_Ioi hpt
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(π / 2) < 0) 0] at hmono
  simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg] at hmono
  have h1 : 1 / (π / 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  calc ∫ s in Ioi (0 : ℝ), (1 + y + s) * Real.exp (-(π * (y + s)))
      ≤ (2 * (1 + y) * Real.exp (-(π * y))) * (1 / (π / 2)) := hmono
    _ ≤ (2 * (1 + y) * Real.exp (-(π * y))) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (1 + y) * Real.exp (-(π * y)) := mul_one _

/-- Pointwise norm and derivative bounds of `fctRayWK .ce K4 (-1) c L1 α` on a strip point `t = s + i v`. -/
private lemma fctRayWK_pointwise_aux {K4 c L1 α s v c_p C_H C_1m C_dφ : ℝ}
    (hcp_pos : 0 < c_p) (hCH_pos : 0 < C_H) (hCdφ_pos : 0 < C_dφ)
    (hc1 : 1 ≤ c) (hL1_pos : 0 < L1) (hL1_hi : L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)))
    (hs0 : 0 < s) (hs1 : s ≤ 13 / 32) (hv_nn : 0 ≤ v)
    (hDc_c : CompData (fctDcompK .ce K4 (fun _ _ => α) (-1) c))
    (hD_norm : ∀ ζ ∈ closedStrip, ‖fctDcompAtK .ce K4 c α ζ‖ ≤ 11 / 10)
    (hD_deriv1 : ∀ t ∈ strip, ‖deriv (fctDcompAtK .ce K4 c α) t‖ ≤ 1)
    (hH_strip : ∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ 1 / 2 → 0 ≤ ζ.im →
      (ζ.im ≤ 1 → ‖ctHGk .ce (-1) ζ‖ ≤ C_H * ‖ζ‖ ^ (-(5 / 2 : ℝ)) ∧
        ‖deriv (ctHGk .ce (-1)) ζ‖ ≤ C_H * ‖ζ‖ ^ (-(7 / 2 : ℝ))) ∧
      (1 ≤ ζ.im → ‖ctHGk .ce (-1) ζ‖ ≤ C_H * (1 + ζ.im) * Real.exp (-(π * ζ.im)) ∧
        ‖deriv (ctHGk .ce (-1)) ζ‖ ≤ C_H * (1 + ζ.im) * Real.exp (-(π * ζ.im))))
    (h1m_phi : ∀ {δ : ℝ} {z : ℂ}, 0 < δ → 0 ≤ z.re → ‖1 - phiPQ 8 8 δ z‖ ≤ C_1m)
    (hdφ_inv : ∀ {δ : ℝ} {z : ℂ}, 0 < δ → 0 ≤ z.re → z ≠ 0 → ‖deriv (phiKill δ) z‖ ≤ C_dφ / ‖z‖)
    (hP_lo : v ≤ 1 → c_p * ‖(s : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 ≤ ‖fctRayP L1 ((s : ℂ) + (v : ℂ) * Complex.I)‖)
    (hP_hi : 1 ≤ v → Real.log 3 / 12 ≤ ‖fctRayP L1 ((s : ℂ) + (v : ℂ) * Complex.I)‖)
    (hP_ne : fctRayP L1 ((s : ℂ) + (v : ℂ) * Complex.I) ≠ 0)
    (ht_ge_c : c ^ (-(1 / 3 : ℝ)) ≤ ‖(s : ℂ) + (v : ℂ) * Complex.I‖) :
    let t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
    let C_Q : ℝ := 1 + 4 * max C_1m 1 / min c_p (Real.log 3 / 12)
    let C_Q' : ℝ := 4 * C_dφ / min c_p (Real.log 3 / 12) + 4 * max C_1m 1 * 300 / (min c_p (Real.log 3 / 12)) ^ 2
    let C_W0 : ℝ := Real.sqrt 2 * 2 * (11 / 10) * C_Q * C_H
    let C_W1 : ℝ := (Real.sqrt 2 * 2 * (11 / 10)) * ((2 * 5 + 2) * C_Q * C_H + C_Q * C_H + C_Q' * C_H)
    let C_W : ℝ := max C_W0 C_W1
    (v ≤ 1 → ‖fctRayWK .ce K4 (-1) c L1 α t‖ ≤ C_W * ‖t‖ ^ (-(5 / 2 : ℝ)) ∧
      ‖deriv (fctRayWK .ce K4 (-1) c L1 α) t‖ ≤ C_W * ‖t‖ ^ (-(7 / 2 : ℝ))) ∧
    (1 ≤ v → ‖fctRayWK .ce K4 (-1) c L1 α t‖ ≤ C_W * (1 + v) * Real.exp (-(π * v)) ∧
      ‖deriv (fctRayWK .ce K4 (-1) c L1 α) t‖ ≤ C_W * (1 + v) * Real.exp (-(π * v))) := by
  have hc0 : 0 < c := by linarith only [hc1]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set C_Q : ℝ := 1 + 4 * max C_1m 1 / min c_p (Real.log 3 / 12)
  set C_Q' : ℝ := 4 * C_dφ / min c_p (Real.log 3 / 12) + 4 * max C_1m 1 * 300 / (min c_p (Real.log 3 / 12)) ^ 2
  set C_W0 : ℝ := Real.sqrt 2 * 2 * (11 / 10) * C_Q * C_H
  set C_W1 : ℝ := (Real.sqrt 2 * 2 * (11 / 10)) * ((2 * 5 + 2) * C_Q * C_H + C_Q * C_H + C_Q' * C_H)
  set C_W : ℝ := max C_W0 C_W1
  set t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
  have ht_re : t.re = s := by simp [t]
  have ht_im : t.im = v := by simp [t]
  have ht_strip : t ∈ strip := ⟨by linarith only [ht_re, hs0], by linarith only [ht_re, hs1]⟩
  have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le (by positivity) ht_ge_c
  have ht_ne : t ≠ 0 := norm_pos_iff.mp ht_pos
  have h1t_lb : 1 / 2 ≤ ‖1 - t‖ := by
    have : (1 - t).re = 1 - s := by simp [t]
    calc (1 / 2 : ℝ) ≤ (1 - t).re := by linarith only [this, hs1]
      _ ≤ |(1 - t).re| := le_abs_self _
      _ ≤ ‖1 - t‖ := Complex.abs_re_le_norm _
  have h1t_ne : 1 - t ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1t_lb; linarith only [h1t_lb]
  set Q : ℂ → ℂ := fun z => 1 - (L1 : ℂ) * (1 - phiKill (c ^ (-(1 / 12 : ℝ))) z) / fctRayP L1 z
  set F : ℂ → ℂ := fun z => (1 - z) ^ (-(1 / 2 : ℂ)) * Complex.exp (binetDiff c z) * fctDcompAtK .ce K4 c α z
  have hW_eq_nhds : fctRayWK .ce K4 (-1) c L1 α =ᶠ[𝓝 t] fun z => F z * ctHGk .ce (-1) z * Q z := by
    have hopen : IsOpen (strip ∩ fctRayP L1 ⁻¹' {0}ᶜ) := isOpen_stripP L1
    filter_upwards [hopen.mem_nhds ⟨ht_strip, hP_ne⟩] with z hz
    exact fctRayW_eq_factorK .ce hz.1.2 hz.2
  have hn1 : ‖(1 - t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := by
    rw [Complex.norm_cpow_of_ne_zero h1t_ne]
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]
    rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
    have := Real.sqrt_le_sqrt h1t_lb
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at this
    calc (Real.sqrt ‖1 - t‖)⁻¹ ≤ (1 / Real.sqrt 2)⁻¹ := inv_anti₀ (by positivity) this
      _ = Real.sqrt 2 := by simp
  have hn2 : ‖Complex.exp (binetDiff c t)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    have hre := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_binetDiff_le_uniform hc0 (by rw [ht_re]; linarith only [hs1])))
    have h4c : 1 / (4 * c) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hc1])
    refine (Real.exp_le_exp.mpr (hre.trans h4c)).trans ?_
    have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ), hs]
  have hn3 : ‖fctDcompAtK .ce K4 c α t‖ ≤ 11 / 10 := hD_norm t (strip_subset_closedStrip ht_strip)
  have hF_norm : ‖F t‖ ≤ Real.sqrt 2 * 2 * (11 / 10) := by
    dsimp only [F]; rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)) hn3 (norm_nonneg _) (by positivity)
  have hF_deriv : DifferentiableAt ℂ F t ∧ ‖deriv F t‖ ≤ 5 * (Real.sqrt 2 * 2 * (11 / 10)) := by
    have hd1 : HasDerivAt (fun z : ℂ => (1 - z) ^ (-(1 / 2 : ℂ))) ((1 / 2 : ℂ) * (1 - t) ^ (-(3 / 2 : ℂ))) t := by
      have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℂ)
      have h := hsub.cpow_const (c := -(1 / 2 : ℂ)) (Or.inl (by simp [t]; linarith only [hs1]))
      exact h.congr_deriv (by rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num]; ring)
    have hd2 : HasDerivAt (fun z : ℂ => Complex.exp (binetDiff c z)) (Complex.exp (binetDiff c t) * deriv (binetDiff c) t) t := by
      have hb := hasDerivAt_binetDiff hc0 (by rw [ht_re]; linarith only [hs1] : t.re < 1)
      rw [← hb.deriv] at hb; exact hb.cexp
    have hd3 : HasDerivAt (fctDcompAtK .ce K4 c α) (deriv (fctDcompAtK .ce K4 c α) t) t :=
      (hDc_c.hol.differentiableAt (isOpen_strip.mem_nhds ht_strip)).hasDerivAt
    have hdF : HasDerivAt F _ t := (hd1.mul hd2).mul hd3
    refine ⟨hdF.differentiableAt, ?_⟩
    rw [hdF.deriv]
    dsimp only [Pi.mul_apply]
    have hn1' : ‖(1 / 2 : ℂ) * (1 - t) ^ (-(3 / 2 : ℂ))‖ ≤ Real.sqrt 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_cpow_of_ne_zero h1t_ne]
      have hre3 : (-(3 / 2 : ℂ)).re = -(3 / 2 : ℝ) := by norm_num
      have him3 : (-(3 / 2 : ℂ)).im = 0 := by norm_num
      rw [hre3, him3, mul_zero, Real.exp_zero, div_one]
      have h32 : ‖1 - t‖ ^ (-(3 / 2 : ℝ)) = ‖1 - t‖⁻¹ * ‖1 - t‖ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by linarith only [h1t_lb])]; congr 1; norm_num
      rw [h32]
      have hinv : ‖1 - t‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith only [h1t_lb]) (by norm_num)]; linarith only [h1t_lb]
      have hm12 : ‖1 - t‖ ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 := by
        rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
        have := Real.sqrt_le_sqrt h1t_lb
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at this
        calc (Real.sqrt ‖1 - t‖)⁻¹ ≤ (1 / Real.sqrt 2)⁻¹ := inv_anti₀ (by positivity) this
          _ = Real.sqrt 2 := by simp
      calc (1 / 2 : ℝ) * (‖1 - t‖⁻¹ * ‖1 - t‖ ^ (-(1 / 2 : ℝ))) ≤ (1 / 2) * (2 * Real.sqrt 2) := by gcongr
        _ = Real.sqrt 2 := by ring
    have hn2' : ‖deriv (binetDiff c) t‖ ≤ 1 :=
      (norm_deriv_binetDiff_le hc0 (by rw [ht_re]; linarith only [hs1])).trans (div_le_one_of_le₀ (by linarith only [hc1]) (by positivity))
    have hn3' : ‖deriv (fctDcompAtK .ce K4 c α) t‖ ≤ 1 := hD_deriv1 t ht_strip
    have htr_a : ‖(1 / 2 : ℂ) * (1 - t) ^ (-(3 / 2 : ℂ)) * Complex.exp (binetDiff c t)‖ ≤ Real.sqrt 2 * 2 := by
      rw [norm_mul]; exact mul_le_mul hn1' hn2 (norm_nonneg _) (by positivity)
    have htr_b : ‖(1 - t) ^ (-(1 / 2 : ℂ)) * (Complex.exp (binetDiff c t) * deriv (binetDiff c) t)‖ ≤ Real.sqrt 2 * 2 := by
      rw [norm_mul, norm_mul]
      calc _ ≤ Real.sqrt 2 * (2 * 1) := mul_le_mul hn1 (mul_le_mul hn2 hn2' (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)
        _ = Real.sqrt 2 * 2 := by ring
    have htr_c : ‖((1 / 2 : ℂ) * (1 - t) ^ (-(3 / 2 : ℂ)) * Complex.exp (binetDiff c t) +
        (1 - t) ^ (-(1 / 2 : ℂ)) * (Complex.exp (binetDiff c t) * deriv (binetDiff c) t)) * fctDcompAtK .ce K4 c α t‖ ≤
        (Real.sqrt 2 * 2 + Real.sqrt 2 * 2) * (11 / 10) := by
      rw [norm_mul]
      exact mul_le_mul ((norm_add_le _ _).trans (add_le_add htr_a htr_b)) hn3 (norm_nonneg _) (by positivity)
    have htr_d : ‖(1 - t) ^ (-(1 / 2 : ℂ)) * Complex.exp (binetDiff c t) * deriv (fctDcompAtK .ce K4 c α) t‖ ≤ Real.sqrt 2 * 2 := by
      rw [norm_mul, norm_mul]
      calc _ ≤ (Real.sqrt 2 * 2) * 1 := mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)) hn3' (norm_nonneg _) (by positivity)
        _ = Real.sqrt 2 * 2 := by ring
    have htr := (norm_add_le _ _).trans (add_le_add htr_c htr_d)
    have hsqrt0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith only [htr, hsqrt0]
  have hQ_diff : DifferentiableAt ℂ Q t ∧
      deriv Q t = (L1 : ℂ) * (deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t * fctRayP L1 t +
        (1 - phiKill (c ^ (-(1 / 12 : ℝ))) t) * deriv stripG t) / fctRayP L1 t ^ 2 := by
    have hd_phi : HasDerivAt (phiKill (c ^ (-(1 / 12 : ℝ)))) (deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t) t := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff : DifferentiableOn ℂ (phiKill (c ^ (-(1 / 12 : ℝ)))) {z : ℂ | 0 < z.re} :=
        (differentiableOn_phiPQ 8 8 (c ^ (-(1 / 12 : ℝ)))).mono fun z hz => by
          intro h0
          have hre0 := congrArg Complex.re h0
          simp only [Complex.neg_re, Complex.ofReal_re] at hre0
          have hz0 : 0 < z.re := hz
          linarith only [hz0, hre0, Real.rpow_pos_of_pos hc0 (-(1 / 12 : ℝ))]
      exact (hdiff.differentiableAt (hopen.mem_nhds ht_strip.1)).hasDerivAt
    have hd_P : HasDerivAt (fctRayP L1) (deriv stripG t) t := by
      have h := hasDerivAt_stripG ht_strip.1 ht_strip.2
      rw [← h.deriv] at h; exact h.add_const (L1 : ℂ)
    have hd_num : HasDerivAt (fun z => (L1 : ℂ) * (1 - phiKill (c ^ (-(1 / 12 : ℝ))) z))
        ((L1 : ℂ) * (-deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t)) t :=
      (hd_phi.const_sub 1).const_mul (L1 : ℂ)
    have hd_Q : HasDerivAt Q _ t := (hd_num.div hd_P hP_ne).const_sub (1 : ℂ)
    refine ⟨hd_Q.differentiableAt, ?_⟩
    rw [hd_Q.deriv]; field_simp [hP_ne]; ring
  have h1m_bd : ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ ≤ max C_1m 1 :=
    (h1m_phi (by positivity : 0 < c ^ (-(1 / 12 : ℝ))) (by rw [ht_re]; linarith only [hs0])).trans (le_max_left _ _)
  have hdφ_bd : ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ ≤ C_dφ / ‖t‖ :=
    hdφ_inv (by positivity) (by rw [ht_re]; linarith only [hs0]) ht_ne
  have hH_diff : DifferentiableAt ℂ (ctHGk .ce (-1)) t :=
    (ctHGk_ce_differentiableOn (-1)).differentiableAt (isOpen_strip.mem_nhds ht_strip)
  have hdW_eq : deriv (fctRayWK .ce K4 (-1) c L1 α) t =
      deriv F t * ctHGk .ce (-1) t * Q t +
      F t * deriv (ctHGk .ce (-1)) t * Q t +
      F t * ctHGk .ce (-1) t * deriv Q t := by
    have h1 := ((hF_deriv.1.hasDerivAt.mul hH_diff.hasDerivAt).mul hQ_diff.1.hasDerivAt).congr_of_eventuallyEq hW_eq_nhds
    rw [h1.deriv]; dsimp only [Pi.mul_apply]; ring
  have hW_val : fctRayWK .ce K4 (-1) c L1 α t = F t * ctHGk .ce (-1) t * Q t := hW_eq_nhds.self_of_nhds
  have hmin_p_pos : 0 < min c_p (Real.log 3 / 12) := lt_min hcp_pos (by positivity)
  have hc23_le_t2 : c ^ (-(2 / 3 : ℝ)) ≤ ‖t‖ ^ 2 := by
    have hsq : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [← hsq]; exact pow_le_pow_left₀ (by positivity) ht_ge_c 2
  have hH_all := hH_strip t ht_strip.1 (by rw [ht_re]; linarith only [hs1]) (by rw [ht_im]; exact hv_nn)
  have hsg'_all := norm_deriv_stripG_strip ht_strip.1 (by rw [ht_re]; linarith only [hs1]) (by rw [ht_im]; exact hv_nn)
  refine ⟨fun hv1 => ?_, fun hv1 => ?_⟩
  · have hP_t : min c_p (Real.log 3 / 12) * ‖t‖ ^ 2 ≤ ‖fctRayP L1 t‖ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hP_lo hv1)
    have hL_div_P : L1 / ‖fctRayP L1 t‖ ≤ 4 / min c_p (Real.log 3 / 12) := by
      calc L1 / ‖fctRayP L1 t‖ ≤ (4 * ‖t‖ ^ 2) / (min c_p (Real.log 3 / 12) * ‖t‖ ^ 2) :=
            div_le_div₀ (by positivity) (hL1_hi.trans (by linarith only [hc23_le_t2])) (by positivity) hP_t
        _ = 4 / min c_p (Real.log 3 / 12) := by field_simp [ht_pos.ne', hmin_p_pos.ne']
    have hQ_norm : ‖Q t‖ ≤ C_Q := by
      dsimp only [Q]; refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le, mul_div_right_comm]
      have h1 := mul_le_mul hL_div_P h1m_bd (norm_nonneg _) (by positivity)
      have h_eq : 4 / min c_p (Real.log 3 / 12) * max C_1m 1 = 4 * max C_1m 1 / min c_p (Real.log 3 / 12) := by ring
      dsimp only [C_Q]; linarith only [h1, h_eq]
    have hQ'_norm : ‖deriv Q t‖ ≤ C_Q' / ‖t‖ := by
      rw [hQ_diff.2, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le, norm_pow]
      have hP_pos : 0 < ‖fctRayP L1 t‖ := norm_pos_iff.mpr hP_ne
      have hsplit : L1 * ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t * fctRayP L1 t +
            (1 - phiKill (c ^ (-(1 / 12 : ℝ))) t) * deriv stripG t‖ / ‖fctRayP L1 t‖ ^ 2 ≤
          (L1 / ‖fctRayP L1 t‖) * ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ +
          (L1 / ‖fctRayP L1 t‖) * ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ * (‖deriv stripG t‖ / ‖fctRayP L1 t‖) := by
        have htr : ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t * fctRayP L1 t +
            (1 - phiKill (c ^ (-(1 / 12 : ℝ))) t) * deriv stripG t‖ ≤
            ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ * ‖fctRayP L1 t‖ +
            ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ * ‖deriv stripG t‖ :=
          (norm_add_le _ _).trans <| add_le_add (norm_mul _ _).le (norm_mul _ _).le
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr hL1_pos.le) (sq_nonneg ‖fctRayP L1 t‖)
        refine h1.trans_eq ?_; field_simp [hP_pos.ne']
      have hterm1 : (L1 / ‖fctRayP L1 t‖) * ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ ≤
          (4 * C_dφ / min c_p (Real.log 3 / 12)) / ‖t‖ := by
        calc _ ≤ (4 / min c_p (Real.log 3 / 12)) * (C_dφ / ‖t‖) := mul_le_mul hL_div_P hdφ_bd (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsg'_div : ‖deriv stripG t‖ / ‖fctRayP L1 t‖ ≤ (300 / min c_p (Real.log 3 / 12)) / ‖t‖ := by
        have h1 := hsg'_all.1 (by rwa [ht_im])
        calc _ ≤ (300 * ‖t‖) / (min c_p (Real.log 3 / 12) * ‖t‖ ^ 2) := div_le_div₀ (by positivity) h1 (by positivity) hP_t
          _ = _ := by field_simp [ht_pos.ne', hmin_p_pos.ne']
      have hterm2 : (L1 / ‖fctRayP L1 t‖) * ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ * (‖deriv stripG t‖ / ‖fctRayP L1 t‖) ≤
          (4 * max C_1m 1 * 300 / (min c_p (Real.log 3 / 12)) ^ 2) / ‖t‖ := by
        calc _ ≤ (4 / min c_p (Real.log 3 / 12)) * max C_1m 1 * ((300 / min c_p (Real.log 3 / 12)) / ‖t‖) :=
              mul_le_mul (mul_le_mul hL_div_P h1m_bd (norm_nonneg _) (by positivity)) hsg'_div (by positivity) (by positivity)
          _ = _ := by ring
      have h_eq : (4 * C_dφ / min c_p (Real.log 3 / 12)) / ‖t‖ +
          (4 * max C_1m 1 * 300 / (min c_p (Real.log 3 / 12)) ^ 2) / ‖t‖ = C_Q' / ‖t‖ := by dsimp only [C_Q']; ring
      linarith only [hsplit, hterm1, hterm2, h_eq]
    obtain ⟨hH0, hH1⟩ := hH_all.1 (by rwa [ht_im])
    have ht_le2 : ‖t‖ ≤ 2 := by
      have := Complex.norm_le_abs_re_add_abs_im t
      rw [ht_re, ht_im, abs_of_pos hs0, abs_of_nonneg hv_nn] at this; linarith only [this, hs1, hv1]
    have hrpow_step : ‖t‖ ^ (-(5 / 2 : ℝ)) / ‖t‖ = ‖t‖ ^ (-(7 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; norm_num
    have hrpow_2 : ‖t‖ ^ (-(5 / 2 : ℝ)) ≤ 2 * ‖t‖ ^ (-(7 / 2 : ℝ)) := by
      rw [← hrpow_step, mul_div_assoc', le_div_iff₀ ht_pos]
      exact (mul_le_mul_of_nonneg_left ht_le2 (by positivity)).trans_eq (by ring)
    refine ⟨?_, ?_⟩
    · rw [hW_val, norm_mul, norm_mul]
      calc ‖F t‖ * ‖ctHGk .ce (-1) t‖ * ‖Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_H * ‖t‖ ^ (-(5 / 2 : ℝ))) * C_Q :=
            mul_le_mul (mul_le_mul hF_norm hH0 (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by positivity)
        _ = C_W0 * ‖t‖ ^ (-(5 / 2 : ℝ)) := by dsimp only [C_W0]; ring
        _ ≤ C_W * ‖t‖ ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hdW_eq]
      have ha : ‖deriv F t * ctHGk .ce (-1) t * Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (2 * 5 * C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (5 * (Real.sqrt 2 * 2 * (11 / 10))) * (C_H * (2 * ‖t‖ ^ (-(7 / 2 : ℝ)))) * C_Q :=
              mul_le_mul (mul_le_mul hF_deriv.2 (hH0.trans (mul_le_mul_of_nonneg_left hrpow_2 hCH_pos.le))
                (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hb : ‖F t * deriv (ctHGk .ce (-1)) t * Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_H * ‖t‖ ^ (-(7 / 2 : ℝ))) * C_Q :=
              mul_le_mul (mul_le_mul hF_norm hH1 (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hc' : ‖F t * ctHGk .ce (-1) t * deriv Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_H * ‖t‖ ^ (-(5 / 2 : ℝ))) * (C_Q' / ‖t‖) :=
              mul_le_mul (mul_le_mul hF_norm hH0 (norm_nonneg _) (by positivity)) hQ'_norm (norm_nonneg _) (by positivity)
          _ = (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * (‖t‖ ^ (-(5 / 2 : ℝ)) / ‖t‖) := by ring
          _ = _ := by rw [hrpow_step]
      have htr := (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add ha hb) hc'
      have hsum_le : (Real.sqrt 2 * 2 * (11 / 10)) * (2 * 5 * C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) +
          (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) +
          (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) ≤ C_W1 * ‖t‖ ^ (-(7 / 2 : ℝ)) := by
        have h0 : 0 ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (2 * C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) := by positivity
        have heq : (Real.sqrt 2 * 2 * (11 / 10)) * (2 * 5 * C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) +
            (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) +
            (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) +
            (Real.sqrt 2 * 2 * (11 / 10)) * (2 * C_Q * C_H) * ‖t‖ ^ (-(7 / 2 : ℝ)) = C_W1 * ‖t‖ ^ (-(7 / 2 : ℝ)) := by dsimp only [C_W1]; ring
        linarith only [h0, heq]
      exact (htr.trans hsum_le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hP_t : min c_p (Real.log 3 / 12) ≤ ‖fctRayP L1 t‖ := (min_le_right _ _).trans (hP_hi hv1)
    have hL_le4 : L1 ≤ 4 := hL1_hi.trans (by
      have : c ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num); linarith only [this])
    have hL_div_P : L1 / ‖fctRayP L1 t‖ ≤ 4 / min c_p (Real.log 3 / 12) := div_le_div₀ (by norm_num) hL_le4 hmin_p_pos hP_t
    have hQ_norm : ‖Q t‖ ≤ C_Q := by
      dsimp only [Q]; refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le, mul_div_right_comm]
      have h1 := mul_le_mul hL_div_P h1m_bd (norm_nonneg _) (by positivity)
      have h_eq : 4 / min c_p (Real.log 3 / 12) * max C_1m 1 = 4 * max C_1m 1 / min c_p (Real.log 3 / 12) := by ring
      dsimp only [C_Q]; linarith only [h1, h_eq]
    have ht_ge1 : 1 ≤ ‖t‖ := by
      calc (1 : ℝ) ≤ v := hv1
        _ = |t.im| := by rw [ht_im, abs_of_nonneg hv_nn]
        _ ≤ ‖t‖ := Complex.abs_im_le_norm t
    have hQ'_norm : ‖deriv Q t‖ ≤ C_Q' := by
      rw [hQ_diff.2, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL1_pos.le, norm_pow]
      have hP_pos : 0 < ‖fctRayP L1 t‖ := norm_pos_iff.mpr hP_ne
      have hsplit : L1 * ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t * fctRayP L1 t +
            (1 - phiKill (c ^ (-(1 / 12 : ℝ))) t) * deriv stripG t‖ / ‖fctRayP L1 t‖ ^ 2 ≤
          (L1 / ‖fctRayP L1 t‖) * ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ +
          (L1 / ‖fctRayP L1 t‖) * ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ * (‖deriv stripG t‖ / ‖fctRayP L1 t‖) := by
        have htr : ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t * fctRayP L1 t +
            (1 - phiKill (c ^ (-(1 / 12 : ℝ))) t) * deriv stripG t‖ ≤
            ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ * ‖fctRayP L1 t‖ +
            ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ * ‖deriv stripG t‖ :=
          (norm_add_le _ _).trans <| add_le_add (norm_mul _ _).le (norm_mul _ _).le
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr hL1_pos.le) (sq_nonneg ‖fctRayP L1 t‖)
        refine h1.trans_eq ?_; field_simp [hP_pos.ne']
      have hdφ1 : ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ ≤ C_dφ := hdφ_bd.trans (div_le_self hCdφ_pos.le ht_ge1)
      have hsg'1 : ‖deriv stripG t‖ / ‖fctRayP L1 t‖ ≤ 300 / min c_p (Real.log 3 / 12) := by
        have h1 := (hsg'_all.2 (by rwa [ht_im])).trans (by norm_num : (2 : ℝ) ≤ 300)
        exact div_le_div₀ (by norm_num) h1 hmin_p_pos hP_t
      have hterm1 : (L1 / ‖fctRayP L1 t‖) * ‖deriv (phiKill (c ^ (-(1 / 12 : ℝ)))) t‖ ≤ 4 * C_dφ / min c_p (Real.log 3 / 12) := by
        calc _ ≤ (4 / min c_p (Real.log 3 / 12)) * C_dφ := mul_le_mul hL_div_P hdφ1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hterm2 : (L1 / ‖fctRayP L1 t‖) * ‖1 - phiKill (c ^ (-(1 / 12 : ℝ))) t‖ * (‖deriv stripG t‖ / ‖fctRayP L1 t‖) ≤
          4 * max C_1m 1 * 300 / (min c_p (Real.log 3 / 12)) ^ 2 := by
        calc _ ≤ (4 / min c_p (Real.log 3 / 12)) * max C_1m 1 * (300 / min c_p (Real.log 3 / 12)) :=
              mul_le_mul (mul_le_mul hL_div_P h1m_bd (norm_nonneg _) (by positivity)) hsg'1 (by positivity) (by positivity)
          _ = _ := by ring
      dsimp only [C_Q']; linarith only [hsplit, hterm1, hterm2]
    obtain ⟨hH0, hH1⟩ := hH_all.2 (by rwa [ht_im])
    rw [ht_im] at hH0 hH1
    refine ⟨?_, ?_⟩
    · rw [hW_val, norm_mul, norm_mul]
      calc ‖F t‖ * ‖ctHGk .ce (-1) t‖ * ‖Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_H * (1 + v) * Real.exp (-(π * v))) * C_Q :=
            mul_le_mul (mul_le_mul hF_norm hH0 (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by positivity)
        _ = C_W0 * (1 + v) * Real.exp (-(π * v)) := by dsimp only [C_W0]; ring
        _ ≤ C_W * (1 + v) * Real.exp (-(π * v)) := by gcongr; exact le_max_left _ _
    · rw [hdW_eq]
      have ha : ‖deriv F t * ctHGk .ce (-1) t * Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (5 * C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (5 * (Real.sqrt 2 * 2 * (11 / 10))) * (C_H * (1 + v) * Real.exp (-(π * v))) * C_Q :=
              mul_le_mul (mul_le_mul hF_deriv.2 hH0 (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hb : ‖F t * deriv (ctHGk .ce (-1)) t * Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_H * (1 + v) * Real.exp (-(π * v))) * C_Q :=
              mul_le_mul (mul_le_mul hF_norm hH1 (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hc' : ‖F t * ctHGk .ce (-1) t * deriv Q t‖ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * (1 + v) * Real.exp (-(π * v)) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (C_H * (1 + v) * Real.exp (-(π * v))) * C_Q' :=
              mul_le_mul (mul_le_mul hF_norm hH0 (norm_nonneg _) (by positivity)) hQ'_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have htr := (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add ha hb) hc'
      have hsum_le : (Real.sqrt 2 * 2 * (11 / 10)) * (5 * C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) +
          (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) +
          (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * (1 + v) * Real.exp (-(π * v)) ≤
          C_W1 * (1 + v) * Real.exp (-(π * v)) := by
        have h0 : 0 ≤ (Real.sqrt 2 * 2 * (11 / 10)) * (7 * C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) := by positivity
        have heq : (Real.sqrt 2 * 2 * (11 / 10)) * (5 * C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) +
            (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) +
            (Real.sqrt 2 * 2 * (11 / 10)) * (C_Q' * C_H) * (1 + v) * Real.exp (-(π * v)) +
            (Real.sqrt 2 * 2 * (11 / 10)) * (7 * C_Q * C_H) * (1 + v) * Real.exp (-(π * v)) =
            C_W1 * (1 + v) * Real.exp (-(π * v)) := by dsimp only [C_W1]; ring
        linarith only [h0, heq]
      exact (htr.trans hsum_le).trans (by gcongr; exact le_max_right _ _)

/-- Polynomial upper bound `‖fctRayP L1 (s + i v)‖ ≤ 10 (1 + v)` for `0 < s ≤ 13/32`, `1 ≤ v`, `0 ≤ L1 ≤ 1`. -/
private lemma fctRayP_norm_ub_far {s v L1 : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 13 / 32)
    (hv : 1 ≤ v) (hL1_nn : 0 ≤ L1) (hL1_le1 : L1 ≤ 1) :
    ‖fctRayP L1 ((s : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 10 * (1 + v) := by
  set t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
  have ht_ne : t ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [t] at this; linarith only [this, hs0]
  unfold fctRayP stripG
  rw [ite_eq_right ht_ne]
  set z : ℂ := Complex.tan ((π : ℂ) * t / 2) / ((π : ℂ) * t / 2)
  have hz_tan_ub : ‖Complex.tan ((π : ℂ) * t / 2)‖ ≤ 1 := norm_complex_tan_le_one hs0.le (by linarith only [hs1])
  have hz_tan_lb : 1 / 2 ≤ ‖Complex.tan ((π : ℂ) * t / 2)‖ := by
    rw [Complex.tan_eq_sin_div_cos, norm_div]
    have hw' : (π : ℂ) * t / 2 = ((π * s / 2 : ℝ) : ℂ) + ((π * v / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [t]
    have hsh_ge1 : 1 ≤ Real.sinh (π * v / 2) := by
      have h1 := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ π * v / 2)
      nlinarith only [h1, Real.pi_gt_three, hv]
    have hsq : ‖Complex.cos ((π : ℂ) * t / 2)‖ ^ 2 ≤ 4 * ‖Complex.sin ((π : ℂ) * t / 2)‖ ^ 2 := by
      rw [hw', norm_sq_complex_cos, norm_sq_complex_sin]
      have hc1 : Real.cos (π * s / 2) ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq (π * s / 2); nlinarith only [this, sq_nonneg (Real.sin (π * s / 2))]
      nlinarith only [hc1, hsh_ge1, sq_nonneg (Real.sin (π * s / 2)), sq_nonneg (Real.sinh (π * v / 2))]
    have hle : ‖Complex.cos ((π : ℂ) * t / 2)‖ ≤ 2 * ‖Complex.sin ((π : ℂ) * t / 2)‖ :=
      le_of_sq_le_sq (by linarith only [hsq, show (2 * ‖Complex.sin ((π : ℂ) * t / 2)‖) ^ 2 = 4 * ‖Complex.sin ((π : ℂ) * t / 2)‖ ^ 2 by ring]) (by positivity)
    have hcos_pos : 0 < ‖Complex.cos ((π : ℂ) * t / 2)‖ := norm_pos_iff.mpr fun h0 => by
      have hsq0 : ‖Complex.cos ((π : ℂ) * t / 2)‖ ^ 2 = 0 := by simp [h0]
      rw [hw', norm_sq_complex_cos] at hsq0; nlinarith only [hsq0, hsh_ge1, sq_nonneg (Real.cos (π * s / 2))]
    rw [div_le_div_iff₀ (by norm_num) hcos_pos]; linarith only [hle]
  have hw_norm_ub : ‖(π : ℂ) * t / 2‖ ≤ 4 * (1 + v) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have ht_le : ‖t‖ ≤ 1 + v := by
      have := Complex.norm_le_abs_re_add_abs_im t
      rw [show t.re = s by simp [t], show t.im = v by simp [t], abs_of_pos hs0, abs_of_nonneg (by linarith only [hv])] at this
      linarith only [this, hs1]
    nlinarith only [ht_le, Real.pi_lt_four, Real.pi_pos, hv]
  have hw_norm_lb : 1 ≤ ‖(π : ℂ) * t / 2‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hv_le : v ≤ ‖t‖ := by
      calc v = |t.im| := by simp [t, abs_of_nonneg (by linarith only [hv] : 0 ≤ v)]
        _ ≤ ‖t‖ := Complex.abs_im_le_norm t
    nlinarith only [hv_le, Real.pi_gt_three, hv]
  have hz_ub : ‖z‖ ≤ 1 := by
    dsimp only [z]; rw [norm_div]; exact (div_le_one (by linarith only [hw_norm_lb])).mpr (hz_tan_ub.trans hw_norm_lb)
  have hz_lb : 1 / (8 * (1 + v)) ≤ ‖z‖ := by
    dsimp only [z]; rw [norm_div]
    calc 1 / (8 * (1 + v)) = (1 / 2) / (4 * (1 + v)) := by field_simp; ring
      _ ≤ ‖Complex.tan ((π : ℂ) * t / 2)‖ / ‖(π : ℂ) * t / 2‖ :=
          div_le_div₀ (by norm_num) hz_tan_lb (by linarith only [hw_norm_lb]) hw_norm_ub
  have hlog_bd : ‖Complex.log z‖ ≤ 2 + 2 * v + π := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re, Complex.log_im] at h1
    have hre_abs : |Real.log ‖z‖| ≤ 2 + 2 * v := by
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) hz_ub)]
      have hlo : -Real.log (8 * (1 + v)) ≤ Real.log ‖z‖ := by
        have := Real.log_le_log (by positivity) hz_lb
        rwa [one_div, Real.log_inv] at this
      have hlog_lin : Real.log (8 * (1 + v)) ≤ 2 + 2 * v := by
        have hle : 8 * (1 + v) ≤ Real.exp (2 + 2 * v) := by
          have h2 : (7 : ℝ) ≤ Real.exp 2 := by
            have h := Real.exp_one_gt_d9
            have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [h, he]
          have hv_e : 1 + 2 * v ≤ Real.exp (2 * v) := by linarith only [Real.add_one_le_exp (2 * v)]
          rw [Real.exp_add]
          nlinarith only [h2, hv_e, hv]
        exact (Real.log_le_iff_le_exp (by positivity)).mpr hle
      linarith only [hlo, hlog_lin]
    have him_abs : |z.arg| ≤ π := Complex.abs_arg_le_pi z
    linarith only [h1, hre_abs, him_abs]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hL1_nn]
  linarith only [hlog_bd, hL1_le1, Real.pi_lt_four, hv]

/-- Helper bounding `‖U 0‖ + ∫₀^∞ ‖U' u‖ du` along the upward vertical ray in `fctPsiCE_ray_ibp_bound`. -/
private lemma fctPsiCE_ray_U'_bound_aux {K4 c L1 α s y C_W : ℝ}
    (hc0 : 0 < c) (hs0 : 0 < s) (hs1 : s ≤ 13 / 32) (hy0 : 0 ≤ y) (hCW : 0 < C_W)
    (hDc_hol : DifferentiableOn ℂ (fctDcompK .ce K4 (fun _ _ => α) (-1) c) strip)
    (hP_ray : ∀ v : ℝ, y ≤ v →
      fctRayP L1 ((s : ℂ) + (v : ℂ) * Complex.I) ≠ 0)
    (hW_ray : ∀ v : ℝ, y ≤ v →
      let t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
      (v ≤ 1 →
        ‖fctRayWK .ce K4 (-1) c L1 α t‖ ≤ C_W * ‖t‖ ^ (-(5 / 2 : ℝ)) ∧
        ‖deriv (fctRayWK .ce K4 (-1) c L1 α) t‖ ≤ C_W * ‖t‖ ^ (-(7 / 2 : ℝ))) ∧
      (1 ≤ v →
        ‖fctRayWK .ce K4 (-1) c L1 α t‖ ≤ C_W * (1 + v) * Real.exp (-(π * v)) ∧
        ‖deriv (fctRayWK .ce K4 (-1) c L1 α) t‖ ≤ C_W * (1 + v) * Real.exp (-(π * v)))) :
    let w : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
    let U : ℝ → ℂ := fun u => fctRayWK .ce K4 (-1) c L1 α (w + (u : ℂ) * Complex.I)
    let U' : ℝ → ℂ := fun u => deriv (fctRayWK .ce K4 (-1) c L1 α) (w + (u : ℂ) * Complex.I) * Complex.I
    IntegrableOn (fun u : ℝ => ‖U' u‖) (Ioi 0) ∧
      (y ≤ 1 → ‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖ ≤
        (C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) * ‖w‖ ^ (-(5 / 2 : ℝ))) ∧
      (1 ≤ y → ‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖ ≤
        (C_W + 2 * C_W) * (1 + y) * Real.exp (-(π * y))) := by
  intro w U U'
  have hw_re : w.re = s := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 => by have := congrArg Complex.re h0; simp [w] at this; linarith only [this, hs0]
  have hw_u_eq : ∀ u : ℝ, w + (u : ℂ) * Complex.I = (s : ℂ) + ((y + u : ℝ) : ℂ) * Complex.I := fun u => by
    dsimp only [w]; push_cast; ring
  have hU'_cont : ContinuousOn (fun u : ℝ => ‖U' u‖) (Ioi 0) := by
    refine continuous_norm.comp_continuousOn ?_
    have hopen : IsOpen (strip ∩ fctRayP L1 ⁻¹' {0}ᶜ) := isOpen_stripP L1
    have hhol := differentiableOn_fctRayWK .ce (L1 := L1) hc0 hDc_hol (ctHGk_ce_differentiableOn (-1))
    have hd_cont : ContinuousOn (deriv (fctRayWK .ce K4 (-1) c L1 α)) (strip ∩ fctRayP L1 ⁻¹' {0}ᶜ) :=
      (hhol.deriv hopen).continuousOn
    have hline_cont : Continuous (fun u : ℝ => w + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine (hd_cont.comp hline_cont.continuousOn fun u hu => ?_).mul continuousOn_const
    rw [hw_u_eq]
    exact ⟨⟨by simp [hs0], by simp; linarith only [hs1]⟩, hP_ray (y + u) (by linarith only [hy0, mem_Ioi.mp hu])⟩
  have hnorm_ge_add : ∀ u : ℝ, 0 ≤ u → (‖w‖ + u) / Real.sqrt 2 ≤ ‖w + (u : ℂ) * Complex.I‖ := fun u hu => by
    have h1 : ‖w‖ ^ 2 = s ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    have h2 : ‖w + (u : ℂ) * Complex.I‖ ^ 2 = s ^ 2 + (y + u) ^ 2 := by
      rw [hw_u_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hsq : ((‖w‖ + u) / Real.sqrt 2) ^ 2 ≤ ‖w + (u : ℂ) * Complex.I‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), h2]
      nlinarith only [sq_nonneg (‖w‖ - u), mul_nonneg hy0 hu, h1]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hdom_pt : ∀ u ∈ Ioi (0 : ℝ),
      ‖U' u‖ ≤ (if y + u ≤ 1 then (2 ^ (7 / 4 : ℝ) * C_W) * (‖w‖ + u) ^ (-(7 / 2 : ℝ))
        else C_W * ((1 + y + u) * Real.exp (-(π * (y + u))))) := fun u hu => by
    have hu0 : 0 ≤ u := le_of_lt hu
    dsimp only [U']
    rw [norm_mul, Complex.norm_I, mul_one, hw_u_eq]
    have hW := hW_ray (y + u) (by linarith only [hy0, hu0])
    split_ifs with hyu1
    · have h1 := (hW.1 hyu1).2
      have hlb := hnorm_ge_add u hu0
      rw [hw_u_eq] at hlb
      have hpow_le : ‖(s : ℂ) + ((y + u : ℝ) : ℂ) * Complex.I‖ ^ (-(7 / 2 : ℝ)) ≤
          2 ^ (7 / 4 : ℝ) * (‖w‖ + u) ^ (-(7 / 2 : ℝ)) := by
        have hstep := Real.rpow_le_rpow_of_nonpos (by positivity) hlb (by norm_num : (-(7 / 2 : ℝ)) ≤ 0)
        have heq : ((‖w‖ + u) / Real.sqrt 2) ^ (-(7 / 2 : ℝ)) = 2 ^ (7 / 4 : ℝ) * (‖w‖ + u) ^ (-(7 / 2 : ℝ)) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (1 / 2 : ℝ) * -(7 / 2 : ℝ) = -(7 / 4 : ℝ) by norm_num,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
        rwa [heq] at hstep
      calc ‖deriv (fctRayWK .ce K4 (-1) c L1 α) ((s : ℂ) + ((y + u : ℝ) : ℂ) * Complex.I)‖
          ≤ C_W * ‖(s : ℂ) + ((y + u : ℝ) : ℂ) * Complex.I‖ ^ (-(7 / 2 : ℝ)) := h1
        _ ≤ C_W * (2 ^ (7 / 4 : ℝ) * (‖w‖ + u) ^ (-(7 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hpow_le hCW.le
        _ = (2 ^ (7 / 4 : ℝ) * C_W) * (‖w‖ + u) ^ (-(7 / 2 : ℝ)) := by ring
    · push Not at hyu1
      have h1 := (hW.2 hyu1.le).2
      linarith only [h1, show C_W * (1 + (y + u)) * Real.exp (-(π * (y + u))) =
        C_W * ((1 + y + u) * Real.exp (-(π * (y + u)))) by ring]
  obtain ⟨h72_int, h72_val⟩ := integral_add_rpow_neg_seven_halves hw_pos
  obtain ⟨hexp_int, hexp_val⟩ := integral_lin_exp_Ioi hy0
  have hsum_dom_int : IntegrableOn (fun u : ℝ =>
      (2 ^ (7 / 4 : ℝ) * C_W) * (‖w‖ + u) ^ (-(7 / 2 : ℝ)) +
      C_W * ((1 + y + u) * Real.exp (-(π * (y + u))))) (Ioi 0) :=
    (h72_int.const_mul _).add (hexp_int.const_mul _)
  have hU'_int : IntegrableOn (fun u : ℝ => ‖U' u‖) (Ioi 0) := by
    refine hsum_dom_int.mono' (hU'_cont.aestronglyMeasurable measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hdom_pt u hu
    have hu0 : 0 < u := hu
    have hA_nn : 0 ≤ (2 ^ (7 / 4 : ℝ) * C_W) * (‖w‖ + u) ^ (-(7 / 2 : ℝ)) := by positivity
    have hB_nn : 0 ≤ C_W * ((1 + y + u) * Real.exp (-(π * (y + u)))) := by positivity
    split_ifs at h1 <;> linarith only [h1, hA_nn, hB_nn]
  refine ⟨hU'_int, fun hy1 => ?_, fun hy1 => ?_⟩
  · have hU0 : ‖U 0‖ ≤ C_W * ‖w‖ ^ (-(5 / 2 : ℝ)) := by
      dsimp only [U]; rw [Complex.ofReal_zero, zero_mul, add_zero]
      have h1 := ((hW_ray y le_rfl).1 hy1).1
      simpa [w] using h1
    have hmono := setIntegral_mono_on hU'_int hsum_dom_int measurableSet_Ioi fun u hu => by
      have h1 := hdom_pt u hu
      have hu0 : 0 < u := hu
      have hA_nn : 0 ≤ (2 ^ (7 / 4 : ℝ) * C_W) * (‖w‖ + u) ^ (-(7 / 2 : ℝ)) := by positivity
      have hB_nn : 0 ≤ C_W * ((1 + y + u) * Real.exp (-(π * (y + u)))) := by positivity
      split_ifs at h1 <;> linarith only [h1, hA_nn, hB_nn]
    rw [integral_add (h72_int.const_mul _) (hexp_int.const_mul _),
      integral_const_mul, integral_const_mul, h72_val] at hmono
    have hw_le2 : ‖w‖ ≤ 2 := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [hw_re, hw_im, abs_of_pos hs0, abs_of_nonneg hy0] at this; linarith only [this, hs1, hy1]
    have h1_le_w : 1 ≤ 2 ^ (5 / 2 : ℝ) * ‖w‖ ^ (-(5 / 2 : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos hw_pos hw_le2 (by norm_num : (-(5 / 2 : ℝ)) ≤ 0)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
      have h2 := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (5 / 2 : ℝ)).le
      rwa [mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'] at h2
    have hexp_le : (1 + y) * Real.exp (-(π * y)) ≤ 2 := by
      have h1 : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg Real.pi_pos.le hy0; linarith only [this])
      have h2 : 0 ≤ Real.exp (-(π * y)) := (Real.exp_pos _).le
      nlinarith only [hy0, hy1, h1, h2]
    have htail_le : C_W * ∫ u in Ioi (0 : ℝ), (1 + y + u) * Real.exp (-(π * (y + u))) ≤
        (2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) * ‖w‖ ^ (-(5 / 2 : ℝ)) := by
      calc C_W * ∫ u in Ioi (0 : ℝ), (1 + y + u) * Real.exp (-(π * (y + u)))
          ≤ C_W * (2 * (1 + y) * Real.exp (-(π * y))) := mul_le_mul_of_nonneg_left hexp_val hCW.le
        _ = (2 * C_W) * ((1 + y) * Real.exp (-(π * y))) := by ring
        _ ≤ (2 * C_W) * 2 := mul_le_mul_of_nonneg_left hexp_le (by linarith only [hCW])
        _ = (4 * C_W) * 1 := by ring
        _ ≤ (4 * C_W) * (2 ^ (5 / 2 : ℝ) * ‖w‖ ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1_le_w (by linarith only [hCW])
        _ = (2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) * ‖w‖ ^ (-(5 / 2 : ℝ)) := by ring
    have heq : C_W * ‖w‖ ^ (-(5 / 2 : ℝ)) +
        2 ^ (7 / 4 : ℝ) * C_W * (2 / 5 * ‖w‖ ^ (-(5 / 2 : ℝ))) +
        2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W * ‖w‖ ^ (-(5 / 2 : ℝ)) =
        (C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) * ‖w‖ ^ (-(5 / 2 : ℝ)) := by ring
    linarith only [hU0, hmono, htail_le, heq]
  · have hU0 : ‖U 0‖ ≤ C_W * (1 + y) * Real.exp (-(π * y)) := by
      dsimp only [U]; rw [Complex.ofReal_zero, zero_mul, add_zero]
      have h1 := ((hW_ray y le_rfl).2 hy1).1
      simpa [w] using h1
    have hmono := setIntegral_mono_on hU'_int (hexp_int.const_mul C_W) measurableSet_Ioi fun u hu => by
      have h1 := hdom_pt u hu
      have hnot : ¬ (y + u ≤ 1) := by linarith only [hy1, mem_Ioi.mp hu]
      rw [ite_eq_right hnot] at h1
      exact h1
    rw [integral_const_mul] at hmono
    have h2 : C_W * ∫ u in Ioi (0 : ℝ), (1 + y + u) * Real.exp (-(π * (y + u))) ≤
        2 * C_W * (1 + y) * Real.exp (-(π * y)) := by
      calc C_W * ∫ u in Ioi (0 : ℝ), (1 + y + u) * Real.exp (-(π * (y + u)))
          ≤ C_W * (2 * (1 + y) * Real.exp (-(π * y))) := mul_le_mul_of_nonneg_left hexp_val hCW.le
        _ = 2 * C_W * (1 + y) * Real.exp (-(π * y)) := by ring
    have heq : C_W * (1 + y) * Real.exp (-(π * y)) + 2 * C_W * (1 + y) * Real.exp (-(π * y)) =
        (C_W + 2 * C_W) * (1 + y) * Real.exp (-(π * y)) := by ring
    linarith only [hU0, hmono, h2, heq]

/-- **One-IBP ray bound for `Ψ_c^{CE}`** in Case (I) (`c^{-1/3} ≤ s ≤ 13/32, 0 ≤ y`) and
Case (II) (`0 < s ≤ 2 c^{-1/3}, 4 c^{-1/3} ≤ y`):
* for `0 ≤ y ≤ 1`: `c^{1/6} ‖Ψ_c^{CE}(s + i y)‖ ≤ C_ray (c^{1/3} ‖s + i y‖)^{-5/2}`;
* for `1 ≤ y`: `c^{1/6} ‖Ψ_c^{CE}(s + i y)‖ ≤ C_ray c^{-5/6} (1 + y)^{3/2} exp(-π y)`. -/
theorem fctPsiCE_ray_ibp_bound :
    ∃ C_ray : ℝ, 0 < C_ray ∧
      ∀ {K4 : ℝ} (_hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4),
        ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c s y : ℝ}, c₀ ≤ c →
          0 < s → s ≤ 13 / 32 → 0 ≤ y →
          (c ^ (-(1 / 3 : ℝ)) ≤ s ∨ (s ≤ 2 * c ^ (-(1 / 3 : ℝ)) ∧ 4 * c ^ (-(1 / 3 : ℝ)) ≤ y)) →
          let L1 := fctWarpL1K .ce h (-1) c
          let α := fctWarpAlphaK .ce h (-1) c
          let w : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
          (y ≤ 1 → c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤
            C_ray * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ))) ∧
          (1 ≤ y → c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤
            C_ray * c ^ (-(5 / 6 : ℝ)) * (1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y))) := by
  obtain ⟨c_p, L_max, hcp_pos, hLmax_pos, hP_lb⟩ := fctRayP_lower_preedge
  obtain ⟨_, C_H, _, hCH_pos, _, hH_strip⟩ := ctHGk_ce_strip_bounds
  obtain ⟨C_1m, hC1m_nn, h1m_phi⟩ := norm_one_sub_phiPQ_le_one_and_tail 8 8 (by omega)
  obtain ⟨C_dφ, hCdφ_pos, hdφ_inv⟩ := norm_deriv_phiKill_le_inv
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Strictly absolute constants for `Q`, `Q'`, `W`, `W'`
  set C_Q : ℝ := 1 + 4 * max C_1m 1 / min c_p (Real.log 3 / 12)
  set C_Q' : ℝ := 4 * C_dφ / min c_p (Real.log 3 / 12) + 4 * max C_1m 1 * 300 / (min c_p (Real.log 3 / 12)) ^ 2
  set C_W0 : ℝ := Real.sqrt 2 * 2 * (11 / 10) * C_Q * C_H
  set C_W1 : ℝ := (Real.sqrt 2 * 2 * (11 / 10)) * ((2 * 5 + 2) * C_Q * C_H + C_Q * C_H + C_Q' * C_H)
  set C_W : ℝ := max C_W0 C_W1
  set C_ray : ℝ := 4 * (C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W + 2 * C_W)
  refine ⟨C_ray, by positivity, fun {K4} hK4 h => ?_⟩
  obtain ⟨c_L1, _, hL1_bds⟩ := fctWarpL1K_ce_bounds hK4 h
  obtain ⟨C_gD, c_D, hCgD_nn, _, hD_bds⟩ := fctDcompK_ce_near_one_and_deriv hK4 h
  set C_D : ℝ := 2 * C_gD
  have hCD_pos : 0 ≤ C_D := by positivity
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  obtain ⟨c_sh, _, hshift_all⟩ := fctRay_shift_of_solveK .ce hK4 h
  set c_Lmax : ℝ := (4 / L_max + 1) ^ (3 / 2 : ℝ)
  set c_Dd : ℝ := (C_D + 1) ^ (4 : ℝ)
  refine ⟨max (max (max c_L1 c_D) (max c_Dc c_sh)) (max (max c_Lmax c_Dd) 64),
    le_max_of_le_right (le_max_right _ _ |>.trans' (by norm_num)),
    fun {c s y} hc hs0 hs1 hy0 hcase => ?_⟩
  have hc64 : 64 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hcL1' : c_L1 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcD' : c_D ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcDc' : c_Dc ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcsh' : c_sh ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  obtain ⟨_, hL1_hi, hL1_pos, _⟩ := hL1_bds hcL1'
  obtain ⟨hD_cs, hD_d, _⟩ := hD_bds hcD'
  have hD_norm : ∀ ζ ∈ closedStrip, ‖fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ζ‖ ≤ 11 / 10 :=
    fun ζ hζ => (hD_cs ζ hζ).2
  have hD_deriv : ∀ {ζ : ℂ}, ζ ∈ strip → ‖deriv (fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c)) ζ‖ ≤ C_D * c ^ (-(1 / 4 : ℝ)) :=
    fun {ζ} hζ => (hD_d ζ hζ).2
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  have hL1_max : fctWarpL1K .ce h (-1) c ≤ L_max := by
    have hge : c_Lmax ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
    have hr := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 2 / 3)
    dsimp only [c_Lmax] at hr
    rw [← Real.rpow_mul (by positivity)] at hr; norm_num at hr
    refine hL1_hi.trans ?_
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 4 / L_max * L_max = 4 := by field_simp [hLmax_pos.ne']
    nlinarith
  have hD_deriv1 : ∀ t ∈ strip, ‖deriv (fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c)) t‖ ≤ 1 := fun t ht => by
    have hge : c_Dd ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc)
    have hr := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    dsimp only [c_Dd] at hr
    rw [← Real.rpow_mul (by positivity)] at hr; norm_num at hr
    refine (hD_deriv ht).trans ?_
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  set w : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
  have hw_re : w.re = s := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 => by have := congrArg Complex.re h0; simp [w] at this; linarith
  -- Pointwise bounds on `W(t)` and `W'(t)` along the ray `t = s + i v` (`v ≥ y`)
  have hP_ray : ∀ v : ℝ, y ≤ v →
      let t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
      (v ≤ 1 → c_p * ‖t‖ ^ 2 ≤ ‖fctRayP L1 t‖) ∧
      (1 ≤ v → Real.log 3 / 12 ≤ ‖fctRayP L1 t‖) ∧
      fctRayP L1 t ≠ 0 ∧ c ^ (-(1 / 3 : ℝ)) ≤ ‖t‖ := fun v hv => by
    set t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
    have hcase_v : c ^ (-(1 / 3 : ℝ)) ≤ s ∨ (s ≤ 2 * c ^ (-(1 / 3 : ℝ)) ∧ 4 * c ^ (-(1 / 3 : ℝ)) ≤ v) := by
      rcases hcase with hI | ⟨h1, h2⟩
      · exact Or.inl hI
      · exact Or.inr ⟨h1, h2.trans hv⟩
    have htn_sq : ‖t‖ ^ 2 = s ^ 2 + v ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [t]; ring
    have hP := hP_lb hc1 hL1_pos hL1_max hL1_hi hs0 (by linarith) (by linarith) hcase_v
    have htn_ge : c ^ (-(1 / 3 : ℝ)) ≤ ‖t‖ := by
      rcases hcase_v with hI | ⟨_, h2⟩
      · calc c ^ (-(1 / 3 : ℝ)) ≤ s := hI
          _ = |t.re| := by simp [t, abs_of_pos hs0]
          _ ≤ ‖t‖ := Complex.abs_re_le_norm t
      · calc c ^ (-(1 / 3 : ℝ)) ≤ 4 * c ^ (-(1 / 3 : ℝ)) := by linarith [Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))]
          _ ≤ v := h2
          _ = |t.im| := by simp [t, abs_of_nonneg (by linarith : 0 ≤ v)]
          _ ≤ ‖t‖ := Complex.abs_im_le_norm t
    have h1 : v ≤ 1 → c_p * ‖t‖ ^ 2 ≤ ‖fctRayP L1 t‖ := fun hv1 => by rw [htn_sq]; exact hP.1 hv1
    have h2 : 1 ≤ v → Real.log 3 / 12 ≤ ‖fctRayP L1 t‖ := fun hv1 => by
      have hlog : Real.log 3 ≤ Real.log (2 + v) := Real.log_le_log (by norm_num) (by linarith)
      linarith [hP.2 hv1]
    have hne : fctRayP L1 t ≠ 0 := by
      intro h0
      rcases le_or_gt v 1 with hv1 | hv1
      · have := h1 hv1; rw [h0, norm_zero] at this
        have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le (by positivity) htn_ge
        nlinarith [sq_pos_of_pos ht_pos]
      · have := h2 hv1.le; rw [h0, norm_zero] at this; linarith
    exact ⟨h1, h2, hne, htn_ge⟩
  -- Norm and derivative bounds of `fctRayWK .ce K4 (-1) c L1 α` on the ray
  have hW_ray : ∀ v : ℝ, y ≤ v →
      let t : ℂ := (s : ℂ) + (v : ℂ) * Complex.I
      (v ≤ 1 → ‖fctRayWK .ce K4 (-1) c L1 α t‖ ≤ C_W * ‖t‖ ^ (-(5 / 2 : ℝ)) ∧
        ‖deriv (fctRayWK .ce K4 (-1) c L1 α) t‖ ≤ C_W * ‖t‖ ^ (-(7 / 2 : ℝ))) ∧
      (1 ≤ v → ‖fctRayWK .ce K4 (-1) c L1 α t‖ ≤ C_W * (1 + v) * Real.exp (-(π * v)) ∧
        ‖deriv (fctRayWK .ce K4 (-1) c L1 α) t‖ ≤ C_W * (1 + v) * Real.exp (-(π * v))) := fun v hv => by
    obtain ⟨hP_lo, hP_hi, hP_ne, ht_ge_c⟩ := hP_ray v hv
    exact fctRayWK_pointwise_aux hcp_pos hCH_pos hCdφ_pos hc1 hL1_pos hL1_hi hs0 hs1 (by linarith only [hy0, hv])
      hDc_c hD_norm hD_deriv1 hH_strip (fun {δ z} hδ hz => (h1m_phi hδ hz).1) hdφ_inv hP_lo hP_hi hP_ne ht_ge_c
  -- Apply `fctRay_shift_of_solveK` + one IBP (`ibp_Ioi`) along `u ↦ w + i u`
  have hshift := hshift_all (-1) c (by simp [kindEps]) hcsh' s y hs0 (by linarith) hy0
  -- Define `U(u) = W(w + i u)`, `V(u) = (1/(I * c)) * fctRayE c L1 (w + i u)`
  let U : ℝ → ℂ := fun u => fctRayWK .ce K4 (-1) c L1 α (w + (u : ℂ) * Complex.I)
  let U' : ℝ → ℂ := fun u => deriv (fctRayWK .ce K4 (-1) c L1 α) (w + (u : ℂ) * Complex.I) * Complex.I
  let V : ℝ → ℂ := fun u => (Complex.I * (c : ℂ))⁻¹ * fctRayE c L1 (w + (u : ℂ) * Complex.I)
  let V' : ℝ → ℂ := fun u => fctRayP L1 (w + (u : ℂ) * Complex.I) * fctRayE c L1 (w + (u : ℂ) * Complex.I)
  have hw_u_eq : ∀ u : ℝ, w + (u : ℂ) * Complex.I = (s : ℂ) + ((y + u : ℝ) : ℂ) * Complex.I := fun u => by
    dsimp only [w]; push_cast; ring
  have hU_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt U (U' u) u := fun u hu => by
    have ht_strip : w + (u : ℂ) * Complex.I ∈ strip := by rw [hw_u_eq]; exact ⟨by simp [hs0], by simp; linarith⟩
    have hP_ne := (hP_ray (y + u) (by linarith)).2.2.1
    have hdiff := (differentiableOn_fctRayWK .ce hc0 hDc_c.hol (ctHGk_ce_differentiableOn (-1))).differentiableAt
      ((isOpen_stripP L1).mem_nhds ⟨ht_strip, by rwa [hw_u_eq]⟩)
    exact (hasDerivAt_ray hdiff.hasDerivAt).congr_deriv (mul_comm _ _)
  have hV_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt V (V' u) u := fun u hu => by
    have hre : |(w + (u : ℂ) * Complex.I).re| < 1 := by
      rw [hw_u_eq]; simp [abs_of_pos hs0]; linarith
    have hE := hasDerivAt_ray (hasDerivAt_fctRayE c L1 hre)
    refine (hE.const_mul (Complex.I * (c : ℂ))⁻¹).congr_deriv ?_
    dsimp only [V']
    have hIc : Complex.I * (c : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc0.ne')
    field_simp [hIc, Complex.ofReal_ne_zero.mpr hc0.ne', Complex.I_ne_zero]
  have hE_mon : ∀ u : ℝ, 0 ≤ u → ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖ ≤ ‖fctRayE c L1 w‖ := fun u hu =>
    fctRayE_norm_le hc0 (by rw [hw_re, abs_of_pos hs0]; linarith only [hs1])
      (fun r hr => im_stripG_nonneg (by rw [hw_u_eq]; simp [hs0]) (by rw [hw_u_eq]; simp; linarith only [hs1])
        (by rw [hw_u_eq]; simp; linarith only [hy0, hr])) u hu
  have hUV'_eq : ∀ u : ℝ, 0 ≤ u →
      U u * V' u = fctWarpKAK .ce K4 (-1) c L1 α (w + (u : ℂ) * Complex.I) := fun u hu => by
    dsimp only [U, V', fctRayWK]
    have hP_ne := (hP_ray (y + u) (by linarith only [hu])).2.2.1
    rw [hw_u_eq]
    have hE_ne := fctRayE_ne_zero c L1 ((s : ℂ) + ((y + u : ℝ) : ℂ) * Complex.I)
    field_simp [hP_ne, hE_ne]
  -- Integrability of `‖U' u‖` and quantitative bound on `‖U 0‖ + ∫₀^∞ ‖U' u‖ du`
  have hU'_bound :
      IntegrableOn (fun u : ℝ => ‖U' u‖) (Ioi 0) ∧
      (y ≤ 1 → ‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖ ≤
        (C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) * ‖w‖ ^ (-(5 / 2 : ℝ))) ∧
      (1 ≤ y → ‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖ ≤
        (C_W + 2 * C_W) * (1 + y) * Real.exp (-(π * y))) :=
    fctPsiCE_ray_U'_bound_aux hc0 hs0 hs1 hy0 (by positivity) hDc_c.hol
      (fun v hv => (hP_ray v hv).2.2.1) hW_ray
  -- Apply `ibp_Ioi` to `U, V`
  have hline_cont : Continuous (fun u : ℝ => w + (u : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hU'V_int : IntegrableOn (fun u : ℝ => U' u * V u) (Ioi 0) := by
    have hcont : ContinuousOn (fun u : ℝ => U' u * V u) (Ioi 0) := by
      have h1 : ContinuousOn U' (Ioi 0) := by
        have hopen : IsOpen (strip ∩ fctRayP L1 ⁻¹' {0}ᶜ) := isOpen_stripP L1
        have hhol := differentiableOn_fctRayWK .ce (L1 := L1) hc0 hDc_c.hol (ctHGk_ce_differentiableOn (-1))
        refine ((hhol.deriv hopen).continuousOn.comp hline_cont.continuousOn fun u hu => ?_).mul continuousOn_const
        rw [hw_u_eq]
        exact ⟨⟨by simp [hs0], by simp; linarith only [hs1]⟩, (hP_ray (y + u) (by linarith only [hy0, mem_Ioi.mp hu])).2.2.1⟩
      have h2 : ContinuousOn V (Ioi 0) := by
        refine continuousOn_const.mul ((differentiableOn_fctRayE c L1).continuousOn.comp
          hline_cont.continuousOn fun u _ => ?_)
        rw [hw_u_eq]; exact ⟨by simp [hs0], by simp; linarith only [hs1]⟩
      exact h1.mul h2
    refine (hU'_bound.1.const_mul (c⁻¹ * ‖fctRayE c L1 w‖)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hV_norm : ‖V u‖ = c⁻¹ * ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖ := by
      dsimp only [V]
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    rw [norm_mul, hV_norm]
    have hE := hE_mon u (le_of_lt hu)
    calc ‖U' u‖ * (c⁻¹ * ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖)
        ≤ ‖U' u‖ * (c⁻¹ * ‖fctRayE c L1 w‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) (norm_nonneg _)
      _ = c⁻¹ * ‖fctRayE c L1 w‖ * ‖U' u‖ := by ring
  have hUV'_int : IntegrableOn (fun u : ℝ => U u * V' u) (Ioi 0) := by
    have hcont : ContinuousOn (fun u : ℝ => U u * V' u) (Ioi 0) := by
      have hhol := fctWarpKAK_differentiableOn .ce (L1 := L1) hc0 hDc_c.hol (ctHGk_ce_differentiableOn (-1))
      refine (hhol.continuousOn.comp hline_cont.continuousOn
        fun u _ => by rw [hw_u_eq]; exact ⟨by simp [hs0], by simp; linarith only [hs1]⟩).congr fun u hu => ?_
      exact hUV'_eq u (le_of_lt hu)
    have hL1_le1 : L1 ≤ 1 := hL1_hi.trans (by
      have h23 : c ^ (-(2 / 3 : ℝ)) ≤ 1 / 4 := by
        have h1 : (4 : ℝ) ^ (3 / 2 : ℝ) ≤ c := by
          have : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [this, hc64]
        have hr := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul (by norm_num)] at hr; norm_num at hr
        rw [Real.rpow_neg hc0.le, ← one_div, one_div_le_one_div (by positivity) (by norm_num)]; exact hr
      linarith only [h23])
    have hP_ub_far : ∀ v : ℝ, 1 ≤ v → ‖fctRayP L1 ((s : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 10 * (1 + v) := fun v hv =>
      fctRayP_norm_ub_far hs0 hs1 hv hL1_pos.le hL1_le1
    -- Split `Ioi 0` into `Ioc 0 1` (compact, continuous) and `Ioi 1` (exponentially decaying)
    have hcont_01 : ContinuousOn (fun u : ℝ => U u * V' u) (Icc 0 1) := by
      have hhol := fctWarpKAK_differentiableOn .ce (L1 := L1) hc0 hDc_c.hol (ctHGk_ce_differentiableOn (-1))
      refine (hhol.continuousOn.comp hline_cont.continuousOn
        fun u _ => by rw [hw_u_eq]; exact ⟨by simp [hs0], by simp; linarith only [hs1]⟩).congr fun u hu => ?_
      exact hUV'_eq u hu.1
    have hint_01 : IntegrableOn (fun u : ℝ => U u * V' u) (Ioc 0 1) :=
      (hcont_01.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_1inf : IntegrableOn (fun u : ℝ => U u * V' u) (Ioi 1) := by
      set M1 : ℝ := C_W * 10 * ‖fctRayE c L1 w‖ * 4 * (1 + y) ^ 2
      refine ((integrableOn_exp_mul_Ioi (by linarith only [Real.pi_pos] : -(π / 2) < 0) 1).const_mul M1).mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      have hu1 : 1 < u := hu
      have hyu1 : 1 ≤ y + u := by linarith only [hy0, hu1]
      dsimp only [U, V']
      rw [norm_mul, norm_mul]
      have hW_u := ((hW_ray (y + u) (by linarith only [hy0, hu1])).2 hyu1).1
      rw [← hw_u_eq] at hW_u
      have hP_u := hP_ub_far (y + u) hyu1
      rw [← hw_u_eq] at hP_u
      have hE_u := hE_mon u (by linarith only [hu1])
      have hpoly : (1 + (y + u)) ^ 2 * Real.exp (-(π * (y + u))) ≤ 4 * (1 + y) ^ 2 * Real.exp (-(π / 2 * u)) := by
        have h1 : 1 + y + u ≤ (1 + y) * (1 + u) := by nlinarith only [hy0, hu1]
        have h2 : (1 + u) ^ 2 ≤ 4 * Real.exp ((π / 2) * u) := by
          have he := Real.add_one_le_exp ((π / 4) * u)
          have hsq : (1 + u) ^ 2 ≤ (2 * Real.exp ((π / 4) * u)) ^ 2 := by
            refine pow_le_pow_left₀ (by linarith only [hu1]) ?_ 2
            nlinarith only [Real.pi_gt_three, he, hu1]
          rw [mul_pow, ← Real.exp_nat_mul] at hsq
          push_cast at hsq
          have heq4 : (2 : ℝ) ^ 2 = 4 := by norm_num
          have heqe : (2 : ℝ) * (π / 4 * u) = π / 2 * u := by ring
          rw [heq4, heqe] at hsq; exact hsq
        have h3 : Real.exp (-(π * (y + u))) ≤ Real.exp (-(π * u)) :=
          Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, hy0])
        calc (1 + (y + u)) ^ 2 * Real.exp (-(π * (y + u)))
            ≤ ((1 + y) * (1 + u)) ^ 2 * Real.exp (-(π * u)) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith only [hy0, hu1]) (by linarith only [h1]) 2) h3 (Real.exp_pos _).le (by positivity)
          _ = (1 + y) ^ 2 * ((1 + u) ^ 2 * Real.exp (-(π * u))) := by ring
          _ ≤ (1 + y) ^ 2 * ((4 * Real.exp ((π / 2) * u)) * Real.exp (-(π * u))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (sq_nonneg _)
          _ = 4 * (1 + y) ^ 2 * (Real.exp ((π / 2) * u) * Real.exp (-(π * u))) := by ring
          _ = 4 * (1 + y) ^ 2 * Real.exp (-(π / 2 * u)) := by rw [← Real.exp_add]; congr 2; ring
      calc ‖fctRayWK .ce K4 (-1) c L1 α (w + (u : ℂ) * Complex.I)‖ *
            (‖fctRayP L1 (w + (u : ℂ) * Complex.I)‖ * ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖)
          ≤ (C_W * (1 + (y + u)) * Real.exp (-(π * (y + u)))) * ((10 * (1 + (y + u))) * ‖fctRayE c L1 w‖) :=
            mul_le_mul hW_u (mul_le_mul hP_u hE_u (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = (C_W * 10 * ‖fctRayE c L1 w‖) * ((1 + (y + u)) ^ 2 * Real.exp (-(π * (y + u)))) := by ring
        _ ≤ (C_W * 10 * ‖fctRayE c L1 w‖) * (4 * (1 + y) ^ 2 * Real.exp (-(π / 2 * u))) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = M1 * Real.exp (-(π / 2) * u) := by dsimp only [M1]; rw [show -(π / 2 * u) = -(π / 2) * u by ring]; ring
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    exact hint_01.union hint_1inf
  have hUV_lim : Tendsto (fun u : ℝ => U u * V u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom0 : Tendsto (fun u : ℝ => (C_W * c⁻¹ * ‖fctRayE c L1 w‖ * 2 * (1 + y)) * Real.exp (-(π / 2 * u))) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith only [Real.pi_pos] : -(π / 2) < 0))
      simpa using this.const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hyu1 : 1 ≤ y + u := by linarith only [hy0, hu]
    dsimp only [U, V]
    rw [norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have hW_u := ((hW_ray (y + u) (by linarith only [hy0, hu])).2 hyu1).1
    rw [← hw_u_eq] at hW_u
    have hE_u := hE_mon u (by linarith only [hu])
    have hlin : (1 + (y + u)) * Real.exp (-(π * (y + u))) ≤ 2 * (1 + y) * Real.exp (-(π / 2 * u)) := by
      have h1 : 1 + y + u ≤ 2 * (1 + y) * Real.exp ((π / 2) * u) := by
        have he := Real.add_one_le_exp ((π / 2) * u)
        have h2 := mul_le_mul_of_nonneg_left he (by linarith only [hy0] : 0 ≤ 2 * (1 + y))
        have hpu : u ≤ π / 2 * u := by nlinarith only [Real.pi_gt_three, hu]
        have h1' : 1 + y + u ≤ 2 * (1 + y) * (π / 2 * u + 1) := by nlinarith only [hpu, hy0, hu]
        linarith only [h1', h2]
      have h2 : Real.exp (-(π * (y + u))) ≤ Real.exp (-(π * u)) :=
        Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, hy0])
      calc (1 + (y + u)) * Real.exp (-(π * (y + u)))
          ≤ (2 * (1 + y) * Real.exp ((π / 2) * u)) * Real.exp (-(π * u)) :=
            mul_le_mul (by linarith only [h1]) h2 (Real.exp_pos _).le (by positivity)
        _ = 2 * (1 + y) * Real.exp (-(π / 2 * u)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc ‖fctRayWK .ce K4 (-1) c L1 α (w + (u : ℂ) * Complex.I)‖ *
          (c⁻¹ * ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖)
        ≤ (C_W * (1 + (y + u)) * Real.exp (-(π * (y + u)))) * (c⁻¹ * ‖fctRayE c L1 w‖) :=
          mul_le_mul hW_u (mul_le_mul_of_nonneg_left hE_u (by positivity)) (by positivity) (by positivity)
      _ = C_W * c⁻¹ * ‖fctRayE c L1 w‖ * ((1 + (y + u)) * Real.exp (-(π * (y + u)))) := by ring
      _ ≤ C_W * c⁻¹ * ‖fctRayE c L1 w‖ * (2 * (1 + y) * Real.exp (-(π / 2 * u))) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = C_W * c⁻¹ * ‖fctRayE c L1 w‖ * 2 * (1 + y) * Real.exp (-(π / 2 * u)) := by ring
  -- Combine `hshift` + `ibp_Ioi`
  have hIBP := ibp_Ioi hU_deriv hV_deriv hUV'_int hU'V_int hUV_lim
  have hPsi_IBP : ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤
      c⁻¹ * ‖(1 - w) ^ (1 / 2 : ℂ) * Complex.exp (-binetDiff c w)‖ *
        (‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖) := by
    have hPsi_eq : fctPsiK .ce K4 (-1) c L1 α w =
        (mellinK0 c w (fctXi1 L1))⁻¹ * (-Complex.I * ∫ u in Ioi (0 : ℝ), U u * V' u) := by
      have hint_eq : ∫ u in Ioi (0 : ℝ), fctWarpKAK .ce K4 (-1) c L1 α (w + (u : ℂ) * Complex.I) =
          ∫ u in Ioi (0 : ℝ), U u * V' u :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => (hUV'_eq u (le_of_lt hu)).symm
      unfold fctPsiK
      rw [hshift, hint_eq]
      ring
    rw [hPsi_eq, hIBP, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hKinv_E : ‖(mellinK0 c w (fctXi1 L1))⁻¹‖ * ‖fctRayE c L1 w‖ =
        ‖(1 - w) ^ (1 / 2 : ℂ) * Complex.exp (-binetDiff c w)‖ := by
      rw [mellinK0_eq_factor', ← fctRayE, mul_inv, mul_inv,
        show ((1 - w) ^ (-(1 / 2 : ℂ)))⁻¹ = (1 - w) ^ (1 / 2 : ℂ) by rw [Complex.cpow_neg, inv_inv],
        ← Complex.exp_neg, norm_mul, norm_mul, norm_inv]
      have hE_pos : 0 < ‖fctRayE c L1 w‖ := norm_pos_iff.mpr (fctRayE_ne_zero c L1 w)
      field_simp [hE_pos.ne']
    have hterm_bd : ‖-(U 0 * V 0) - ∫ u in Ioi (0 : ℝ), U' u * V u‖ ≤
        c⁻¹ * ‖fctRayE c L1 w‖ * (‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖) := by
      have h1 : ‖-(U 0 * V 0)‖ = c⁻¹ * ‖fctRayE c L1 w‖ * ‖U 0‖ := by
        dsimp only [V]
        rw [norm_neg, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hc0.le, Complex.ofReal_zero, zero_mul, add_zero]
        ring
      have h2 : ‖∫ u in Ioi (0 : ℝ), U' u * V u‖ ≤ c⁻¹ * ‖fctRayE c L1 w‖ * ∫ u in Ioi (0 : ℝ), ‖U' u‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on hU'V_int.norm (hU'_bound.1.const_mul _) measurableSet_Ioi fun u hu => ?_
        have hV_norm : ‖V u‖ = c⁻¹ * ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖ := by
          dsimp only [V]
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
        rw [norm_mul, hV_norm]
        have hE := hE_mon u (le_of_lt hu)
        calc ‖U' u‖ * (c⁻¹ * ‖fctRayE c L1 (w + (u : ℂ) * Complex.I)‖)
            ≤ ‖U' u‖ * (c⁻¹ * ‖fctRayE c L1 w‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) (norm_nonneg _)
          _ = c⁻¹ * ‖fctRayE c L1 w‖ * ‖U' u‖ := by ring
      have htr := (norm_sub_le _ _).trans (add_le_add h1.le h2)
      linarith only [htr]
    calc ‖(mellinK0 c w (fctXi1 L1))⁻¹‖ * ‖-(U 0 * V 0) - ∫ u in Ioi (0 : ℝ), U' u * V u‖
        ≤ ‖(mellinK0 c w (fctXi1 L1))⁻¹‖ * (c⁻¹ * ‖fctRayE c L1 w‖ * (‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖)) :=
          mul_le_mul_of_nonneg_left hterm_bd (norm_nonneg _)
      _ = c⁻¹ * (‖(mellinK0 c w (fctXi1 L1))⁻¹‖ * ‖fctRayE c L1 w‖) * (‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖) := by ring
      _ = c⁻¹ * ‖(1 - w) ^ (1 / 2 : ℂ) * Complex.exp (-binetDiff c w)‖ * (‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖) := by rw [hKinv_E]
  -- Bound `‖(1 - w)^{1/2} * exp(-binetDiff c w)‖ ≤ 2 * (1 + y)^{1/2}`
  have hexp_b_ub : ‖Complex.exp (-binetDiff c w)‖ ≤ 2 := by
    rw [Complex.norm_exp, Complex.neg_re]
    have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_binetDiff_le_uniform hc0 (by rw [hw_re]; linarith only [hs1])))
    have h4c : 1 / (4 * c) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hc64])
    refine (Real.exp_le_exp.mpr (hre.trans h4c)).trans ?_
    have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ), hs]
  have h1w_ub : ‖1 - w‖ ≤ 1 + y := by
    have := Complex.norm_le_abs_re_add_abs_im (1 - w)
    rw [show (1 - w).re = 1 - s by simp [w], show (1 - w).im = -y by simp [w],
      abs_of_nonneg (by linarith only [hs1]), abs_neg, abs_of_nonneg hy0] at this
    linarith only [this, hs0]
  have h1w_pos : 0 < ‖1 - w‖ := by
    have hre : (1 - w).re = 1 - s := by simp [w]
    have h1 := Complex.abs_re_le_norm (1 - w)
    rw [hre, abs_of_pos (by linarith only [hs1])] at h1; linarith only [h1, hs1]
  have hc_pow : c ^ (1 / 6 : ℝ) * c⁻¹ = c ^ (-(5 / 6 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
  refine ⟨fun hy1 => ?_, fun hy1 => ?_⟩
  · have hpref : ‖(1 - w) ^ (1 / 2 : ℂ) * Complex.exp (-binetDiff c w)‖ ≤ 4 := by
      rw [norm_mul, Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp h1w_pos)]
      simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
        zero_div, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt ‖1 - w‖ ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith only [h1w_ub, hy1])
      exact (mul_le_mul hsq hexp_b_ub (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hpow_w : c ^ (-(5 / 6 : ℝ)) * ‖w‖ ^ (-(5 / 2 : ℝ)) = (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ)) := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le hw_pos.le, ← Real.rpow_mul hc0.le]
      norm_num
    have hU_nn : 0 ≤ ‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖ :=
      add_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    calc c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖
        ≤ c ^ (1 / 6 : ℝ) * (c⁻¹ * 4 * ((C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) * ‖w‖ ^ (-(5 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hPsi_IBP.trans <|
            mul_le_mul (mul_le_mul_of_nonneg_left hpref (by positivity)) (hU'_bound.2.1 hy1) hU_nn (by positivity))
            (by positivity)
      _ = 4 * (C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) *
            (c ^ (1 / 6 : ℝ) * c⁻¹ * ‖w‖ ^ (-(5 / 2 : ℝ))) := by ring
      _ = 4 * (C_W + 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W) *
            (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ)) := by rw [hc_pow, hpow_w]
      _ ≤ C_ray * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ)) := by
          gcongr; dsimp only [C_ray]; linarith only [show 0 ≤ C_W by positivity]
  · have hpref : ‖(1 - w) ^ (1 / 2 : ℂ) * Complex.exp (-binetDiff c w)‖ ≤ 2 * (1 + y) ^ (1 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp h1w_pos)]
      simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
        zero_div, mul_zero, Real.exp_zero, div_one]
      have h1 := Real.rpow_le_rpow (norm_nonneg _) h1w_ub (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc ‖1 - w‖ ^ (1 / 2 : ℝ) * ‖Complex.exp (-binetDiff c w)‖
          ≤ (1 + y) ^ (1 / 2 : ℝ) * 2 := mul_le_mul h1 hexp_b_ub (norm_nonneg _) (by positivity)
        _ = 2 * (1 + y) ^ (1 / 2 : ℝ) := by ring
    have hU_nn : 0 ≤ ‖U 0‖ + ∫ u in Ioi (0 : ℝ), ‖U' u‖ :=
      add_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    have hpow_y : (1 + y) ^ (1 / 2 : ℝ) * (1 + y) = (1 + y) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (1 + y)]
      rw [← Real.rpow_add (by linarith only [hy0])]; congr 1; norm_num
    calc c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖
        ≤ c ^ (1 / 6 : ℝ) * (c⁻¹ * (2 * (1 + y) ^ (1 / 2 : ℝ)) * ((C_W + 2 * C_W) * (1 + y) * Real.exp (-(π * y)))) :=
          mul_le_mul_of_nonneg_left (hPsi_IBP.trans <|
            mul_le_mul (mul_le_mul_of_nonneg_left hpref (by positivity)) (hU'_bound.2.2 hy1) hU_nn (by positivity))
            (by positivity)
      _ = (2 * (C_W + 2 * C_W)) * (c ^ (1 / 6 : ℝ) * c⁻¹) * ((1 + y) ^ (1 / 2 : ℝ) * (1 + y)) * Real.exp (-(π * y)) := by ring
      _ = (2 * (C_W + 2 * C_W)) * c ^ (-(5 / 6 : ℝ)) * (1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y)) := by
          rw [hc_pow, hpow_y]
      _ ≤ C_ray * c ^ (-(5 / 6 : ℝ)) * (1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y)) := by
          have hCW_le : 2 * (C_W + 2 * C_W) ≤ C_ray := by
            dsimp only [C_ray]
            have h0 : 0 ≤ 2 ^ (7 / 4 : ℝ) * (2 / 5 : ℝ) * C_W + 2 * 2 ^ (5 / 2 : ℝ) * 2 * C_W := by positivity
            linarith only [h0, show 0 ≤ C_W by positivity]
          gcongr

/-! ### 5. Assembly of `cePreEdge_T1_rangeB` (`σ ∈ [5/8, 1)`) -/

/-- Helper for the `|τ| ≤ s / 4` Cauchy variation bound in `cePreEdge_T1_rangeB`. -/
private lemma cePreEdge_T1_rangeB_var_aux {K4 c σ c_m C_seg C_ray C_disc Λ₁b Λadd₁b M₁b : ℝ}
    {h : FctWarpSolveStmtK .ce K4}
    (hc0 : 0 < c) (hσ_lo : 5 / 8 ≤ σ) (hσ_hi : σ < 1)
    (hcm_pos : 0 < c_m) (hCseg_pos : 0 < C_seg) (hCray_pos : 0 < C_ray)
    (hCdisc_def : C_disc = (2 * |uctCAi| / c_m) * max (C_seg * Real.sqrt (3 / 2)) (C_ray * 2 ^ (5 / 2 : ℝ)))
    (hM1b_disc : 12 * (2 * C_disc + 2) ≤ M₁b) (hM1b_vert : 6 * (Λ₁b + 1) ≤ M₁b)
    (hΛ1b_pos : 0 ≤ Λ₁b)
    (hT1_adm : StripAdmissFullData (1 / 2 : ℝ) (ceT1 h c))
    (hT1_im : (ceT1 h c (σ : ℂ)).im = 0) (hT1_pos : 0 < (ceT1 h c (σ : ℂ)).re)
    (hMain_pos : 0 < (ceT1Main h c (σ : ℂ)).re)
    (hMain_le_2T1 : (ceT1Main h c (σ : ℂ)).re ≤ 2 * (ceT1 h c (σ : ℂ)).re)
    (hdecomp : ∀ ζ : ℂ, 0 < (1 - ζ).re → (1 - ζ).re < 7 / 16 → ceT1 h c ζ = ceT1Main h c ζ + ceT1Sp h c ζ)
    (hSp_small : ∀ ζ : ℂ, 0 ≤ (1 - ζ).re → (1 - ζ).re ≤ 13 / 32 → ζ ≠ 1 →
      ‖ceT1Sp h c ζ‖ ≤ (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re)
    (hPsi_conj : ∀ w : ℂ, 0 ≤ w.re → w.re < 1 →
      fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (starRingEnd ℂ w) =
        starRingEnd ℂ (fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w))
    (hMain_norm_le : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 →
      ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) *
        ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - ζ)‖))
    (hMain_scale_lb : (c ^ (1 / 3 : ℝ) * (1 - σ) ≤ 2 → c_m * (c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (1 / 2 : ℝ) ≤ (ceT1Main h c (σ : ℂ)).re) ∧
      (2 ≤ c ^ (1 / 3 : ℝ) * (1 - σ) → c_m * (c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(5 / 2 : ℝ)) ≤ (ceT1Main h c (σ : ℂ)).re))
    (hPsi_seg : ∀ {w : ℂ}, 0 ≤ w.re → w.re ≤ 13 / 32 → w ≠ 0 → ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) →
      c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖ ≤
        C_seg * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ))
    (hPsi_ray : ∀ {s' y' : ℝ}, 0 < s' → s' ≤ 13 / 32 → 0 ≤ y' → c ^ (-(1 / 3 : ℝ)) ≤ s' → y' ≤ 1 →
      c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) ((s' : ℂ) + (y' : ℂ) * Complex.I)‖ ≤
        C_ray * (c ^ (1 / 3 : ℝ) * ‖(s' : ℂ) + (y' : ℂ) * Complex.I‖) ^ (-(5 / 2 : ℝ)))
    (hVert : ∀ τ : ℝ, ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      Λ₁b * (ceT1 h c (σ : ℂ)).re +
        if 2 < c ^ (1 / 3 : ℝ) * (1 - σ) then 0
        else if (1 - σ) / 2 < |τ| then Λadd₁b * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0) :
    ∀ τ : ℝ, |τ| ≤ (1 - σ) / 4 →
      ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖ ≤
        4 * M₁b * (|τ| / (1 - σ)) * (ceT1 h c (σ : ℂ)).re := by
  intro τ hτ
  set s : ℝ := 1 - σ
  set x : ℝ := c ^ (1 / 3 : ℝ) * s
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  have hs0 : 0 < s := by linarith only [hσ_hi]
  have hs38 : s ≤ 3 / 8 := by linarith only [hσ_lo]
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hs0
  have hCdisc_nn : 0 ≤ C_disc := by rw [hCdisc_def]; positivity
  set r : ℝ := min (s / 2) (1 / 32)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_ge : s / 12 ≤ r := le_min (by linarith only [hs0]) (by linarith only [hs38])
  rcases le_or_gt |τ| (r / 2) with hτ_sm | hτ_lg
  · have hdisc_bd : ∀ ζ ∈ Metric.closedBall (σ : ℂ) r,
        ‖ceT1 h c ζ‖ ≤ (2 * C_disc + 2) * (ceT1 h c (σ : ℂ)).re := fun ζ hζ => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      have hre_dist := (Complex.abs_re_le_norm (ζ - (σ : ℂ))).trans hζ
      have him_dist := (Complex.abs_im_le_norm (ζ - (σ : ℂ))).trans hζ
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre_dist him_dist
      have h1ζ_re_lo : s / 2 ≤ (1 - ζ).re := by
        have h1 : (1 - ζ).re = 1 - ζ.re := by simp
        dsimp only [s] at *
        linarith only [h1, (abs_le.mp hre_dist).2, min_le_left ((1 - σ) / 2) (1 / 32)]
      have h1ζ_re_hi : (1 - ζ).re ≤ 13 / 32 := by
        have h1 : (1 - ζ).re = 1 - ζ.re := by simp
        linarith only [h1, (abs_le.mp hre_dist).1, min_le_right (s / 2) (1 / 32), hσ_lo]
      have hζ_re_lo : 19 / 32 ≤ ζ.re := by linarith only [(abs_le.mp hre_dist).1, min_le_right (s / 2) (1 / 32), hσ_lo]
      have hζ_ne0 : ζ ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith only [this, hζ_re_lo]
      have hζ_ne1 : ζ ≠ 1 := fun h0 => by
        have hre := congrArg Complex.re h0; simp at hre
        have h1 : (1 - ζ).re = 1 - ζ.re := by simp
        linarith only [hre, h1, h1ζ_re_lo, hs0]
      have hdec := hdecomp ζ (by linarith only [h1ζ_re_lo, hs0]) (by linarith only [h1ζ_re_hi])
      have hsp := hSp_small ζ (by linarith only [h1ζ_re_lo, hs0]) h1ζ_re_hi hζ_ne1
      set w : ℂ := ((1 - ζ).re : ℂ) + ((|ζ.im| : ℝ) : ℂ) * Complex.I
      have hw_re : w.re = (1 - ζ).re := by dsimp only [w]; rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hPsi_eq : ‖fctPsiK .ce K4 (-1) c L1 α (1 - ζ)‖ = ‖fctPsiK .ce K4 (-1) c L1 α w‖ := by
        rcases le_total 0 ζ.im with him | him
        · have heq : 1 - ζ = starRingEnd ℂ w := by apply Complex.ext <;> simp [w, abs_of_nonneg him]
          rw [heq, hPsi_conj w (by rw [hw_re]; linarith only [h1ζ_re_lo, hs0]) (by rw [hw_re]; linarith only [h1ζ_re_hi]), Complex.norm_conj]
        · have heq : 1 - ζ = w := by apply Complex.ext <;> simp [w, abs_of_nonpos him]
          rw [heq]
      have hwn_eq : ‖w‖ = ‖1 - ζ‖ := by
        have h1 : ‖w‖ ^ 2 = (1 - ζ).re ^ 2 + |ζ.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
        have h2 : ‖1 - ζ‖ ^ 2 = (1 - ζ).re ^ 2 + (-(ζ.im)) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hsq : ‖w‖ ^ 2 = ‖1 - ζ‖ ^ 2 := by rw [h1, h2, sq_abs, neg_sq]
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
      have hMain_disc : ‖ceT1Main h c ζ‖ ≤ C_disc * (ceT1Main h c (σ : ℂ)).re := by
        have hM0 := hMain_norm_le ζ (by linarith only [hζ_re_lo]) hζ_ne0
        rw [hPsi_eq] at hM0
        rcases le_or_gt x 2 with hx2 | hx2
        · have hwn_le : ‖w‖ ≤ (3 / 2 : ℝ) * s := by
            rw [hwn_eq]
            have htri : ‖1 - ζ‖ ≤ ‖(1 : ℂ) - (σ : ℂ)‖ + ‖ζ - (σ : ℂ)‖ := by
              have heq : (1 : ℂ) - ζ = ((1 : ℂ) - (σ : ℂ)) - (ζ - (σ : ℂ)) := by ring
              rw [heq]; exact norm_sub_le _ _
            have h1s : ‖(1 : ℂ) - (σ : ℂ)‖ = s := by
              rw [show (1 : ℂ) - (σ : ℂ) = (s : ℂ) by dsimp only [s]; push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg hs0.le]
            linarith only [htri, h1s, hζ, min_le_left (s / 2) (1 / 32)]
          have hwn_5c : ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) := by
            have hs_2c : s ≤ 2 * c ^ (-(1 / 3 : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hx2 (Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))).le
              have heq : c ^ (-(1 / 3 : ℝ)) * x = s := by
                dsimp only [x]; rw [← mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, one_mul]
              linarith only [h1, heq]
            linarith only [hwn_le, hs_2c, Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))]
          have hw_ne : w ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hw_re, Complex.zero_re] at this; linarith only [this, h1ζ_re_lo, hs0]
          have hseg := hPsi_seg (w := w) (by rw [hw_re]; linarith only [h1ζ_re_lo, hs0]) (by rw [hw_re]; exact h1ζ_re_hi) hw_ne hwn_5c
          have hcw : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) ≤ Real.sqrt (3 / 2) * x ^ (1 / 2 : ℝ) := by
            have h1 := Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hwn_le (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [show c ^ (1 / 3 : ℝ) * ((3 / 2 : ℝ) * s) = (3 / 2 : ℝ) * x by dsimp only [x]; ring,
              Real.mul_rpow (by norm_num) hx_pos.le, ← Real.sqrt_eq_rpow (3 / 2)] at h1
            exact h1
          have hxm := hMain_scale_lb.1 hx2
          calc ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (C_seg * (Real.sqrt (3 / 2) * x ^ (1 / 2 : ℝ))) :=
                hM0.trans (mul_le_mul_of_nonneg_left (hseg.trans (mul_le_mul_of_nonneg_left hcw hCseg_pos.le)) (by positivity))
            _ = ((2 * |uctCAi| / c_m) * (C_seg * Real.sqrt (3 / 2))) * (c_m * x ^ (1 / 2 : ℝ)) := by field_simp [hcm_pos.ne']
            _ ≤ C_disc * (ceT1Main h c (σ : ℂ)).re := by
                rw [hCdisc_def]; exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hxm (by positivity) (by positivity)
        · have hw_re_c : c ^ (-(1 / 3 : ℝ)) ≤ (1 - ζ).re := by
            have h1 : 2 * c ^ (-(1 / 3 : ℝ)) ≤ s := by
              have h2 := mul_le_mul_of_nonneg_left hx2.le (Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))).le
              have heq : c ^ (-(1 / 3 : ℝ)) * x = s := by
                dsimp only [x]; rw [← mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, one_mul]
              linarith only [h2, heq]
            linarith only [h1, h1ζ_re_lo]
          have hray : c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ C_ray * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ)) :=
            hPsi_ray (by linarith only [h1ζ_re_lo, hs0]) h1ζ_re_hi (abs_nonneg ζ.im) hw_re_c
              (him_dist.trans ((min_le_right _ _).trans (by norm_num)))
          have hw_ge_s2 : s / 2 ≤ ‖w‖ := by
            calc s / 2 ≤ (1 - ζ).re := h1ζ_re_lo
              _ = |w.re| := by rw [hw_re, abs_of_pos (by linarith only [h1ζ_re_lo, hs0] : 0 < (1 - ζ).re)]
              _ ≤ ‖w‖ := Complex.abs_re_le_norm w
          have hcw_ge : x / 2 ≤ c ^ (1 / 3 : ℝ) * ‖w‖ := by
            have := mul_le_mul_of_nonneg_left hw_ge_s2 (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le
            dsimp only [x]; linarith only [this]
          have hpow : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ)) ≤ 2 ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hcw_ge (by norm_num : (-(5 / 2 : ℝ)) ≤ 0)
            have heq : (x / 2) ^ (-(5 / 2 : ℝ)) = 2 ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
              rw [Real.div_rpow hx_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
            rwa [heq] at h1
          have hxm := hMain_scale_lb.2 hx2.le
          calc ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (C_ray * (2 ^ (5 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)))) :=
                hM0.trans (mul_le_mul_of_nonneg_left (hray.trans (mul_le_mul_of_nonneg_left hpow hCray_pos.le)) (by positivity))
            _ = ((2 * |uctCAi| / c_m) * (C_ray * 2 ^ (5 / 2 : ℝ))) * (c_m * x ^ (-(5 / 2 : ℝ))) := by field_simp [hcm_pos.ne']
            _ ≤ C_disc * (ceT1Main h c (σ : ℂ)).re := by
                rw [hCdisc_def]; exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hxm (by positivity) (by positivity)
      rw [hdec]
      calc ‖ceT1Main h c ζ + ceT1Sp h c ζ‖ ≤ ‖ceT1Main h c ζ‖ + ‖ceT1Sp h c ζ‖ := norm_add_le _ _
        _ ≤ C_disc * (ceT1Main h c (σ : ℂ)).re + (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := add_le_add hMain_disc hsp
        _ ≤ (C_disc + 1) * (ceT1Main h c (σ : ℂ)).re := by linarith only [hMain_pos]
        _ ≤ (C_disc + 1) * (2 * (ceT1 h c (σ : ℂ)).re) := mul_le_mul_of_nonneg_left hMain_le_2T1 (by positivity)
        _ = (2 * C_disc + 2) * (ceT1 h c (σ : ℂ)).re := by ring
    set M_d : ℝ := (2 * C_disc + 2) * (ceT1 h c (σ : ℂ)).re
    have hderiv_ball : ∀ z ∈ Metric.closedBall (σ : ℂ) (r / 2), ‖deriv (ceT1 h c) z‖ ≤ M_d / (r / 2) := fun z hz => by
      have hsub_strip : closure (Metric.ball z (r / 2)) ⊆ strip := fun w hw => by
        rw [closure_ball z (by positivity)] at hw
        have hdist : ‖w - (σ : ℂ)‖ ≤ r := by
          have h1 := Metric.mem_closedBall.mp hw; have h2 := Metric.mem_closedBall.mp hz; rw [dist_eq_norm] at h1 h2
          calc ‖w - (σ : ℂ)‖ = ‖(w - z) + (z - (σ : ℂ))‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z - (σ : ℂ)‖ := norm_add_le _ _
            _ ≤ r / 2 + r / 2 := add_le_add h1 h2
            _ = r := by ring
        have hre := (Complex.abs_re_le_norm _).trans hdist
        simp only [Complex.sub_re, Complex.ofReal_re] at hre
        exact ⟨by linarith only [(abs_le.mp hre).1, min_le_right (s / 2) (1 / 32), hσ_lo],
          by dsimp only [s] at *; linarith only [(abs_le.mp hre).2, min_le_left ((1 - σ) / 2) (1 / 32), hs0]⟩
      have hdiff_cl : DiffContOnCl ℂ (ceT1 h c) (Metric.ball z (r / 2)) :=
        ⟨hT1_adm.hol.mono (subset_closure.trans hsub_strip), hT1_adm.hol.continuousOn.mono hsub_strip⟩
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiff_cl fun w hw => ?_
      have hmem : w ∈ Metric.closedBall (σ : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := Metric.mem_sphere.mp hw; have h2 := Metric.mem_closedBall.mp hz; rw [dist_eq_norm] at h1 h2
        calc ‖w - (σ : ℂ)‖ = ‖(w - z) + (z - (σ : ℂ))‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - (σ : ℂ)‖ := norm_add_le _ _
          _ ≤ r / 2 + r / 2 := by linarith only [h1, h2]
          _ = r := by ring
      exact hdisc_bd w hmem
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := ceT1 h c)
      (s := Metric.closedBall (σ : ℂ) (r / 2)) (C := M_d / (r / 2))
      (x := (σ : ℂ)) (y := (σ : ℂ) + (τ : ℂ) * Complex.I)
      (fun z hz => hT1_adm.hol.differentiableAt (isOpen_strip.mem_nhds (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hre := (Complex.abs_re_le_norm _).trans hz
        simp only [Complex.sub_re, Complex.ofReal_re] at hre
        exact ⟨by linarith only [(abs_le.mp hre).1, min_le_right (s / 2) (1 / 32), hσ_lo],
          by dsimp only [s] at *; linarith only [(abs_le.mp hre).2, min_le_left ((1 - σ) / 2) (1 / 32), hs0]⟩)))
      hderiv_ball (convex_closedBall _ _)
      (Metric.mem_closedBall_self (by positivity))
      (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact hτ_sm)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hmvt
    have hdiv_le : M_d / (r / 2) * |τ| ≤ 4 * M₁b * (|τ| / s) * (ceT1 h c (σ : ℂ)).re := by
      have hinv : 1 / (r / 2) ≤ 24 / s := by rw [div_le_div_iff₀ (by positivity) hs0]; linarith only [hr_ge]
      calc M_d / (r / 2) * |τ| = M_d * (1 / (r / 2)) * |τ| := by ring
        _ ≤ M_d * (24 / s) * |τ| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (abs_nonneg _)
        _ = 4 * (6 * (2 * C_disc + 2)) * (|τ| / s) * (ceT1 h c (σ : ℂ)).re := by dsimp only [M_d]; ring
        _ ≤ 4 * M₁b * (|τ| / s) * (ceT1 h c (σ : ℂ)).re := by
            have h6 : 6 * (2 * C_disc + 2) ≤ M₁b := by linarith only [hM1b_disc, hCdisc_nn]
            gcongr
    exact hmvt.trans hdiv_le
  · have hratio_ge : 1 / 24 ≤ |τ| / s := by rw [div_le_div_iff₀ (by norm_num) hs0]; linarith only [hr_ge, hτ_lg]
    have hv := hVert τ
    have hnot_half : ¬ (s / 2 < |τ|) := by linarith only [hτ, hs0]
    have hv_clean : ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ Λ₁b * (ceT1 h c (σ : ℂ)).re := by
      by_cases hx2 : 2 < x
      · simpa [hx2] using hv
      · simpa [hx2, hnot_half] using hv
    have hT1_norm : ‖ceT1 h c (σ : ℂ)‖ = (ceT1 h c (σ : ℂ)).re := by
      have heq : ceT1 h c (σ : ℂ) = (((ceT1 h c (σ : ℂ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hT1_im]
      conv_lhs => rw [heq]
      rw [Complex.norm_real, Real.norm_of_nonneg hT1_pos.le]
    have hM1b_nn : 0 ≤ M₁b := by linarith only [hM1b_vert, hΛ1b_pos]
    calc ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖
        ≤ ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ + ‖ceT1 h c (σ : ℂ)‖ := norm_sub_le _ _
      _ ≤ (Λ₁b + 1) * (ceT1 h c (σ : ℂ)).re := by linarith only [hv_clean, hT1_norm]
      _ = 4 * (6 * (Λ₁b + 1)) * (1 / 24) * (ceT1 h c (σ : ℂ)).re := by ring
      _ ≤ 4 * M₁b * (|τ| / s) * (ceT1 h c (σ : ℂ)).re := by gcongr

/-- Helper for the vertical-line bound `(A2')` in `cePreEdge_T1_rangeB`. -/
private lemma cePreEdge_T1_rangeB_vert_aux {K4 c σ c_m C_seg C_ray Λ_vert Λ₁b Λadd₁b : ℝ}
    {h : FctWarpSolveStmtK .ce K4}
    (hc1 : 1 ≤ c) (hσ_lo : 5 / 8 ≤ σ) (hσ_hi : σ < 1)
    (hcm_pos : 0 < c_m) (hCseg_pos : 0 < C_seg) (hCray_pos : 0 < C_ray)
    (hΛ_vert_def : Λ_vert = max 1 ((2 * |uctCAi| / c_m) * max (C_seg * Real.sqrt (5 / 4)) (max C_ray (2 * C_ray)) + 1))
    (hΛ1b_def : Λ₁b = max 1 (2 * Λ_vert))
    (hΛadd_def : Λadd₁b = 2 * |uctCAi| * max (C_seg * Real.sqrt 5) (2 * C_ray) + 1)
    (hT1_pos : 0 < (ceT1 h c (σ : ℂ)).re) (hMain_pos : 0 < (ceT1Main h c (σ : ℂ)).re)
    (hMain_le_2T1 : (ceT1Main h c (σ : ℂ)).re ≤ 2 * (ceT1 h c (σ : ℂ)).re)
    (hdecomp : ∀ ζ : ℂ, 0 < (1 - ζ).re → (1 - ζ).re < 7 / 16 → ceT1 h c ζ = ceT1Main h c ζ + ceT1Sp h c ζ)
    (hSp_small : ∀ ζ : ℂ, 0 ≤ (1 - ζ).re → (1 - ζ).re ≤ 13 / 32 → ζ ≠ 1 →
      ‖ceT1Sp h c ζ‖ ≤ (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re)
    (hPsi_conj : ∀ w : ℂ, 0 ≤ w.re → w.re < 1 →
      fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (starRingEnd ℂ w) =
        starRingEnd ℂ (fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w))
    (hMain_norm_le : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 →
      ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) *
        ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - ζ)‖))
    (hMain_scale_lb : (c ^ (1 / 3 : ℝ) * (1 - σ) ≤ 2 → c_m * (c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (1 / 2 : ℝ) ≤ (ceT1Main h c (σ : ℂ)).re) ∧
      (2 ≤ c ^ (1 / 3 : ℝ) * (1 - σ) → c_m * (c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(5 / 2 : ℝ)) ≤ (ceT1Main h c (σ : ℂ)).re))
    (hPsi_seg : ∀ {w : ℂ}, 0 ≤ w.re → w.re ≤ 13 / 32 → w ≠ 0 → ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) →
      c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) w‖ ≤
        C_seg * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ))
    (hPsi_ray : ∀ {s' y' : ℝ}, 0 < s' → s' ≤ 13 / 32 → 0 ≤ y' →
      (c ^ (-(1 / 3 : ℝ)) ≤ s' ∨ (s' ≤ 2 * c ^ (-(1 / 3 : ℝ)) ∧ 4 * c ^ (-(1 / 3 : ℝ)) ≤ y')) →
      (y' ≤ 1 → c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) ((s' : ℂ) + (y' : ℂ) * Complex.I)‖ ≤
        C_ray * (c ^ (1 / 3 : ℝ) * ‖(s' : ℂ) + (y' : ℂ) * Complex.I‖) ^ (-(5 / 2 : ℝ))) ∧
      (1 ≤ y' → c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) ((s' : ℂ) + (y' : ℂ) * Complex.I)‖ ≤
        C_ray * c ^ (-(5 / 6 : ℝ)) * (1 + y') ^ (3 / 2 : ℝ) * Real.exp (-(π * y')))) :
    ∀ τ : ℝ, ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      Λ₁b * (ceT1 h c (σ : ℂ)).re +
        if 2 < c ^ (1 / 3 : ℝ) * (1 - σ) then 0
        else if (1 - σ) / 2 < |τ| then Λadd₁b * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0 := by
  intro τ
  have hc0 : 0 < c := by linarith only [hc1]
  set s : ℝ := 1 - σ
  set x : ℝ := c ^ (1 / 3 : ℝ) * s
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  have hs0 : 0 < s := by linarith only [hσ_hi]
  have hs38 : s ≤ 3 / 8 := by linarith only [hσ_lo]
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hs0
  have hy32_exp : ∀ y : ℝ, 1 ≤ y → (1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y)) ≤ 2 := fun y hy => by
    have h1 : (1 + y) ^ (3 / 2 : ℝ) ≤ (1 + y) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hy]) (by norm_num)
    rw [Real.rpow_two] at h1
    have h2 : (1 + y) ^ 2 ≤ 2 * Real.exp (π * y) := by
      have he := Real.add_one_le_exp ((π / 2) * y)
      have hsq : (1 + y) ^ 2 ≤ (Real.exp ((π / 2) * y)) ^ 2 := by
        refine pow_le_pow_left₀ (by linarith only [hy]) ?_ 2; nlinarith only [Real.pi_gt_three, he, hy]
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (π / 2 * y) = π * y by push_cast; ring] at hsq
      linarith only [hsq, Real.exp_pos (π * y)]
    calc (1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y)) ≤ (1 + y) ^ 2 * Real.exp (-(π * y)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (2 * Real.exp (π * y)) * Real.exp (-(π * y)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set ζ : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  set y : ℝ := |τ|
  have hy0 : 0 ≤ y := abs_nonneg τ
  have hζ_re : ζ.re = σ := by simp [ζ]
  have hζ_ne : ζ ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [ζ] at this; linarith only [this, hσ_lo]
  have hζ_ne1 : ζ ≠ 1 := fun h0 => by have := congrArg Complex.re h0; simp [ζ] at this; linarith only [this, hσ_hi]
  have h1ζ_re : (1 - ζ).re = s := by simp [ζ, s]
  have hdec := hdecomp ζ (by linarith only [h1ζ_re, hs0]) (by linarith only [h1ζ_re, hs38])
  have hsp := hSp_small ζ (by linarith only [h1ζ_re, hs0]) (by linarith only [h1ζ_re, hs38]) hζ_ne1
  have hPsi_abs : ‖fctPsiK .ce K4 (-1) c L1 α (1 - ζ)‖ = ‖fctPsiK .ce K4 (-1) c L1 α ((s : ℂ) + (y : ℂ) * Complex.I)‖ := by
    rcases le_total 0 τ with hτ0 | hτ0
    · have heq : (1 - ζ) = starRingEnd ℂ ((s : ℂ) + (y : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [ζ, s, y, abs_of_nonneg hτ0]
      rw [heq, hPsi_conj ((s : ℂ) + (y : ℂ) * Complex.I) (by simp [hs0.le]) (by simp; linarith only [hs38]), Complex.norm_conj]
    · have heq : (1 - ζ) = (s : ℂ) + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [ζ, s, y, abs_of_nonpos hτ0]
      rw [heq]
  set w : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
  have hw_norm_sq : ‖w‖ ^ 2 = s ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 => by have := congrArg Complex.re h0; simp [w] at this; linarith only [this, hs0]
  have hw_ge_s : s ≤ ‖w‖ := by
    calc s = |w.re| := by simp [w, abs_of_pos hs0]
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hMain_bd : ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖) := by
    rw [← hPsi_abs]; exact hMain_norm_le ζ (by linarith only [hζ_re, hσ_lo]) hζ_ne
  have hΛ_ge : (2 * |uctCAi| / c_m) * max (C_seg * Real.sqrt (5 / 4)) (max C_ray (2 * C_ray)) + 1 ≤ Λ_vert := by
    rw [hΛ_vert_def]; exact le_max_right _ _
  have hΛ_ge1 : 1 ≤ Λ_vert := by rw [hΛ_vert_def]; exact le_max_left _ _
  have hΛ1b_ge : 2 * Λ_vert ≤ Λ₁b := by rw [hΛ1b_def]; exact le_max_right _ _
  have hΛ1b_ge1 : 1 ≤ Λ₁b := by rw [hΛ1b_def]; exact le_max_left _ _
  by_cases hx2 : 2 < x
  · rw [ite_eq_left hx2, add_zero]
    have hs_ge_c : c ^ (-(1 / 3 : ℝ)) ≤ s := by
      have h1 : 1 ≤ x := by linarith only [hx2]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))).le
      have heq : c ^ (-(1 / 3 : ℝ)) * x = s := by
        dsimp only [x]; rw [← mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, one_mul]
      linarith only [h2, heq]
    have hray := hPsi_ray hs0 (by linarith only [hs38]) hy0 (Or.inl hs_ge_c)
    have hPsi_ub : c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ max C_ray (2 * C_ray) * x ^ (-(5 / 2 : ℝ)) := by
      rcases le_or_gt y 1 with hy1 | hy1
      · have h1 := hray.1 hy1
        have hcw_ge : x ≤ c ^ (1 / 3 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_left hw_ge_s (Real.rpow_pos_of_pos hc0 _).le
        have hpow := Real.rpow_le_rpow_of_nonpos hx_pos hcw_ge (by norm_num : (-(5 / 2 : ℝ)) ≤ 0)
        exact h1.trans (mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity))
      · have h1 := hray.2 hy1.le
        have h2 := hy32_exp y hy1.le
        have hx_ub : x ≤ c ^ (1 / 3 : ℝ) := mul_le_of_le_one_right (Real.rpow_pos_of_pos hc0 _).le (by linarith only [hs38])
        have hc56_le : c ^ (-(5 / 6 : ℝ)) ≤ x ^ (-(5 / 2 : ℝ)) := by
          calc c ^ (-(5 / 6 : ℝ)) = (c ^ (1 / 3 : ℝ)) ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_mul hc0.le]; norm_num
            _ ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hx_pos hx_ub (by norm_num)
        calc c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ C_ray * c ^ (-(5 / 6 : ℝ)) * ((1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y))) := by simpa [mul_assoc] using h1
          _ ≤ C_ray * c ^ (-(5 / 6 : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * C_ray) * c ^ (-(5 / 6 : ℝ)) := by ring
          _ ≤ max C_ray (2 * C_ray) * x ^ (-(5 / 2 : ℝ)) := mul_le_mul (le_max_right _ _) hc56_le (by positivity) (by positivity)
    have hMain_le : ‖ceT1Main h c ζ‖ ≤ (Λ_vert - 1) * (ceT1Main h c (σ : ℂ)).re := by
      have hxm := hMain_scale_lb.2 hx2.le
      have hcoef : (2 * |uctCAi| / c_m) * max C_ray (2 * C_ray) ≤ Λ_vert - 1 := by
        have h1 : max C_ray (2 * C_ray) ≤ max (C_seg * Real.sqrt (5 / 4)) (max C_ray (2 * C_ray)) := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * |uctCAi| / c_m by positivity)
        linarith only [h2, hΛ_ge]
      calc ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (max C_ray (2 * C_ray) * x ^ (-(5 / 2 : ℝ))) :=
            hMain_bd.trans (mul_le_mul_of_nonneg_left hPsi_ub (by positivity))
        _ = ((2 * |uctCAi| / c_m) * max C_ray (2 * C_ray)) * (c_m * x ^ (-(5 / 2 : ℝ))) := by field_simp [hcm_pos.ne']
        _ ≤ (Λ_vert - 1) * (ceT1Main h c (σ : ℂ)).re := mul_le_mul hcoef hxm (by positivity) (by linarith only [hΛ_ge1])
    rw [hdec]
    calc ‖ceT1Main h c ζ + ceT1Sp h c ζ‖ ≤ ‖ceT1Main h c ζ‖ + ‖ceT1Sp h c ζ‖ := norm_add_le _ _
      _ ≤ (Λ_vert - 1) * (ceT1Main h c (σ : ℂ)).re + (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := add_le_add hMain_le hsp
      _ ≤ Λ_vert * (ceT1Main h c (σ : ℂ)).re := by linarith only [hMain_pos]
      _ ≤ Λ_vert * (2 * (ceT1 h c (σ : ℂ)).re) := mul_le_mul_of_nonneg_left hMain_le_2T1 (by linarith only [hΛ_ge1])
      _ = (2 * Λ_vert) * (ceT1 h c (σ : ℂ)).re := by ring
      _ ≤ Λ₁b * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_right hΛ1b_ge hT1_pos.le
  · push Not at hx2
    rw [ite_eq_right (not_lt.mpr hx2)]
    have hs_le_2c : s ≤ 2 * c ^ (-(1 / 3 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hx2 (Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))).le
      have heq : c ^ (-(1 / 3 : ℝ)) * x = s := by
        dsimp only [x]; rw [← mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, one_mul]
      linarith only [h1, heq]
    by_cases hy_half : s / 2 < y
    · rw [ite_eq_left hy_half]
      have hMain_add : ‖ceT1Main h c ζ‖ ≤ Λadd₁b * min (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) 1 := by
        rcases le_or_gt y (4 * c ^ (-(1 / 3 : ℝ))) with hy_sm | hy_lg
        · have hw_le_5y : ‖w‖ ≤ Real.sqrt 5 * y := by
            have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 5 * y) ^ 2 := by
              rw [hw_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith only [hy_half, hs0, hy0]
            exact le_of_sq_le_sq hsq (by positivity)
          have hw_le_5c : ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) := by
            have hsq : ‖w‖ ^ 2 ≤ (5 * c ^ (-(1 / 3 : ℝ))) ^ 2 := by
              rw [hw_norm_sq]
              have h1 := pow_le_pow_left₀ hs0.le hs_le_2c 2
              have h2 := pow_le_pow_left₀ hy0 hy_sm 2
              nlinarith only [h1, h2]
            exact le_of_sq_le_sq hsq (by positivity)
          have hseg := hPsi_seg (w := w) (by simp [w, hs0.le]) (by simp [w]; linarith only [hs38]) (norm_pos_iff.mp hw_pos) hw_le_5c
          have hcw_le : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) ≤ Real.sqrt (Real.sqrt 5) * (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) := by
            calc (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ)
                ≤ (c ^ (1 / 3 : ℝ) * (Real.sqrt 5 * y)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_left hw_le_5y (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              _ = (c ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) * ((Real.sqrt 5) ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) := by
                  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hy0]
              _ = Real.sqrt (Real.sqrt 5) * (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) := by
                  rw [← Real.rpow_mul hc0.le, show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num,
                    ← Real.sqrt_eq_rpow (Real.sqrt 5)]
                  ring
          have hsqrt_le : Real.sqrt (Real.sqrt 5) ≤ Real.sqrt 5 := by
            have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
            have hsq : Real.sqrt (Real.sqrt 5) ^ 2 ≤ Real.sqrt 5 ^ 2 := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; nlinarith only [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
            exact le_of_sq_le_sq hsq (by positivity)
          have hmin_bound : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) ≤ Real.sqrt 5 * min (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) 1 := by
            rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg 5), le_min_iff]
            refine ⟨hcw_le.trans (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)), ?_⟩
            rw [mul_one, ← Real.sqrt_eq_rpow]
            refine Real.sqrt_le_sqrt ?_
            have hcp : c ^ (1 / 3 : ℝ) * (5 * c ^ (-(1 / 3 : ℝ))) = 5 := by
              rw [mul_comm, mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, mul_one]
            calc c ^ (1 / 3 : ℝ) * ‖w‖ ≤ c ^ (1 / 3 : ℝ) * (5 * c ^ (-(1 / 3 : ℝ))) :=
                  mul_le_mul_of_nonneg_left hw_le_5c (Real.rpow_pos_of_pos hc0 _).le
              _ = 5 := hcp
          have hcoef : 2 * |uctCAi| * (C_seg * Real.sqrt 5) ≤ Λadd₁b := by
            rw [hΛadd_def]
            have h1 := mul_le_mul_of_nonneg_left (le_max_left (C_seg * Real.sqrt 5) (2 * C_ray)) (by positivity : 0 ≤ 2 * |uctCAi|)
            linarith only [h1]
          calc ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (C_seg * (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ)) :=
                hMain_bd.trans (mul_le_mul_of_nonneg_left hseg (by positivity))
            _ ≤ (2 * |uctCAi|) * (C_seg * (Real.sqrt 5 * min (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) 1)) := by gcongr
            _ = (2 * |uctCAi| * (C_seg * Real.sqrt 5)) * min (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) 1 := by ring
            _ ≤ Λadd₁b * min (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) 1 := by gcongr
        · have hmin1 : min (c ^ (1 / 6 : ℝ) * y ^ (1 / 2 : ℝ)) 1 = 1 := by
            refine min_eq_right ?_
            have h1 : (4 : ℝ) ≤ c ^ (1 / 3 : ℝ) * y := by
              have h2 := mul_le_mul_of_nonneg_left hy_lg.le (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le
              have heq : c ^ (1 / 3 : ℝ) * (4 * c ^ (-(1 / 3 : ℝ))) = 4 := by
                rw [mul_comm, mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, mul_one]
              linarith only [h2, heq]
            have hsq := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [Real.mul_rpow (by positivity) hy0, ← Real.rpow_mul hc0.le, show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num] at hsq
            have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith only [hsq, h4]
          rw [hmin1, mul_one]
          have hray := hPsi_ray hs0 (by linarith only [hs38]) hy0 (Or.inr ⟨hs_le_2c, hy_lg.le⟩)
          have hPsi_le : c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ 2 * C_ray := by
            rcases le_or_gt y 1 with hy1 | hy1
            · have h1 := hray.1 hy1
              have hcw_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) * ‖w‖ := by
                have hy_le_w : y ≤ ‖w‖ := by
                  calc y = |w.im| := by simp [w, abs_of_nonneg hy0]
                    _ ≤ ‖w‖ := Complex.abs_im_le_norm w
                have h2 := mul_le_mul_of_nonneg_left (hy_lg.le.trans hy_le_w) (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le
                have heq : c ^ (1 / 3 : ℝ) * (4 * c ^ (-(1 / 3 : ℝ))) = 4 := by
                  rw [mul_comm, mul_assoc, ← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, mul_one]
                linarith only [h2, heq]
              have hpow : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (-(5 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hcw_ge1 (by norm_num)
              calc c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ C_ray * 1 := h1.trans (mul_le_mul_of_nonneg_left hpow hCray_pos.le)
                _ ≤ 2 * C_ray := by linarith only [hCray_pos]
            · have h1 := hray.2 hy1.le
              have h2 := hy32_exp y hy1.le
              have hc56 : c ^ (-(5 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
              calc c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α w‖ ≤ C_ray * c ^ (-(5 / 6 : ℝ)) * ((1 + y) ^ (3 / 2 : ℝ) * Real.exp (-(π * y))) := by simpa [mul_assoc] using h1
                _ ≤ C_ray * 1 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hc56 hCray_pos.le) h2 (by positivity) (by positivity)
                _ = 2 * C_ray := by ring
          have hcoef : 2 * |uctCAi| * (2 * C_ray) ≤ Λadd₁b := by
            rw [hΛadd_def]
            have h1 := mul_le_mul_of_nonneg_left (le_max_right (C_seg * Real.sqrt 5) (2 * C_ray)) (by positivity : 0 ≤ 2 * |uctCAi|)
            linarith only [h1]
          exact (hMain_bd.trans (mul_le_mul_of_nonneg_left hPsi_le (by positivity))).trans hcoef
      rw [hdec]
      have hsp_le : ‖ceT1Sp h c ζ‖ ≤ Λ₁b * (ceT1 h c (σ : ℂ)).re := by
        have h1 : (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re ≤ (ceT1 h c (σ : ℂ)).re := by linarith only [hMain_le_2T1, hMain_pos]
        exact hsp.trans (h1.trans (by nlinarith only [hΛ1b_ge1, hT1_pos]))
      exact (norm_add_le _ _).trans (by linarith only [hMain_add, hsp_le])
    · rw [ite_eq_right hy_half, add_zero]
      push Not at hy_half
      have hw_le_s : ‖w‖ ≤ Real.sqrt (5 / 4) * s := by
        have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (5 / 4) * s) ^ 2 := by
          rw [hw_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith only [hy_half, hy0, hs0]
        exact le_of_sq_le_sq hsq (by positivity)
      have hw_le_5c : ‖w‖ ≤ 5 * c ^ (-(1 / 3 : ℝ)) := by
        have h1 : Real.sqrt (5 / 4) ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith only [h1, hw_le_s, hs_le_2c, hs0, Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))]
      have hseg := hPsi_seg (w := w) (by simp [w, hs0.le]) (by simp [w]; linarith only [hs38]) (norm_pos_iff.mp hw_pos) hw_le_5c
      have hcw_le : (c ^ (1 / 3 : ℝ) * ‖w‖) ^ (1 / 2 : ℝ) ≤ Real.sqrt (5 / 4) * x ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hw_le_s (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show c ^ (1 / 3 : ℝ) * (Real.sqrt (5 / 4) * s) = Real.sqrt (5 / 4) * x by dsimp only [x]; ring,
          Real.mul_rpow (by positivity) hx_pos.le, ← Real.sqrt_eq_rpow (Real.sqrt (5 / 4))] at h1
        have hsq_le : Real.sqrt (Real.sqrt (5 / 4)) ≤ Real.sqrt (5 / 4) := by
          have hge1 : 1 ≤ Real.sqrt (5 / 4) := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
          exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; nlinarith only [hge1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right hsq_le (by positivity))
      have hMain_le : ‖ceT1Main h c ζ‖ ≤ (Λ_vert - 1) * (ceT1Main h c (σ : ℂ)).re := by
        have hxm := hMain_scale_lb.1 hx2
        have hcoef : (2 * |uctCAi| / c_m) * (C_seg * Real.sqrt (5 / 4)) ≤ Λ_vert - 1 := by
          have h1 : C_seg * Real.sqrt (5 / 4) ≤ max (C_seg * Real.sqrt (5 / 4)) (max C_ray (2 * C_ray)) := le_max_left _ _
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * |uctCAi| / c_m by positivity)
          linarith only [h2, hΛ_ge]
        calc ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (C_seg * (Real.sqrt (5 / 4) * x ^ (1 / 2 : ℝ))) :=
              hMain_bd.trans (mul_le_mul_of_nonneg_left (hseg.trans (mul_le_mul_of_nonneg_left hcw_le hCseg_pos.le)) (by positivity))
          _ = ((2 * |uctCAi| / c_m) * (C_seg * Real.sqrt (5 / 4))) * (c_m * x ^ (1 / 2 : ℝ)) := by field_simp [hcm_pos.ne']
          _ ≤ (Λ_vert - 1) * (ceT1Main h c (σ : ℂ)).re := mul_le_mul hcoef hxm (by positivity) (by linarith only [hΛ_ge1])
      rw [hdec]
      calc ‖ceT1Main h c ζ + ceT1Sp h c ζ‖ ≤ ‖ceT1Main h c ζ‖ + ‖ceT1Sp h c ζ‖ := norm_add_le _ _
        _ ≤ (Λ_vert - 1) * (ceT1Main h c (σ : ℂ)).re + (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := add_le_add hMain_le hsp
        _ ≤ Λ_vert * (ceT1Main h c (σ : ℂ)).re := by linarith only [hMain_pos]
        _ ≤ Λ_vert * (2 * (ceT1 h c (σ : ℂ)).re) := mul_le_mul_of_nonneg_left hMain_le_2T1 (by linarith only [hΛ_ge1])
        _ = (2 * Λ_vert) * (ceT1 h c (σ : ℂ)).re := by ring
        _ ≤ Λ₁b * (ceT1 h c (σ : ℂ)).re := mul_le_mul_of_nonneg_right hΛ1b_ge hT1_pos.le

/-- **Pre-edge bounds for `T₁` in Range (b) (`σ ∈ [5/8, 1)`, `s = 1 - σ ∈ (0, 3/8]`)**:
there exist strictly absolute constants `c₁b, C₁b, M₁b, Λ₁b, Λadd₁b > 0` such that for any
`Δ₁ ≥ 1`, `K₄ ≥ 1`, and `h : FctWarpSolveStmtK .ce K4`, there is `c₀ ≥ 60` such that for all
`c ≥ c₀` and all `σ ∈ [5/8, 1)` with `π Δ₁ < c (1 - σ)` (setting `s = 1 - σ`, `x = c^{1/3} s`):
1. `T₁(σ)` is real and strictly positive;
2. `x ≤ 2 → c₁b x^{1/2} ≤ (T₁ σ).re ≤ C₁b x^{1/2}`;
3. `2 ≤ x → c₁b x^{-5/2} ≤ (T₁ σ).re ≤ C₁b x^{-5/2}`;
4. for `|τ| ≤ s / 4`, `‖T₁(σ + iτ) - T₁(σ)‖ ≤ 4 M₁b (|τ| / s) (T₁ σ).re`;
5. for all `τ : ℝ`,
   `‖T₁(σ + iτ)‖ ≤ Λ₁b (T₁ σ).re + (if 2 < x then 0 else if s / 2 < |τ| then Λadd₁b * min (c^{1/6} |τ|^{1/2}) 1 else 0)`. -/
theorem cePreEdge_T1_rangeB :
    ∃ c₁b C₁b M₁b Λ₁b Λadd₁b : ℝ,
      0 < c₁b ∧ 0 < C₁b ∧ 1 ≤ M₁b ∧ 1 ≤ Λ₁b ∧ 0 < Λadd₁b ∧
      ∀ {Δ₁ K4 : ℝ}, 1 ≤ Δ₁ → 1 ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
        ∃ c₀ : ℝ, 60 ≤ c₀ ∧ ∀ {c σ : ℝ}, c₀ ≤ c → 5 / 8 ≤ σ → σ < 1 →
          π * Δ₁ < c * (1 - σ) →
          let s := 1 - σ
          let x := c ^ (1 / 3 : ℝ) * s
          (ceT1 h c (σ : ℂ)).im = 0 ∧ 0 < (ceT1 h c (σ : ℂ)).re ∧
          (x ≤ 2 → c₁b * x ^ (1 / 2 : ℝ) ≤ (ceT1 h c (σ : ℂ)).re ∧
            (ceT1 h c (σ : ℂ)).re ≤ C₁b * x ^ (1 / 2 : ℝ)) ∧
          (2 ≤ x → c₁b * x ^ (-(5 / 2 : ℝ)) ≤ (ceT1 h c (σ : ℂ)).re ∧
            (ceT1 h c (σ : ℂ)).re ≤ C₁b * x ^ (-(5 / 2 : ℝ))) ∧
          (∀ τ : ℝ, |τ| ≤ s / 4 →
            ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖ ≤
              4 * M₁b * (|τ| / s) * (ceT1 h c (σ : ℂ)).re) ∧
          (∀ τ : ℝ,
            ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
              Λ₁b * (ceT1 h c (σ : ℂ)).re +
                if 2 < x then 0
                else if s / 2 < |τ| then Λadd₁b * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0) := by
  obtain ⟨c_re, C_re, hcre_pos, hCre_pos, hPsi_real⟩ := fctPsiCE_real_bounds
  obtain ⟨C_seg, hCseg_pos, hPsi_seg⟩ := fctPsiCE_segment_small_bound
  obtain ⟨C_ray, hCray_pos, hPsi_ray⟩ := fctPsiCE_ray_ibp_bound
  have hCAi_pos : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  -- Strictly absolute constants
  set c_m : ℝ := (|uctCAi| / 3) * c_re
  set C_m : ℝ := (2 * |uctCAi|) * C_re
  set c₁b : ℝ := c_m / 2
  set C₁b : ℝ := 2 * C_m
  -- On Cauchy disc `‖ζ - σ‖ ≤ r = min (s/2) (1/32)`, `‖ceT1Main ζ‖ ≤ C_disc * (ceT1Main σ).re`:
  -- For `x ≤ 2`: `‖w‖ ≤ (3/2) s ≤ 3 c^{-1/3} ≤ 5 c^{-1/3}`, so `c^{1/6} ‖Ψ(w)‖ ≤ C_seg √(3/2) x^{1/2}`
  -- For `x ≥ 2`: `Re w ≥ s/2 ≥ c^{-1/3}`, `‖w‖ ≥ s/2`, so `c^{1/6} ‖Ψ(w)‖ ≤ C_ray (x/2)^{-5/2} = 2^{5/2} C_ray x^{-5/2}`
  set C_disc : ℝ := (2 * |uctCAi| / c_m) * max (C_seg * Real.sqrt (3 / 2)) (C_ray * 2 ^ (5 / 2 : ℝ))
  -- Cauchy bound: `r ≥ s / 12`, so `‖T₁(σ+iτ) - T₁(σ)‖ ≤ (|τ| / (r - s/4)) * ...` wait:
  -- on `|τ| ≤ s/4`, if `r = min (s/2) (1/32)`, when `s = 3/8`, `r = 1/32 < s/4 = 3/32`!
  -- SO CHOOSE `r = s / 2`? Wait: if `s = 3/8`, `s + r = 9/16 > 7/16`!
  -- Wait: for `s ∈ (0, 3/8]`, `r = min (s / 2) (1 / 32)` works for `|τ| ≤ r / 2` — what about `r / 2 < |τ| ≤ s / 4`?!
  -- AHA! On `r / 2 < |τ| ≤ s / 4`: `|τ| / s ≥ r / (2 s) ≥ 1 / 24`, so the TRIANGLE INEQUALITY
  -- `‖T₁(σ + iτ) - T₁(σ)‖ ≤ ‖T₁(σ + iτ)‖ + ‖T₁(σ)‖ ≤ (Λ₁b + 1) T₁(σ) ≤ 24 (Λ₁b + 1) (|τ| / s) T₁(σ)` ALREADY CLOSES IT!!
  -- WHAT A CLEAN TRICK!! No contour shift needed for `s ∈ [1/16, 3/8]` at all!
  set C_y1 : ℝ := Real.exp (-π) * (2 * (1 + 1) ^ (3 / 2 : ℝ)) -- Wait: `(1 + y)^{3/2} exp(-π y) ≤ 2` for `y ≥ 1`
  set Λ_vert : ℝ := max 1 ((2 * |uctCAi| / c_m) * max (C_seg * Real.sqrt (5 / 4)) (max C_ray (2 * C_ray)) + 1)
  set Λ₁b : ℝ := max 1 (2 * Λ_vert)
  set Λadd₁b : ℝ := 2 * |uctCAi| * max (C_seg * Real.sqrt 5) (2 * C_ray) + 1
  set M₁b : ℝ := max 1 (max (12 * (2 * C_disc + 2)) (6 * (Λ₁b + 1)))
  refine ⟨c₁b, C₁b, M₁b, Λ₁b, Λadd₁b, by positivity, by positivity, le_max_left _ _, le_max_left _ _, by positivity,
    fun {Δ₁ K4} hΔ₁ hK4 h => ?_⟩
  obtain ⟨c_re0, _, hPsi_re_c⟩ := hPsi_real hK4 h
  obtain ⟨c_seg0, _, hPsi_seg_c⟩ := hPsi_seg hK4 h
  obtain ⟨c_ray0, _, hPsi_ray_c⟩ := hPsi_ray hK4 h
  obtain ⟨C_sp, c_sp0, hCsp_nn, _, hT1sp⟩ := cePreEdge_T1sp_bound hK4 h
  obtain ⟨c_Nc0, _, hNc_facts⟩ := fctNcK_facts .ce hK4 h
  obtain ⟨c_Dc, hDc⟩ := fctDcomp_compDataK .ce hK4 (zeroPairBoundsK .ce h).alpha_le
  obtain ⟨c_w0, _, hwadm⟩ := ctWwarpK_ce_admissible_uncond hK4 h
  -- Threshold so `ceT1Sp` is `≤ (1/4) c_m * min (c^{-5/6}, (π Δ₁)^{1/2} c^{-1/3})`
  set c_sp_abs : ℝ := ((8 * (C_sp + 1) / c_m) + 1) ^ (2 : ℝ)
  refine ⟨max (max (max c_re0 c_seg0) (max c_ray0 c_sp0)) (max (max c_Nc0 (max c_Dc c_w0)) (max c_sp_abs 64)),
    le_max_of_le_right (le_max_right _ _ |>.trans' (le_max_right _ _ |>.trans' (by norm_num))),
    fun {c σ} hc hσ_lo hσ_hi hcs_lo => ?_⟩
  have hc64 : 64 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hcre' : c_re0 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcseg' : c_seg0 ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hcray' : c_ray0 ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcsp' : c_sp0 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcNc' : c_Nc0 ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcDc' : c_Dc ≤ c := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcw' : c_w0 ≤ c := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hcsp_abs' : c_sp_abs ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  obtain ⟨hNc_eq, hNc_lo, hNc_hi, hNc_ne⟩ := hNc_facts (-1) c (by simp [kindEps]) hcNc'
  have hDc_c := hDc (-1) c (by simp [kindEps]) hcDc'
  have hT1_adm : StripAdmissFullData (1 / 2 : ℝ) (ceT1 h c) := by
    have h1 := ((hwadm hcw').1.reflect).smul_real (-1)
    convert h1 using 1
    ext ζ; unfold ceT1; push_cast; ring
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  set α : ℝ := fctWarpAlphaK .ce h (-1) c
  set Nc : ℝ := fctNcK .ce h (-1) c
  set s : ℝ := 1 - σ
  set x : ℝ := c ^ (1 / 3 : ℝ) * s
  have hs0 : 0 < s := by linarith
  have hs38 : s ≤ 3 / 8 := by linarith
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos hc0 _) hs0
  -- Exact decomposition `ceT1 = ceT1Main + ceT1Sp` for `0 < Re(1 - ζ) < 7/16`
  have hdecomp : ∀ ζ : ℂ, 0 < (1 - ζ).re → (1 - ζ).re < 7 / 16 →
      ceT1 h c ζ = ceT1Main h c ζ + ceT1Sp h c ζ := fun ζ h0 h7 => by
    have hζ_cl : ζ ∈ closedStrip := ⟨by simp at h7; linarith, by simp at h0; linarith⟩
    have hζ0 : ζ ≠ 0 := fun hz => by simp [hz] at h7; linarith
    exact cePreEdge_T1_split_decomp hc0 hDc_c hζ_cl hζ0 h0 h7
  -- Conjugate symmetry for `fctPsiK`
  have hPsi_conj : ∀ w : ℂ, 0 ≤ w.re → w.re < 1 →
      fctPsiK .ce K4 (-1) c L1 α (starRingEnd ℂ w) = starRingEnd ℂ (fctPsiK .ce K4 (-1) c L1 α w) :=
    fun w h0 h1 => fctPsiK_conj .ce (fun z hz => hDc_c.conj z hz) (fun z hz => ctHGk_ce_conj (-1) hz) h0 h1
  -- Norm bound on `ceT1Main ζ` from `c^{1/6} ‖Ψ(1 - ζ)‖`:
  have hMain_norm_le : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 →
      ‖ceT1Main h c ζ‖ ≤ (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α (1 - ζ)‖) := fun ζ hre hne => by
    unfold ceT1Main
    rw [hNc_eq, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
    have hq := norm_qLamC_le hc0 hre hne
    have hNc_inv : |uctCAi| * c ^ (1 / 6 : ℝ) / Nc ≤ 2 * |uctCAi| * c ^ (1 / 6 : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hNc_lo])]
      have hpos : 0 ≤ |uctCAi| * c ^ (1 / 6 : ℝ) := by positivity
      nlinarith only [hNc_lo, hpos]
    calc |uctCAi| * c ^ (1 / 6 : ℝ) / Nc * ‖qLamC c ζ‖ * ‖fctPsiK .ce K4 (-1) c L1 α (1 - ζ)‖
        ≤ (2 * |uctCAi| * c ^ (1 / 6 : ℝ)) * 1 * ‖fctPsiK .ce K4 (-1) c L1 α (1 - ζ)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hNc_inv hq (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) * ‖fctPsiK .ce K4 (-1) c L1 α (1 - ζ)‖) := by ring
  -- Real-axis evaluation of `ceT1Main σ`
  obtain ⟨hPsi_im, hPsi_pos, hPsi_sm, hPsi_lg⟩ := hPsi_re_c hcre' hs0 hs38
  have hq_real : (qLamC c (σ : ℂ)).im = 0 ∧ 1 / 2 ≤ (qLamC c (σ : ℂ)).re ∧ (qLamC c (σ : ℂ)).re ≤ 1 := by
    have hσ0 : 0 < σ := by linarith
    have hdiv_pos : 0 < σ / (1 / c + σ) := div_pos hσ0 (by positivity)
    have hq_eq : qLamC c (σ : ℂ) = (((σ / (1 / c + σ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      unfold qLamC
      rw [show (σ : ℂ) / (((1 / c : ℝ) : ℂ) + (σ : ℂ)) = ((σ / (1 / c + σ) : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hdiv_pos.le]
    rw [hq_eq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_⟩
    · have h14 : (1 / 4 : ℝ) ≤ σ / (1 / c + σ) := by
        rw [le_div_iff₀ (by positivity)]
        have hc_inv : 1 / c ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hc64
        linarith
      have hsq := Real.rpow_le_rpow (by norm_num) h14 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h12 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    · exact Real.rpow_le_one hdiv_pos.le ((div_le_one (by positivity)).mpr (by linarith [show 0 < 1 / c by positivity])) (by norm_num)
  have hMain_real : (ceT1Main h c (σ : ℂ)).im = 0 ∧
      (|uctCAi| / 3) * (c ^ (1 / 6 : ℝ) * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re) ≤ (ceT1Main h c (σ : ℂ)).re ∧
      (ceT1Main h c (σ : ℂ)).re ≤ (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re) := by
    unfold ceT1Main
    rw [hNc_eq, show (1 : ℂ) - (σ : ℂ) = (s : ℂ) by dsimp only [s]; push_cast; ring]
    have hq_c : qLamC c (σ : ℂ) = (((qLamC c (σ : ℂ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hq_real.1]
    have hP_c : fctPsiK .ce K4 (-1) c L1 α (s : ℂ) = (((fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hPsi_im
    rw [hq_c, hP_c]
    have heq : (((|uctCAi| * c ^ (1 / 6 : ℝ) : ℝ) : ℂ) / ((Nc : ℝ) : ℂ) * (((qLamC c (σ : ℂ)).re : ℝ) : ℂ) *
          (((fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re : ℝ) : ℂ)) =
        (((|uctCAi| * c ^ (1 / 6 : ℝ) / Nc * (qLamC c (σ : ℂ)).re * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_⟩
    · have h1 : |uctCAi| / 3 ≤ |uctCAi| / Nc * (qLamC c (σ : ℂ)).re := by
        have hNc3 : |uctCAi| / (3 / 2) ≤ |uctCAi| / Nc := div_le_div_of_nonneg_left hCAi_pos.le (by linarith) hNc_hi
        nlinarith [hq_real.2.1]
      calc (|uctCAi| / 3) * (c ^ (1 / 6 : ℝ) * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re)
          ≤ (|uctCAi| / Nc * (qLamC c (σ : ℂ)).re) * (c ^ (1 / 6 : ℝ) * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |uctCAi| * c ^ (1 / 6 : ℝ) / Nc * (qLamC c (σ : ℂ)).re * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re := by ring
    · have h1 : |uctCAi| / Nc * (qLamC c (σ : ℂ)).re ≤ 2 * |uctCAi| := by
        have hNc2 : |uctCAi| / Nc ≤ 2 * |uctCAi| := by rw [div_le_iff₀ (by linarith)]; nlinarith
        nlinarith [hq_real.2.1, hq_real.2.2]
      calc |uctCAi| * c ^ (1 / 6 : ℝ) / Nc * (qLamC c (σ : ℂ)).re * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re
          = (|uctCAi| / Nc * (qLamC c (σ : ℂ)).re) * (c ^ (1 / 6 : ℝ) * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re) := by ring
        _ ≤ (2 * |uctCAi|) * (c ^ (1 / 6 : ℝ) * (fctPsiK .ce K4 (-1) c L1 α (s : ℂ)).re) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
  -- Scale lower bound on `(ceT1Main h c σ).re`:
  -- `c_m * x^{1/2}` (`x ≤ 2`) or `c_m * x^{-5/2}` (`2 ≤ x`), hence ALWAYS `≥ c_m * c^{-5/6}`!!
  have hMain_scale_lb : (x ≤ 2 → c_m * x ^ (1 / 2 : ℝ) ≤ (ceT1Main h c (σ : ℂ)).re ∧
      (ceT1Main h c (σ : ℂ)).re ≤ C_m * x ^ (1 / 2 : ℝ)) ∧
      (2 ≤ x → c_m * x ^ (-(5 / 2 : ℝ)) ≤ (ceT1Main h c (σ : ℂ)).re ∧
      (ceT1Main h c (σ : ℂ)).re ≤ C_m * x ^ (-(5 / 2 : ℝ))) := by
    refine ⟨fun hx2 => ⟨?_, ?_⟩, fun hx2 => ⟨?_, ?_⟩⟩
    · calc c_m * x ^ (1 / 2 : ℝ) = (|uctCAi| / 3) * (c_re * x ^ (1 / 2 : ℝ)) := by dsimp only [c_m]; ring
        _ ≤ (ceT1Main h c (σ : ℂ)).re := (mul_le_mul_of_nonneg_left (hPsi_sm hx2).1 (by positivity)).trans hMain_real.2.1
    · calc (ceT1Main h c (σ : ℂ)).re ≤ (2 * |uctCAi|) * (C_re * x ^ (1 / 2 : ℝ)) :=
            hMain_real.2.2.trans (mul_le_mul_of_nonneg_left (hPsi_sm hx2).2 (by positivity))
        _ = C_m * x ^ (1 / 2 : ℝ) := by dsimp only [C_m]; ring
    · calc c_m * x ^ (-(5 / 2 : ℝ)) = (|uctCAi| / 3) * (c_re * x ^ (-(5 / 2 : ℝ))) := by dsimp only [c_m]; ring
        _ ≤ (ceT1Main h c (σ : ℂ)).re := (mul_le_mul_of_nonneg_left (hPsi_lg hx2).1 (by positivity)).trans hMain_real.2.1
    · calc (ceT1Main h c (σ : ℂ)).re ≤ (2 * |uctCAi|) * (C_re * x ^ (-(5 / 2 : ℝ))) :=
            hMain_real.2.2.trans (mul_le_mul_of_nonneg_left (hPsi_lg hx2).2 (by positivity))
        _ = C_m * x ^ (-(5 / 2 : ℝ)) := by dsimp only [C_m]; ring
  have hMain_ge_c56 : c_m * c ^ (-(5 / 6 : ℝ)) ≤ (ceT1Main h c (σ : ℂ)).re := by
    rcases le_or_gt x 2 with hx2 | hx2
    · -- `x > π Δ₁ c^{-2/3} ≥ c^{-2/3}`, so `x^{1/2} ≥ c^{-1/3} ≥ c^{-5/6}`
      have hx_lo : c ^ (-(2 / 3 : ℝ)) ≤ x := by
        have h1 : 1 ≤ c * s := by nlinarith [Real.pi_gt_three]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))).le
        have heq : c ^ (-(2 / 3 : ℝ)) * (c * s) = x := by
          dsimp only [x]
          rw [← mul_assoc]; congr 1
          conv_lhs => arg 2; rw [← Real.rpow_one c]
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        linarith only [h2, heq]
      have hx12 : c ^ (-(5 / 6 : ℝ)) ≤ x ^ (1 / 2 : ℝ) := by
        calc c ^ (-(5 / 6 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
          _ = (c ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hc0.le]; norm_num
          _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hx_lo (by norm_num)
      exact (mul_le_mul_of_nonneg_left hx12 (by positivity)).trans (hMain_scale_lb.1 hx2).1
    · -- `x = c^{1/3} s ≤ c^{1/3}`, so `x^{-5/2} ≥ c^{-5/6}`
      have hx_ub : x ≤ c ^ (1 / 3 : ℝ) :=
        mul_le_of_le_one_right (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)).le (by linarith only [hs38])
      have hx52 : c ^ (-(5 / 6 : ℝ)) ≤ x ^ (-(5 / 2 : ℝ)) := by
        calc c ^ (-(5 / 6 : ℝ)) = (c ^ (1 / 3 : ℝ)) ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_mul hc0.le]; norm_num
          _ ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hx_pos hx_ub (by norm_num)
      exact (mul_le_mul_of_nonneg_left hx52 (by positivity)).trans (hMain_scale_lb.2 hx2.le).1
  have hMain_pos : 0 < (ceT1Main h c (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hMain_ge_c56
  -- Uniform bound on `ceT1Sp` everywhere in `0 ≤ Re(1 - ζ) ≤ 13/32`: `‖ceT1Sp ζ‖ ≤ (1/4) * (ceT1Main σ).re`!
  have hSp_small : ∀ ζ : ℂ, 0 ≤ (1 - ζ).re → (1 - ζ).re ≤ 13 / 32 → ζ ≠ 1 →
      ‖ceT1Sp h c ζ‖ ≤ (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := fun ζ h0 h13 hne1 => by
    have hζ_cl : ζ ∈ closedStrip := ⟨by simp only [Complex.sub_re, Complex.one_re] at h13; linarith only [h13],
      by simp only [Complex.sub_re, Complex.one_re] at h0; linarith only [h0]⟩
    have hsp := hT1sp hcsp' ζ hζ_cl hne1 h13
    have hfactor : ‖1 - ζ‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|) ≤ 2 := by
      have hn : ‖1 - ζ‖ ≤ 1 + |ζ.im| := by
        have := Complex.norm_le_abs_re_add_abs_im (1 - ζ)
        rw [abs_of_nonneg h0, show (1 - ζ).im = -ζ.im by simp, abs_neg] at this
        linarith only [this, h13]
      have h1 : ‖1 - ζ‖ ^ (1 / 2 : ℝ) ≤ 1 + |ζ.im| := by
        calc ‖1 - ζ‖ ^ (1 / 2 : ℝ) ≤ (1 + |ζ.im|) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) hn (by norm_num)
          _ ≤ (1 + |ζ.im|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg ζ.im]) (by norm_num)
          _ = 1 + |ζ.im| := Real.rpow_one _
      have h2 : (1 + |ζ.im|) * Real.exp (-(π / 2) * |ζ.im|) ≤ 2 := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := Real.add_one_le_exp (π / 2 * |ζ.im|)
        nlinarith only [this, Real.pi_gt_three, abs_nonneg ζ.im]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
    have hCsp_c : 2 * C_sp * c ^ (-(11 / 6 : ℝ)) ≤ (1 / 4 : ℝ) * (c_m * c ^ (-(5 / 6 : ℝ))) := by
      have hpow : c ^ (-(11 / 6 : ℝ)) = c⁻¹ * c ^ (-(5 / 6 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
      have hcs : c ^ (-(1 / 2 : ℝ)) ≤ c_m / (8 * (C_sp + 1)) := by
        have hr := Real.rpow_le_rpow (by positivity) hcsp_abs' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        dsimp only [c_sp_abs] at hr
        rw [← Real.rpow_mul (by positivity)] at hr; norm_num at hr
        rw [Real.rpow_neg hc0.le, ← one_div, div_le_iff₀ (by positivity)]
        have he : c_m / (8 * (C_sp + 1)) * (8 * (C_sp + 1) / c_m) = 1 := by field_simp [show c_m ≠ 0 by positivity]
        have hpos : 0 < c_m / (8 * (C_sp + 1)) := by positivity
        nlinarith only [hr, he, hpos]
      have hcinv : c⁻¹ ≤ c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      rw [hpow]
      have h1 : 2 * C_sp * c⁻¹ ≤ (1 / 4 : ℝ) * c_m := by
        calc 2 * C_sp * c⁻¹ ≤ 2 * (C_sp + 1) * (c_m / (8 * (C_sp + 1))) :=
              mul_le_mul (by linarith only [hCsp_nn]) (hcinv.trans hcs) (by positivity) (by positivity)
          _ = (1 / 4 : ℝ) * c_m := by field_simp [show C_sp + 1 ≠ 0 by positivity]; ring
      calc 2 * C_sp * (c⁻¹ * c ^ (-(5 / 6 : ℝ))) = (2 * C_sp * c⁻¹) * c ^ (-(5 / 6 : ℝ)) := by ring
        _ ≤ ((1 / 4 : ℝ) * c_m) * c ^ (-(5 / 6 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 4 : ℝ) * (c_m * c ^ (-(5 / 6 : ℝ))) := by ring
    calc ‖ceT1Sp h c ζ‖
        ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * (‖1 - ζ‖ ^ (1 / 2 : ℝ) * Real.exp (-(π / 2) * |ζ.im|)) := by
            simpa [mul_assoc] using hsp
      _ ≤ C_sp * c ^ (-(11 / 6 : ℝ)) * 2 := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = 2 * C_sp * c ^ (-(11 / 6 : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * (c_m * c ^ (-(5 / 6 : ℝ))) := hCsp_c
      _ ≤ (1 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := mul_le_mul_of_nonneg_left hMain_ge_c56 (by norm_num)
  -- Real-axis facts for `ceT1 h c σ`
  have hT1_im : (ceT1 h c (σ : ℂ)).im = 0 := by
    have hconj := hT1_adm.toStripM1.real (σ : ℂ) (by simp; linarith only [hσ_lo]) (by simp; linarith only [hσ_hi])
    rw [Complex.conj_ofReal] at hconj
    have := congrArg Complex.im hconj; simp at this; linarith only [this]
  have hT1_re_comp : (3 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re ≤ (ceT1 h c (σ : ℂ)).re ∧
      (ceT1 h c (σ : ℂ)).re ≤ (5 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := by
    have hdec := hdecomp (σ : ℂ) (by simp; linarith only [hσ_hi]) (by simp; linarith only [hσ_lo])
    have hsp := hSp_small (σ : ℂ) (by simp; linarith only [hσ_hi]) (by simp; linarith only [hσ_lo]) (by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith only [this, hσ_hi])
    have hsp_re := (Complex.abs_re_le_norm _).trans hsp
    have hre : (ceT1 h c (σ : ℂ)).re = (ceT1Main h c (σ : ℂ)).re + (ceT1Sp h c (σ : ℂ)).re := by
      rw [hdec, Complex.add_re]
    rw [hre]
    constructor <;> linarith only [(abs_le.mp hsp_re).1, (abs_le.mp hsp_re).2]
  have hT1_pos : 0 < (ceT1 h c (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hT1_re_comp.1
  have hMain_le_2T1 : (ceT1Main h c (σ : ℂ)).re ≤ 2 * (ceT1 h c (σ : ℂ)).re := by linarith only [hT1_re_comp.1, hMain_pos]
  -- Vertical-line bound `(A2')` for `ceT1 h c (σ + i τ)`
  have hVert : ∀ τ : ℝ, ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      Λ₁b * (ceT1 h c (σ : ℂ)).re +
        if 2 < x then 0
        else if s / 2 < |τ| then Λadd₁b * min (c ^ (1 / 6 : ℝ) * |τ| ^ (1 / 2 : ℝ)) 1 else 0 :=
    cePreEdge_T1_rangeB_vert_aux hc1 hσ_lo hσ_hi (by positivity) hCseg_pos hCray_pos rfl rfl rfl
      hT1_pos hMain_pos hMain_le_2T1 hdecomp hSp_small hPsi_conj hMain_norm_le
      ⟨fun hx2 => (hMain_scale_lb.1 hx2).1, fun hx2 => (hMain_scale_lb.2 hx2).1⟩
      (fun {w} h0 h13 hne hwn => hPsi_seg_c hcseg' h0 h13 hne hwn)
      (fun {s' y'} hs'0 hs'13 hy'0 hcase => hPsi_ray_c hcray' hs'0 hs'13 hy'0 hcase)
  -- Variation bound `(A1')` on `|τ| ≤ s / 4` using Cauchy on `r = min (s / 2) (1 / 32)` for `|τ| ≤ r / 2`
  -- and triangle inequality + `hVert` for `r / 2 < |τ| ≤ s / 4`!
  have hVar : ∀ τ : ℝ, |τ| ≤ s / 4 →
      ‖ceT1 h c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceT1 h c (σ : ℂ)‖ ≤
        4 * M₁b * (|τ| / s) * (ceT1 h c (σ : ℂ)).re :=
    cePreEdge_T1_rangeB_var_aux hc0 hσ_lo hσ_hi (by positivity) hCseg_pos hCray_pos rfl
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity) hT1_adm hT1_im hT1_pos hMain_pos hMain_le_2T1 hdecomp hSp_small hPsi_conj
      hMain_norm_le ⟨fun hx2 => (hMain_scale_lb.1 hx2).1, fun hx2 => (hMain_scale_lb.2 hx2).1⟩
      (fun {w} h0 h13 hne hwn => hPsi_seg_c hcseg' h0 h13 hne hwn)
      (fun {s' y'} hs'0 hs'13 hy'0 hs'c hy'1 => (hPsi_ray_c hcray' hs'0 hs'13 hy'0 (Or.inl hs'c)).1 hy'1)
      hVert
  -- Package all 6 conclusions of `cePreEdge_T1_rangeB`
  refine ⟨hT1_im, hT1_pos, fun hx2 => ⟨?_, ?_⟩, fun hx2 => ⟨?_, ?_⟩, hVar, hVert⟩
  · calc c₁b * x ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * (c_m * x ^ (1 / 2 : ℝ)) := by dsimp only [c₁b]; ring
      _ ≤ (3 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := by linarith only [(hMain_scale_lb.1 hx2).1, hMain_pos]
      _ ≤ (ceT1 h c (σ : ℂ)).re := hT1_re_comp.1
  · calc (ceT1 h c (σ : ℂ)).re ≤ (5 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := hT1_re_comp.2
      _ ≤ 2 * (C_m * x ^ (1 / 2 : ℝ)) := by linarith only [(hMain_scale_lb.1 hx2).2, hMain_pos]
      _ = C₁b * x ^ (1 / 2 : ℝ) := by dsimp only [C₁b]; ring
  · calc c₁b * x ^ (-(5 / 2 : ℝ)) = (1 / 2 : ℝ) * (c_m * x ^ (-(5 / 2 : ℝ))) := by dsimp only [c₁b]; ring
      _ ≤ (3 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := by linarith only [(hMain_scale_lb.2 hx2).1, hMain_pos]
      _ ≤ (ceT1 h c (σ : ℂ)).re := hT1_re_comp.1
  · calc (ceT1 h c (σ : ℂ)).re ≤ (5 / 4 : ℝ) * (ceT1Main h c (σ : ℂ)).re := hT1_re_comp.2
      _ ≤ 2 * (C_m * x ^ (-(5 / 2 : ℝ))) := by linarith only [(hMain_scale_lb.2 hx2).2, hMain_pos]
      _ = C₁b * x ^ (-(5 / 2 : ℝ)) := by dsimp only [C₁b]; ring

end FormalResearch.SignUncertainty

