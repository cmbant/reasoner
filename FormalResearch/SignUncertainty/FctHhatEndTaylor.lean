/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndE
public import FormalResearch.SignUncertainty.FctHhatMacAmp

/-!
# `ĥ` macroscopic band: second-order endpoint coefficients (`fct:hhat-mac`)

The endpoint amplitude of `h_norm^{ĥ,warp}` is `(c⁻¹ + iτ)^{-1/2} · F(τ) · S(τ) · e^{w(τ)}` with `F(τ) = Φ̂_c^{CE}(1 - iτ)`,
`S = cosh⁻²(πτ/2) · √(π²/(6 mD)) / r₀^{CE}` (a real even smooth factor with `S(0) = 1`; `hhatSfun`) and `e^{w}` the compensator and Binet factor
(`macW`).  This module proves the two second-order expansions that the endpoint polynomial needs:

* `hhatSfun_expansion`: `|S(τ) - 1 - b_S τ²| ≤ M τ⁴` for `|τ| < 1/8` (even `C⁴`, `even_taylor2`);
* `taylor3C`, `hhatF_expansion`: a complex `C³` function `F` with `F(0) = 1`, `F'(0) = 0`, `F(-τ) = conj F(τ)` and `‖F'''‖ ≤ M` on `[-1, 1]` has a
  *real* second coefficient `b_F` with `‖F(τ) - 1 - b_F τ²‖ ≤ M |τ|³`;
* `hhatX_expansion`: the product `F S` satisfies `‖F S - 1 - (b_F + b_S) τ²‖ ≤ C |τ|³`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### The real even factor `S` -/

/-- `S(τ) = cosh⁻²(πτ/2) · √(π²/(6 mD τ)) · r₀^{CE}(τ)⁻¹`, smooth and even on `(-1/4, 1/4)` with `S(0) = 1`. -/
noncomputable def hhatSfun (τ : ℝ) : ℝ :=
  (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.sqrt (π ^ 2 / 6 / mD τ) * (r0Smooth StripKernelChoice.ce τ)⁻¹

lemma hhatSfun_zero : hhatSfun 0 = 1 := by
  unfold hhatSfun
  rw [mD_zero, r0Smooth_zero]
  have hpi := Real.pi_pos
  rw [show π ^ 2 / 6 / (π ^ 2 / 6) = 1 by field_simp]
  simp

lemma hhatSfun_even {t : ℝ} (ht : |t| < 1 / 4) : hhatSfun (-t) = hhatSfun t := by
  unfold hhatSfun
  rw [mD_even ht, r0Smooth_even ht]
  have : Real.cosh (π * -t / 2) = Real.cosh (π * t / 2) := by
    rw [show π * -t / 2 = -(π * t / 2) by ring, Real.cosh_neg]
  rw [this]

lemma contDiffOn_hhatSfun : ContDiffOn ℝ (⊤ : ℕ∞) hhatSfun (Ioo (-1 / 4) (1 / 4)) := by
  unfold hhatSfun
  have hmem : ∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4), |t| < 1 / 4 := fun t ht => abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have hcosh : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.cosh (π * t / 2) ^ 2)⁻¹) (Ioo (-1 / 4) (1 / 4)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.cosh (π * t / 2) ^ 2) :=
      (Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2
    exact (h1.contDiffOn).inv (fun t _ => by positivity)
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (π ^ 2 / 6 / mD t)) (Ioo (-1 / 4) (1 / 4)) := by
    refine ((contDiffOn_const.div contDiffOn_mD (fun t ht => (mD_pos_of_mem (hmem t ht)).ne'))).sqrt ?_
    intro t ht
    have h1 := mD_pos_of_mem (hmem t ht)
    exact (div_pos (by positivity) h1).ne'
  have hr0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => (r0Smooth StripKernelChoice.ce t)⁻¹) (Ioo (-1 / 4) (1 / 4)) :=
    (contDiffOn_r0Smooth StripKernelChoice.ce).inv (fun t ht => (r0Smooth_pos (hmem t ht)).ne')
  exact (hcosh.mul hsq).mul hr0

/-- `S(τ) = cosh⁻²(πτ/2) · hhatSqrtProfile τ / r₀^{CE}(τ)` for `0 < τ < 1/4`. -/
lemma hhatSfun_eq {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ < 1 / 4) :
    hhatSfun τ = (Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ * (r0Smooth StripKernelChoice.ce τ)⁻¹ := by
  unfold hhatSfun hhatSqrtProfile
  rw [ite_eq_right_iff.mpr (fun h => absurd h hτ.ne'), abs_of_pos hτ, uctMderiv_eq_mul_mD hτ hτ4]
  have hD := mD_pos_of_mem (abs_lt.mpr ⟨by linarith, hτ4⟩ : |τ| < 1 / 4)
  have hpi := Real.pi_pos
  congr 2
  congr 1
  field_simp

/-- The second coefficient `b_S = S''(0)/2`. -/
noncomputable def hhatBS : ℝ := deriv (deriv hhatSfun) 0 / 2

lemma hhatSfun_expansion : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, |τ| < 1 / 8 → |hhatSfun τ - 1 - hhatBS * τ ^ 2| ≤ M * τ ^ 4 := by
  have hopen' : IsOpen (Ioo (-1 / 4 : ℝ) (1 / 4)) := isOpen_Ioo
  have hcd : ContDiffOn ℝ 4 hhatSfun (Ioo (-1 / 4) (1 / 4)) :=
    contDiffOn_hhatSfun.of_le (WithTop.coe_le_coe.2 le_top)
  have hd1 : ContDiffOn ℝ 3 (deriv hhatSfun) (Ioo (-1 / 4) (1 / 4)) := hcd.deriv_of_isOpen hopen' (by norm_num)
  have hd2 : ContDiffOn ℝ 2 (deriv (deriv hhatSfun)) (Ioo (-1 / 4) (1 / 4)) := hd1.deriv_of_isOpen hopen' (by norm_num)
  have hd3 : ContDiffOn ℝ 1 (deriv (deriv (deriv hhatSfun))) (Ioo (-1 / 4) (1 / 4)) := hd2.deriv_of_isOpen hopen' (by norm_num)
  have hd4 : ContDiffOn ℝ 0 (deriv (deriv (deriv (deriv hhatSfun)))) (Ioo (-1 / 4) (1 / 4)) :=
    hd3.deriv_of_isOpen hopen' (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(1 / 8 : ℝ)) (b := 1 / 8)).exists_bound_of_continuousOn
    (hd4.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨M, hM0, fun τ hτ => ?_⟩
  have h := even_taylor2 (f := hhatSfun) (δ := 1 / 8) (M := M)
    (hcd.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun t ht => hhatSfun_even (by linarith)) (fun x hx => by
      have := hM x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
      simpa using this) τ hτ
  rw [hhatSfun_zero] at h
  unfold hhatBS
  exact h

/-! ### Third-order Taylor expansion of a complex function -/

lemma mvt_seg {g : ℝ → ℂ} {C t : ℝ} (hd : Differentiable ℝ g) (hb : ∀ x : ℝ, |x| ≤ |t| → ‖deriv g x‖ ≤ C) :
    ‖g t - g 0‖ ≤ C * |t| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (s := Metric.closedBall (0 : ℝ) |t|) (C := C)
    (fun x _ => hd x) (fun x hx => hb x (by rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (abs_nonneg t))
    (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  simpa using this

/-- **Third-order Taylor bound** (constant `1`): `‖f t - f 0 - f'(0) t - (f''(0)/2) t²‖ ≤ M |t|³` for `|t| ≤ b`
when `‖f'''‖ ≤ M` on `[-b, b]`. -/
lemma taylor3C {f : ℝ → ℂ} {M b : ℝ} (hf : ContDiff ℝ 3 f) (hM : ∀ x : ℝ, |x| ≤ b → ‖iteratedDeriv 3 f x‖ ≤ M) :
    ∀ t : ℝ, |t| ≤ b → ‖f t - f 0 - deriv f 0 * (t : ℂ) - (deriv (deriv f) 0 / 2) * (t : ℂ) ^ 2‖ ≤ M * |t| ^ 3 := by
  intro t ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using (abs_nonneg t).trans ht))
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hf1).2.2
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (deriv f)) := hf2.differentiable (by norm_num)
  have h3 : ∀ x, deriv (deriv (deriv f)) x = iteratedDeriv 3 f x := fun x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  -- `‖f'' x - f'' 0‖ ≤ M |x|` for `|x| ≤ |t|`
  have g2 : ∀ x : ℝ, |x| ≤ |t| → ‖deriv (deriv f) x - deriv (deriv f) 0‖ ≤ M * |x| := by
    intro x hx
    refine (mvt_seg (g := deriv (deriv f)) (C := M) (t := x) hd2 fun y hy => ?_)
    rw [h3]; exact hM y (hy.trans (hx.trans ht))
  -- `‖f' x - f' 0 - f'' 0 x‖ ≤ M x²`
  have g1 : ∀ x : ℝ, |x| ≤ |t| → ‖deriv f x - deriv f 0 - deriv (deriv f) 0 * (x : ℂ)‖ ≤ M * |x| ^ 2 := by
    intro x hx
    have hdg : Differentiable ℝ (fun y : ℝ => deriv f y - deriv (deriv f) 0 * (y : ℂ)) := by
      refine hd1.sub ?_
      exact (differentiable_const _).mul Complex.ofRealCLM.differentiable
    have hder : ∀ y : ℝ, deriv (fun y : ℝ => deriv f y - deriv (deriv f) 0 * (y : ℂ)) y =
        deriv (deriv f) y - deriv (deriv f) 0 := by
      intro y
      have h1 : HasDerivAt (deriv f) (deriv (deriv f) y) y := (hd1 y).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ => deriv (deriv f) 0 * (y : ℂ)) (deriv (deriv f) 0) y := by
        simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (deriv (deriv f) 0)
      exact (h1.sub h2).deriv
    have := mvt_seg (g := fun y : ℝ => deriv f y - deriv (deriv f) 0 * (y : ℂ)) (C := M * |x|) (t := x) hdg
      (fun y hy => by
        rw [hder]
        calc ‖deriv (deriv f) y - deriv (deriv f) 0‖ ≤ M * |y| := g2 y (hy.trans hx)
          _ ≤ M * |x| := mul_le_mul_of_nonneg_left hy hM0)
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at this
    have e : deriv f x - deriv f 0 - deriv (deriv f) 0 * (x : ℂ) = deriv f x - deriv (deriv f) 0 * (x : ℂ) - deriv f 0 := by ring
    rw [e]
    calc _ ≤ M * |x| * |x| := this
      _ = M * |x| ^ 2 := by ring
  have hdg : Differentiable ℝ (fun y : ℝ => f y - deriv f 0 * (y : ℂ) - (deriv (deriv f) 0 / 2) * (y : ℂ) ^ 2) := by
    refine (hd0.sub ?_).sub ?_
    · exact (differentiable_const _).mul Complex.ofRealCLM.differentiable
    · exact (differentiable_const _).mul (Complex.ofRealCLM.differentiable.pow 2)
  have hder : ∀ y : ℝ, deriv (fun y : ℝ => f y - deriv f 0 * (y : ℂ) - (deriv (deriv f) 0 / 2) * (y : ℂ) ^ 2) y =
      deriv f y - deriv f 0 - deriv (deriv f) 0 * (y : ℂ) := by
    intro y
    have h1 : HasDerivAt f (deriv f y) y := (hd0 y).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => deriv f 0 * (y : ℂ)) (deriv f 0) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (deriv f 0)
    have h3 : HasDerivAt (fun y : ℝ => (deriv (deriv f) 0 / 2) * (y : ℂ) ^ 2) (deriv (deriv f) 0 * (y : ℂ)) y := by
      have := ((hasDerivAt_pow 2 y).ofReal_comp).const_mul (deriv (deriv f) 0 / 2)
      have e : (fun y : ℝ => (deriv (deriv f) 0 / 2) * (y : ℂ) ^ 2) =
          fun y : ℝ => (deriv (deriv f) 0 / 2) * ((y ^ 2 : ℝ) : ℂ) := by
        funext y; push_cast; ring
      rw [e]
      convert this using 1
      push_cast; ring
    exact ((h1.sub h2).sub h3).deriv
  have := mvt_seg (g := fun y : ℝ => f y - deriv f 0 * (y : ℂ) - (deriv (deriv f) 0 / 2) * (y : ℂ) ^ 2) (C := M * |t| ^ 2)
    (t := t) hdg (fun y hy => by
      rw [hder]
      calc _ ≤ M * |y| ^ 2 := g1 y (hy.trans le_rfl)
        _ ≤ M * |t| ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2) hM0)
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_pow two_ne_zero] at this
  have e : f t - f 0 - deriv f 0 * (t : ℂ) - deriv (deriv f) 0 / 2 * (t : ℂ) ^ 2 =
      f t - deriv f 0 * (t : ℂ) - deriv (deriv f) 0 / 2 * (t : ℂ) ^ 2 - f 0 := by ring
  rw [e]
  calc _ ≤ M * |t| ^ 2 * |t| := this
    _ = M * |t| ^ 3 := by ring

/-- **Real second coefficient.**  A `C³` function `F` with `F(0) = 1`, `F'(0) = 0`, `F(-τ) = conj F(τ)`, third derivative bounded by `M` on
`[-1,1]` and `‖F''(0)‖ ≤ M`, has a *real* `b` with `|b| ≤ M` and `‖F(τ) - 1 - b τ²‖ ≤ M |τ|³` for `|τ| ≤ 1`. -/
lemma hhatF_expansion {F : ℝ → ℂ} {M : ℝ} (hcd : ContDiff ℝ 3 F) (h0 : F 0 = 1) (h1 : deriv F 0 = 0)
    (hconj : ∀ τ : ℝ, F (-τ) = starRingEnd ℂ (F τ)) (hM3 : ∀ x : ℝ, |x| ≤ 1 → ‖iteratedDeriv 3 F x‖ ≤ M)
    (hM2 : ‖deriv (deriv F) 0‖ ≤ M) :
    ∃ b : ℝ, |b| ≤ M ∧ ∀ τ : ℝ, |τ| ≤ 1 → ‖F τ - 1 - (b : ℂ) * (τ : ℂ) ^ 2‖ ≤ M * |τ| ^ 3 := by
  have hT := taylor3C (f := F) (M := M) (b := 1) hcd hM3
  set bc : ℂ := deriv (deriv F) 0 / 2 with hbc
  have hR : ∀ τ : ℝ, |τ| ≤ 1 → ‖F τ - 1 - bc * (τ : ℂ) ^ 2‖ ≤ M * |τ| ^ 3 := by
    intro τ hτ
    have := hT τ hτ
    rw [h0, h1, zero_mul, sub_zero] at this
    exact this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM2
  have him : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → |bc.im| ≤ M * τ := by
    intro τ hτ0 hτ1
    have e1 := hR τ (by rw [abs_of_pos hτ0]; exact hτ1)
    have e2 := hR (-τ) (by rw [abs_neg, abs_of_pos hτ0]; exact hτ1)
    rw [abs_of_pos hτ0] at e1
    rw [abs_neg, abs_of_pos hτ0] at e2
    have hk : (bc - starRingEnd ℂ bc) * (τ : ℂ) ^ 2 =
        starRingEnd ℂ (F τ - 1 - bc * (τ : ℂ) ^ 2) - (F (-τ) - 1 - bc * ((-τ : ℝ) : ℂ) ^ 2) := by
      rw [hconj τ]
      simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_neg, neg_sq]
      ring
    have hn : ‖(bc - starRingEnd ℂ bc) * (τ : ℂ) ^ 2‖ ≤ 2 * (M * τ ^ 3) := by
      rw [hk]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_conj]
      linarith
    have hbim : bc - starRingEnd ℂ bc = ((2 * bc.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hbim, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hτ0, mul_one, abs_mul, abs_two] at hn
    have hτ2 : 0 < τ ^ 2 := by positivity
    have h5 : 2 * |bc.im| * τ ^ 2 ≤ 2 * (M * τ) * τ ^ 2 := by nlinarith only [hn, hτ2]
    have := le_of_mul_le_mul_right h5 hτ2
    linarith only [this]
  have himz : bc.im = 0 := by
    have : |bc.im| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set τ : ℝ := min 1 (ε / (M + 1)) with hτ
      have hτ0 : 0 < τ := lt_min one_pos (by positivity)
      have hτ1 : τ ≤ 1 := min_le_left _ _
      have hτe : τ ≤ ε / (M + 1) := min_le_right _ _
      have h6 := him τ hτ0 hτ1
      have h2 : M * τ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hτe hM0
      have h3 : M * (ε / (M + 1)) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith only [hε, hM0]
      linarith only [h6, h2, h3]
    exact abs_nonpos_iff.mp this
  have hbcr : bc = ((bc.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [himz]
  refine ⟨bc.re, ?_, fun τ hτ => ?_⟩
  · have h1 : |bc.re| ≤ ‖bc‖ := Complex.abs_re_le_norm bc
    have h2 : ‖bc‖ ≤ M / 2 := by
      rw [hbc, norm_div]; simp only [Complex.norm_ofNat]; linarith
    linarith
  · rw [← hbcr]; exact hR τ hτ

/-- info: 'FormalResearch.SignUncertainty.hhatF_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatF_expansion

/-- info: 'FormalResearch.SignUncertainty.hhatSfun_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatSfun_expansion

end FormalResearch.SignUncertainty
