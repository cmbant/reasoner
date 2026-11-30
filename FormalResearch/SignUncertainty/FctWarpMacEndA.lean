/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarEndA

/-!
# Macroscopic band `fct:warp-asymp` (3): second-order endpoint expansions at the cusp

The macroscopic endpoint zone (`u < 1`, `|τ| ≤ 2 r_end`, `r_end ≍ (cu)^{-1} μ^{1/5} ≲ c^{-9/20}`) keeps the amplitude to relative accuracy
`τ³`, so the cusp coefficients of the explicit smooth even factors are needed to second order:

* `even_taylor2`: an even `C⁴` function `f` on `(-δ, δ)` with `|f⁗| ≤ M` satisfies `|f t - f 0 - (f''(0)/2) t²| ≤ M t⁴`;
* `g1Fun τ = √(mD τ / (2 mQ τ))`, so that `√(m'/(2m)) = τ^{-1/2} g1Fun τ` (`m = τ² mQ`, `m' = τ mD`), with
  `g1Fun 0 = 1` and `|g1Fun τ - 1 - b₂ τ²| ≤ M τ⁴` (`macB2 = g1''(0)/2`);
* `intM_cubic`: `|∫₀^τ m - (π²/36) τ³| ≤ B τ⁵` for `0 ≤ τ ≤ 1/8` (from `m = τ² mQ`, `mQ(0) = π²/12`, `mQ` even).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The second derivative of an even smooth function is even. -/
lemma even_deriv_deriv {f : ℝ → ℝ} {δ : ℝ} (hf : ContDiffOn ℝ 3 f (Ioo (-δ) δ))
    (heven : ∀ t, |t| < δ → f (-t) = f t) :
    (∀ t, |t| < δ → deriv f (-t) = -deriv f t) ∧
    (∀ t, |t| < δ → deriv (deriv f) (-t) = deriv (deriv f) t) := by
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have hmem : ∀ x : ℝ, |x| < δ → x ∈ Ioo (-δ) δ := fun x hx => abs_lt.mp hx
  have hd1 : ContDiffOn ℝ 2 (deriv f) (Ioo (-δ) δ) := hf.deriv_of_isOpen hopen (by norm_num)
  have hfd : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)
  have hfdd : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ (deriv f) x := fun x hx =>
    (hd1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)
  have hodd : ∀ t, |t| < δ → deriv f (-t) = -deriv f t := by
    intro t ht
    have hev : (fun x => f (-x)) =ᶠ[𝓝 t] f := by
      filter_upwards [hopen.mem_nhds (hmem t ht)] with x hx
      exact heven x (abs_lt.mpr hx)
    have h3 := hev.deriv_eq
    rw [deriv_comp_neg] at h3
    linarith
  refine ⟨hodd, fun t ht => ?_⟩
  have hev : (fun x => deriv f (-x)) =ᶠ[𝓝 t] fun x => -deriv f x := by
    filter_upwards [hopen.mem_nhds (hmem t ht)] with x hx
    exact hodd x (abs_lt.mpr hx)
  have h3 := hev.deriv_eq
  rw [deriv_comp_neg, deriv.fun_neg] at h3
  linarith

/-- Mean value bound on the segment `[0, t] ⊆ (-δ, δ)`. -/
lemma seg_bound {F F' : ℝ → ℝ} {δ B t : ℝ} (hδ : 0 < δ) (hd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt F (F' x) x)
    (ht : |t| < δ) (hB : ∀ y ∈ uIcc 0 t, |F' y| ≤ B) : |F t - F 0| ≤ B * |t| := by
  have hsub : uIcc 0 t ⊆ Ioo (-δ) δ := fun y hy => by
    rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    · constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := uIcc 0 t) (C := B)
    (fun y hy => (hd y (hsub hy)).hasDerivWithinAt)
    (fun y hy => by simpa [Real.norm_eq_abs] using hB y hy)
    (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa [Real.norm_eq_abs] using hmvt

/-- **Second-order Taylor expansion of an even `C⁴` function**: `|f t - f 0 - (f''(0)/2) t²| ≤ M t⁴` when `|f⁗| ≤ M` on `(-δ, δ)`. -/
lemma even_taylor2 {f : ℝ → ℝ} {δ M : ℝ} (hf : ContDiffOn ℝ 4 f (Ioo (-δ) δ))
    (heven : ∀ t, |t| < δ → f (-t) = f t) (hM : ∀ x, |x| < δ → |deriv (deriv (deriv (deriv f))) x| ≤ M) :
    ∀ t : ℝ, |t| < δ → |f t - f 0 - (deriv (deriv f) 0 / 2) * t ^ 2| ≤ M * t ^ 4 := by
  by_cases hδ : 0 < δ
  swap
  · intro t ht
    exact absurd ht (not_lt.mpr (le_trans (le_of_not_gt hδ) (abs_nonneg t)))
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have hmem : ∀ x : ℝ, |x| < δ → x ∈ Ioo (-δ) δ := fun x hx => abs_lt.mp hx
  have hf3 : ContDiffOn ℝ 3 f (Ioo (-δ) δ) := hf.of_le (by norm_num)
  obtain ⟨hodd, hevd⟩ := even_deriv_deriv hf3 heven
  have hd1 : ContDiffOn ℝ 3 (deriv f) (Ioo (-δ) δ) := hf.deriv_of_isOpen hopen (by norm_num)
  have hd2 : ContDiffOn ℝ 2 (deriv (deriv f)) (Ioo (-δ) δ) := hd1.deriv_of_isOpen hopen (by norm_num)
  have hd3 : ContDiffOn ℝ 1 (deriv (deriv (deriv f))) (Ioo (-δ) δ) := hd2.deriv_of_isOpen hopen (by norm_num)
  -- `|f''(s) - f''(0)| ≤ M s²`
  have h2 := even_sub_le (f := deriv (deriv f)) (δ := δ) (M := M) hd2 (fun t ht => hevd t ht) hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simpa using hδ))
  have hdiff : ∀ x ∈ Ioo (-δ) δ, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
  have hdiff1 : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx =>
    ((hd1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
  have h0 : |(0 : ℝ)| < δ := by simpa using hδ
  have hf'0 : deriv f 0 = 0 := by
    have := hodd 0 h0
    rw [neg_zero] at this
    linarith
  set a2 : ℝ := deriv (deriv f) 0 with ha2
  -- `g(s) = f'(s) - f''(0) s`, `|g(s)| ≤ M |s|³`
  have hg : ∀ s : ℝ, |s| < δ → |deriv f s - a2 * s| ≤ M * |s| ^ 3 := by
    intro s hs
    have hd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (fun y => deriv f y - a2 * y) (deriv (deriv f) x - a2) x := fun x hx => by
      have h := (hdiff1 x hx).sub ((hasDerivAt_id x).const_mul a2)
      exact h.congr_deriv (by simp)
    have := seg_bound (F := fun y => deriv f y - a2 * y) (F' := fun x => deriv (deriv f) x - a2) (δ := δ)
      (B := M * s ^ 2) (t := s) hδ hd hs (fun y hy => by
        have hy' : |y| < δ := by
          have := hy
          rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) hs)
          · rw [abs_of_nonpos h2]; linarith [(abs_lt.mp hs).1]
        have hyl : y ^ 2 ≤ s ^ 2 := by
          rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · nlinarith
          · nlinarith
        have := h2 y hy'
        calc |deriv (deriv f) y - a2| ≤ M * y ^ 2 := this
          _ ≤ M * s ^ 2 := mul_le_mul_of_nonneg_left hyl hM0)
    simp only [hf'0, mul_zero, sub_zero] at this
    calc |deriv f s - a2 * s| ≤ M * s ^ 2 * |s| := this
      _ = M * |s| ^ 3 := by rw [← sq_abs s]; ring
  intro t ht
  have hd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (fun y => f y - a2 / 2 * y ^ 2) (deriv f x - a2 * x) x := fun x hx => by
    have h := (hdiff x hx).sub (((hasDerivAt_pow 2 x).const_mul (a2 / 2)))
    exact h.congr_deriv (by simp; ring)
  have := seg_bound (F := fun y => f y - a2 / 2 * y ^ 2) (F' := fun x => deriv f x - a2 * x) (δ := δ)
    (B := M * |t| ^ 3) (t := t) hδ hd ht (fun y hy => by
      have hy' : |y| < δ := by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) ht)
        · rw [abs_of_nonpos h2]; linarith [(abs_lt.mp ht).1]
      have hyl : |y| ≤ |t| := by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      calc |deriv f y - a2 * y| ≤ M * |y| ^ 3 := hg y hy'
        _ ≤ M * |t| ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hyl 3) hM0)
  simp only [mul_zero, zero_pow (two_ne_zero), sub_zero] at this
  calc |f t - f 0 - a2 / 2 * t ^ 2| = |(f t - a2 / 2 * t ^ 2) - f 0| := by ring_nf
    _ ≤ M * |t| ^ 3 * |t| := this
    _ = M * t ^ 4 := by
        have : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        rw [show M * |t| ^ 3 * |t| = M * |t| ^ 4 by ring, this]

/-! ### The smooth even factor `g₁ = √(m'/(2m)) τ^{1/2}` -/

/-- `g₁(τ) = √(mD τ / (2 mQ τ))`: `√(m'/(2m)) = τ^{-1/2} g₁(τ)` for `0 < τ < 1/4`. -/
noncomputable def g1Fun (τ : ℝ) : ℝ := Real.sqrt (mD τ / (2 * mQ τ))

lemma g1Fun_zero : g1Fun 0 = 1 := by
  unfold g1Fun
  rw [mD_zero, mQ_zero]
  have hpi := Real.pi_pos
  rw [show π ^ 2 / 6 / (2 * (π ^ 2 / 12)) = 1 by field_simp; ring, Real.sqrt_one]

lemma g1Fun_even {t : ℝ} (ht : |t| < 1 / 4) : g1Fun (-t) = g1Fun t := by
  unfold g1Fun
  rw [mD_even ht, mQ_even]

lemma contDiffOn_g1Fun : ContDiffOn ℝ (⊤ : ℕ∞) g1Fun (Ioo (-1 / 4) (1 / 4)) := by
  unfold g1Fun
  have hne : ∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4), mD t / (2 * mQ t) ≠ 0 := fun t ht =>
    (div_pos (mD_pos_of_mem (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (mul_pos (by norm_num) (mQ_pos_of_mem (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)))).ne'
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => mD t / (2 * mQ t)) (Ioo (-1 / 4) (1 / 4)) :=
    contDiffOn_mD.div (contDiffOn_const.mul contDiffOn_mQ) (fun t ht =>
      (mul_pos (by norm_num) (mQ_pos_of_mem (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))).ne')
  exact h1.sqrt hne

lemma sqrt_mderiv_div {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ < 1 / 4) :
    Real.sqrt (uctMderiv τ / (2 * uctM τ)) = τ ^ (-(1 / 2 : ℝ)) * g1Fun τ := by
  rw [uctMderiv_eq_mul_mD hτ hτ4, uctM_eq_sq_mul_mQ hτ]
  have hQ := mQ_pos_of_mem (abs_lt.mpr ⟨by linarith, hτ4⟩ : |τ| < 1 / 4)
  have hD := mD_pos_of_mem (abs_lt.mpr ⟨by linarith, hτ4⟩ : |τ| < 1 / 4)
  unfold g1Fun
  rw [show τ * mD τ / (2 * (τ ^ 2 * mQ τ)) = τ⁻¹ * (mD τ / (2 * mQ τ)) by field_simp,
    Real.sqrt_mul (inv_nonneg.mpr hτ.le), Real.sqrt_inv, Real.sqrt_eq_rpow τ, ← Real.rpow_neg hτ.le]

/-- The second Taylor coefficient `b₂ = g₁''(0)/2` of the cusp amplitude. -/
noncomputable def macB2 : ℝ := deriv (deriv g1Fun) 0 / 2

/-- `|g₁(τ) - 1 - b₂ τ²| ≤ M τ⁴` for `|τ| < 1/8`. -/
lemma g1_expansion : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, |τ| < 1 / 8 → |g1Fun τ - 1 - macB2 * τ ^ 2| ≤ M * τ ^ 4 := by
  have hopen' : IsOpen (Ioo (-1 / 4 : ℝ) (1 / 4)) := isOpen_Ioo
  have hcd : ContDiffOn ℝ 4 g1Fun (Ioo (-1 / 4) (1 / 4)) :=
    contDiffOn_g1Fun.of_le (WithTop.coe_le_coe.2 le_top)
  have hd1 : ContDiffOn ℝ 3 (deriv g1Fun) (Ioo (-1 / 4) (1 / 4)) := hcd.deriv_of_isOpen hopen' (by norm_num)
  have hd2 : ContDiffOn ℝ 2 (deriv (deriv g1Fun)) (Ioo (-1 / 4) (1 / 4)) := hd1.deriv_of_isOpen hopen' (by norm_num)
  have hd3 : ContDiffOn ℝ 1 (deriv (deriv (deriv g1Fun))) (Ioo (-1 / 4) (1 / 4)) := hd2.deriv_of_isOpen hopen' (by norm_num)
  have hd4 : ContDiffOn ℝ 0 (deriv (deriv (deriv (deriv g1Fun)))) (Ioo (-1 / 4) (1 / 4)) :=
    hd3.deriv_of_isOpen hopen' (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(1 / 8 : ℝ)) (b := 1 / 8)).exists_bound_of_continuousOn
    (hd4.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨M, hM0, fun τ hτ => ?_⟩
  have h := even_taylor2 (f := g1Fun) (δ := 1 / 8) (M := M)
    (hcd.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun t ht => g1Fun_even (by linarith)) (fun x hx => by
      have := hM x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
      simpa using this) τ hτ
  rw [g1Fun_zero] at h
  unfold macB2
  exact h

/-! ### The cubic cusp phase `∫₀^τ m = (π²/36) τ³ + O(τ⁵)` -/

/-- `|∫₀^τ m - (π²/36) τ³| ≤ B τ⁵` for `0 ≤ τ ≤ 1/8`. -/
lemma intM_cubic : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 8 →
    |(∫ u in (0 : ℝ)..τ, uctM u) - (π ^ 2 / 36) * τ ^ 3| ≤ B * τ ^ 5 := by
  have hopen' : IsOpen (Ioo (-1 / 4 : ℝ) (1 / 4)) := isOpen_Ioo
  have hcd : ContDiffOn ℝ 2 mQ (Ioo (-1 / 4) (1 / 4)) := contDiffOn_mQ.of_le (WithTop.coe_le_coe.2 le_top)
  have hd1 : ContDiffOn ℝ 1 (deriv mQ) (Ioo (-1 / 4) (1 / 4)) := hcd.deriv_of_isOpen hopen' (by norm_num)
  have hd2 : ContDiffOn ℝ 0 (deriv (deriv mQ)) (Ioo (-1 / 4) (1 / 4)) := hd1.deriv_of_isOpen hopen' (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(3 / 16 : ℝ)) (b := 3 / 16)).exists_bound_of_continuousOn
    (hd2.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hQ := even_sub_le (f := mQ) (δ := 3 / 16) (M := M)
    (hcd.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun t ht => mQ_even t)
    (fun x hx => by
      have := hM x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
      simpa using this)
  obtain ⟨m₀, B₀, hm₀, hmB, hbd⟩ := mQ_bounds
  refine ⟨M / 5, by positivity, fun τ hτ0 hτ1 => ?_⟩
  have hintm : IntervalIntegrable uctM volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0]
    refine (integrableOn_const (C := B₀ * τ ^ 2) (by simp)).mono' ?_ ?_
    · exact (uctM_continuousOn.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      have hu1 : u ≤ 1 / 8 := hu.2.trans hτ1
      rw [uctM_eq_sq_mul_mQ hu.1, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (by
        have := (hbd u ⟨hu.1.le, hu1⟩).1; linarith))]
      have h2 := (hbd u ⟨hu.1.le, hu1⟩).2
      have hu2 : u ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hu.1.le hu.2 2
      have hB0 : 0 ≤ B₀ := by linarith
      calc u ^ 2 * mQ u ≤ u ^ 2 * B₀ := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
        _ = B₀ * u ^ 2 := by ring
        _ ≤ B₀ * τ ^ 2 := mul_le_mul_of_nonneg_left hu2 hB0
  have hint2 : IntervalIntegrable (fun u : ℝ => (π ^ 2 / 12) * u ^ 2) volume 0 τ :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hsub : (∫ u in (0 : ℝ)..τ, uctM u) - (π ^ 2 / 36) * τ ^ 3 =
      ∫ u in (0 : ℝ)..τ, (uctM u - (π ^ 2 / 12) * u ^ 2) := by
    rw [intervalIntegral.integral_sub hintm hint2, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  rw [hsub]
  have hint3 : IntervalIntegrable (fun u : ℝ => M * u ^ 4) volume 0 τ :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le hτ0 (f := fun u => uctM u - (π ^ 2 / 12) * u ^ 2)
    (g := fun u : ℝ => M * u ^ 4) (Eventually.of_forall fun u hu => ?_) hint3
  · rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    nlinarith only [hM0, pow_nonneg hτ0 5]
  · have hu0 : 0 < u := hu.1
    have hu1 : u < 3 / 16 := lt_of_le_of_lt hu.2 (lt_of_le_of_lt hτ1 (by norm_num))
    have h1 := hQ u (by rw [abs_of_pos hu0]; exact hu1)
    rw [uctM_eq_sq_mul_mQ hu0, Real.norm_eq_abs, show u ^ 2 * mQ u - π ^ 2 / 12 * u ^ 2 = u ^ 2 * (mQ u - mQ 0) by
      rw [mQ_zero]; ring, abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc u ^ 2 * |mQ u - mQ 0| ≤ u ^ 2 * (M * u ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      _ = M * u ^ 4 := by ring

/-- info: 'FormalResearch.SignUncertainty.g1_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g1_expansion

/-- info: 'FormalResearch.SignUncertainty.intM_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intM_cubic

end FormalResearch.SignUncertainty
