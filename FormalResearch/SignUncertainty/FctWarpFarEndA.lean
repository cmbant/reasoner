/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.CtOuterTheta3
public import FormalResearch.SignUncertainty.FctTau0Global
public import FormalResearch.SignUncertainty.FctWarpOuterAmpK
public import FormalResearch.SignUncertainty.FctKernelRho
public import FormalResearch.Asymptotics.BinetRemainder

/-!
# Far band `fct:warp-asymp` (4): elementary endpoint bounds (`τ → 0`) for the pieces of the edge phase and amplitude

For small `τ` (the endpoint zone `τ ≤ 2 (cu)^{-4/5}` of the far band) the exact edge amplitude
`a(τ) = e^{B_c(iτ) + v(τ)} W(τ) (1 - L₁ φ_kill/m)` and phase `c Φ_L(τ) - c u τ = -c ∫₀^τ m - (θ_ε(τ) - θ₁τ) + ϑ_D(τ)`
are expanded to the orders needed for the cusp asymptotics:

* `farEnd_binet`: `‖B_c(iτ)‖ ≤ τ/(12c)`;
* `farEnd_theta`: `|θ_ε(τ) - θ₁^ε τ| ≤ C τ³` (`0 ≤ τ ≤ 1`);
* `farEnd_intM`: `|∫₀^τ m| ≤ C τ³` (`0 ≤ τ ≤ 1/8`);
* `farEnd_W`: `|τ^{1/2} W(τ) - π²/12| ≤ C τ²` (`0 < τ ≤ 1/8`), `W = warpAmpScal`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.Asymptotics FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- `‖B_c(iτ)‖ ≤ τ/(12c)` for `c > 0`, `τ ≥ 0` (mean value bound from `‖B_c'‖ ≤ 1/(12c)` on `Re ζ ≤ 0`). -/
lemma farEnd_binet {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖binetDiff c (Complex.I * (τ : ℂ))‖ ≤ τ / (12 * c) := by
  have hdiff : DifferentiableOn ℂ (binetDiff c) {z : ℂ | z.re < 1} := binetDiff_differentiableOn hc
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  let g : ℝ → ℂ := fun t => binetDiff c (Complex.I * (t : ℂ))
  have hg0 : g 0 = 0 := by simp [g, binetDiff]
  have hderiv : ∀ t : ℝ, HasDerivAt g (deriv (binetDiff c) (Complex.I * (t : ℂ)) * Complex.I) t := by
    intro t
    have hre : (Complex.I * (t : ℂ)).re < 1 := by simp
    have hda : DifferentiableAt ℂ (binetDiff c) (Complex.I * (t : ℂ)) :=
      hdiff.differentiableAt (hopen.mem_nhds hre)
    have h1 : HasDerivAt (fun z : ℂ => binetDiff c (Complex.I * z))
        (deriv (binetDiff c) (Complex.I * (t : ℂ)) * Complex.I) (t : ℂ) := by
      have hi : HasDerivAt (fun z : ℂ => Complex.I * z) Complex.I (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul Complex.I
      exact hda.hasDerivAt.comp (t : ℂ) hi
    exact h1.comp_ofReal
  have hbd : ∀ t ∈ Icc (0 : ℝ) τ, ‖deriv (binetDiff c) (Complex.I * (t : ℂ)) * Complex.I‖ ≤ 1 / (12 * c) := by
    intro t _
    have h1 := binetDiff_iteratedDeriv_norm_le hc (ζ := Complex.I * (t : ℂ)) (by simp) (r := 1) le_rfl
    rw [iteratedDeriv_one] at h1
    rw [norm_mul, Complex.norm_I, mul_one]
    simpa using h1
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc (0 : ℝ) τ)
    (fun t _ => (hderiv t).hasDerivWithinAt) hbd (convex_Icc 0 τ) (left_mem_Icc.mpr hτ) (right_mem_Icc.mpr hτ)
  simp only [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hτ] at hmvt
  calc ‖binetDiff c (Complex.I * (τ : ℂ))‖ = ‖g τ‖ := rfl
    _ ≤ 1 / (12 * c) * τ := hmvt
    _ = τ / (12 * c) := by ring

/-- `|θ_ε(τ) - θ₁^ε τ| ≤ C τ³` for `0 ≤ τ ≤ 1`, uniformly in `ε = ±1`. -/
lemma farEnd_theta : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
    |outerTheta ε τ - ctTheta1 ε * τ| ≤ C * τ ^ 3 := by
  obtain ⟨Cp, hCp⟩ := ct_outer_part2_taylor_values (ε := 1) (Or.inl rfl)
  obtain ⟨Cm, hCm⟩ := ct_outer_part2_taylor_values (ε := -1) (Or.inr rfl)
  refine ⟨max (|ctTheta3 1| + |Cp|) (|ctTheta3 (-1)| + |Cm|), by positivity, fun {ε} hε τ hτ0 hτ1 => ?_⟩
  have key : ∀ {θ3 C5 : ℝ}, |outerTheta ε τ - ctTheta1 ε * τ - θ3 * τ ^ 3| ≤ C5 * |τ| ^ 5 →
      |outerTheta ε τ - ctTheta1 ε * τ| ≤ (|θ3| + |C5|) * τ ^ 3 := by
    intro θ3 C5 h
    rw [abs_of_nonneg hτ0] at h
    have h3 : 0 ≤ τ ^ 3 := by positivity
    have h5 : τ ^ 5 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
    have : |outerTheta ε τ - ctTheta1 ε * τ| ≤ |outerTheta ε τ - ctTheta1 ε * τ - θ3 * τ ^ 3| + |θ3 * τ ^ 3| := by
      calc _ = |(outerTheta ε τ - ctTheta1 ε * τ - θ3 * τ ^ 3) + θ3 * τ ^ 3| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_nonneg h3] at this
    have h6 : C5 * τ ^ 5 ≤ |C5| * τ ^ 3 := by
      calc C5 * τ ^ 5 ≤ |C5| * τ ^ 5 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C5| * τ ^ 3 := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    nlinarith only [this, h, h6]
  rcases hε with rfl | rfl
  · exact (key (hCp τ (by rw [abs_of_nonneg hτ0]; exact hτ1))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (key (hCm τ (by rw [abs_of_nonneg hτ0]; exact hτ1))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- `|∫₀^τ m| ≤ B τ³` for `0 ≤ τ ≤ 1/8` (`m = uctM = hankelEdgeM`). -/
lemma farEnd_intM : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 8 →
    |∫ u in (0 : ℝ)..τ, uctM u| ≤ B * τ ^ 3 := by
  obtain ⟨m₀, B₀, hm₀, hmB, hbd⟩ := mQ_bounds
  refine ⟨B₀, by linarith, fun τ hτ0 hτ1 => ?_⟩
  have hint : IntervalIntegrable (fun u : ℝ => B₀ * u ^ 2) volume 0 τ :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le hτ0 (f := uctM) (g := fun u : ℝ => B₀ * u ^ 2)
    (Eventually.of_forall fun u hu => ?_) hint
  · rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h3 : 0 ≤ B₀ * τ ^ 3 := mul_nonneg (by linarith) (pow_nonneg hτ0 3)
    have h4 : B₀ * ((τ ^ (2 + 1) - 0 ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ)) = B₀ * τ ^ 3 / 3 := by
      push_cast; ring
    rw [h4]; linarith
  · have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 / 8 := hu.2.trans hτ1
    rw [uctM_eq_sq_mul_mQ hu0, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (by
      have := (hbd u ⟨hu0.le, hu1⟩).1; linarith))]
    have := (hbd u ⟨hu0.le, hu1⟩).2
    nlinarith only [this, sq_nonneg u]

/-! ### `G(τ) = τ^{1/2} W(τ)` is even and smooth with `G(0) = π²/12` -/

/-- `τ^{1/2} warpAmpScal τ` on `(0, 1/4)`: the smooth even factor. -/
noncomputable def warpG (τ : ℝ) : ℝ :=
  π / Real.sqrt 6 * mQ τ * (mD τ) ^ (-(1 / 2 : ℝ)) * (Real.cosh (π * τ) * uctSincH (π * τ) ^ 2)

lemma warpG_zero : warpG 0 = π ^ 2 / 12 := by
  unfold warpG
  rw [mQ_zero, mD_zero, mul_zero, Real.cosh_zero, uctSincH_zero]
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hs : (π ^ 2 / 6) ^ (-(1 / 2 : ℝ)) = Real.sqrt 6 / π := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
    rw [inv_div]
  rw [hs]
  field_simp

lemma warpG_even {t : ℝ} (ht : |t| < 1 / 4) : warpG (-t) = warpG t := by
  unfold warpG
  rw [mQ_even, mD_even ht, show π * -t = -(π * t) by ring, Real.cosh_neg, uctSincH_neg]

lemma contDiffOn_warpG : ContDiffOn ℝ (⊤ : ℕ∞) warpG (Ioo (-1 / 4) (1 / 4)) := by
  unfold warpG
  have hmD_pos : ∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4), 0 < mD t := fun t ht =>
    mD_pos_of_mem (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => (mD t) ^ (-(1 / 2 : ℝ))) (Ioo (-1 / 4) (1 / 4)) :=
    contDiffOn_mD.rpow_const_of_ne (fun t ht => (hmD_pos t ht).ne')
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.cosh (π * t) * uctSincH (π * t) ^ 2) := by
    have a1 : ContDiff ℝ ω (fun t : ℝ => Real.cosh (π * t)) :=
      Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
    have a2 : ContDiff ℝ ω (fun t : ℝ => uctSincH (π * t)) :=
      contDiff_uctSincH.comp (contDiff_const.mul contDiff_id)
    have := a1.mul (a2.pow 2)
    exact this.of_le le_top
  exact ((contDiffOn_const.mul contDiffOn_mQ).mul h1).mul h2.contDiffOn

/-- Even `C²` functions with `|f''| ≤ M` are `O(t²)` near `0`: `|f t - f 0| ≤ M t²` for `|t| < δ`. -/
lemma even_sub_le {f : ℝ → ℝ} {δ M : ℝ} (hcd : ContDiffOn ℝ 2 f (Ioo (-δ) δ))
    (heven : ∀ t, |t| < δ → f (-t) = f t) (hM : ∀ x, |x| < δ → |deriv (deriv f) x| ≤ M) :
    ∀ t : ℝ, |t| < δ → |f t - f 0| ≤ M * t ^ 2 := by
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have hmem : ∀ x : ℝ, |x| < δ → x ∈ Ioo (-δ) δ := fun x hx => abs_lt.mp hx
  have hd1 : ContDiffOn ℝ 1 (deriv f) (Ioo (-δ) δ) := hcd.deriv_of_isOpen hopen (by norm_num)
  have hfd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hcd.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
  have hfdd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx =>
    ((hd1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
  by_cases hδ : 0 < δ
  swap
  · intro t ht
    exact absurd ht (not_lt.mpr (le_trans (le_of_not_gt hδ) (abs_nonneg t)))
  have hf0 : deriv f 0 = 0 := by
    have hev : (fun x => f (-x)) =ᶠ[𝓝 (0 : ℝ)] f := by
      filter_upwards [Ioo_mem_nhds (show (-δ : ℝ) < 0 by linarith) (show (0 : ℝ) < δ by linarith)] with x hx
      exact heven x (abs_lt.mpr ⟨hx.1, hx.2⟩)
    have h3 := hev.deriv_eq
    rw [deriv_comp_neg] at h3
    simp only [neg_zero] at h3
    linarith
  -- `|f' x| ≤ M |x|`
  have hd1b : ∀ x : ℝ, |x| < δ → |deriv f x| ≤ M * |x| := by
    intro x hx
    have hsub : uIcc 0 x ⊆ Ioo (-δ) δ := fun y hy => hmem y (by
      rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_lt]; constructor <;> linarith [abs_lt.mp hx |>.1, abs_lt.mp hx |>.2]
      · rw [abs_lt]; constructor <;> linarith [abs_lt.mp hx |>.1, abs_lt.mp hx |>.2])
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv f) (s := uIcc 0 x) (C := M)
      (fun y hy => (hfdd y (hsub hy)).hasDerivWithinAt)
      (fun y hy => by
        have := hM y (by
          have := hsub hy
          exact abs_lt.mpr ⟨this.1, this.2⟩)
        simpa using this)
      (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
    exact hmvt
  intro t ht
  have hsub : uIcc 0 t ⊆ Ioo (-δ) δ := fun y hy => hmem y (by
    rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_lt]; constructor <;> linarith [abs_lt.mp ht |>.1, abs_lt.mp ht |>.2]
    · rw [abs_lt]; constructor <;> linarith [abs_lt.mp ht |>.1, abs_lt.mp ht |>.2])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := uIcc 0 t) (C := M * |t|)
    (fun y hy => (hfd y (hsub hy)).hasDerivWithinAt)
    (fun y hy => by
      have hy' : |y| < δ := abs_lt.mpr ⟨(hsub hy).1, (hsub hy).2⟩
      have hyt : |y| ≤ |t| := by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp; linarith))
      rw [Real.norm_eq_abs]
      exact (hd1b y hy').trans (mul_le_mul_of_nonneg_left hyt hM0))
    (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  calc |f t - f 0| = |f t - f 0| := rfl
    _ ≤ M * |t| * |t| := hmvt
    _ = M * t ^ 2 := by rw [mul_assoc, ← pow_two, sq_abs]

/-- `|τ^{1/2} W(τ) - π²/12| ≤ M τ²` for `0 < τ < 1/8` (`W = warpAmpScal`): `W = τ^{-1/2} G` with `G` even and smooth. -/
lemma farEnd_W : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ < 1 / 8 →
    |τ ^ (1 / 2 : ℝ) * warpAmpScal τ - π ^ 2 / 12| ≤ M * τ ^ 2 := by
  have hcd : ContDiffOn ℝ 2 warpG (Ioo (-(1 / 8 : ℝ)) (1 / 8)) := by
    refine (contDiffOn_warpG.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).of_le ?_
    exact WithTop.coe_le_coe.2 le_top
  -- compactness on a slightly smaller interval is not needed: use `Icc (-1/8) (1/8)` inside the `1/4` domain
  have hcd' : ContDiffOn ℝ 2 warpG (Ioo (-(1 / 4 : ℝ)) (1 / 4)) := by
    refine (contDiffOn_warpG.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).of_le ?_
    exact WithTop.coe_le_coe.2 le_top
  have hopen' : IsOpen (Ioo (-(1 / 4 : ℝ)) (1 / 4)) := isOpen_Ioo
  have hd1' : ContDiffOn ℝ 1 (deriv warpG) (Ioo (-(1 / 4 : ℝ)) (1 / 4)) :=
    hcd'.deriv_of_isOpen hopen' (by norm_num)
  have hd2c' : ContinuousOn (deriv (deriv warpG)) (Ioo (-(1 / 4 : ℝ)) (1 / 4)) :=
    (hd1'.deriv_of_isOpen hopen' (m := 0) (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(1 / 8 : ℝ)) (b := 1 / 8)).exists_bound_of_continuousOn
    (hd2c'.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hev : ∀ t : ℝ, |t| < 1 / 8 → warpG (-t) = warpG t := fun t ht => warpG_even (by linarith)
  have hmain := even_sub_le hcd hev (M := M) (fun x hx => by
    have := hM x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
    simpa using this)
  refine ⟨M, hM0, fun τ hτ hτ8 => ?_⟩
  have hτ4 : τ < 1 / 4 := by linarith
  have hW : warpAmpScal τ = τ ^ (-(1 / 2 : ℝ)) * warpG τ := warpAmpScal_eq_Ioc hτ hτ4
  have hmul : τ ^ (1 / 2 : ℝ) * warpAmpScal τ = warpG τ := by
    rw [hW, ← mul_assoc, ← Real.rpow_add hτ]; norm_num
  rw [hmul, ← warpG_zero]
  exact hmain τ (by rw [abs_of_pos hτ]; exact hτ8)


/-- `|τ^{1/2} W_kind(τ) - π²/12| ≤ M τ²` for `0 < τ < 1/8`, for both kernels: `W_CE = W_* ρ` (`warpAmpScalK_ce_eq`) and
`ρ - 1 = O(τ²)` (`rhoCE_abs_sub_one_le`), so `|τ^{1/2} W_CE - π²/12| ≤ (M + π⁴/48) τ²`. The star case is `farEnd_W`. -/
lemma farEnd_WK (kind : StripKernelChoice) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ < 1 / 8 →
    |τ ^ (1 / 2 : ℝ) * warpAmpScalK kind τ - π ^ 2 / 12| ≤ M * τ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := farEnd_W
  cases kind with
  | star => exact ⟨M, hM0, fun τ h1 h2 => by rw [warpAmpScalK_star]; exact hM τ h1 h2⟩
  | ce =>
    refine ⟨M + π ^ 4 / 48, by positivity, fun τ h1 h2 => ?_⟩
    rw [warpAmpScalK_ce_eq h1]
    have hA := hM τ h1 h2
    have hr := rhoCE_abs_sub_one_le τ
    have hr1 := rhoCE_abs_le_one τ
    have key : τ ^ (1 / 2 : ℝ) * (warpAmpScal τ * rhoCE τ) - π ^ 2 / 12 =
        rhoCE τ * (τ ^ (1 / 2 : ℝ) * warpAmpScal τ - π ^ 2 / 12) +
          (rhoCE τ - 1) * (π ^ 2 / 12) := by ring
    rw [key]
    have hB : |(rhoCE τ - 1) * (π ^ 2 / 12)| ≤ π ^ 2 * τ ^ 2 / 4 * (π ^ 2 / 12) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π ^ 2 / 12)]
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    have hC : |rhoCE τ * (τ ^ (1 / 2 : ℝ) * warpAmpScal τ - π ^ 2 / 12)| ≤ M * τ ^ 2 := by
      rw [abs_mul]
      calc |rhoCE τ| * |τ ^ (1 / 2 : ℝ) * warpAmpScal τ - π ^ 2 / 12|
          ≤ 1 * (M * τ ^ 2) := mul_le_mul hr1 hA (abs_nonneg _) zero_le_one
        _ = M * τ ^ 2 := one_mul _
    calc |rhoCE τ * (τ ^ (1 / 2 : ℝ) * warpAmpScal τ - π ^ 2 / 12) + (rhoCE τ - 1) * (π ^ 2 / 12)|
        ≤ |rhoCE τ * (τ ^ (1 / 2 : ℝ) * warpAmpScal τ - π ^ 2 / 12)| +
          |(rhoCE τ - 1) * (π ^ 2 / 12)| := abs_add_le _ _
      _ ≤ M * τ ^ 2 + π ^ 2 * τ ^ 2 / 4 * (π ^ 2 / 12) := add_le_add hC hB
      _ = (M + π ^ 4 / 48) * τ ^ 2 := by ring

/-- info: 'FormalResearch.SignUncertainty.farEnd_WK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farEnd_WK

end FormalResearch.SignUncertainty
