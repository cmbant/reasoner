module

public import FormalResearch.Special.AiryCftQArc
public import FormalResearch.SignUncertainty.ShellLaplaceBase

/-!
# Arc Inequality, Cauchy Estimates, and Division Helpers for `ap:finite-exception`

Helper module supporting `FormalResearch.SignUncertainty.AiryFiniteException`:

* `deriv_eq_zero_iff_re_deriv_eq_zero`, `deriv_eq_zero_of_isLocalMax_zero`: real-entire derivative
  criteria.
* `airyClass_circle_integral_le_l1`: `∮_{|u|=s} (‖H(u)‖ / e(u)) |du| ≤ ‖H‖₁` (`ap:thmQ`(1)).
* `norm_cauchyCoeff_le_circle_integral`, `cauchyCoeff_eq_iteratedDeriv`, `entire_eq_taylor_sum`,
  `real_poly_of_real_eval`: Cauchy integral bounds and polynomial extraction for entire functions.
* `entire_div_prod_sub`, `eq_of_mul_prod_sub_eq`, `airyEnv_ofReal_le_one`,
  `integrable_one_add_abs_neg_three_halves`, `norm_aeval_real_poly_le`: division and decay helpers.
-/

@[expose] public section

open Complex Polynomial MeasureTheory Filter Topology Metric Set intervalIntegral
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-! ### Part 1: Real-entire derivative equivalence and arc inequality (`ap:thmQ` (1)) -/

/-- For an entire function that is real on `ℝ`, vanishing of the complex derivative at a real point
is equivalent to vanishing of the real derivative of its real part. -/
lemma deriv_eq_zero_iff_re_deriv_eq_zero {H : ℂ → ℂ} (hHd : Differentiable ℂ H)
    (hHreal : ∀ x : ℝ, (H (x : ℂ)).im = 0) (t : ℝ) :
    deriv H (t : ℂ) = 0 ↔ deriv (fun x : ℝ => (H (x : ℂ)).re) t = 0 := by
  have hd : HasDerivAt H (deriv H (t : ℂ)) (t : ℂ) := (hHd (t : ℂ)).hasDerivAt
  have hre : HasDerivAt (fun x : ℝ => (H (x : ℂ)).re) (deriv H (t : ℂ)).re t :=
    hd.real_of_complex
  have hcomp : HasDerivAt (fun x : ℝ => H (x : ℂ)) (deriv H (t : ℂ)) t := hd.comp_ofReal
  have him_deriv : HasDerivAt (Complex.imCLM ∘ fun x : ℝ => H (x : ℂ))
      (Complex.imCLM (deriv H (t : ℂ))) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hzero_fn : (Complex.imCLM ∘ fun x : ℝ => H (x : ℂ)) = fun _ => (0 : ℝ) := by
    funext x; simp [hHreal x]
  rw [hzero_fn] at him_deriv
  have him0 : (deriv H (t : ℂ)).im = 0 := by
    have h := (hasDerivAt_const t (0 : ℝ)).unique him_deriv
    simpa using h.symm
  rw [hre.deriv]
  constructor
  · intro h0; rw [h0]; simp
  · intro hre0; exact Complex.ext hre0 him0

/-- If `H` is entire, real on `ℝ`, vanishes at a real point `t`, and is nonpositive on a
neighbourhood of `t`, then `deriv H t = 0`. -/
lemma deriv_eq_zero_of_isLocalMax_zero {H : ℂ → ℂ} (hHd : Differentiable ℂ H)
    (hHreal : ∀ x : ℝ, (H (x : ℂ)).im = 0) {t : ℝ}
    (hHt : H (t : ℂ) = 0) (hmax : ∀ᶠ x : ℝ in 𝓝 t, (H (x : ℂ)).re ≤ 0) :
    deriv H (t : ℂ) = 0 := by
  rw [deriv_eq_zero_iff_re_deriv_eq_zero hHd hHreal t]
  have hloc : IsLocalMax (fun x : ℝ => (H (x : ℂ)).re) t := by
    filter_upwards [hmax] with x hx
    simpa [hHt] using hx
  exact hloc.deriv_eq_zero

/-- `f(θ) = ‖H(s e^{iθ})‖ / e(s e^{iθ})` is continuous on `[0, π]` and on `[π, 2π]`, hence
interval-integrable on `[0, 2π]`. -/
lemma intervalIntegrable_norm_div_airyEnv_circle {H : ℂ → ℂ} (hHd : Differentiable ℂ H)
    {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) volume 0 π ∧
    IntervalIntegrable (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) volume π (2 * π) ∧
    IntervalIntegrable (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) volume 0 (2 * π) := by
  set a : ℝ := √s
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs.le
  have hGc : Continuous (fun φ : ℝ => ‖airyQG H (circleMap 0 a φ)‖ / a) :=
    (((airyQ_differentiable_G hHd).continuous.comp (continuous_circleMap 0 a)).norm).div_const a
  have hup : ContinuousOn (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) (Icc 0 π) := by
    have hc : Continuous (fun θ : ℝ => ‖airyQG H (circleMap 0 a ((θ + π) / 2))‖ / a) :=
      hGc.comp ((continuous_id.add (continuous_const (y := π))).div_const 2)
    refine hc.continuousOn.congr ?_
    intro θ hθ
    have hφ : (θ + π) / 2 ∈ Icc (0 : ℝ) π :=
      ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2]⟩
    have hz : 0 ≤ (circleMap 0 a ((θ + π) / 2)).im := FormalResearch.Hardy.circleMap_im_nonneg ha.le hφ
    have hnorm_a : ‖circleMap 0 a ((θ + π) / 2)‖ = a := by
      rw [norm_circleMap_zero, abs_of_pos ha]
    have hu : circleMap 0 s θ = -(circleMap 0 a ((θ + π) / 2)) ^ 2 := by
      have h := circleMap_sq_neg a ((θ + π) / 2)
      rw [ha2, show 2 * ((θ + π) / 2) - π = θ by ring] at h
      exact h
    have hG := airyQ_norm_G H hz
    rw [hnorm_a, ← hu] at hG
    simp only [hG, mul_div_cancel_left₀ _ ha.ne']
  have hlo : ContinuousOn (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) (Icc π (2 * π)) := by
    have hc : Continuous (fun θ : ℝ => ‖airyQG H (circleMap 0 a ((θ - π) / 2))‖ / a) :=
      hGc.comp ((continuous_id.sub (continuous_const (y := π))).div_const 2)
    refine hc.continuousOn.congr ?_
    intro θ hθ
    have hφ : (θ - π) / 2 ∈ Icc (0 : ℝ) π :=
      ⟨by linarith only [hθ.1], by linarith only [hθ.2, Real.pi_pos]⟩
    have hz : 0 ≤ (circleMap 0 a ((θ - π) / 2)).im := FormalResearch.Hardy.circleMap_im_nonneg ha.le hφ
    have hnorm_a : ‖circleMap 0 a ((θ - π) / 2)‖ = a := by
      rw [norm_circleMap_zero, abs_of_pos ha]
    have hu : circleMap 0 s θ = -(circleMap 0 a ((θ - π) / 2)) ^ 2 := by
      have h := circleMap_sq_neg' a ((θ - π) / 2)
      rw [ha2, show 2 * ((θ - π) / 2) + π = θ by ring] at h
      exact h
    have hG := airyQ_norm_G H hz
    rw [hnorm_a, ← hu] at hG
    simp only [hG, mul_div_cancel_left₀ _ ha.ne']
  have hi1 : IntervalIntegrable (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) volume 0 π :=
    hup.intervalIntegrable_of_Icc Real.pi_pos.le
  have hi2 : IntervalIntegrable (fun θ : ℝ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)) volume π (2 * π) :=
    hlo.intervalIntegrable_of_Icc (by linarith only [Real.pi_pos])
  exact ⟨hi1, hi2, hi1.trans hi2⟩

/-- The arc inequality of `ap:thmQ`(1): for `H ∈ 𝒢` and any radius `s > 0`,
`∮_{|u|=s} (‖H(u)‖ / e(u)) |du| ≤ ∫_ℝ ‖H(x)‖ dx`. -/
theorem airyClass_circle_integral_le_l1 {H : ℂ → ℂ} (hH : InAiryClass H) {s : ℝ} (hs : 0 < s) :
    s * ∫ θ in (0 : ℝ)..(2 * π), ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ) ≤
      ∫ x : ℝ, ‖H (x : ℂ)‖ := by
  obtain ⟨hHd, hHi, ⟨C, ν, hC, hHb⟩, -⟩ := hH
  set a : ℝ := √s with ha_def
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs.le
  set f : ℝ → ℝ := fun θ => ‖H (circleMap 0 s θ)‖ / airyEnv (circleMap 0 s θ)
  obtain ⟨hf_i1, hf_i2, -⟩ := intervalIntegrable_norm_div_airyEnv_circle hHd hs
  have hsplit_θ : ∫ θ in (0 : ℝ)..(2 * π), f θ =
      (∫ θ in (0 : ℝ)..π, f θ) + ∫ θ in π..(2 * π), f θ :=
    (intervalIntegral.integral_add_adjacent_intervals hf_i1 hf_i2).symm
  have hnorm_a : ∀ φ : ℝ, ‖circleMap 0 a φ‖ = a := fun φ => by
    rw [norm_circleMap_zero, abs_of_pos ha]
  have hup_eq : ∀ φ ∈ Set.uIcc (π / 2) π,
      f (2 * φ - π) = ‖airyQG H (circleMap 0 a φ)‖ / a := by
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith only [Real.pi_pos])] at hφ
    have hφ0 : φ ∈ Icc (0 : ℝ) π := ⟨by linarith only [hφ.1, Real.pi_pos], hφ.2⟩
    have hz : 0 ≤ (circleMap 0 a φ).im := FormalResearch.Hardy.circleMap_im_nonneg ha.le hφ0
    have hu : circleMap 0 s (2 * φ - π) = -(circleMap 0 a φ) ^ 2 := by
      rw [← ha2]; exact circleMap_sq_neg a φ
    have hG := airyQ_norm_G H hz
    rw [hnorm_a, ← hu] at hG
    dsimp [f]
    rw [hG, mul_div_cancel_left₀ _ ha.ne']
  have hlo_eq : ∀ φ ∈ Set.uIcc (0 : ℝ) (π / 2),
      f (2 * φ + π) = ‖airyQG H (circleMap 0 a φ)‖ / a := by
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith only [Real.pi_pos])] at hφ
    have hφ0 : φ ∈ Icc (0 : ℝ) π := ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩
    have hz : 0 ≤ (circleMap 0 a φ).im := FormalResearch.Hardy.circleMap_im_nonneg ha.le hφ0
    have hu : circleMap 0 s (2 * φ + π) = -(circleMap 0 a φ) ^ 2 := by
      rw [← ha2]; exact circleMap_sq_neg' a φ
    have hG := airyQ_norm_G H hz
    rw [hnorm_a, ← hu] at hG
    dsimp [f]
    rw [hG, mul_div_cancel_left₀ _ ha.ne']
  have hGc : Continuous (fun φ : ℝ => ‖airyQG H (circleMap 0 a φ)‖) :=
    ((airyQ_differentiable_G hHd).continuous.comp (continuous_circleMap 0 a)).norm
  have hI_eq : s * ∫ θ in (0 : ℝ)..(2 * π), f θ =
      2 * (a * ∫ φ in (0 : ℝ)..π, ‖airyQG H (circleMap 0 a φ)‖) := by
    rw [hsplit_θ, integral_upper_unfold, integral_lower_unfold,
      intervalIntegral.integral_congr hup_eq, intervalIntegral.integral_congr hlo_eq,
      intervalIntegral.integral_div, intervalIntegral.integral_div]
    have hsplit_φ : ∫ φ in (0 : ℝ)..π, ‖airyQG H (circleMap 0 a φ)‖ =
        (∫ φ in (0 : ℝ)..(π / 2), ‖airyQG H (circleMap 0 a φ)‖) +
          ∫ φ in (π / 2)..π, ‖airyQG H (circleMap 0 a φ)‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)).symm
    rw [hsplit_φ, ← ha2]
    field_simp [ha.ne']
    ring
  rw [hI_eq]
  have hG_diff : DiffContOnCl ℂ (airyQG H) {z : ℂ | 0 < z.im} :=
    (airyQ_differentiable_G hHd).differentiableOn.diffContOnCl
  obtain ⟨hGi, hGint⟩ := airyQ_boundary hHd hHi
  have hFR := FormalResearch.Hardy.hardy_arc_le_poly hG_diff
    (fun z hz => airyQ_G_growth hC hHb hz) hGi ha
  have hle_tot : ∫ x in Iic (0 : ℝ), ‖H (x : ℂ)‖ ≤ ∫ x : ℝ, ‖H (x : ℂ)‖ :=
    setIntegral_le_integral hHi.norm (Eventually.of_forall fun _ => norm_nonneg _)
  rw [hGint] at hFR
  linarith only [hFR, hle_tot]

/-! ### Part 2: Cauchy integral bound and polynomial extraction -/

/-- Circle-integral bound on the `ℓ`-th Taylor coefficient of an entire function `R`:
`‖(cauchyPowerSeries R 0 s ℓ) (fun _ => 1)‖ ≤ (2π s^{ℓ+1})⁻¹ · s ∫_0^{2π} ‖R(s e^{iθ})‖ dθ`. -/
lemma norm_cauchyCoeff_le_circle_integral {R : ℂ → ℂ}
    {s : ℝ} (hs : 0 < s) (ℓ : ℕ) :
    ‖(cauchyPowerSeries R 0 s ℓ) (fun _ => (1 : ℂ))‖ ≤
      (2 * π * s ^ (ℓ + 1))⁻¹ * (s * ∫ θ in (0 : ℝ)..(2 * π), ‖R (circleMap 0 s θ)‖) := by
  rw [cauchyPowerSeries_apply]
  have hpi : 0 < π := Real.pi_pos
  have h2pi_norm : ‖((2 * ↑π * I : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpi, Complex.norm_I, mul_one]
  rw [smul_eq_mul, norm_mul, h2pi_norm]
  have hint_bound :
      ‖∮ z in C(0, s), ((1 : ℂ) / (z - 0)) ^ ℓ • (z - 0)⁻¹ • R z‖ ≤
        (s ^ (ℓ + 1))⁻¹ * (s * ∫ θ in (0 : ℝ)..(2 * π), ‖R (circleMap 0 s θ)‖) := by
    unfold circleIntegral
    have h1 := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 2 * π)
      (μ := volume) (by linarith only [hpi])
      (f := fun θ : ℝ => deriv (circleMap 0 s) θ •
        (((1 : ℂ) / (circleMap 0 s θ - 0)) ^ ℓ • (circleMap 0 s θ - 0)⁻¹ •
          R (circleMap 0 s θ)))
    refine h1.trans (le_of_eq ?_)
    have hpt : (fun θ : ℝ => ‖deriv (circleMap 0 s) θ •
        (((1 : ℂ) / (circleMap 0 s θ - 0)) ^ ℓ • (circleMap 0 s θ - 0)⁻¹ •
          R (circleMap 0 s θ))‖) =
        fun θ : ℝ => ((s ^ (ℓ + 1))⁻¹ * s) * ‖R (circleMap 0 s θ)‖ := by
      funext θ
      simp only [sub_zero, one_div, smul_eq_mul, norm_mul, norm_pow, norm_inv,
        deriv_circleMap, norm_circleMap_zero, abs_of_pos hs, Complex.norm_I, mul_one]
      rw [pow_succ, mul_inv]
      ring
    rw [hpt, intervalIntegral.integral_const_mul, mul_assoc]
  calc (2 * π)⁻¹ * ‖∮ z in C(0, s), ((1 : ℂ) / (z - 0)) ^ ℓ • (z - 0)⁻¹ • R z‖
      ≤ (2 * π)⁻¹ * ((s ^ (ℓ + 1))⁻¹ * (s * ∫ θ in (0 : ℝ)..(2 * π), ‖R (circleMap 0 s θ)‖)) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = (2 * π * s ^ (ℓ + 1))⁻¹ * (s * ∫ θ in (0 : ℝ)..(2 * π), ‖R (circleMap 0 s θ)‖) := by
        rw [mul_inv, mul_inv]; ring

/-- The `ℓ`-th Taylor coefficient `(cauchyPowerSeries R 0 s ℓ) (fun _ => 1)` equals
`(ℓ! : ℂ)⁻¹ * iteratedDeriv ℓ R 0` for every `s > 0` when `R` is entire. -/
lemma cauchyCoeff_eq_iteratedDeriv {R : ℂ → ℂ} (hRd : Differentiable ℂ R)
    {s : ℝ} (hs : 0 < s) (ℓ : ℕ) :
    (cauchyPowerSeries R 0 s ℓ) (fun _ => (1 : ℂ)) =
      ((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R 0 := by
  let Rnn : NNReal := ⟨s, hs.le⟩
  have hRpos : (0 : NNReal) < Rnn := hs
  have hfps : HasFPowerSeriesOnBall R (cauchyPowerSeries R 0 (Rnn : ℝ)) 0 ⊤ :=
    hRd.hasFPowerSeriesOnBall 0 hRpos
  have hfac := hfps.factorial_smul (1 : ℂ) ℓ
  rw [nsmul_eq_mul] at hfac
  have hiter : (iteratedFDeriv ℂ ℓ R 0) (fun _ => (1 : ℂ)) = iteratedDeriv ℓ R 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter] at hfac
  have hRnn : (Rnn : ℝ) = s := rfl
  rw [hRnn] at hfac
  have hne : (ℓ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  calc (cauchyPowerSeries R 0 s ℓ) (fun _ => (1 : ℂ))
      = ((ℓ.factorial : ℂ))⁻¹ * ((ℓ.factorial : ℂ) * (cauchyPowerSeries R 0 s ℓ) (fun _ => (1 : ℂ))) := by
          field_simp [hne]
    _ = ((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R 0 := by rw [hfac]

/-- An entire function whose iterated derivatives at `0` vanish for all `ℓ ≥ N` equals its
truncated Taylor polynomial of length `N`. -/
lemma entire_eq_taylor_sum {R : ℂ → ℂ} (hRd : Differentiable ℂ R) (N : ℕ)
    (hvan : ∀ ℓ : ℕ, N ≤ ℓ → iteratedDeriv ℓ R 0 = 0) (z : ℂ) :
    R z = ∑ ℓ ∈ Finset.range N, ((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R 0 * z ^ ℓ := by
  have hfps : HasFPowerSeriesOnBall R (cauchyPowerSeries R 0 (1 : ℝ)) 0 ⊤ := by
    simpa using hRd.hasFPowerSeriesOnBall (R := (1 : NNReal)) 0 zero_lt_one
  have hsum := hfps.hasSum (y := z) (by simp)
  rw [zero_add] at hsum
  have hterm : ∀ ℓ : ℕ,
      (cauchyPowerSeries R 0 (1 : ℝ) ℓ) (fun _ => z) =
        ((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R 0 * z ^ ℓ := by
    intro ℓ
    have hsmul : (cauchyPowerSeries R 0 (1 : ℝ) ℓ) (fun _ => z) =
        z ^ ℓ • (cauchyPowerSeries R 0 (1 : ℝ) ℓ) (fun _ => (1 : ℂ)) := by
      have h := (cauchyPowerSeries R 0 (1 : ℝ) ℓ).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
      exact h
    rw [hsmul, smul_eq_mul, cauchyCoeff_eq_iteratedDeriv hRd zero_lt_one ℓ]
    ring
  simp_rw [hterm] at hsum
  have hfin : HasSum (fun ℓ : ℕ => ((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R 0 * z ^ ℓ)
      (∑ ℓ ∈ Finset.range N, ((ℓ.factorial : ℂ))⁻¹ * iteratedDeriv ℓ R 0 * z ^ ℓ) := by
    refine hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_
    have hge : N ≤ ℓ := by
      simpa [Finset.mem_range] using hℓ
    rw [hvan ℓ hge, mul_zero, zero_mul]
  exact hsum.unique hfin

/-- If a complex polynomial evaluates to a real number at every real point, it comes from a real
polynomial of the same degree. -/
lemma real_poly_of_real_eval {P : ℂ[X]} (hreal : ∀ x : ℝ, (P.eval (x : ℂ)).im = 0) :
    ∃ R : ℝ[X], R.natDegree ≤ P.natDegree ∧ ∀ z : ℂ, Polynomial.aeval z R = P.eval z := by
  let Rim : ℝ[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff k).im * Polynomial.X ^ k
  have hRim_eval : ∀ x : ℝ, Rim.eval x = (P.eval (x : ℂ)).im := by
    intro x
    conv_rhs => rw [Polynomial.eval_eq_sum_range]
    rw [Complex.im_sum]
    have hms := map_sum (Polynomial.evalRingHom x)
      (fun k => Polynomial.C (P.coeff k).im * Polynomial.X ^ k) (Finset.range (P.natDegree + 1))
    dsimp [Rim]
    change (Polynomial.evalRingHom x) _ = _
    rw [hms]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Complex.ofReal_pow, Complex.im_mul_ofReal]
  have hRim_zero : Rim = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set ℝ) ⊆ (Rim.roots.toFinset : Set ℝ) := by
      intro x _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        hRim_eval x, hreal x]
    exact hinf ((Rim.roots.toFinset.finite_toSet).subset hsub)
  have hcoeff_im : ∀ k : ℕ, (P.coeff k).im = 0 := by
    intro k
    by_cases hk : k < P.natDegree + 1
    · have h0 : Rim.coeff k = 0 := by rw [hRim_zero]; simp
      have hck : Rim.coeff k = (P.coeff k).im := by
        have hms := map_sum (Polynomial.lcoeff ℝ k)
          (fun j => Polynomial.C (P.coeff j).im * Polynomial.X ^ j) (Finset.range (P.natDegree + 1))
        dsimp [Rim]
        change (Polynomial.lcoeff ℝ k) _ = _
        rw [hms]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (Finset.range (P.natDegree + 1)) k]
        simp [Finset.mem_range.mpr hk]
      linarith only [h0, hck]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
      simp
  let R : ℝ[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff k).re * Polynomial.X ^ k
  refine ⟨R, ?_, fun z => ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkle : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le k).trans hkle)
  · rw [Polynomial.eval_eq_sum_range]
    dsimp [R]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Complex.ext (by simp) (by simp [hcoeff_im k])

/-! ### Part 3: Division by `∏ (t - z)` and integrability helpers -/

/-- Purely analytic division of an entire function by `∏_{t ∈ J} (t - z)` at a finite set of real
zeros `J` (no growth bound required). -/
lemma entire_div_prod_sub (J : Finset ℝ) :
    ∀ {φ : ℂ → ℂ}, Differentiable ℂ φ → (∀ t ∈ J, φ (t : ℂ) = 0) →
      ∃ ψ : ℂ → ℂ, Differentiable ℂ ψ ∧ ∀ z : ℂ, φ z = ψ z * ∏ t ∈ J, ((t : ℂ) - z) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro φ hφ _
    exact ⟨φ, hφ, fun z => by simp⟩
  | insert a S ha ih =>
    intro φ hφ hz
    have hφa : φ (a : ℂ) = 0 := hz a (Finset.mem_insert_self _ _)
    let ψ₁ : ℂ → ℂ := fun z => -dslope φ (a : ℂ) z
    have hψ₁ : Differentiable ℂ ψ₁ := (EntireDiv.differentiable_dslope_entire hφ (a : ℂ)).neg
    have hfac₁ : ∀ z : ℂ, φ z = ψ₁ z * ((a : ℂ) - z) := by
      intro z
      have h := sub_smul_dslope φ (a : ℂ) z
      rw [hφa, sub_zero, smul_eq_mul] at h
      dsimp [ψ₁]
      linear_combination -h
    have hz₁ : ∀ t ∈ S, ψ₁ (t : ℂ) = 0 := by
      intro t ht
      have h := hfac₁ (t : ℂ)
      rw [hz t (Finset.mem_insert_of_mem ht)] at h
      have hne : (a : ℂ) - (t : ℂ) ≠ 0 := by
        intro h0
        have : a = t := by exact_mod_cast sub_eq_zero.mp h0
        exact ha (this ▸ ht)
      exact (mul_eq_zero.mp h.symm).resolve_right hne
    obtain ⟨ψ, hψ, hfac⟩ := ih hψ₁ hz₁
    refine ⟨ψ, hψ, fun z => ?_⟩
    rw [hfac₁ z, hfac z, Finset.prod_insert ha]
    ring

lemma eq_of_mul_prod_sub_eq {J : Finset ℝ} {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z : ℂ, f z * ∏ t ∈ J, ((t : ℂ) - z) = g z * ∏ t ∈ J, ((t : ℂ) - z)) (z : ℂ) :
    f z = g z := by
  have hfin : {w : ℂ | ∏ t ∈ J, ((t : ℂ) - w) = 0}.Finite := by
    refine (J.finite_toSet.image (fun t : ℝ => (t : ℂ))).subset fun w hw => ?_
    obtain ⟨t, ht, h0⟩ := Finset.prod_eq_zero_iff.mp hw
    exact ⟨t, ht, sub_eq_zero.mp h0⟩
  have hdense : Dense {w : ℂ | ∏ t ∈ J, ((t : ℂ) - w) = 0}ᶜ := hfin.countable.dense_compl ℂ
  exact congrFun (Continuous.ext_on hdense hf hg fun w hw => mul_right_cancel₀ hw (hfg w)) z


lemma airyEnv_ofReal_le_one (x : ℝ) : airyEnv (x : ℂ) ≤ 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [at47_env_ofReal_nonneg hx]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx _
      linarith only [this])
  · rw [airyEnv_ofReal_neg hx]

lemma integrable_one_add_abs_neg_three_halves :
    Integrable (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) := by
  have hcont : Continuous (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) :=
    (continuous_const.add continuous_abs).rpow_const fun x =>
      Or.inl (by linarith only [abs_nonneg x] : 0 < 1 + |x|).ne'
  have hpos : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine Integrable.mono' hbase hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith only [hx1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [abs_nonneg x]) _),
      abs_of_pos hx0]
    exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith only [hx1]) (by norm_num)
  have hneg : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (Iio (-1 : ℝ)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (s := Ioi (1 : ℝ))
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext x; simp
    have h := hmp.mpr hpos
    simpa only [hpre, Function.comp_def, abs_neg] using h
  have hmid : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (Icc (-1 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc
  have huniv : (univ : Set ℝ) = Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith only [h1], h2⟩)
      · exact Or.inr (by linarith only [h2])
  rw [← integrableOn_univ, huniv]
  exact (hneg.union hmid).union hpos

lemma norm_aeval_real_poly_le (R : ℝ[X]) (z : ℂ) :
    ‖Polynomial.aeval z R‖ ≤
      (∑ k ∈ Finset.range (R.natDegree + 1), |R.coeff k|) * (1 + ‖z‖) ^ R.natDegree := by
  have heq : Polynomial.aeval z R = airyPQc R z := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; rfl
  rw [heq]
  exact at47_cpoly_norm_le R z


/-- info: 'FormalResearch.SignUncertainty.airyClass_circle_integral_le_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.airyClass_circle_integral_le_l1

end FormalResearch.SignUncertainty
