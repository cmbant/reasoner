module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZUOrig
public import FormalResearch.ModularBootstrap.Spin.SpinZF3FarStrip
public import FormalResearch.ModularBootstrap.Spin.SpinZF3Interior

/-!
# SPIN-Z Part L (L3a, part 2b): Comparison `U^{(b_t)} < U^{(0)}` on `slitStrip 0`

Paper II, `spinning_integer_poincare.tex`, Section `isl:F3`(1), and `SPINZ_PARTL_PLAN.md`
Section 5.

When `b_t > 0`, `Δ ≥ 0`, and `C_1(b_t, Δ) ≤ 0`, the interior negativity theorem
`uOrig_add_spinL_neg` (`isl:F3`(2)) gives `U_orig^{(b_t)}(t) + L_Δ(t) < 0` for `t ∈ (-b_t, b_t)`.
Applying the damped half-strip Poisson inequality `halfStrip_re_le_poisson` to
`G(b) = uOrigB bt Δ b - uOrigZeroB Δ b` on `spinZUpperHalfStrip = {0 < Im b < 1/2}` yields
`uOrig bt Δ b < uOrigZero Δ b` on `spinZUpperHalfStrip`, and hence on all of `slitStrip 0`
by conjugate reflection (`uOrig_conj`, `uOrigZero_conj`).

In particular, on the imaginary axis `b = i y` (`0 < y < 1/2`),
`uOrig bt Δ (i y) < uOrigZero Δ (i y)` and `-12 * uOrigZero Δ (i y) < -12 * uOrig bt Δ (i y)`.
-/

@[expose] public section

open Real Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

private lemma isOpen_slitStrip_compare (bt : ℝ) : IsOpen (slitStrip bt) := by
  have hstrip : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hslit : IsClosed {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
  exact hstrip.inter hslit.isOpen_compl

private lemma uOrig_tendsto_slit_upper_neg {bt Δ x : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hx : x < -bt) :
    Tendsto (uOrig bt Δ) (𝓝[spinZUpperHalfStrip] (x : ℂ)) (𝓝 (-spinL Δ x)) := by
  have hnx : bt < -x := by linarith
  have hlim := uOrig_tendsto_slit_upper hbt hΔ hnx
  have hmaps : Tendsto (fun b : ℂ => -starRingEnd ℂ b)
      (𝓝[spinZUpperHalfStrip] (x : ℂ)) (𝓝[spinZUpperHalfStrip] ((-x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun b : ℂ => -starRingEnd ℂ b) := continuous_neg.comp Complex.continuous_conj
      have hval : -starRingEnd ℂ (x : ℂ) = ((-x : ℝ) : ℂ) := by simp
      rw [← hval]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with b hb
      refine ⟨?_, ?_⟩
      · simpa using hb.1
      · simpa using hb.2
  have hcomp := hlim.comp hmaps
  have hL : spinL Δ (-x) = spinL Δ x := by simp [spinL]
  rw [hL] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  dsimp only [Function.comp_def]
  rw [uOrig_neg, uOrig_conj hbt (spinZUpperHalfStrip_subset_slitStrip hb)]

/-- Comparison on the upper half-strip `spinZUpperHalfStrip = {0 < Im b < 1/2}`:
when `b_t > 0`, `Δ ≥ 0`, and `C_1(b_t, Δ) ≤ 0`, `U_orig^{(b_t)}(b) < U_orig^{(0)}(b)`. -/
lemma uOrig_lt_uOrigZero_upper {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    (hC1 : szC1 bt Δ ≤ 0) {b : ℂ} (hb : b ∈ spinZUpperHalfStrip) :
    uOrig bt Δ b < uOrigZero Δ b := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := uOrigZero_linear_growth hΔ
  obtain ⟨_, _, hCbt⟩ := uOrig_linear_growth hbt hΔ
  let G : ℂ → ℂ := fun z => uOrigB bt Δ z - uOrigZeroB Δ z
  let u_real : ℝ → ℝ := fun t => if |t| < bt then uOrig bt Δ (t : ℂ) + spinL Δ t else 0
  let u_edge : ℝ → ℝ := fun _ => 0
  let S_real : Set ℝ := {bt, -bt}
  let S_edge : Set ℝ := ∅
  have hG_diff : DifferentiableOn ℂ G spinZUpperHalfStrip :=
    ((uOrigB_differentiableOn hbt hΔ).mono spinZUpperHalfStrip_subset_slitStrip).sub
      (uOrigZeroB_differentiableOn hΔ)
  have hG_growth : ∀ z ∈ spinZUpperHalfStrip, (G z).re ≤ C₀ * (1 + |z.re|) := by
    intro z hz
    have h1 := (hCbt z (spinZUpperHalfStrip_subset_slitStrip hz)).2
    have h2 := (hC₀ z hz).1
    have hre : (G z).re = uOrig bt Δ z - uOrigZero Δ z := by
      dsimp [G]
      rw [← uOrigZero_eq_re_of_im_nonneg Δ hz.1.le]
      rfl
    linarith
  have hG_real : ∀ t : ℝ, t ∉ S_real →
      Tendsto (fun z : ℂ => (G z).re) (𝓝[spinZUpperHalfStrip] (t : ℂ)) (𝓝 (u_real t)) := by
    intro t ht
    have ht_ne : |t| ≠ bt := by
      intro h
      rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
      · exact ht (by simp [S_real])
      · exact ht (by simp [S_real])
    have h0_lim := uOrigZero_tendsto_real hΔ (x := t)
    have hbt_lim : Tendsto (uOrig bt Δ) (𝓝[spinZUpperHalfStrip] (t : ℂ))
        (𝓝 (if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t)) := by
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        have ht_slit : (t : ℂ) ∈ slitStrip bt := by
          refine ⟨by simp, ?_⟩
          rintro ⟨_, habs⟩
          simp only [Complex.ofReal_re] at habs
          linarith
        have hc : ContinuousAt (uOrig bt Δ) (t : ℂ) :=
          Complex.continuous_re.continuousAt.comp
            ((uOrigB_differentiableOn hbt hΔ).differentiableAt
              ((isOpen_slitStrip_compare bt).mem_nhds ht_slit)).continuousAt
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · have hnot : ¬ |t| < bt := not_lt.mpr hgt.le
        simp only [hnot, ↓reduceIte]
        rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; subst h0; simp at hgt; linarith) with hneg | hpos
        · rw [abs_of_neg hneg] at hgt
          exact uOrig_tendsto_slit_upper_neg hbt hΔ (by linarith)
        · rw [abs_of_pos hpos] at hgt
          exact uOrig_tendsto_slit_upper hbt hΔ hgt
    have hdiff := hbt_lim.sub h0_lim
    have hval : (if |t| < bt then uOrig bt Δ (t : ℂ) else -spinL Δ t) - (-spinL Δ t) = u_real t := by
      dsimp [u_real]
      split_ifs <;> ring
    rw [hval] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp [G]
    rw [← uOrigZero_eq_re_of_im_nonneg Δ hz.1.le]
    rfl
  have hG_edge : ∀ u : ℝ, u ∉ S_edge →
      Tendsto (fun z : ℂ => (G z).re)
        (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 (u_edge u)) := by
    intro u _
    have h1 := (uOrig_tendsto_edge hbt hΔ (u := u)).mono_left
      (nhdsWithin_mono _ spinZUpperHalfStrip_subset_slitStrip)
    have h2 := uOrigZero_tendsto_edge hΔ (u := u)
    have hdiff := h1.sub h2
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp [G]
    rw [← uOrigZero_eq_re_of_im_nonneg Δ hz.1.le]
    rfl
  obtain ⟨hInt_u, hLe_u⟩ := halfStrip_re_le_poisson hC₀_pos.le
    (Set.toFinite S_real) Set.finite_empty hG_diff hG_growth hG_real hG_edge hb
  set z₀ : ℂ := Complex.I * zetaZero b
  have hz₀_im : 0 < z₀.im := by simpa [z₀] using zetaZero_re_pos hb
  let u_bdy : ℝ → ℝ := fun σ =>
    if |σ| < 1 then u_real (Real.log ((1 + σ) / (1 - σ)) / (2 * π))
    else if 1 < |σ| then u_edge (Real.log ((σ + 1) / (σ - 1)) / (2 * π))
    else 0
  have hu_real_nonpos : ∀ t : ℝ, u_real t ≤ 0 := fun t => by
    dsimp [u_real]
    split_ifs with ht
    · have hev : uOrig bt Δ (t : ℂ) + spinL Δ t = uOrig bt Δ ((|t| : ℝ) : ℂ) + spinL Δ |t| := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Complex.ofReal_neg, uOrig_neg]
          simp [spinL]
      rw [hev]
      exact (uOrig_add_spinL_neg hbt hΔ hC1 (abs_nonneg t) ht).le
    · exact le_rfl
  have hu_bdy_nonpos : ∀ σ : ℝ, u_bdy σ ≤ 0 := fun σ => by
    dsimp [u_bdy, u_edge]
    split_ifs
    · exact hu_real_nonpos _
    · exact le_rfl
    · exact le_rfl
  -- Strict negativity on `Ioo 0 σ₁` where `σ₁ = tanh(π * (bt / 2)) ∈ (0, 1)`
  set σ₁ : ℝ := Real.tanh (π * (bt / 2))
  have hσ₁_pos : 0 < σ₁ := by
    dsimp [σ₁]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have hσ₁_lt : σ₁ < 1 := by
    dsimp [σ₁]
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    have hsq : Real.sinh (π * (bt / 2)) ^ 2 < Real.cosh (π * (bt / 2)) ^ 2 := by
      rw [Real.cosh_sq]; linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity)),
      Real.sqrt_sq (Real.cosh_pos _).le] at this
  -- Uniform negative upper bound `-m < 0` on `Icc 0 (bt / 2)`
  have hf_cont : ContinuousOn (fun t : ℝ => uOrig bt Δ (t : ℂ) + spinL Δ t) (Icc 0 (bt / 2)) := by
    have h1 : ContinuousOn (fun t : ℝ => uOrig bt Δ (t : ℂ)) (Icc 0 (bt / 2)) :=
      (continuousOn_uOrig_real hbt hΔ).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : Continuous (spinL Δ) := by unfold spinL; fun_prop
    exact h1.add h2.continuousOn
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, by linarith⟩⟩ hf_cont
  set m : ℝ := -(uOrig bt Δ (t_max : ℂ) + spinL Δ t_max)
  have hm_pos : 0 < m := by
    dsimp [m]
    linarith [uOrig_add_spinL_neg hbt hΔ hC1 ht_max.1 (by linarith [ht_max.2] : t_max < bt)]
  have hu_bdy_neg : ∀ σ ∈ Ioo 0 σ₁, u_bdy σ ≤ -m := by
    intro σ hσ
    have hσ_abs : |σ| < 1 := by rw [abs_of_pos hσ.1]; exact hσ.2.trans hσ₁_lt
    set t : ℝ := Real.log ((1 + σ) / (1 - σ)) / (2 * π)
    have h1mσ : 0 < 1 - σ := by linarith [hσ.2.trans hσ₁_lt]
    have h1pσ : 0 < 1 + σ := by linarith [hσ.1]
    have ht_pos : 0 < t := by
      dsimp [t]
      refine div_pos (Real.log_pos ?_) (by positivity)
      rw [one_lt_div h1mσ]; linarith [hσ.1]
    have ht_le : t ≤ bt / 2 := by
      have hquot_lt : (1 + σ) / (1 - σ) < (1 + σ₁) / (1 - σ₁) := by
        have h1mσ₁ : 0 < 1 - σ₁ := by linarith
        rw [div_lt_div_iff₀ h1mσ h1mσ₁]
        nlinarith [hσ.2]
      have hσ₁_val : (1 + σ₁) / (1 - σ₁) = Real.exp (2 * π * (bt / 2)) := by
        dsimp [σ₁]
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        set e := Real.exp (π * (bt / 2))
        have he : e ≠ 0 := (Real.exp_pos _).ne'
        have hsum_ne : e + e⁻¹ ≠ 0 := by positivity
        have h2 : e ^ 2 = Real.exp (2 * π * (bt / 2)) := by
          dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [← h2]
        have heinv : (e + e⁻¹) / 2 ≠ 0 := by positivity
        have h1m : 1 - (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = 2 * e⁻¹ / (e + e⁻¹) := by
          field_simp [he, hsum_ne, heinv]; ring
        have h1p : 1 + (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = 2 * e / (e + e⁻¹) := by
          field_simp [he, hsum_ne, heinv]; ring
        rw [h1p, h1m]
        field_simp [he, hsum_ne]
      have hlog_lt : Real.log ((1 + σ) / (1 - σ)) < 2 * π * (bt / 2) := by
        have h1 := Real.log_lt_log (div_pos h1pσ h1mσ) hquot_lt
        rwa [hσ₁_val, Real.log_exp] at h1
      dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have ht_abs : |t| < bt := by rw [abs_of_pos ht_pos]; linarith
    have hu_eq : u_bdy σ = uOrig bt Δ (t : ℂ) + spinL Δ t := by
      dsimp [u_bdy, u_real]
      simp only [hσ_abs, ↓reduceIte]
      change (if |t| < bt then uOrig bt Δ (t : ℂ) + spinL Δ t else 0) = _
      simp only [ht_abs, ↓reduceIte]
    rw [hu_eq]
    have hle : uOrig bt Δ (t : ℂ) + spinL Δ t ≤ uOrig bt Δ (t_max : ℂ) + spinL Δ t_max :=
      hmax ⟨ht_pos.le, ht_le⟩
    dsimp [m]; linarith
  -- Conclude `∫ σ, u_bdy σ * poissonKernel z₀.re z₀.im σ < 0`
  have hint_neg : ∫ σ : ℝ, u_bdy σ * poissonKernel z₀.re z₀.im σ < 0 := by
    have h1 : ∫ σ : ℝ, u_bdy σ * poissonKernel z₀.re z₀.im σ ≤
        ∫ σ in Ioo 0 σ₁, u_bdy σ * poissonKernel z₀.re z₀.im σ := by
      have hneg_ge : ∫ σ in Ioo 0 σ₁, -(u_bdy σ * poissonKernel z₀.re z₀.im σ) ≤
          ∫ σ : ℝ, -(u_bdy σ * poissonKernel z₀.re z₀.im σ) := by
        conv_rhs => rw [← setIntegral_univ]
        refine setIntegral_mono_set
          (show IntegrableOn (fun σ => -(u_bdy σ * poissonKernel z₀.re z₀.im σ)) univ volume
            from hInt_u.neg.integrableOn)
          (Eventually.of_forall fun σ =>
            neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hu_bdy_nonpos σ)
              (poissonKernel_nonneg hz₀_im.le σ)))
          (Eventually.of_forall fun _ _ => mem_univ _)
      rw [integral_neg, integral_neg] at hneg_ge
      linarith
    have h2 : ∫ σ in Ioo 0 σ₁, u_bdy σ * poissonKernel z₀.re z₀.im σ ≤
        ∫ σ in Ioo 0 σ₁, (-m) * poissonKernel z₀.re z₀.im σ := by
      refine setIntegral_mono_on hInt_u.integrableOn
        ((integrable_poissonKernel z₀.re hz₀_im).integrableOn.const_mul _)
        measurableSet_Ioo fun σ hσ =>
          mul_le_mul_of_nonneg_right (hu_bdy_neg σ hσ) (poissonKernel_nonneg hz₀_im.le σ)
    have hpk_pos : 0 < ∫ σ in Ioo 0 σ₁, poissonKernel z₀.re z₀.im σ := by
      have hcont : ContinuousOn (poissonKernel z₀.re z₀.im) (Icc 0 σ₁) :=
        (continuous_poissonKernel z₀.re hz₀_im).continuousOn
      obtain ⟨σ0, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hσ₁_pos.le⟩⟩ hcont
      have hmin_pos : 0 < poissonKernel z₀.re z₀.im σ0 := poissonKernel_pos hz₀_im σ0
      have hconst_int : IntegrableOn (fun _ : ℝ => poissonKernel z₀.re z₀.im σ0) (Ioo 0 σ₁) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hle := setIntegral_mono_on hconst_int (integrable_poissonKernel z₀.re hz₀_im).integrableOn
        measurableSet_Ioo fun σ hσ => hmin (Ioo_subset_Icc_self hσ)
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hσ₁_pos.le, sub_zero, smul_eq_mul] at hle
      have hpos_prod : 0 < σ₁ * poissonKernel z₀.re z₀.im σ0 := mul_pos hσ₁_pos hmin_pos
      linarith
    rw [integral_const_mul] at h2
    nlinarith
  have hGb : (G b).re = uOrig bt Δ b - uOrigZero Δ b := by
    dsimp [G]
    rw [← uOrigZero_eq_re_of_im_nonneg Δ hb.1.le]
    rfl
  linarith

/-- **`isl:F3`(1), comparison `U^{(b_t)} < U^{(0)}`**: for `b_t > 0`, `Δ ≥ 0`, and
`C_1(b_t, Δ) ≤ 0`, `U_orig^{(b_t)}(b) < U_orig^{(0)}(b)` everywhere on `slitStrip 0`
(`{|Im b| < 1/2} \ ℝ`). -/
theorem uOrig_lt_uOrigZero {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hC1 : szC1 bt Δ ≤ 0)
    {b : ℂ} (hb : b ∈ slitStrip 0) :
    uOrig bt Δ b < uOrigZero Δ b := by
  have him_ne : b.im ≠ 0 := by
    intro him0
    exact hb.2 ⟨him0, abs_nonneg b.re⟩
  rcases lt_or_gt_of_ne him_ne with hneg | hpos
  · have hb_conj : starRingEnd ℂ b ∈ spinZUpperHalfStrip := by
      refine ⟨by simpa using hneg, ?_⟩
      have habs := hb.1
      rw [abs_of_neg hneg] at habs
      simpa using habs
    have hb_slit : b ∈ slitStrip bt := by
      refine ⟨hb.1, ?_⟩
      rintro ⟨h0, _⟩
      exact him_ne h0
    rw [← uOrig_conj hbt hb_slit, ← uOrigZero_conj Δ him_ne]
    exact uOrig_lt_uOrigZero_upper hbt hΔ hC1 hb_conj
  · have hb_upper : b ∈ spinZUpperHalfStrip := by
      refine ⟨hpos, ?_⟩
      have habs := hb.1
      rwa [abs_of_pos hpos] at habs
    exact uOrig_lt_uOrigZero_upper hbt hΔ hC1 hb_upper

/-- **`isl:F3`(1), imaginary-axis comparison**: for `b_t > 0`, `Δ ≥ 0`, `C_1(b_t, Δ) ≤ 0`, and
`y ∈ (0, 1/2)`, `-12 * U_orig^{(0)}(i y) < -12 * U_orig^{(b_t)}(i y)`. -/
theorem neg_twelve_uOrig_imag_gt {bt Δ y : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hC1 : szC1 bt Δ ≤ 0)
    (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    -12 * uOrigZero Δ ((y : ℂ) * Complex.I) < -12 * uOrig bt Δ ((y : ℂ) * Complex.I) := by
  have hmem : (y : ℂ) * Complex.I ∈ slitStrip 0 := by
    refine ⟨?_, ?_⟩
    · simp [abs_of_pos hy0]; linarith
    · rintro ⟨him, _⟩; simp at him; linarith
  have hlt := uOrig_lt_uOrigZero hbt hΔ hC1 hmem
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_lt_uOrigZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrig_lt_uOrigZero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.neg_twelve_uOrig_imag_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_twelve_uOrig_imag_gt

end FormalResearch.ModularBootstrap.Spin.SpinZ
