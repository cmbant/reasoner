module

public import FormalResearch.ModularBootstrap.Spin.SpinZFStarBoundary
public import FormalResearch.ModularBootstrap.Spin.SpinZRhpPoisson

/-!
# SPIN-Z: holomorphy and positivity of `FStarHat` on `{Re zeta > 0}` (`spinnotes:K1`(1), `isl:H2`(1))

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.1
(`spinnotes:K1`) item (1), and `spinning_integer_multipliers.tex`, Section `isl:H2`(1)
(`isl:eq-H25`–`isl:eq-H27`):

* `FStarHat_differentiableOn`: `FStarHat` is holomorphic on `{ζ : ℂ | 0 < ζ.re}`, obtained in a
  few lines from `FStar_differentiableOn`, `FStar_bdd`, `FStar_even`, `FStar_conj` via
  `exists_descent`, `zetaB_surj`, and `FStarHat_zetaB`.
* `rhp_poisson_re`: general right-half-plane bounded Poisson representation
  `(Ghat ζ).re = ∫ t : ℝ, poissonKernel (-ζ.im) ζ.re t * (Ghat (-I * t)).re` for every `0 < ζ.re`
  (generalising `rhp_poisson_line` from real `ξ` to complex `ζ`).
* `FStarHat_imag_re_nonneg` / `FStarHat_imag_re_pos`: boundary real part of `FStarHat (-I * t)` is
  `≥ 0` for all `t : ℝ` and `> 0` whenever `|t| ≠ 1`.
* `FStarHat_re_pos`: `0 < (FStarHat ζ).re` for all `ζ` with `0 < ζ.re`, by `rhp_poisson_re`.
* Corollaries on `{0 < Re ζ}`: `norm_exp_neg_FStarHat_lt_one` (`‖exp (-FStarHat ζ)‖ < 1`),
  `one_sub_exp_neg_FStarHat_re_pos` (`0 < (1 - exp (-FStarHat ζ)).re`), and their pullbacks
  `FStar_re_pos` and `norm_exp_neg_FStar_lt_one` on `slitStrip xiStar`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Holomorphy of `FStarHat` on `{Re zeta > 0}` -/

/-- **Holomorphy of `FStarHat` on `{Re zeta > 0}`** (`spinnotes:K1`(1), `isl:H2`(1)):
derived from `FStar_differentiableOn` via `exists_descent`, `zetaB_surj`, and `FStarHat_zetaB`. -/
theorem FStarHat_differentiableOn : DifferentiableOn ℂ FStarHat {ζ : ℂ | 0 < ζ.re} := by
  obtain ⟨C, hC⟩ := FStar_bdd
  obtain ⟨Ghat, hGhat_diff, _, _, hGhat_rel⟩ := exists_descent xiStar_pos FStar_differentiableOn hC
    (fun _ hb => FStar_even hb) (fun _ hb => FStar_conj hb)
  refine hGhat_diff.congr fun ζ hζ => ?_
  obtain ⟨b, hb, rfl⟩ := zetaB_surj xiStar_pos hζ
  rw [FStarHat_zetaB hb, hGhat_rel b hb]

/-! ### General right-half-plane bounded Poisson formula -/

/-- **Right-half-plane Poisson formula for `Re Ghat`** at an arbitrary interior point `0 < ζ.re`,
obtained by rotating `z = i ζ` into `halfPlane_poisson_re`. -/
theorem rhp_poisson_re {Ghat : ℂ → ℂ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re}) {C : ℝ}
    (hC : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ghat ζ‖ ≤ C) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (Ghat ζ).re = ∫ t : ℝ, poissonKernel (-ζ.im) ζ.re t * (Ghat (-Complex.I * (t : ℂ))).re := by
  have hG := rotG_diffContOnCl hc hd
  have hb : ∀ z : ℂ, 0 ≤ z.im → ‖rotG Ghat z‖ ≤ C := fun z hz => hC _ (by simpa using hz)
  set z₀ : ℂ := Complex.I * ζ with hz₀_def
  have hz₀_re : z₀.re = -ζ.im := by simp [hz₀_def]
  have hz₀_im : z₀.im = ζ.re := by simp [hz₀_def]
  have hz₀_pos : 0 < z₀.im := by rwa [hz₀_im]
  have hrot : rotG Ghat z₀ = Ghat ζ := by
    unfold rotG
    rw [hz₀_def, ← mul_assoc]
    simp
  have h := halfPlane_poisson_re hG hb hz₀_pos
  rw [hrot, hz₀_re, hz₀_im] at h
  simpa [rotG] using h

/-! ### Boundary positivity of `Re FStarHat` on the imaginary axis -/

lemma arsinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.arsinh y := by
  unfold Real.arsinh
  have h1 : 1 ≤ √(1 + y ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  exact Real.log_pos (by linarith)

lemma slitX_one_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) : 0 < slitX 1 v := by
  unfold slitX
  refine div_pos ?_ Real.pi_pos
  exact arsinh_pos_of_pos (Real.sqrt_pos.mpr (div_pos (by positivity) (by nlinarith)))

lemma rStar_pos (u : ℝ) : 0 < rStar u := by
  unfold rStar
  refine div_pos ?_ (by positivity)
  have hch : 0 < Real.cosh (π * u) := Real.cosh_pos _
  exact mul_pos two_pos (arsinh_pos_of_pos hch)

lemma FStarHat_imag_re_even (t : ℝ) :
    (FStarHat (-Complex.I * ((-t : ℝ) : ℂ))).re = (FStarHat (-Complex.I * (t : ℂ))).re := by
  have hconj := FStarHat_conj (ζ := -Complex.I * (t : ℂ)) (by simp)
  have heq : starRingEnd ℂ (-Complex.I * (t : ℂ)) = -Complex.I * ((-t : ℝ) : ℂ) := by
    simp
  rw [heq] at hconj
  rw [hconj, Complex.conj_re]

/-- On the imaginary axis away from `±i`, `Re FStarHat (-i t) > 0` (`isl:H2`(1)). -/
theorem FStarHat_imag_re_pos {t : ℝ} (ht : |t| ≠ 1) :
    0 < (FStarHat (-Complex.I * (t : ℂ))).re := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → s ≠ 1 → 0 < (FStarHat (-Complex.I * (s : ℂ))).re := by
    intro s hs0 hs1
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp only [Complex.ofReal_zero, mul_zero, FStarHat_zero, Complex.ofReal_re]
      exact div_pos Real.pi_pos xiStar_pos
    · rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · rw [FStarHat_slit_re hs_pos hlt]
        exact div_pos Real.pi_pos (slitX_one_pos hs_pos hlt)
      · have hs_inv0 : 0 < s⁻¹ := inv_pos.mpr hs_pos
        have hs_inv1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
        have harg : -Complex.I * (s : ℂ) = -Complex.I / ((s⁻¹ : ℝ) : ℂ) := by
          push_cast; rw [div_inv_eq_mul]
        rw [harg, FStarHat_edge_re hs_inv0 hs_inv1]
        exact half_pos (rStar_pos _)
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    exact hnonneg t h ht
  · rw [abs_of_nonpos h] at ht
    have hev := FStarHat_imag_re_even (-t)
    rw [neg_neg] at hev
    rw [hev]
    exact hnonneg (-t) (by linarith) ht

/-- On the entire imaginary axis, `0 ≤ Re FStarHat (-i t)` (`isl:H2`(1)). -/
theorem FStarHat_imag_re_nonneg (t : ℝ) :
    0 ≤ (FStarHat (-Complex.I * (t : ℂ))).re := by
  by_cases ht : |t| = 1
  · rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
    · simp [FStarHat_neg_I]
    · simp [FStarHat_I]
  · exact (FStarHat_imag_re_pos ht).le

/-! ### Strict positivity of `Re FStarHat` and `|q_*| < 1` on `{Re zeta > 0}` -/

/-- **Positivity of `Re FStarHat` on `{Re zeta > 0}`** (`spinnotes:K1`(1), `isl:H2`(1)):
proved from the bounded half-plane Poisson representation `rhp_poisson_re` together with
`FStarHat_imag_re_nonneg` and strict positivity at `t = 0`. -/
theorem FStarHat_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) : 0 < (FStarHat ζ).re := by
  obtain ⟨C, hC⟩ := FStarHat_bdd
  rw [rhp_poisson_re FStarHat_continuousOn FStarHat_differentiableOn hC hζ]
  set f : ℝ → ℝ := fun t => poissonKernel (-ζ.im) ζ.re t * (FStarHat (-Complex.I * (t : ℂ))).re
  have hcont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => FStarHat (-Complex.I * (t : ℂ))) :=
      FStarHat_continuousOn.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
        (fun t => by simp)
    exact (continuous_poissonKernel (-ζ.im) hζ).mul (Complex.continuous_re.comp h1)
  have hint : Integrable f := by
    refine Integrable.mono' ((integrable_poissonKernel (-ζ.im) hζ).mul_const C)
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hζ.le t)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC _ (by simp)))
      (poissonKernel_nonneg hζ.le t)
  have hnonneg : ∀ t : ℝ, 0 ≤ f t := fun t =>
    mul_nonneg (poissonKernel_nonneg hζ.le t) (FStarHat_imag_re_nonneg t)
  have hf0 : f 0 ≠ 0 := by
    have hpk : 0 < poissonKernel (-ζ.im) ζ.re 0 := by
      unfold poissonKernel
      exact div_pos hζ (mul_pos Real.pi_pos (by positivity))
    have hF0 : 0 < (FStarHat (-Complex.I * ((0 : ℝ) : ℂ))).re :=
      FStarHat_imag_re_pos (by norm_num)
    exact (mul_pos hpk hF0).ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hf0

/-- **Corollary (`spinnotes:K1`(1), `isl:H2`(1))**: `|q_*(ζ)| = ‖exp (-FStarHat ζ)‖ < 1` on `{0 < Re ζ}`. -/
theorem norm_exp_neg_FStarHat_lt_one {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖Complex.exp (-FStarHat ζ)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
  linarith [FStarHat_re_pos hζ]

/-- **Corollary (`spinnotes:K1`(1))**: `Re (1 - q_*(ζ)) > 0` on `{0 < Re ζ}`. -/
theorem one_sub_exp_neg_FStarHat_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) :
    0 < (1 - Complex.exp (-FStarHat ζ)).re := by
  rw [Complex.sub_re, Complex.one_re]
  have h1 : (Complex.exp (-FStarHat ζ)).re ≤ ‖Complex.exp (-FStarHat ζ)‖ :=
    Complex.re_le_norm _
  linarith [norm_exp_neg_FStarHat_lt_one hζ]

/-- Pullback to `Omega_{xi_*}`: `0 < (FStar b).re` for `b ∈ slitStrip xiStar` (`isl:H2`(1)). -/
theorem FStar_re_pos {b : ℂ} (hb : b ∈ slitStrip xiStar) : 0 < (FStar b).re := by
  rw [← FStarHat_zetaB hb]
  exact FStarHat_re_pos (zetaB_re_pos xiStar_pos hb)

/-- Pullback to `Omega_{xi_*}`: `‖exp (-FStar b)‖ < 1` for `b ∈ slitStrip xiStar` (`isl:H2`(1)). -/
theorem norm_exp_neg_FStar_lt_one {b : ℂ} (hb : b ∈ slitStrip xiStar) :
    ‖Complex.exp (-FStar b)‖ < 1 := by
  rw [← FStarHat_zetaB hb]
  exact norm_exp_neg_FStarHat_lt_one (zetaB_re_pos xiStar_pos hb)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStarHat_re_pos

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_exp_neg_FStarHat_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_exp_neg_FStarHat_lt_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.one_sub_exp_neg_FStarHat_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.one_sub_exp_neg_FStarHat_re_pos

end FormalResearch.ModularBootstrap.Spin.SpinZ
