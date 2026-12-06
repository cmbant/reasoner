module

public import FormalResearch.CohnElkies.CohnElkiesRadius
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import all FormalResearch.CohnElkies.CohnElkiesRadius

/-!
# `lem:ce-schwartz` for compact `X` (Paper I, `ce_radius.tex`)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `lem:ce-schwartz`: Schwartz smoothing of a continuous
Cohn-Elkies pair at strict signs on a compact set `X` (for instance a finite union of spheres), with radius
increase `η₀` and radiality preserved.

* `radialMollifier d η`: a normalised smooth radial bump supported in the ball of radius `η` (Mathlib's
  `ContDiffBump` is not provably radial, so the radial bump is built from `Real.smoothTransition (2 (1 - ‖x‖²/η²))`).
* `gDamp`, `psiMol`, `hMol`: `h e^{-πη|·|²}`, `φ_η * φ_η`, and `h_η = (h e^{-πη|·|²}) * ψ_η`, with the properties
  of the paper's proof: Schwartz (`hMol_schwartz`), `ĥ_η = (...) ≥ 0` (`hMol_ft_nonneg`), `h_η ≤ 0` for
  `‖x‖ ≥ r + 2η` (`hMol_nonpos`), radial if `h` is (`hMol_radial`), `ĥ_η(0) → h(0)` (`hMol_ft_zero_tendsto`),
  `h_η → h` uniformly on balls (`hMol_uniform`) and strict negativity on `X` after a dilation by `μ → 1`
  (`hMol_neg_on_compact`).
* `ce_schwartz_smoothing`: the lemma. It replaces the radius-only `ce_mollify_approx` (`X = ∅`); the private
  helper lemmas of `CohnElkiesRadius.lean` are used through `import all`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap Convolution ContDiff

namespace FormalResearch.SignUncertainty

open FormalResearch.CohnElkies

/-! ### A radial smooth bump -/

/-- Unnormalised radial bump: a smooth function of `‖x‖²`, equal to `1` on `‖x‖² ≤ η²/2`, positive exactly on
the open ball of radius `η`. -/
noncomputable def radialBumpRaw (d : ℕ) (η : ℝ) (x : Euc d) : ℝ :=
  Real.smoothTransition (2 * (1 - ‖x‖ ^ 2 / η ^ 2))

/-- Normalised radial bump of integral one supported in the closed ball of radius `η`. -/
noncomputable def radialMollifier (d : ℕ) (η : ℝ) (x : Euc d) : ℝ :=
  (∫ y : Euc d, radialBumpRaw d η y)⁻¹ * radialBumpRaw d η x

lemma radialBumpRaw_contDiff (d : ℕ) (η : ℝ) : ContDiff ℝ ∞ (radialBumpRaw d η) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)))

lemma radialBumpRaw_nonneg (d : ℕ) (η : ℝ) (x : Euc d) : 0 ≤ radialBumpRaw d η x :=
  Real.smoothTransition.nonneg _

lemma radialBumpRaw_eq_zero {d : ℕ} {η : ℝ} (hη : 0 < η) {x : Euc d} (hx : η ≤ ‖x‖) :
    radialBumpRaw d η x = 0 := by
  unfold radialBumpRaw
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : η ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hη.le hx 2
  have h2 : 1 ≤ ‖x‖ ^ 2 / η ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma radialBumpRaw_zero (d : ℕ) (η : ℝ) : radialBumpRaw d η 0 = 1 := by
  unfold radialBumpRaw
  exact Real.smoothTransition.one_of_one_le (by simp)

lemma radialBumpRaw_support {d : ℕ} {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (radialBumpRaw d η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc d) η) fun x hx => by
    by_contra hxn
    have : η < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hxn
    exact hx (radialBumpRaw_eq_zero hη this.le)

lemma radialBumpRaw_integral_pos {d : ℕ} {η : ℝ} (hη : 0 < η) : 0 < ∫ y : Euc d, radialBumpRaw d η y :=
  (radialBumpRaw_contDiff d η).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (radialBumpRaw_support hη) (radialBumpRaw_nonneg d η) (x := 0)
    (by rw [radialBumpRaw_zero d η]; exact one_ne_zero)

/-- The properties of `radialMollifier` used below. -/
structure RadialMollifierProps (d : ℕ) (η : ℝ) (φ : Euc d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  compactSupport : HasCompactSupport φ
  nonneg : ∀ x, 0 ≤ φ x
  integral_one : ∫ x : Euc d, φ x = 1
  ball : ∀ x : Euc d, η ≤ ‖x‖ → φ x = 0
  radial : ∀ x y : Euc d, ‖x‖ = ‖y‖ → φ x = φ y

lemma radialMollifier_props (d : ℕ) {η : ℝ} (hη : 0 < η) :
    RadialMollifierProps d η (radialMollifier d η) := by
  have hI := radialBumpRaw_integral_pos (d := d) hη
  refine ⟨contDiff_const.mul (radialBumpRaw_contDiff d η), ?_, fun x => ?_, ?_, fun x hx => ?_, ?_⟩
  · exact (radialBumpRaw_support hη).mul_left
  · exact mul_nonneg (inv_nonneg.mpr hI.le) (radialBumpRaw_nonneg d η x)
  · unfold radialMollifier
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne']
  · unfold radialMollifier; rw [radialBumpRaw_eq_zero hη hx, mul_zero]
  · intro x y hxy
    unfold radialMollifier radialBumpRaw
    rw [hxy]

/-! ### Radial functions and convolution -/

/-- `f` depends only on `‖x‖`. -/
def IsRadialFn {d : ℕ} (f : Euc d → ℝ) : Prop := ∀ x y : Euc d, ‖x‖ = ‖y‖ → f x = f y

lemma exists_isometry_apply {d : ℕ} {x y : Euc d} (hxy : ‖x‖ = ‖y‖) :
    ∃ e : Euc d ≃ₗᵢ[ℝ] Euc d, e x = y :=
  ⟨Submodule.reflection (ℝ ∙ (x - y))ᗮ, Submodule.reflection_sub hxy⟩

lemma IsRadialFn.convolution {d : ℕ} {f g : Euc d → ℝ} (hf : IsRadialFn f) (hg : IsRadialFn g) :
    IsRadialFn (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) := by
  intro x y hxy
  obtain ⟨e, rfl⟩ := exists_isometry_apply hxy
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun s : Euc d => f s * g (e x - s)))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have h1 : f (e s) = f s := hf _ _ (by simp)
  have h2 : g (e x - e s) = g (x - s) := hg _ _ (by rw [← map_sub, LinearIsometryEquiv.norm_map])
  simp only [h1, h2]

/-! ### The mollified function `h_η = (h e^{-πη|·|²}) * (φ_η * φ_η)` -/

/-- Gaussian damping `h e^{-π η |x|²}`. -/
noncomputable def gDamp {d : ℕ} (h : Euc d → ℝ) (η : ℝ) (x : Euc d) : ℝ :=
  h x * Real.exp (-π * η * ‖x‖ ^ 2)

/-- `ψ_η = φ_η * φ_η` (`φ_η * φ̌_η`, `φ_η` even). -/
noncomputable def psiMol (d : ℕ) (η : ℝ) : Euc d → ℝ :=
  radialMollifier d η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] radialMollifier d η

/-- `h_η = (h e^{-π η |·|²}) * ψ_η`. -/
noncomputable def hMol {d : ℕ} (h : Euc d → ℝ) (η : ℝ) : Euc d → ℝ :=
  gDamp h η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] psiMol d η

section psi

variable {d : ℕ} {η : ℝ}

lemma psiMol_supp (hη : 0 < η) : HasCompactSupport (psiMol d η) :=
  (radialMollifier_props d hη).compactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (radialMollifier_props d hη).compactSupport

lemma psiMol_contDiff (hη : 0 < η) : ContDiff ℝ ∞ (psiMol d η) :=
  (radialMollifier_props d hη).compactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (radialMollifier_props d hη).contDiff
    ((radialMollifier_props d hη).contDiff.continuous.integrable_of_hasCompactSupport
      (radialMollifier_props d hη).compactSupport).locallyIntegrable

lemma psiMol_integrable (hη : 0 < η) : Integrable (psiMol d η) :=
  (psiMol_contDiff hη).continuous.integrable_of_hasCompactSupport (psiMol_supp hη)

lemma psiMol_nonneg (hη : 0 < η) (x : Euc d) : 0 ≤ psiMol d η x :=
  integral_nonneg fun t => mul_nonneg ((radialMollifier_props d hη).nonneg t)
    ((radialMollifier_props d hη).nonneg (x - t))

lemma psiMol_integral (hη : 0 < η) : ∫ x : Euc d, psiMol d η x = 1 := by
  have hint : Integrable (radialMollifier d η) :=
    (radialMollifier_props d hη).contDiff.continuous.integrable_of_hasCompactSupport
      (radialMollifier_props d hη).compactSupport
  unfold psiMol
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hint hint]
  simp [(radialMollifier_props d hη).integral_one]

lemma psiMol_ball (hη : 0 < η) (z : Euc d) (hz : 2 * η ≤ ‖z‖) : psiMol d η z = 0 := by
  have hP := radialMollifier_props d hη
  dsimp [psiMol, convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  change radialMollifier d η t * radialMollifier d η (z - t) = 0
  by_cases ht : η ≤ ‖t‖
  · rw [hP.ball t ht, zero_mul]
  · have hzt : η ≤ ‖z - t‖ := by
      have htri : ‖z‖ ≤ ‖t‖ + ‖z - t‖ := by simpa [sub_add_cancel] using norm_add_le t (z - t)
      linarith
    rw [hP.ball (z - t) hzt, mul_zero]

lemma psiMol_radial (hη : 0 < η) : IsRadialFn (psiMol d η) :=
  IsRadialFn.convolution (radialMollifier_props d hη).radial (radialMollifier_props d hη).radial

end psi

section hmol

variable {d : ℕ} {r : ℝ} {h : Euc d → ℝ}

lemma gDamp_continuous (hc : Continuous h) (η : ℝ) : Continuous (gDamp h η) :=
  hc.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

lemma gDamp_bound (hM : ∀ x : Euc d, |h x| ≤ h 0) (η : ℝ) (x : Euc d) :
    |gDamp h η x| ≤ h 0 * Real.exp (-π * η * ‖x‖ ^ 2) := by
  unfold gDamp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hM x) (Real.exp_pos _).le

lemma gDamp_integrable (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) :
    Integrable (gDamp h η) := by
  have hcont_e : Continuous (fun x : Euc d => Real.exp (-π * η * ‖x‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  refine hadm.integrable.abs.mono' (hadm.continuous.mul hcont_e).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  dsimp [gDamp]
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (sq_nonneg _)))

lemma hMol_schwartz (hadm : IsContinuousL1CEAdmissible d r h) (hM : ∀ x : Euc d, |h x| ≤ h 0)
    {η : ℝ} (hη : 0 < η) : ∃ S : 𝓢(Euc d, ℂ), ∀ x : Euc d, S x = (hMol h η x : ℂ) := by
  let S_R : 𝓢(Euc d, ℝ) :=
    { toFun := hMol h η
      smooth' := (psiMol_supp hη).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        (gDamp_continuous hadm.continuous η).locallyIntegrable (psiMol_contDiff hη)
      decay' := fun k n =>
        convolution_gaussian_bound_decay (gDamp_continuous hadm.continuous η) hadm.origin_pos.le hη
          (gDamp_bound hM η) n ℝ ℝ (ContinuousLinearMap.mul ℝ ℝ) (psiMol d η) (psiMol_supp hη)
          (psiMol_contDiff hη) k }
  exact ⟨S_R.postcompCLM Complex.ofRealCLM, fun x => rfl⟩

private lemma hC_conv_of_real (f₁ f₂ : Euc d → ℝ) (hf₁ : LocallyIntegrable f₁ volume)
    (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂) (x : Euc d) :
    ((f₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f₂) x : ℂ) =
      ((fun t : Euc d => (f₁ t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun t : Euc d => (f₂ t : ℂ))) x := by
  have hex := hf₂s.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf₁ hf₂c x
  rw [convolution_def, convolution_def]
  change Complex.ofRealCLM (∫ t : Euc d, ContinuousLinearMap.mul ℝ ℝ (f₁ t) (f₂ (x - t))) =
    ∫ t : Euc d, (f₁ t : ℂ) * (f₂ (x - t) : ℂ)
  rw [← Complex.ofRealCLM.integral_comp_comm hex.integrable]
  congr 1; ext t; simp

lemma hMol_ft_eq (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) (y : Euc d) :
    𝓕 (fun x : Euc d => (hMol h η x : ℂ)) y =
      𝓕 (fun x : Euc d => (gDamp h η x : ℂ)) y *
        (𝓕 (fun x : Euc d => (radialMollifier d η x : ℂ)) y) ^ 2 := by
  have hP := radialMollifier_props d hη
  have hφ_int : Integrable (radialMollifier d η) :=
    hP.contDiff.continuous.integrable_of_hasCompactSupport hP.compactSupport
  have hgC : Integrable (fun t : Euc d => (gDamp h η t : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (gDamp_integrable hadm hη)
  have hψC : Integrable (fun t : Euc d => (psiMol d η t : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (psiMol_integrable hη)
  have hφC : Integrable (fun t : Euc d => (radialMollifier d η t : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hφ_int
  rw [show (fun x : Euc d => (hMol h η x : ℂ)) =
      (fun t => (gDamp h η t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun t => (psiMol d η t : ℂ)) from
      funext (hC_conv_of_real (gDamp h η) (psiMol d η) (gDamp_continuous hadm.continuous η).locallyIntegrable
        (psiMol_contDiff hη).continuous (psiMol_supp hη)),
    Real.fourier_mul_convolution_eq hgC hψC y,
    show (fun x : Euc d => (psiMol d η x : ℂ)) =
      (fun t => (radialMollifier d η t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        (fun t => (radialMollifier d η t : ℂ)) from
      funext (hC_conv_of_real (radialMollifier d η) (radialMollifier d η) hφ_int.locallyIntegrable
        hP.contDiff.continuous hP.compactSupport),
    Real.fourier_mul_convolution_eq hφC hφC y, sq]

lemma hMol_ft_nonneg (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) (y : Euc d) :
    (𝓕 (fun x : Euc d => (hMol h η x : ℂ)) y).im = 0 ∧
      0 ≤ (𝓕 (fun x : Euc d => (hMol h η x : ℂ)) y).re := by
  have hP := radialMollifier_props d hη
  have hφ_int : Integrable (radialMollifier d η) :=
    hP.contDiff.continuous.integrable_of_hasCompactSupport hP.compactSupport
  have hC_int : Integrable (fun x : Euc d => (h x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hadm.integrable
  have hft_cont : Continuous (𝓕 (fun x : Euc d => (h x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hC_int
  have hφ_real : (𝓕 (fun x : Euc d => (radialMollifier d η x : ℂ)) y).im = 0 := by
    have hconj : star (𝓕 (fun x : Euc d => (radialMollifier d η x : ℂ)) y) =
        𝓕 (fun x : Euc d => (radialMollifier d η x : ℂ)) y := by
      rw [← fourier_comp_neg hφ_int y]
      simp_rw [hP.radial _ _ (norm_neg _)]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hg_nn := fourier_mul_gaussian_nonneg hadm.continuous hadm.integrable hft_cont
    hadm.fourier_nonneg hη y
  rw [hMol_ft_eq hadm hη y]
  have hg_nn' : (𝓕 (fun x : Euc d => (gDamp h η x : ℂ)) y).im = 0 ∧
      0 ≤ (𝓕 (fun x : Euc d => (gDamp h η x : ℂ)) y).re := hg_nn
  set zg := 𝓕 (fun x : Euc d => (gDamp h η x : ℂ)) y
  set zφ := 𝓕 (fun x : Euc d => (radialMollifier d η x : ℂ)) y
  rw [show zg = ((zg.re : ℝ) : ℂ) from Complex.ext rfl hg_nn'.1,
    show zφ = ((zφ.re : ℝ) : ℂ) from Complex.ext rfl hφ_real]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨trivial, mul_nonneg hg_nn'.2 (sq_nonneg _)⟩

lemma hMol_nonpos (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) (x : Euc d)
    (hx : r + 2 * η ≤ ‖x‖) : hMol h η x ≤ 0 := by
  dsimp [hMol]; rw [convolution_def]
  refine integral_nonpos fun y => ?_
  change gDamp h η y * psiMol d η (x - y) ≤ 0
  by_cases hxy : 2 * η ≤ ‖x - y‖
  · rw [psiMol_ball hη (x - y) hxy, mul_zero]
  · rw [not_le] at hxy
    have hy : r ≤ ‖y‖ := by
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa [add_sub_cancel] using norm_add_le y (x - y)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hadm.nonpos_outside y hy) (Real.exp_pos _).le)
      (psiMol_nonneg hη (x - y))

lemma hMol_radial (hrad : IsRadialFn h) {η : ℝ} (hη : 0 < η) : IsRadialFn (hMol h η) := by
  refine IsRadialFn.convolution (fun x y hxy => ?_) (psiMol_radial hη)
  unfold gDamp; rw [hrad x y hxy, hxy]

lemma hMol_continuous (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) :
    Continuous (hMol h η) :=
  ((psiMol_supp hη).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (gDamp_continuous hadm.continuous η).locallyIntegrable (psiMol_contDiff hη)).continuous

lemma hMol_integrable (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) :
    Integrable (hMol h η) :=
  (gDamp_integrable hadm hη).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (psiMol_integrable hη)

/-! #### Local uniform convergence `h_η → h` -/

/-- If `|g_η(y - t) - c| ≤ δ` for `‖t‖ < 2η`, then `|h_η(y) - c| ≤ δ` (`ψ_η` is a probability density
supported in the ball of radius `2η`). -/
lemma hMol_sub_le (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) (y : Euc d) {c δ : ℝ}
    (hδ : ∀ t : Euc d, ‖t‖ < 2 * η → |gDamp h η (y - t) - c| ≤ δ) : |hMol h η y - c| ≤ δ := by
  have hi1 : Integrable (fun t : Euc d => gDamp h η (y - t) * psiMol d η t) :=
    (((gDamp_continuous hadm.continuous η).comp (continuous_const.sub continuous_id)).mul
      (psiMol_contDiff hη).continuous).integrable_of_hasCompactSupport (psiMol_supp hη).mul_left
  have hψi : Integrable (psiMol d η) := psiMol_integrable hη
  have h0_eq : hMol h η y = ∫ t : Euc d, gDamp h η (y - t) * psiMol d η t := by
    dsimp only [hMol]; rw [← convolution_flip, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [ContinuousLinearMap.mul_apply', mul_comm]
  have hdiff : hMol h η y - c = ∫ t : Euc d, (gDamp h η (y - t) - c) * psiMol d η t := by
    rw [h0_eq]
    calc (∫ t : Euc d, gDamp h η (y - t) * psiMol d η t) - c
        = (∫ t : Euc d, gDamp h η (y - t) * psiMol d η t) - (∫ t : Euc d, c * psiMol d η t) := by
          rw [integral_const_mul, psiMol_integral hη, mul_one]
      _ = ∫ t : Euc d, (gDamp h η (y - t) * psiMol d η t - c * psiMol d η t) := by
          rw [integral_sub hi1 (hψi.const_mul _)]
      _ = _ := integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hpt : ∀ t : Euc d, ‖(gDamp h η (y - t) - c) * psiMol d η t‖ ≤ δ * psiMol d η t := fun t => by
    by_cases ht : 2 * η ≤ ‖t‖
    · rw [psiMol_ball hη t ht, mul_zero, norm_zero, mul_zero]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (psiMol_nonneg hη t)]
      exact mul_le_mul_of_nonneg_right (hδ t (not_le.mp ht)) (psiMol_nonneg hη t)
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ t : Euc d, (gDamp h η (y - t) - c) * psiMol d η t‖
      ≤ ∫ t : Euc d, δ * psiMol d η t := norm_integral_le_of_norm_le (hψi.const_mul δ)
        (Eventually.of_forall hpt)
    _ = δ := by rw [integral_const_mul, psiMol_integral hη, mul_one]

/-- `h_η → h` uniformly on every ball, as `η → 0`. -/
lemma hMol_uniform (hadm : IsContinuousL1CEAdmissible d r h) (hM : ∀ x : Euc d, |h x| ≤ h 0)
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ y : Euc d, ‖y‖ ≤ R → |hMol h η y - h y| ≤ ε := by
  have hK : IsCompact (Metric.closedBall (0 : Euc d) (R + 1)) := isCompact_closedBall _ _
  obtain ⟨ρ, hρ, hρK⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hadm.continuous.continuousOn) (ε / 2) (by linarith)
  set B : ℝ := h 0 * π * (R + 1) ^ 2 with hB
  have hB0 : 0 ≤ B := by have := hadm.origin_pos; positivity
  refine ⟨min (min (1 / 2) (ρ / 4)) (ε / (2 * (B + 1))), lt_min (lt_min (by norm_num) (by linarith))
    (by positivity), fun η hη hηle y hy => ?_⟩
  have hη1 : η ≤ 1 / 2 := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : η ≤ ρ / 4 := hηle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη3 : η ≤ ε / (2 * (B + 1)) := hηle.trans (min_le_right _ _)
  refine hMol_sub_le hadm hη y (fun t ht => ?_)
  have hyt : ‖y - t‖ ≤ R + 1 := by
    have : ‖y - t‖ ≤ ‖y‖ + ‖t‖ := norm_sub_le _ _
    linarith
  have h1 : |h (y - t) - h y| < ε / 2 := by
    have := hρK (y - t) (by simpa [Metric.mem_closedBall, dist_zero_right] using hyt) y
      (by simp [Metric.mem_closedBall, dist_zero_right]; linarith) (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
    simpa [Real.dist_eq] using this
  have h2 : |gDamp h η (y - t) - h (y - t)| ≤ ε / 2 := by
    dsimp only [gDamp]
    rw [show h (y - t) * Real.exp (-π * η * ‖y - t‖ ^ 2) - h (y - t) =
        -(h (y - t) * (1 - Real.exp (-π * η * ‖y - t‖ ^ 2))) by ring, abs_neg, abs_mul]
    have hexp_nn : 0 ≤ 1 - Real.exp (-π * η * ‖y - t‖ ^ 2) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (sq_nonneg _)
    have hexp_le : 1 - Real.exp (-π * η * ‖y - t‖ ^ 2) ≤ π * η * (R + 1) ^ 2 := by
      have hadd := Real.add_one_le_exp (-(π * η * ‖y - t‖ ^ 2))
      rw [show -π * η * ‖y - t‖ ^ 2 = -(π * η * ‖y - t‖ ^ 2) by ring]
      have hsq : ‖y - t‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyt 2
      have hmul : π * η * ‖y - t‖ ^ 2 ≤ π * η * (R + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith [hadd, hmul]
    rw [abs_of_nonneg hexp_nn]
    calc |h (y - t)| * (1 - Real.exp (-π * η * ‖y - t‖ ^ 2)) ≤ h 0 * (π * η * (R + 1) ^ 2) :=
          mul_le_mul (hM _) hexp_le hexp_nn hadm.origin_pos.le
      _ = η * B := by rw [hB]; ring
      _ ≤ ε / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right hη3 hB0
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hε, hB0]
  calc |gDamp h η (y - t) - h y| = |(gDamp h η (y - t) - h (y - t)) + (h (y - t) - h y)| := by ring_nf
    _ ≤ |gDamp h η (y - t) - h (y - t)| + |h (y - t) - h y| := abs_add_le _ _
    _ ≤ ε := by linarith

/-- Strict negativity on a compact set survives the mollification and a dilation by a factor near `1`. -/
lemma hMol_neg_on_compact (hadm : IsContinuousL1CEAdmissible d r h) (hM : ∀ x : Euc d, |h x| ≤ h 0)
    {X : Set (Euc d)} (hX : IsCompact X) (hneg : ∀ x ∈ X, h x < 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ μ : ℝ, |μ - 1| < θ →
      ∀ x ∈ X, hMol h η (μ • x) < 0 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hX.exists_isMaxOn hne hadm.continuous.continuousOn
  set δ : ℝ := -h x₀ with hδ
  have hδpos : 0 < δ := by have := hneg x₀ hx₀; linarith
  obtain ⟨R₁, hR₁⟩ := hX.isBounded.subset_closedBall (0 : Euc d)
  set RX : ℝ := max R₁ 0 with hRX
  have hRX0 : 0 ≤ RX := le_max_right _ _
  have hXb : ∀ x ∈ X, ‖x‖ ≤ RX := fun x hx => by
    have := hR₁ hx
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  set R : ℝ := 2 * RX + 2 with hR
  have hR0 : 0 ≤ R := by linarith
  have hK : IsCompact (Metric.closedBall (0 : Euc d) R) := isCompact_closedBall _ _
  obtain ⟨ρ, hρ, hρK⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hadm.continuous.continuousOn) (δ / 4) (by linarith)
  obtain ⟨η₁, hη₁, hη₁'⟩ := hMol_uniform hadm hM hR0 (show 0 < δ / 4 by linarith)
  refine ⟨min 1 (ρ / (RX + 1)), lt_min one_pos (by positivity), η₁, hη₁, fun η hη hηle μ hμ x hx => ?_⟩
  have hθ1 : |μ - 1| < 1 := hμ.trans_le (min_le_left _ _)
  have hθ2 : |μ - 1| < ρ / (RX + 1) := hμ.trans_le (min_le_right _ _)
  have hμ2 : |μ| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub μ 1
    rw [abs_one] at this; linarith
  have hxX := hXb x hx
  have hμx : ‖μ • x‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |μ| * ‖x‖ ≤ 2 * RX := mul_le_mul hμ2 hxX (norm_nonneg _) (by norm_num)
      _ ≤ R := by linarith
  have hxR : ‖x‖ ≤ R := by linarith
  have hclose : |h (μ • x) - h x| < δ / 4 := by
    have hd' : dist (μ • x) x < ρ := by
      rw [dist_eq_norm, show μ • x - x = (μ - 1) • x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      calc |μ - 1| * ‖x‖ ≤ |μ - 1| * RX := mul_le_mul_of_nonneg_left hxX (abs_nonneg _)
        _ ≤ ρ / (RX + 1) * RX := mul_le_mul_of_nonneg_right hθ2.le hRX0
        _ < ρ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have := hρK (μ • x) (by simpa [Metric.mem_closedBall, dist_zero_right] using hμx) x
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hxR) hd'
    simpa [Real.dist_eq] using this
  have hmol := hη₁' η hη hηle (μ • x) hμx
  have hhx : h x ≤ -δ := by
    have := hmax hx
    simp only [Set.mem_ofPred_eq] at this
    linarith
  rw [abs_lt] at hclose
  rw [abs_le] at hmol
  linarith [hclose.1, hclose.2, hmol.1, hmol.2]

/-- `∫ g_η = (𝓕 h_η 0).re` and its convergence `→ h 0`. -/
lemma hMol_ft_zero (hadm : IsContinuousL1CEAdmissible d r h) {η : ℝ} (hη : 0 < η) :
    (𝓕 (fun x : Euc d => (hMol h η x : ℂ)) 0).re = ∫ x : Euc d, gDamp h η x := by
  have hP := radialMollifier_props d hη
  have hφ_int : Integrable (radialMollifier d η) :=
    hP.contDiff.continuous.integrable_of_hasCompactSupport hP.compactSupport
  rw [hMol_ft_eq hadm hη 0, fourier_zero_eq hφ_int, hP.integral_one,
    fourier_zero_eq (gDamp_integrable hadm hη)]
  simp

lemma hMol_ft_zero_tendsto (hadm : IsContinuousL1CEAdmissible d r h) :
    Tendsto (fun η : ℝ => (𝓕 (fun x : Euc d => (hMol h η x : ℂ)) 0).re) (𝓝[>] 0) (𝓝 (h 0)) := by
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have heq : ∀ᶠ η : ℝ in 𝓝[>] 0, (𝓕 (fun x : Euc d => (hMol h η x : ℂ)) 0).re = ∫ x : Euc d, gDamp h η x :=
    hev.mono fun η hη => hMol_ft_zero hadm hη
  refine Tendsto.congr' (heq.mono fun η hη => hη.symm) ?_
  rw [hadm.origin_eq, fourier_zero_re_eq hadm.integrable]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |h x|)
    (hev.mono fun η _ => (gDamp_continuous hadm.continuous η).aestronglyMeasurable)
    (hev.mono fun η hη => Eventually.of_forall fun x => ?_) hadm.integrable.abs
    (Eventually.of_forall fun x => ?_)
  · dsimp [gDamp]; simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (sq_nonneg _)))
  · have hexp : Tendsto (fun η : ℝ => Real.exp (-π * η * ‖x‖ ^ 2)) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuous_exp.comp (by fun_prop)).tendsto' 0 _ (by simp))
    rw [Real.exp_zero] at hexp
    simpa [gDamp] using tendsto_const_nhds.mul hexp

lemma hMol_zero_tendsto (hadm : IsContinuousL1CEAdmissible d r h) (hM : ∀ x : Euc d, |h x| ≤ h 0) :
    Tendsto (fun η : ℝ => hMol h η 0) (𝓝[>] 0) (𝓝 (h 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η₁, hη₁, H⟩ := hMol_uniform hadm hM (le_refl (0 : ℝ)) (show 0 < ε / 2 by linarith)
  filter_upwards [Ioo_mem_nhdsGT hη₁] with η hη
  have := H η hη.1 hη.2.le 0 (by simp)
  rw [Real.dist_eq]; linarith

end hmol

/-! ### `lem:ce-schwartz` -/

/-- Enlarging the terminal radius of a Schwartz Cohn-Elkies pair. -/
theorem _root_.FormalResearch.CohnElkies.IsSchwartzCEAdmissible.mono_radius {d : ℕ} {r r' : ℝ} {h : Euc d → ℝ}
    (H : IsSchwartzCEAdmissible d r h) (hr : r ≤ r') : IsSchwartzCEAdmissible d r' h :=
  ⟨⟨⟨by linarith [H.r_pos], H.continuous, H.integrable, H.fourier_integrable, H.origin_pos,
      H.fourier_origin_pos, fun x hx => H.nonpos_outside x (hr.trans hx), H.fourier_nonneg⟩,
    H.origin_eq⟩, H.schwartz⟩

/-- **`lem:ce-schwartz`** (`ce_radius.tex`, Schwartz smoothing at strict signs), integer dimension `d ≥ 1`:
let `(h, ĥ)` be a continuous normalised Cohn-Elkies pair on `ℝ^d` (`IsContinuousL1CEAdmissible d r h`: `h, ĥ ∈ L¹`,
`h ≤ 0` for `‖x‖ ≥ r`, `ĥ ≥ 0`, `h(0) = ĥ(0) > 0`) and `X ⊆ ℝ^d` compact with `h < 0` on `X`. For every
`η₀ > 0` there is a Schwartz Cohn-Elkies pair `h'` (`IsSchwartzCEAdmissible d (r + η₀) h'`: `h' ≤ 0` for
`‖x‖ ≥ r + η₀`, `h'(0) = ĥ'(0) > 0`) with `h' < 0` on `X`, radial if `h` is.

Proved (unconditional), by the paper's construction: Gaussian damping, convolution with `φ_η * φ̌_η` for a radial
bump `φ_η`, origin rescaling `λ_η → 1`, and local uniform convergence `h_η → h` transported through the
dilation. `ce_mollify_approx` (`CohnElkiesRadius.lean`) is the case `X = ∅` with only the radius conclusion; the
Fourier side of the pair is carried by `IsSchwartzCEAdmissible`. The statement needs no radiality of `h`; the
radial clause is the paper's "radial if `h` is". -/
theorem ce_schwartz_smoothing {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {h : Euc d → ℝ}
    (hadm : IsContinuousL1CEAdmissible d r h) {X : Set (Euc d)} (hX : IsCompact X)
    (hneg : ∀ x ∈ X, h x < 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ h' : Euc d → ℝ, IsSchwartzCEAdmissible d (r + η₀) h' ∧ (∀ x ∈ X, h' x < 0) ∧
      (IsRadialFn h → IsRadialFn h') := by
  have hM : ∀ x : Euc d, |h x| ≤ h 0 := (hadm.abs_le_origin_and_vol_ge hd).1
  obtain ⟨θ, hθ, η₁, hη₁, hXneg⟩ := hMol_neg_on_compact hadm hM hX hneg
  have hh0 := hMol_zero_tendsto hadm hM
  have hft0 := hMol_ft_zero_tendsto hadm
  set μseq : ℝ → ℝ := fun η =>
    ((𝓕 (fun x : Euc d => (hMol h η x : ℂ)) 0).re / hMol h η 0) ^ (1 / (d : ℝ)) with hμseq
  have hμ_tend : Tendsto μseq (𝓝[>] 0) (𝓝 1) := by
    have hdiv := hft0.div hh0 hadm.origin_pos.ne'
    rw [div_self hadm.origin_pos.ne'] at hdiv
    simpa [hμseq, Function.comp_def, Pi.div_apply] using
      (Real.continuousAt_rpow_const 1 (1 / (d : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hdiv
  have hrad_tend : Tendsto (fun η : ℝ => (r + 2 * η) / μseq η) (𝓝[>] 0) (𝓝 r) := by
    have h2' : Tendsto (fun η : ℝ => r + 2 * η) (𝓝 0) (𝓝 (r + 2 * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, add_zero] at h2'
    have := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h2').div hμ_tend one_ne_zero
    rwa [div_one] at this
  have hI : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Set.Ioo 0 η₁ := Ioo_mem_nhdsGT hη₁
  obtain ⟨η, ⟨⟨hη_pos, hη_le⟩, hn_h0, hn_ft0⟩, hn_rad, hn_μ⟩ :=
    (hI.and ((hh0.eventually (lt_mem_nhds hadm.origin_pos)).and
      (hft0.eventually (lt_mem_nhds hadm.origin_pos))) |>.and
      ((hrad_tend.eventually (gt_mem_nhds (by linarith : r < r + η₀))).and
        (hμ_tend.eventually (Metric.ball_mem_nhds 1 hθ)))).exists
  have hadm_n : IsCohnElkiesAdmissible d (r + 2 * η) (hMol h η) :=
    ⟨by linarith [hadm.r_pos], hMol_continuous hadm hη_pos, hMol_integrable hadm hη_pos,
      by obtain ⟨S, hS⟩ := hMol_schwartz hadm hM hη_pos
         simpa [funext fun x => (hS x).symm] using (𝓕 S).integrable,
      hn_h0, hn_ft0, fun x hx => hMol_nonpos hadm hη_pos x hx, hMol_ft_nonneg hadm hη_pos⟩
  obtain ⟨_, _, hsw⟩ := hadm_n.rescale_to_normalized hd
  have hS : IsSchwartzCEAdmissible d ((r + 2 * η) / μseq η) (fun x => hMol h η (μseq η • x)) :=
    hsw (hMol_schwartz hadm hM hη_pos)
  have hμ_pos : 0 < μseq η := Real.rpow_pos_of_pos (div_pos hn_ft0 hn_h0) _
  refine ⟨fun x => hMol h η (μseq η • x), hS.mono_radius hn_rad.le, ?_, fun hrad x y hxy => ?_⟩
  · exact hXneg η hη_pos hη_le.le (μseq η) (by simpa [Metric.mem_ball, Real.dist_eq] using hn_μ)
  · exact hMol_radial hrad hη_pos _ _ (by simp only [norm_smul, hxy])

/-- info: 'FormalResearch.SignUncertainty.ce_schwartz_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ce_schwartz_smoothing

end FormalResearch.SignUncertainty
