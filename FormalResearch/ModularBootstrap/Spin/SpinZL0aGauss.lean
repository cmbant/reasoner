module

public import FormalResearch.ModularBootstrap.Spin.SpinZL0aHS
public import FormalResearch.ModularBootstrap.Spin.SpinZL0aMehlerAction
public import FormalResearch.ModularBootstrap.Crossing.MehlerOddClosure

/-!
# Constructive 2D Gaussian `L²` Approximation and `P_{odd,sym}` Projection (`spinnotes:L0a`(2), Steps II.2–II.3)

Proves that every `Φ ∈ SpinTestClass a` (`a ≥ 2`) can be approximated arbitrarily closely in
`L²(ℝ²)` by elements of `spinThermalXSymSpan`, the real linear span of symmetrised 2D thermal
differences `spinThermalXSym βL βR` (`βL, βR > 0`).

The proof is completely constructive (avoiding Hahn–Banach and Hermite/Laguerre completeness):
1. Compact cutoff `Φ_c(x, y) = χ_{R₀}(x) χ_{R₀}(y) Φ(x, y)` approximates `Φ` in `L²(ℝ²)`.
2. Pullback `h(u, v) = Φ_c(√(-log u / π), √(-log v / π)) / (u v)` is continuous on `[0, 1]²`,
   approximated uniformly by a 2D polynomial `P(u, v)` via Stone–Weierstrass on `[0, 1]²`.
3. Pushforward `g(x, y) = exp(-π(x² + y²)) P(exp(-π x²), exp(-π y²))` is a finite sum of 2D
   Gaussians with `‖Φ - g‖₂ < η`.
4. Projecting via `g₀ = ¼ (g + g ∘ swap - 𝓕 g - (𝓕 g) ∘ swap)` contracts `‖Φ - ·‖₂` by
   Plancherel (`toLp_fourier_eq_of_integrable`) and lands in `spinThermalXSymSpan`.

## Main results

- `spinThermalXSymSpan`: real linear span of `spinThermalXSym βL βR` (`βL, βR > 0`).
- `exists_thermalXSym_approx_L2`: `L²(ℝ²)` density of `spinThermalXSymSpan` for `SpinTestClass a`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal FourierTransform RealInnerProductSpace

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing

/-- Real linear span of symmetrised 2D thermal differences `spinThermalXSym βL βR` (`βL, βR > 0`). -/
def spinThermalXSymSpan : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {f : ℝ × ℝ → ℝ | ∃ βL βR : ℝ, 0 < βL ∧ 0 < βR ∧ f = spinThermalXSym βL βR}

/-- 2D Gaussian function `G_{βL, βR}(x, y) = exp(-π (βL x² + βR y²))`. -/
private noncomputable def spinGauss2D (βL βR : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-π * (βL * p.1 ^ 2 + βR * p.2 ^ 2))

/-- Real linear span of 2D Gaussians `p ↦ exp(-π (βL p.1² + βR p.2²))` (`βL, βR > 0`). -/
private def spinGauss2DSpan : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {f : ℝ × ℝ → ℝ | ∃ βL βR : ℝ, 0 < βL ∧ 0 < βR ∧ f = spinGauss2D βL βR}

private lemma spinGauss2D_continuous (βL βR : ℝ) : Continuous (spinGauss2D βL βR) := by
  unfold spinGauss2D; fun_prop

private lemma spinGauss2D_integrable {βL βR : ℝ} (hβL : 0 < βL) (hβR : 0 < βR) :
    Integrable (spinGauss2D βL βR) := by
  have hfac : spinGauss2D βL βR =
      fun p : ℝ × ℝ => Real.exp (-(π * βL) * p.1 ^ 2) * Real.exp (-(π * βR) * p.2 ^ 2) := by
    ext p; unfold spinGauss2D; rw [← Real.exp_add]; congr 1; ring
  rw [hfac, Measure.volume_eq_prod]
  exact (integrable_exp_neg_mul_sq (by positivity)).mul_prod
    (integrable_exp_neg_mul_sq (by positivity))

private lemma spinGauss2D_sq_integrable {βL βR : ℝ} (hβL : 0 < βL) (hβR : 0 < βR) :
    Integrable (fun p : ℝ × ℝ => spinGauss2D βL βR p ^ 2) := by
  have heq : (fun p : ℝ × ℝ => spinGauss2D βL βR p ^ 2) = spinGauss2D (2 * βL) (2 * βR) := by
    ext p; unfold spinGauss2D; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  exact spinGauss2D_integrable (by positivity) (by positivity)

/-- 2D Fourier transform of `spinToEuc (spinGauss2D βL βR)`. -/
private lemma fourier_spinGauss2D {βL βR : ℝ} (hβL : 0 < βL) (hβR : 0 < βR)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (spinToEuc (spinGauss2D βL βR)) ξ =
      (((βL * βR) ^ (-(1 / 2 : ℝ)) * spinGauss2D βL⁻¹ βR⁻¹ (vE2ToProd ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hcomp_v : (∫ v : EuclideanSpace ℝ (Fin 2),
      Real.fourierChar (-⟪v, ξ⟫) • spinToEuc (spinGauss2D βL βR) v) =
      ∫ v : EuclideanSpace ℝ (Fin 2),
        (fun q : ℝ × ℝ => Real.fourierChar (-⟪vE2ToProd.symm q, ξ⟫) •
          ((spinGauss2D βL βR q : ℝ) : ℂ)) (vE2ToProd v) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [MeasurableEquiv.symm_apply_apply]
    rfl
  rw [hcomp_v, vVolume_preserving_e2ToProd.integral_comp' (g := fun q : ℝ × ℝ =>
    Real.fourierChar (-⟪vE2ToProd.symm q, ξ⟫) • ((spinGauss2D βL βR q : ℝ) : ℂ))]
  have hfac : (fun q : ℝ × ℝ =>
      Real.fourierChar (-⟪vE2ToProd.symm q, ξ⟫) • ((spinGauss2D βL βR q : ℝ) : ℂ)) =
      fun q : ℝ × ℝ =>
        (Real.fourierChar (-(q.1 * ξ 0)) • ((Real.exp (-(π * βL) * q.1 ^ 2) : ℝ) : ℂ)) *
        (Real.fourierChar (-(q.2 * ξ 1)) • ((Real.exp (-(π * βR) * q.2 ^ 2) : ℝ) : ℂ)) := by
    ext q
    have hinner : -⟪vE2ToProd.symm q, ξ⟫ = -(q.1 * ξ 0) + -(q.2 * ξ 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [vE2ToProd_symm_apply_zero, vE2ToProd_symm_apply_one]; ring
    have hexp : spinGauss2D βL βR q =
        Real.exp (-(π * βL) * q.1 ^ 2) * Real.exp (-(π * βR) * q.2 ^ 2) := by
      unfold spinGauss2D; rw [← Real.exp_add]; congr 1; ring
    rw [hinner, hexp, AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, Circle.smul_def]
    simp only [Circle.coe_mul, Complex.ofReal_mul]
    ring
  rw [hfac, Measure.volume_eq_prod,
      integral_prod_mul
        (fun u : ℝ => Real.fourierChar (-(u * ξ 0)) • ((Real.exp (-(π * βL) * u ^ 2) : ℝ) : ℂ))
        (fun v : ℝ => Real.fourierChar (-(v * ξ 1)) • ((Real.exp (-(π * βR) * v ^ 2) : ℝ) : ℂ))]
  have h1D : ∀ {β : ℝ} (_hβ : 0 < β) (t : ℝ),
      (∫ u : ℝ, Real.fourierChar (-(u * t)) • ((Real.exp (-(π * β) * u ^ 2) : ℝ) : ℂ)) =
        ((β ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * β⁻¹) * t ^ 2) : ℝ) : ℂ) := by
    intro β hβ t
    have hre : 0 < ((π * β : ℝ) : ℂ).re := by simp [Real.pi_pos, hβ]
    have h1 : (∫ u : ℝ, Real.fourierChar (-(u * t)) • ((Real.exp (-(π * β) * u ^ 2) : ℝ) : ℂ)) =
        𝓕 (fun u : ℝ => Complex.exp (-((π * β : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2)) t := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      have hnu : (‖u‖ : ℂ) ^ 2 = ((u ^ 2 : ℝ) : ℂ) := by
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
      rw [hnu, Complex.ofReal_exp]
      congr 1
      · simp [mul_comm]
      · congr 1; push_cast; ring
    rw [h1, fourier_gaussian_innerProductSpace hre t]
    have hdim : (Module.finrank ℝ ℝ / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
    have hpi : ((π : ℝ) : ℂ) / ((π * β : ℝ) : ℂ) = ((β⁻¹ : ℝ) : ℂ) := by
      have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      push_cast; field_simp
    have hnt : (‖t‖ : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
      rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    have hexp_eq : Complex.exp (-((π : ℝ) : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / ((π * β : ℝ) : ℂ)) =
        ((Real.exp (-(π * β⁻¹) * t ^ 2) : ℝ) : ℂ) := by
      rw [hnt, Complex.ofReal_exp]; congr 1
      have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      push_cast; field_simp
    rw [hdim, hpi, hexp_eq,
        ← Complex.ofReal_cpow (inv_nonneg.mpr hβ.le), Real.inv_rpow hβ.le,
        ← Real.rpow_neg hβ.le, Complex.ofReal_mul]
  rw [h1D hβL (ξ 0), h1D hβR (ξ 1), ← Complex.ofReal_mul]
  congr 1
  rw [Real.mul_rpow hβL.le hβR.le]
  unfold spinGauss2D
  rw [vE2ToProd_apply]
  have hexp : Real.exp (-(π * βL⁻¹) * (ξ 0) ^ 2) * Real.exp (-(π * βR⁻¹) * (ξ 1) ^ 2) =
      Real.exp (-π * (βL⁻¹ * (ξ 0) ^ 2 + βR⁻¹ * (ξ 1) ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc βL ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * βL⁻¹) * (ξ 0) ^ 2) *
        (βR ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * βR⁻¹) * (ξ 1) ^ 2))
      = βL ^ (-(1 / 2 : ℝ)) * βR ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(π * βL⁻¹) * (ξ 0) ^ 2) * Real.exp (-(π * βR⁻¹) * (ξ 1) ^ 2)) := by ring
    _ = _ := by rw [hexp]

private lemma spinGauss2DSpan_props {g : ℝ × ℝ → ℝ} (hg : g ∈ spinGauss2DSpan) :
    Continuous g ∧ Integrable g ∧ Integrable (fun p : ℝ × ℝ => g p ^ 2) ∧
    (fun p : ℝ × ℝ => (1 / 4 : ℝ) * (g p + g p.swap -
      (𝓕 (spinToEuc g) (vE2ToProd.symm p)).re -
      (𝓕 (spinToEuc g) (vE2ToProd.symm p.swap)).re)) ∈ spinThermalXSymSpan ∧
    Integrable (fun p : ℝ × ℝ => ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖ ^ 2) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨βL, βR, hβL, hβR, rfl⟩
    have hcont := spinGauss2D_continuous βL βR
    have hint := spinGauss2D_integrable hβL hβR
    have hsq := spinGauss2D_sq_integrable hβL hβR
    refine ⟨hcont, hint, hsq, ?_, ?_⟩
    · have heq : (fun p : ℝ × ℝ => (1 / 4 : ℝ) * (spinGauss2D βL βR p + spinGauss2D βL βR p.swap -
          (𝓕 (spinToEuc (spinGauss2D βL βR)) (vE2ToProd.symm p)).re -
          (𝓕 (spinToEuc (spinGauss2D βL βR)) (vE2ToProd.symm p.swap)).re)) =
          (1 / 2 : ℝ) • spinThermalXSym βL βR := by
        ext p
        rw [fourier_spinGauss2D hβL hβR, fourier_spinGauss2D hβL hβR]
        simp only [Complex.ofReal_re, MeasurableEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
        unfold spinThermalXSym spinThermalX spinGauss2D
        dsimp [Prod.swap]
        have h1 : -2 * π * (βL * (p.1 ^ 2 / 2) + βR * (p.2 ^ 2 / 2)) = -π * (βL * p.1 ^ 2 + βR * p.2 ^ 2) := by ring
        have h2 : -2 * π * (βR * (p.1 ^ 2 / 2) + βL * (p.2 ^ 2 / 2)) = -π * (βL * p.2 ^ 2 + βR * p.1 ^ 2) := by ring
        have h3 : -2 * π * (p.1 ^ 2 / 2 / βL + p.2 ^ 2 / 2 / βR) = -π * (βL⁻¹ * p.1 ^ 2 + βR⁻¹ * p.2 ^ 2) := by
          simp only [div_eq_mul_inv]; ring
        have h4 : -2 * π * (p.1 ^ 2 / 2 / βR + p.2 ^ 2 / 2 / βL) = -π * (βL⁻¹ * p.2 ^ 2 + βR⁻¹ * p.1 ^ 2) := by
          simp only [div_eq_mul_inv]; ring
        rw [h1, h2, h3, h4, mul_comm βR βL]
        ring
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨βL, βR, hβL, hβR, rfl⟩)
    · have heq : (fun p : ℝ × ℝ => ‖𝓕 (spinToEuc (spinGauss2D βL βR)) (vE2ToProd.symm p)‖ ^ 2) =
          fun p : ℝ × ℝ => ((βL * βR) ^ (-(1 / 2 : ℝ))) ^ 2 * spinGauss2D βL⁻¹ βR⁻¹ p ^ 2 := by
        ext p
        rw [fourier_spinGauss2D hβL hβR, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            MeasurableEquiv.apply_symm_apply, mul_pow]
      rw [heq]
      exact (spinGauss2D_sq_integrable (inv_pos.mpr hβL) (inv_pos.mpr hβR)).const_mul _
  · refine ⟨continuous_zero, integrable_zero _ _ _, by simp, ?_, ?_⟩
    · have h0 : (fun p : ℝ × ℝ => (1 / 4 : ℝ) * ((0 : ℝ × ℝ → ℝ) p + (0 : ℝ × ℝ → ℝ) p.swap -
          (𝓕 (spinToEuc (0 : ℝ × ℝ → ℝ)) (vE2ToProd.symm p)).re -
          (𝓕 (spinToEuc (0 : ℝ × ℝ → ℝ)) (vE2ToProd.symm p.swap)).re)) = 0 := by
        ext p
        have hspin0 : spinToEuc (0 : ℝ × ℝ → ℝ) = 0 := by ext x; simp [spinToEuc]
        have hF0 : ∀ y, 𝓕 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) y = 0 := fun y => by
          rw [Real.fourier_eq]; simp
        simp [hspin0, hF0]
      rw [h0]; exact Submodule.zero_mem _
    · have hspin0 : spinToEuc (0 : ℝ × ℝ → ℝ) = 0 := by ext x; simp [spinToEuc]
      simp [hspin0, Real.fourier_eq]
  · intro f g _ _ ⟨hf_c, hf_i, hf_2, hf_m, hf_f2⟩ ⟨hg_c, hg_i, hg_2, hg_m, hg_f2⟩
    have hfE : Integrable (spinToEuc f) :=
      (vVolume_preserving_e2ToProd.integrable_comp_of_integrable hf_i).ofReal
    have hgE : Integrable (spinToEuc g) :=
      (vVolume_preserving_e2ToProd.integrable_comp_of_integrable hg_i).ofReal
    have hF_add : ∀ x : EuclideanSpace ℝ (Fin 2),
        𝓕 (spinToEuc (f + g)) x = 𝓕 (spinToEuc f) x + 𝓕 (spinToEuc g) x := by
      intro x
      have hsum : spinToEuc (f + g) = spinToEuc f + spinToEuc g := by
        ext y; simp [spinToEuc]
      rw [hsum, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
      have hi1 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) =>
          Real.fourierChar (-⟪v, x⟫) • spinToEuc f v) :=
        (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
          (L := innerₗ (EuclideanSpace ℝ (Fin 2))) continuous_inner x).mpr hfE
      have hi2 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) =>
          Real.fourierChar (-⟪v, x⟫) • spinToEuc g v) :=
        (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
          (L := innerₗ (EuclideanSpace ℝ (Fin 2))) continuous_inner x).mpr hgE
      simp_rw [Pi.add_apply, smul_add]
      exact integral_add hi1 hi2
    refine ⟨hf_c.add hg_c, hf_i.add hg_i, ?_, ?_, ?_⟩
    · refine ((hf_2.add hg_2).const_mul 2).mono' ((hf_c.add hg_c).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f p - g p)]
    · have hlin : (fun p : ℝ × ℝ => (1 / 4 : ℝ) * ((f + g) p + (f + g) p.swap -
          (𝓕 (spinToEuc (f + g)) (vE2ToProd.symm p)).re -
          (𝓕 (spinToEuc (f + g)) (vE2ToProd.symm p.swap)).re)) =
          (fun p => (1 / 4 : ℝ) * (f p + f p.swap -
            (𝓕 (spinToEuc f) (vE2ToProd.symm p)).re -
            (𝓕 (spinToEuc f) (vE2ToProd.symm p.swap)).re)) +
          (fun p => (1 / 4 : ℝ) * (g p + g p.swap -
            (𝓕 (spinToEuc g) (vE2ToProd.symm p)).re -
            (𝓕 (spinToEuc g) (vE2ToProd.symm p.swap)).re)) := by
        ext p; simp only [Pi.add_apply, hF_add, Complex.add_re]; ring
      rw [hlin]; exact Submodule.add_mem _ hf_m hg_m
    · refine ((hf_f2.add hg_f2).const_mul 2).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hcontF : Continuous (𝓕 (spinToEuc (f + g))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            continuous_inner (hfE.add hgE |> fun h => by
              have hsum : spinToEuc (f + g) = spinToEuc f + spinToEuc g := by ext y; simp [spinToEuc]
              rwa [hsum])
        exact ((continuous_norm.comp hcontF).pow 2).aestronglyMeasurable.comp_measurable
          vE2ToProd.symm.measurable
      · rw [Real.norm_of_nonneg (sq_nonneg _), hF_add]
        dsimp only [Pi.add_apply]
        have htri := norm_add_le (𝓕 (spinToEuc f) (vE2ToProd.symm p)) (𝓕 (spinToEuc g) (vE2ToProd.symm p))
        nlinarith [sq_nonneg (‖𝓕 (spinToEuc f) (vE2ToProd.symm p)‖ - ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖),
          norm_nonneg (𝓕 (spinToEuc f) (vE2ToProd.symm p) + 𝓕 (spinToEuc g) (vE2ToProd.symm p))]
  · intro c f _ ⟨hf_c, hf_i, hf_2, hf_m, hf_f2⟩
    have hF_smul : ∀ x : EuclideanSpace ℝ (Fin 2),
        𝓕 (spinToEuc (c • f)) x = (c : ℂ) * 𝓕 (spinToEuc f) x := by
      intro x
      have hsc : spinToEuc (c • f) = fun y => (c : ℂ) * spinToEuc f y := by
        ext y; simp [spinToEuc]
      rw [hsc, Real.fourier_eq, Real.fourier_eq]
      have hpull : (fun v : EuclideanSpace ℝ (Fin 2) =>
          Real.fourierChar (-⟪v, x⟫) • ((c : ℂ) * spinToEuc f v)) =
          fun v => (c : ℂ) * (Real.fourierChar (-⟪v, x⟫) • spinToEuc f v) := by
        ext v; simp [Circle.smul_def]; ring
      rw [hpull, integral_const_mul]
    refine ⟨hf_c.const_smul c, hf_i.smul c, ?_, ?_, ?_⟩
    · have heq : (fun p : ℝ × ℝ => (c • f) p ^ 2) = fun p => c ^ 2 * f p ^ 2 := by
        ext p; simp [mul_pow]
      rw [heq]; exact hf_2.const_mul _
    · have hlin : (fun p : ℝ × ℝ => (1 / 4 : ℝ) * ((c • f) p + (c • f) p.swap -
          (𝓕 (spinToEuc (c • f)) (vE2ToProd.symm p)).re -
          (𝓕 (spinToEuc (c • f)) (vE2ToProd.symm p.swap)).re)) =
          c • (fun p => (1 / 4 : ℝ) * (f p + f p.swap -
            (𝓕 (spinToEuc f) (vE2ToProd.symm p)).re -
            (𝓕 (spinToEuc f) (vE2ToProd.symm p.swap)).re)) := by
        ext p; simp only [Pi.smul_apply, smul_eq_mul, hF_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      rw [hlin]; exact Submodule.smul_mem _ c hf_m
    · have heq : (fun p : ℝ × ℝ => ‖𝓕 (spinToEuc (c • f)) (vE2ToProd.symm p)‖ ^ 2) =
          fun p => c ^ 2 * ‖𝓕 (spinToEuc f) (vE2ToProd.symm p)‖ ^ 2 := by
        ext p; rw [hF_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq]; exact hf_f2.const_mul _

/-! ### Section 2: Compact cutoff and 2D Stone–Weierstrass on `[0, 1]²` -/

/-- Smooth-enough continuous compact cutoff `χ_R(s) = max 0 (min 1 (R + 1 - |s|))`. -/
private def cutoff1D (R s : ℝ) : ℝ := max 0 (min 1 (R + 1 - |s|))

private lemma cutoff1D_continuous (R : ℝ) : Continuous (cutoff1D R) := by
  unfold cutoff1D; fun_prop

private lemma cutoff1D_mem_Icc (R s : ℝ) : 0 ≤ cutoff1D R s ∧ cutoff1D R s ≤ 1 := by
  unfold cutoff1D
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma cutoff1D_eq_one {R s : ℝ} (hs : |s| ≤ R) : cutoff1D R s = 1 := by
  unfold cutoff1D
  have h1 : (1 : ℝ) ≤ R + 1 - |s| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma cutoff1D_eq_zero {R s : ℝ} (hs : R + 1 ≤ |s|) : cutoff1D R s = 0 := by
  unfold cutoff1D
  have h1 : R + 1 - |s| ≤ 0 := by linarith
  rw [min_eq_right (by linarith), max_eq_left h1]

private lemma cutoff1D_even (R s : ℝ) : cutoff1D R (-s) = cutoff1D R s := by
  unfold cutoff1D; rw [abs_neg]

/-- Constructive 2D Gaussian `L²`-approximation of any `D_4`-invariant continuous `L²` function `Φ`. -/
private lemma exists_gauss2D_approx_L2 {Φ : ℝ × ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_d4 : IsD4Invariant Φ)
    (hΦ_sq : Integrable (fun p : ℝ × ℝ => Φ p ^ 2)) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ spinGauss2DSpan,
      Integrable (fun p : ℝ × ℝ => (Φ p - g p) ^ 2) ∧
      Real.sqrt (∫ p : ℝ × ℝ, (Φ p - g p) ^ 2) < η := by
  -- Step 1: Compact cutoff `Φ_c(p) = χ_{R₀}(p.1) χ_{R₀}(p.2) Φ(p)`
  have hcut_tend : Tendsto (fun R : ℝ => ∫ p : ℝ × ℝ,
      (Φ p - cutoff1D R p.1 * cutoff1D R p.2 * Φ p) ^ 2) atTop (𝓝 0) := by
    have hzero : (∫ _p : ℝ × ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun p => Φ p ^ 2) ?_ ?_ hΦ_sq ?_
    · exact Eventually.of_forall fun R =>
        ((hΦ_cont.sub (((cutoff1D_continuous R).comp continuous_fst).mul
          ((cutoff1D_continuous R).comp continuous_snd) |>.mul hΦ_cont)).pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun R => Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := cutoff1D_mem_Icc R p.1
        have h2 := cutoff1D_mem_Icc R p.2
        have hprod : 0 ≤ cutoff1D R p.1 * cutoff1D R p.2 ∧ cutoff1D R p.1 * cutoff1D R p.2 ≤ 1 :=
          ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
        have hfac : (Φ p - cutoff1D R p.1 * cutoff1D R p.2 * Φ p) ^ 2 =
            (1 - cutoff1D R p.1 * cutoff1D R p.2) ^ 2 * Φ p ^ 2 := by ring
        rw [hfac]
        have hsq1 : (1 - cutoff1D R p.1 * cutoff1D R p.2) ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    · refine Eventually.of_forall fun p => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max |p.1| |p.2|)] with R hR
      rw [cutoff1D_eq_one ((le_max_left _ _).trans hR),
          cutoff1D_eq_one ((le_max_right _ _).trans hR)]
      ring
  have hR_ev := (hcut_tend.eventually (gt_mem_nhds (by positivity : 0 < (η / 2) ^ 2))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨R₀, hΦc_sq_lt, hR₀_ge⟩ := hR_ev.exists
  set Φc : ℝ × ℝ → ℝ := fun p => cutoff1D R₀ p.1 * cutoff1D R₀ p.2 * Φ p
  have hΦc_cont : Continuous Φc :=
    (((cutoff1D_continuous R₀).comp continuous_fst).mul
      ((cutoff1D_continuous R₀).comp continuous_snd)).mul hΦ_cont
  have hΦc_even1 : ∀ x y, Φc (-x, y) = Φc (x, y) := fun x y => by
    dsimp [Φc]; rw [cutoff1D_even, hΦ_d4.1]
  have hΦc_even2 : ∀ x y, Φc (x, -y) = Φc (x, y) := fun x y => by
    dsimp [Φc]; rw [cutoff1D_even, hΦ_d4.2.1]
  -- Step 2: Pullback `h` on compact space `X = Icc 0 1 × Icc 0 1`
  let X := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  let hfun : X → ℝ := fun z =>
    if 0 < z.1.1 ∧ 0 < z.2.1 then
      Φc (Real.sqrt (-Real.log z.1.1 / π), Real.sqrt (-Real.log z.2.1 / π)) / (z.1.1 * z.2.1)
    else 0
  have hh_cont : Continuous hfun := by
    set δ : ℝ := Real.exp (-π * (R₀ + 1) ^ 2)
    have hδ_pos : 0 < δ := Real.exp_pos _
    let U₁ : Set X := {z : X | 0 < z.1.1 ∧ 0 < z.2.1}
    let U₂ : Set X := {z : X | z.1.1 < δ ∨ z.2.1 < δ}
    have hU₁_open : IsOpen U₁ :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    have hU₂_open : IsOpen U₂ :=
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).union
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hU₁_cont : ContinuousOn hfun U₁ := by
      have hraw : ContinuousOn (fun z : X =>
          Φc (Real.sqrt (-Real.log z.1.1 / π), Real.sqrt (-Real.log z.2.1 / π)) /
            (z.1.1 * z.2.1)) U₁ := by
        refine ContinuousOn.div ?_
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)).continuousOn
          fun z hz => mul_ne_zero (show 0 < z.1.1 from hz.1).ne' (show 0 < z.2.1 from hz.2).ne'
        refine hΦc_cont.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
        · refine Real.continuous_sqrt.comp_continuousOn ?_
          exact ((Real.continuousOn_log.comp (s := U₁) (t := {x : ℝ | x ≠ 0})
            (continuous_subtype_val.comp continuous_fst).continuousOn
            fun z hz => (show 0 < z.1.1 ∧ 0 < z.2.1 from hz).1.ne').neg).div_const π
        · refine Real.continuous_sqrt.comp_continuousOn ?_
          exact ((Real.continuousOn_log.comp (s := U₁) (t := {x : ℝ | x ≠ 0})
            (continuous_subtype_val.comp continuous_snd).continuousOn
            fun z hz => (show 0 < z.1.1 ∧ 0 < z.2.1 from hz).2.ne').neg).div_const π
      refine hraw.congr fun z hz => ?_
      have hz' : 0 < z.1.1 ∧ 0 < z.2.1 := hz
      simp only [hfun, hz', and_self, ↓reduceIte]
    have hU₂_zero : ∀ z ∈ U₂, hfun z = 0 := by
      intro z hz
      dsimp only [hfun]
      split_ifs with hpos
      · have hvan : Φc (Real.sqrt (-Real.log z.1.1 / π), Real.sqrt (-Real.log z.2.1 / π)) = 0 := by
          rcases hz with h1 | h2
          · have hlog : Real.log z.1.1 < -π * (R₀ + 1) ^ 2 := by
              have := Real.log_lt_log hpos.1 h1
              rwa [Real.log_exp] at this
            have hge : (R₀ + 1) ^ 2 ≤ -Real.log z.1.1 / π := by
              rw [le_div_iff₀ Real.pi_pos]; linarith
            have hsq : R₀ + 1 ≤ Real.sqrt (-Real.log z.1.1 / π) := by
              calc R₀ + 1 = Real.sqrt ((R₀ + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
                _ ≤ Real.sqrt (-Real.log z.1.1 / π) := Real.sqrt_le_sqrt hge
            dsimp [Φc]
            rw [cutoff1D_eq_zero (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]), zero_mul, zero_mul]
          · have hlog : Real.log z.2.1 < -π * (R₀ + 1) ^ 2 := by
              have := Real.log_lt_log hpos.2 h2
              rwa [Real.log_exp] at this
            have hge : (R₀ + 1) ^ 2 ≤ -Real.log z.2.1 / π := by
              rw [le_div_iff₀ Real.pi_pos]; linarith
            have hsq : R₀ + 1 ≤ Real.sqrt (-Real.log z.2.1 / π) := by
              calc R₀ + 1 = Real.sqrt ((R₀ + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
                _ ≤ Real.sqrt (-Real.log z.2.1 / π) := Real.sqrt_le_sqrt hge
            dsimp [Φc]
            have hcz : cutoff1D R₀ (Real.sqrt (-Real.log z.2.1 / π)) = 0 :=
              cutoff1D_eq_zero (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
            rw [hcz, mul_zero, zero_mul]
        rw [hvan, zero_div]
      · rfl
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz1 : z ∈ U₁
    · exact hU₁_cont.continuousAt (hU₁_open.mem_nhds hz1)
    · have hz2 : z ∈ U₂ := by
        by_cases h1 : 0 < z.1.1
        · have h2 : ¬(0 < z.2.1) := fun h2 => hz1 ⟨h1, h2⟩
          exact Or.inr (lt_of_le_of_lt (not_lt.mp h2) hδ_pos)
        · exact Or.inl (lt_of_le_of_lt (not_lt.mp h1) hδ_pos)
      exact (continuousOn_const.congr fun w hw => hU₂_zero w hw).continuousAt (hU₂_open.mem_nhds hz2)
  let hC : C(X, ℝ) := ⟨hfun, hh_cont⟩
  -- Step 3: Stone–Weierstrass on `C(X, ℝ)` for `Algebra.adjoin ℝ {p₁, p₂}`
  let p₁ : C(X, ℝ) := ⟨fun z => z.1.1, continuous_subtype_val.comp continuous_fst⟩
  let p₂ : C(X, ℝ) := ⟨fun z => z.2.1, continuous_subtype_val.comp continuous_snd⟩
  let A : Subalgebra ℝ C(X, ℝ) := Algebra.adjoin ℝ ({p₁, p₂} : Set C(X, ℝ))
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    by_cases h1 : x.1 ≠ y.1
    · refine ⟨p₁, ⟨p₁, Algebra.subset_adjoin (by simp), rfl⟩, ?_⟩
      intro heq; exact h1 (Subtype.ext heq)
    · push Not at h1
      have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      refine ⟨p₂, ⟨p₂, Algebra.subset_adjoin (by simp), rfl⟩, ?_⟩
      intro heq; exact h2 (Subtype.ext heq)
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hh_mem_cl : hC ∈ closure (A : Set C(X, ℝ)) := by
    change hC ∈ A.topologicalClosure; rw [hA_dense]; trivial
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hh_mem_cl (η / 2) (by positivity)
  -- Step 4: Every `P ∈ A` pushes forward to `spinGauss2DSpan`
  let push : C(X, ℝ) → ℝ × ℝ → ℝ := fun F q =>
    Real.exp (-π * (q.1 ^ 2 + q.2 ^ 2)) *
      F (⟨Real.exp (-π * q.1 ^ 2), (Real.exp_pos _).le,
            Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q.1])⟩,
         ⟨Real.exp (-π * q.2 ^ 2), (Real.exp_pos _).le,
            Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q.2])⟩)
  have hpush_mem : ∀ F ∈ A, push F ∈ spinGauss2DSpan := by
    -- First show `A ⊆ Submodule.span ℝ {p₁^k * p₂^ℓ}`
    let M : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {F : C(X, ℝ) | ∃ k ℓ : ℕ, F = p₁ ^ k * p₂ ^ ℓ}
    have hM_mul : ∀ F ∈ M, ∀ G ∈ M, F * G ∈ M := by
      intro F hF
      refine Submodule.span_induction ?_ (by intro G _; simp) (fun _ _ _ _ h1 h2 G hG => by
          rw [add_mul]; exact Submodule.add_mem _ (h1 G hG) (h2 G hG))
        (fun c _ _ h1 G hG => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (h1 G hG)) hF
      rintro _ ⟨k₁, ℓ₁, rfl⟩ G hG
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by
          rw [mul_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hG
      rintro _ ⟨k₂, ℓ₂, rfl⟩
      have heq : (p₁ ^ k₁ * p₂ ^ ℓ₁) * (p₁ ^ k₂ * p₂ ^ ℓ₂) = p₁ ^ (k₁ + k₂) * p₂ ^ (ℓ₁ + ℓ₂) := by
        rw [pow_add, pow_add]; ring
      rw [heq]; exact Submodule.subset_span ⟨k₁ + k₂, ℓ₁ + ℓ₂, rfl⟩
    have hA_sub_M : ∀ F ∈ A, F ∈ M := by
      intro F hF
      refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
        (fun _ _ _ _ h1 h2 => hM_mul _ h1 _ h2) hF
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact Submodule.subset_span ⟨1, 0, by simp⟩
        · rw [Set.mem_singleton_iff.mp hx]
          exact Submodule.subset_span ⟨0, 1, by simp⟩
      · intro r
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, 0, by simp⟩)
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hA_sub_M F hF)
    · rintro _ ⟨k, ℓ, rfl⟩
      refine Submodule.subset_span ⟨(k : ℝ) + 1, (ℓ : ℝ) + 1, by positivity, by positivity, ?_⟩
      ext q
      dsimp only [push, p₁, p₂]
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    · have h0 : push 0 = 0 := by ext q; simp [push]
      rw [h0]; exact Submodule.zero_mem _
    · intro F G _ _ hF' hG'
      have hadd : push (F + G) = push F + push G := by
        ext q; simp [push, mul_add]
      rw [hadd]; exact Submodule.add_mem _ hF' hG'
    · intro c F _ hF'
      have hsm : push (c • F) = c • push F := by
        ext q; simp only [push, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsm]; exact Submodule.smul_mem _ c hF'
  -- Step 5: `L²` distance bound `‖Φ - push P‖₂ < η`
  set g : ℝ × ℝ → ℝ := push P
  have hg_mem : g ∈ spinGauss2DSpan := hpush_mem P hP_mem
  obtain ⟨hg_cont, _, hg_sq, _, _⟩ := spinGauss2DSpan_props hg_mem
  have hΦ_sub_g_sq : Integrable (fun q : ℝ × ℝ => (Φ q - g q) ^ 2) := by
    refine ((hΦ_sq.add hg_sq).const_mul 2).mono' ((hΦ_cont.sub hg_cont).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Φ q + g q)]
  have hΦc_eq_push : ∀ q : ℝ × ℝ, Φc q = push hC q := by
    intro q
    dsimp only [push, hC, ContinuousMap.coe_mk, hfun]
    have hp1 : 0 < Real.exp (-π * q.1 ^ 2) := Real.exp_pos _
    have hp2 : 0 < Real.exp (-π * q.2 ^ 2) := Real.exp_pos _
    simp only [hp1, hp2, and_self, ↓reduceIte, Real.log_exp]
    have hs1 : Real.sqrt (-(-π * q.1 ^ 2) / π) = |q.1| := by
      have : -(-π * q.1 ^ 2) / π = q.1 ^ 2 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.sqrt_sq_eq_abs]
    have hs2 : Real.sqrt (-(-π * q.2 ^ 2) / π) = |q.2| := by
      have : -(-π * q.2 ^ 2) / π = q.2 ^ 2 := by field_simp [Real.pi_pos.ne']
      rw [this, Real.sqrt_sq_eq_abs]
    rw [hs1, hs2]
    have hev : Φc (|q.1|, |q.2|) = Φc q := by
      rcases le_total 0 q.1 with h1 | h1 <;> rcases le_total 0 q.2 with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]
      · rw [abs_of_nonneg h1, abs_of_nonpos h2, hΦc_even2]
      · rw [abs_of_nonpos h1, abs_of_nonneg h2, hΦc_even1]
      · rw [abs_of_nonpos h1, abs_of_nonpos h2, hΦc_even1, hΦc_even2]
    rw [hev]
    have hexp : Real.exp (-π * (q.1 ^ 2 + q.2 ^ 2)) =
        Real.exp (-π * q.1 ^ 2) * Real.exp (-π * q.2 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    field_simp [hp1.ne', hp2.ne']
  have hΦc_sub_g_sq_le : ∫ q : ℝ × ℝ, (Φc q - g q) ^ 2 ≤ (η / 2) ^ 2 / 2 := by
    have hdom_g : Integrable (fun q : ℝ × ℝ => (η / 2) ^ 2 * spinGauss2D 2 2 q) :=
      (spinGauss2D_integrable two_pos two_pos).const_mul _
    have hpt : ∀ q : ℝ × ℝ, (Φc q - g q) ^ 2 ≤ (η / 2) ^ 2 * spinGauss2D 2 2 q := by
      intro q
      rw [hΦc_eq_push q]
      let z : X :=
        (⟨Real.exp (-π * q.1 ^ 2), (Real.exp_pos _).le,
            Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q.1])⟩,
         ⟨Real.exp (-π * q.2 ^ 2), (Real.exp_pos _).le,
            Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q.2])⟩)
      have hdiff_z : |hC z - P z| ≤ η / 2 := by
        have hle := ContinuousMap.dist_apply_le_dist (f := hC) (g := P) z
        rw [Real.dist_eq] at hle
        exact hle.trans hP_dist.le
      have hfac : (push hC q - g q) ^ 2 =
          (hC z - P z) ^ 2 * spinGauss2D 2 2 q := by
        dsimp only [g, push, z, spinGauss2D]
        rw [← mul_sub, mul_pow, mul_comm, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hfac]
      have hsq : (hC z - P z) ^ 2 ≤ (η / 2) ^ 2 := by
        rw [← sq_abs (hC z - P z)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_z 2
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hint_diff : Integrable (fun q : ℝ × ℝ => (Φc q - g q) ^ 2) :=
      hdom_g.mono' ((hΦc_cont.sub hg_cont).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt q)
    have hG22 : ∫ q : ℝ × ℝ, spinGauss2D 2 2 q = 1 / 2 := by
      have hfac : spinGauss2D 2 2 =
          fun q : ℝ × ℝ => Real.exp (-(2 * π) * q.1 ^ 2) * Real.exp (-(2 * π) * q.2 ^ 2) := by
        ext q; unfold spinGauss2D; rw [← Real.exp_add]; congr 1; ring
      rw [hfac, Measure.volume_eq_prod,
          integral_prod_mul (fun u => Real.exp (-(2 * π) * u ^ 2))
            (fun v => Real.exp (-(2 * π) * v ^ 2)), integral_gaussian (2 * π)]
      rw [Real.mul_self_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne']
    calc ∫ q : ℝ × ℝ, (Φc q - g q) ^ 2
        ≤ ∫ q : ℝ × ℝ, (η / 2) ^ 2 * spinGauss2D 2 2 q := integral_mono hint_diff hdom_g hpt
      _ = (η / 2) ^ 2 * ∫ q : ℝ × ℝ, spinGauss2D 2 2 q := integral_const_mul _ _
      _ = (η / 2) ^ 2 / 2 := by rw [hG22]; ring
  -- Triangle inequality in `L²`: `√(∫ (Φ - g)²) ≤ √(∫ (Φ - Φc)²) + √(∫ (Φc - g)²)`
  have hΦ_sub_Φc_int : Integrable (fun q : ℝ × ℝ => (Φ q - Φc q) ^ 2) := by
    refine hΦ_sq.mono' ((hΦ_cont.sub hΦc_cont).pow 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := cutoff1D_mem_Icc R₀ q.1
    have h2 := cutoff1D_mem_Icc R₀ q.2
    have hprod : 0 ≤ cutoff1D R₀ q.1 * cutoff1D R₀ q.2 ∧ cutoff1D R₀ q.1 * cutoff1D R₀ q.2 ≤ 1 :=
      ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
    have hfac : (Φ q - Φc q) ^ 2 = (1 - cutoff1D R₀ q.1 * cutoff1D R₀ q.2) ^ 2 * Φ q ^ 2 := by
      dsimp [Φc]; ring
    rw [hfac]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hΦc_sub_g_int : Integrable (fun q : ℝ × ℝ => (Φc q - g q) ^ 2) := by
    have hdom_g : Integrable (fun q : ℝ × ℝ => (η / 2) ^ 2 * spinGauss2D 2 2 q) :=
      (spinGauss2D_integrable two_pos two_pos).const_mul _
    refine hdom_g.mono' ((hΦc_cont.sub hg_cont).pow 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [hΦc_eq_push q]
    let z : X :=
      (⟨Real.exp (-π * q.1 ^ 2), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q.1])⟩,
       ⟨Real.exp (-π * q.2 ^ 2), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q.2])⟩)
    have hdiff_z : |hC z - P z| ≤ η / 2 := by
      have hle := ContinuousMap.dist_apply_le_dist (f := hC) (g := P) z
      rw [Real.dist_eq] at hle
      exact hle.trans hP_dist.le
    have hfac : (push hC q - g q) ^ 2 = (hC z - P z) ^ 2 * spinGauss2D 2 2 q := by
      dsimp only [g, push, z, spinGauss2D]
      rw [← mul_sub, mul_pow, mul_comm, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hfac]
    have hsq : (hC z - P z) ^ 2 ≤ (η / 2) ^ 2 := by
      rw [← sq_abs (hC z - P z)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_z 2
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  refine ⟨g, hg_mem, hΦ_sub_g_sq, ?_⟩
  have hcs := integrable_mul_and_abs_integral_le_sqrt_mul_sqrt
    (f := fun q => Φ q - Φc q) (g := fun q => Φc q - g q)
    (hΦ_cont.sub hΦc_cont).aestronglyMeasurable (hΦc_cont.sub hg_cont).aestronglyMeasurable
    hΦ_sub_Φc_int hΦc_sub_g_int
  have hsq_exp : ∫ q : ℝ × ℝ, (Φ q - g q) ^ 2 ≤
      (Real.sqrt (∫ q, (Φ q - Φc q) ^ 2) + Real.sqrt (∫ q, (Φc q - g q) ^ 2)) ^ 2 := by
    have hsplit : (fun q : ℝ × ℝ => (Φ q - g q) ^ 2) =
        fun q => (Φ q - Φc q) ^ 2 + 2 * ((Φ q - Φc q) * (Φc q - g q)) + (Φc q - g q) ^ 2 := by
      ext q; ring
    have hadd1 : Integrable (fun q : ℝ × ℝ => (Φ q - Φc q) ^ 2 + 2 * ((Φ q - Φc q) * (Φc q - g q))) :=
      hΦ_sub_Φc_int.add (hcs.1.const_mul 2)
    rw [hsplit, integral_add hadd1 hΦc_sub_g_int,
        integral_add hΦ_sub_Φc_int (hcs.1.const_mul 2), integral_const_mul]
    have h1 := Real.sq_sqrt (integral_nonneg (μ := volume) fun q : ℝ × ℝ => sq_nonneg (Φ q - Φc q))
    have h2 := Real.sq_sqrt (integral_nonneg (μ := volume) fun q : ℝ × ℝ => sq_nonneg (Φc q - g q))
    have h3 := le_abs_self (∫ q : ℝ × ℝ, (Φ q - Φc q) * (Φc q - g q))
    nlinarith [hcs.2]
  have htri : Real.sqrt (∫ q : ℝ × ℝ, (Φ q - g q) ^ 2) ≤
      Real.sqrt (∫ q, (Φ q - Φc q) ^ 2) + Real.sqrt (∫ q, (Φc q - g q) ^ 2) := by
    calc Real.sqrt (∫ q : ℝ × ℝ, (Φ q - g q) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∫ q, (Φ q - Φc q) ^ 2) + Real.sqrt (∫ q, (Φc q - g q) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_exp
      _ = Real.sqrt (∫ q, (Φ q - Φc q) ^ 2) + Real.sqrt (∫ q, (Φc q - g q) ^ 2) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hlt1 : Real.sqrt (∫ q, (Φ q - Φc q) ^ 2) < η / 2 := by
    calc Real.sqrt (∫ q, (Φ q - Φc q) ^ 2)
        < Real.sqrt ((η / 2) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) hΦc_sq_lt
      _ = η / 2 := Real.sqrt_sq (by positivity)
  have hlt2 : Real.sqrt (∫ q, (Φc q - g q) ^ 2) < η / 2 := by
    calc Real.sqrt (∫ q, (Φc q - g q) ^ 2)
        ≤ Real.sqrt ((η / 2) ^ 2 / 2) := Real.sqrt_le_sqrt hΦc_sub_g_sq_le
      _ < Real.sqrt ((η / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = η / 2 := Real.sqrt_sq (by positivity)
  linarith

/-! ### Section 3: Plancherel contraction and `exists_thermalXSym_approx_L2` -/

/-- **Constructive `L²`-density of `spinThermalXSymSpan` (`spinnotes:L0a`(2), Steps II.2–II.3):**
for every `a ≥ 2`, `Φ ∈ SpinTestClass a`, and `η > 0`, there exists `g₀ ∈ spinThermalXSymSpan`
with `√(∫ p, (Φ p - g₀ p)²) < η`. -/
theorem exists_thermalXSym_approx_L2 {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {η : ℝ} (hη : 0 < η) :
    ∃ g₀ ∈ spinThermalXSymSpan,
      Continuous g₀ ∧
      Integrable (fun p : ℝ × ℝ => (Φ p - g₀ p) ^ 2) ∧
      Real.sqrt (∫ p : ℝ × ℝ, (Φ p - g₀ p) ^ 2) < η := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := spinTestClass_L1_le_M2 ha
  obtain ⟨hΦ_inf, _⟩ := hC₀ hΦ
  have hΦ_sq : Integrable (fun p : ℝ × ℝ => Φ p ^ 2) := by
    refine (hΦ.int.abs.const_mul (C₀ * spinM2 a Φ)).mono' (hΦ.cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (Φ p), sq]
    exact mul_le_mul_of_nonneg_right (hΦ_inf p) (abs_nonneg _)
  obtain ⟨g, hg_mem, hΦ_sub_g_sq, hΦ_sub_g_lt⟩ :=
    exists_gauss2D_approx_L2 hΦ.cont hΦ.d4_inv hΦ_sq hη
  obtain ⟨hg_cont, hg_int, hg_sq, hg₀_mem, hg_F2⟩ := spinGauss2DSpan_props hg_mem
  let g₀ : ℝ × ℝ → ℝ := fun p =>
    (1 / 4 : ℝ) * (g p + g p.swap -
      (𝓕 (spinToEuc g) (vE2ToProd.symm p)).re -
      (𝓕 (spinToEuc g) (vE2ToProd.symm p.swap)).re)
  have hgE_int : Integrable (spinToEuc g) :=
    (vVolume_preserving_e2ToProd.integrable_comp_of_integrable hg_int).ofReal
  have hΦE_int : Integrable (spinToEuc Φ) :=
    (vVolume_preserving_e2ToProd.integrable_comp_of_integrable hΦ.int).ofReal
  have hFg_cont : Continuous (𝓕 (spinToEuc g)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hgE_int
  have hvSymm_cont : Continuous (vE2ToProd.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) := by
    have : (vE2ToProd.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
        fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2] := by
      ext p i; fin_cases i <;> rfl
    rw [this]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hg₀_cont : Continuous g₀ := by
    dsimp only [g₀]
    refine continuous_const.mul (((hg_cont.add (hg_cont.comp continuous_swap)).sub
      (Complex.continuous_re.comp (hFg_cont.comp hvSymm_cont))).sub
      (Complex.continuous_re.comp (hFg_cont.comp (hvSymm_cont.comp continuous_swap))))
  -- Plancherel for `d = spinToEuc (Φ - g)` on `RadialSpace 1 = EuclideanSpace ℝ (Fin 2)`
  set d : RadialSpace 1 → ℂ := spinToEuc (fun p => Φ p - g p)
  have hd_eq : d = spinToEuc Φ - spinToEuc g := by
    ext x; simp [d, spinToEuc]
  have hd_int : Integrable d := by rw [hd_eq]; exact hΦE_int.sub hgE_int
  have hFd_eq : 𝓕 d = -spinToEuc Φ - 𝓕 (spinToEuc g) := by
    ext ξ
    have hFΦ : 𝓕 (spinToEuc Φ) ξ = -spinToEuc Φ ξ := congr_fun hΦ.fourier_odd ξ
    rw [hd_eq, Pi.sub_apply, Pi.neg_apply, ← hFΦ,
        Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hi1 : Integrable (fun v : RadialSpace 1 =>
        Real.fourierChar (-⟪v, ξ⟫) • spinToEuc Φ v) :=
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        (L := innerₗ (RadialSpace 1)) continuous_inner ξ).mpr hΦE_int
    have hi2 : Integrable (fun v : RadialSpace 1 =>
        Real.fourierChar (-⟪v, ξ⟫) • spinToEuc g v) :=
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        (L := innerₗ (RadialSpace 1)) continuous_inner ξ).mpr hgE_int
    simp_rw [Pi.sub_apply, smul_sub]
    exact integral_sub hi1 hi2
  have hd_memLp : MemLp d 2 volume := by
    have hd_cont : Continuous d := by
      have hv : Continuous (vE2ToProd : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) :=
        ((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).prodMk
          ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)
      exact Complex.continuous_ofReal.comp ((hΦ.cont.sub hg_cont).comp hv)
    rw [memLp_two_iff_integrable_sq_norm hd_cont.aestronglyMeasurable]
    have hnorm : (fun x : EuclideanSpace ℝ (Fin 2) => ‖d x‖ ^ 2) =
        (fun p : ℝ × ℝ => (Φ p - g p) ^ 2) ∘ vE2ToProd := by
      ext x
      simp only [d, spinToEuc, Function.comp_apply, vE2ToProd_apply,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change Integrable (fun x : EuclideanSpace ℝ (Fin 2) => ‖d x‖ ^ 2) volume
    rw [hnorm]
    exact vVolume_preserving_e2ToProd.integrable_comp_of_integrable hΦ_sub_g_sq
  have hFd_sq_int : Integrable (fun p : ℝ × ℝ => ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2) := by
    have hdom : Integrable (fun p : ℝ × ℝ => 2 * (Φ p ^ 2 + ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖ ^ 2)) :=
      (hΦ_sq.add hg_F2).const_mul 2
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hcontFd : Continuous (𝓕 d) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hd_int
      exact ((continuous_norm.comp (hcontFd.comp hvSymm_cont)).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), hFd_eq]
      simp only [Pi.sub_apply, Pi.neg_apply]
      have htri : ‖-spinToEuc Φ (vE2ToProd.symm p) - 𝓕 (spinToEuc g) (vE2ToProd.symm p)‖ ≤
          |Φ p| + ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖ := by
        calc ‖-spinToEuc Φ (vE2ToProd.symm p) - 𝓕 (spinToEuc g) (vE2ToProd.symm p)‖
            ≤ ‖-spinToEuc Φ (vE2ToProd.symm p)‖ + ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖ := norm_sub_le _ _
          _ = |Φ p| + ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖ := by
              rw [norm_neg]; simp [spinToEuc, vE2ToProd_symm_apply_zero, vE2ToProd_symm_apply_one]
      have hsq_abs : |Φ p| ^ 2 = Φ p ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|Φ p| - ‖𝓕 (spinToEuc g) (vE2ToProd.symm p)‖),
        norm_nonneg (-spinToEuc Φ (vE2ToProd.symm p) - 𝓕 (spinToEuc g) (vE2ToProd.symm p))]
  have hFd_memLp : MemLp (𝓕 d) 2 volume := by
    have hcontFd : Continuous (𝓕 d) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hd_int
    rw [memLp_two_iff_integrable_sq_norm hcontFd.aestronglyMeasurable]
    have hcomp := vVolume_preserving_e2ToProd.integrable_comp_of_integrable hFd_sq_int
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) => ‖𝓕 d x‖ ^ 2) =
        (fun p : ℝ × ℝ => ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2) ∘ vE2ToProd := by
      ext x; simp
    change Integrable (fun x : EuclideanSpace ℝ (Fin 2) => ‖𝓕 d x‖ ^ 2) volume
    rw [heq]; exact hcomp
  have hplanch : ∫ p : ℝ × ℝ, ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 = ∫ p : ℝ × ℝ, (Φ p - g p) ^ 2 := by
    have htoLp := toLp_fourier_eq_of_integrable (w := 1) hd_int hd_memLp hFd_memLp
    have hnorm_eq : ‖hFd_memLp.toLp (𝓕 d)‖ = ‖hd_memLp.toLp d‖ := by
      rw [← htoLp]
      exact (Lp.fourierTransformₗᵢ (RadialSpace 1) ℂ).norm_map _
    have hlp_sq : ∀ {f : RadialSpace 1 → ℂ} (hf : MemLp f 2 volume),
        ‖hf.toLp f‖ ^ 2 = ∫ x : RadialSpace 1, ‖f x‖ ^ 2 := by
      intro f hf
      have hinner : ‖hf.toLp f‖ ^ 2 = (@inner ℂ _ _ (hf.toLp f) (hf.toLp f)).re := by
        change ‖hf.toLp f‖ ^ 2 = RCLike.re (@inner ℂ _ _ (hf.toLp f) (hf.toLp f))
        rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hint_in := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
      rw [hinner, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_in]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      change RCLike.re (@inner ℂ _ _ (f x) (f x)) = ‖f x‖ ^ 2
      rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hsq_eq : ∫ x : RadialSpace 1, ‖𝓕 d x‖ ^ 2 = ∫ x : RadialSpace 1, ‖d x‖ ^ 2 := by
      rw [← hlp_sq hFd_memLp, ← hlp_sq hd_memLp, hnorm_eq]
    have hL : ∫ p : ℝ × ℝ, ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 = ∫ x : RadialSpace 1, ‖𝓕 d x‖ ^ 2 := by
      rw [← vVolume_preserving_e2ToProd.integral_comp' (g := fun p => ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2)]
      simp
    have hR : ∫ x : RadialSpace 1, ‖d x‖ ^ 2 = ∫ p : ℝ × ℝ, (Φ p - g p) ^ 2 := by
      rw [← vVolume_preserving_e2ToProd.integral_comp' (g := fun p => (Φ p - g p) ^ 2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [d, spinToEuc, vE2ToProd_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hL, hsq_eq, hR]
  -- Pointwise `(Φ - g₀)² ≤ ¼ ((Φ - g)² + (Φ∘swap - g∘swap)² + ‖𝓕 d‖² + ‖𝓕 d ∘ swap‖²)`
  have hswap_mp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      (1 / 4 : ℝ) * (((Φ p - g p) ^ 2 + (Φ p.swap - g p.swap) ^ 2) +
        (‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 + ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2))) := by
    have h1 := hswap_mp.integrable_comp_of_integrable hΦ_sub_g_sq
    have h2 := hswap_mp.integrable_comp_of_integrable hFd_sq_int
    exact ((hΦ_sub_g_sq.add h1).add (hFd_sq_int.add h2)).const_mul _
  have hpt_contr : ∀ p : ℝ × ℝ,
      (Φ p - g₀ p) ^ 2 ≤
        (1 / 4 : ℝ) * (((Φ p - g p) ^ 2 + (Φ p.swap - g p.swap) ^ 2) +
          (‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 + ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2)) := by
    intro p
    have hΦ_eq : Φ p - g₀ p = (1 / 4 : ℝ) *
        ((Φ p - g p) + (Φ p.swap - g p.swap) -
          (𝓕 d (vE2ToProd.symm p)).re - (𝓕 d (vE2ToProd.symm p.swap)).re) := by
      have hFd1 : (𝓕 d (vE2ToProd.symm p)).re = -Φ p - (𝓕 (spinToEuc g) (vE2ToProd.symm p)).re := by
        rw [hFd_eq]; simp [spinToEuc, vE2ToProd_symm_apply_zero, vE2ToProd_symm_apply_one]
      have hFd2 : (𝓕 d (vE2ToProd.symm p.swap)).re =
          -Φ p.swap - (𝓕 (spinToEuc g) (vE2ToProd.symm p.swap)).re := by
        rw [hFd_eq]; simp [spinToEuc, vE2ToProd_symm_apply_zero, vE2ToProd_symm_apply_one, Prod.swap]
      have hsw : Φ p.swap = Φ p := hΦ.d4_inv.2.2 p.1 p.2
      dsimp only [g₀]
      rw [hFd1, hFd2, hsw]; ring
    rw [hΦ_eq]
    set a1 := Φ p - g p
    set a2 := Φ p.swap - g p.swap
    set a3 := -(𝓕 d (vE2ToProd.symm p)).re
    set a4 := -(𝓕 d (vE2ToProd.symm p.swap)).re
    have h4 : ((1 / 4 : ℝ) * (a1 + a2 + a3 + a4)) ^ 2 ≤
        (1 / 4 : ℝ) * ((a1 ^ 2 + a2 ^ 2) + (a3 ^ 2 + a4 ^ 2)) := by
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
        sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
    have hre1 : a3 ^ 2 ≤ ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 := by
      dsimp only [a3]; rw [neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hre2 : a4 ^ 2 ≤ ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2 := by
      dsimp only [a4]; rw [neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hstep : (1 / 4 : ℝ) * (a1 + a2 - (𝓕 d (vE2ToProd.symm p)).re - (𝓕 d (vE2ToProd.symm p.swap)).re) =
        (1 / 4 : ℝ) * (a1 + a2 + a3 + a4) := by dsimp [a3, a4]; ring
    rw [hstep]
    linarith
  have hΦ_sub_g₀_sq : Integrable (fun p : ℝ × ℝ => (Φ p - g₀ p) ^ 2) :=
    hdom_int.mono' ((hΦ.cont.sub hg₀_cont).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_contr p)
  have hle : ∫ p : ℝ × ℝ, (Φ p - g₀ p) ^ 2 ≤ ∫ p : ℝ × ℝ, (Φ p - g p) ^ 2 := by
    have h1 : Integrable (fun p : ℝ × ℝ => (Φ p.swap - g p.swap) ^ 2) :=
      hswap_mp.integrable_comp_of_integrable hΦ_sub_g_sq
    have h2 : Integrable (fun p : ℝ × ℝ => ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2) :=
      hswap_mp.integrable_comp_of_integrable hFd_sq_int
    have hsw1 : ∫ p : ℝ × ℝ, (Φ p.swap - g p.swap) ^ 2 = ∫ p : ℝ × ℝ, (Φ p - g p) ^ 2 :=
      hswap_mp.integral_comp' (g := fun p => (Φ p - g p) ^ 2)
    have hsw2 : ∫ p : ℝ × ℝ, ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2 =
        ∫ p : ℝ × ℝ, ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 :=
      hswap_mp.integral_comp' (g := fun p => ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2)
    calc ∫ p : ℝ × ℝ, (Φ p - g₀ p) ^ 2
        ≤ ∫ p : ℝ × ℝ, (1 / 4 : ℝ) * (((Φ p - g p) ^ 2 + (Φ p.swap - g p.swap) ^ 2) +
            (‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 + ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2)) :=
          integral_mono hΦ_sub_g₀_sq hdom_int hpt_contr
      _ = (1 / 4 : ℝ) * (((∫ p : ℝ × ℝ, (Φ p - g p) ^ 2) + (∫ p : ℝ × ℝ, (Φ p.swap - g p.swap) ^ 2)) +
            ((∫ p : ℝ × ℝ, ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2) + (∫ p : ℝ × ℝ, ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2))) := by
          have ha1 : Integrable (fun p : ℝ × ℝ => (Φ p - g p) ^ 2 + (Φ p.swap - g p.swap) ^ 2) :=
            hΦ_sub_g_sq.add h1
          have ha2 : Integrable (fun p : ℝ × ℝ =>
              ‖𝓕 d (vE2ToProd.symm p)‖ ^ 2 + ‖𝓕 d (vE2ToProd.symm p.swap)‖ ^ 2) :=
            hFd_sq_int.add h2
          rw [integral_const_mul, integral_add ha1 ha2,
              integral_add hΦ_sub_g_sq h1, integral_add hFd_sq_int h2]
      _ = ∫ p : ℝ × ℝ, (Φ p - g p) ^ 2 := by rw [hsw1, hsw2, hplanch]; ring
  refine ⟨g₀, hg₀_mem, hg₀_cont, hΦ_sub_g₀_sq, ?_⟩
  exact (Real.sqrt_le_sqrt hle).trans_lt hΦ_sub_g_lt

/-- info: 'FormalResearch.ModularBootstrap.Spin.exists_thermalXSym_approx_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.exists_thermalXSym_approx_L2

end FormalResearch.ModularBootstrap.Spin
