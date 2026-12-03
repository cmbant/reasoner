module

public import FormalResearch.ModularBootstrap.Integrality.Kernel.BasicBound
public import FormalResearch.ModularBootstrap.Poincare.CrossingContinuation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Zero-mass Poincare identification and joint crossing (`int:poinc` (1)–(2), Lemma INT-5A)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, Lemma INT-5A (`int:poinc`,
lines 51–101), parts (1)–(2).
Design: `FormalResearch/ModularBootstrap/POINCARE_LAYER_DESIGN.md` (§1 table, §2 row P6a, §3a).

Completes INT-6 package 2 by instantiating the shared elementary common-shift Poincare layer
(`Poincare/{BottomRows,Unfolding,CrossingContinuation}`) at
`A₀ = (B₀ + J₀)/2`, `B₀' = (B₀ - J₀)/2`, `s(E') = (E' - B₀)/2 ≥ 0` (`|J₀| ≤ B₀ ≤ E' ≤ B`)
and integrating against `-dη(E') = dηm(E') - dηp(E')` for finite positive measures `ηp, ηm`
supported a.e. on `[B₀, B]` with equal mass `ηp.real univ = ηm.real univ`.

Note on signs (double flip, matching `integrality_lattice.tex` identically):
1. `psiAB A₀ B₀' ((E' - B₀)/2) J₀ τ = √y e^{2πi J₀ x} (e^{-2π B₀ y} - e^{-2π E' y})`,
   so integrating against `-dη = dηm - dηp` cancels the `B₀` term (equal mass) and yields
   `f_η(τ) = √y e^{2πi J₀ x} (∫ e^{-2π y E'} dηp - ∫ e^{-2π y E'} dηm)`.
2. `commonShiftDelta c A₀ B₀' ((E' - B₀)/2) E J = K_{c,E,J}(B₀) - K_{c,E,J}(E')`
   (`commonShiftDelta_eq_poincKernel_sub`), so integrating `rhoAB` against `-dη = dηm - dηp`
   cancels `K(B₀)` and yields `poincOpSigned J0 ηp ηm E J / √(E² - J²)`, the `dE`-density
   corresponding to `poincOpSigned J0 ηp ηm E J` against `dω_J(E) = dE / √(E² - J²)`.

Proved here:
1. **Part (1) (`int:poinc`(1)):** `poincSeedSigned_eq_integral_psiAB`, `norm_poincSeedSigned_le`,
   `summable_norm_liftSeed_poincSeedSigned` (absolute convergence),
   `tendstoLocallyUniformly_poincareSum_poincSeedSigned` (local uniform convergence on `ℍ`),
   `poincareSum_poincSeedSigned_smul` (`SL(2, ℤ)`-invariance).
2. **Part (2) (`int:poinc`(2)):**
   - Density bridge (`integral_rhoAB_sub_eq_poincOpSigned`): Fubini in `E'` and `c` using
     `abs_poincKernel_sub_one_le` on `K(B₀) - K(E')` (uniform `O(B E / c²)` majorant).
   - Fourier–Laplace expansion (`poincareSum_poincSeedSigned_expansion` and `omegaMeasure` form)
     with absolute convergence of the `E`-integral and `J`-sum.
   - Atomless spectral measure `K η` (`poincKernelRowPos`/`Neg` on each row `J` against `dω_J`,
     and 2D measures `poincKernelMeasurePos`/`Neg` on `ℝ × ℝ`):
     `nullSingletonClass_poincKernelRowPos`/`Neg`, `nullSingletonClass_poincKernelMeasurePos`/`Neg`,
     `poincKernelMeasure_origin_eq_zero` (no atom, in particular none at `(0, 0)`), and local
     finiteness on `[|J|, R]` (including near `E = 0` at `J = 0`).
   - Absolute convergence of the joint Laplace transform and crossing integrand for all real
     `β_L, β_R > 0`, and **joint crossing** `∫ X_{β_L, β_R} d(η + K η) = 0`
     (`poincOpSigned_crossing`, `poincOpSigned_crossing_omegaMeasure`,
     `poincKernelMeasure_crossing`, plus `poincOpFunc_crossing` and `poincOpAddFunc_crossing`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology UpperHalfPlane ModularGroup EisensteinSeries
open scoped BigOperators Real ENNReal MatrixGroups UpperHalfPlane

namespace FormalResearch.ModularBootstrap.Integrality.Kernel

open FormalResearch.ModularBootstrap.Poincare
open FormalResearch.ModularBootstrap.Spin
open FormalResearch.NumberTheory

/-! ## Section 1: Hyperbolic row measure `dω_J` and chiral embedding -/

/-- The hyperbolic row measure `dω_J(E) = dE / √(E² - J²)` supported on `(|J|, ∞)`
(`integrality_lattice.tex`, `int:lat`, `int:poinc`). -/
noncomputable def omegaMeasure (J : ℤ) : Measure ℝ :=
  (volume.restrict (Ioi |(J : ℝ)|)).withDensity
    (fun E => ENNReal.ofReal ((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹))

/-- Chiral coordinate map `E ↦ ((E + J)/2, (E - J)/2)` for spin row `J : ℤ`. -/
noncomputable def chiralMap (J : ℤ) (E : ℝ) : ℝ × ℝ :=
  ((E + (J : ℝ)) / 2, (E - (J : ℝ)) / 2)

lemma continuous_chiralMap (J : ℤ) : Continuous (chiralMap J) := by
  unfold chiralMap
  fun_prop

lemma measurable_chiralMap (J : ℤ) : Measurable (chiralMap J) :=
  (continuous_chiralMap J).measurable

lemma injective_chiralMap (J : ℤ) : Function.Injective (chiralMap J) := by
  intro E₁ E₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [chiralMap] at h1 h2
  linarith

lemma measurable_omegaDensity (J : ℤ) :
    Measurable (fun E : ℝ => ENNReal.ofReal ((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const)).inv

lemma nullSingletonClass_omegaMeasure (J : ℤ) : NullSingletonClass (omegaMeasure J) := by
  constructor
  intro x
  refine withDensity_absolutelyContinuous _ _ ?_
  exact Measure.restrict_le_self.absolutelyContinuous (measure_singleton x)

/-- Helper: Bochner integral commutes with `ℝ → ℂ` coercion. -/
private lemma integral_complex_ofReal {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

lemma integral_omegaMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : ℤ) (f : ℝ → F) :
    ∫ E, f E ∂(omegaMeasure J) =
      ∫ E in Ioi |(J : ℝ)|, ((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹) • f E := by
  unfold omegaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_omegaDensity J)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma integral_omegaMeasure_real (J : ℤ) (f : ℝ → ℝ) :
    ∫ E, f E ∂(omegaMeasure J) =
      ∫ E in Ioi |(J : ℝ)|, f E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  rw [integral_omegaMeasure_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

lemma integrable_omegaMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : ℤ) (f : ℝ → F) :
    Integrable f (omegaMeasure J) ↔
      IntegrableOn (fun E : ℝ => ((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹) • f E) (Ioi |(J : ℝ)|) := by
  unfold omegaMeasure
  rw [integrable_withDensity_iff_integrable_smul' (measurable_omegaDensity J)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun E => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma integrable_omegaMeasure_real_iff (J : ℤ) (f : ℝ → ℝ) :
    Integrable f (omegaMeasure J) ↔
      IntegrableOn (fun E : ℝ => f E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Ioi |(J : ℝ)|) := by
  rw [integrable_omegaMeasure_iff]
  refine integrable_congr (Eventually.of_forall fun E => ?_)
  dsimp only
  rw [smul_eq_mul, div_eq_inv_mul]

/-! ## Section 2: Zero-mass Poincare seed `f_η` and Part (1) (`int:poinc`(1)) -/

/-- Zero-mass Poincare seed `f_η(τ) = √y e^{2πi J₀ x} ∫ e^{-2π y E'} dη(E')`
for `η = ηp - ηm` (Lemma INT-5A, `int:poinc`(1)). -/
noncomputable def poincSeedSigned (J0 : ℤ) (ηp ηm : Measure ℝ) (τ : ℍ) : ℂ :=
  ((Real.sqrt τ.im : ℝ) : ℂ) *
    Complex.exp (2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ)) *
    (((∫ E', Real.exp (-(2 * π * τ.im * E')) ∂ηp) -
      (∫ E', Real.exp (-(2 * π * τ.im * E')) ∂ηm) : ℝ) : ℂ)

/-- `T`-periodicity of `poincSeedSigned J0 ηp ηm`. -/
theorem poincSeedSigned_T_smul (J0 : ℤ) (ηp ηm : Measure ℝ) (τ : ℍ) :
    poincSeedSigned J0 ηp ηm (T • τ) = poincSeedSigned J0 ηp ηm τ := by
  unfold poincSeedSigned
  rw [re_T_smul, im_T_smul]
  have hexp : Complex.exp (2 * π * Complex.I * (J0 : ℂ) * ((τ.re + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ)) := by
    have hsplit : 2 * π * Complex.I * (J0 : ℂ) * ((τ.re + 1 : ℝ) : ℂ) =
        2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ) + (J0 : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Pointwise identity expressing `psiAB` at `A₀ = (B₀ + J₀)/2`, `B₀' = (B₀ - J₀)/2`,
`s = (E' - B₀)/2` as the real exponential difference `√y e^{2πi J₀ x} (e^{-2π y B₀} - e^{-2π y E'})`. -/
lemma psiAB_eq_seed_sub (J0 : ℤ) (B0 E' : ℝ) (τ : ℍ) :
    psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 τ =
      ((Real.sqrt τ.im : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ)) *
        (((Real.exp (-(2 * π * τ.im * B0)) - Real.exp (-(2 * π * τ.im * E')) : ℝ) : ℂ)) := by
  unfold psiAB
  have hAB : (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) + (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) = (B0 : ℂ) := by
    push_cast; ring
  rw [hAB]
  have hexp1 : Complex.exp (-(2 * π * (B0 : ℂ)) * (τ.im : ℂ)) =
      ((Real.exp (-(2 * π * τ.im * B0)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hexp1, mul_assoc (((Real.sqrt τ.im : ℝ) : ℂ) *
    Complex.exp (2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ)))]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring

/-- Uniform-in-`E'` weight-3 bound on `psiAB` for `0 ≤ B₀ ≤ E' ≤ B` (holds for all `τ : ℍ`). -/
lemma norm_psiAB_seed_le (J0 : ℤ) {B0 B E' : ℝ}
    (hB0 : 0 ≤ B0) (hE'0 : B0 ≤ E') (hE'B : E' ≤ B) (τ : ℍ) :
    ‖psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 τ‖ ≤
      2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) := by
  have hy : 0 < τ.im := τ.im_pos
  rw [psiAB_eq_seed_sub]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  have hphase : ‖Complex.exp (2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hphase, mul_one]
  have hdiff_nn : 0 ≤ Real.exp (-(2 * π * τ.im * B0)) - Real.exp (-(2 * π * τ.im * E')) := by
    have : -(2 * π * τ.im * E') ≤ -(2 * π * τ.im * B0) := by
      have : 0 ≤ 2 * π * τ.im := by positivity
      nlinarith
    linarith [Real.exp_le_exp.mpr this]
  have hdiff_le : Real.exp (-(2 * π * τ.im * B0)) - Real.exp (-(2 * π * τ.im * E')) ≤
      2 * π * (B - B0) * τ.im := by
    have hfac : Real.exp (-(2 * π * τ.im * B0)) - Real.exp (-(2 * π * τ.im * E')) =
        Real.exp (-(2 * π * τ.im * B0)) * (1 - Real.exp (-(2 * π * τ.im * (E' - B0)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hfac]
    have h1 : Real.exp (-(2 * π * τ.im * B0)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ 2 * π * τ.im * B0 := by positivity
      linarith
    have h2 : 1 - Real.exp (-(2 * π * τ.im * (E' - B0))) ≤ 2 * π * τ.im * (E' - B0) := by
      linarith [Real.add_one_le_exp (-(2 * π * τ.im * (E' - B0)))]
    have h2_nn : 0 ≤ 1 - Real.exp (-(2 * π * τ.im * (E' - B0))) := by
      have : -(2 * π * τ.im * (E' - B0)) ≤ 0 := by
        have : 0 ≤ 2 * π * τ.im * (E' - B0) := mul_nonneg (by positivity) (by linarith)
        linarith
      linarith [Real.exp_le_one_iff.mpr this]
    calc Real.exp (-(2 * π * τ.im * B0)) * (1 - Real.exp (-(2 * π * τ.im * (E' - B0))))
        ≤ 1 * (2 * π * τ.im * (E' - B0)) :=
          mul_le_mul h1 h2 h2_nn zero_le_one
      _ = 2 * π * (E' - B0) * τ.im := by ring
      _ ≤ 2 * π * (B - B0) * τ.im := by gcongr
  have hrpow : Real.sqrt τ.im * τ.im = τ.im ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hy.ne']
    norm_num
  rw [abs_of_nonneg hdiff_nn]
  calc Real.sqrt τ.im * (Real.exp (-(2 * π * τ.im * B0)) - Real.exp (-(2 * π * τ.im * E')))
      ≤ Real.sqrt τ.im * (2 * π * (B - B0) * τ.im) :=
        mul_le_mul_of_nonneg_left hdiff_le (Real.sqrt_nonneg _)
    _ = 2 * π * (B - B0) * (Real.sqrt τ.im * τ.im) := by ring
    _ = 2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) := by rw [hrpow]

/-- Integrability of `E' ↦ exp(-2π y E')` on `[B₀, B]` under a finite measure. -/
private lemma integrable_exp_seed {B0 B : ℝ} (hB0 : 0 ≤ B0) {η : Measure ℝ} [IsFiniteMeasure η]
    (hsupp : ∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) {y : ℝ} (hy : 0 < y) :
    Integrable (fun E' : ℝ => Real.exp (-(2 * π * y * E'))) η := by
  refine (integrable_const (1 : ℝ)).mono'
    (by fun_prop : Continuous fun E' : ℝ => Real.exp (-(2 * π * y * E'))).aestronglyMeasurable ?_
  filter_upwards [hsupp] with E' hE'
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by
    have : 0 ≤ 2 * π * y * E' := mul_nonneg (by positivity) (hB0.trans hE'.1)
    linarith)

/-- Integrability of `E' ↦ psiAB A₀ B₀' ((E' - B₀)/2) J₀ τ` on `[B₀, B]` under a finite measure. -/
lemma integrable_psiAB_seed (J0 : ℤ) {B0 B : ℝ} (hB0 : 0 ≤ B0)
    {η : Measure ℝ} [IsFiniteMeasure η] (hsupp : ∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) (τ : ℍ) :
    Integrable (fun E' : ℝ =>
      psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 τ) η := by
  have hcont : Continuous (fun E' : ℝ =>
      psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 τ) := by
    simp_rw [psiAB_eq_seed_sub]
    fun_prop
  refine (integrable_const (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [hsupp] with E' hE'
  exact norm_psiAB_seed_le J0 hB0 hE'.1 hE'.2 τ

/-- **Seed representation via `psiAB` (`int:poinc`(1)):** integrating `psiAB` at
`A₀ = (B₀ + J₀)/2`, `B₀' = (B₀ - J₀)/2`, `s(E') = (E' - B₀)/2` against `-dη = dηm - dηp`
cancels the `B₀` term by equal mass and recovers `poincSeedSigned J0 ηp ηm`. -/
theorem poincSeedSigned_eq_integral_psiAB (J0 : ℤ) {B0 B : ℝ} (hB0 : 0 ≤ B0)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (τ : ℍ) :
    poincSeedSigned J0 ηp ηm τ =
      (∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂ηm) -
      (∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂ηp) := by
  set pref : ℂ := ((Real.sqrt τ.im : ℝ) : ℂ) *
    Complex.exp (2 * π * Complex.I * (J0 : ℂ) * (τ.re : ℂ))
  have hcalc : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      ∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂η =
        pref * (((η.real Set.univ * Real.exp (-(2 * π * τ.im * B0)) -
          ∫ E', Real.exp (-(2 * π * τ.im * E')) ∂η : ℝ) : ℂ)) := by
    intro η _ hsupp
    simp_rw [psiAB_eq_seed_sub]
    rw [integral_const_mul]
    congr 1
    rw [integral_complex_ofReal]
    congr 1
    rw [integral_sub (integrable_const _) (integrable_exp_seed hB0 hsupp τ.im_pos),
      integral_const, smul_eq_mul]
  rw [hcalc ηm hsm, hcalc ηp hsp, hzero]
  unfold poincSeedSigned
  simp only [pref]
  push_cast
  ring

/-- Global weight-3 seed bound for `poincSeedSigned J0 ηp ηm` (Lemma INT-5A, proof of (1)):
`‖f_η(τ)‖ ≤ 2π (B - B₀) (ηp.real univ + ηm.real univ) (Im τ)^(3/2)` for every `τ : ℍ`. -/
theorem norm_poincSeedSigned_le (J0 : ℤ) {B0 B : ℝ} (hB0 : 0 ≤ B0)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (τ : ℍ) :
    ‖poincSeedSigned J0 ηp ηm τ‖ ≤
      (2 * π * (B - B0) * (ηp.real Set.univ + ηm.real Set.univ)) * τ.im ^ (3 / 2 : ℝ) := by
  rw [poincSeedSigned_eq_integral_psiAB J0 hB0 hzero hsp hsm τ]
  have hbound : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      ‖∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂η‖ ≤
        (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ)) * η.real Set.univ := by
    intro η _ hsupp
    calc ‖∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 τ ∂η‖
        ≤ ∫ E', ‖psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 τ‖ ∂η := norm_integral_le_integral_norm _
      _ ≤ ∫ _E', (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ)) ∂η := by
          refine integral_mono_ae (integrable_psiAB_seed J0 hB0 hsupp τ).norm (integrable_const _) ?_
          filter_upwards [hsupp] with E' hE'
          exact norm_psiAB_seed_le J0 hB0 hE'.1 hE'.2 τ
      _ = η.real Set.univ * (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ)) := by
          rw [integral_const, smul_eq_mul]
      _ = (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ)) * η.real Set.univ := mul_comm _ _
  calc ‖(∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂ηm) -
        (∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂ηp)‖
      ≤ ‖∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂ηm‖ +
        ‖∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 τ ∂ηp‖ := norm_sub_le _ _
    _ ≤ (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ)) * ηm.real Set.univ +
        (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ)) * ηp.real Set.univ :=
        add_le_add (hbound ηm hsm) (hbound ηp hsp)
    _ = (2 * π * (B - B0) * (ηp.real Set.univ + ηm.real Set.univ)) * τ.im ^ (3 / 2 : ℝ) := by
        ring

/-- **Lemma INT-5A (`int:poinc`(1)), absolute convergence:** for a zero-mass signed measure
`η = ηp - ηm` supported a.e. on `[B₀, B]` with `|J₀| ≤ B₀`, the Poincare series
`P[η](τ)` converges absolutely at every `τ : ℍ`. -/
theorem summable_norm_liftSeed_poincSeedSigned (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (τ : ℍ) :
    Summable fun v : gammaSet 1 1 0 => ‖liftSeed (poincSeedSigned J0 ηp ηm) v τ‖ :=
  summable_norm_liftSeed
    (C := 2 * π * (B - B0) * (ηp.real Set.univ + ηm.real Set.univ))
    (fun τ' _ => norm_poincSeedSigned_le J0 ((abs_nonneg _).trans hB0) hzero hsp hsm τ')

/-- **Lemma INT-5A (`int:poinc`(1)), local uniform convergence:** the partial sums of
`P[η](τ)` converge locally uniformly on `ℍ`. -/
theorem tendstoLocallyUniformly_poincareSum_poincSeedSigned (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B) :
    TendstoLocallyUniformly
      (fun (F : Finset (gammaSet 1 1 0)) (τ : ℍ) =>
        (1 / 2 : ℂ) * ∑ v ∈ F, liftSeed (poincSeedSigned J0 ηp ηm) v τ)
      (poincareSum (poincSeedSigned J0 ηp ηm)) atTop :=
  tendstoLocallyUniformly_poincareSum fun _ =>
    ⟨2 * π * (B - B0) * (ηp.real Set.univ + ηm.real Set.univ),
      fun τ' _ => norm_poincSeedSigned_le J0 ((abs_nonneg _).trans hB0) hzero hsp hsm τ'⟩

/-- **Lemma INT-5A (`int:poinc`(1)), `SL(2, ℤ)`-invariance:**
`poincareSum (poincSeedSigned J0 ηp ηm) (g • τ) = poincareSum (poincSeedSigned J0 ηp ηm) τ`
for all `g : SL(2, ℤ)` and `τ : ℍ`. -/
theorem poincareSum_poincSeedSigned_smul (J0 : ℤ) (ηp ηm : Measure ℝ) (g : SL(2, ℤ)) (τ : ℍ) :
    poincareSum (poincSeedSigned J0 ηp ηm) (g • τ) =
      poincareSum (poincSeedSigned J0 ηp ηm) τ :=
  poincareSum_smul (poincSeedSigned_T_smul J0 ηp ηm) g τ

/-- Commuting `poincareSum` with `∫ · ∂ηm - ∫ · ∂ηp`:
`P[η](τ) = ∫ P[ψ_{A₀, B₀', s(E')}] dηm - ∫ P[ψ_{A₀, B₀', s(E')}] dηp`. -/
theorem poincareSum_poincSeedSigned_eq_integral_sub (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (τ : ℍ) :
    poincareSum (poincSeedSigned J0 ηp ηm) τ =
      (∫ E', poincareSum (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) τ ∂ηm) -
      (∫ E', poincareSum (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) τ ∂ηp) := by
  have hB0_nn : 0 ≤ B0 := (abs_nonneg _).trans hB0
  have hswap : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      (∑' v : gammaSet 1 1 0, ∫ E', liftSeed
          (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0) v τ ∂η) =
        ∫ E', ∑' v : gammaSet 1 1 0, liftSeed
          (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0) v τ ∂η := by
    intro η _ hsupp
    have hint : ∀ v : gammaSet 1 1 0, Integrable (fun E' : ℝ => liftSeed
        (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0) v τ) η := fun v =>
      integrable_psiAB_seed J0 hB0_nn hsupp (gammaOfRow v • τ)
    set C0 : ℝ := 2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
      r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * η.real Set.univ
    have hsum : Summable fun v : gammaSet 1 1 0 =>
        ∫ E', ‖liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ‖ ∂η := by
      refine (summable_norm_row_rpow.mul_left C0).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _) fun v => ?_
      have hle : ∀ᵐ E' ∂η,
          ‖liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ‖ ≤
          2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
            (r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * ‖v.1‖ ^ (-3 : ℝ)) := by
        filter_upwards [hsupp] with E' hE'
        exact norm_liftSeed_le_strip τ.im_pos (by positivity)
          (fun τ' _ => norm_psiAB_seed_le J0 hB0_nn hE'.1 hE'.2 τ')
          (by simp [mem_verticalStrip_iff]) le_rfl v
      calc ∫ E', ‖liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ‖ ∂η
          ≤ ∫ _E', (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
              (r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * ‖v.1‖ ^ (-3 : ℝ))) ∂η :=
            integral_mono_ae (hint v).norm (integrable_const _) hle
        _ = η.real Set.univ * (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
              (r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * ‖v.1‖ ^ (-3 : ℝ))) := by
            rw [integral_const, smul_eq_mul]
        _ = C0 * ‖v.1‖ ^ (-3 : ℝ) := by simp only [C0]; ring
    exact integral_tsum_of_summable_integral_norm hint hsum
  have hsum_int : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      Summable fun v : gammaSet 1 1 0 =>
        ∫ E', liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ ∂η := by
    intro η _ hsupp
    refine Summable.of_norm ?_
    have hint : ∀ v : gammaSet 1 1 0, Integrable (fun E' : ℝ => liftSeed
        (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0) v τ) η := fun v =>
      integrable_psiAB_seed J0 hB0_nn hsupp (gammaOfRow v • τ)
    set C0 : ℝ := 2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
      r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * η.real Set.univ
    refine (summable_norm_row_rpow.mul_left C0).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ᵐ E' ∂η,
        ‖liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ‖ ≤
        2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
          (r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * ‖v.1‖ ^ (-3 : ℝ)) := by
      filter_upwards [hsupp] with E' hE'
      exact norm_liftSeed_le_strip τ.im_pos (by positivity)
        (fun τ' _ => norm_psiAB_seed_le J0 hB0_nn hE'.1 hE'.2 τ')
        (by simp [mem_verticalStrip_iff]) le_rfl v
    calc ∫ E', ‖liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ‖ ∂η
        ≤ ∫ _E', (2 * π * (B - B0) * τ.im ^ (3 / 2 : ℝ) *
            (r ⟨⟨|τ.re|, τ.im⟩, τ.im_pos⟩ ^ (-3 : ℝ) * ‖v.1‖ ^ (-3 : ℝ))) ∂η :=
          integral_mono_ae (hint v).norm (integrable_const _) hle
      _ = C0 * ‖v.1‖ ^ (-3 : ℝ) := by rw [integral_const, smul_eq_mul]; simp only [C0]; ring
  unfold poincareSum
  have hterm : (fun v : gammaSet 1 1 0 => liftSeed (poincSeedSigned J0 ηp ηm) v τ) =
      fun v =>
        (∫ E', liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ ∂ηm) -
        (∫ E', liftSeed (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) v τ ∂ηp) := by
    ext v
    exact poincSeedSigned_eq_integral_psiAB J0 hB0_nn hzero hsp hsm (gammaOfRow v • τ)
  rw [hterm, (hsum_int ηm hsm).tsum_sub (hsum_int ηp hsp),
    hswap ηm hsm, hswap ηp hsp, integral_const_mul, integral_const_mul, mul_sub]

/-! ## Section 3: Spectral density bridge (`rhoAB` to `poincOpSigned`, `int:K-def`) -/

/-- Single-modulus bridge between `rhoABTerm` and `poincKernel` (`int:K-def`, `int:poinc`(2)):
for `|J₀| ≤ B₀ ≤ E'` and `|J| < E`,
`rhoABTerm c A₀ B₀' ((E' - B₀)/2) J₀ E J = (1/√(E² - J²)) · (2 S(J₀, J; c)/c) · (K(B₀) - K(E'))`. -/
lemma rhoABTerm_eq_poincKernel_sub (c : ℕ+) (J0 J : ℤ) {B0 E' E : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hE' : B0 ≤ E') (hE : |(J : ℝ)| < E) :
    rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 E J =
      (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
        ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
          (poincKernel c J0 E J B0 - poincKernel c J0 E J E')) : ℝ) : ℂ) := by
  unfold rhoABTerm
  rw [commonShiftDelta_eq_poincKernel_sub (c : ℕ) J0 J hB0 hE' hE.le, ← klooReal_coe (c : ℕ) J0 J]
  push_cast
  ring

/-- Uniform-in-`E'` `O(B E / c²)` Fubini majorant for `rhoABTerm`, obtained directly from
`abs_poincKernel_sub_one_le` applied to `K(B₀) - K(E')` (`POINCARE_LAYER_DESIGN.md` §3a). -/
lemma norm_rhoABTerm_le_of_poincKernel (c : ℕ+) (J0 J : ℤ) {B0 B E' E : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hE'0 : B0 ≤ E') (hE'B : E' ≤ B) (hE : |(J : ℝ)| < E) :
    ‖rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 E J‖ ≤
      (32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * (((c : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [rhoABTerm_eq_poincKernel_sub c J0 J hB0 hE'0 hE, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹)]
  have hK1 : |poincKernel c J0 E J B0 - 1| ≤ 8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 :=
    (abs_poincKernel_sub_one_le c J0 J hE.le hB0 (hE'0.trans hE'B)).trans (min_le_right _ _)
  have hK2 : |poincKernel c J0 E J E' - 1| ≤ 8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 :=
    (abs_poincKernel_sub_one_le c J0 J hE.le (hB0.trans hE'0) hE'B).trans (min_le_right _ _)
  have hKdiff : |poincKernel c J0 E J B0 - poincKernel c J0 E J E'| ≤
      16 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 := by
    have hrew : poincKernel c J0 E J B0 - poincKernel c J0 E J E' =
        (poincKernel c J0 E J B0 - 1) - (poincKernel c J0 E J E' - 1) := by ring
    rw [hrew]
    calc |(poincKernel c J0 E J B0 - 1) - (poincKernel c J0 E J E' - 1)|
        ≤ |poincKernel c J0 E J B0 - 1| + |poincKernel c J0 E J E' - 1| := abs_sub _ _
      _ ≤ 8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 + 8 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 :=
          add_le_add hK1 hK2
      _ = 16 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2 := by ring
  have hkloo := abs_two_mul_klooReal_div_le c J0 J
  calc (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
        (|2 * klooReal c J0 J / ((c : ℕ) : ℝ)| *
          |poincKernel c J0 E J B0 - poincKernel c J0 E J E'|)
      ≤ (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
        (2 * (16 * π ^ 2 * B * E / ((c : ℕ) : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hkloo hKdiff (abs_nonneg _) (by norm_num)
    _ = (32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * (((c : ℕ) : ℝ) ^ 2)⁻¹ := by
        ring

/-- **Density identification (`int:K-def`, `int:poinc`(2)):** integrating `rhoAB` against
`-dη = dηm - dηp` cancels `K(B₀)` by equal mass and yields
`poincOpSigned J0 ηp ηm E J / √(E² - J²)` (converting P4's `dE`-density to `dω_J`-density). -/
theorem integral_rhoAB_sub_eq_poincOpSigned (J0 J : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {E : ℝ} (hE : |(J : ℝ)| < E) :
    (∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 E J ∂ηm) -
    (∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((E' - B0) / 2) J0 E J ∂ηp) =
      ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hB_nn : 0 ≤ B := ((abs_nonneg _).trans hB0).trans hB
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans hE.le
  -- Step 1: swap `∫ · ∂η` and `∑' c : ℕ+` using the uniform `O(B E / c²)` bound from `abs_poincKernel_sub_one_le`.
  have hswap : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      (∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J ∂η) =
        ∑' c : ℕ+, ∫ E', rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂η := by
    intro η _ hsupp
    have hint : ∀ c : ℕ+, Integrable (fun E' : ℝ =>
        rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) η := fun c => by
      have hae : (fun E' : ℝ => rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) =ᵐ[η]
          fun E' => (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
            ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
              (poincKernel c J0 E J B0 - poincKernel c J0 E J E')) : ℝ) : ℂ) := by
        filter_upwards [hsupp] with E' hE'
        exact rhoABTerm_eq_poincKernel_sub c J0 J hB0 hE'.1 hE
      have hcont : Continuous (fun E' : ℝ => (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
          ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
            (poincKernel c J0 E J B0 - poincKernel c J0 E J E')) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul
            (continuous_const.sub (poincKernel_continuous c J0 E J))))
      refine (integrable_const ((32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (((c : ℕ) : ℝ) ^ 2)⁻¹)).mono' (hcont.aestronglyMeasurable.congr hae.symm) ?_
      filter_upwards [hsupp] with E' hE'
      exact norm_rhoABTerm_le_of_poincKernel c J0 J hB0 hE'.1 hE'.2 hE
    have hsum_norm : Summable fun c : ℕ+ =>
        ∫ E', ‖rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂η := by
      set M : ℝ := (32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * η.real Set.univ
      refine (tsum_inv_sq_le_two.1.mul_left M).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _) fun c => ?_
      calc ∫ E', ‖rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂η
          ≤ ∫ _E', ((32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
              (((c : ℕ) : ℝ) ^ 2)⁻¹) ∂η := by
            refine integral_mono_ae (hint c).norm (integrable_const _) ?_
            filter_upwards [hsupp] with E' hE'
            exact norm_rhoABTerm_le_of_poincKernel c J0 J hB0 hE'.1 hE'.2 hE
        _ = η.real Set.univ * ((32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
              (((c : ℕ) : ℝ) ^ 2)⁻¹) := by rw [integral_const, smul_eq_mul]
        _ = M * (((c : ℕ) : ℝ) ^ 2)⁻¹ := by simp only [M]; ring
    exact (integral_tsum_of_summable_integral_norm hint hsum_norm).symm
  -- Step 2: evaluate each `c`-term integral difference.
  have hterm_eq : ∀ c : ℕ+,
      (∫ E', rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J ∂ηm) -
      (∫ E', rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J ∂ηp) =
        ((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ : ℂ) * ((poincTermSigned c J0 ηp ηm E J : ℝ) : ℂ) := by
    intro c
    have hcalc : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
        (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
        ∫ E', rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J ∂η =
          (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ * ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
            (η.real Set.univ * poincKernel c J0 E J B0 -
              ∫ E', poincKernel c J0 E J E' ∂η)) : ℝ) : ℂ) := by
      intro η _ hsupp
      have hae : (fun E' : ℝ => rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) =ᵐ[η]
          fun E' => (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
            ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
              (poincKernel c J0 E J B0 - poincKernel c J0 E J E')) : ℝ) : ℂ) := by
        filter_upwards [hsupp] with E' hE'
        exact rhoABTerm_eq_poincKernel_sub c J0 J hB0 hE'.1 hE
      rw [integral_congr_ae hae, integral_complex_ofReal]
      congr 1
      rw [integral_const_mul, integral_const_mul,
        integral_sub (integrable_const _) (poincKernel_integrable c J0 E J η),
        integral_const, smul_eq_mul]
    rw [hcalc ηm hsm, hcalc ηp hsp, hzero]
    unfold poincTermSigned
    push_cast
    ring
  -- Step 3: combine via `Summable.tsum_sub` and push `Complex.ofReal` through `tsum`.
  have hsum_term : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      Summable fun c : ℕ+ =>
        ∫ E', rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J ∂η := by
    intro η _ hsupp
    refine Summable.of_norm ?_
    set M : ℝ := (32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) * η.real Set.univ
    refine (tsum_inv_sq_le_two.1.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun c => ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : Integrable (fun E' : ℝ =>
        rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) η := by
      have hae : (fun E' : ℝ => rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) =ᵐ[η]
          fun E' => (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
            ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
              (poincKernel c J0 E J B0 - poincKernel c J0 E J E')) : ℝ) : ℂ) := by
        filter_upwards [hsupp] with E' hE'
        exact rhoABTerm_eq_poincKernel_sub c J0 J hB0 hE'.1 hE
      have hcont : Continuous (fun E' : ℝ => (((Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))⁻¹ *
          ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
            (poincKernel c J0 E J B0 - poincKernel c J0 E J E')) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul
            (continuous_const.sub (poincKernel_continuous c J0 E J))))
      refine (integrable_const ((32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
          (((c : ℕ) : ℝ) ^ 2)⁻¹)).mono' (hcont.aestronglyMeasurable.congr hae.symm) ?_
      filter_upwards [hsupp] with E' hE'
      exact norm_rhoABTerm_le_of_poincKernel c J0 J hB0 hE'.1 hE'.2 hE
    calc ∫ E', ‖rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂η
        ≤ ∫ _E', ((32 * π ^ 2 * B * E / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) *
            (((c : ℕ) : ℝ) ^ 2)⁻¹) ∂η := by
          refine integral_mono_ae hint.norm (integrable_const _) ?_
          filter_upwards [hsupp] with E' hE'
          exact norm_rhoABTerm_le_of_poincKernel c J0 J hB0 hE'.1 hE'.2 hE
      _ = M * (((c : ℕ) : ℝ) ^ 2)⁻¹ := by rw [integral_const, smul_eq_mul]; simp only [M]; ring
  have hsp_J0 : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B := by
    filter_upwards [hsp] with E' hE'; exact ⟨hB0.trans hE'.1, hE'.2⟩
  have hsm_J0 : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B := by
    filter_upwards [hsm] with E' hE'; exact ⟨hB0.trans hE'.1, hE'.2⟩
  have hsum_op : Summable fun c : ℕ+ => poincTermSigned c J0 ηp ηm E J :=
    summable_poincTermSigned J0 hzero hB_nn hsp_J0 hsm_J0 hE.le
  rw [hswap ηm hsm, hswap ηp hsp, ← (hsum_term ηm hsm).tsum_sub (hsum_term ηp hsp)]
  simp_rw [hterm_eq]
  rw [tsum_mul_left]
  have hcoe : (∑' c : ℕ+, ((poincTermSigned c J0 ηp ηm E J : ℝ) : ℂ)) =
      ((poincOpSigned J0 ηp ηm E J : ℝ) : ℂ) := by
    unfold poincOpSigned
    exact (Complex.ofRealCLM.map_tsum hsum_op).symm
  rw [hcoe]
  push_cast
  ring

/-! ## Section 4: Unified Fubini engine for `rhoAB` integrated against `-dη` -/

/-- Joint `AEStronglyMeasurable` of `(E', E) ↦ rhoAB A₀ B₀' ((E' - B₀)/2) J₀ E J` on
`η.prod (volume.restrict (Ioi |J|))`. -/
lemma aestronglyMeasurable_prod_rhoAB (J0 J : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) {η : Measure ℝ} [IsFiniteMeasure η]
    (hsupp : ∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ =>
        rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((p.1 - B0) / 2) J0 p.2 J)
      (η.prod (volume.restrict (Ioi |(J : ℝ)|))) := by
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(η.prod (volume.restrict (Ioi |(J : ℝ)|))),
      (B0 ≤ p.1 ∧ p.1 ≤ B) ∧ |(J : ℝ)| < p.2 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(η.prod (volume.restrict (Ioi |(J : ℝ)|))),
        B0 ≤ p.1 ∧ p.1 ≤ B := QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hsupp
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(η.prod (volume.restrict (Ioi |(J : ℝ)|))),
        |(J : ℝ)| < p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hterm_meas : ∀ c : ℕ+, AEStronglyMeasurable
      (fun p : ℝ × ℝ =>
        rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((p.1 - B0) / 2) J0 p.2 J)
      (η.prod (volume.restrict (Ioi |(J : ℝ)|))) := fun c => by
    have hae : (fun p : ℝ × ℝ =>
        rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((p.1 - B0) / 2) J0 p.2 J) =ᵐ[η.prod (volume.restrict (Ioi |(J : ℝ)|))]
        fun p : ℝ × ℝ => (((Real.sqrt (p.2 ^ 2 - (J : ℝ) ^ 2))⁻¹ *
          ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
            (poincKernel c J0 p.2 J B0 - poincKernel c J0 p.2 J p.1)) : ℝ) : ℂ) := by
      filter_upwards [hprod_ae] with p hp
      exact rhoABTerm_eq_poincKernel_sub c J0 J hB0 hp.1.1 hp.2
    have hmeas : Measurable (fun p : ℝ × ℝ => (((Real.sqrt (p.2 ^ 2 - (J : ℝ) ^ 2))⁻¹ *
        ((2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
          (poincKernel c J0 p.2 J B0 - poincKernel c J0 p.2 J p.1)) : ℝ) : ℂ)) := by
      have hsq : Measurable (fun p : ℝ × ℝ => (Real.sqrt (p.2 ^ 2 - (J : ℝ) ^ 2))⁻¹) :=
        ((Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).sub measurable_const)).inv)
      have hK1 : Measurable (fun p : ℝ × ℝ => poincKernel c J0 p.2 J B0) :=
        ((poincKernel_continuous_joint c J0 J).comp
          (continuous_snd.prodMk continuous_const)).measurable
      have hK2 : Measurable (fun p : ℝ × ℝ => poincKernel c J0 p.2 J p.1) :=
        ((poincKernel_continuous_joint c J0 J).comp
          (continuous_snd.prodMk continuous_fst)).measurable
      exact Complex.measurable_ofReal.comp (hsq.mul (measurable_const.mul (hK1.sub hK2)))
    exact hmeas.aestronglyMeasurable.congr hae.symm
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N (p : ℝ × ℝ) => ∑ k ∈ Finset.range N,
      rhoABTerm (natEquivPNat k) (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
        (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((p.1 - B0) / 2) J0 p.2 J)
    (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => hterm_meas (natEquivPNat k)) ?_
  filter_upwards [hprod_ae] with p hp
  have hs : 0 ≤ (p.1 - B0) / 2 := by linarith [hp.1.1]
  have hsum : Summable fun c : ℕ+ =>
      rhoABTerm c (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((p.1 - B0) / 2) J0 p.2 J :=
    (summable_norm_rhoABTerm _ _ hs J0 J hp.2).of_norm
  have hhas : HasSum (fun k : ℕ =>
      rhoABTerm (natEquivPNat k) (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
        (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((p.1 - B0) / 2) J0 p.2 J)
      (rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
        ((p.1 - B0) / 2) J0 p.2 J) := by
    unfold rhoAB
    rw [← natEquivPNat.tsum_eq]
    exact (natEquivPNat.summable_iff.mpr hsum).hasSum
  exact hhas.tendsto_sum_nat

/-- Real square roots of `A₀ = (B₀ + J₀)/2 ≥ 0` and `B₀' = (B₀ - J₀)/2 ≥ 0` have zero imaginary
part, so P4's `integrableOn_and_integral_exp_mul_norm_rhoAB_le` simplifies to an explicit
`O((B - B₀) / α · exp(-α |J| / 4))` uniform bound on `E' ∈ [B₀, B]`. -/
lemma integral_exp_mul_norm_rhoAB_seed_le (J0 J : ℤ) {B0 B E' α : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hE'0 : B0 ≤ E') (hE'B : E' ≤ B) (hα : 0 < α) :
    IntegrableOn
      (fun E : ℝ => Real.exp (-α * E) *
        ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J‖) (Ioi |(J : ℝ)|) ∧
    ∫ E in Ioi |(J : ℝ)|, Real.exp (-α * E) *
        ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J‖ ≤
      (64 * π ^ 2 * (B - B0) / α) * Real.exp (-(α * |(J : ℝ)| / 4)) := by
  have hA0 : 0 ≤ (B0 + (J0 : ℝ)) / 2 := by linarith [neg_le_abs (J0 : ℝ)]
  have hB0' : 0 ≤ (B0 - (J0 : ℝ)) / 2 := by linarith [le_abs_self (J0 : ℝ)]
  have hρA : ((Real.sqrt ((B0 + (J0 : ℝ)) / 2) : ℝ) : ℂ) ^ 2 =
      (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hA0]
  have hρB : ((Real.sqrt ((B0 - (J0 : ℝ)) / 2) : ℝ) : ℂ) ^ 2 =
      (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hB0']
  have h := integrableOn_and_integral_exp_mul_norm_rhoAB_le hρA hρB
    (by linarith : 0 ≤ (E' - B0) / 2) hα J0 J
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Complex.ofReal_im, abs_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, Real.exp_zero, mul_one]
  have hs_le : (E' - B0) / 2 ≤ (B - B0) / 2 := by linarith
  have hfac : 128 * π ^ 2 * ((E' - B0) / 2) / α ≤ 64 * π ^ 2 * (B - B0) / α := by
    have : 128 * π ^ 2 * ((E' - B0) / 2) / α = 64 * π ^ 2 * (E' - B0) / α := by ring
    rw [this]
    gcongr
  exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

/-- Summability of `J ↦ exp(-β |J|)` over `J : ℤ` for `β > 0`. -/
private lemma summable_exp_neg_abs_int' {β : ℝ} (hβ : 0 < β) :
    Summable fun J : ℤ => Real.exp (-β * |(J : ℝ)|) := by
  set r : ℝ := Real.exp (-β)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hcomp : (fun J : ℤ => Real.exp (-β * |(J : ℝ)|)) = fun J : ℤ => r ^ J.natAbs := by
    ext J
    rw [← Real.exp_nat_mul]
    congr 1
    have hna : (J.natAbs : ℝ) = |(J : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    rw [hna]; ring
  rw [hcomp, summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hgeom, by simpa using hgeom⟩

/-- Unified Fubini + `J`-summability theorem for any measurable weight family `w : ℤ → ℝ → ℂ`
bounded by a sum of two decaying exponentials `C₁ e^{-α₁ E} + C₂ e^{-α₂ E}` on `E > |J|`.
Covers both the Fourier–Laplace expansion (`w J E = e^{2πi J x} e^{-2π y E}`) and real
joint-Laplace crossing (`w J E = spinThermalX βL βR ((E+J)/2) ((E-J)/2)`). -/
lemma fubini_weight_poincOpSigned (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {w : ℤ → ℝ → ℂ} {C1 C2 α1 α2 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hw_meas : ∀ J : ℤ, AEStronglyMeasurable (w J) (volume.restrict (Ioi |(J : ℝ)|)))
    (hw_le : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ‖w J E‖ ≤ C1 * Real.exp (-α1 * E) + C2 * Real.exp (-α2 * E)) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
        w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ))
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        ‖w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)‖) ∧
    (∫ E', (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) ∂ηm) -
    (∫ E', (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) ∂ηp) =
      ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) := by
  set M : ℤ → ℝ := fun J =>
    C1 * ((64 * π ^ 2 * (B - B0) / α1) * Real.exp (-(α1 * |(J : ℝ)| / 4))) +
    C2 * ((64 * π ^ 2 * (B - B0) / α2) * Real.exp (-(α2 * |(J : ℝ)| / 4)))
  have hM_nn : ∀ J, 0 ≤ M J := fun J => by
    have : 0 ≤ B - B0 := by linarith
    positivity
  have hM_sum : Summable M := by
    have hs1 : Summable fun J : ℤ => Real.exp (-(α1 * |(J : ℝ)| / 4)) := by
      simpa only [show ∀ J : ℤ, -(α1 * |(J : ℝ)| / 4) = -(α1 / 4) * |(J : ℝ)| by intro J; ring]
        using summable_exp_neg_abs_int' (by positivity : 0 < α1 / 4)
    have hs2 : Summable fun J : ℤ => Real.exp (-(α2 * |(J : ℝ)| / 4)) := by
      simpa only [show ∀ J : ℤ, -(α2 * |(J : ℝ)| / 4) = -(α2 / 4) * |(J : ℝ)| by intro J; ring]
        using summable_exp_neg_abs_int' (by positivity : 0 < α2 / 4)
    exact ((hs1.mul_left _).mul_left _).add ((hs2.mul_left _).mul_left _)
  -- Step 1: for fixed `J` and `E' ∈ [B₀, B]`, bound `∫ E in Ioi |J|, ‖w J E * rhoAB ...‖ ≤ M J`.
  have hslice : ∀ (J : ℤ) {E' : ℝ}, B0 ≤ E' → E' ≤ B →
      IntegrableOn (fun E : ℝ => w J E *
        rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) (Ioi |(J : ℝ)|) ∧
      ∫ E in Ioi |(J : ℝ)|, ‖w J E *
        rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J‖ ≤ M J := by
    intro J E' hE'0 hE'B
    have hs : 0 ≤ (E' - B0) / 2 := by linarith
    have h1 := integral_exp_mul_norm_rhoAB_seed_le J0 J hB0 hE'0 hE'B hα1
    have h2 := integral_exp_mul_norm_rhoAB_seed_le J0 J hB0 hE'0 hE'B hα2
    have hdom_int : IntegrableOn (fun E : ℝ =>
        C1 * (Real.exp (-α1 * E) *
          ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J‖) +
        C2 * (Real.exp (-α2 * E) *
          ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J‖)) (Ioi |(J : ℝ)|) :=
      (h1.1.const_mul C1).add (h2.1.const_mul C2)
    have hle : ∀ᵐ E ∂(volume.restrict (Ioi |(J : ℝ)|)),
        ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J‖ ≤
        C1 * (Real.exp (-α1 * E) *
          ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J‖) +
        C2 * (Real.exp (-α2 * E) *
          ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [norm_mul]
      calc ‖w J E‖ * ‖rhoAB _ _ _ _ _ _‖
          ≤ (C1 * Real.exp (-α1 * E) + C2 * Real.exp (-α2 * E)) * ‖rhoAB _ _ _ _ _ _‖ :=
            mul_le_mul_of_nonneg_right (hw_le J E hE) (norm_nonneg _)
        _ = _ := by ring
    have hint : IntegrableOn (fun E : ℝ => w J E *
        rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) (Ioi |(J : ℝ)|) :=
      hdom_int.mono' ((hw_meas J).mul (aestronglyMeasurable_rhoAB _ _ hs J0 J)) hle
    refine ⟨hint, ?_⟩
    calc ∫ E in Ioi |(J : ℝ)|, ‖w J E * rhoAB _ _ _ _ _ _‖
        ≤ ∫ E in Ioi |(J : ℝ)|,
            (C1 * (Real.exp (-α1 * E) * ‖rhoAB _ _ _ _ _ _‖) +
             C2 * (Real.exp (-α2 * E) * ‖rhoAB _ _ _ _ _ _‖)) :=
          integral_mono_ae hint.norm hdom_int hle
      _ = C1 * (∫ E in Ioi |(J : ℝ)|, Real.exp (-α1 * E) * ‖rhoAB _ _ _ _ _ _‖) +
          C2 * (∫ E in Ioi |(J : ℝ)|, Real.exp (-α2 * E) * ‖rhoAB _ _ _ _ _ _‖) := by
          rw [integral_add (h1.1.const_mul C1) (h2.1.const_mul C2),
            integral_const_mul, integral_const_mul]
      _ ≤ M J := add_le_add (mul_le_mul_of_nonneg_left h1.2 hC1) (mul_le_mul_of_nonneg_left h2.2 hC2)
  -- Step 2: joint integrability on `η.prod (volume.restrict (Ioi |J|))` for any finite `η` on `[B₀, B]`.
  have hprod_int : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) → ∀ J : ℤ,
      Integrable (fun p : ℝ × ℝ => w J p.2 *
        rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((p.1 - B0) / 2) J0 p.2 J)
        (η.prod (volume.restrict (Ioi |(J : ℝ)|))) := by
    intro η _ hsupp J
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => w J p.2 *
        rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((p.1 - B0) / 2) J0 p.2 J)
        (η.prod (volume.restrict (Ioi |(J : ℝ)|))) :=
      ((hw_meas J).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (aestronglyMeasurable_prod_rhoAB J0 J hB0 hsupp)
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hsupp] with E' hE'
      exact (hslice J hE'.1 hE'.2).1
    · refine (integrable_const (M J)).mono' hmeas.norm.integral_prod_right' ?_
      filter_upwards [hsupp] with E' hE'
      rw [Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)]
      exact (hslice J hE'.1 hE'.2).2
  -- Step 3: for each `J`, `E ↦ w J E * (poincOpSigned / √(E² - J²))` is integrable on `Ioi |J|`
  -- with `L¹`-norm ≤ `M J * (ηp.real univ + ηm.real univ)`.
  have hrow_int_and_norm : ∀ J : ℤ,
      IntegrableOn (fun E : ℝ =>
        w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ))
        (Ioi |(J : ℝ)|) ∧
      ∫ E in Ioi |(J : ℝ)|,
        ‖w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
        M J * (ηm.real Set.univ + ηp.real Set.univ) := by
    intro J
    have hp := hprod_int ηp hsp J
    have hm := hprod_int ηm hsm J
    have hsub := hm.integral_prod_right.sub hp.integral_prod_right
    have hae : (fun E : ℝ =>
        (∫ E', w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂ηm) -
        (∫ E', w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂ηp)) =ᵐ[volume.restrict (Ioi |(J : ℝ)|)]
        fun E : ℝ =>
          w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [integral_const_mul, integral_const_mul, ← mul_sub,
        integral_rhoAB_sub_eq_poincOpSigned J0 J hB0 hB hzero hsp hsm hE]
    have hint_J : IntegrableOn (fun E : ℝ =>
        w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ))
        (Ioi |(J : ℝ)|) := hsub.congr hae
    refine ⟨hint_J, ?_⟩
    have hnorm_ae : (fun E : ℝ =>
        ‖w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)‖) ≤ᵐ[volume.restrict (Ioi |(J : ℝ)|)]
        fun E : ℝ =>
          (∫ E', ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂ηm) +
          (∫ E', ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂ηp) := by
      filter_upwards [hae] with E hE
      rw [← hE]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
    have hdom_swap : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
        (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
        ∫ E in Ioi |(J : ℝ)|, (∫ E', ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂η) ≤
          M J * η.real Set.univ := by
      intro η _ hsupp
      rw [← integral_integral_swap (hprod_int η hsupp J).norm]
      calc ∫ E', (∫ E in Ioi |(J : ℝ)|, ‖w J E * rhoAB _ _ _ _ _ _‖) ∂η
          ≤ ∫ _E', M J ∂η := by
            refine integral_mono_ae (hprod_int η hsupp J).norm.integral_prod_left
              (integrable_const _) ?_
            filter_upwards [hsupp] with E' hE'
            exact (hslice J hE'.1 hE'.2).2
        _ = η.real Set.univ * M J := by rw [integral_const, smul_eq_mul]
        _ = M J * η.real Set.univ := mul_comm _ _
    calc ∫ E in Ioi |(J : ℝ)|,
            ‖w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)‖
        ≤ ∫ E in Ioi |(J : ℝ)|,
            ((∫ E', ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂ηm) +
             (∫ E', ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ∂ηp)) :=
          integral_mono_ae hint_J.norm
            (hm.norm.integral_prod_right.add hp.norm.integral_prod_right) hnorm_ae
      _ = (∫ E in Ioi |(J : ℝ)|, ∫ E', ‖w J E * rhoAB _ _ _ _ _ _‖ ∂ηm) +
          (∫ E in Ioi |(J : ℝ)|, ∫ E', ‖w J E * rhoAB _ _ _ _ _ _‖ ∂ηp) :=
          integral_add hm.norm.integral_prod_right hp.norm.integral_prod_right
      _ ≤ M J * ηm.real Set.univ + M J * ηp.real Set.univ :=
          add_le_add (hdom_swap ηm hsm) (hdom_swap ηp hsp)
      _ = M J * (ηm.real Set.univ + ηp.real Set.univ) := by ring
  -- Step 4: swap `∫ · ∂η` with `∑' J : ℤ` and `∫ E in Ioi |J|`, then subtract.
  have hswap_J : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      (∫ E', (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J) ∂η) =
        ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          w J E * (∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂η) := by
    intro η _ hsupp
    have hint_J : ∀ J : ℤ, Integrable (fun E' : ℝ => ∫ E in Ioi |(J : ℝ)|,
        w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J) η := fun J =>
      (hprod_int η hsupp J).integral_prod_left
    have hsum_J : Summable fun J : ℤ => ∫ E', ‖∫ E in Ioi |(J : ℝ)|,
        w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
          ((E' - B0) / 2) J0 E J‖ ∂η := by
      refine (hM_sum.mul_right (η.real Set.univ)).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _) fun J => ?_
      calc ∫ E', ‖∫ E in Ioi |(J : ℝ)|, w J E * rhoAB _ _ _ _ _ _‖ ∂η
          ≤ ∫ _E', M J ∂η := by
            refine integral_mono_ae (hint_J J).norm (integrable_const _) ?_
            filter_upwards [hsupp] with E' hE'
            exact (norm_integral_le_integral_norm _).trans (hslice J hE'.1 hE'.2).2
        _ = M J * η.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    rw [← integral_tsum_of_summable_integral_norm hint_J hsum_J]
    refine tsum_congr fun J => ?_
    rw [integral_integral_swap (hprod_int η hsupp J)]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    exact integral_const_mul _ _
  have hsum_row : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        w J E * (∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂η) := by
    intro η _ hsupp
    refine Summable.of_norm ?_
    refine (hM_sum.mul_right (η.real Set.univ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun J => ?_
    have heq : (∫ E in Ioi |(J : ℝ)|, w J E * (∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂η)) =
        ∫ E', (∫ E in Ioi |(J : ℝ)|, w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) ∂η := by
      rw [integral_integral_swap (hprod_int η hsupp J)]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      exact (integral_const_mul _ _).symm
    rw [heq]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ E', ‖∫ E in Ioi |(J : ℝ)|, w J E * rhoAB _ _ _ _ _ _‖ ∂η
        ≤ ∫ _E', M J ∂η := by
          refine integral_mono_ae (hprod_int η hsupp J).integral_prod_left.norm
            (integrable_const _) ?_
          filter_upwards [hsupp] with E' hE'
          exact (norm_integral_le_integral_norm _).trans (hslice J hE'.1 hE'.2).2
      _ = M J * η.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  refine ⟨fun J => (hrow_int_and_norm J).1, ?_, ?_⟩
  · refine (hM_sum.mul_right (ηm.real Set.univ + ηp.real Set.univ)).of_nonneg_of_le
      (fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)
      fun J => (hrow_int_and_norm J).2
  · rw [hswap_J ηm hsm, hswap_J ηp hsp, ← (hsum_row ηm hsm).tsum_sub (hsum_row ηp hsp)]
    refine tsum_congr fun J => ?_
    have hm_int : IntegrableOn (fun E : ℝ =>
        w J E * ∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂ηm) (Ioi |(J : ℝ)|) := by
      refine (hprod_int ηm hsm J).integral_prod_right.congr (Eventually.of_forall fun E => ?_)
      dsimp only
      exact integral_const_mul _ _
    have hp_int : IntegrableOn (fun E : ℝ =>
        w J E * ∫ E', rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
          (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J ∂ηp) (Ioi |(J : ℝ)|) := by
      refine (hprod_int ηp hsp J).integral_prod_right.congr (Eventually.of_forall fun E => ?_)
      dsimp only
      exact integral_const_mul _ _
    rw [← integral_sub hm_int hp_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
    rw [← mul_sub, integral_rhoAB_sub_eq_poincOpSigned J0 J hB0 hB hzero hsp hsm hE]

/-! ## Section 5: Spectral Fourier–Laplace expansion (`int:poinc`(2)) -/

/-- **Lemma INT-5A (`int:poinc`(2)), Fourier–Laplace expansion:**
for `|J₀| ≤ B₀ ≤ B` and finite positive measures `ηp, ηm` supported a.e. on `[B₀, B]` with
equal mass, the Poincare series `P[η](τ)` has the absolutely convergent spectral expansion
`P[η](τ) = f_η(τ) + √y ∑_{J ∈ ℤ} e^{2πi J x} ∫_{|J|}^∞ e^{-2π y E} (K η)(E, J) / √(E² - J²) dE`
with no additional constant term. -/
theorem poincareSum_poincSeedSigned_expansion (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (τ : ℍ) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
        Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
          ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ))
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        ‖Complex.exp (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)) *
          (Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
            ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ))‖) ∧
    poincareSum (poincSeedSigned J0 ηp ηm) τ =
      poincSeedSigned J0 ηp ηm τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑' J : ℤ,
            Complex.exp (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)) *
              ∫ E in Ioi |(J : ℝ)|,
                Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hy : 0 < τ.im := τ.im_pos
  have hB0_nn : 0 ≤ B0 := (abs_nonneg _).trans hB0
  set w : ℤ → ℝ → ℂ := fun J E =>
    Complex.exp (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)) *
      Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ))
  have hw_meas : ∀ J : ℤ, AEStronglyMeasurable (w J) (volume.restrict (Ioi |(J : ℝ)|)) := fun J =>
    (by fun_prop : Continuous (w J)).aestronglyMeasurable
  have hw_le : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ‖w J E‖ ≤ 1 * Real.exp (-(2 * π * τ.im) * E) + 0 * Real.exp (-1 * E) := by
    intro J E _
    simp only [w, norm_mul, Complex.norm_exp, one_mul, zero_mul, add_zero]
    have h1 : (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)).re = 0 := by simp
    have h2 : (-(2 * π * (τ.im : ℂ)) * (E : ℂ)).re = -(2 * π * τ.im) * E := by simp
    rw [h1, h2, Real.exp_zero, one_mul]
  have hfub := fubini_weight_poincOpSigned J0 hB0 hB hzero hsp hsm
    zero_le_one le_rfl (by positivity : 0 < 2 * π * τ.im) zero_lt_one hw_meas hw_le
  have hrow_int : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
        ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ))
      (Ioi |(J : ℝ)|) := by
    intro J
    have hJ := (hfub.1 J).const_mul (Complex.exp (-(2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ))))
    refine hJ.congr (Eventually.of_forall fun E => ?_)
    simp only [w, ← mul_assoc, ← Complex.exp_add, neg_add_cancel_left]
  refine ⟨hrow_int, ?_, ?_⟩
  · refine hfub.2.1.congr fun J => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    simp only [w, mul_assoc]
  · rw [poincareSum_poincSeedSigned_eq_integral_sub J0 hB0 hB hzero hsp hsm τ]
    have hm_AB : (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) - (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) = (J0 : ℂ) := by
      push_cast; ring
    have hexp_ae : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
        (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
        (∫ E', poincareSum (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) τ ∂η) =
          (∫ E', psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 τ ∂η) +
          ((Real.sqrt τ.im : ℝ) : ℂ) *
            ∫ E', (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
              w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
                (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) ∂η := by
      intro η _ hsupp
      have hae : (fun E' : ℝ => poincareSum (psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
            (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0) τ) =ᵐ[η]
          fun E' : ℝ =>
            psiAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
              ((E' - B0) / 2) J0 τ +
            ((Real.sqrt τ.im : ℝ) : ℂ) *
              ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
                w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
                  (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J := by
        filter_upwards [hsupp] with E' hE'
        rw [elementary_poincare_expansion hm_AB (by linarith : 0 ≤ (E' - B0) / 2) τ]
        congr 2
        refine tsum_congr fun J => ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
        simp only [w, mul_assoc]
      have hspec_int : Integrable (fun E' : ℝ =>
          ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
            w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) η := by
        set M : ℤ → ℝ := fun J =>
          (64 * π ^ 2 * (B - B0) / (2 * π * τ.im)) * Real.exp (-(2 * π * τ.im * |(J : ℝ)| / 4))
        have hM_sum : Summable M := by
          have hs : Summable fun J : ℤ => Real.exp (-(2 * π * τ.im * |(J : ℝ)| / 4)) := by
            simpa only [show ∀ J : ℤ, -(2 * π * τ.im * |(J : ℝ)| / 4) =
                -(2 * π * τ.im / 4) * |(J : ℝ)| by intro J; ring]
              using summable_exp_neg_abs_int' (by positivity : 0 < 2 * π * τ.im / 4)
          exact hs.mul_left _
        have hterm_meas : ∀ J : ℤ, AEStronglyMeasurable (fun E' : ℝ =>
            ∫ E in Ioi |(J : ℝ)|,
              w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
                (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) η := fun J =>
          (((hw_meas J).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (aestronglyMeasurable_prod_rhoAB J0 J hB0 hsupp)).integral_prod_right'
        have hmeas : AEStronglyMeasurable (fun E' : ℝ =>
            ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
              w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
                (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J) η :=
          AEStronglyMeasurable.tsum hterm_meas
        refine (integrable_const (∑' J : ℤ, M J)).mono' hmeas ?_
        filter_upwards [hsupp] with E' hE'
        have hterm_le : ∀ J : ℤ, ‖∫ E in Ioi |(J : ℝ)|,
            w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ ≤ M J := fun J => by
          have h1 := integral_exp_mul_norm_rhoAB_seed_le J0 J hB0 hE'.1 hE'.2
            (by positivity : 0 < 2 * π * τ.im)
          refine (norm_integral_le_integral_norm _).trans ?_
          have hpt : ∀ E ∈ Ioi |(J : ℝ)|, ‖w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
                (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ =
              Real.exp (-(2 * π * τ.im) * E) * ‖rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
                (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ := by
            intro E _
            rw [norm_mul]
            have hw1 : ‖w J E‖ = Real.exp (-(2 * π * τ.im) * E) := by
              simp only [w, norm_mul, Complex.norm_exp]
              have h1' : (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)).re = 0 := by simp
              have h2' : (-(2 * π * (τ.im : ℂ)) * (E : ℂ)).re = -(2 * π * τ.im) * E := by simp
              rw [h1', h2', Real.exp_zero, one_mul]
            rw [hw1]
          rw [setIntegral_congr_fun measurableSet_Ioi hpt]
          exact h1.2
        have hsum_norm : Summable fun J : ℤ => ‖∫ E in Ioi |(J : ℝ)|,
            w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ)
              (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ) ((E' - B0) / 2) J0 E J‖ :=
          hM_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
        calc ‖∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|, w J E * rhoAB _ _ _ _ _ _‖
            ≤ ∑' J : ℤ, ‖∫ E in Ioi |(J : ℝ)|, w J E * rhoAB _ _ _ _ _ _‖ :=
              norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' J : ℤ, M J := hsum_norm.tsum_le_tsum hterm_le hM_sum
      rw [integral_congr_ae hae,
        integral_add (integrable_psiAB_seed J0 hB0_nn hsupp τ) (hspec_int.const_mul _),
        integral_const_mul]
    rw [hexp_ae ηm hsm, hexp_ae ηp hsp]
    have hseed := poincSeedSigned_eq_integral_psiAB J0 hB0_nn hzero hsp hsm τ
    have hspec := hfub.2.2
    have hrew : (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)) =
        ∑' J : ℤ, Complex.exp (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)) *
          ∫ E in Ioi |(J : ℝ)|,
            Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
              ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ) := by
      refine tsum_congr fun J => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      simp only [w, mul_assoc]
    rw [hrew] at hspec
    linear_combination -hseed + ((Real.sqrt τ.im : ℝ) : ℂ) * hspec

/-- **Lemma INT-5A (`int:poinc`(2)), Fourier–Laplace expansion (`dω_J` form):**
same spectral expansion expressed directly against the hyperbolic row measures `omegaMeasure J`. -/
theorem poincareSum_poincSeedSigned_expansion_omegaMeasure (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (τ : ℍ) :
    poincareSum (poincSeedSigned J0 ηp ηm) τ =
      poincSeedSigned J0 ηp ηm τ +
        ((Real.sqrt τ.im : ℝ) : ℂ) *
          ∑' J : ℤ,
            Complex.exp (2 * π * Complex.I * (J : ℂ) * (τ.re : ℂ)) *
              ∫ E,
                Complex.exp (-(2 * π * (τ.im : ℂ)) * (E : ℂ)) *
                  ((poincOpSigned J0 ηp ηm E J : ℝ) : ℂ) ∂(omegaMeasure J) := by
  have h := (poincareSum_poincSeedSigned_expansion J0 hB0 hB hzero hsp hsm τ).2.2
  rw [h]
  congr 2
  refine tsum_congr fun J => ?_
  congr 1
  rw [integral_omegaMeasure_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  rw [Complex.real_smul, Complex.ofReal_div, div_eq_inv_mul]
  push_cast
  ring

/-! ## Section 6: Joint-Laplace convergence and crossing (`int:poinc`(2)) -/

/-- Upper bound on `|spinThermalX βL βR ((E+J)/2) ((E-J)/2)|` for `βL, βR > 0` and `|J| ≤ E`. -/
lemma abs_spinThermalX_le {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) {E : ℝ} {J : ℤ}
    (hE : |(J : ℝ)| ≤ E) :
    |Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2)| ≤
      Real.exp (-(2 * π * min βL βR) * E) +
        (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E) := by
  have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [neg_le_abs (J : ℝ)]
  have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [le_abs_self (J : ℝ)]
  unfold Spin.spinThermalX
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (mul_pos hL hR) _), abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) ≤
      Real.exp (-(2 * π * min βL βR) * E) := by
    refine Real.exp_le_exp.mpr ?_
    have hminL : min βL βR * ((E + (J : ℝ)) / 2) ≤ βL * ((E + (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) htL
    have hminR : min βL βR * ((E - (J : ℝ)) / 2) ≤ βR * ((E - (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) htR
    have hsum : min βL βR * E ≤ βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2) := by
      linarith
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    nlinarith
  have h2 : Real.exp (-2 * π * (((E + (J : ℝ)) / 2) / βL + ((E - (J : ℝ)) / 2) / βR)) ≤
      Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E) := by
    refine Real.exp_le_exp.mpr ?_
    have hminL : min βL⁻¹ βR⁻¹ * ((E + (J : ℝ)) / 2) ≤ βL⁻¹ * ((E + (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) htL
    have hminR : min βL⁻¹ βR⁻¹ * ((E - (J : ℝ)) / 2) ≤ βR⁻¹ * ((E - (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) htR
    have hsum : min βL⁻¹ βR⁻¹ * E ≤ ((E + (J : ℝ)) / 2) / βL + ((E - (J : ℝ)) / 2) / βR := by
      have hdivL : ((E + (J : ℝ)) / 2) / βL = βL⁻¹ * ((E + (J : ℝ)) / 2) := div_eq_inv_mul _ _
      have hdivR : ((E - (J : ℝ)) / 2) / βR = βR⁻¹ * ((E - (J : ℝ)) / 2) := div_eq_inv_mul _ _
      rw [hdivL, hdivR]
      linarith
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    nlinarith
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (mul_pos hL hR) _).le)

/-- **Absolute convergence of the joint Laplace transform of `K η`** (Lemma INT-5A, `int:poinc`(2)):
for all real `β_L, β_R > 0`, the joint Laplace integrand against `poincOpSigned / √(E² - J²)` is
integrable on every spin row `J` and its row `L¹`-norms are summable over `J : ℤ`. -/
theorem jointLaplace_poincOpSigned_abs_conv (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
        Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
  set w : ℤ → ℝ → ℂ := fun J E =>
    ((Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) : ℝ) : ℂ)
  have hw_meas : ∀ J : ℤ, AEStronglyMeasurable (w J) (volume.restrict (Ioi |(J : ℝ)|)) := fun J =>
    (by fun_prop : Continuous (w J)).aestronglyMeasurable
  have hw_le : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ‖w J E‖ ≤ 1 * Real.exp (-(2 * π * min βL βR) * E) + 0 * Real.exp (-1 * E) := by
    intro J E hE
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      one_mul, zero_mul, add_zero]
    refine Real.exp_le_exp.mpr ?_
    have htL : 0 ≤ (E + (J : ℝ)) / 2 := by linarith [neg_le_abs (J : ℝ)]
    have htR : 0 ≤ (E - (J : ℝ)) / 2 := by linarith [le_abs_self (J : ℝ)]
    have hminL : min βL βR * ((E + (J : ℝ)) / 2) ≤ βL * ((E + (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) htL
    have hminR : min βL βR * ((E - (J : ℝ)) / 2) ≤ βR * ((E - (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) htR
    have hsum : min βL βR * E ≤ βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2) := by
      linarith
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    nlinarith
  have hmin : 0 < min βL βR := lt_min hL hR
  have hfub := fubini_weight_poincOpSigned J0 hB0 hB hzero hsp hsm
    zero_le_one le_rfl (by positivity : 0 < 2 * π * min βL βR) zero_lt_one hw_meas hw_le
  refine ⟨fun J => ?_, ?_⟩
  · have hC := hfub.1 J
    have hre := Complex.reCLM.integrable_comp hC
    refine hre.congr (Eventually.of_forall fun E => ?_)
    simp only [w, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  · refine hfub.2.1.congr fun J => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    simp only [w, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Absolute convergence of the crossing integrand** for `poincOpSigned` (Lemma INT-5A,
`int:poinc`(2)): for all real `β_L, β_R > 0`, `X_{β_L, β_R} · (K η) / √(E² - J²)` is integrable
on every row `Ioi |J|` and its row `L¹`-norms are summable over `J : ℤ`. -/
theorem spinThermalX_poincOpSigned_abs_conv (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        |Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
  set w : ℤ → ℝ → ℂ := fun J E =>
    ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ)
  have hw_meas : ∀ J : ℤ, AEStronglyMeasurable (w J) (volume.restrict (Ioi |(J : ℝ)|)) := fun J => by
    have hcont : Continuous (w J) := by
      unfold w Spin.spinThermalX
      fun_prop
    exact hcont.aestronglyMeasurable
  have hw_le : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ‖w J E‖ ≤ 1 * Real.exp (-(2 * π * min βL βR) * E) +
        (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E) := by
    intro J E hE
    simp only [w, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_spinThermalX_le hL hR hE.le
  have hmin1 : 0 < min βL βR := lt_min hL hR
  have hmin2 : 0 < min βL⁻¹ βR⁻¹ := lt_min (inv_pos.mpr hL) (inv_pos.mpr hR)
  have hfub := fubini_weight_poincOpSigned J0 hB0 hB hzero hsp hsm
    zero_le_one (Real.rpow_pos_of_pos (mul_pos hL hR) _).le
    (by positivity : 0 < 2 * π * min βL βR) (by positivity : 0 < 2 * π * min βL⁻¹ βR⁻¹)
    hw_meas hw_le
  refine ⟨fun J => ?_, ?_⟩
  · have hre := Complex.reCLM.integrable_comp (hfub.1 J)
    refine hre.congr (Eventually.of_forall fun E => ?_)
    simp [w]
  · refine hfub.2.1.congr fun J => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
    simp only [w, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Integrability of `E' ↦ spinThermalX βL βR ((E' + J₀)/2) ((E' - J₀)/2)` on `[B₀, B]`
under a finite measure `η`. -/
lemma integrable_spinThermalX_seed (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) {η : Measure ℝ} [IsFiniteMeasure η]
    (hsupp : ∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    Integrable (fun E' : ℝ =>
      Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)) η := by
  have hcont : Continuous (fun E' : ℝ =>
      Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)) := by
    unfold Spin.spinThermalX
    fun_prop
  refine (integrable_const (1 + (βL * βR) ^ (-(1 / 2 : ℝ)))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hsupp] with E' hE'
  have hE'_nn : 0 ≤ E' := ((abs_nonneg _).trans hB0).trans hE'.1
  rw [Real.norm_eq_abs]
  have h1 := abs_spinThermalX_le hL hR (hB0.trans hE'.1)
  have he1 : Real.exp (-(2 * π * min βL βR) * E') ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ 2 * π * min βL βR * E' := mul_nonneg (by positivity [lt_min hL hR]) hE'_nn
      linarith)
  have he2 : Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E') ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hmin2 : 0 < min βL⁻¹ βR⁻¹ := lt_min (inv_pos.mpr hL) (inv_pos.mpr hR)
      have : 0 ≤ 2 * π * min βL⁻¹ βR⁻¹ * E' := mul_nonneg (by positivity) hE'_nn
      linarith)
  calc |Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)|
      ≤ Real.exp (-(2 * π * min βL βR) * E') +
          (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E') := h1
    _ ≤ 1 + (βL * βR) ^ (-(1 / 2 : ℝ)) * 1 :=
        add_le_add he1 (mul_le_mul_of_nonneg_left he2
          (Real.rpow_pos_of_pos (mul_pos hL hR) _).le)
    _ = 1 + (βL * βR) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Lemma INT-5A (`int:poinc`(2)), joint crossing identity (`dE` form):**
for `|J₀| ≤ B₀ ≤ B`, finite positive measures `ηp, ηm` supported a.e. on `[B₀, B]` with equal
mass, and all real `β_L, β_R > 0`,
`∫ X_{β_L, β_R} d(ηp - ηm) + ∑_{J ∈ ℤ} ∫_{|J|}^∞ X_{β_L, β_R} · (K η)(E, J) / √(E² - J²) dE = 0`. -/
theorem poincOpSigned_crossing (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηp) -
      (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηm)) +
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) = 0 := by
  set w : ℤ → ℝ → ℂ := fun J E =>
    ((Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) : ℝ) : ℂ)
  have hw_meas : ∀ J : ℤ, AEStronglyMeasurable (w J) (volume.restrict (Ioi |(J : ℝ)|)) := fun J => by
    have hcont : Continuous (w J) := by unfold w Spin.spinThermalX; fun_prop
    exact hcont.aestronglyMeasurable
  have hw_le : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ‖w J E‖ ≤ 1 * Real.exp (-(2 * π * min βL βR) * E) +
        (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E) := by
    intro J E hE
    simp only [w, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact abs_spinThermalX_le hL hR hE.le
  have hmin1 : 0 < min βL βR := lt_min hL hR
  have hmin2 : 0 < min βL⁻¹ βR⁻¹ := lt_min (inv_pos.mpr hL) (inv_pos.mpr hR)
  have hfub := fubini_weight_poincOpSigned J0 hB0 hB hzero hsp hsm
    zero_le_one (Real.rpow_pos_of_pos (mul_pos hL hR) _).le
    (by positivity : 0 < 2 * π * min βL βR) (by positivity : 0 < 2 * π * min βL⁻¹ βR⁻¹)
    hw_meas hw_le
  have hm_AB : (B0 + (J0 : ℝ)) / 2 - (B0 - (J0 : ℝ)) / 2 = (J0 : ℝ) := by ring
  -- Evaluate the `η`-integrals of the P5 crossing identity on `E' ∈ [B₀, B]`.
  have hcross_int : ∀ (η : Measure ℝ) [IsFiniteMeasure η],
      (∀ᵐ E' ∂η, B0 ≤ E' ∧ E' ≤ B) →
      (∫ E', (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J) ∂η) =
        ((-(η.real Set.univ * Spin.spinThermalX βL βR ((B0 + (J0 : ℝ)) / 2) ((B0 - (J0 : ℝ)) / 2) -
          ∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂η) : ℝ) : ℂ) := by
    intro η _ hsupp
    have hae : (fun E' : ℝ => ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
          w J E * rhoAB (((B0 + (J0 : ℝ)) / 2 : ℝ) : ℂ) (((B0 - (J0 : ℝ)) / 2 : ℝ) : ℂ)
            ((E' - B0) / 2) J0 E J) =ᵐ[η]
        fun E' : ℝ =>
          ((-(Spin.spinThermalX βL βR ((B0 + (J0 : ℝ)) / 2) ((B0 - (J0 : ℝ)) / 2) -
            Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)) : ℝ) : ℂ) := by
      filter_upwards [hsupp] with E' hE'
      have h := elementary_poincare_crossing_ofReal hm_AB (by linarith : 0 ≤ (E' - B0) / 2) hL hR
      have hA : (B0 + (J0 : ℝ)) / 2 + (E' - B0) / 2 = (E' + (J0 : ℝ)) / 2 := by ring
      have hB' : (B0 - (J0 : ℝ)) / 2 + (E' - B0) / 2 = (E' - (J0 : ℝ)) / 2 := by ring
      rw [hA, hB'] at h
      simpa only [w, Complex.ofReal_neg] using h
    rw [integral_congr_ae hae, integral_complex_ofReal]
    congr 1
    rw [integral_neg,
      integral_sub (integrable_const _) (integrable_spinThermalX_seed J0 hB0 hsupp hL hR),
      integral_const, smul_eq_mul]
  -- Combine with Fubini and project to `ℝ`.
  have hC_eq := hfub.2.2
  rw [hcross_int ηm hsm, hcross_int ηp hsp, hzero] at hC_eq
  have htsum_coe :
      (∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)) =
      (((∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ)) := by
    have hterm : ∀ J : ℤ,
        (∫ E in Ioi |(J : ℝ)|,
          w J E * ((poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) : ℝ) : ℂ)) =
        (((∫ E in Ioi |(J : ℝ)|,
          Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
            (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ)) := fun J => by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      simp only [w, Complex.ofReal_mul]
    simp_rw [hterm]
    have hsum_r : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
      refine Summable.of_abs ?_
      refine (spinThermalX_poincOpSigned_abs_conv J0 hB0 hB hzero hsp hsm hL hR).2.of_nonneg_of_le
        (fun _ => abs_nonneg _) fun J => abs_integral_le_integral_abs
    exact (Complex.ofRealCLM.map_tsum hsum_r).symm
  rw [htsum_coe] at hC_eq
  have hreal := congrArg Complex.re hC_eq
  simp only [Complex.sub_re, Complex.ofReal_re] at hreal
  linarith

/-- **Lemma INT-5A (`int:poinc`(2)), joint crossing identity (`dω_J` form):**
pairing `spinThermalX` with `η` in row `J₀` plus `∑_J ∫ spinThermalX · poincOpSigned dω_J`
equals zero for all real `β_L, β_R > 0`. -/
theorem poincOpSigned_crossing_omegaMeasure (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηp) -
      (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηm)) +
    ∑' J : ℤ, ∫ E,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        poincOpSigned J0 ηp ηm E J ∂(omegaMeasure J) = 0 := by
  have h := poincOpSigned_crossing J0 hB0 hB hzero hsp hsm hL hR
  convert h using 2
  refine tsum_congr fun J => ?_
  rw [integral_omegaMeasure_real]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  ring

/-! ## Section 7: Atomless spectral measure `K η` (row slices and 2D measure) -/

/-- Positive part of the spectral row measure `(K η)_J` on `(ℝ, dω_J)`:
`(poincOpSigned J0 ηp ηm · J)^+ · dω_J` (Lemma INT-5A, `int:poinc`(2)). -/
noncomputable def poincKernelRowPos (J0 : ℤ) (ηp ηm : Measure ℝ) (J : ℤ) : Measure ℝ :=
  posPartMeasure (omegaMeasure J) (fun E => poincOpSigned J0 ηp ηm E J)

/-- Negative part of the spectral row measure `(K η)_J` on `(ℝ, dω_J)`:
`(poincOpSigned J0 ηp ηm · J)^- · dω_J` (Lemma INT-5A, `int:poinc`(2)). -/
noncomputable def poincKernelRowNeg (J0 : ℤ) (ηp ηm : Measure ℝ) (J : ℤ) : Measure ℝ :=
  negPartMeasure (omegaMeasure J) (fun E => poincOpSigned J0 ηp ηm E J)

/-- Positive part of the 2D spectral measure `K η` on `ℝ × ℝ` in `(t_L, t_R)` coordinates
(Lemma INT-5A, `int:poinc`(2)). -/
noncomputable def poincKernelMeasurePos (J0 : ℤ) (ηp ηm : Measure ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun J : ℤ => (poincKernelRowPos J0 ηp ηm J).map (chiralMap J)

/-- Negative part of the 2D spectral measure `K η` on `ℝ × ℝ` in `(t_L, t_R)` coordinates
(Lemma INT-5A, `int:poinc`(2)). -/
noncomputable def poincKernelMeasureNeg (J0 : ℤ) (ηp ηm : Measure ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun J : ℤ => (poincKernelRowNeg J0 ηp ηm J).map (chiralMap J)

/-- Each row positive part `(K η)_J^+` has no point masses / atoms (Lemma INT-5A, `int:poinc`(2)). -/
theorem nullSingletonClass_poincKernelRowPos (J0 : ℤ) (ηp ηm : Measure ℝ) (J : ℤ) :
    NullSingletonClass (poincKernelRowPos J0 ηp ηm J) := by
  constructor
  intro x
  exact withDensity_absolutelyContinuous _ _ ((nullSingletonClass_omegaMeasure J).measure_singleton x)

/-- Each row negative part `(K η)_J^-` has no point masses / atoms (Lemma INT-5A, `int:poinc`(2)). -/
theorem nullSingletonClass_poincKernelRowNeg (J0 : ℤ) (ηp ηm : Measure ℝ) (J : ℤ) :
    NullSingletonClass (poincKernelRowNeg J0 ηp ηm J) := by
  constructor
  intro x
  exact withDensity_absolutelyContinuous _ _ ((nullSingletonClass_omegaMeasure J).measure_singleton x)

private lemma nullSingletonClass_sum_map_chiralMap {μ : ℤ → Measure ℝ}
    (h : ∀ J : ℤ, NullSingletonClass (μ J)) :
    NullSingletonClass (Measure.sum fun J : ℤ => (μ J).map (chiralMap J)) := by
  constructor
  intro p
  rw [Measure.sum_apply _ (MeasurableSet.singleton p)]
  have h0 : ∀ J : ℤ, ((μ J).map (chiralMap J)) {p} = 0 := fun J => by
    rw [Measure.map_apply (measurable_chiralMap J) (MeasurableSet.singleton p)]
    by_cases hne : ((chiralMap J) ⁻¹' {p}).Nonempty
    · obtain ⟨E0, hE0⟩ := hne
      have hsub : (chiralMap J) ⁻¹' {p} = {E0} := by
        ext E
        simp only [mem_preimage, mem_singleton_iff] at hE0 ⊢
        exact ⟨fun hE => injective_chiralMap J (hE.trans hE0.symm), fun hE => hE ▸ hE0⟩
      rw [hsub]
      exact (h J).measure_singleton E0
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  simp [h0]

/-- **Lemma INT-5A (`int:poinc`(2)), no atoms:** the 2D spectral measure `(K η)^+` assigns
measure zero to every singleton `{p}`, in particular `(K η)^+ {(0, 0)} = 0`. -/
theorem nullSingletonClass_poincKernelMeasurePos (J0 : ℤ) (ηp ηm : Measure ℝ) :
    NullSingletonClass (poincKernelMeasurePos J0 ηp ηm) :=
  nullSingletonClass_sum_map_chiralMap (nullSingletonClass_poincKernelRowPos J0 ηp ηm)

/-- **Lemma INT-5A (`int:poinc`(2)), no atoms:** the 2D spectral measure `(K η)^-` assigns
measure zero to every singleton `{p}`, in particular `(K η)^- {(0, 0)} = 0`. -/
theorem nullSingletonClass_poincKernelMeasureNeg (J0 : ℤ) (ηp ηm : Measure ℝ) :
    NullSingletonClass (poincKernelMeasureNeg J0 ηp ηm) :=
  nullSingletonClass_sum_map_chiralMap (nullSingletonClass_poincKernelRowNeg J0 ηp ηm)

/-- Explicit origin specialization (`int:poinc`(2)): neither `(K η)^+` nor `(K η)^-` has an
atom at `(0, 0)`. -/
theorem poincKernelMeasure_origin_eq_zero (J0 : ℤ) (ηp ηm : Measure ℝ) :
    poincKernelMeasurePos J0 ηp ηm {(0, 0)} = 0 ∧
      poincKernelMeasureNeg J0 ηp ηm {(0, 0)} = 0 :=
  ⟨(nullSingletonClass_poincKernelMeasurePos J0 ηp ηm).measure_singleton (0, 0),
   (nullSingletonClass_poincKernelMeasureNeg J0 ηp ηm).measure_singleton (0, 0)⟩

/-- Local finiteness of `(K η)_J^±` on every bounded energy cutoff `(-∞, R]` (including near
`E = 0` at `J = 0`, where `|poincOpSigned| = O(√E)` cancels the `dE/E` of `dω₀`). -/
theorem poincKernelRow_Iic_lt_top (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    (J : ℤ) (R : ℝ) :
    poincKernelRowPos J0 ηp ηm J (Iic R) < ⊤ ∧
      poincKernelRowNeg J0 ηp ηm J (Iic R) < ⊤ := by
  -- Use exponential-weight integrability at `βL = βR = 1` (`exp(-2π E) ≥ exp(-2π R)` on `Iic R`).
  have hlap := (jointLaplace_poincOpSigned_abs_conv J0 hB0 hB hzero hsp hsm zero_lt_one zero_lt_one).1 J
  have hexp_int : IntegrableOn (fun E : ℝ =>
      Real.exp (-(2 * π) * E) * |poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)|)
      (Ioi |(J : ℝ)|) := by
    refine hlap.abs.congr (Eventually.of_forall fun E => ?_)
    dsimp only
    have hE_eq : (1 : ℝ) * ((E + (J : ℝ)) / 2) + (1 : ℝ) * ((E - (J : ℝ)) / 2) = E := by ring
    rw [hE_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    ring_nf
  have hfin_abs : ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic R,
      ENNReal.ofReal (|poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) < ⊤ := by
    have hle : ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic R,
        ENNReal.ofReal (|poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (2 * π * R)) *
          ∫⁻ E in Ioi |(J : ℝ)|,
            ‖Real.exp (-(2 * π) * E) *
              |poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)|‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hsub : (volume.restrict (Ioi |(J : ℝ)| ∩ Iic R)) ≤ volume.restrict (Ioi |(J : ℝ)|) :=
        Measure.restrict_mono Set.inter_subset_left le_rfl
      calc ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic R,
            ENNReal.ofReal (|poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))
          ≤ ∫⁻ E in Ioi |(J : ℝ)| ∩ Iic R,
              ENNReal.ofReal (Real.exp (2 * π * R)) *
                ‖Real.exp (-(2 * π) * E) *
                  |poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)|‖ₑ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioi.inter measurableSet_Iic)] with E hE
            rw [← ofReal_norm, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hexp1 : 1 ≤ Real.exp (2 * π * R) * Real.exp (-(2 * π) * E) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by have : E ≤ R := hE.2; nlinarith [Real.pi_pos])
            calc |poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
                = 1 * (|poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
                  (one_mul _).symm
              _ ≤ (Real.exp (2 * π * R) * Real.exp (-(2 * π) * E)) *
                  (|poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right hexp1 (by positivity)
              _ = Real.exp (2 * π * R) *
                  (Real.exp (-(2 * π) * E) *
                    (|poincOpSigned J0 ηp ηm E J| / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) := by ring
        _ ≤ ∫⁻ E in Ioi |(J : ℝ)|,
              ENNReal.ofReal (Real.exp (2 * π * R)) *
                ‖Real.exp (-(2 * π) * E) *
                  |poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)|‖ₑ :=
            lintegral_mono' hsub le_rfl
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hexp_int.hasFiniteIntegral)
  have hbound : ∀ (sgn : ℝ), |sgn| = 1 →
      (omegaMeasure J).withDensity (fun E => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J))
        (Iic R) < ⊤ := by
    intro sgn hsgn
    rw [withDensity_apply _ measurableSet_Iic]
    unfold omegaMeasure
    rw [restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm]
    have hpoinc_aem : AEMeasurable (fun E => poincOpSigned J0 ηp ηm E J)
        (volume.restrict (Ioi |(J : ℝ)| ∩ Iic R)) :=
      ((continuousOn_poincOpSigned J0 hzero (((abs_nonneg _).trans hB0).trans hB)
        (by filter_upwards [hsp] with E' hE'; exact ⟨hB0.trans hE'.1, hE'.2⟩)
        (by filter_upwards [hsm] with E' hE'; exact ⟨hB0.trans hE'.1, hE'.2⟩)
        J).aestronglyMeasurable measurableSet_Ici |>.mono_measure
          (Measure.restrict_mono (Set.inter_subset_left.trans Ioi_subset_Ici_self) le_rfl)).aemeasurable
    have hg_aem : AEMeasurable (fun E : ℝ => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J))
        (volume.restrict (Ioi |(J : ℝ)| ∩ Iic R)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul hpoinc_aem)
    rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_omegaDensity J).aemeasurable hg_aem]
    refine lt_of_le_of_lt ?_ hfin_abs
    refine lintegral_mono fun E => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc sgn * poincOpSigned J0 ηp ηm E J
        ≤ |sgn * poincOpSigned J0 ηp ηm E J| := le_abs_self _
      _ = |sgn| * |poincOpSigned J0 ηp ηm E J| := abs_mul _ _
      _ = |poincOpSigned J0 ηp ηm E J| := by rw [hsgn, one_mul]
  constructor
  · simpa only [poincKernelRowPos, posPartMeasure, one_mul] using hbound 1 (by norm_num)
  · simpa only [poincKernelRowNeg, negPartMeasure, neg_one_mul] using hbound (-1) (by norm_num)

/-- Helper: pairing any continuous function `g : ℝ × ℝ → ℝ` with the 2D spectral measures
`poincKernelMeasurePos` and `poincKernelMeasureNeg` reduces to `∑_J ∫ g(chiralMap J E) * poincOpSigned dω_J`
whenever `g(chiralMap J E) * poincOpSigned / √(E² - J²)` is row-integrable and `L¹`-summable over `J`. -/
private lemma poincKernelMeasure_integrable_and_sub (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hrow : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      g (chiralMap J E) * (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Ioi |(J : ℝ)|))
    (hsum : Summable fun J : ℤ => ∫ E in Ioi |(J : ℝ)|,
      |g (chiralMap J E) * (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) :
    Integrable g (poincKernelMeasurePos J0 ηp ηm) ∧
    Integrable g (poincKernelMeasureNeg J0 ηp ηm) ∧
    (∫ p, g p ∂(poincKernelMeasurePos J0 ηp ηm)) - (∫ p, g p ∂(poincKernelMeasureNeg J0 ηp ηm)) =
      ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
        g (chiralMap J E) * (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
  have hB_nn : 0 ≤ B := ((abs_nonneg _).trans hB0).trans hB
  have hsp_J0 : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B := by
    filter_upwards [hsp] with E' hE'; exact ⟨hB0.trans hE'.1, hE'.2⟩
  have hsm_J0 : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B := by
    filter_upwards [hsm] with E' hE'; exact ⟨hB0.trans hE'.1, hE'.2⟩
  have hpoinc_aem : ∀ J : ℤ, AEMeasurable (fun E : ℝ => poincOpSigned J0 ηp ηm E J) (omegaMeasure J) := by
    intro J
    have hcont : AEStronglyMeasurable (fun E : ℝ => poincOpSigned J0 ηp ηm E J)
        (volume.restrict (Ici |(J : ℝ)|)) :=
      (continuousOn_poincOpSigned J0 hzero hB_nn hsp_J0 hsm_J0 J).aestronglyMeasurable
        measurableSet_Ici
    have hvol : AEMeasurable (fun E : ℝ => poincOpSigned J0 ηp ηm E J) (volume.restrict (Ioi |(J : ℝ)|)) :=
      (hcont.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).aemeasurable
    exact hvol.mono_ac (withDensity_absolutelyContinuous _ _)
  have hpart_int : ∀ (sgn : ℝ), |sgn| = 1 →
      (∀ J : ℤ, Integrable (fun E => g (chiralMap J E))
        ((omegaMeasure J).withDensity (fun E => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J)))) ∧
      (∀ J : ℤ, ∫ E, ‖g (chiralMap J E)‖
          ∂((omegaMeasure J).withDensity (fun E => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J))) ≤
        ∫ E in Ioi |(J : ℝ)|,
          |g (chiralMap J E) * (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
    intro sgn hsgn
    have hrow_part : ∀ J : ℤ, Integrable (fun E => g (chiralMap J E))
        ((omegaMeasure J).withDensity (fun E => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J))) := by
      intro J
      have hdens_aem : AEMeasurable (fun E => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J))
          (omegaMeasure J) :=
        ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul (hpoinc_aem J))
      rw [integrable_withDensity_iff_integrable_smul₀' hdens_aem
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      rw [integrable_omegaMeasure_real_iff]
      refine (hrow J).abs.mono' ?_ (Eventually.of_forall fun E => ?_)
      · have h1 : AEStronglyMeasurable (fun E : ℝ =>
            (ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J)).toReal)
            (volume.restrict (Ioi |(J : ℝ)|)) := by
          have hvol : AEMeasurable (fun E : ℝ => poincOpSigned J0 ηp ηm E J)
              (volume.restrict (Ioi |(J : ℝ)|)) :=
            (((continuousOn_poincOpSigned J0 hzero hB_nn hsp_J0 hsm_J0 J).aestronglyMeasurable
              measurableSet_Ici).mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).aemeasurable
          exact (ENNReal.measurable_toReal.comp_aemeasurable
            (ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul hvol))).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun E : ℝ => g (chiralMap J E))
            (volume.restrict (Ioi |(J : ℝ)|)) :=
          (hg_cont.comp (continuous_chiralMap J)).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun E : ℝ => Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))
            (volume.restrict (Ioi |(J : ℝ)|)) :=
          (Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const)).aestronglyMeasurable
        exact ((h1.mul h2).aemeasurable.div h3.aemeasurable).aestronglyMeasurable
      · simp only [smul_eq_mul, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_ofReal']
        have hmax : |max (sgn * poincOpSigned J0 ηp ηm E J) 0| ≤ |poincOpSigned J0 ηp ηm E J| := by
          have habs : |sgn * poincOpSigned J0 ηp ηm E J| = |poincOpSigned J0 ηp ηm E J| := by
            rw [abs_mul, hsgn, one_mul]
          rcases le_total (sgn * poincOpSigned J0 ηp ηm E J) 0 with hle | hge
          · simp [max_eq_right hle]
          · rw [max_eq_left hge, ← habs]
        have hnum : |max (sgn * poincOpSigned J0 ηp ηm E J) 0| * |g (chiralMap J E)| ≤
            |g (chiralMap J E)| * |poincOpSigned J0 ηp ηm E J| := by
          rw [mul_comm (|g (chiralMap J E)|)]
          exact mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    refine ⟨hrow_part, fun J => ?_⟩
    have hdens_aem : AEMeasurable (fun E => ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J))
        (omegaMeasure J) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul (hpoinc_aem J))
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_omegaMeasure_real]
    have hle_int : IntegrableOn (fun E : ℝ =>
        (ENNReal.ofReal (sgn * poincOpSigned J0 ηp ηm E J)).toReal • ‖g (chiralMap J E)‖ /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Ioi |(J : ℝ)|) := by
      have h := (hrow_part J).norm
      rw [integrable_withDensity_iff_integrable_smul₀' hdens_aem
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integrable_omegaMeasure_real_iff] at h
      exact h
    refine integral_mono_ae hle_int (hrow J).abs (Eventually.of_forall fun E => ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_ofReal']
    have hmax : max (sgn * poincOpSigned J0 ηp ηm E J) 0 ≤ |poincOpSigned J0 ηp ηm E J| := by
      have habs : |sgn * poincOpSigned J0 ηp ηm E J| = |poincOpSigned J0 ηp ηm E J| := by
        rw [abs_mul, hsgn, one_mul]
      exact max_le ((le_abs_self _).trans_eq habs) (abs_nonneg _)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by rw [mul_comm (|g (chiralMap J E)|)]; exact mul_le_mul_of_nonneg_right hmax (abs_nonneg _))
      (Real.sqrt_nonneg _)
  have hpos_part := hpart_int 1 (by norm_num)
  have hneg_part := hpart_int (-1) (by norm_num)
  have hint_pos : Integrable g (poincKernelMeasurePos J0 ηp ηm) := by
    unfold poincKernelMeasurePos
    refine integrable_sum_measure (fun J => ?_) ?_
    · rw [integrable_map_measure hg_cont.aestronglyMeasurable (measurable_chiralMap J).aemeasurable]
      simpa only [Function.comp_def, poincKernelRowPos, posPartMeasure, one_mul] using hpos_part.1 J
    · refine hsum.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun J => ?_
      rw [integral_map (measurable_chiralMap J).aemeasurable hg_cont.norm.aestronglyMeasurable]
      simpa only [poincKernelRowPos, posPartMeasure, one_mul] using hpos_part.2 J
  have hint_neg : Integrable g (poincKernelMeasureNeg J0 ηp ηm) := by
    unfold poincKernelMeasureNeg
    refine integrable_sum_measure (fun J => ?_) ?_
    · rw [integrable_map_measure hg_cont.aestronglyMeasurable (measurable_chiralMap J).aemeasurable]
      simpa only [Function.comp_def, poincKernelRowNeg, negPartMeasure, neg_one_mul] using hneg_part.1 J
    · refine hsum.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun J => ?_
      rw [integral_map (measurable_chiralMap J).aemeasurable hg_cont.norm.aestronglyMeasurable]
      simpa only [poincKernelRowNeg, negPartMeasure, neg_one_mul] using hneg_part.2 J
  refine ⟨hint_pos, hint_neg, ?_⟩
  have hsum_pos := (hasSum_integral_measure hint_pos).summable
  have hsum_neg := (hasSum_integral_measure hint_neg).summable
  unfold poincKernelMeasurePos poincKernelMeasureNeg
  rw [integral_sum_measure hint_pos, integral_sum_measure hint_neg, ← hsum_pos.tsum_sub hsum_neg]
  refine tsum_congr fun J => ?_
  rw [integral_map (measurable_chiralMap J).aemeasurable hg_cont.aestronglyMeasurable,
    integral_map (measurable_chiralMap J).aemeasurable hg_cont.aestronglyMeasurable]
  have hp_aem : AEMeasurable (fun E => ENNReal.ofReal (poincOpSigned J0 ηp ηm E J)) (omegaMeasure J) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hpoinc_aem J)
  have hm_aem : AEMeasurable (fun E => ENNReal.ofReal (-poincOpSigned J0 ηp ηm E J)) (omegaMeasure J) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hpoinc_aem J).neg
  rw [poincKernelRowPos, poincKernelRowNeg, posPartMeasure, negPartMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hp_aem (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hm_aem (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_omegaMeasure_real, integral_omegaMeasure_real]
  have hpi : IntegrableOn (fun E =>
      (ENNReal.ofReal (poincOpSigned J0 ηp ηm E J)).toReal • g (chiralMap J E) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Ioi |(J : ℝ)|) := by
    have h := hpos_part.1 J
    simp only [one_mul] at h
    rw [integrable_withDensity_iff_integrable_smul₀' hp_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integrable_omegaMeasure_real_iff] at h
    exact h
  have hmi : IntegrableOn (fun E =>
      (ENNReal.ofReal (-poincOpSigned J0 ηp ηm E J)).toReal • g (chiralMap J E) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Ioi |(J : ℝ)|) := by
    have h := hneg_part.1 J
    simp only [neg_one_mul] at h
    rw [integrable_withDensity_iff_integrable_smul₀' hm_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integrable_omegaMeasure_real_iff] at h
    exact h
  rw [← integral_sub hpi hmi]
  refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  rcases le_total (poincOpSigned J0 ηp ηm E J) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hge, max_eq_right (by linarith)]; ring

/-- **Lemma INT-5A (`int:poinc`(2)), 2D spectral measure joint-Laplace finiteness and crossing:**
for all real `β_L, β_R > 0`, both the positive and negative parts `(K η)^±` of the atomless 2D
spectral measure have finite joint Laplace transforms, integrate `spinThermalX βL βR`, and satisfy
`∫ X_{β_L, β_R} d(η + K η) = 0`. -/
theorem poincKernelMeasure_crossing (J0 : ℤ) {B0 B : ℝ}
    (hB0 : |(J0 : ℝ)| ≤ B0) (hB : B0 ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hzero : ηp.real Set.univ = ηm.real Set.univ)
    (hsp : ∀ᵐ E' ∂ηp, B0 ≤ E' ∧ E' ≤ B) (hsm : ∀ᵐ E' ∂ηm, B0 ≤ E' ∧ E' ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2)))
      (poincKernelMeasurePos J0 ηp ηm) ∧
    Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2)))
      (poincKernelMeasureNeg J0 ηp ηm) ∧
    Integrable (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2)
      (poincKernelMeasurePos J0 ηp ηm) ∧
    Integrable (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2)
      (poincKernelMeasureNeg J0 ηp ηm) ∧
    ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηp) -
     (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηm)) +
    ((∫ p, Spin.spinThermalX βL βR p.1 p.2 ∂(poincKernelMeasurePos J0 ηp ηm)) -
     (∫ p, Spin.spinThermalX βL βR p.1 p.2 ∂(poincKernelMeasureNeg J0 ηp ηm))) = 0 := by
  have hlap := jointLaplace_poincOpSigned_abs_conv J0 hB0 hB hzero hsp hsm hL hR
  have hlap2 := poincKernelMeasure_integrable_and_sub J0 hB0 hB hzero hsp hsm
    (g := fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) (by fun_prop)
    hlap.1 hlap.2
  have hX := spinThermalX_poincOpSigned_abs_conv J0 hB0 hB hzero hsp hsm hL hR
  have hX_cont : Continuous (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) := by
    unfold Spin.spinThermalX; fun_prop
  have hX2 := poincKernelMeasure_integrable_and_sub J0 hB0 hB hzero hsp hsm
    (g := fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) hX_cont hX.1 hX.2
  refine ⟨hlap2.1, hlap2.2.1, hX2.1, hX2.2.1, ?_⟩
  rw [hX2.2.2]
  exact poincOpSigned_crossing J0 hB0 hB hzero hsp hsm hL hR

/-! ## Section 8: Weighted (`poincOpFunc`) and two-piece (`poincOpAddFunc`) crossing corollaries -/

/-- Helper: zero-mass condition for `posPartMeasure μ h` and `negPartMeasure μ h` from
`∫ h ∂μ = 0`. -/
private lemma real_univ_posPart_eq_negPart {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hzero : ∫ E', h E' ∂μ = 0) :
    (posPartMeasure μ h).real Set.univ = (negPartMeasure μ h).real Set.univ := by
  have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
    (by simpa using hh)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1
  linarith

/-- **Joint crossing corollary for a weighted measure `h · μ`** (Lemma INT-5A, `int:poinc`(2)):
if `h ∈ L¹(μ)` is supported a.e. on `[|J₀|, B]` with `∫ h ∂μ = 0`, then for all real `β_L, β_R > 0`,
`∫ X_{β_L, β_R} h dμ + ∑_J ∫ X_{β_L, β_R} · (K (h μ))(E, J) dω_J = 0`. -/
theorem poincOpFunc_crossing (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hzero : ∫ E', h E' ∂μ = 0) {B : ℝ} (hB : |(J0 : ℝ)| ≤ B)
    (hsupp : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) * h E' ∂μ) +
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (poincOpFunc J0 μ h E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) = 0 := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have hzm := real_univ_posPart_eq_negPart hh hzero
  have hX_meas : Measurable (fun E' : ℝ =>
      Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)) := by
    unfold Spin.spinThermalX; fun_prop
  have hX_mul : Integrable (fun E' : ℝ =>
      Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) * h E') μ := by
    refine (hh.abs.const_mul (1 + (βL * βR) ^ (-(1 / 2 : ℝ)))).mono'
      (hX_meas.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with E' hE'
    have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hE'.1
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_spinThermalX_le hL hR hE'.1
    have he1 : Real.exp (-(2 * π * min βL βR) * E') ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 2 * π * min βL βR * E' := mul_nonneg (by positivity [lt_min hL hR]) hE'_nn
        linarith)
    have he2 : Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E') ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hmin2 : 0 < min βL⁻¹ βR⁻¹ := lt_min (inv_pos.mpr hL) (inv_pos.mpr hR)
        have : 0 ≤ 2 * π * min βL⁻¹ βR⁻¹ * E' := mul_nonneg (by positivity) hE'_nn
        linarith)
    have hX_le : |Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)| ≤
        1 + (βL * βR) ^ (-(1 / 2 : ℝ)) := by
      calc |Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)|
          ≤ Real.exp (-(2 * π * min βL βR) * E') +
              (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E') := h1
        _ ≤ 1 + (βL * βR) ^ (-(1 / 2 : ℝ)) * 1 :=
            add_le_add he1 (mul_le_mul_of_nonneg_left he2
              (Real.rpow_pos_of_pos (mul_pos hL hR) _).le)
        _ = 1 + (βL * βR) ^ (-(1 / 2 : ℝ)) := by ring
    exact mul_le_mul_of_nonneg_right hX_le (abs_nonneg _)
  have hcross := poincOpSigned_crossing J0 (le_rfl : |(J0 : ℝ)| ≤ |(J0 : ℝ)|) hB hzm
    (ae_posPartMeasure hsupp) (ae_negPartMeasure hsupp) hL hR
  rw [integral_posPartMeasure_sub_negPartMeasure hh hX_meas hX_mul] at hcross
  simpa only [poincOpFunc_eq_poincOpSigned J0 hh] using hcross

/-- **Joint crossing corollary for a two-piece signed measure `h · μ + g · ν`** (Lemma INT-5A,
`int:poinc`(2); directly matching the buffered measure `R_B(h μ)` in Lemma INT-5C):
if `h ∈ L¹(μ)`, `g ∈ L¹(ν)` are supported a.e. on `[|J₀|, B]` with `∫ h ∂μ + ∫ g ∂ν = 0`, then
for all real `β_L, β_R > 0`,
`∫ X h dμ + ∫ X g dν + ∑_J ∫ X · (K (h μ + g ν))(E, J) / √(E² - J²) dE = 0`. -/
theorem poincOpAddFunc_crossing (J0 : ℤ) {μ ν : Measure ℝ} {h g : ℝ → ℝ}
    (hh : Integrable h μ) (hg : Integrable g ν)
    (hzero : (∫ E', h E' ∂μ) + (∫ s, g s ∂ν) = 0) {B : ℝ} (hB : |(J0 : ℝ)| ≤ B)
    (hsh : ∀ᵐ E' ∂μ, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsg : ∀ᵐ s ∂ν, |(J0 : ℝ)| ≤ s ∧ s ≤ B)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) * h E' ∂μ) +
     (∫ s, Spin.spinThermalX βL βR ((s + (J0 : ℝ)) / 2) ((s - (J0 : ℝ)) / 2) * g s ∂ν)) +
    ∑' J : ℤ, ∫ E in Ioi |(J : ℝ)|,
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (poincOpAddFunc J0 μ h ν g E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) = 0 := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have := isFiniteMeasure_posPartMeasure hg
  have := isFiniteMeasure_negPartMeasure hg
  have hzm : (posPartMeasure μ h + posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h + negPartMeasure ν g).real Set.univ := by
    have h1 := integral_posPartMeasure_sub_negPartMeasure hh (f := fun _ => 1) measurable_const
      (by simpa using hh)
    have h2 := integral_posPartMeasure_sub_negPartMeasure hg (f := fun _ => 1) measurable_const
      (by simpa using hg)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1 h2
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change (posPartMeasure μ h).real Set.univ + (posPartMeasure ν g).real Set.univ =
      (negPartMeasure μ h).real Set.univ + (negPartMeasure ν g).real Set.univ
    linarith
  have hae_add : ∀ {α β : Measure ℝ} {p : ℝ → Prop},
      (∀ᵐ x ∂α, p x) → (∀ᵐ x ∂β, p x) → ∀ᵐ x ∂(α + β), p x := fun hα hβ => by
    rw [ae_iff, FunLike.coe_add, Pi.add_apply, ae_iff.mp hα, ae_iff.mp hβ, add_zero]
  have hsp : ∀ᵐ E' ∂(posPartMeasure μ h + posPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    hae_add (ae_posPartMeasure hsh) (ae_posPartMeasure hsg)
  have hsm : ∀ᵐ E' ∂(negPartMeasure μ h + negPartMeasure ν g), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B :=
    hae_add (ae_negPartMeasure hsh) (ae_negPartMeasure hsg)
  have hX_meas : Measurable (fun E' : ℝ =>
      Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)) := by
    unfold Spin.spinThermalX; fun_prop
  have hX_mul : ∀ {η : Measure ℝ} {f : ℝ → ℝ}, Integrable f η →
      (∀ᵐ E' ∂η, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B) →
      Integrable (fun E' : ℝ =>
        Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) * f E') η := by
    intro η f hf hsupp
    refine (hf.abs.const_mul (1 + (βL * βR) ^ (-(1 / 2 : ℝ)))).mono'
      (hX_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with E' hE'
    have hE'_nn : 0 ≤ E' := (abs_nonneg _).trans hE'.1
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_spinThermalX_le hL hR hE'.1
    have he1 : Real.exp (-(2 * π * min βL βR) * E') ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 2 * π * min βL βR * E' := mul_nonneg (by positivity [lt_min hL hR]) hE'_nn
        linarith)
    have he2 : Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E') ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hmin2 : 0 < min βL⁻¹ βR⁻¹ := lt_min (inv_pos.mpr hL) (inv_pos.mpr hR)
        have : 0 ≤ 2 * π * min βL⁻¹ βR⁻¹ * E' := mul_nonneg (by positivity) hE'_nn
        linarith)
    have hX_le : |Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)| ≤
        1 + (βL * βR) ^ (-(1 / 2 : ℝ)) := by
      calc |Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)|
          ≤ Real.exp (-(2 * π * min βL βR) * E') +
              (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * min βL⁻¹ βR⁻¹) * E') := h1
        _ ≤ 1 + (βL * βR) ^ (-(1 / 2 : ℝ)) * 1 :=
            add_le_add he1 (mul_le_mul_of_nonneg_left he2
              (Real.rpow_pos_of_pos (mul_pos hL hR) _).le)
        _ = 1 + (βL * βR) ^ (-(1 / 2 : ℝ)) := by ring
    exact mul_le_mul_of_nonneg_right hX_le (abs_nonneg _)
  have hcross := poincOpSigned_crossing J0 (le_rfl : |(J0 : ℝ)| ≤ |(J0 : ℝ)|) hB hzm hsp hsm hL hR
  rw [integral_add_measure
        (integrable_spinThermalX_seed J0 le_rfl (ae_posPartMeasure hsh) hL hR)
        (integrable_spinThermalX_seed J0 le_rfl (ae_posPartMeasure hsg) hL hR),
      integral_add_measure
        (integrable_spinThermalX_seed J0 le_rfl (ae_negPartMeasure hsh) hL hR)
        (integrable_spinThermalX_seed J0 le_rfl (ae_negPartMeasure hsg) hL hR)] at hcross
  have h1 := integral_posPartMeasure_sub_negPartMeasure hh hX_meas (hX_mul hh hsh)
  have h2 := integral_posPartMeasure_sub_negPartMeasure hg hX_meas (hX_mul hg hsg)
  have hdiff :
      ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)
          ∂(posPartMeasure μ h)) +
       (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)
          ∂(posPartMeasure ν g))) -
      ((∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)
          ∂(negPartMeasure μ h)) +
       (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2)
          ∂(negPartMeasure ν g))) =
      (∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) * h E' ∂μ) +
      (∫ s, Spin.spinThermalX βL βR ((s + (J0 : ℝ)) / 2) ((s - (J0 : ℝ)) / 2) * g s ∂ν) := by
    linarith
  rw [hdiff] at hcross
  simpa only [poincOpAddFunc_eq_poincOpSigned J0 hh hg] using hcross

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.summable_norm_liftSeed_poincSeedSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.summable_norm_liftSeed_poincSeedSigned

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.tendstoLocallyUniformly_poincareSum_poincSeedSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.tendstoLocallyUniformly_poincareSum_poincSeedSigned

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincareSum_poincSeedSigned_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincareSum_poincSeedSigned_smul

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.integral_rhoAB_sub_eq_poincOpSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.integral_rhoAB_sub_eq_poincOpSigned

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincareSum_poincSeedSigned_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincareSum_poincSeedSigned_expansion

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincareSum_poincSeedSigned_expansion_omegaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincareSum_poincSeedSigned_expansion_omegaMeasure

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.jointLaplace_poincOpSigned_abs_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.jointLaplace_poincOpSigned_abs_conv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.spinThermalX_poincOpSigned_abs_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.spinThermalX_poincOpSigned_abs_conv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpSigned_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpSigned_crossing

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpSigned_crossing_omegaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpSigned_crossing_omegaMeasure

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.nullSingletonClass_poincKernelMeasurePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.nullSingletonClass_poincKernelMeasurePos

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.nullSingletonClass_poincKernelMeasureNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.nullSingletonClass_poincKernelMeasureNeg

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelMeasure_origin_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelMeasure_origin_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelRow_Iic_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelRow_Iic_lt_top

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelMeasure_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincKernelMeasure_crossing

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpFunc_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpFunc_crossing

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpAddFunc_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpAddFunc_crossing

end FormalResearch.ModularBootstrap.Integrality.Kernel
