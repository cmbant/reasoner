module

public import FormalResearch.NumberTheory.Kloosterman
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Explicit zero-mass Poincare kernel (`int:K-def`, Lemma INT-5A)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, Lemma INT-5A (`int:poinc`), equation
`int:K-def`. Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md` (package 2).

This module defines the explicit objects appearing in the spectral density `(K eta)(E, J)` of the
zero-mass Poincare series:
1. The real-valued Kloosterman sum `klooReal c J0 J = (kloo c J0 J).re`, reusing
   `FormalResearch.NumberTheory.kloo`, together with the proof that `kloo c J0 J` is real (via the
   involution `d ↦ -d` on `(ZMod c)ˣ`) and satisfies `|klooReal c J0 J| ≤ c`.
2. The cosine kernel
   `poincKernel c J0 E J E' = cos((2π/c)√((E+J)(E'+J₀))) · cos((2π/c)√((E-J)(E'-J₀)))`.
3. The explicit `c`-sum operator `(K eta)(E, J) = ∑_{c ≥ 1} (2 S(J₀, J; c) / c) ∫ K_{c,E,J}(E') dη(E')`,
   provided at three compatible levels:
   - `poincOpSigned J0 ηp ηm E J` for a signed measure represented as a pair of finite positive
     measures `η = ηp - ηm` (matching `RepairIdentity.lean` and `BandRepair.Buffer.bufferDensitySigned`),
   - `poincOpFunc J0 μ h E J` for a weighted measure `h · μ`,
   - `poincOpAddFunc J0 μ h ν g E J` for a two-piece signed measure `h · μ + g · ν`, which matches
     the buffered measure `R_B(h μ) = h · μ + (bufferDensityOfFunc B m μ h) · volume` in Lemma INT-5C
     without requiring Radon–Nikodym derivatives or signed-measure Banach spaces.

Bridge lemmas (`posPartMeasure`, `negPartMeasure`) identify `poincOpFunc` and `poincOpAddFunc` with
`poincOpSigned`, so the estimates proved for `poincOpSigned` transfer directly to both.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Kernel

open FormalResearch.NumberTheory

/-! ## Reality and trivial bound for the Kloosterman sum -/

/-- `ZMod.stdAddChar (-x)` is the complex conjugate of `ZMod.stdAddChar x`. -/
lemma stdAddChar_neg {c : ℕ} [NeZero c] (x : ZMod c) :
    (ZMod.stdAddChar (-x) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar x : ℂ) := by
  have hmul : (ZMod.stdAddChar (-x) : ℂ) * (ZMod.stdAddChar x : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hconj : starRingEnd ℂ (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar x : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_right_cancel₀ hne (hmul.trans hconj.symm)

/-- **Reality of the Kloosterman sum** (Lemma INT-5A, `int:poinc`, `int:K-def`):
`conj S(m, J; c) = S(m, J; c)` by the involution `d ↦ -d` on `(ZMod c)ˣ`. -/
theorem kloo_conj (c : ℕ) [NeZero c] (m J : ℤ) :
    starRingEnd ℂ (kloo c m J) = kloo c m J := by
  unfold kloo
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod c)ˣ) _ _ fun d => ?_
  rw [← stdAddChar_neg]
  congr 1
  simp only [Equiv.neg_apply, Units.val_neg, inv_neg]
  ring

/-- The imaginary part of `kloo c m J` is zero. -/
theorem kloo_im_eq_zero (c : ℕ) [NeZero c] (m J : ℤ) : (kloo c m J).im = 0 := by
  have h := congrArg Complex.im (kloo_conj c m J)
  simp only [Complex.conj_im] at h
  linarith

/-- The real-valued Kloosterman sum `S(m, J; c) ∈ ℝ` (Lemma INT-5A, `int:K-def`). -/
noncomputable def klooReal (c : ℕ) [NeZero c] (m J : ℤ) : ℝ :=
  (kloo c m J).re

/-- Coercing `klooReal c m J` back to `ℂ` recovers `kloo c m J`. -/
theorem klooReal_coe (c : ℕ) [NeZero c] (m J : ℤ) :
    (klooReal c m J : ℂ) = kloo c m J := by
  apply Complex.ext
  · simp [klooReal]
  · simp [kloo_im_eq_zero]

/-- **Trivial bound** `|S(m, J; c)| ≤ c` for the real-valued Kloosterman sum. -/
theorem abs_klooReal_le (c : ℕ) [NeZero c] (m J : ℤ) :
    |klooReal c m J| ≤ c := by
  have hnorm : |klooReal c m J| = ‖kloo c m J‖ := by
    rw [← klooReal_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact norm_kloo_le c m J

/-- `S(m, J; 1) = 1`. -/
theorem klooReal_one (m J : ℤ) : klooReal 1 m J = 1 := by
  unfold klooReal
  rw [kloo_one]
  simp

/-- Symmetry `S(m, J; c) = S(J, m; c)` by the involution `d ↦ d⁻¹` on `(ZMod c)ˣ`. -/
theorem klooReal_symm (c : ℕ) [NeZero c] (m J : ℤ) :
    klooReal c m J = klooReal c J m := by
  suffices h : kloo c m J = kloo c J m by simp [klooReal, h]
  unfold kloo
  refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ fun d => ?_
  congr 1
  simp only [Equiv.inv_apply, inv_inv]
  ring

/-- The normalized Kloosterman prefactor satisfies `|2 S(m, J; c) / c| ≤ 2` for `c : ℕ+`. -/
lemma abs_two_mul_klooReal_div_le (c : ℕ+) (m J : ℤ) :
    |2 * klooReal c m J / ((c : ℕ) : ℝ)| ≤ 2 := by
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc,
    div_le_iff₀ hc]
  have h := abs_klooReal_le (c : ℕ) m J
  linarith

/-! ## The cosine kernel `K_{c, E, J}(E')` (`int:K-def`) -/

/-- Left cosine argument `A_c(E') = (2π / c) √((E + J)(E' + J₀))` in `int:K-def`. -/
noncomputable def poincArgL (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (E' : ℝ) : ℝ :=
  (2 * π / (c : ℝ)) * Real.sqrt ((E + (J : ℝ)) * (E' + (J0 : ℝ)))

/-- Right cosine argument `D_c(E') = (2π / c) √((E - J)(E' - J₀))` in `int:K-def`. -/
noncomputable def poincArgR (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (E' : ℝ) : ℝ :=
  (2 * π / (c : ℝ)) * Real.sqrt ((E - (J : ℝ)) * (E' - (J0 : ℝ)))

/-- **Explicit Poincare cosine kernel** (Lemma INT-5A, `int:poinc`, `int:K-def`):
`K_{c, E, J}(E') = cos((2π / c) √((E + J)(E' + J₀))) · cos((2π / c) √((E - J)(E' - J₀)))`. -/
noncomputable def poincKernel (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (E' : ℝ) : ℝ :=
  Real.cos (poincArgL c J0 E J E') * Real.cos (poincArgR c J0 E J E')

lemma poincArgL_nonneg (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (E' : ℝ) :
    0 ≤ poincArgL c J0 E J E' := by
  unfold poincArgL
  positivity

lemma poincArgR_nonneg (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (E' : ℝ) :
    0 ≤ poincArgR c J0 E J E' := by
  unfold poincArgR
  positivity

lemma poincKernel_abs_le_one (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) (E' : ℝ) :
    |poincKernel c J0 E J E'| ≤ 1 := by
  unfold poincKernel
  rw [abs_mul]
  calc |Real.cos (poincArgL c J0 E J E')| * |Real.cos (poincArgR c J0 E J E')|
      ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma poincArgL_continuous_joint (c : ℕ) (J0 J : ℤ) :
    Continuous (fun p : ℝ × ℝ => poincArgL c J0 p.1 J p.2) := by
  unfold poincArgL
  fun_prop

lemma poincArgR_continuous_joint (c : ℕ) (J0 J : ℤ) :
    Continuous (fun p : ℝ × ℝ => poincArgR c J0 p.1 J p.2) := by
  unfold poincArgR
  fun_prop

lemma poincKernel_continuous_joint (c : ℕ) (J0 J : ℤ) :
    Continuous (fun p : ℝ × ℝ => poincKernel c J0 p.1 J p.2) := by
  unfold poincKernel
  exact (Real.continuous_cos.comp (poincArgL_continuous_joint c J0 J)).mul
    (Real.continuous_cos.comp (poincArgR_continuous_joint c J0 J))

lemma poincKernel_continuous (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) :
    Continuous (poincKernel c J0 E J) :=
  (poincKernel_continuous_joint c J0 J).comp (continuous_const.prodMk continuous_id)

lemma poincKernel_measurable (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ) :
    Measurable (poincKernel c J0 E J) :=
  (poincKernel_continuous c J0 E J).measurable

lemma poincKernel_integrable (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (poincKernel c J0 E J) μ :=
  (integrable_const (1 : ℝ)).mono' (poincKernel_measurable c J0 E J).aestronglyMeasurable
    (Filter.Eventually.of_forall fun E' => by
      simpa [Real.norm_eq_abs] using poincKernel_abs_le_one c J0 E J E')

lemma poincKernel_mul_integrable (c : ℕ) (J0 : ℤ) (E : ℝ) (J : ℤ)
    {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ) :
    Integrable (fun E' => poincKernel c J0 E J E' * h E') μ := by
  refine hh.abs.mono'
    ((poincKernel_measurable c J0 E J).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun E' => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |poincKernel c J0 E J E'| * |h E'|
      ≤ 1 * |h E'| := mul_le_mul_of_nonneg_right (poincKernel_abs_le_one c J0 E J E') (abs_nonneg _)
    _ = |h E'| := one_mul _

/-! ## The explicit Poincare kernel operator `(K η)(E, J)` (`int:K-def`) -/

/-- The `c`-th summand of `(K (ηp - ηm))(E, J)` (Lemma INT-5A, `int:K-def`). -/
noncomputable def poincTermSigned (c : ℕ+) (J0 : ℤ) (ηp ηm : Measure ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  (2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
    ((∫ E', poincKernel c J0 E J E' ∂ηp) - (∫ E', poincKernel c J0 E J E' ∂ηm))

/-- **Explicit Poincare kernel operator** `(K (ηp - ηm))(E, J)` for a finite signed measure
represented as a difference `ηp - ηm` of finite positive measures (Lemma INT-5A, `int:K-def`). -/
noncomputable def poincOpSigned (J0 : ℤ) (ηp ηm : Measure ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  ∑' c : ℕ+, poincTermSigned c J0 ηp ηm E J

/-- The `c`-th summand of `(K (h μ))(E, J)` for an integrable density `h` against `μ`. -/
noncomputable def poincTermFunc (c : ℕ+) (J0 : ℤ) (μ : Measure ℝ) (h : ℝ → ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  (2 * klooReal c J0 J / ((c : ℕ) : ℝ)) * ∫ E', poincKernel c J0 E J E' * h E' ∂μ

/-- **Explicit Poincare kernel operator** `(K (h μ))(E, J)` for a weighted measure `h · μ`. -/
noncomputable def poincOpFunc (J0 : ℤ) (μ : Measure ℝ) (h : ℝ → ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  ∑' c : ℕ+, poincTermFunc c J0 μ h E J

/-- The `c`-th summand of `(K (h μ + g ν))(E, J)` for a two-piece signed measure `h · μ + g · ν`
(matching `R_B(h μ) = h · μ + (bufferDensityOfFunc B m μ h) · volume` in Lemma INT-5C). -/
noncomputable def poincTermAddFunc (c : ℕ+) (J0 : ℤ) (μ : Measure ℝ) (h : ℝ → ℝ)
    (ν : Measure ℝ) (g : ℝ → ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  (2 * klooReal c J0 J / ((c : ℕ) : ℝ)) *
    ((∫ E', poincKernel c J0 E J E' * h E' ∂μ) + (∫ s, poincKernel c J0 E J s * g s ∂ν))

/-- **Explicit Poincare kernel operator** `(K (h μ + g ν))(E, J)` for a two-piece signed measure
`h · μ + g · ν`. -/
noncomputable def poincOpAddFunc (J0 : ℤ) (μ : Measure ℝ) (h : ℝ → ℝ)
    (ν : Measure ℝ) (g : ℝ → ℝ) (E : ℝ) (J : ℤ) : ℝ :=
  ∑' c : ℕ+, poincTermAddFunc c J0 μ h ν g E J

/-! ## Bridge between weighted measures `h · μ` and finite measure pairs `(ηp, ηm)` -/

/-- Positive part measure `(h⁺) · μ`. -/
noncomputable def posPartMeasure (μ : Measure ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (h x))

/-- Negative part measure `(h⁻) · μ`. -/
noncomputable def negPartMeasure (μ : Measure ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (-h x))

lemma isFiniteMeasure_posPartMeasure {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ) :
    IsFiniteMeasure (posPartMeasure μ h) := by
  constructor
  rw [posPartMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
      ≤ ∫⁻ x, ‖h x‖ₑ ∂μ :=
        lintegral_mono fun x => by
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ < ⊤ := hh.hasFiniteIntegral

lemma isFiniteMeasure_negPartMeasure {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ) :
    IsFiniteMeasure (negPartMeasure μ h) := by
  simpa [negPartMeasure, posPartMeasure] using isFiniteMeasure_posPartMeasure hh.neg

lemma ae_posPartMeasure {μ : Measure ℝ} {h : ℝ → ℝ} {p : ℝ → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(posPartMeasure μ h), p x :=
  ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp hp))

lemma ae_negPartMeasure {μ : Measure ℝ} {h : ℝ → ℝ} {p : ℝ → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(negPartMeasure μ h), p x :=
  ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp hp))

lemma tv_posPartMeasure_add_negPartMeasure {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ) :
    (posPartMeasure μ h).real Set.univ + (negPartMeasure μ h).real Set.univ = ∫ x, |h x| ∂μ := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have hp_meas : AEMeasurable (fun x => ENNReal.ofReal (h x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hh.aemeasurable
  have hsum_fn : ∀ x : ℝ, ENNReal.ofReal (h x) + ENNReal.ofReal (-h x) = ENNReal.ofReal |h x| := by
    intro x
    rcases le_total 0 (h x) with hx | hx
    · have h0 : ENNReal.ofReal (-h x) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
      rw [abs_of_nonneg hx, h0, add_zero]
    · have h0 : ENNReal.ofReal (h x) = 0 := ENNReal.ofReal_of_nonpos hx
      rw [abs_of_nonpos hx, h0, zero_add]
  have hp_fin : (posPartMeasure μ h) Set.univ ≠ ⊤ := measure_ne_top _ _
  have hm_fin : (negPartMeasure μ h) Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [Measure.real, Measure.real, ← ENNReal.toReal_add hp_fin hm_fin]
  simp only [posPartMeasure, negPartMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← lintegral_add_left' hp_meas]
  simp_rw [hsum_fn]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hh.abs.aestronglyMeasurable]

lemma integral_posPartMeasure_sub_negPartMeasure {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable (fun x => f x * h x) μ) :
    (∫ x, f x ∂(posPartMeasure μ h)) - (∫ x, f x ∂(negPartMeasure μ h)) =
      ∫ x, f x * h x ∂μ := by
  have hp_meas : AEMeasurable (fun x => ENNReal.ofReal (h x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hh.aemeasurable
  have hm_meas : AEMeasurable (fun x => ENNReal.ofReal (-h x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hh.neg.aemeasurable
  have hp_lt : ∀ᵐ x ∂μ, ENNReal.ofReal (h x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm_lt : ∀ᵐ x ∂μ, ENNReal.ofReal (-h x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [posPartMeasure, negPartMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas hp_lt,
    integral_withDensity_eq_integral_toReal_smul₀ hm_meas hm_lt]
  have hpos_int : Integrable (fun x => (ENNReal.ofReal (h x)).toReal • f x) μ := by
    refine hf_int.abs.mono'
      ((ENNReal.measurable_toReal.comp_aemeasurable hp_meas).aestronglyMeasurable.smul
        hf_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, ENNReal.toReal_ofReal']
    have hmax : |max (h x) 0| ≤ |h x| := by
      rcases le_total (h x) 0 with hx | hx
      · simp [max_eq_right hx]
      · rw [max_eq_left hx]
    calc |max (h x) 0| * |f x|
        ≤ |h x| * |f x| := mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
      _ = |f x| * |h x| := mul_comm _ _
  have hneg_int : Integrable (fun x => (ENNReal.ofReal (-h x)).toReal • f x) μ := by
    refine hf_int.abs.mono'
      ((ENNReal.measurable_toReal.comp_aemeasurable hm_meas).aestronglyMeasurable.smul
        hf_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, ENNReal.toReal_ofReal']
    have hmax : |max (-h x) 0| ≤ |h x| := by
      rcases le_total (h x) 0 with hx | hx
      · rw [max_eq_left (by linarith), abs_neg]
      · simp [max_eq_right (show -h x ≤ 0 by linarith)]
    calc |max (-h x) 0| * |f x|
        ≤ |h x| * |f x| := mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
      _ = |f x| * |h x| := mul_comm _ _
  rw [← integral_sub hpos_int hneg_int]
  congr 1; ext x
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  rcases le_total (h x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring

lemma poincTermFunc_eq_poincTermSigned (c : ℕ+) (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ}
    (hh : Integrable h μ) (E : ℝ) (J : ℤ) :
    poincTermFunc c J0 μ h E J =
      poincTermSigned c J0 (posPartMeasure μ h) (negPartMeasure μ h) E J := by
  unfold poincTermFunc poincTermSigned
  rw [integral_posPartMeasure_sub_negPartMeasure hh (poincKernel_measurable c J0 E J)
    (poincKernel_mul_integrable c J0 E J hh)]

lemma poincOpFunc_eq_poincOpSigned (J0 : ℤ) {μ : Measure ℝ} {h : ℝ → ℝ}
    (hh : Integrable h μ) (E : ℝ) (J : ℤ) :
    poincOpFunc J0 μ h E J =
      poincOpSigned J0 (posPartMeasure μ h) (negPartMeasure μ h) E J := by
  unfold poincOpFunc poincOpSigned
  congr 1; ext c
  exact poincTermFunc_eq_poincTermSigned c J0 hh E J

lemma poincTermAddFunc_eq_poincTermSigned (c : ℕ+) (J0 : ℤ) {μ ν : Measure ℝ}
    {h g : ℝ → ℝ} (hh : Integrable h μ) (hg : Integrable g ν) (E : ℝ) (J : ℤ) :
    poincTermAddFunc c J0 μ h ν g E J =
      poincTermSigned c J0 (posPartMeasure μ h + posPartMeasure ν g)
        (negPartMeasure μ h + negPartMeasure ν g) E J := by
  have := isFiniteMeasure_posPartMeasure hh
  have := isFiniteMeasure_negPartMeasure hh
  have := isFiniteMeasure_posPartMeasure hg
  have := isFiniteMeasure_negPartMeasure hg
  unfold poincTermAddFunc poincTermSigned
  rw [integral_add_measure (poincKernel_integrable c J0 E J _) (poincKernel_integrable c J0 E J _),
    integral_add_measure (poincKernel_integrable c J0 E J _) (poincKernel_integrable c J0 E J _)]
  have h1 := integral_posPartMeasure_sub_negPartMeasure hh (poincKernel_measurable c J0 E J)
    (poincKernel_mul_integrable c J0 E J hh)
  have h2 := integral_posPartMeasure_sub_negPartMeasure hg (poincKernel_measurable c J0 E J)
    (poincKernel_mul_integrable c J0 E J hg)
  rw [← h1, ← h2]
  ring

lemma poincOpAddFunc_eq_poincOpSigned (J0 : ℤ) {μ ν : Measure ℝ}
    {h g : ℝ → ℝ} (hh : Integrable h μ) (hg : Integrable g ν) (E : ℝ) (J : ℤ) :
    poincOpAddFunc J0 μ h ν g E J =
      poincOpSigned J0 (posPartMeasure μ h + posPartMeasure ν g)
        (negPartMeasure μ h + negPartMeasure ν g) E J := by
  unfold poincOpAddFunc poincOpSigned
  congr 1; ext c
  exact poincTermAddFunc_eq_poincTermSigned c J0 hh hg E J

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.kloo_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.kloo_conj

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.kloo_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.kloo_im_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.abs_klooReal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.abs_klooReal_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpFunc_eq_poincOpSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpFunc_eq_poincOpSigned

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpAddFunc_eq_poincOpSigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Kernel.poincOpAddFunc_eq_poincOpSigned

end FormalResearch.ModularBootstrap.Integrality.Kernel
