module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitPJ
public import FormalResearch.ModularBootstrap.Spin.SpinZSzC1Integrable

/-!
# SPIN-Z Part L (L3a, part 1): folded Poisson definition of `U_orig^{(b_t)}`, holomorphy, boundary values, and tip limit `isl:eq-F21`

Paper II, `spinning_integer_poincare.tex`, Section `isl:F3`(1), `isl:eq-F21`.

Following `SPINZ_PARTL_PLAN.md` (Simplification 2 and Section 5 review), we define the complex
potential on the right half-plane `{Re ζ > 0}` by the folded slit Poisson integral
`uOrigHolo bt Δ ζ = -(2 / π) ∫_{0}^{1} L_Δ(slitX A v) * (ζ / (ζ² + v²)) dv`
(with `A = aOfBt bt = sinh(π b_t)²` and `L_Δ = spinL Δ`), and pull it back to the slit strip
`Ω_{b_t}` (`bt > 0`) via `zetaB (aOfBt bt)` and to the half-strip `Ω₀` (`bt = 0`) via `zetaZero`.

Proved:
* `uOrigHolo_re_eq_folded`, `uOrigHolo_re_pos_real`, `twelve_mul_uOrigHolo_re_eq_slitHarmonicExt`:
  identification of `Re (uOrigHolo bt Δ ζ)` with `-∫ L_Δ * foldedSlitKernel`, with
  `-auxIntegral bt Δ ξ / 12` on the positive real chart `ζ = ξ > 0`, and with
  `slitHarmonicExt (aOfBt bt) Δ 0 0 ζ / 12`.
* `hasDerivAt_uOrigHolo`, `uOrigHolo_differentiableOn`, `uOrigB_differentiableOn`,
  `uOrigZeroB_differentiableOn`: holomorphy and explicit derivative formula.
* `tendsto_integral_poissonKernel_rhp`, `uOrigHolo_re_tendsto_slit`, `uOrigHolo_re_tendsto_tip`,
  `uOrigHolo_re_tendsto_edge`, `uOrigHolo_re_tendsto_atTop`: boundary values on the slit, tip,
  strip edges, and corners, together with their pullbacks `uOrig_tendsto_*`, `uOrigZero_tendsto_*`.
* `integral_spinL_slitX_div_sq_eq`, `uOrigHolo_tip_quotient_eq_szC1`, `uOrig_tip_limit_eq_szC1`:
  exact derivation of the tip coefficient `szC1 bt Δ` (`isl:eq-F21`) as the tip limit
  `lim_{x ↑ b_t} (U_orig^{(b_t)}(x) + L_Δ(x)) / ζ_{b_t}(x)`.
* `uOrig_linear_growth`, `uOrigZero_linear_growth`: global linear growth bounds via
  `uhp_log_outerB0_poisson`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Definitions and basic properties -/

/-- Complex folded slit Poisson potential on `{Re ζ > 0}` (`isl:F3`, `SPINZ_PARTL_PLAN.md`
Simplification 2):
`uOrigHolo bt Δ ζ = -(2 / π) ∫ v in Ioo 0 1, L_Δ(slitX (aOfBt bt) v) * (ζ / (ζ² + v²))`. -/
noncomputable def uOrigHolo (bt Δ : ℝ) (ζ : ℂ) : ℂ :=
  -(2 / (π : ℂ)) *
    ∫ v in Ioo (0 : ℝ) 1,
      ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2))

/-- Complex pullback `uOrigB bt Δ b = uOrigHolo bt Δ (zetaB (aOfBt bt) b)` on `slitStrip bt`. -/
noncomputable def uOrigB (bt Δ : ℝ) (b : ℂ) : ℂ :=
  uOrigHolo bt Δ (zetaB (aOfBt bt) b)

/-- Harmonic slit potential `U_orig^{(b_t)}(b) = Re (uOrigB bt Δ b)` on `slitStrip bt` (`isl:F3`). -/
noncomputable def uOrig (bt Δ : ℝ) (b : ℂ) : ℝ :=
  (uOrigB bt Δ b).re

/-- Complex pullback at `b_t = 0` on `spinZUpperHalfStrip`:
`uOrigZeroB Δ b = uOrigHolo 0 Δ (zetaZero b)`. -/
noncomputable def uOrigZeroB (Δ : ℝ) (b : ℂ) : ℂ :=
  uOrigHolo 0 Δ (zetaZero b)

/-- Harmonic potential `U_orig^{(0)}(b)` on `slitStrip 0 = {|Im b| < 1/2} \ ℝ`, extended by
conjugation symmetry from `spinZUpperHalfStrip` (`isl:F3`(2)). -/
noncomputable def uOrigZero (Δ : ℝ) (b : ℂ) : ℝ :=
  if 0 ≤ b.im then (uOrigZeroB Δ b).re else (uOrigZeroB Δ (starRingEnd ℂ b)).re

lemma aOfBt_nonneg (bt : ℝ) : 0 ≤ aOfBt bt := by
  unfold aOfBt; positivity

lemma slitX_nonneg_of_mem {A v : ℝ} : 0 ≤ slitX A v := by
  unfold slitX
  exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le

lemma spinL_nonneg {Δ x : ℝ} : 0 ≤ spinL Δ x := by
  unfold spinL
  have h1 : 0 ≤ Real.sqrt (x ^ 2 + Δ) := Real.sqrt_nonneg _
  have h2 : 0 ≤ |x| := abs_nonneg x
  positivity

lemma spinL_of_nonneg {Δ x : ℝ} (hx : 0 ≤ x) :
    spinL Δ x = π / 3 * (Real.sqrt (x ^ 2 + Δ) + x) := by
  unfold spinL
  rw [abs_of_nonneg hx]

lemma slitX_zero_eq {bt : ℝ} (hbt : 0 ≤ bt) : slitX (aOfBt bt) 0 = bt := by
  unfold slitX aOfBt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero, div_one]
  rw [Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by positivity)), Real.arsinh_sinh]
  field_simp [Real.pi_pos.ne']

lemma slitX_neg_v (A v : ℝ) : slitX A (-v) = slitX A v := by
  unfold slitX
  rw [neg_sq]

lemma measurable_slitX (A : ℝ) : Measurable (slitX A) := by
  unfold slitX
  exact (Real.continuous_arsinh.measurable.comp (by fun_prop)).div_const π

lemma measurable_spinL_slitX (A Δ : ℝ) : Measurable (fun v : ℝ => spinL Δ (slitX A v)) := by
  unfold spinL
  have hxm := measurable_slitX A
  fun_prop

lemma continuousOn_slitX_Ioo (A : ℝ) : ContinuousOn (slitX A) (Ioo (-1) 1) := by
  unfold slitX
  refine ((Real.continuous_arsinh.continuousOn.comp ?_ (mapsTo_univ _ _)).div_const π)
  refine ContinuousOn.sqrt ?_
  refine (continuousOn_const.add (continuousOn_pow 2)).div
    (continuousOn_const.sub (continuousOn_pow 2)) ?_
  intro v hv
  have hsq : v ^ 2 < 1 := by
    have hab : |v| < 1 := abs_lt.mpr hv
    nlinarith [sq_abs v, abs_nonneg v]
  linarith

lemma continuousOn_spinL_slitX (A Δ : ℝ) :
    ContinuousOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo (-1) 1) := by
  unfold spinL
  have hx := continuousOn_slitX_Ioo A
  exact continuousOn_const.mul ((((hx.pow 2).add continuousOn_const).sqrt).add hx.abs)

/-- `spinL Δ (slitX A v)` is integrable on `Ioo 0 1` for `A ≥ 0`, `Δ ≥ 0`. -/
theorem spinL_slitX_integrableOn {A Δ : ℝ} (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) :
    IntegrableOn (fun v : ℝ => spinL Δ (slitX A v)) (Ioo (0 : ℝ) 1) := by
  have hpi := Real.pi_pos
  set C : ℝ := Real.log (2 * Real.sqrt (1 + A)) with hC_def
  have hlog : IntegrableOn (fun v : ℝ => Real.log (1 - v)) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h := (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact h.symm
  set g : ℝ → ℝ := fun v => π / 3 * (2 * (C / π + -Real.log (1 - v) / (2 * π)) + Real.sqrt Δ) with hg_def
  have hgi : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have hC_int : IntegrableOn (fun _ : ℝ => C / π) (Ioo (0 : ℝ) 1) := by simp
    have hΔ_int : IntegrableOn (fun _ : ℝ => Real.sqrt Δ) (Ioo (0 : ℝ) 1) := by simp
    have h1 : IntegrableOn (fun v : ℝ => 2 * (C / π + -Real.log (1 - v) / (2 * π))) (Ioo (0 : ℝ) 1) :=
      (hC_int.add (hlog.neg.div_const (2 * π))).const_mul 2
    exact (h1.add hΔ_int).const_mul (π / 3)
  refine hgi.mono' (measurable_spinL_slitX A Δ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
  rw [Real.norm_of_nonneg spinL_nonneg]
  have hx0 : 0 ≤ slitX A v := slitX_nonneg_of_mem
  have hx_le := slitX_le_log_of_nonneg hA hv.1.le hv.2
  have hsq : Real.sqrt (slitX A v ^ 2 + Δ) ≤ slitX A v + Real.sqrt Δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hΔ, mul_nonneg hx0 (Real.sqrt_nonneg Δ)]
  rw [spinL_of_nonneg hx0]
  dsimp only [g, C]
  have hsum : Real.sqrt (slitX A v ^ 2 + Δ) + slitX A v ≤
      2 * (Real.log (2 * Real.sqrt (1 + A)) / π + -Real.log (1 - v) / (2 * π)) + Real.sqrt Δ := by
    linarith
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

lemma sq_add_real_sq_ne_zero {ζ : ℂ} (hζ : 0 < ζ.re) (v : ℝ) :
    ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
  have hp : ζ + (v : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm : ζ - (v : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ + (v : ℂ) * Complex.I) * (ζ - (v : ℂ) * Complex.I) := by
    ring_nf; simp [Complex.I_sq]
  rw [hfac]
  exact mul_ne_zero hp hm

lemma norm_sq_add_real_sq_ge {ζ : ℂ} (hζ : 0 < ζ.re) (v : ℝ) :
    ζ.re ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
  have hfac : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ + (v : ℂ) * Complex.I) * (ζ - (v : ℂ) * Complex.I) := by
    ring_nf; simp [Complex.I_sq]
  rw [hfac, norm_mul]
  have h1 : ζ.re ≤ ‖ζ + (v : ℂ) * Complex.I‖ := by
    have := Complex.re_le_norm (ζ + (v : ℂ) * Complex.I)
    simpa using this
  have h2 : ζ.re ≤ ‖ζ - (v : ℂ) * Complex.I‖ := by
    have := Complex.re_le_norm (ζ - (v : ℂ) * Complex.I)
    simpa using this
  nlinarith

lemma uOrigHolo_integrand_integrableOn {bt Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn
      (fun v : ℝ => ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)))
      (Ioo (0 : ℝ) 1) := by
  have hbase := (spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mul_const (‖ζ‖ / ζ.re ^ 2)
  have hmeas : Measurable (fun v : ℝ =>
      ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2))) := by
    have h1 := Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX (aOfBt bt) Δ)
    have h2 : Measurable (fun v : ℝ => ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) := by fun_prop
    exact h1.mul h2
  refine hbase.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div]
  refine mul_le_mul_of_nonneg_left ?_ spinL_nonneg
  exact div_le_div_of_nonneg_left (norm_nonneg ζ) (sq_pos_of_pos hζ) (norm_sq_add_real_sq_ge hζ v)

/-- Real part of `uOrigHolo bt Δ ζ` equals the folded slit Poisson integral `-∫ L_Δ * foldedSlitKernel`. -/
theorem uOrigHolo_re_eq_folded {bt Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (uOrigHolo bt Δ ζ).re =
      -∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX (aOfBt bt) v) * foldedSlitKernel ζ v := by
  unfold uOrigHolo
  have hcoeff : -(2 / (π : ℂ)) = ((-(2 / π) : ℝ) : ℂ) := by push_cast; ring
  rw [hcoeff, Complex.re_ofReal_mul]
  have hre := integral_re (uOrigHolo_integrand_integrableOn (bt := bt) hΔ hζ)
  simp only [RCLike.re_to_complex] at hre
  rw [← hre, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  rw [Complex.re_ofReal_mul, foldedSlitKernel_eq_re hζ v]
  ring

/-- Identification with `slitHarmonicExt` (`SpinZSlitPJ`):
`12 * Re (uOrigHolo bt Δ ζ) = slitHarmonicExt (aOfBt bt) Δ 0 0 ζ`. -/
theorem twelve_mul_uOrigHolo_re_eq_slitHarmonicExt {bt Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ : ℂ}
    (hζ : 0 < ζ.re) :
    12 * (uOrigHolo bt Δ ζ).re =
      slitHarmonicExt (aOfBt bt) Δ (fun _ => 0) (fun _ => 0) ζ := by
  rw [uOrigHolo_re_eq_folded hΔ hζ]
  unfold slitHarmonicExt
  simp only [add_zero, zero_mul, integral_zero, mul_neg, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  ring

/-- Identification on the positive real chart with `-auxIntegral bt Δ ξ / 12` (`SpinZAuxMargin`,
definitionally equal to the RHS; stated unfolded here to avoid the pre-master `SpinZEqL21`/
`SpinZAuxTangent` clash on `slitX_sub_ge`). -/
theorem uOrigHolo_re_pos_real {bt Δ ξ : ℝ} (hΔ : 0 ≤ Δ) (hξ : 0 < ξ) :
    (uOrigHolo bt Δ (ξ : ℂ)).re =
      -(2 / π * ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) *
        (4 * π * (slitX (Real.sinh (π * bt) ^ 2) v +
          Real.sqrt (slitX (Real.sinh (π * bt) ^ 2) v ^ 2 + Δ)))) / 12 := by
  rw [uOrigHolo_re_eq_folded hΔ (by simpa using hξ)]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h1 : -(2 / π * ∫ v in Ioo (0 : ℝ) 1,
      ξ / (ξ ^ 2 + v ^ 2) *
        (4 * π * (slitX (Real.sinh (π * bt) ^ 2) v +
          Real.sqrt (slitX (Real.sinh (π * bt) ^ 2) v ^ 2 + Δ)))) / 12 =
      -∫ v in Ioo (0 : ℝ) 1,
        (2 / π / 12) * (ξ / (ξ ^ 2 + v ^ 2) *
          (4 * π * (slitX (Real.sinh (π * bt) ^ 2) v +
            Real.sqrt (slitX (Real.sinh (π * bt) ^ 2) v ^ 2 + Δ)))) := by
    rw [integral_const_mul]; ring
  rw [h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  have hker : foldedSlitKernel (ξ : ℂ) v = 2 / π * (ξ / (ξ ^ 2 + v ^ 2)) := by
    rw [foldedSlitKernel_eq_re (by simpa using hξ) v]
    have heq : (ξ : ℂ) / ((ξ : ℂ) ^ 2 + (v : ℂ) ^ 2) = ((ξ / (ξ ^ 2 + v ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  rw [hker, spinL_of_nonneg slitX_nonneg_of_mem]
  unfold aOfBt
  ring

lemma uOrigHolo_re_nonpos {bt Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (uOrigHolo bt Δ ζ).re ≤ 0 := by
  rw [uOrigHolo_re_eq_folded hΔ hζ]
  have hnn : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX (aOfBt bt) v) * foldedSlitKernel ζ v :=
    setIntegral_nonneg measurableSet_Ioo fun v _ =>
      mul_nonneg spinL_nonneg (foldedSlitKernel_nonneg hζ.le v)
  linarith

lemma uOrigHolo_conj (bt Δ : ℝ) (ζ : ℂ) :
    uOrigHolo bt Δ (starRingEnd ℂ ζ) = starRingEnd ℂ (uOrigHolo bt Δ ζ) := by
  unfold uOrigHolo
  have h1 : -(2 / (π : ℂ)) = starRingEnd ℂ (-(2 / (π : ℂ))) := by
    have : -(2 / (π : ℂ)) = ((-(2 / π) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.conj_ofReal]
  rw [map_mul, ← h1]
  congr 1
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  simp [map_mul, map_div₀, map_add, map_pow]

lemma uOrig_neg (bt Δ : ℝ) (b : ℂ) : uOrig bt Δ (-b) = uOrig bt Δ b := by
  unfold uOrig uOrigB
  rw [zetaB_neg]

lemma uOrig_conj {bt Δ : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) :
    uOrig bt Δ (starRingEnd ℂ b) = uOrig bt Δ b := by
  unfold uOrig uOrigB
  rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), uOrigHolo_conj, Complex.conj_re]

lemma uOrigZero_eq_re_of_im_nonneg (Δ : ℝ) {b : ℂ} (hb : 0 ≤ b.im) :
    uOrigZero Δ b = (uOrigZeroB Δ b).re := by
  unfold uOrigZero; simp [hb]

lemma uOrigZero_conj (Δ : ℝ) {b : ℂ} (hb : b.im ≠ 0) :
    uOrigZero Δ (starRingEnd ℂ b) = uOrigZero Δ b := by
  unfold uOrigZero
  rcases lt_or_gt_of_ne hb with h | h
  · have h1 : ¬ (0 ≤ b.im) := not_le.mpr h
    have h2 : 0 ≤ (starRingEnd ℂ b).im := by simp; linarith
    simp only [h1, h2, ↓reduceIte]
  · have h1 : 0 ≤ b.im := h.le
    have h2 : ¬ (0 ≤ (starRingEnd ℂ b).im) := by simp; linarith
    simp only [h1, h2, ↓reduceIte, Complex.conj_conj]

lemma zetaZero_neg_conj (b : ℂ) :
    zetaZero (-(starRingEnd ℂ b)) = starRingEnd ℂ (zetaZero b) := by
  unfold zetaZero
  have h1 : (π : ℂ) * -(starRingEnd ℂ b) = -(starRingEnd ℂ ((π : ℂ) * b)) := by
    simp [map_mul]
  rw [h1, Complex.sinh_neg, Complex.cosh_neg, Complex.sinh_conj, Complex.cosh_conj]
  simp [map_mul, map_div₀]
  ring

lemma uOrigZero_neg (Δ : ℝ) {b : ℂ} (hb : b.im ≠ 0) :
    uOrigZero Δ (-b) = uOrigZero Δ b := by
  rcases lt_or_gt_of_ne hb with h | h
  · have h1 : 0 ≤ (-b).im := by simp; linarith
    have h2 : ¬ (0 ≤ b.im) := not_le.mpr h
    unfold uOrigZero uOrigZeroB
    simp only [h1, h2, ↓reduceIte]
    have h3 : -b = -(starRingEnd ℂ (starRingEnd ℂ b)) := by simp
    rw [h3, zetaZero_neg_conj, uOrigHolo_conj, Complex.conj_re]
  · have h1 : ¬ (0 ≤ (-b).im) := by simp; linarith
    have h2 : 0 ≤ b.im := h.le
    unfold uOrigZero uOrigZeroB
    simp only [h1, h2, ↓reduceIte]
    have h3 : starRingEnd ℂ (-b) = -(starRingEnd ℂ b) := by simp
    rw [h3, zetaZero_neg_conj, uOrigHolo_conj, Complex.conj_re]

/-! ### Section 2: Holomorphy and explicit derivative of `uOrigHolo` -/

/-- Complex derivative of `uOrigHolo bt Δ` on `{Re ζ > 0}`:
`(uOrigHolo bt Δ)'(ζ) = -(2 / π) ∫_{0}^{1} L_Δ(slitX A v) * ((v² - ζ²) / (ζ² + v²)²) dv`. -/
theorem hasDerivAt_uOrigHolo {bt Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ₀ : ℂ} (hζ₀ : 0 < ζ₀.re) :
    HasDerivAt (uOrigHolo bt Δ)
      (-(2 / (π : ℂ)) *
        ∫ v in Ioo (0 : ℝ) 1,
          ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) *
            (((v : ℂ) ^ 2 - ζ₀ ^ 2) / (ζ₀ ^ 2 + (v : ℂ) ^ 2) ^ 2)) ζ₀ := by
  set r : ℝ := ζ₀.re / 2 with hr_def
  have hr : 0 < r := by positivity
  set M : ℝ := (1 + (‖ζ₀‖ + r) ^ 2) / r ^ 4 with hM_def
  let F : ℂ → ℝ → ℂ := fun ζ v =>
    ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2))
  let F' : ℂ → ℝ → ℂ := fun ζ v =>
    ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ) *
      (((v : ℂ) ^ 2 - ζ ^ 2) / (ζ ^ 2 + (v : ℂ) ^ 2) ^ 2)
  have hre_ball : ∀ ζ ∈ Metric.ball ζ₀ r, r < ζ.re := by
    intro ζ hζ
    have h1 : |ζ.re - ζ₀.re| ≤ ‖ζ - ζ₀‖ := by
      simpa using Complex.abs_re_le_norm (ζ - ζ₀)
    have h2 : ‖ζ - ζ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have h3 : -(ζ.re - ζ₀.re) ≤ |ζ.re - ζ₀.re| := neg_le_abs _
    linarith
  have hnorm_ball : ∀ ζ ∈ Metric.ball ζ₀ r, ‖ζ‖ ≤ ‖ζ₀‖ + r := by
    intro ζ hζ
    have h2 : ‖ζ - ζ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have := norm_sub_norm_le ζ ζ₀
    linarith
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := F) (F' := F')
    (bound := fun v : ℝ => spinL Δ (slitX (aOfBt bt) v) * M)
    (Metric.ball_mem_nhds ζ₀ hr)
    (Eventually.of_forall fun ζ => by
      have h1 := Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX (aOfBt bt) Δ)
      have h2 : Measurable (fun v : ℝ => ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) := by fun_prop
      exact (h1.mul h2).aestronglyMeasurable)
    (uOrigHolo_integrand_integrableOn (bt := bt) hΔ hζ₀)
    (by
      have h1 := Complex.continuous_ofReal.measurable.comp (measurable_spinL_slitX (aOfBt bt) Δ)
      have h2 : Measurable (fun v : ℝ => ((v : ℂ) ^ 2 - ζ₀ ^ 2) / (ζ₀ ^ 2 + (v : ℂ) ^ 2) ^ 2) := by
        fun_prop
      exact (h1.mul h2).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv ζ hζ => by
      have hζr : r < ζ.re := hre_ball ζ hζ
      have hζp : 0 < ζ.re := hr.trans hζr
      have hζn : ‖ζ‖ ≤ ‖ζ₀‖ + r := hnorm_ball ζ hζ
      have hden_ge : r ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
        have := norm_sq_add_real_sq_ge hζp v
        nlinarith
      have hnum_le : ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ 1 + (‖ζ₀‖ + r) ^ 2 := by
        have hv1 : ‖(v : ℂ) ^ 2‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
          nlinarith [hv.1, hv.2]
        have hzn : ‖ζ ^ 2‖ ≤ (‖ζ₀‖ + r) ^ 2 := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hζn 2
        calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ ≤ ‖(v : ℂ) ^ 2‖ + ‖ζ ^ 2‖ := norm_sub_le _ _
          _ ≤ 1 + (‖ζ₀‖ + r) ^ 2 := by linarith
      dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg spinL_nonneg, norm_div, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ spinL_nonneg
      dsimp only [M]
      have hr4 : 0 < r ^ 4 := by positivity
      have hden2 : r ^ 4 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by
        have : (r ^ 2) ^ 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hden_ge 2
        linarith
      calc ‖(v : ℂ) ^ 2 - ζ ^ 2‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2
          ≤ (1 + (‖ζ₀‖ + r) ^ 2) / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ^ 2 := by gcongr
        _ ≤ (1 + (‖ζ₀‖ + r) ^ 2) / r ^ 4 := by gcongr))
    ((spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mul_const M)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v _ ζ hζ => by
      have hζp : 0 < ζ.re := hr.trans (hre_ball ζ hζ)
      have hne : ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := sq_add_real_sq_ne_zero hζp v
      have hd1 : HasDerivAt (fun z : ℂ => z) 1 ζ := hasDerivAt_id ζ
      have hd2 : HasDerivAt (fun z : ℂ => z ^ 2 + (v : ℂ) ^ 2) (2 * ζ) ζ := by
        simpa using (hasDerivAt_pow 2 ζ).add_const ((v : ℂ) ^ 2)
      have hd3 := (hd1.div hd2 hne).const_mul ((spinL Δ (slitX (aOfBt bt) v) : ℝ) : ℂ)
      refine hd3.congr_deriv ?_
      dsimp only [F']
      field_simp [hne]
      ring))
  exact hkey.2.const_mul (-(2 / (π : ℂ)))

/-- `uOrigHolo bt Δ` is holomorphic on the right half-plane `{Re ζ > 0}`. -/
theorem uOrigHolo_differentiableOn {bt Δ : ℝ} (hΔ : 0 ≤ Δ) :
    DifferentiableOn ℂ (uOrigHolo bt Δ) {ζ : ℂ | 0 < ζ.re} :=
  fun _ hζ => (hasDerivAt_uOrigHolo hΔ hζ).differentiableAt.differentiableWithinAt

/-- `uOrigB bt Δ` is holomorphic on `slitStrip bt` for `bt > 0`, `Δ ≥ 0`. -/
theorem uOrigB_differentiableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    DifferentiableOn ℂ (uOrigB bt Δ) (slitStrip bt) :=
  (uOrigHolo_differentiableOn hΔ).comp (zetaB_differentiableOn_slit hbt)
    (fun _ hb => zetaB_re_pos hbt hb)

lemma zetaZero_differentiableOn : DifferentiableOn ℂ zetaZero spinZUpperHalfStrip := by
  intro b hb
  have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb.1]; exact hb.2
  have hc : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.sinh (π * z)) b := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.cosh (π * z)) b := by fun_prop
  exact ((h1.div h2 hc).const_mul (-Complex.I)).differentiableWithinAt

/-- `uOrigZeroB Δ` is holomorphic on `spinZUpperHalfStrip` for `Δ ≥ 0`. -/
theorem uOrigZeroB_differentiableOn {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    DifferentiableOn ℂ (uOrigZeroB Δ) spinZUpperHalfStrip :=
  (uOrigHolo_differentiableOn hΔ).comp zetaZero_differentiableOn
    (fun _ hb => zetaZero_re_pos hb)

/-! ### Section 3: Boundary values via the half-plane Poisson approximate identity -/

/-- Generic Poisson approximate identity on the right half-plane: if `g ∈ L¹(ℝ)` is continuous at
`t₀`, then `∫ t, g t * poissonKernel (-ζ.im) ζ.re t → g t₀` as `ζ → -i t₀` with `Re ζ > 0`. -/
theorem tendsto_integral_poissonKernel_rhp {g : ℝ → ℝ} (hg : Integrable g) {t₀ : ℝ}
    (hcont : ContinuousAt g t₀) :
    Tendsto (fun ζ : ℂ => ∫ t : ℝ, g t * poissonKernel (-ζ.im) ζ.re t)
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (t₀ : ℂ))) (𝓝 (g t₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  set I1 : ℝ := ∫ t : ℝ, |g t| with hI1_def
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun t => abs_nonneg _
  set K : ℝ := I1 / (π * (δ / 2) ^ 2) + |g t₀| * (4 / (π * δ)) with hK_def
  have hK_nn : 0 ≤ K := by positivity
  set η : ℝ := min (δ / 2) (ε / (4 * (K + 1))) with hη_def
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hmem : {ζ : ℂ | 0 < ζ.re} ∩ Metric.ball (-Complex.I * (t₀ : ℂ)) η ∈
      𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (t₀ : ℂ)) :=
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hη_pos)
  filter_upwards [hmem] with ζ ⟨hζ_re, hball⟩
  rw [Real.dist_eq]
  set x : ℝ := -ζ.im with hx_def
  set y : ℝ := ζ.re with hy_def
  have hdist : ‖ζ - (-Complex.I * (t₀ : ℂ))‖ < η := by
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  have hy_lt : y < η := by
    have h1 : |y| ≤ ‖ζ - (-Complex.I * (t₀ : ℂ))‖ := by
      have := Complex.abs_re_le_norm (ζ - (-Complex.I * (t₀ : ℂ)))
      simpa [y] using this
    rw [abs_of_pos hζ_re] at h1
    exact lt_of_le_of_lt h1 hdist
  have hx_lt : |x - t₀| < δ / 2 := by
    have h1 : |x - t₀| ≤ ‖ζ - (-Complex.I * (t₀ : ℂ))‖ := by
      have := Complex.abs_im_le_norm (ζ - (-Complex.I * (t₀ : ℂ)))
      have heq : (ζ - (-Complex.I * (t₀ : ℂ))).im = -(x - t₀) := by simp [x]; ring
      rw [heq, abs_neg] at this
      exact this
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_left _ _))
  have hpk_int : Integrable (fun t : ℝ => poissonKernel x y t) := integrable_poissonKernel x hζ_re
  have hpk_one : ∫ t : ℝ, poissonKernel x y t = 1 := integral_poissonKernel x hζ_re
  have hgpk_int : Integrable (fun t : ℝ => g t * poissonKernel x y t) := by
    refine (hg.norm.mul_const (1 / (π * y))).mono'
      (hg.aestronglyMeasurable.mul (continuous_poissonKernel x hζ_re).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hζ_re.le t)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (g t))
    have hy_pos : 0 < y := hζ_re
    unfold poissonKernel
    have hden : y ^ 2 ≤ (t - x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (t - x)]
    have hpos : 0 < π * y ^ 2 := by positivity
    calc y / (π * ((t - x) ^ 2 + y ^ 2))
        ≤ y / (π * y ^ 2) := by gcongr
      _ = 1 / (π * y) := by field_simp [hy_pos.ne', Real.pi_pos.ne']
  have hc_int : Integrable (fun t : ℝ => g t₀ * poissonKernel x y t) := hpk_int.const_mul (g t₀)
  have hdiff_eq : (∫ t : ℝ, g t * poissonKernel x y t) - g t₀ =
      ∫ t : ℝ, (g t - g t₀) * poissonKernel x y t := by
    have hconst : ∫ t : ℝ, g t₀ * poissonKernel x y t = g t₀ := by
      rw [integral_const_mul, hpk_one, mul_one]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hgpk_int hc_int]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [hdiff_eq]
  have habs_int : Integrable (fun t : ℝ => |g t - g t₀| * poissonKernel x y t) := by
    refine (hgpk_int.sub hc_int).norm.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [← sub_mul, abs_mul, abs_of_nonneg (poissonKernel_nonneg hζ_re.le t)]
  have hle_abs : |∫ t : ℝ, (g t - g t₀) * poissonKernel x y t| ≤
      ∫ t : ℝ, |g t - g t₀| * poissonKernel x y t := by
    calc |∫ t : ℝ, (g t - g t₀) * poissonKernel x y t|
        ≤ ∫ t : ℝ, |(g t - g t₀) * poissonKernel x y t| := abs_integral_le_integral_abs
      _ = ∫ t : ℝ, |g t - g t₀| * poissonKernel x y t := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (poissonKernel_nonneg hζ_re.le t)]
  set S : Set ℝ := {t : ℝ | |t - t₀| < δ} with hS_def
  have hSm : MeasurableSet S :=
    measurableSet_lt (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have hsplit : ∫ t : ℝ, |g t - g t₀| * poissonKernel x y t =
      (∫ t in S, |g t - g t₀| * poissonKernel x y t) +
      (∫ t in Sᶜ, |g t - g t₀| * poissonKernel x y t) :=
    (integral_add_compl hSm habs_int).symm
  -- Inner region `S`: `|g t - g t₀| < ε / 2`
  have hS_bound : ∫ t in S, |g t - g t₀| * poissonKernel x y t ≤ ε / 2 := by
    have h1 : ∫ t in S, |g t - g t₀| * poissonKernel x y t ≤
        ∫ t in S, (ε / 2) * poissonKernel x y t :=
      setIntegral_mono_on habs_int.integrableOn (hpk_int.const_mul (ε / 2)).integrableOn hSm
        fun t ht => mul_le_mul_of_nonneg_right
          (by simpa [Real.dist_eq] using (hδ (by simpa [S, Real.dist_eq] using ht)).le)
          (poissonKernel_nonneg hζ_re.le t)
    have h2 : ∫ t in S, (ε / 2) * poissonKernel x y t ≤ ∫ t : ℝ, (ε / 2) * poissonKernel x y t :=
      setIntegral_le_integral (hpk_int.const_mul (ε / 2))
        (Eventually.of_forall fun t => mul_nonneg (by linarith) (poissonKernel_nonneg hζ_re.le t))
    have h3 : ∫ t : ℝ, (ε / 2) * poissonKernel x y t = ε / 2 := by
      rw [integral_const_mul, hpk_one, mul_one]
    linarith
  -- Outer region `Sᶜ`: `|t - x| ≥ δ / 2`, so `P_{x,y}(t) ≤ y / (π (δ/2)²)` and `∫_{Sᶜ} P_{x,y} ≤ 4y/(πδ)`
  have hSc_dist : ∀ t ∈ Sᶜ, δ / 2 ≤ |t - x| := by
    intro t ht
    have hge : δ ≤ |t - t₀| := not_lt.mp ht
    have htri : |t - t₀| ≤ |t - x| + |x - t₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le (t - x) (x - t₀)
    linarith
  have hSc_bound : ∫ t in Sᶜ, |g t - g t₀| * poissonKernel x y t ≤ y * K := by
    have hgabs_pk : Integrable (fun t : ℝ => |g t| * poissonKernel x y t) := by
      refine hgpk_int.norm.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hζ_re.le t)]
    have htri_int : ∫ t in Sᶜ, |g t - g t₀| * poissonKernel x y t ≤
        (∫ t in Sᶜ, |g t| * poissonKernel x y t) +
        (∫ t in Sᶜ, |g t₀| * poissonKernel x y t) := by
      rw [← integral_add hgabs_pk.integrableOn (hpk_int.const_mul |g t₀|).integrableOn]
      refine setIntegral_mono_on habs_int.integrableOn
        (hgabs_pk.add (hpk_int.const_mul |g t₀|)).integrableOn hSm.compl fun t _ => ?_
      have h1 : |g t - g t₀| ≤ |g t| + |g t₀| := abs_sub _ _
      have := mul_le_mul_of_nonneg_right h1 (poissonKernel_nonneg (x := x) hζ_re.le t)
      linarith
    have hpart1 : ∫ t in Sᶜ, |g t| * poissonKernel x y t ≤ y * (I1 / (π * (δ / 2) ^ 2)) := by
      have hy_pos : 0 < y := hζ_re
      have h1 : ∫ t in Sᶜ, |g t| * poissonKernel x y t ≤
          ∫ t in Sᶜ, |g t| * (y / (π * (δ / 2) ^ 2)) := by
        refine setIntegral_mono_on hgabs_pk.integrableOn
          (hg.abs.mul_const _).integrableOn hSm.compl fun t ht => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        unfold poissonKernel
        have htx : (δ / 2) ^ 2 ≤ (t - x) ^ 2 := by
          rw [← sq_abs (t - x)]
          exact pow_le_pow_left₀ (by positivity) (hSc_dist t ht) 2
        have hden : (δ / 2) ^ 2 ≤ (t - x) ^ 2 + y ^ 2 := by nlinarith
        have hpos : 0 < π * (δ / 2) ^ 2 := by positivity
        gcongr
      have h2 : ∫ t in Sᶜ, |g t| * (y / (π * (δ / 2) ^ 2)) ≤
          I1 * (y / (π * (δ / 2) ^ 2)) := by
        calc ∫ t in Sᶜ, |g t| * (y / (π * (δ / 2) ^ 2))
            ≤ ∫ t : ℝ, |g t| * (y / (π * (δ / 2) ^ 2)) :=
              setIntegral_le_integral (hg.abs.mul_const _)
                (Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (by positivity))
          _ = I1 * (y / (π * (δ / 2) ^ 2)) := integral_mul_const _ _
      have h3 : I1 * (y / (π * (δ / 2) ^ 2)) = y * (I1 / (π * (δ / 2) ^ 2)) := by ring
      linarith
    have hpart2 : ∫ t in Sᶜ, |g t₀| * poissonKernel x y t ≤ y * (|g t₀| * (4 / (π * δ))) := by
      rw [integral_const_mul]
      have hy_pos : 0 < y := hζ_re
      have htail : ∫ t in Sᶜ, poissonKernel x y t ≤ 4 * y / (π * δ) := by
        set T : Set ℝ := {t : ℝ | δ / 2 ≤ |t - x|} with hT_def
        have hsub : Sᶜ ⊆ T := fun t ht => hSc_dist t ht
        have h1 : ∫ t in Sᶜ, poissonKernel x y t ≤ ∫ t in T, poissonKernel x y t :=
          setIntegral_mono_set hpk_int.integrableOn
            (Eventually.of_forall fun t => poissonKernel_nonneg hζ_re.le t)
            (Eventually.of_forall hsub)
        have hT_eq : T = Iic (x - δ / 2) ∪ Ici (x + δ / 2) := by
          ext t
          simp only [T, mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
          constructor
          · rintro (h | h)
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
          · rintro (h | h)
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
        have hdisj : Disjoint (Iic (x - δ / 2)) (Ici (x + δ / 2)) := by
          rw [Set.disjoint_left]
          intro t ht1 ht2
          simp only [mem_Iic, mem_Ici] at ht1 ht2
          linarith
        rw [hT_eq, setIntegral_union hdisj measurableSet_Ici hpk_int.integrableOn hpk_int.integrableOn] at h1
        -- Helper bound: `∫ t in Ioi (x0 + δ / 2), poissonKernel x0 y t ≤ 2 * y / (π * δ)` for any `x0`
        have htail_Ioi : ∀ x0 : ℝ, ∫ t in Ioi (x0 + δ / 2), poissonKernel x0 y t ≤ 2 * y / (π * δ) := by
          intro x0
          let FR : ℝ → ℝ := fun t => -(y / (π * (t - x0)))
          have hFR_deriv : ∀ t ∈ Ioi (x0 + δ / 2), HasDerivAt FR (y / (π * (t - x0) ^ 2)) t := by
            intro t ht
            have htx : 0 < t - x0 := by have : x0 + δ / 2 < t := ht; linarith
            have hd1 : HasDerivAt (fun u : ℝ => π * (u - x0)) π t := by
              simpa using ((hasDerivAt_id t).sub_const x0).const_mul π
            have hd2 := ((hasDerivAt_const t y).div hd1 (by positivity)).neg
            refine hd2.congr_deriv ?_
            field_simp [Real.pi_pos.ne', htx.ne']
            ring
          have hFR_cont : ContinuousWithinAt FR (Ici (x0 + δ / 2)) (x0 + δ / 2) := by
            have htx : π * ((x0 + δ / 2) - x0) ≠ 0 := by
              have : (x0 + δ / 2) - x0 = δ / 2 := by ring
              rw [this]; positivity
            have hc : ContinuousAt FR (x0 + δ / 2) :=
              (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) htx).neg
            exact hc.continuousWithinAt
          have hFR_top : Tendsto FR atTop (𝓝 0) := by
            have hsub : Tendsto (fun t : ℝ => t - x0) atTop atTop := by
              simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -x0))
            have hden : Tendsto (fun t : ℝ => π * (t - x0)) atTop atTop :=
              hsub.const_mul_atTop Real.pi_pos
            simpa [FR] using ((tendsto_const_nhds (x := y)).div_atTop hden).neg
          have hdom_int := integrableOn_Ioi_deriv_of_nonneg hFR_cont hFR_deriv
            (fun t ht => by
              have : 0 < t - x0 := by have : x0 + δ / 2 < t := ht; linarith
              positivity) hFR_top
          have hdom_eval := integral_Ioi_of_hasDerivAt_of_nonneg hFR_cont hFR_deriv
            (fun t ht => by
              have : 0 < t - x0 := by have : x0 + δ / 2 < t := ht; linarith
              positivity) hFR_top
          have hle : ∫ t in Ioi (x0 + δ / 2), poissonKernel x0 y t ≤
              ∫ t in Ioi (x0 + δ / 2), y / (π * (t - x0) ^ 2) := by
            refine setIntegral_mono_on (integrable_poissonKernel x0 hζ_re).integrableOn hdom_int
              measurableSet_Ioi fun t ht => ?_
            have htx : 0 < t - x0 := by have : x0 + δ / 2 < t := ht; linarith
            unfold poissonKernel
            have hden : (t - x0) ^ 2 ≤ (t - x0) ^ 2 + y ^ 2 := by nlinarith
            have hpos : 0 < π * (t - x0) ^ 2 := by positivity
            gcongr
          have hFR_val : 0 - FR (x0 + δ / 2) = 2 * y / (π * δ) := by
            dsimp [FR]; ring_nf
          linarith
        have hR : ∫ t in Ici (x + δ / 2), poissonKernel x y t ≤ 2 * y / (π * δ) := by
          rw [integral_Ici_eq_integral_Ioi]; exact htail_Ioi x
        have hL : ∫ t in Iic (x - δ / 2), poissonKernel x y t ≤ 2 * y / (π * δ) := by
          have h1' : ∫ t in Iic (x - δ / 2), poissonKernel x y t =
              ∫ u in Ioi (-x + δ / 2), poissonKernel (-x) y u := by
            have hneg := integral_comp_neg_Iic (x - δ / 2) (fun u => poissonKernel (-x) y u)
            rw [show -(x - δ / 2) = -x + δ / 2 by ring] at hneg
            rw [← hneg]
            refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
            unfold poissonKernel
            congr 2; ring
          rw [h1']; exact htail_Ioi (-x)
        have hsum4 : 2 * y / (π * δ) + 2 * y / (π * δ) = 4 * y / (π * δ) := by ring
        linarith
      calc |g t₀| * ∫ t in Sᶜ, poissonKernel x y t
          ≤ |g t₀| * (4 * y / (π * δ)) := mul_le_mul_of_nonneg_left htail (abs_nonneg _)
        _ = y * (|g t₀| * (4 / (π * δ))) := by ring
    dsimp only [K]
    linarith
  have hyK : y * K < ε / 2 := by
    have hy_pos : 0 < y := hζ_re
    have hy_le : y < ε / (4 * (K + 1)) := lt_of_lt_of_le hy_lt (min_le_right _ _)
    have hK1 : 0 < K + 1 := by linarith
    have h1 : y * (K + 1) < ε / 4 := by
      have := mul_lt_mul_of_pos_right hy_le hK1
      have heq : ε / (4 * (K + 1)) * (K + 1) = ε / 4 := by field_simp [hK1.ne']
      linarith
    have h2 : y * K ≤ y * (K + 1) := by nlinarith
    linarith
  linarith

/-- Helper: express `(uOrigHolo bt Δ ζ).re` as `-∫_ℝ g(t) P_{-Im ζ, Re ζ}(t) dt`. -/
lemma uOrigHolo_re_eq_full_poisson {bt Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (uOrigHolo bt Δ ζ).re =
      -∫ t : ℝ, (Set.indicator (Ioo (-1 : ℝ) 1) (fun u => spinL Δ (slitX (aOfBt bt) u)) t) *
        poissonKernel (-ζ.im) ζ.re t := by
  rw [uOrigHolo_re_eq_folded hΔ hζ]
  congr 1
  set f : ℝ → ℝ := fun u => spinL Δ (slitX (aOfBt bt) u) with hf_def
  have hfeven : ∀ u, f (-u) = f u := fun u => by simp [f, slitX_neg_v]
  have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) := spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
  have hpk_le : ∀ t, poissonKernel (-ζ.im) ζ.re t ≤ 1 / (π * ζ.re) := fun t => by
    unfold poissonKernel
    have hden : ζ.re ^ 2 ≤ (t - -ζ.im) ^ 2 + ζ.re ^ 2 := by nlinarith [sq_nonneg (t - -ζ.im)]
    calc ζ.re / (π * ((t - -ζ.im) ^ 2 + ζ.re ^ 2))
        ≤ ζ.re / (π * ζ.re ^ 2) := by gcongr
      _ = 1 / (π * ζ.re) := by field_simp [hζ.ne', Real.pi_pos.ne']
  have hmul_int_pos : IntegrableOn (fun t : ℝ => f t * poissonKernel (-ζ.im) ζ.re t) (Ioo 0 1) := by
    refine (hf_int.mul_const (1 / (π * ζ.re))).mono'
      ((measurable_spinL_slitX (aOfBt bt) Δ).aestronglyMeasurable.mul
        (continuous_poissonKernel (-ζ.im) hζ).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t _ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg spinL_nonneg (poissonKernel_nonneg hζ.le t))]
    exact mul_le_mul_of_nonneg_left (hpk_le t) spinL_nonneg
  have hmul_int_neg : IntegrableOn (fun t : ℝ => f t * poissonKernel (-ζ.im) ζ.re (-t)) (Ioo 0 1) := by
    refine (hf_int.mul_const (1 / (π * ζ.re))).mono'
      ((measurable_spinL_slitX (aOfBt bt) Δ).aestronglyMeasurable.mul
        ((continuous_poissonKernel (-ζ.im) hζ).comp continuous_neg).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t _ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg spinL_nonneg (poissonKernel_nonneg hζ.le (-t)))]
    exact mul_le_mul_of_nonneg_left (hpk_le (-t)) spinL_nonneg
  have hLHS : ∫ t : ℝ, (Set.indicator (Ioo (-1 : ℝ) 1) f t) * poissonKernel (-ζ.im) ζ.re t =
      ∫ t in Ioo (-1 : ℝ) 1, f t * poissonKernel (-ζ.im) ζ.re t := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1 <;> simp [ht]
  rw [hLHS]
  have hsplit_set : Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 0 ∪ Ico (0 : ℝ) 1 := by
    ext t; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro ⟨h1, h2⟩; rcases lt_or_ge t 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ico (0 : ℝ) 1) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
  have hneg_eq : ∫ t in Ioo (-1 : ℝ) 0, f t * poissonKernel (-ζ.im) ζ.re t =
      ∫ v in Ioo (0 : ℝ) 1, f v * poissonKernel (-ζ.im) ζ.re (-v) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun u => f u * poissonKernel (-ζ.im) ζ.re u)
    simp only [neg_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [hfeven v]
  have hneg_int : IntegrableOn (fun t : ℝ => f t * poissonKernel (-ζ.im) ζ.re t) (Ioo (-1) 0) := by
    have hpre : Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
      ext v; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have h2 : Integrable (fun v : ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun u => f u * poissonKernel (-ζ.im) ζ.re (-u)) v) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hmul_int_neg
    have h3 := h2.comp_neg
    refine h3.congr (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo (-1 : ℝ) 0
    · have hnt : -t ∈ Ioo (0 : ℝ) 1 := by
        simp only [mem_Ioo] at ht ⊢; constructor <;> linarith
      simp [ht, hnt, hfeven t]
    · have hnt : -t ∉ Ioo (0 : ℝ) 1 := by
        intro h; apply ht; simp only [mem_Ioo] at h ⊢; constructor <;> linarith
      simp [ht, hnt]
  have hpos_int : IntegrableOn (fun t : ℝ => f t * poissonKernel (-ζ.im) ζ.re t) (Ico 0 1) := by
    rwa [integrableOn_Ico_iff_integrableOn_Ioo]
  rw [hsplit_set, setIntegral_union hdisj measurableSet_Ico hneg_int hpos_int,
    integral_Ico_eq_integral_Ioo, hneg_eq, ← integral_add hmul_int_neg hmul_int_pos]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  unfold foldedSlitKernel
  ring

/-- Boundary value of `Re (uOrigHolo bt Δ ζ)` on the slit segment `(-i, i)` (including the tip
`v₀ = 0`): for `|v₀| < 1`, `(uOrigHolo bt Δ ζ).re → -spinL Δ (slitX (aOfBt bt) v₀)`. -/
theorem uOrigHolo_re_tendsto_slit {bt Δ v₀ : ℝ} (hΔ : 0 ≤ Δ) (hv₀ : |v₀| < 1) :
    Tendsto (fun ζ : ℂ => (uOrigHolo bt Δ ζ).re)
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v₀ : ℂ)))
      (𝓝 (-spinL Δ (slitX (aOfBt bt) v₀))) := by
  let g : ℝ → ℝ := Set.indicator (Ioo (-1 : ℝ) 1) (fun u => spinL Δ (slitX (aOfBt bt) u))
  have hg_int : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hsplit : Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 0 ∪ Ico (0 : ℝ) 1 := by
      ext t; simp only [mem_Ioo, mem_union, mem_Ico]
      constructor
      · intro ⟨h1, h2⟩; rcases lt_or_ge t 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hsplit]
    have hpos : IntegrableOn (fun u => spinL Δ (slitX (aOfBt bt) u)) (Ioo 0 1) :=
      spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
    have hneg : IntegrableOn (fun u => spinL Δ (slitX (aOfBt bt) u)) (Ioo (-1) 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      have h1 : Integrable (fun v => (Ioo (0 : ℝ) 1).indicator
          (fun u => spinL Δ (slitX (aOfBt bt) u)) v) :=
        (integrable_indicator_iff measurableSet_Ioo).mpr hpos
      refine h1.comp_neg.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo (-1 : ℝ) 0
      · have hnt : -t ∈ Ioo (0 : ℝ) 1 := by
          simp only [mem_Ioo] at ht ⊢; constructor <;> linarith
        simp [ht, hnt, slitX_neg_v]
      · have hnt : -t ∉ Ioo (0 : ℝ) 1 := by
          intro h; apply ht; simp only [mem_Ioo] at h ⊢; constructor <;> linarith
        simp [ht, hnt]
    exact hneg.union ((integrableOn_Ico_iff_integrableOn_Ioo).mpr hpos)
  have hv_mem : v₀ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hv₀
  have hg_cont : ContinuousAt g v₀ := by
    have hc : ContinuousAt (fun u => spinL Δ (slitX (aOfBt bt) u)) v₀ :=
      (continuousOn_spinL_slitX (aOfBt bt) Δ).continuousAt (isOpen_Ioo.mem_nhds hv_mem)
    refine hc.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hv_mem] with u hu
    simp [g, hu]
  have hval : g v₀ = spinL Δ (slitX (aOfBt bt) v₀) := by simp [g, hv_mem]
  have hlim := (tendsto_integral_poissonKernel_rhp hg_int hg_cont).neg
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact (uOrigHolo_re_eq_full_poisson hΔ hζ).symm

/-- Tip boundary value of `Re (uOrigHolo bt Δ ζ)` at `ζ = 0`:
`(uOrigHolo bt Δ ζ).re → -spinL Δ bt` as `ζ → 0` with `Re ζ > 0`. -/
theorem uOrigHolo_re_tendsto_tip {bt Δ : ℝ} (hbt : 0 ≤ bt) (hΔ : 0 ≤ Δ) :
    Tendsto (fun ζ : ℂ => (uOrigHolo bt Δ ζ).re)
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (0 : ℂ)) (𝓝 (-spinL Δ bt)) := by
  have h := uOrigHolo_re_tendsto_slit (bt := bt) hΔ (v₀ := 0) (by norm_num)
  simpa [slitX_zero_eq hbt] using h

/-- Edge boundary value of `Re (uOrigHolo bt Δ ζ)` at `ζ = -i σ` (`|σ| > 1`):
`(uOrigHolo bt Δ ζ).re → 0` as `ζ → -i σ` with `Re ζ > 0`. -/
theorem uOrigHolo_re_tendsto_edge {bt Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hσ : 1 < |σ|) :
    Tendsto (fun ζ : ℂ => (uOrigHolo bt Δ ζ).re)
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ))) (𝓝 0) := by
  let g : ℝ → ℝ := Set.indicator (Ioo (-1 : ℝ) 1) (fun u => spinL Δ (slitX (aOfBt bt) u))
  have hg_int : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hsplit : Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 0 ∪ Ico (0 : ℝ) 1 := by
      ext t; simp only [mem_Ioo, mem_union, mem_Ico]
      constructor
      · intro ⟨h1, h2⟩; rcases lt_or_ge t 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hsplit]
    have hpos : IntegrableOn (fun u => spinL Δ (slitX (aOfBt bt) u)) (Ioo 0 1) :=
      spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ
    have hneg : IntegrableOn (fun u => spinL Δ (slitX (aOfBt bt) u)) (Ioo (-1) 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      have h1 : Integrable (fun v => (Ioo (0 : ℝ) 1).indicator
          (fun u => spinL Δ (slitX (aOfBt bt) u)) v) :=
        (integrable_indicator_iff measurableSet_Ioo).mpr hpos
      refine h1.comp_neg.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo (-1 : ℝ) 0
      · have hnt : -t ∈ Ioo (0 : ℝ) 1 := by
          simp only [mem_Ioo] at ht ⊢; constructor <;> linarith
        simp [ht, hnt, slitX_neg_v]
      · have hnt : -t ∉ Ioo (0 : ℝ) 1 := by
          intro h; apply ht; simp only [mem_Ioo] at h ⊢; constructor <;> linarith
        simp [ht, hnt]
    exact hneg.union ((integrableOn_Ico_iff_integrableOn_Ioo).mpr hpos)
  have hopen : IsOpen {u : ℝ | 1 < |u|} :=
    isOpen_lt continuous_const continuous_abs
  have hg_cont : ContinuousAt g σ := by
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hσ] with u hu
    have hnot : u ∉ Ioo (-1 : ℝ) 1 := by
      intro h; exact absurd (abs_lt.mpr h) (not_lt.mpr hu.le)
    simp [g, hnot]
  have hval : g σ = 0 := by
    have hnot : σ ∉ Ioo (-1 : ℝ) 1 := by
      intro h; exact absurd (abs_lt.mpr h) (not_lt.mpr hσ.le)
    simp [g, hnot]
  have hlim := (tendsto_integral_poissonKernel_rhp hg_int hg_cont).neg
  rw [hval, neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact (uOrigHolo_re_eq_full_poisson hΔ hζ).symm

/-- Decay at `‖ζ‖ → ∞` in `{Re ζ > 0}` (corresponding to corners `b = ±i/2`):
`(uOrigHolo bt Δ ζ).re → 0` as `‖ζ‖ → ∞` with `Re ζ > 0`. -/
theorem uOrigHolo_re_tendsto_atTop {bt Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun ζ : ℂ => (uOrigHolo bt Δ ζ).re)
      (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 < ζ.re}) (𝓝 0) := by
  set I0 : ℝ := ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX (aOfBt bt) v) with hI0_def
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioo fun _ _ => spinL_nonneg
  have hbound : ∀ ζ : ℂ, 0 < ζ.re → 2 ≤ ‖ζ‖ →
      |(uOrigHolo bt Δ ζ).re| ≤ 4 / π * I0 / ‖ζ‖ := by
    intro ζ hζ h2
    rw [uOrigHolo_re_eq_folded hΔ hζ, abs_neg,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun v _ =>
        mul_nonneg spinL_nonneg (foldedSlitKernel_nonneg hζ.le v))]
    have hker : ∀ v ∈ Ioo (0 : ℝ) 1, foldedSlitKernel ζ v ≤ 4 / (π * ‖ζ‖) := by
      intro v hv
      rw [foldedSlitKernel_eq_re hζ v]
      have hre : (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)).re ≤ ‖ζ / (ζ ^ 2 + (v : ℂ) ^ 2)‖ :=
        Complex.re_le_norm _
      have hden : ‖ζ‖ ^ 2 / 2 ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
        have h1 : ‖ζ ^ 2‖ - ‖(v : ℂ) ^ 2‖ ≤ ‖ζ ^ 2 + (v : ℂ) ^ 2‖ := by
          have := norm_sub_norm_le (ζ ^ 2) (-((v : ℂ) ^ 2))
          simpa using this
        have hv1 : ‖(v : ℂ) ^ 2‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le]; nlinarith [hv.1, hv.2]
        rw [norm_pow] at h1
        nlinarith
      have hquot : ‖ζ / (ζ ^ 2 + (v : ℂ) ^ 2)‖ ≤ 2 / ‖ζ‖ := by
        rw [norm_div]
        have hpos : 0 < ‖ζ‖ ^ 2 / 2 := by positivity
        calc ‖ζ‖ / ‖ζ ^ 2 + (v : ℂ) ^ 2‖ ≤ ‖ζ‖ / (‖ζ‖ ^ 2 / 2) := by gcongr
          _ = 2 / ‖ζ‖ := by field_simp [show ‖ζ‖ ≠ 0 by linarith]
      calc 2 / π * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)).re
          ≤ 2 / π * (2 / ‖ζ‖) := mul_le_mul_of_nonneg_left (hre.trans hquot) (by positivity)
        _ = 4 / (π * ‖ζ‖) := by ring
    have hint := spinL_slitX_integrableOn (A := aOfBt bt) (aOfBt_nonneg bt) hΔ
    have hmono : ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX (aOfBt bt) v) * foldedSlitKernel ζ v ≤
        ∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX (aOfBt bt) v) * (4 / (π * ‖ζ‖)) := by
      refine setIntegral_mono_on ?_ (hint.mul_const _) measurableSet_Ioo fun v hv =>
        mul_le_mul_of_nonneg_left (hker v hv) spinL_nonneg
      refine (hint.mul_const (2 / (π * ζ.re))).mono'
        ((measurable_spinL_slitX (aOfBt bt) Δ).aestronglyMeasurable.mul
          (continuous_foldedSlitKernel hζ).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v _ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg spinL_nonneg (foldedSlitKernel_nonneg hζ.le v))]
      exact mul_le_mul_of_nonneg_left (foldedSlitKernel_le hζ v) spinL_nonneg
    rw [integral_mul_const] at hmono
    calc _ ≤ I0 * (4 / (π * ‖ζ‖)) := hmono
      _ = 4 / π * I0 / ‖ζ‖ := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R : ℝ := max 2 (4 / π * I0 / ε + 1) with hR_def
  have hmem : {ζ : ℂ | R ≤ ‖ζ‖} ∩ {ζ : ℂ | 0 < ζ.re} ∈
      Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 < ζ.re} :=
    Filter.inter_mem_inf (Filter.mem_comap.mpr ⟨Ici R, Filter.Ici_mem_atTop R, fun _ h => h⟩)
      (Filter.mem_principal_self _)
  filter_upwards [hmem] with ζ ⟨hR, hζ⟩
  rw [Real.dist_eq, sub_zero]
  have h2 : 2 ≤ ‖ζ‖ := (le_max_left _ _).trans hR
  have hpos : 0 < ‖ζ‖ := by linarith
  have hR2 : 4 / π * I0 / ε < ‖ζ‖ := lt_of_lt_of_le (by linarith [le_max_right 2 (4 / π * I0 / ε + 1)]) hR
  calc |(uOrigHolo bt Δ ζ).re| ≤ 4 / π * I0 / ‖ζ‖ := hbound ζ hζ h2
    _ < ε := by
        rw [div_lt_iff₀ hpos]
        have := (div_lt_iff₀ hε).mp hR2
        linarith

/-! ### Section 4: `b`-plane boundary values of `uOrig` and `uOrigZero` -/

/-- Full upper-half-strip slit limit of `zetaB A` at `x > b_t`:
as `b → x` from `{0 < b.im ∧ b.im < 1/2}`, `zetaB A b → -i v` where `slitX A v = x`. -/
lemma zetaB_tendsto_slit_upper {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    let v := Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x)
    0 < v ∧ v < 1 ∧ slitX (aOfBt bt) v = x ∧
      Tendsto (zetaB (aOfBt bt)) (𝓝[spinZUpperHalfStrip] (x : ℂ)) (𝓝 (-Complex.I * (v : ℂ))) := by
  set A : ℝ := aOfBt bt with hA_def
  have hA_pos : 0 < A := aOfBt_pos hbt
  have hx_pos : 0 < x := hbt.trans hx
  have hS_gt : Real.sinh (π * bt) < Real.sinh (π * x) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hx Real.pi_pos)
  have hS_pos : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
  have hS2_gt : A < Real.sinh (π * x) ^ 2 := by
    unfold aOfBt at hA_def
    have hsb : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
    rw [hA_def]; nlinarith
  set r : ℝ := Real.sinh (π * x) ^ 2 - A with hr_def
  have hr_pos : 0 < r := sub_pos.mpr hS2_gt
  have hC_pos : 0 < Real.cosh (π * x) := Real.cosh_pos _
  set v : ℝ := Real.sqrt r / Real.cosh (π * x) with hv_def
  have hv0 : 0 < v := div_pos (Real.sqrt_pos.mpr hr_pos) hC_pos
  have hv1 : v < 1 := by
    rw [hv_def, div_lt_one hC_pos]
    have hC2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
    have hr_lt : r < Real.cosh (π * x) ^ 2 := by linarith
    have := Real.sqrt_lt_sqrt hr_pos.le hr_lt
    rwa [Real.sqrt_sq hC_pos.le] at this
  have hxv : slitX A v = x := by
    unfold slitX
    have hv2 : v ^ 2 = r / Real.cosh (π * x) ^ 2 := by
      rw [hv_def, div_pow, Real.sq_sqrt hr_pos.le]
    have hC2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
    have h1v2 : 1 - v ^ 2 = (1 + A) / Real.cosh (π * x) ^ 2 := by
      rw [hv2, hr_def, hC2]; field_simp [hC_pos.ne']; ring
    have hAv2 : A + v ^ 2 = (1 + A) * Real.sinh (π * x) ^ 2 / Real.cosh (π * x) ^ 2 := by
      rw [hv2, hr_def, hC2]; field_simp [hC_pos.ne']; ring
    have hquot : (A + v ^ 2) / (1 - v ^ 2) = Real.sinh (π * x) ^ 2 := by
      rw [hAv2, h1v2]; field_simp [hC_pos.ne', (show (1 + A) ≠ 0 by linarith)]
    rw [hquot, Real.sqrt_sq hS_pos.le, Real.arsinh_sinh]
    field_simp [Real.pi_pos.ne']
  refine ⟨hv0, hv1, hxv, ?_⟩
  let N : ℂ → ℂ := fun b => -(A - Complex.sinh (π * b) ^ 2)
  let D : ℂ → ℂ := fun b => Complex.cosh (π * b)
  have hN0 : N (x : ℂ) = (r : ℂ) := by
    simp only [N, hr_def]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    push_cast; ring
  have hD0 : D (x : ℂ) = ((Real.cosh (π * x) : ℝ) : ℂ) := by
    simp only [D]; rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  have hN_cont : ContinuousAt (fun b : ℂ => csqrt (N b)) (x : ℂ) := by
    have hslit : N (x : ℂ) ∈ Complex.slitPlane := by
      rw [hN0]; exact Or.inl (by simpa using hr_pos)
    exact ContinuousAt.comp (g := csqrt) (f := N) (continuousAt_cpow_const hslit) (by fun_prop)
  have hD_cont : ContinuousAt D (x : ℂ) := by dsimp [D]; fun_prop
  have hD_ne : D (x : ℂ) ≠ 0 := by rw [hD0]; exact_mod_cast hC_pos.ne'
  have hlim : Tendsto (fun b : ℂ => (-Complex.I * csqrt (N b)) / D b) (𝓝 (x : ℂ))
      (𝓝 ((-Complex.I * csqrt (r : ℂ)) / ((Real.cosh (π * x) : ℝ) : ℂ))) := by
    have := ((hN_cont.tendsto.const_mul (-Complex.I)).div hD_cont.tendsto hD_ne)
    rwa [hN0, hD0] at this
  have hval : (-Complex.I * csqrt (r : ℂ)) / ((Real.cosh (π * x) : ℝ) : ℂ) =
      -Complex.I * (v : ℂ) := by
    rw [csqrt_ofReal hr_pos.le, hv_def]
    push_cast; ring
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hopen_re : IsOpen {b : ℂ | 0 < b.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : spinZUpperHalfStrip ∩ {b : ℂ | 0 < b.re} ∈ 𝓝[spinZUpperHalfStrip] (x : ℂ) :=
    inter_mem_nhdsWithin _ (hopen_re.mem_nhds (by simp [hx_pos]))
  filter_upwards [hmem] with b ⟨hb_im, hbre⟩
  have hbq : b ∈ quarterStrip := ⟨hbre, hb_im.1, hb_im.2⟩
  obtain ⟨hsr, hsi, _, _⟩ := sinh_cosh_quadrant hbq
  have him : ((A : ℂ) - Complex.sinh (π * b) ^ 2).im < 0 := by
    simp only [Complex.sub_im, Complex.ofReal_im, sq_im]
    nlinarith [mul_pos hsr hsi]
  show -Complex.I * csqrt (N b) / D b = zetaB A b
  unfold zetaB
  rw [csqrt_of_im_neg him]

/-- `uOrig bt Δ b → -spinL Δ x` as `b → x` (`x > bt`) within `spinZUpperHalfStrip`. -/
theorem uOrig_tendsto_slit_upper {bt Δ x : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (hx : bt < x) :
    Tendsto (uOrig bt Δ) (𝓝[spinZUpperHalfStrip] (x : ℂ)) (𝓝 (-spinL Δ x)) := by
  obtain ⟨hv0, hv1, hxv, hζ_lim⟩ := zetaB_tendsto_slit_upper hbt hx
  have hmaps : Tendsto (zetaB (aOfBt bt)) (𝓝[spinZUpperHalfStrip] (x : ℂ))
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I *
        ((Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x) : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact zetaB_re_pos hbt (by
      refine ⟨by rw [abs_of_pos hb.1]; exact hb.2, ?_⟩
      intro h; linarith [h.1, hb.1])
  have hu := (uOrigHolo_re_tendsto_slit (bt := bt) hΔ (by rw [abs_of_pos hv0]; exact hv1)).comp hmaps
  rwa [hxv] at hu

/-- `uOrig bt Δ b → -spinL Δ bt` as `b → bt` within `slitStrip bt`. -/
theorem uOrig_tendsto_tip {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    Tendsto (uOrig bt Δ) (𝓝[slitStrip bt] (bt : ℂ)) (𝓝 (-spinL Δ bt)) := by
  have hζ_cont : Tendsto (zetaB (aOfBt bt)) (𝓝 (bt : ℂ)) (𝓝 0) := by
    have hN : Tendsto (fun b : ℂ => ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2)
        (𝓝 (bt : ℂ)) (𝓝 0) := by
      have hc : Continuous (fun b : ℂ => ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2) := by
        fun_prop
      convert hc.tendsto (bt : ℂ) using 2
      unfold aOfBt
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      push_cast; ring
    have hsq : Tendsto (fun b : ℂ => csqrt (((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2))
        (𝓝 (bt : ℂ)) (𝓝 0) := by
      have hc' : ContinuousAt csqrt 0 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min 1 (ε ^ 2), lt_min zero_lt_one (sq_pos_of_pos hε), fun z hz => ?_⟩
        rw [dist_zero_right] at hz
        have h0 : csqrt (0 : ℂ) = 0 := by unfold csqrt; rw [Complex.zero_cpow (by norm_num)]
        rw [h0, dist_zero_right]
        have hsq : ‖csqrt z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, csqrt_sq]
        have h1 : ‖csqrt z‖ ^ 2 < ε ^ 2 := hsq.trans_lt (lt_of_lt_of_le hz (min_le_right _ _))
        nlinarith [norm_nonneg (csqrt z), hε]
      have h1 : csqrt (0 : ℂ) = 0 := by
        unfold csqrt; rw [Complex.zero_cpow (by norm_num)]
      rw [← h1]
      exact hc'.tendsto.comp hN
    have hD : Tendsto (fun b : ℂ => Complex.cosh (π * b)) (𝓝 (bt : ℂ))
        (𝓝 ((Real.cosh (π * bt) : ℝ) : ℂ)) := by
      have hc : Continuous (fun b : ℂ => Complex.cosh (π * b)) := by fun_prop
      convert hc.tendsto (bt : ℂ) using 2
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    have hD_ne : ((Real.cosh (π * bt) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.cosh_pos _).ne'
    have hdiv := hsq.div hD hD_ne
    rw [zero_div] at hdiv
    exact hdiv
  have hmaps : Tendsto (zetaB (aOfBt bt)) (𝓝[slitStrip bt] (bt : ℂ))
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hζ_cont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact zetaB_re_pos hbt hb
  exact (uOrigHolo_re_tendsto_tip hbt.le hΔ).comp hmaps

/-- `uOrig bt Δ b → 0` as `b → u + i/2` (`u ∈ ℝ`) within `slitStrip bt`. -/
theorem uOrig_tendsto_edge {bt Δ u : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    Tendsto (uOrig bt Δ) (𝓝[slitStrip bt] ((u : ℂ) + Complex.I / 2)) (𝓝 0) := by
  by_cases hu0 : u = 0
  · subst hu0
    have hnorm : Tendsto (fun b : ℂ => ‖zetaB (aOfBt bt) b‖)
        (𝓝[slitStrip bt] ((0 : ℂ) + Complex.I / 2)) atTop := by
      have hnum : Tendsto (fun b : ℂ => ‖csqrt (((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2)‖)
          (𝓝 ((0 : ℂ) + Complex.I / 2)) (𝓝 (Real.sqrt (aOfBt bt + 1))) := by
        have hval : ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * ((0 : ℂ) + Complex.I / 2)) ^ 2 =
            ((aOfBt bt + 1 : ℝ) : ℂ) := by
          have h1 : π * ((0 : ℂ) + Complex.I / 2) = ((π / 2 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]
          push_cast; ring_nf; simp [Complex.I_sq]; ring
        have hpos : 0 < aOfBt bt + 1 := by linarith [aOfBt_nonneg bt]
        have hslit : ((aOfBt bt + 1 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hpos)
        have hc : ContinuousAt (fun b : ℂ => csqrt (((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2))
            ((0 : ℂ) + Complex.I / 2) := by
          refine ContinuousAt.comp (g := csqrt) (f := fun b => ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2)
            (by rw [hval]; exact continuousAt_cpow_const hslit) (by fun_prop)
        have := hc.norm.tendsto
        rw [hval, csqrt_ofReal hpos.le, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
        exact this
      have hden : Tendsto (fun b : ℂ => ‖Complex.cosh (π * b)‖)
          (𝓝[slitStrip bt] ((0 : ℂ) + Complex.I / 2)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun b : ℂ => ‖Complex.cosh (π * b)‖) := by fun_prop
          have h0 : Complex.cosh (π * ((0 : ℂ) + Complex.I / 2)) = 0 := by
            have h1 : π * ((0 : ℂ) + Complex.I / 2) = ((π / 2 : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [h1, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]
            simp
          have ht := hc.tendsto ((0 : ℂ) + Complex.I / 2)
          rw [h0, norm_zero] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with b hb
          exact norm_pos_iff.mpr (cosh_ne_zero hb.1)
      have hdiv := (hnum.mono_left nhdsWithin_le_nhds).pos_mul_atTop
        (Real.sqrt_pos.mpr (by linarith [aOfBt_nonneg bt])) (tendsto_inv_nhdsGT_zero.comp hden)
      refine hdiv.congr fun b => ?_
      simp [zetaB, div_eq_mul_inv]
    have hinf : Tendsto (zetaB (aOfBt bt)) (𝓝[slitStrip bt] ((0 : ℂ) + Complex.I / 2))
        (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 < ζ.re}) := by
      refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hnorm, ?_⟩
      rw [tendsto_principal]
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact zetaB_re_pos hbt hb
    exact (uOrigHolo_re_tendsto_atTop hΔ).comp hinf
  · have hu_pos_or : 0 < |u| := abs_pos.mpr hu0
    -- By evenness `uOrig bt Δ (-b) = uOrig bt Δ b`, handle `u ≠ 0` directly via `zetaB` continuity
    have hval : ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) ^ 2 =
        ((aOfBt bt + Real.cosh (π * u) ^ 2 : ℝ) : ℂ) := by
      have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hb, sinh_pi_add_I, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      push_cast; ring_nf; simp [Complex.I_sq]
    have hDval : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) =
        ((Real.sinh (π * u) : ℝ) : ℂ) * Complex.I := by
      have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hb, cosh_pi_add_I, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      push_cast; ring
    have hpos : 0 < aOfBt bt + Real.cosh (π * u) ^ 2 := by
      have h1 := aOfBt_nonneg bt
      have h2 := Real.cosh_pos (π * u)
      positivity
    have hS_ne : Real.sinh (π * u) ≠ 0 := by
      intro h; exact hu0 (by
        have h0 : π * u = 0 := Real.sinh_strictMono.injective (by simpa [Real.sinh_zero] using h)
        rcases mul_eq_zero.mp h0 with hpi | hu'; exact absurd hpi Real.pi_ne_zero; exact hu')
    have hD_ne : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) ≠ 0 := by
      rw [hDval]; exact mul_ne_zero (by exact_mod_cast hS_ne) Complex.I_ne_zero
    have hζ_cont : ContinuousAt (zetaB (aOfBt bt)) ((u : ℂ) + Complex.I / 2) := by
      unfold zetaB
      have hslit : ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) ^ 2 ∈
          Complex.slitPlane := by
        rw [hval]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hpos))
      exact (ContinuousAt.comp (g := csqrt)
        (f := fun b : ℂ => ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2)
        (continuousAt_cpow_const hslit) (by fun_prop)).div (by fun_prop) hD_ne
    set σ : ℝ := Real.sqrt (aOfBt bt + Real.cosh (π * u) ^ 2) / Real.sinh (π * u) with hσ_def
    have hζ_val : zetaB (aOfBt bt) ((u : ℂ) + Complex.I / 2) = -Complex.I * (σ : ℂ) := by
      unfold zetaB
      rw [hval, hDval, csqrt_ofReal hpos.le, hσ_def]
      have hS_neC : (Real.sinh (π * u) : ℂ) ≠ 0 := by exact_mod_cast hS_ne
      rw [Complex.ofReal_div]
      field_simp [hS_neC, Complex.I_ne_zero]
      ring_nf; simp [Complex.I_sq]
    have hσ_gt : 1 < |σ| := by
      rw [hσ_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), one_lt_div (abs_pos.mpr hS_ne)]
      have hC2 : Real.cosh (π * u) ^ 2 = 1 + Real.sinh (π * u) ^ 2 := by rw [Real.cosh_sq]; ring
      have h1 : |Real.sinh (π * u)| ^ 2 < aOfBt bt + Real.cosh (π * u) ^ 2 := by
        rw [sq_abs, hC2]; linarith [aOfBt_nonneg bt]
      have := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq (abs_nonneg _)] at this
    have hmaps : Tendsto (zetaB (aOfBt bt)) (𝓝[slitStrip bt] ((u : ℂ) + Complex.I / 2))
        (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [← hζ_val]; exact hζ_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact zetaB_re_pos hbt hb
    exact (uOrigHolo_re_tendsto_edge hΔ hσ_gt).comp hmaps

/-- `uOrigZero Δ b → -spinL Δ x` as `b → x` (`x ∈ ℝ`) within `spinZUpperHalfStrip`. -/
theorem uOrigZero_tendsto_real {Δ x : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (uOrigZero Δ) (𝓝[spinZUpperHalfStrip] (x : ℂ)) (𝓝 (-spinL Δ x)) := by
  set v : ℝ := Real.tanh (π * x) with hv_def
  have hv_abs : |v| < 1 := by
    rw [hv_def, Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
      div_lt_one (Real.cosh_pos _)]
    have hsq : Real.sinh (π * x) ^ 2 < Real.cosh (π * x) ^ 2 := by rw [Real.cosh_sq]; linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos _).le] at this
  have hxv : slitX 0 v = |x| := by
    unfold slitX
    have h1v : 1 - v ^ 2 = 1 / Real.cosh (π * x) ^ 2 := by
      rw [hv_def, Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq]
      have hc := (Real.cosh_pos (π * x)).ne'
      have h1 : Real.sinh (π * x) ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hc, h1]
      ring
    have hv2 : (0 + v ^ 2) / (1 - v ^ 2) = Real.sinh (π * x) ^ 2 := by
      rw [zero_add, h1v, hv_def, Real.tanh_eq_sinh_div_cosh, div_pow]
      have hc := (Real.cosh_pos (π * x)).ne'
      field_simp [hc]
    rw [hv2, Real.sqrt_sq_eq_abs, show |Real.sinh (π * x)| = Real.sinh (π * |x|) by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
      · rw [abs_of_nonpos hx, mul_neg, Real.sinh_neg,
          abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx))],
      Real.arsinh_sinh]
    field_simp [Real.pi_pos.ne']
  have hζ_cont : ContinuousAt zetaZero (x : ℂ) := by
    unfold zetaZero
    have hc : Complex.cosh (π * (x : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      exact_mod_cast (Real.cosh_pos _).ne'
    exact continuousAt_const.mul ((by fun_prop : ContinuousAt (fun b : ℂ => Complex.sinh (π * b)) _).div
      (by fun_prop) hc)
  have hζ_val : zetaZero (x : ℂ) = -Complex.I * (v : ℂ) := by
    unfold zetaZero
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_div,
      ← Real.tanh_eq_sinh_div_cosh]
  have hmaps : Tendsto zetaZero (𝓝[spinZUpperHalfStrip] (x : ℂ))
      (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← hζ_val]; exact hζ_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact zetaZero_re_pos hb
  have hu := (uOrigHolo_re_tendsto_slit (bt := 0) hΔ hv_abs).comp hmaps
  have ha0 : aOfBt 0 = 0 := by unfold aOfBt; simp
  have hLabs : spinL Δ |x| = spinL Δ x := by simp [spinL]
  rw [ha0, hxv, hLabs] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (uOrigZero_eq_re_of_im_nonneg Δ hb.1.le).symm

/-- `uOrigZero Δ b → 0` as `b → u + i/2` (`u ∈ ℝ`) within `spinZUpperHalfStrip`. -/
theorem uOrigZero_tendsto_edge {Δ u : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (uOrigZero Δ) (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2)) (𝓝 0) := by
  by_cases hu0 : u = 0
  · subst hu0
    have hnorm : Tendsto (fun b : ℂ => ‖zetaZero b‖)
        (𝓝[spinZUpperHalfStrip] ((0 : ℂ) + Complex.I / 2)) atTop := by
      have hnum : Tendsto (fun b : ℂ => ‖Complex.sinh (π * b)‖)
          (𝓝 ((0 : ℂ) + Complex.I / 2)) (𝓝 1) := by
        have hc : Continuous (fun b : ℂ => ‖Complex.sinh (π * b)‖) := by fun_prop
        have h1 : Complex.sinh (π * ((0 : ℂ) + Complex.I / 2)) = Complex.I := by
          rw [show π * ((0 : ℂ) + Complex.I / 2) = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]
          simp
        have ht := hc.tendsto ((0 : ℂ) + Complex.I / 2)
        rw [h1, norm_I] at ht
        exact ht
      have hden : Tendsto (fun b : ℂ => ‖Complex.cosh (π * b)‖)
          (𝓝[spinZUpperHalfStrip] ((0 : ℂ) + Complex.I / 2)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun b : ℂ => ‖Complex.cosh (π * b)‖) := by fun_prop
          have h0 : Complex.cosh (π * ((0 : ℂ) + Complex.I / 2)) = 0 := by
            rw [show π * ((0 : ℂ) + Complex.I / 2) = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]
            simp
          have ht := hc.tendsto ((0 : ℂ) + Complex.I / 2)
          rw [h0, norm_zero] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with b hb
          exact norm_pos_iff.mpr (cosh_ne_zero (by rw [abs_of_pos hb.1]; exact hb.2))
      have hdiv := (hnum.mono_left nhdsWithin_le_nhds).pos_mul_atTop zero_lt_one
        (tendsto_inv_nhdsGT_zero.comp hden)
      refine hdiv.congr fun b => ?_
      simp [zetaZero, div_eq_mul_inv]
    have hinf : Tendsto zetaZero (𝓝[spinZUpperHalfStrip] ((0 : ℂ) + Complex.I / 2))
        (Filter.comap norm atTop ⊓ 𝓟 {ζ : ℂ | 0 < ζ.re}) := by
      refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hnorm, ?_⟩
      rw [tendsto_principal]
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact zetaZero_re_pos hb
    have hu := (uOrigHolo_re_tendsto_atTop (bt := 0) hΔ).comp hinf
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (uOrigZero_eq_re_of_im_nonneg Δ hb.1.le).symm
  · have hS_ne : Real.sinh (π * u) ≠ 0 := by
      intro h; exact hu0 (by
        have h0 : π * u = 0 := Real.sinh_strictMono.injective (by simpa [Real.sinh_zero] using h)
        rcases mul_eq_zero.mp h0 with hpi | hu'; exact absurd hpi Real.pi_ne_zero; exact hu')
    have hDval : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) =
        ((Real.sinh (π * u) : ℝ) : ℂ) * Complex.I := by
      have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hb, cosh_pi_add_I, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      push_cast; ring
    have hNval : Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) =
        ((Real.cosh (π * u) : ℝ) : ℂ) * Complex.I := by
      have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hb, sinh_pi_add_I, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      push_cast; ring
    have hD_ne : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) ≠ 0 := by
      rw [hDval]; exact mul_ne_zero (by exact_mod_cast hS_ne) Complex.I_ne_zero
    have hζ_cont : ContinuousAt zetaZero ((u : ℂ) + Complex.I / 2) := by
      unfold zetaZero
      exact continuousAt_const.mul ((by fun_prop : ContinuousAt (fun b : ℂ => Complex.sinh (π * b)) _).div
        (by fun_prop) hD_ne)
    set σ : ℝ := Real.cosh (π * u) / Real.sinh (π * u) with hσ_def
    have hζ_val : zetaZero ((u : ℂ) + Complex.I / 2) = -Complex.I * (σ : ℂ) := by
      unfold zetaZero
      rw [hNval, hDval, hσ_def]
      have hS_neC : (Real.sinh (π * u) : ℂ) ≠ 0 := by exact_mod_cast hS_ne
      push_cast
      field_simp [hS_neC, Complex.I_ne_zero]
    have hσ_gt : 1 < |σ| := by
      rw [hσ_def, abs_div, abs_of_pos (Real.cosh_pos _), one_lt_div (abs_pos.mpr hS_ne)]
      have hsq : Real.sinh (π * u) ^ 2 < Real.cosh (π * u) ^ 2 := by rw [Real.cosh_sq]; linarith
      have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos _).le] at this
    have hmaps : Tendsto zetaZero (𝓝[spinZUpperHalfStrip] ((u : ℂ) + Complex.I / 2))
        (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [← hζ_val]; exact hζ_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact zetaZero_re_pos hb
    have hu := (uOrigHolo_re_tendsto_edge (bt := 0) hΔ hσ_gt).comp hmaps
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (uOrigZero_eq_re_of_im_nonneg Δ hb.1.le).symm

/-! ### Section 5: Tip limit deriving `szC1` (`isl:eq-F21`) -/

/-- The `s ↦ v` parametrization of the slit: `v(s) = sinh(π b_t) sinh(s) / √(1 + A cosh²(s))`. -/
noncomputable def slitVOfS (bt s : ℝ) : ℝ :=
  Real.sinh (π * bt) * Real.sinh s / Real.sqrt (1 + aOfBt bt * Real.cosh s ^ 2)

lemma slitVOfS_pos {bt s : ℝ} (hbt : 0 < bt) (hs : 0 < s) : 0 < slitVOfS bt s := by
  unfold slitVOfS
  have h1 : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
  have h2 : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have h3 : 0 < Real.sqrt (1 + aOfBt bt * Real.cosh s ^ 2) :=
    Real.sqrt_pos.mpr (by have := aOfBt_nonneg bt; positivity)
  positivity

lemma slitVOfS_lt_one {bt s : ℝ} (hbt : 0 < bt) (hs : 0 < s) : slitVOfS bt s < 1 := by
  unfold slitVOfS
  have hA : aOfBt bt = Real.sinh (π * bt) ^ 2 := rfl
  have hpos : 0 < Real.sqrt (1 + aOfBt bt * Real.cosh s ^ 2) :=
    Real.sqrt_pos.mpr (by have := aOfBt_nonneg bt; positivity)
  rw [div_lt_one hpos]
  have hsq : (Real.sinh (π * bt) * Real.sinh s) ^ 2 < 1 + aOfBt bt * Real.cosh s ^ 2 := by
    rw [mul_pow, ← hA, Real.cosh_sq]
    have := aOfBt_pos hbt
    nlinarith
  have hnn : 0 ≤ Real.sinh (π * bt) * Real.sinh s := by
    have h1 := (Real.sinh_pos_iff.mpr (by positivity : 0 < π * bt)).le
    have h2 := (Real.sinh_pos_iff.mpr hs).le
    positivity
  have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq hnn] at this

lemma slitX_slitVOfS {bt s : ℝ} (hbt : 0 < bt) (_hs : 0 < s) :
    slitX (aOfBt bt) (slitVOfS bt s) = szX bt s := by
  set A := aOfBt bt
  set S := Real.sinh (π * bt)
  have hS : 0 < S := Real.sinh_pos_iff.mpr (by positivity)
  have hA : A = S ^ 2 := rfl
  have hden_pos : 0 < 1 + A * Real.cosh s ^ 2 := by have := aOfBt_nonneg bt; positivity
  have hv2 : slitVOfS bt s ^ 2 = A * Real.sinh s ^ 2 / (1 + A * Real.cosh s ^ 2) := by
    unfold slitVOfS
    rw [div_pow, mul_pow, ← hA, Real.sq_sqrt hden_pos.le]
  have hch : Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 := by rw [Real.cosh_sq]; ring
  have h1v2 : 1 - slitVOfS bt s ^ 2 = (1 + A) / (1 + A * Real.cosh s ^ 2) := by
    rw [hv2]; field_simp [hden_pos.ne']; rw [hch]; ring
  have hAv2 : A + slitVOfS bt s ^ 2 = A * (1 + A) * Real.cosh s ^ 2 / (1 + A * Real.cosh s ^ 2) := by
    rw [hv2]; field_simp [hden_pos.ne']; rw [hch]; ring
  have hquot : (A + slitVOfS bt s ^ 2) / (1 - slitVOfS bt s ^ 2) = (S * Real.cosh s) ^ 2 := by
    rw [hAv2, h1v2, hA]
    have h1A : 1 + S ^ 2 ≠ 0 := by positivity
    field_simp [hden_pos.ne', h1A]
  unfold slitX szX
  rw [hquot, Real.sqrt_sq (mul_nonneg hS.le (Real.cosh_pos s).le)]

lemma hasDerivAt_slitVOfS {bt : ℝ} (_hbt : 0 < bt) (s : ℝ) :
    HasDerivAt (slitVOfS bt)
      (Real.sinh (π * bt) * (1 + aOfBt bt) * Real.cosh s /
        (1 + aOfBt bt * Real.cosh s ^ 2) ^ ((3 : ℝ) / 2)) s := by
  set A := aOfBt bt
  set S := Real.sinh (π * bt)
  have hA : A = S ^ 2 := rfl
  have hD_pos : 0 < 1 + A * Real.cosh s ^ 2 := by have := aOfBt_nonneg bt; positivity
  have hnum : HasDerivAt (fun t => S * Real.sinh t) (S * Real.cosh s) s :=
    (Real.hasDerivAt_sinh s).const_mul S
  have hinner : HasDerivAt (fun t => 1 + A * Real.cosh t ^ 2)
      (2 * A * Real.cosh s * Real.sinh s) s := by
    have h1 := ((Real.hasDerivAt_cosh s).pow 2).const_mul A |>.const_add 1
    refine h1.congr_deriv ?_; ring
  have hden : HasDerivAt (fun t => Real.sqrt (1 + A * Real.cosh t ^ 2))
      (A * Real.cosh s * Real.sinh s / Real.sqrt (1 + A * Real.cosh s ^ 2)) s := by
    refine (hinner.sqrt hD_pos.ne').congr_deriv ?_; ring
  have hq := hnum.div hden (Real.sqrt_pos.mpr hD_pos).ne'
  refine hq.congr_deriv ?_
  have hsq : Real.sqrt (1 + A * Real.cosh s ^ 2) ^ 2 = 1 + A * Real.cosh s ^ 2 :=
    Real.sq_sqrt hD_pos.le
  have hrpow : (1 + A * Real.cosh s ^ 2) ^ ((3 : ℝ) / 2) =
      (1 + A * Real.cosh s ^ 2) * Real.sqrt (1 + A * Real.cosh s ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hch : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
  rw [hrpow]
  have hsr : Real.sqrt (1 + A * Real.cosh s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  field_simp [hsr, hD_pos.ne']
  have hsq' : Real.sqrt (1 + Real.cosh s ^ 2 * A) ^ 2 = 1 + Real.cosh s ^ 2 * A := by
    rw [mul_comm (Real.cosh s ^ 2) A, hsq]
  rw [hsq']
  have hD' : Real.sqrt (1 + Real.cosh s ^ 2 * A) ^ 3 =
      (1 + Real.cosh s ^ 2 * A) * Real.sqrt (1 + Real.cosh s ^ 2 * A) := by
    rw [pow_succ, hsq']
  rw [hD']
  have hnum_eq : 1 + Real.cosh s ^ 2 * A - A * Real.sinh s ^ 2 = 1 + A := by
    linear_combination A * hch
  rw [hnum_eq]

lemma slitVOfS_strictMono {bt : ℝ} (hbt : 0 < bt) : StrictMonoOn (slitVOfS bt) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_slitVOfS hbt s).continuousAt).continuousOn
  · intro s _
    rw [(hasDerivAt_slitVOfS hbt s).deriv]
    have hS : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
    have hA : 0 ≤ aOfBt bt := aOfBt_nonneg bt
    have hD : 0 < 1 + aOfBt bt * Real.cosh s ^ 2 := by positivity
    have hC : 0 < Real.cosh s := Real.cosh_pos s
    positivity

lemma slitVOfS_image_Ioi {bt : ℝ} (hbt : 0 < bt) : slitVOfS bt '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨slitVOfS_pos hbt hs, slitVOfS_lt_one hbt hs⟩
  · rintro ⟨hv0, hv1⟩
    set A := aOfBt bt
    have hA : 0 < A := aOfBt_pos hbt
    have h1v : 0 < 1 - v ^ 2 := by nlinarith
    set y : ℝ := Real.sqrt ((A + v ^ 2) / (1 - v ^ 2)) / Real.sinh (π * bt) with hy_def
    have hS : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
    have hy_gt : 1 < y := by
      rw [hy_def, one_lt_div hS]
      have h1 : Real.sinh (π * bt) ^ 2 < (A + v ^ 2) / (1 - v ^ 2) := by
        rw [lt_div_iff₀ h1v]
        have : Real.sinh (π * bt) ^ 2 = A := rfl
        nlinarith
      have := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rwa [Real.sqrt_sq hS.le] at this
    set s : ℝ := Real.arcosh y with hs_def
    have hs_pos : 0 < s := by
      rw [hs_def]; exact Real.arcosh_pos hy_gt
    refine ⟨s, hs_pos, ?_⟩
    have hcs : Real.cosh s = y := Real.cosh_arcosh hy_gt.le
    have hcs2 : Real.cosh s ^ 2 = (A + v ^ 2) / (A * (1 - v ^ 2)) := by
      rw [hcs, hy_def, div_pow, Real.sq_sqrt (by positivity)]
      have : Real.sinh (π * bt) ^ 2 = A := rfl
      rw [this]; field_simp [hA.ne', h1v.ne']
    have hss2 : Real.sinh s ^ 2 = (1 + A) * v ^ 2 / (A * (1 - v ^ 2)) := by
      have := Real.cosh_sq_sub_sinh_sq s
      rw [hcs2] at this
      have h1 : Real.sinh s ^ 2 = (A + v ^ 2) / (A * (1 - v ^ 2)) - 1 := by linarith
      rw [h1]; field_simp [hA.ne', h1v.ne']; ring
    have hD : 1 + A * Real.cosh s ^ 2 = (1 + A) / (1 - v ^ 2) := by
      rw [hcs2]; field_simp [hA.ne', h1v.ne']; ring
    have hsq_eq : slitVOfS bt s ^ 2 = v ^ 2 := by
      unfold slitVOfS
      rw [div_pow, mul_pow, Real.sq_sqrt (by rw [hD]; positivity), hD, hss2]
      have : Real.sinh (π * bt) ^ 2 = A := rfl
      rw [this]; field_simp [hA.ne', h1v.ne', (show 1 + A ≠ 0 by linarith)]
    exact (sq_eq_sq₀ (slitVOfS_pos hbt hs_pos).le hv0.le).mp hsq_eq

lemma hasDerivAt_szX {bt : ℝ} (s : ℝ) :
    HasDerivAt (szX bt) (slitVOfS bt s / π) s := by
  unfold szX slitVOfS
  have h1 : HasDerivAt (fun t => Real.sinh (π * bt) * Real.cosh t)
      (Real.sinh (π * bt) * Real.sinh s) s :=
    (Real.hasDerivAt_cosh s).const_mul _
  have h2 := (Real.hasDerivAt_arsinh _).comp s h1 |>.div_const π
  refine h2.congr_deriv ?_
  have hA : aOfBt bt = Real.sinh (π * bt) ^ 2 := rfl
  rw [hA, mul_pow]
  ring

lemma hasDerivAt_spinL_pos {Δ x : ℝ} (hx : 0 < x) (hΔ : 0 ≤ Δ) :
    HasDerivAt (spinL Δ) (π / 3 * (x / Real.sqrt (x ^ 2 + Δ) + 1)) x := by
  have hpos : 0 < x ^ 2 + Δ := by positivity
  have hd : HasDerivAt (fun t : ℝ => π / 3 * (Real.sqrt (t ^ 2 + Δ) + t))
      (π / 3 * (x / Real.sqrt (x ^ 2 + Δ) + 1)) x := by
    have h1 := ((hasDerivAt_pow 2 x).add_const Δ).sqrt hpos.ne'
    have h2 := (h1.add (hasDerivAt_id x)).const_mul (π / 3)
    refine h2.congr_deriv ?_
    have hsr : Real.sqrt (x ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hsr]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact spinL_of_nonneg (le_of_lt ht)

/-- Integrability of `(L_Δ(slitX A v) - L_Δ(bt)) / v²` on `(0, 1)` for `bt > 0`, `Δ ≥ 0`. -/
theorem spinL_slitX_sub_div_sq_integrableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    IntegrableOn (fun v : ℝ => (spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2)
      (Ioo (0 : ℝ) 1) := by
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  have hS : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
  have hmeas : Measurable (fun v : ℝ => (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2) :=
    ((measurable_spinL_slitX A Δ).sub measurable_const).div (measurable_id.pow_const 2)
  have hsplit : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 := by
    ext v; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩; rcases le_or_gt v (1 / 2) with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · -- Near `v = 0`: bounded by a constant
    set M : ℝ := 2 * (1 + A) / (3 * Real.sinh (π * bt)) with hM_def
    refine Measure.integrableOn_of_bounded (M := M) (by simp) hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv => ?_)
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 / 2 := hv.2
    have h1v2 : 3 / 4 ≤ 1 - v ^ 2 := by nlinarith
    have hx_ge : bt ≤ slitX A v := by
      have h0 : slitX A 0 = bt := slitX_zero_eq hbt.le
      rw [← h0]
      unfold slitX
      refine div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.mpr (Real.sqrt_le_sqrt ?_)) Real.pi_pos.le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero, div_one]
      rw [le_div_iff₀ (by linarith : 0 < 1 - v ^ 2)]
      nlinarith
    have hL_nn : 0 ≤ spinL Δ (slitX A v) - spinL Δ bt := by
      rw [spinL_of_nonneg (hbt.le.trans hx_ge), spinL_of_nonneg hbt.le]
      have hsq : Real.sqrt (bt ^ 2 + Δ) ≤ Real.sqrt (slitX A v ^ 2 + Δ) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have := Real.pi_pos
      nlinarith
    have hL_le : spinL Δ (slitX A v) - spinL Δ bt ≤ 2 * π / 3 * (slitX A v - bt) := by
      rw [spinL_of_nonneg (hbt.le.trans hx_ge), spinL_of_nonneg hbt.le]
      have hsq : Real.sqrt (slitX A v ^ 2 + Δ) - Real.sqrt (bt ^ 2 + Δ) ≤ slitX A v - bt := by
        have hpos : 0 < Real.sqrt (slitX A v ^ 2 + Δ) + Real.sqrt (bt ^ 2 + Δ) := by
          have := Real.sqrt_pos.mpr (by positivity : 0 < bt ^ 2 + Δ)
          have := Real.sqrt_nonneg (slitX A v ^ 2 + Δ)
          linarith
        have hnum : (Real.sqrt (slitX A v ^ 2 + Δ) - Real.sqrt (bt ^ 2 + Δ)) *
            (Real.sqrt (slitX A v ^ 2 + Δ) + Real.sqrt (bt ^ 2 + Δ)) =
            (slitX A v - bt) * (slitX A v + bt) := by
          have h1 := Real.sq_sqrt (by positivity : 0 ≤ slitX A v ^ 2 + Δ)
          have h2 := Real.sq_sqrt (by positivity : 0 ≤ bt ^ 2 + Δ)
          nlinarith
        have hle_sum : slitX A v + bt ≤ Real.sqrt (slitX A v ^ 2 + Δ) + Real.sqrt (bt ^ 2 + Δ) := by
          have h1 : slitX A v ≤ Real.sqrt (slitX A v ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
          have h2 : bt ≤ Real.sqrt (bt ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
          linarith
        nlinarith [sub_nonneg.mpr hx_ge]
      have := Real.pi_pos
      nlinarith
    have hx_sub : slitX A v - bt ≤ (1 + A) * v ^ 2 / (π * Real.sinh (π * bt)) := by
      set y := Real.sqrt ((A + v ^ 2) / (1 - v ^ 2))
      set y0 := Real.sinh (π * bt)
      have hy0_sq : y0 ^ 2 = A := rfl
      have hy_ge : y0 ≤ y := by
        have h1 : y0 ^ 2 ≤ (A + v ^ 2) / (1 - v ^ 2) := by
          rw [hy0_sq, le_div_iff₀ (by linarith : 0 < 1 - v ^ 2)]; nlinarith
        simpa [Real.sqrt_sq hS.le] using Real.sqrt_le_sqrt h1
      have harsinh_lip : Real.arsinh y - Real.arsinh y0 ≤ y - y0 := by
        have hm : AntitoneOn (fun t : ℝ => Real.arsinh t - t) (Ici 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
          · exact (Real.continuous_arsinh.sub continuous_id).continuousOn
          · intro t _; exact ((Real.hasDerivAt_arsinh t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
          · intro t _
            have hd : HasDerivAt (fun x : ℝ => Real.arsinh x - x) ((Real.sqrt (1 + t ^ 2))⁻¹ - 1) t :=
              (Real.hasDerivAt_arsinh t).sub (hasDerivAt_id t)
            rw [hd.deriv]
            have hge : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
              rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith
            have hle1 : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
            linarith
        have := hm (mem_Ici.mpr hS.le) (mem_Ici.mpr (hS.le.trans hy_ge)) hy_ge
        linarith
      have hy_diff : y - y0 ≤ (1 + A) * v ^ 2 / Real.sinh (π * bt) := by
        have hsq_diff : y ^ 2 - y0 ^ 2 = (1 + A) * v ^ 2 / (1 - v ^ 2) := by
          rw [Real.sq_sqrt (div_nonneg (by positivity) (by linarith)), hy0_sq]
          field_simp [show 1 - v ^ 2 ≠ 0 by linarith]; ring
        have hsum : 2 * y0 ≤ y + y0 := by linarith
        have hpos : 0 < y + y0 := by linarith
        calc y - y0 = (y ^ 2 - y0 ^ 2) / (y + y0) := by field_simp [hpos.ne']; ring
          _ ≤ ((1 + A) * v ^ 2 / (1 - v ^ 2)) / (2 * y0) := by
              rw [hsq_diff]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsum
          _ = (1 + A) * v ^ 2 / (2 * (1 - v ^ 2) * y0) := by
              field_simp [hS.ne', show 1 - v ^ 2 ≠ 0 by linarith]
          _ ≤ (1 + A) * v ^ 2 / y0 := by
              refine div_le_div_of_nonneg_left (by positivity) hS ?_
              nlinarith
      have hxb : slitX A v - bt = (Real.arsinh y - Real.arsinh y0) / π := by
        unfold slitX
        have hbt_eq : bt = Real.arsinh y0 / π := by
          dsimp [y0]; rw [Real.arsinh_sinh]; field_simp [Real.pi_pos.ne']
        conv_lhs => rw [hbt_eq]
        dsimp only [y]
        ring
      rw [hxb, show (1 + A) * v ^ 2 / (π * Real.sinh (π * bt)) =
        ((1 + A) * v ^ 2 / Real.sinh (π * bt)) / π by ring]
      exact div_le_div_of_nonneg_right (harsinh_lip.trans hy_diff) Real.pi_pos.le
    rw [Real.norm_of_nonneg (div_nonneg hL_nn (sq_nonneg v)), div_le_iff₀ (sq_pos_of_pos hv0)]
    calc spinL Δ (slitX A v) - spinL Δ bt
        ≤ 2 * π / 3 * (slitX A v - bt) := hL_le
      _ ≤ 2 * π / 3 * ((1 + A) * v ^ 2 / (π * Real.sinh (π * bt))) :=
          mul_le_mul_of_nonneg_left hx_sub (by positivity)
      _ = M * v ^ 2 := by dsimp [M]; field_simp [Real.pi_pos.ne', hS.ne']
  · -- Near `v = 1`: `v² ≥ 1/4`, dominated by `4 * (spinL Δ (slitX A v) + spinL Δ bt)`
    have hdom : IntegrableOn (fun v : ℝ => 4 * (spinL Δ (slitX A v) + spinL Δ bt)) (Ioo (1 / 2) 1) := by
      have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := fun v hv => ⟨by linarith [hv.1], hv.2⟩
      exact (((spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mono_set hsub).add (by simp)).const_mul 4
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_)
    have hv2 : (1 / 4 : ℝ) ≤ v ^ 2 := by nlinarith [hv.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (by linarith [hv.1] : 0 < v))]
    have hnum : |spinL Δ (slitX A v) - spinL Δ bt| ≤ spinL Δ (slitX A v) + spinL Δ bt := by
      have h1 := abs_sub (spinL Δ (slitX A v)) (spinL Δ bt)
      rwa [abs_of_nonneg spinL_nonneg, abs_of_nonneg spinL_nonneg] at h1
    have hsum_nn : 0 ≤ spinL Δ (slitX A v) + spinL Δ bt :=
      add_nonneg spinL_nonneg spinL_nonneg
    calc |spinL Δ (slitX A v) - spinL Δ bt| / v ^ 2
        ≤ (spinL Δ (slitX A v) + spinL Δ bt) / (1 / 4) :=
          div_le_div₀ hsum_nn hnum (by norm_num) hv2
      _ = 4 * (spinL Δ (slitX A v) + spinL Δ bt) := by ring

/-- Exact identity underlying `isl:eq-F21`:
`L_Δ(b_t) - ∫_0^1 (L_Δ(slitX A v) - L_Δ(b_t)) / v² dv = (π / 2) * szC1 b_t Δ`. -/
theorem integral_spinL_slitX_sub_div_sq_eq {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    spinL Δ bt - ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2 =
      π / 2 * szC1 bt Δ := by
  set A := aOfBt bt
  set S := Real.sinh (π * bt)
  have hA : 0 < A := aOfBt_pos hbt
  have hS : 0 < S := Real.sinh_pos_iff.mpr (by positivity)
  -- Change variables `v = slitVOfS bt s`, `s ∈ Ioi 0`
  have hchg : ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2 =
      ∫ s in Ioi (0 : ℝ),
        (spinL Δ (szX bt s) - spinL Δ bt) * (deriv (slitVOfS bt) s / slitVOfS bt s ^ 2) := by
    rw [← slitVOfS_image_Ioi hbt]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (hasDerivAt_slitVOfS hbt s).hasDerivWithinAt)
      (slitVOfS_strictMono hbt).injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hd_pos : 0 < deriv (slitVOfS bt) s := by
      rw [(hasDerivAt_slitVOfS hbt s).deriv]
      have hD : 0 < 1 + A * Real.cosh s ^ 2 := by positivity
      have hC : 0 < Real.cosh s := Real.cosh_pos s
      positivity
    rw [smul_eq_mul, ← (hasDerivAt_slitVOfS hbt s).deriv, abs_of_pos hd_pos, slitX_slitVOfS hbt hs]
    ring
  -- Exact antiderivative on `Ioi 0`:
  -- `F(s) = (L(szX bt s) - L(bt)) * (1 - 1 / v(s)) + (2/3)(s - π szX bt s) + (π/3)(szX bt s - √(szX bt s² + Δ))`
  let F : ℝ → ℝ := fun s =>
    (spinL Δ (szX bt s) - spinL Δ bt) * (1 - (slitVOfS bt s)⁻¹) +
    2 / 3 * (s - π * szX bt s) +
    π / 3 * (szX bt s - Real.sqrt (szX bt s ^ 2 + Δ))
  have hF_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt F
        ((spinL Δ (szX bt s) - spinL Δ bt) * (deriv (slitVOfS bt) s / slitVOfS bt s ^ 2) +
          1 / 3 * szPhi bt Δ s) s := by
    intro s hs
    have hx : 0 < szX bt s := szX_pos hbt s
    have hv : 0 < slitVOfS bt s := slitVOfS_pos hbt hs
    have hxd : HasDerivAt (szX bt) (slitVOfS bt s / π) s := hasDerivAt_szX s
    have hvd : HasDerivAt (slitVOfS bt) (deriv (slitVOfS bt) s) s :=
      (hasDerivAt_slitVOfS hbt s).deriv ▸ hasDerivAt_slitVOfS hbt s
    have hLd : HasDerivAt (fun t => spinL Δ (szX bt t) - spinL Δ bt)
        (π / 3 * (szX bt s / Real.sqrt (szX bt s ^ 2 + Δ) + 1) * (slitVOfS bt s / π)) s :=
      ((hasDerivAt_spinL_pos hx hΔ).comp s hxd).sub_const _
    have h1v : HasDerivAt (fun t => 1 - (slitVOfS bt t)⁻¹)
        (deriv (slitVOfS bt) s / slitVOfS bt s ^ 2) s := by
      have := (hvd.inv hv.ne').const_sub 1
      refine this.congr_deriv ?_; ring
    have ht1 := hLd.mul h1v
    have ht2 : HasDerivAt (fun t => 2 / 3 * (t - π * szX bt t))
        (2 / 3 * (1 - π * (slitVOfS bt s / π))) s :=
      ((hasDerivAt_id s).sub (hxd.const_mul π)).const_mul (2 / 3)
    have hpos : 0 < szX bt s ^ 2 + Δ := by positivity
    have hsqd : HasDerivAt (fun t => Real.sqrt (szX bt t ^ 2 + Δ))
        (szX bt s / Real.sqrt (szX bt s ^ 2 + Δ) * (slitVOfS bt s / π)) s := by
      have h1 := ((hxd.pow 2).add_const Δ).sqrt hpos.ne'
      refine h1.congr_deriv ?_
      have hsr : Real.sqrt (szX bt s ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      field_simp [hsr]
    have ht3 : HasDerivAt (fun t => π / 3 * (szX bt t - Real.sqrt (szX bt t ^ 2 + Δ)))
        (π / 3 * (slitVOfS bt s / π - szX bt s / Real.sqrt (szX bt s ^ 2 + Δ) * (slitVOfS bt s / π))) s :=
      (hxd.sub hsqd).const_mul (π / 3)
    refine ((ht1.add ht2).add ht3).congr_deriv ?_
    unfold szPhi
    field_simp [Real.pi_pos.ne', hv.ne']
    ring
  -- Limit of `F(s)` as `s ↓ 0`: `-spinL Δ bt`
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 (-spinL Δ bt)) := by
    have hx0 : szX bt 0 = bt := by
      unfold szX; rw [Real.cosh_zero, mul_one, Real.arsinh_sinh]; field_simp [Real.pi_pos.ne']
    have hx_cont : ContinuousAt (szX bt) 0 := (hasDerivAt_szX 0).continuousAt
    have ht2 : Tendsto (fun s => 2 / 3 * (s - π * szX bt s)) (𝓝[>] 0) (𝓝 (-(2 / 3 * (π * bt)))) := by
      have hc : ContinuousAt (fun s => 2 / 3 * (s - π * szX bt s)) 0 :=
        continuousAt_const.mul (continuousAt_id.sub (continuousAt_const.mul hx_cont))
      simpa [hx0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun s => π / 3 * (szX bt s - Real.sqrt (szX bt s ^ 2 + Δ))) (𝓝[>] 0)
        (𝓝 (π / 3 * (bt - Real.sqrt (bt ^ 2 + Δ)))) := by
      have hc : ContinuousAt (fun s => π / 3 * (szX bt s - Real.sqrt (szX bt s ^ 2 + Δ))) 0 :=
        continuousAt_const.mul (hx_cont.sub ((hx_cont.pow 2).add continuousAt_const).sqrt)
      simpa [hx0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    -- First term `(L(szX bt s) - L(bt)) * (1 - 1 / v(s)) → 0` because `L(szX s) - L(bt) = O(s²)` and `1/v(s) = O(1/s)`
    have ht1 : Tendsto (fun s => (spinL Δ (szX bt s) - spinL Δ bt) * (1 - (slitVOfS bt s)⁻¹))
        (𝓝[>] 0) (𝓝 0) := by
      have hL0 : HasDerivAt (fun s => spinL Δ (szX bt s)) 0 0 := by
        have h1 := (hasDerivAt_spinL_pos (by rw [hx0]; exact hbt) hΔ).comp 0 (hasDerivAt_szX 0)
        have hv0 : slitVOfS bt 0 = 0 := by unfold slitVOfS; simp
        simpa [Function.comp_def, hv0] using h1
      have hv0_d : HasDerivAt (slitVOfS bt) (S * (1 + A) / (1 + A) ^ ((3 : ℝ) / 2)) 0 := by
        simpa [Real.cosh_zero] using hasDerivAt_slitVOfS hbt 0
      have hv0_val : slitVOfS bt 0 = 0 := by unfold slitVOfS; simp
      have hratio1 : Tendsto (fun s => (spinL Δ (szX bt s) - spinL Δ bt) / s) (𝓝[>] 0) (𝓝 0) := by
        have h := hL0.tendsto_slope_zero_right
        simpa [hx0, div_eq_inv_mul] using h
      have hratio2 : Tendsto (fun s => slitVOfS bt s / s) (𝓝[>] 0)
          (𝓝 (S * (1 + A) / (1 + A) ^ ((3 : ℝ) / 2))) := by
        have h := hv0_d.tendsto_slope_zero_right
        simpa [hv0_val, div_eq_inv_mul] using h
      have hder_pos : 0 < S * (1 + A) / (1 + A) ^ ((3 : ℝ) / 2) := by positivity
      have hinv : Tendsto (fun s => s / slitVOfS bt s) (𝓝[>] 0)
          (𝓝 ((S * (1 + A) / (1 + A) ^ ((3 : ℝ) / 2))⁻¹)) := by
        simpa [inv_div] using hratio2.inv₀ hder_pos.ne'
      have hprod1 : Tendsto (fun s => (spinL Δ (szX bt s) - spinL Δ bt) * 1) (𝓝[>] 0) (𝓝 0) := by
        have := hL0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [hx0] using this.sub_const (spinL Δ bt)
      have hprod2 : Tendsto (fun s => ((spinL Δ (szX bt s) - spinL Δ bt) / s) * (s / slitVOfS bt s))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hratio1.mul hinv
      have hdiff_lim : Tendsto (fun s => (spinL Δ (szX bt s) - spinL Δ bt) * 1 -
          ((spinL Δ (szX bt s) - spinL Δ bt) / s) * (s / slitVOfS bt s)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hprod1.sub hprod2
      refine hdiff_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp [hs0]
    have hsum := (ht1.add ht2).add ht3
    convert hsum using 2
    rw [spinL_of_nonneg hbt.le]
    ring
  -- Limit of `F(s)` as `s → ∞`: `-(2/3) log(sinh(π bt))`
  have hF_top : Tendsto F atTop (𝓝 (-(2 / 3 * Real.log S))) := by
    have hterm2 : Tendsto (fun s => s - π * szX bt s) atTop (𝓝 (-Real.log S)) := by
      -- `s - arsinh(S cosh s) = -log(S * ((1 + e^{-2s})/2) + √(e^{-2s} + S² ((1 + e^{-2s})/2)²))`
      have he2 : Tendsto (fun s : ℝ => Real.exp (-2 * s)) atTop (𝓝 0) := by
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        refine h.congr fun s => ?_
        simp [neg_mul]
      have harg : Tendsto (fun s : ℝ =>
          S * ((1 + Real.exp (-2 * s)) / 2) +
            Real.sqrt (Real.exp (-2 * s) + (S * ((1 + Real.exp (-2 * s)) / 2)) ^ 2))
          atTop (𝓝 S) := by
        have h1 : Tendsto (fun s : ℝ => S * ((1 + Real.exp (-2 * s)) / 2)) atTop (𝓝 (S / 2)) := by
          have := ((tendsto_const_nhds (x := (1 : ℝ))).add he2).div_const 2 |>.const_mul S
          convert this using 2; ring
        have h2 : Tendsto (fun s : ℝ =>
            Real.sqrt (Real.exp (-2 * s) + (S * ((1 + Real.exp (-2 * s)) / 2)) ^ 2))
            atTop (𝓝 (S / 2)) := by
          have := (he2.add (h1.pow 2)).sqrt
          simpa [Real.sqrt_sq (by positivity : 0 ≤ S / 2)] using this
        convert h1.add h2 using 2; ring
      have hlog := (Real.continuousAt_log hS.ne').tendsto.comp harg |>.neg
      refine hlog.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      unfold szX
      rw [mul_div_cancel₀ _ Real.pi_ne_zero]
      unfold Real.arsinh
      have hexp_pos : 0 < Real.exp s := Real.exp_pos s
      have he2_eq : Real.exp (-2 * s) = (Real.exp s)⁻¹ ^ 2 := by
        rw [show -2 * s = -(2 * s) by ring, Real.exp_neg, show 2 * s = s + s by ring,
          Real.exp_add, mul_inv, sq]
      have hcosh_eq : Real.cosh s / Real.exp s = (1 + Real.exp (-2 * s)) / 2 := by
        rw [Real.cosh_eq, he2_eq]
        have hne : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
        rw [hne]
        field_simp [hexp_pos.ne']
      have hmul : Real.exp s * (S * ((1 + Real.exp (-2 * s)) / 2) +
          Real.sqrt (Real.exp (-2 * s) + (S * ((1 + Real.exp (-2 * s)) / 2)) ^ 2)) =
          S * Real.cosh s + Real.sqrt (1 + (S * Real.cosh s) ^ 2) := by
        rw [mul_add, ← hcosh_eq]
        have h1 : Real.exp s * (S * (Real.cosh s / Real.exp s)) = S * Real.cosh s := by
          field_simp [hexp_pos.ne']
        have h2 : Real.exp s * Real.sqrt (Real.exp (-2 * s) + (S * (Real.cosh s / Real.exp s)) ^ 2) =
            Real.sqrt (1 + (S * Real.cosh s) ^ 2) := by
          rw [← Real.sqrt_sq hexp_pos.le, ← Real.sqrt_mul (sq_nonneg _), he2_eq]
          congr 1
          rw [Real.sqrt_sq hexp_pos.le]
          field_simp [hexp_pos.ne']
        rw [h1, h2]
      have hpos_arg : 0 < S * ((1 + Real.exp (-2 * s)) / 2) +
          Real.sqrt (Real.exp (-2 * s) + (S * ((1 + Real.exp (-2 * s)) / 2)) ^ 2) := by positivity
      have hlog_eq := Real.log_mul hexp_pos.ne' hpos_arg.ne'
      rw [hmul, Real.log_exp] at hlog_eq
      change -(Real.log (S * ((1 + Real.exp (-2 * s)) / 2) +
        Real.sqrt (Real.exp (-2 * s) + (S * ((1 + Real.exp (-2 * s)) / 2)) ^ 2))) =
        s - Real.log (S * Real.cosh s + Real.sqrt (1 + (S * Real.cosh s) ^ 2))
      linarith
    have hx_top : Tendsto (szX bt) atTop atTop := by
      refine tendsto_atTop_mono (fun s => szX_ge hbt s) ?_
      exact (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const Real.pi_pos
    have hterm3 : Tendsto (fun s => szX bt s - Real.sqrt (szX bt s ^ 2 + Δ)) atTop (𝓝 0) := by
      have hz : Tendsto (fun y : ℝ => y - Real.sqrt (y ^ 2 + Δ)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y => -(Δ / y)) (h := fun _ => 0)
          (by simpa using ((tendsto_const_nhds (x := Δ)).div_atTop tendsto_id).neg) tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          have h1 : Real.sqrt (y ^ 2 + Δ) ≤ y + Δ / y := by
            rw [Real.sqrt_le_left (by positivity)]
            have : (y + Δ / y) ^ 2 = y ^ 2 + 2 * Δ + (Δ / y) ^ 2 := by field_simp; ring
            rw [this]; nlinarith [sq_nonneg (Δ / y)]
          linarith
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          have : y ≤ Real.sqrt (y ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
          linarith
      exact hz.comp hx_top
    -- First term `(L(szX bt s) - L(bt)) * (1 - 1 / v(s)) → 0`: `L(szX s) = O(s)` and `1/v(s) - 1 = O(e^{-2s})`
    have hterm1 : Tendsto (fun s => (spinL Δ (szX bt s) - spinL Δ bt) * (1 - (slitVOfS bt s)⁻¹))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        have h1 : Tendsto (fun s : ℝ => (4 * (s + |Real.log S| + 2 + π * Real.sqrt Δ)) *
            ((1 + A) / (A * (Real.exp (2 * s) / 16)))) atTop (𝓝 0) := by
          have he : Tendsto (fun s : ℝ => s * Real.exp (-2 * s)) atTop (𝓝 0) := by
            have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            have h2 := this.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
            simpa [pow_one, mul_assoc] using h2.const_mul (1 / 2 : ℝ)
          have he0 : Tendsto (fun s : ℝ => Real.exp (-2 * s)) atTop (𝓝 0) := by
            have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
            refine h.congr fun s => ?_
            simp [neg_mul]
          have hc : Tendsto (fun s : ℝ =>
              (4 * (16 * (1 + A) / A)) * (s * Real.exp (-2 * s)) +
              (4 * (|Real.log S| + 2 + π * Real.sqrt Δ) * (16 * (1 + A) / A)) * Real.exp (-2 * s))
              atTop (𝓝 0) := by
            simpa using (he.const_mul _).add (he0.const_mul _)
          refine hc.congr fun s => ?_
          rw [show -2 * s = -(2 * s) by ring, Real.exp_neg]
          field_simp [hA.ne', (Real.exp_pos (2 * s)).ne']
          ring
        exact h1)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      have hv0 : 0 < slitVOfS bt s := slitVOfS_pos hbt hs0
      have hv1 : slitVOfS bt s < 1 := slitVOfS_lt_one hbt hs0
      have hv_inv_sub : (slitVOfS bt s)⁻¹ - 1 ≤ (1 + A) / (A * (Real.exp (2 * s) / 16)) := by
        have hsq : (slitVOfS bt s)⁻¹ ^ 2 - 1 = (1 + A) / (A * Real.sinh s ^ 2) := by
          unfold slitVOfS
          rw [inv_div, div_pow, Real.sq_sqrt (by positivity), mul_pow,
            show Real.sinh (π * bt) ^ 2 = A from rfl, Real.cosh_sq]
          have hs_ne : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs0).ne'
          field_simp [hA.ne', hs_ne]; ring
        have hinv_ge : 1 < (slitVOfS bt s)⁻¹ := one_lt_inv₀ hv0 |>.mpr hv1
        have h1 : (slitVOfS bt s)⁻¹ - 1 ≤ (slitVOfS bt s)⁻¹ ^ 2 - 1 := by nlinarith
        have hsinh_ge : Real.exp (2 * s) / 16 ≤ Real.sinh s ^ 2 := by
          have he2 : 2 ≤ Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
          have hneg : Real.exp (-s) ≤ Real.exp s / 2 := by
            rw [le_div_iff₀ two_pos, ← mul_le_mul_iff_right₀ (Real.exp_pos s)]
            have hmul : Real.exp (-s) * Real.exp s = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have hsq' : Real.exp s * Real.exp s = Real.exp (2 * s) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith
          have hs_lb : Real.exp s / 4 ≤ Real.sinh s := by rw [Real.sinh_eq]; linarith
          have hsq' := pow_le_pow_left₀ (by positivity) hs_lb 2
          rwa [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * s = 2 * s by push_cast; ring,
            show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq'
        calc (slitVOfS bt s)⁻¹ - 1
            ≤ (1 + A) / (A * Real.sinh s ^ 2) := h1.trans_eq hsq
          _ ≤ (1 + A) / (A * (Real.exp (2 * s) / 16)) := by
              have : 0 < A * (Real.exp (2 * s) / 16) := by positivity
              gcongr
      have hx_le : szX bt s ≤ (s + |Real.log S| + 2) / π := by
        unfold szX
        refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
        have hcosh : Real.cosh s ≤ Real.exp s := by
          rw [Real.cosh_eq]
          have : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
          linarith
        have harg : S * Real.cosh s + Real.sqrt (1 + (S * Real.cosh s) ^ 2) ≤
            Real.exp (s + |Real.log S| + 2) := by
          have h1 : Real.sqrt (1 + (S * Real.cosh s) ^ 2) ≤ 1 + S * Real.cosh s := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [mul_nonneg hS.le (Real.cosh_pos s).le]
          have h2 : S ≤ Real.exp |Real.log S| := by
            calc S = Real.exp (Real.log S) := (Real.exp_log hS).symm
              _ ≤ Real.exp |Real.log S| := Real.exp_le_exp.mpr (le_abs_self _)
          have h3 : 1 ≤ Real.exp (s + |Real.log S|) := Real.one_le_exp (by positivity)
          have h4 : 3 ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ); linarith
          have h5 : Real.exp (s + |Real.log S| + 2) =
              Real.exp s * Real.exp |Real.log S| * Real.exp 2 := by
            rw [Real.exp_add, Real.exp_add]
          have h6 : S * Real.cosh s ≤ Real.exp s * Real.exp |Real.log S| := by
            nlinarith [Real.exp_pos s, Real.exp_pos |Real.log S|, Real.cosh_pos s]
          rw [h5]
          have h7 : 1 ≤ Real.exp s * Real.exp |Real.log S| := by
            rwa [← Real.exp_add]
          nlinarith
        calc Real.arsinh (S * Real.cosh s)
            = Real.log (S * Real.cosh s + Real.sqrt (1 + (S * Real.cosh s) ^ 2)) := rfl
          _ ≤ Real.log (Real.exp (s + |Real.log S| + 2)) :=
              Real.log_le_log (by positivity) harg
          _ = s + |Real.log S| + 2 := Real.log_exp _
      have hL_bound : |spinL Δ (szX bt s) - spinL Δ bt| ≤
          4 * (s + |Real.log S| + 2 + π * Real.sqrt Δ) := by
        have hge : bt ≤ szX bt s := by
          unfold szX
          have h1 : Real.sinh (π * bt) ≤ Real.sinh (π * bt) * Real.cosh s :=
            le_mul_of_one_le_right hS.le (Real.one_le_cosh s)
          have h2 : π * bt ≤ Real.arsinh (Real.sinh (π * bt) * Real.cosh s) := by
            calc π * bt = Real.arsinh (Real.sinh (π * bt)) := (Real.arsinh_sinh (π * bt)).symm
              _ ≤ Real.arsinh (Real.sinh (π * bt) * Real.cosh s) := Real.arsinh_le_arsinh.mpr h1
          exact (le_div_iff₀ Real.pi_pos).mpr (by linarith)
        have hnn : 0 ≤ spinL Δ (szX bt s) - spinL Δ bt := by
          rw [spinL_of_nonneg (szX_pos hbt s).le, spinL_of_nonneg hbt.le]
          have := Real.sqrt_le_sqrt (by nlinarith : bt ^ 2 + Δ ≤ szX bt s ^ 2 + Δ)
          have := Real.pi_pos; nlinarith
        rw [abs_of_nonneg hnn]
        have hsq : Real.sqrt (szX bt s ^ 2 + Δ) ≤ szX bt s + Real.sqrt Δ := by
          have hx_nn := (szX_pos hbt s).le
          have hsr_nn := Real.sqrt_nonneg Δ
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith [Real.sq_sqrt hΔ, mul_nonneg hx_nn hsr_nn]
        have hL_le : spinL Δ (szX bt s) ≤ π / 3 * (2 * szX bt s + Real.sqrt Δ) := by
          rw [spinL_of_nonneg (szX_pos hbt s).le]
          have := Real.pi_pos; nlinarith
        have h1 : π * szX bt s ≤ s + |Real.log S| + 2 := by
          have := mul_le_mul_of_nonneg_left hx_le Real.pi_pos.le
          rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
        have hLbt_nn : 0 ≤ spinL Δ bt := spinL_nonneg
        have hpi := Real.pi_pos
        nlinarith [Real.sqrt_nonneg Δ]
      rw [Real.norm_eq_abs, abs_mul, show |1 - (slitVOfS bt s)⁻¹| = (slitVOfS bt s)⁻¹ - 1 by
        rw [abs_of_nonpos (by have := one_lt_inv₀ hv0 |>.mpr hv1; linarith)]; ring]
      exact mul_le_mul hL_bound hv_inv_sub (by have := one_lt_inv₀ hv0 |>.mpr hv1; linarith)
        (by positivity)
    have hsum := (hterm1.add (hterm2.const_mul (2 / 3))).add (hterm3.const_mul (π / 3))
    convert hsum using 2; ring
  -- Apply FTC on `(0, ∞)`
  have h1_int : IntegrableOn
      (fun s : ℝ => (spinL Δ (szX bt s) - spinL Δ bt) * (deriv (slitVOfS bt) s / slitVOfS bt s ^ 2))
      (Ioi 0) := by
    have hbase := spinL_slitX_sub_div_sq_integrableOn hbt hΔ
    rw [← slitVOfS_image_Ioi hbt] at hbase
    have hchg_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (hasDerivAt_slitVOfS hbt s).hasDerivWithinAt)
      (slitVOfS_strictMono hbt).injOn
      (fun v : ℝ => (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2)).mp hbase
    refine hchg_int.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hd_pos : 0 < deriv (slitVOfS bt) s := by
      rw [(hasDerivAt_slitVOfS hbt s).deriv]
      have hD : 0 < 1 + A * Real.cosh s ^ 2 := by positivity
      have hC : 0 < Real.cosh s := Real.cosh_pos s
      positivity
    dsimp only
    rw [smul_eq_mul, ← (hasDerivAt_slitVOfS hbt s).deriv, abs_of_pos hd_pos, slitX_slitVOfS hbt hs]
    ring
  have h2_int : IntegrableOn (fun s : ℝ => 1 / 3 * szPhi bt Δ s) (Ioi 0) :=
    (szPhi_integrableOn hbt hΔ).const_mul (1 / 3)
  let F0 : ℝ → ℝ := fun s => if s = 0 then -spinL Δ bt else F s
  have hF0_cont : ContinuousWithinAt F0 (Ici 0) 0 := by
    show Tendsto F0 (𝓝[Ici (0 : ℝ)] 0) (𝓝 (F0 0))
    have hset : Ici (0 : ℝ) = Ioi (0 : ℝ) ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hsplit_nhds : 𝓝[Ici (0 : ℝ)] 0 = 𝓝[>] 0 ⊔ pure 0 := by
      rw [hset, nhdsWithin_union, nhdsWithin_singleton]
    have hF0_0 : F0 0 = -spinL Δ bt := by simp [F0]
    have h1 : Tendsto F0 (𝓝[>] 0) (𝓝 (-spinL Δ bt)) := by
      refine hF_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [F0, ne_of_gt hs]
    have h2 : Tendsto F0 (pure 0) (𝓝 (-spinL Δ bt)) := by
      rw [tendsto_pure_left]; intro U hU; exact mem_of_mem_nhds (by simpa [F0] using hU)
    rw [hsplit_nhds, hF0_0]
    exact h1.sup h2
  have hF0_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt F0
        ((spinL Δ (szX bt s) - spinL Δ bt) * (deriv (slitVOfS bt) s / slitVOfS bt s ^ 2) +
          1 / 3 * szPhi bt Δ s) s := by
    intro s hs
    refine (hF_deriv s hs).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp [F0, ne_of_gt ht]
  have hF0_top : Tendsto F0 atTop (𝓝 (-(2 / 3 * Real.log S))) := by
    refine hF_top.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp [F0, ne_of_gt hs]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF0_cont hF0_deriv (h1_int.add h2_int) hF0_top
  simp only [F0, ↓reduceIte] at hftc
  rw [integral_add h1_int h2_int, integral_const_mul, ← hchg] at hftc
  rw [szC1_eq]
  have hpi := Real.pi_pos.ne'
  have : π / 2 * (4 / (3 * π) * Real.log S + 2 / (3 * π) * ∫ s in Ioi (0 : ℝ), szPhi bt Δ s) =
      2 / 3 * Real.log S + 1 / 3 * ∫ s in Ioi (0 : ℝ), szPhi bt Δ s := by
    field_simp [hpi]; ring
  rw [this]
  linarith

/-- Tip limit in the `ζ`-plane deriving `szC1` (`isl:eq-F21`):
`((uOrigHolo bt Δ ξ).re + spinL Δ bt) / ξ → szC1 bt Δ` as `ξ → 0+`. -/
theorem uOrigHolo_tip_quotient_eq_szC1 {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    Tendsto (fun ξ : ℝ => ((uOrigHolo bt Δ (ξ : ℂ)).re + spinL Δ bt) / ξ)
      (𝓝[>] 0) (𝓝 (szC1 bt Δ)) := by
  set A := aOfBt bt
  -- For `ξ > 0`:
  -- `((uOrigHolo bt Δ ξ).re + spinL Δ bt) / ξ`
  --   `= (2 / π) * (arctan ξ / ξ) * spinL Δ bt - (2 / π) * ∫ v in Ioo 0 1, (L(x(v)) - L(bt)) / (ξ² + v²)`
  have hident : ∀ ξ : ℝ, 0 < ξ →
      ((uOrigHolo bt Δ (ξ : ℂ)).re + spinL Δ bt) / ξ =
        2 / π * (Real.arctan ξ / ξ) * spinL Δ bt -
          2 / π * ∫ v in Ioo (0 : ℝ) 1,
            (spinL Δ (slitX A v) - spinL Δ bt) / (ξ ^ 2 + v ^ 2) := by
    intro ξ hξ
    rw [uOrigHolo_re_eq_folded hΔ (by simpa using hξ)]
    have hker : ∀ v, foldedSlitKernel (ξ : ℂ) v = 2 / π * (ξ / (ξ ^ 2 + v ^ 2)) := fun v => by
      rw [foldedSlitKernel_eq_re (by simpa using hξ) v]
      have heq : (ξ : ℂ) / ((ξ : ℂ) ^ 2 + (v : ℂ) ^ 2) = ((ξ / (ξ ^ 2 + v ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [heq, Complex.ofReal_re]
    have hmass : ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel (ξ : ℂ) v =
        1 - 2 / π * Real.arctan ξ := by
      have h1 : ∫ v in Ioo (0 : ℝ) 1, foldedSlitKernel (ξ : ℂ) v =
          2 / π * ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ => hker v
      rw [h1]
      have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.arctan (t / ξ)) (ξ / (ξ ^ 2 + v ^ 2)) v := by
        intro v _
        have h1' : HasDerivAt (fun t : ℝ => t / ξ) (1 / ξ) v := (hasDerivAt_id v).div_const ξ
        refine (Real.hasDerivAt_arctan (v / ξ) |>.comp v h1').congr_deriv ?_
        have hden : ξ ^ 2 + v ^ 2 ≠ 0 := by positivity
        field_simp [hξ.ne', hden]
      have hint_at : IntervalIntegrable (fun v : ℝ => ξ / (ξ ^ 2 + v ^ 2)) volume 0 1 :=
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          (fun v => (by nlinarith [sq_pos_of_pos hξ, sq_nonneg v] : ξ ^ 2 + v ^ 2 ≠ 0))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_at, zero_div, Real.arctan_zero,
        sub_zero, one_div, Real.arctan_inv_of_pos hξ]
      field_simp [Real.pi_pos.ne']
    have hint1 : IntegrableOn (fun v => spinL Δ (slitX A v) * foldedSlitKernel (ξ : ℂ) v) (Ioo 0 1) := by
      refine ((spinL_slitX_integrableOn (aOfBt_nonneg bt) hΔ).mul_const (2 / (π * ξ))).mono'
        ((measurable_spinL_slitX A Δ).aestronglyMeasurable.mul
          (continuous_foldedSlitKernel (by simpa using hξ)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v _ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg spinL_nonneg (foldedSlitKernel_nonneg (by simpa using hξ.le) v))]
      exact mul_le_mul_of_nonneg_left (foldedSlitKernel_le (by simpa using hξ) v) spinL_nonneg
    have hint2 : IntegrableOn (fun v => spinL Δ bt * foldedSlitKernel (ξ : ℂ) v) (Ioo 0 1) :=
      (((continuous_foldedSlitKernel (ζ := (ξ : ℂ)) (by simpa using hξ)).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self).const_mul _
    have hsub : -(∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v) * foldedSlitKernel (ξ : ℂ) v) +
        spinL Δ bt =
        2 / π * Real.arctan ξ * spinL Δ bt -
          ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX A v) - spinL Δ bt) * foldedSlitKernel (ξ : ℂ) v := by
      have h2 : ∫ v in Ioo (0 : ℝ) 1, spinL Δ bt * foldedSlitKernel (ξ : ℂ) v =
          spinL Δ bt * (1 - 2 / π * Real.arctan ξ) := by
        rw [integral_const_mul, hmass]
      have h3 : ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX A v) - spinL Δ bt) * foldedSlitKernel (ξ : ℂ) v =
          (∫ v in Ioo (0 : ℝ) 1, spinL Δ (slitX A v) * foldedSlitKernel (ξ : ℂ) v) -
          ∫ v in Ioo (0 : ℝ) 1, spinL Δ bt * foldedSlitKernel (ξ : ℂ) v := by
        rw [← integral_sub hint1 hint2]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ => by ring
      linarith
    rw [hsub]
    have h4 : (∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX A v) - spinL Δ bt) * foldedSlitKernel (ξ : ℂ) v) / ξ =
        2 / π * ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX A v) - spinL Δ bt) / (ξ ^ 2 + v ^ 2) := by
      rw [← integral_div, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
      rw [hker v]
      field_simp [hξ.ne', Real.pi_pos.ne']
    rw [sub_div, h4]
    ring
  have h1 : Tendsto (fun ξ : ℝ => 2 / π * (Real.arctan ξ / ξ) * spinL Δ bt)
      (𝓝[>] 0) (𝓝 (2 / π * spinL Δ bt)) := by
    have hat : Tendsto (fun ξ : ℝ => Real.arctan ξ / ξ) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
      simpa [Real.arctan_zero, div_eq_inv_mul] using this
    simpa using (hat.const_mul (2 / π)).mul_const (spinL Δ bt)
  have h2 : Tendsto (fun ξ : ℝ => ∫ v in Ioo (0 : ℝ) 1,
      (spinL Δ (slitX A v) - spinL Δ bt) / (ξ ^ 2 + v ^ 2))
      (𝓝[>] 0) (𝓝 (∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v : ℝ => (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2)
      (Eventually.of_forall fun ξ =>
        (((measurable_spinL_slitX A Δ).sub measurable_const).div
          (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ =>
        (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_))
      (spinL_slitX_sub_div_sq_integrableOn hbt hΔ)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_))
    · have hx_ge : bt ≤ slitX A v := by
        rw [← slitX_zero_eq hbt.le]
        unfold slitX
        refine div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.mpr (Real.sqrt_le_sqrt ?_)) Real.pi_pos.le
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero, div_one]
        rw [le_div_iff₀ (by nlinarith [hv.1, hv.2] : 0 < 1 - v ^ 2)]
        have := aOfBt_nonneg bt
        nlinarith [hv.1, hv.2]
      have hL_nn : 0 ≤ spinL Δ (slitX A v) - spinL Δ bt := by
        rw [spinL_of_nonneg (hbt.le.trans hx_ge), spinL_of_nonneg hbt.le]
        have := Real.sqrt_le_sqrt (by nlinarith : bt ^ 2 + Δ ≤ slitX A v ^ 2 + Δ)
        have := Real.pi_pos; nlinarith
      rw [Real.norm_of_nonneg (div_nonneg hL_nn (by positivity))]
      exact div_le_div_of_nonneg_left hL_nn (sq_pos_of_pos hv.1) (by nlinarith)
    · have hc : ContinuousAt (fun ξ : ℝ => (spinL Δ (slitX A v) - spinL Δ bt) / (ξ ^ 2 + v ^ 2)) 0 :=
        continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const)
          (by have := sq_pos_of_pos hv.1; linarith)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb := h1.sub (h2.const_mul (2 / π))
  have hval : 2 / π * spinL Δ bt - 2 / π * ∫ v in Ioo (0 : ℝ) 1,
      (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2 = szC1 bt Δ := by
    have heq := integral_spinL_slitX_sub_div_sq_eq hbt hΔ
    have hpi := Real.pi_pos.ne'
    calc 2 / π * spinL Δ bt - 2 / π * ∫ v in Ioo (0 : ℝ) 1,
            (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2
        = 2 / π * (spinL Δ bt - ∫ v in Ioo (0 : ℝ) 1,
            (spinL Δ (slitX A v) - spinL Δ bt) / v ^ 2) := by ring
      _ = 2 / π * (π / 2 * szC1 bt Δ) := by rw [heq]
      _ = szC1 bt Δ := by field_simp [hpi]
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (hident ξ hξ).symm

/-- **`isl:eq-F21` (tip limit in the `b`-plane):**
as `x ↑ b_t`, `(U_orig^{(b_t)}(x) + L_Δ(x)) / ζ_{b_t}(x) → szC1 b_t Δ`. -/
theorem uOrig_tip_limit_eq_szC1 {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    Tendsto (fun x : ℝ => (uOrig bt Δ (x : ℂ) + spinL Δ x) / (zetaB (aOfBt bt) (x : ℂ)).re)
      (𝓝[<] bt) (𝓝 (szC1 bt Δ)) := by
  set A := aOfBt bt
  let ξf : ℝ → ℝ := fun x => Real.sqrt (A - Real.sinh (π * x) ^ 2) / Real.cosh (π * x)
  have hξ_tendsto : Tendsto ξf (𝓝[<] bt) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous ξf := by
        dsimp [ξf]
        refine Continuous.div ?_ (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
          (fun x => (Real.cosh_pos _).ne')
        exact Continuous.sqrt (continuous_const.sub ((Real.continuous_sinh.comp (by fun_prop)).pow 2))
      have h0 : ξf bt = 0 := by dsimp [ξf, A]; unfold aOfBt; simp
      rw [← h0]
      exact hc.tendsto bt |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hbt] with x hx
      have hlt : Real.sinh (π * x) ^ 2 < A :=
        sinh_sq_lt_of_abs_lt hbt (by rw [abs_of_pos hx.1]; exact hx.2)
      exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) (Real.cosh_pos _)
  have hmain := (uOrigHolo_tip_quotient_eq_szC1 hbt hΔ).comp hξ_tendsto
  -- `(spinL Δ x - spinL Δ bt) / ξf x → 0` as `x ↑ bt` since `L_Δ(bt) - L_Δ(x) = O(bt - x)` and `ξf x ≳ √(bt - x)`
  have hdiff : Tendsto (fun x : ℝ => (spinL Δ x - spinL Δ bt) / ξf x) (𝓝[<] bt) (𝓝 0) := by
    set c0 : ℝ := Real.sqrt (π * Real.sinh (π * bt)) / Real.cosh (π * bt) with hc0_def
    have hS_pos : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
    have hC_pos : 0 < Real.cosh (π * bt) := Real.cosh_pos _
    have hc0_pos : 0 < c0 := div_pos (Real.sqrt_pos.mpr (by positivity)) hC_pos
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun x : ℝ => (2 * π / 3 / c0) * Real.sqrt (bt - x)) (𝓝[<] bt) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ => (2 * π / 3 / c0) * Real.sqrt (bt - x)) := by fun_prop
        simpa using hc.tendsto bt |>.mono_left nhdsWithin_le_nhds
      exact h0)
    filter_upwards [Ioo_mem_nhdsLT hbt] with x hx
    have hx0 : 0 < x := hx.1
    have hxbt : x < bt := hx.2
    have hS_le : Real.sinh (π * x) < Real.sinh (π * bt) :=
      Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hxbt Real.pi_pos)
    have hS_x_pos : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
    have hC_le : Real.cosh (π * x) ≤ Real.cosh (π * bt) := by
      rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hxbt.le Real.pi_pos.le
    -- `sinh(π bt) - sinh(π x) ≥ π (bt - x)` since `sinh' = cosh ≥ 1`
    have hsinh_lb : π * (bt - x) ≤ Real.sinh (π * bt) - Real.sinh (π * x) := by
      have hm : Monotone (fun t : ℝ => Real.sinh t - t) := by
        refine monotone_of_deriv_nonneg (fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t) |>.differentiableAt) ?_
        intro t
        have hd : HasDerivAt (fun x : ℝ => Real.sinh x - x) (Real.cosh t - 1) t :=
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hd.deriv]
        linarith [Real.one_le_cosh t]
      have := hm (mul_le_mul_of_nonneg_left hxbt.le Real.pi_pos.le)
      linarith
    have hA_diff : π * Real.sinh (π * bt) * (bt - x) ≤ A - Real.sinh (π * x) ^ 2 := by
      have h1 : A - Real.sinh (π * x) ^ 2 =
          (Real.sinh (π * bt) - Real.sinh (π * x)) * (Real.sinh (π * bt) + Real.sinh (π * x)) := by
        unfold A aOfBt; ring
      rw [h1]
      nlinarith
    have hξ_lb : c0 * Real.sqrt (bt - x) ≤ ξf x := by
      dsimp only [ξf, c0]
      rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
      have h1 : Real.sqrt (π * Real.sinh (π * bt) * (bt - x)) ≤ Real.sqrt (A - Real.sinh (π * x) ^ 2) :=
        Real.sqrt_le_sqrt hA_diff
      exact div_le_div₀ (Real.sqrt_nonneg _) h1 (Real.cosh_pos _) hC_le
    have hL_ub : |spinL Δ x - spinL Δ bt| ≤ 2 * π / 3 * (bt - x) := by
      rw [spinL_of_nonneg hx0.le, spinL_of_nonneg hbt.le]
      have hsq_le : Real.sqrt (x ^ 2 + Δ) ≤ Real.sqrt (bt ^ 2 + Δ) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rw [abs_of_nonpos (by have := Real.pi_pos; nlinarith)]
      have hsq_diff : Real.sqrt (bt ^ 2 + Δ) - Real.sqrt (x ^ 2 + Δ) ≤ bt - x := by
        have hnum : (Real.sqrt (bt ^ 2 + Δ) - Real.sqrt (x ^ 2 + Δ)) *
            (Real.sqrt (bt ^ 2 + Δ) + Real.sqrt (x ^ 2 + Δ)) = (bt - x) * (bt + x) := by
          have h1 := Real.sq_sqrt (by positivity : 0 ≤ bt ^ 2 + Δ)
          have h2 := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + Δ)
          nlinarith
        have hsum : bt + x ≤ Real.sqrt (bt ^ 2 + Δ) + Real.sqrt (x ^ 2 + Δ) := by
          have h1 : bt ≤ Real.sqrt (bt ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
          have h2 : x ≤ Real.sqrt (x ^ 2 + Δ) := Real.le_sqrt_of_sq_le (by linarith)
          linarith
        nlinarith [sub_nonneg.mpr hxbt.le]
      have := Real.pi_pos
      nlinarith
    have hξ_pos : 0 < ξf x := lt_of_lt_of_le (mul_pos hc0_pos (Real.sqrt_pos.mpr (sub_pos.mpr hxbt))) hξ_lb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hξ_pos]
    calc |spinL Δ x - spinL Δ bt| / ξf x
        ≤ (2 * π / 3 * (bt - x)) / (c0 * Real.sqrt (bt - x)) := by
          exact div_le_div₀ (by positivity) hL_ub
            (mul_pos hc0_pos (Real.sqrt_pos.mpr (sub_pos.mpr hxbt))) hξ_lb
      _ = 2 * π / 3 / c0 * Real.sqrt (bt - x) := by
          have hsr : Real.sqrt (bt - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hxbt)).ne'
          have hsq : Real.sqrt (bt - x) ^ 2 = bt - x := Real.sq_sqrt (sub_nonneg.mpr hxbt.le)
          field_simp [hc0_pos.ne', hsr]
          linarith
  have hsum := hmain.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hbt] with x hx
  have hlt : Real.sinh (π * x) ^ 2 ≤ A :=
    (sinh_sq_lt_of_abs_lt hbt (by rw [abs_of_pos hx.1]; exact hx.2)).le
  have hζ_eq : zetaB A (x : ℂ) = ((ξf x : ℝ) : ℂ) := zetaB_real hlt
  have hζ_re : (zetaB A (x : ℂ)).re = ξf x := by rw [hζ_eq, Complex.ofReal_re]
  have hu_eq : uOrig bt Δ (x : ℂ) = (uOrigHolo bt Δ (ξf x : ℂ)).re := by
    unfold uOrig uOrigB; rw [hζ_eq]
  rw [hu_eq, hζ_re]
  simp only [Function.comp_def]
  ring

/-! ### Section 6: Global linear growth of `uOrig` and `uOrigZero` via `uhp_log_outerB0_poisson` -/

lemma norm_sinh_le_exp_abs (b : ℂ) : ‖Complex.sinh (π * b)‖ ≤ Real.exp (π * |b.re|) := by
  have h1 : Complex.sinh (π * b) = (Complex.exp (π * b) - Complex.exp (-(π * b))) / 2 := by
    rw [Complex.sinh]
  rw [h1, norm_div, Complex.norm_ofNat]
  have he1 : ‖Complex.exp (π * b)‖ = Real.exp (π * b.re) := by
    rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (-(π * b))‖ = Real.exp (-(π * b.re)) := by
    rw [Complex.norm_exp]; simp
  have hle1 : Real.exp (π * b.re) ≤ Real.exp (π * |b.re|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
  have hle2 : Real.exp (-(π * b.re)) ≤ Real.exp (π * |b.re|) :=
    Real.exp_le_exp.mpr (by
      have := neg_le_abs b.re
      have := Real.pi_pos
      nlinarith)
  have htri : ‖Complex.exp (π * b) - Complex.exp (-(π * b))‖ ≤
      ‖Complex.exp (π * b)‖ + ‖Complex.exp (-(π * b))‖ := norm_sub_le _ _
  linarith

lemma norm_cosh_le_exp_abs (b : ℂ) : ‖Complex.cosh (π * b)‖ ≤ Real.exp (π * |b.re|) := by
  have h1 : Complex.cosh (π * b) = (Complex.exp (π * b) + Complex.exp (-(π * b))) / 2 := by
    rw [Complex.cosh]
  rw [h1, norm_div, Complex.norm_ofNat]
  have he1 : ‖Complex.exp (π * b)‖ = Real.exp (π * b.re) := by
    rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (-(π * b))‖ = Real.exp (-(π * b.re)) := by
    rw [Complex.norm_exp]; simp
  have hle1 : Real.exp (π * b.re) ≤ Real.exp (π * |b.re|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
  have hle2 : Real.exp (-(π * b.re)) ≤ Real.exp (π * |b.re|) :=
    Real.exp_le_exp.mpr (by
      have := neg_le_abs b.re
      have := Real.pi_pos
      nlinarith)
  have htri : ‖Complex.exp (π * b) + Complex.exp (-(π * b))‖ ≤
      ‖Complex.exp (π * b)‖ + ‖Complex.exp (-(π * b))‖ := norm_add_le _ _
  linarith

/-- Lower bound on `Re (uOrigHolo bt Δ ζ)` in terms of `-log ‖outerB0 ζ‖` on `{Re ζ > 0}`. -/
theorem uOrigHolo_re_ge_neg_log_outerB0 {bt Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, 0 < ζ.re →
      -(C * (1 - Real.log ‖outerB0 ζ‖)) ≤ (uOrigHolo bt Δ ζ).re := by
  set A := aOfBt bt
  have hA : 0 ≤ A := aOfBt_nonneg bt
  set c1 : ℝ := Real.log (2 * Real.sqrt (1 + A)) with hc1_def
  have hc1_nn : 0 ≤ c1 := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + A) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    linarith)
  set C : ℝ := max 1 (π / 3 * (2 * c1 / π + Real.sqrt Δ) + 1 / 3) with hC_def
  refine ⟨C, by positivity, fun ζ hζ => ?_⟩
  rw [uOrigHolo_re_eq_full_poisson hΔ hζ]
  -- Apply `uhp_log_outerB0_poisson` at `z₀ = I * ζ`
  set z₀ : ℂ := Complex.I * ζ with hz₀_def
  have hz₀_im : 0 < z₀.im := by simp [z₀, hζ]
  have hz₀_re : z₀.re = -ζ.im := by simp [z₀]
  have hz₀_im_eq : z₀.im = ζ.re := by simp [z₀]
  have hrot : -Complex.I * z₀ = ζ := by
    rw [hz₀_def, ← mul_assoc]; simp
  obtain ⟨hB0_int, hB0_eq⟩ := uhp_log_outerB0_poisson hz₀_im
  rw [hrot] at hB0_eq
  rw [hz₀_re, hz₀_im_eq] at hB0_eq hB0_int
  have hpk_int : Integrable (fun t : ℝ => poissonKernel (-ζ.im) ζ.re t) :=
    integrable_poissonKernel (-ζ.im) hζ
  have hpk_one : ∫ t : ℝ, poissonKernel (-ζ.im) ζ.re t = 1 :=
    integral_poissonKernel (-ζ.im) hζ
  -- Pointwise bound: `indicator (Ioo (-1) 1) (spinL Δ ∘ slitX A) t ≤ C * (1 - log ‖outerB0 (-I * t)‖)`
  have hpt : ∀ᵐ t : ℝ ∂volume,
      (Set.indicator (Ioo (-1 : ℝ) 1) (fun u => spinL Δ (slitX A u)) t) *
        poissonKernel (-ζ.im) ζ.re t ≤
      C * (1 - Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖) * poissonKernel (-ζ.im) ζ.re t := by
    have hbad : volume ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with t ht
    refine mul_le_mul_of_nonneg_right ?_ (poissonKernel_nonneg hζ.le t)
    have hB0_le1 : ‖outerB0 (-Complex.I * (t : ℂ))‖ ≤ 1 :=
      norm_outerB0_le_one (by simp)
    have hB0_pos : 0 < ‖outerB0 (-Complex.I * (t : ℂ))‖ := by
      rw [norm_pos_iff]
      unfold outerB0
      have hnum : (-Complex.I * (t : ℂ)) ^ 2 + 1 = ((1 - t ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hden : (-Complex.I * (t : ℂ) + 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (add_one_ne_zero_of_re_nonneg (by simp))
      refine div_ne_zero ?_ hden
      rw [hnum]
      have ht1 : t ≠ 1 := fun h => ht (by simp [h])
      have htm1 : t ≠ -1 := fun h => ht (by simp [h])
      have hne : (1 : ℝ) - t ^ 2 ≠ 0 := by
        intro h; have : (1 - t) * (1 + t) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact ht1 (by linarith)
        · exact htm1 (by linarith)
      exact_mod_cast hne
    have hlog_neg : 0 ≤ -Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ := by
      linarith [Real.log_nonpos hB0_pos.le hB0_le1]
    by_cases hmem : t ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem]
      have habs : |t| < 1 := abs_lt.mpr hmem
      have hx_eq : slitX A t = slitX A |t| := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, slitX_neg_v]
      have hx_le := slitX_le_log_of_nonneg hA (abs_nonneg t) habs
      rw [← hx_eq] at hx_le
      have hsq : Real.sqrt (slitX A t ^ 2 + Δ) ≤ slitX A t + Real.sqrt Δ := by
        have hx_nn : 0 ≤ slitX A t := slitX_nonneg_of_mem
        have hsr_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [Real.sq_sqrt hΔ, mul_nonneg hx_nn hsr_nn]
      have hL_le : spinL Δ (slitX A t) ≤
          π / 3 * (2 * c1 / π + Real.sqrt Δ) + 1 / 3 * (-Real.log (1 - |t|)) := by
        rw [spinL_of_nonneg slitX_nonneg_of_mem]
        have h1 : 2 * slitX A t ≤ 2 * c1 / π - Real.log (1 - |t|) / π := by
          have := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 2)
          calc 2 * slitX A t ≤ 2 * (c1 / π + -Real.log (1 - |t|) / (2 * π)) := this
            _ = 2 * c1 / π - Real.log (1 - |t|) / π := by field_simp [Real.pi_pos.ne']; ring
        have hpi := Real.pi_pos
        calc π / 3 * (Real.sqrt (slitX A t ^ 2 + Δ) + slitX A t)
            ≤ π / 3 * (2 * slitX A t + Real.sqrt Δ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ π / 3 * (2 * c1 / π - Real.log (1 - |t|) / π + Real.sqrt Δ) := by gcongr
          _ = π / 3 * (2 * c1 / π + Real.sqrt Δ) + 1 / 3 * (-Real.log (1 - |t|)) := by
              field_simp [hpi.ne']; ring
      have hB0_val : ‖outerB0 (-Complex.I * (t : ℂ))‖ = (1 - t ^ 2) / (1 + t ^ 2) := by
        unfold outerB0
        have hnum : (-Complex.I * (t : ℂ)) ^ 2 + 1 = ((1 - t ^ 2 : ℝ) : ℂ) := by
          push_cast; ring_nf; simp [Complex.I_sq]; ring
        have hden : ‖(-Complex.I * (t : ℂ) + 1) ^ 2‖ = 1 + t ^ 2 := by
          rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; ring
        have ht2 : t ^ 2 < 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t, habs]
        rw [norm_div, hnum, hden, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hlog_cmp : -Real.log (1 - |t|) ≤ 1 - Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ := by
        have h1t : 0 < 1 - |t| := by linarith
        have h2 : ‖outerB0 (-Complex.I * (t : ℂ))‖ ≤ 2 * (1 - |t|) := by
          rw [hB0_val, div_le_iff₀ (by positivity)]
          have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          rw [hsq]
          nlinarith [sq_nonneg |t|, abs_nonneg t]
        have hlog2 : Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ ≤ Real.log 2 + Real.log (1 - |t|) := by
          rw [← Real.log_mul two_ne_zero h1t.ne']
          exact Real.log_le_log hB0_pos h2
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith
      have hC_ge : π / 3 * (2 * c1 / π + Real.sqrt Δ) + 1 / 3 ≤ C := le_max_right _ _
      have hC_ge1 : 1 / 3 ≤ C := by
        have : 1 ≤ C := le_max_left _ _; linarith
      nlinarith
    · rw [Set.indicator_of_notMem hmem]
      have : 0 ≤ C := by positivity
      nlinarith
  have hg_int : Integrable (fun t : ℝ =>
      (Set.indicator (Ioo (-1 : ℝ) 1) (fun u => spinL Δ (slitX A u)) t) *
        poissonKernel (-ζ.im) ζ.re t) := by
    have h1 : IntegrableOn (fun u => spinL Δ (slitX A u)) (Ioo (-1 : ℝ) 1) := by
      have hsplit : Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 0 ∪ Ico (0 : ℝ) 1 := by
        ext t; simp only [mem_Ioo, mem_union, mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; rcases lt_or_ge t 0 with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hsplit]
      have hpos := spinL_slitX_integrableOn hA hΔ
      have hneg : IntegrableOn (fun u => spinL Δ (slitX A u)) (Ioo (-1) 0) := by
        rw [← integrable_indicator_iff measurableSet_Ioo]
        have h2 : Integrable (fun v => (Ioo (0 : ℝ) 1).indicator (fun u => spinL Δ (slitX A u)) v) :=
          (integrable_indicator_iff measurableSet_Ioo).mpr hpos
        refine h2.comp_neg.congr (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Ioo (-1 : ℝ) 0
        · have hnt : -t ∈ Ioo (0 : ℝ) 1 := by simp only [mem_Ioo] at ht ⊢; constructor <;> linarith
          simp [ht, hnt, slitX_neg_v]
        · have hnt : -t ∉ Ioo (0 : ℝ) 1 := by
            intro h; apply ht; simp only [mem_Ioo] at h ⊢; constructor <;> linarith
          simp [ht, hnt]
      exact hneg.union ((integrableOn_Ico_iff_integrableOn_Ioo).mpr hpos)
    have h1' : Integrable (Set.indicator (Ioo (-1 : ℝ) 1) (fun u => spinL Δ (slitX A u))) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr h1
    refine (h1'.norm.mul_const (1 / (π * ζ.re))).mono'
      (h1'.aestronglyMeasurable.mul (continuous_poissonKernel (-ζ.im) hζ).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hζ.le t)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold poissonKernel
    have hden : ζ.re ^ 2 ≤ (t - -ζ.im) ^ 2 + ζ.re ^ 2 := by nlinarith [sq_nonneg (t - -ζ.im)]
    calc ζ.re / (π * ((t - -ζ.im) ^ 2 + ζ.re ^ 2))
        ≤ ζ.re / (π * ζ.re ^ 2) := by gcongr
      _ = 1 / (π * ζ.re) := by field_simp [hζ.ne', Real.pi_pos.ne']
  have hrhs_int : Integrable (fun t : ℝ =>
      C * (1 - Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖) * poissonKernel (-ζ.im) ζ.re t) := by
    have h1 := (hpk_int.sub hB0_int).const_mul C
    refine h1.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  have hmono := integral_mono_ae hg_int hrhs_int hpt
  have hrhs_eval : ∫ t : ℝ, C * (1 - Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖) *
      poissonKernel (-ζ.im) ζ.re t = C * (1 - Real.log ‖outerB0 ζ‖) := by
    have heq : (fun t : ℝ => C * (1 - Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖) *
        poissonKernel (-ζ.im) ζ.re t) =
        fun t => C * (poissonKernel (-ζ.im) ζ.re t -
          Real.log ‖outerB0 (-Complex.I * (t : ℂ))‖ * poissonKernel (-ζ.im) ζ.re t) := by
      ext t; ring
    rw [heq, integral_const_mul, integral_sub hpk_int hB0_int, hpk_one, ← hB0_eq]
  linarith

/-- Global linear growth bound for `uOrig bt Δ` on `slitStrip bt`:
`∃ C > 0, ∀ b ∈ slitStrip bt, -(C * (1 + |b.re|)) ≤ uOrig bt Δ b ∧ uOrig bt Δ b ≤ 0`. -/
theorem uOrig_linear_growth {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ slitStrip bt,
      -(C * (1 + |b.re|)) ≤ uOrig bt Δ b ∧ uOrig bt Δ b ≤ 0 := by
  obtain ⟨C0, hC0, hbound⟩ := uOrigHolo_re_ge_neg_log_outerB0 (bt := bt) hΔ
  set A := aOfBt bt
  have hA : 0 < A := aOfBt_pos hbt
  set c_fac : ℝ := (1 + A) / (Real.sqrt A + 2) ^ 2 with hcf_def
  have hcf_pos : 0 < c_fac := by positivity
  set C : ℝ := C0 * (1 + |Real.log c_fac| + 2 * π) with hC_def
  refine ⟨C, by positivity, fun b hb => ?_⟩
  have hζ_re : 0 < (zetaB A b).re := zetaB_re_pos hbt hb
  refine ⟨?_, uOrigHolo_re_nonpos hΔ hζ_re⟩
  have h1 := hbound (zetaB A b) hζ_re
  -- Lower bound `‖outerB0 (zetaB A b)‖ ≥ c_fac * exp(-2 π |b.re|)`
  have hB0_lb : c_fac * Real.exp (-2 * π * |b.re|) ≤ ‖outerB0 (zetaB A b)‖ := by
    have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero hb.1
    have hden_ne : zetaB A b + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg hζ_re.le
    unfold outerB0
    rw [zetaB_sq_add_one hb, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + A), div_div]
    have hprod_le : ‖Complex.cosh (π * b)‖ * ‖zetaB A b + 1‖ ≤
        (Real.sqrt A + 2) * Real.exp (π * |b.re|) := by
      have hmul : Complex.cosh (π * b) * (zetaB A b + 1) =
          csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2) + Complex.cosh (π * b) := by
        unfold zetaB
        field_simp [hc_ne]
      rw [← norm_mul, hmul]
      have hsq_norm : ‖csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2)‖ =
          Real.sqrt ‖(A : ℂ) - Complex.sinh (π * b) ^ 2‖ := by
        have hsq : ‖csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2)‖ ^ 2 =
            ‖(A : ℂ) - Complex.sinh (π * b) ^ 2‖ := by
          rw [← norm_pow, csqrt_sq]
        have := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _)] at this
      have htri1 : ‖(A : ℂ) - Complex.sinh (π * b) ^ 2‖ ≤ (Real.sqrt A + Real.exp (π * |b.re|)) ^ 2 := by
        have h2 : ‖(A : ℂ) - Complex.sinh (π * b) ^ 2‖ ≤ A + ‖Complex.sinh (π * b)‖ ^ 2 := by
          calc ‖(A : ℂ) - Complex.sinh (π * b) ^ 2‖
              ≤ ‖(A : ℂ)‖ + ‖Complex.sinh (π * b) ^ 2‖ := norm_sub_le _ _
            _ = A + ‖Complex.sinh (π * b)‖ ^ 2 := by
                rw [Complex.norm_real, Real.norm_of_nonneg hA.le, norm_pow]
        have h3 : ‖Complex.sinh (π * b)‖ ^ 2 ≤ Real.exp (π * |b.re|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sinh_le_exp_abs b) 2
        have h4 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
        nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.exp_pos (π * |b.re|)).le]
      have hcs_le : ‖csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2)‖ ≤
          Real.sqrt A + Real.exp (π * |b.re|) := by
        rw [hsq_norm]
        have := Real.sqrt_le_sqrt htri1
        rwa [Real.sqrt_sq (by positivity)] at this
      have he_ge1 : 1 ≤ Real.exp (π * |b.re|) := Real.one_le_exp (by positivity)
      calc ‖csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2) + Complex.cosh (π * b)‖
          ≤ ‖csqrt ((A : ℂ) - Complex.sinh (π * b) ^ 2)‖ + ‖Complex.cosh (π * b)‖ := norm_add_le _ _
        _ ≤ Real.sqrt A + Real.exp (π * |b.re|) + Real.exp (π * |b.re|) := by
            linarith [norm_cosh_le_exp_abs b]
        _ ≤ (Real.sqrt A + 2) * Real.exp (π * |b.re|) := by nlinarith [Real.sqrt_nonneg A]
    have hden_le : ‖Complex.cosh (π * b)‖ ^ 2 * ‖zetaB A b + 1‖ ^ 2 ≤
        (Real.sqrt A + 2) ^ 2 * Real.exp (2 * π * |b.re|) := by
      have hsq := pow_le_pow_left₀ (by positivity) hprod_le 2
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
      have heq : ((2 : ℕ) : ℝ) * (π * |b.re|) = 2 * π * |b.re| := by push_cast; ring
      rwa [heq] at hsq
    have hden_pos : 0 < ‖Complex.cosh (π * b)‖ ^ 2 * ‖zetaB A b + 1‖ ^ 2 := by
      have h1 := norm_pos_iff.mpr hc_ne
      have h2 := norm_pos_iff.mpr hden_ne
      positivity
    calc c_fac * Real.exp (-2 * π * |b.re|)
        = (1 + A) / ((Real.sqrt A + 2) ^ 2 * Real.exp (2 * π * |b.re|)) := by
          rw [hcf_def, show -2 * π * |b.re| = -(2 * π * |b.re|) by ring, Real.exp_neg]
          field_simp [(Real.exp_pos _).ne']
      _ ≤ (1 + A) / (‖Complex.cosh (π * b)‖ ^ 2 * ‖zetaB A b + 1‖ ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  have hlog_lb : -Real.log ‖outerB0 (zetaB A b)‖ ≤ |Real.log c_fac| + 2 * π * |b.re| := by
    have hpos : 0 < c_fac * Real.exp (-2 * π * |b.re|) := by positivity
    have hlog := Real.log_le_log hpos hB0_lb
    rw [Real.log_mul hcf_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith [neg_le_abs (Real.log c_fac)]
  have h2 : C0 * (1 - Real.log ‖outerB0 (zetaB A b)‖) ≤ C * (1 + |b.re|) := by
    dsimp only [C]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    nlinarith [abs_nonneg (Real.log c_fac), abs_nonneg b.re, Real.pi_pos]
  show -(C * (1 + |b.re|)) ≤ (uOrigHolo bt Δ (zetaB A b)).re
  linarith

/-- Global linear growth bound for `uOrigZero Δ` on `spinZUpperHalfStrip`:
`∃ C > 0, ∀ b ∈ spinZUpperHalfStrip, -(C * (1 + |b.re|)) ≤ uOrigZero Δ b ∧ uOrigZero Δ b ≤ 0`. -/
theorem uOrigZero_linear_growth {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ spinZUpperHalfStrip,
      -(C * (1 + |b.re|)) ≤ uOrigZero Δ b ∧ uOrigZero Δ b ≤ 0 := by
  obtain ⟨C0, hC0, hbound⟩ := uOrigHolo_re_ge_neg_log_outerB0 (bt := 0) hΔ
  set C : ℝ := C0 * (1 + Real.log 4 + 2 * π) with hC_def
  refine ⟨C, by positivity, fun b hb => ?_⟩
  have hζ_re : 0 < (zetaZero b).re := zetaZero_re_pos hb
  rw [uOrigZero_eq_re_of_im_nonneg Δ hb.1.le]
  refine ⟨?_, uOrigHolo_re_nonpos hΔ hζ_re⟩
  have h1 := hbound (zetaZero b) hζ_re
  have habs : |b.im| < 1 / 2 := by rw [abs_of_pos hb.1]; exact hb.2
  have hc_ne : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero habs
  have hden_ne : zetaZero b + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg hζ_re.le
  have hB0_lb : (1 / 4 : ℝ) * Real.exp (-2 * π * |b.re|) ≤ ‖outerB0 (zetaZero b)‖ := by
    unfold outerB0
    rw [zetaZero_sq_add_one habs, norm_div, norm_div, norm_one, norm_pow, norm_pow, div_div]
    have hprod_le : ‖Complex.cosh (π * b)‖ * ‖zetaZero b + 1‖ ≤ 2 * Real.exp (π * |b.re|) := by
      have hmul : Complex.cosh (π * b) * (zetaZero b + 1) =
          -Complex.I * Complex.sinh (π * b) + Complex.cosh (π * b) := by
        unfold zetaZero; field_simp [hc_ne]
      rw [← norm_mul, hmul]
      calc ‖-Complex.I * Complex.sinh (π * b) + Complex.cosh (π * b)‖
          ≤ ‖-Complex.I * Complex.sinh (π * b)‖ + ‖Complex.cosh (π * b)‖ := norm_add_le _ _
        _ = ‖Complex.sinh (π * b)‖ + ‖Complex.cosh (π * b)‖ := by simp
        _ ≤ 2 * Real.exp (π * |b.re|) := by linarith [norm_sinh_le_exp_abs b, norm_cosh_le_exp_abs b]
    have hden_le : ‖Complex.cosh (π * b)‖ ^ 2 * ‖zetaZero b + 1‖ ^ 2 ≤
        4 * Real.exp (2 * π * |b.re|) := by
      have hsq := pow_le_pow_left₀ (by positivity) hprod_le 2
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
      have heq : ((2 : ℕ) : ℝ) * (π * |b.re|) = 2 * π * |b.re| := by push_cast; ring
      rw [heq] at hsq
      linarith
    have hden_pos : 0 < ‖Complex.cosh (π * b)‖ ^ 2 * ‖zetaZero b + 1‖ ^ 2 := by
      have h1' := norm_pos_iff.mpr hc_ne
      have h2' := norm_pos_iff.mpr hden_ne
      positivity
    calc (1 / 4 : ℝ) * Real.exp (-2 * π * |b.re|)
        = 1 / (4 * Real.exp (2 * π * |b.re|)) := by
          rw [show -2 * π * |b.re| = -(2 * π * |b.re|) by ring, Real.exp_neg]
          field_simp [(Real.exp_pos _).ne']
      _ ≤ 1 / (‖Complex.cosh (π * b)‖ ^ 2 * ‖zetaZero b + 1‖ ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
  have hlog_lb : -Real.log ‖outerB0 (zetaZero b)‖ ≤ Real.log 4 + 2 * π * |b.re| := by
    have hpos : 0 < (1 / 4 : ℝ) * Real.exp (-2 * π * |b.re|) := by positivity
    have hlog := Real.log_le_log hpos hB0_lb
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
    linarith
  have h2 : C0 * (1 - Real.log ‖outerB0 (zetaZero b)‖) ≤ C * (1 + |b.re|) := by
    dsimp only [C]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), abs_nonneg b.re, Real.pi_pos]
  show -(C * (1 + |b.re|)) ≤ (uOrigHolo 0 Δ (zetaZero b)).re
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrigHolo_re_pos_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrigHolo_re_pos_real

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrigHolo_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrigHolo_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrigB_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrigB_differentiableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_tip_limit_eq_szC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrig_tip_limit_eq_szC1

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.uOrig_linear_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOrig_linear_growth

end FormalResearch.ModularBootstrap.Spin.SpinZ
