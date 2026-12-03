module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.Defs

/-!
# SPIN-Z Part A: shell mollifier `phi_R` and convolution decomposition (`spinnotes:L0b`(1))

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L0b`(1) ("`nu_V` bound", lines 62–64).
For `a ≥ 2` and shell radius `R ≥ 1`, sets `σ_R = sqrt(R / (16 √a))` and defines

`mollR a R = (1_{[-10R, 10R]} * (1/R) 1_{[-R/2, R/2]}) * g_{σ_R}` (the paper's `h_R = \widehat{\phi}_R`),
`phiR a R w = 𝓕(mollR a R)(w) = (sin(20πRw)/(πw)) (sin(πRw)/(πRw)) exp(-π σ_R² w²)`.

Proved:
* `abs_phiR_le`: `|φ_R(w)| ≤ 80 R / (1 + R|w|)² * exp(-π R / (16 √a) * w²)`.
* `mollR_nonneg_le_one`: `0 ≤ h_R(s) ≤ 1` for all `s : ℝ`.
* `one_sub_mollR_le`: `1 - h_R(s) ≤ 2 exp(-36 π √a R)` for `|s| ≤ 8 R`.
* `fourierInv_phiR_eq_mollR`: `∫ w, exp(2π i w s) φ_R(w) = h_R(s)`.
* `abs_Phi_le_conv_add_err`: for `Φ ∈ SpinTestClass a`,
  `|Φ(r_L, r_R)| ≤ (∫ u_L, |Φ(u_L, r_R)| |φ_R(r_L - u_L)|) + ∫ p, |Φ(p)| (1 - h_R(p.1))`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal FourierTransform Convolution RealInnerProductSpace

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Gaussian width `σ_R = sqrt(R / (16 √a))`. -/
noncomputable def sigmaR (a R : ℝ) : ℝ :=
  Real.sqrt (R / (16 * Real.sqrt a))

lemma sigmaR_pos {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : 0 < sigmaR a R :=
  Real.sqrt_pos.mpr (by positivity)

lemma sigmaR_sq {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    sigmaR a R ^ 2 = R / (16 * Real.sqrt a) :=
  Real.sq_sqrt (by positivity)

/-- Box indicator `1_{[-10R, 10R]}`. -/
noncomputable def box1R (R : ℝ) : ℝ → ℝ :=
  (Set.Icc (-10 * R) (10 * R)).indicator (fun _ => (1 : ℝ))

/-- Normalised box indicator `(1/R) 1_{[-R/2, R/2]}`. -/
noncomputable def box2R (R : ℝ) : ℝ → ℝ :=
  (Set.Icc (-R / 2) (R / 2)).indicator (fun _ => (1 / R : ℝ))

/-- Unit-mass Gaussian `g_σ(t) = σ⁻¹ exp(-π t² / σ²)`. -/
noncomputable def gaussRR (a R : ℝ) (t : ℝ) : ℝ :=
  (sigmaR a R)⁻¹ * Real.exp (-π * t ^ 2 / sigmaR a R ^ 2)

/-- Frequency-side mollifier `h_R = (1_{[-10R, 10R]} * (1/R) 1_{[-R/2, R/2]}) * g_{σ_R}`. -/
noncomputable def mollR (a R : ℝ) : ℝ → ℝ :=
  (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) ⋆[ContinuousLinearMap.mul ℝ ℝ] gaussRR a R

/-- Fourier transform of `1_{[-L, L]}`: `2L` at `0` and `sin(2πLw)/(πw)` elsewhere. -/
noncomputable def sincBox (L w : ℝ) : ℝ :=
  if w = 0 then 2 * L else Real.sin (2 * π * L * w) / (π * w)

/-- Space-side shell kernel `φ_R(w) = 𝓕(h_R)(w)`. -/
noncomputable def phiR (a R w : ℝ) : ℝ :=
  sincBox (10 * R) w * ((1 / R) * sincBox (R / 2) w) *
    Real.exp (-π * sigmaR a R ^ 2 * w ^ 2)

lemma abs_sincBox_le_two_mul {L : ℝ} (hL : 0 ≤ L) (w : ℝ) :
    |sincBox L w| ≤ 2 * L := by
  unfold sincBox
  split_ifs with hw
  · rw [abs_of_nonneg (by linarith)]
  · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
    have h1 : |Real.sin (2 * π * L * w)| ≤ |2 * π * L * w| := Real.abs_sin_le_abs
    have h2 : |2 * π * L * w| = 2 * L * (π * |w|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
        abs_of_nonneg hL]
      ring
    rw [h2] at h1
    exact (div_le_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hw))).mpr h1

lemma abs_sincBox_le_inv {L w : ℝ} (hw : w ≠ 0) :
    |sincBox L w| ≤ 1 / (π * |w|) := by
  unfold sincBox
  rw [ite_eq_right_iff.mpr (fun h => absurd h hw), abs_div, abs_mul, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Pointwise decay bound on `φ_R`:
`|φ_R(w)| ≤ 80 R / (1 + R|w|)² * exp(-π R / (16 √a) * w²)`. -/
theorem abs_phiR_le {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (w : ℝ) :
    |phiR a R w| ≤
      (80 * R) / (1 + R * |w|) ^ 2 * Real.exp (-π * (R / (16 * Real.sqrt a)) * w ^ 2) := by
  have hR0 : 0 < R := by linarith
  unfold phiR
  rw [sigmaR_sq ha hR0, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  rcases le_or_gt (R * |w|) 1 with hsmall | hbig
  · have h1 := abs_sincBox_le_two_mul (L := 10 * R) (by linarith) w
    have h2 := abs_sincBox_le_two_mul (L := R / 2) (by linarith) w
    have hmul : |sincBox (10 * R) w| * |(1 / R) * sincBox (R / 2) w| ≤ 20 * R := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR0)]
      calc |sincBox (10 * R) w| * (1 / R * |sincBox (R / 2) w|)
          ≤ (2 * (10 * R)) * (1 / R * (2 * (R / 2))) := by gcongr
        _ = 20 * R := by field_simp [hR0.ne']; ring
    have hden : (1 + R * |w|) ^ 2 ≤ 4 := by nlinarith [mul_nonneg hR0.le (abs_nonneg w)]
    have hle : 20 * R ≤ 80 * R / (1 + R * |w|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact hmul.trans hle
  · have hw : w ≠ 0 := by
      intro h0; rw [h0, abs_zero, mul_zero] at hbig; linarith
    have h1 := abs_sincBox_le_inv (L := 10 * R) hw
    have h2 := abs_sincBox_le_inv (L := R / 2) hw
    have hmul : |sincBox (10 * R) w| * |(1 / R) * sincBox (R / 2) w| ≤
        R / (π ^ 2 * (R * |w|) ^ 2) := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR0)]
      calc |sincBox (10 * R) w| * (1 / R * |sincBox (R / 2) w|)
          ≤ (1 / (π * |w|)) * (1 / R * (1 / (π * |w|))) := by gcongr
        _ = R / (π ^ 2 * (R * |w|) ^ 2) := by
            field_simp [hR0.ne', Real.pi_pos.ne', (abs_pos.mpr hw).ne']
    have hden : (1 + R * |w|) ^ 2 ≤ 4 * (R * |w|) ^ 2 := by nlinarith
    have hpi : (4 : ℝ) ≤ 80 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hle : R / (π ^ 2 * (R * |w|) ^ 2) ≤ 80 * R / (1 + R * |w|) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hs1 : R * (1 + R * |w|) ^ 2 ≤ R * (4 * (R * |w|) ^ 2) :=
        mul_le_mul_of_nonneg_left hden hR0.le
      have hs2 : 4 * (R * (R * |w|) ^ 2) ≤ 80 * π ^ 2 * (R * (R * |w|) ^ 2) :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
      linarith
    exact hmul.trans hle

lemma continuous_sincBox (L : ℝ) : Continuous (sincBox L) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [continuousAt_iff_punctured_nhds, show sincBox L 0 = 2 * L by simp [sincBox]]
    have hderiv : HasDerivAt (fun x : ℝ => Real.sin (2 * π * L * x)) (2 * π * L) 0 := by
      have h1 := (Real.hasDerivAt_sin (2 * π * L * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π * L))
      simpa [Function.comp_def] using h1
    have hslope := hderiv.tendsto_slope_zero
    simp only [zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul] at hslope
    have hdiv : Tendsto (fun x : ℝ => (π : ℝ)⁻¹ * (x⁻¹ * Real.sin (2 * π * L * x)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (2 * L)) := by
      have h := hslope.const_mul (π : ℝ)⁻¹
      have hlim : (π : ℝ)⁻¹ * (2 * π * L) = 2 * L := by field_simp [Real.pi_pos.ne']
      rwa [hlim] at h
    have heq : (fun x : ℝ => sincBox L x) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => (π : ℝ)⁻¹ * (x⁻¹ * Real.sin (2 * π * L * x))) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mem_compl_iff, mem_singleton_iff] at hx
      unfold sincBox
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
      field_simp [Real.pi_pos.ne', hx]
    exact hdiv.congr' heq.symm
  · have heq : sincBox L =ᶠ[𝓝 w] fun x => Real.sin (2 * π * L * x) / (π * x) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with x hx
      unfold sincBox; rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
    have hc : ContinuousAt (fun x => Real.sin (2 * π * L * x) / (π * x)) w :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.div
        (continuous_const.mul continuous_id).continuousAt (mul_ne_zero Real.pi_pos.ne' hw)
    exact hc.congr heq.symm

lemma continuous_phiR (a R : ℝ) : Continuous (phiR a R) := by
  unfold phiR
  exact ((continuous_sincBox _).mul (continuous_const.mul (continuous_sincBox _))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

lemma integrable_phiR {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) : Integrable (phiR a R) := by
  have hc : 0 < π * (R / (16 * Real.sqrt a)) := by positivity
  have hdom : Integrable (fun w : ℝ => (80 * R) * Real.exp (-(π * (R / (16 * Real.sqrt a))) * w ^ 2)) :=
    (integrable_exp_neg_mul_sq hc).const_mul (80 * R)
  refine hdom.mono' (continuous_phiR a R).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_phiR_le ha hR w
  have hden : (1 : ℝ) ≤ (1 + R * |w|) ^ 2 := by
    have : 0 ≤ R * |w| := by positivity
    nlinarith
  have h2 : (80 * R) / (1 + R * |w|) ^ 2 ≤ 80 * R := div_le_self (by positivity) hden
  calc |phiR a R w|
      ≤ (80 * R) / (1 + R * |w|) ^ 2 * Real.exp (-π * (R / (16 * Real.sqrt a)) * w ^ 2) := h1
    _ ≤ (80 * R) * Real.exp (-π * (R / (16 * Real.sqrt a)) * w ^ 2) := by gcongr
    _ = (80 * R) * Real.exp (-(π * (R / (16 * Real.sqrt a))) * w ^ 2) := by
        congr 2; ring

/-! ### Integrability and basic properties of `box1R`, `box2R`, `gaussRR`, `mollR` -/

lemma integrable_box1R (R : ℝ) : Integrable (box1R R) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma integrable_box2R (R : ℝ) : Integrable (box2R R) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma integrable_gaussRR {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Integrable (gaussRR a R) := by
  unfold gaussRR
  have hsig := sigmaR_pos ha hR
  have hc : 0 < π / sigmaR a R ^ 2 := by positivity
  have h1 := (integrable_exp_neg_mul_sq hc).const_mul (sigmaR a R)⁻¹
  refine h1.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  congr 2; ring

lemma integral_box2R {R : ℝ} (hR : 0 < R) : ∫ t : ℝ, box2R R t = 1 := by
  unfold box2R
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  field_simp [hR.ne']
  ring

lemma integral_gaussRR {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : ∫ t : ℝ, gaussRR a R t = 1 := by
  unfold gaussRR
  have hsig := sigmaR_pos ha hR
  rw [integral_const_mul]
  have h1 : (fun t : ℝ => Real.exp (-π * t ^ 2 / sigmaR a R ^ 2)) =
      fun t : ℝ => Real.exp (-(π / sigmaR a R ^ 2) * t ^ 2) := by
    ext t; congr 1; ring
  rw [h1, integral_gaussian (π / sigmaR a R ^ 2)]
  have hsqrt : Real.sqrt (π / (π / sigmaR a R ^ 2)) = sigmaR a R := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq hsig.le]
  rw [hsqrt, inv_mul_cancel₀ hsig.ne']

lemma box1R_bounds (R x : ℝ) : 0 ≤ box1R R x ∧ box1R R x ≤ 1 := by
  unfold box1R
  by_cases h : x ∈ Set.Icc (-10 * R) (10 * R)
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]; norm_num

lemma box12_eq_integral (R y : ℝ) :
    (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) y =
      ∫ u : ℝ, box1R R (y - u) * box2R R u := by
  have h := congrFun (convolution_flip (L := ContinuousLinearMap.mul ℝ ℝ)
    (f := box1R R) (g := box2R R) (μ := volume)) y
  simpa [convolution_def, ContinuousLinearMap.flip_apply, mul_comm] using h.symm

lemma box12_bounds {R : ℝ} (hR : 0 < R) (y : ℝ) :
    0 ≤ (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) y ∧
    (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) y ≤ 1 := by
  rw [box12_eq_integral]
  have hint_prod : Integrable (fun u : ℝ => box1R R (y - u) * box2R R u) := by
    refine (integrable_box2R R).mono' ?_ (Eventually.of_forall fun u => ?_)
    · have h1 : Measurable (box1R R) := measurable_const.indicator measurableSet_Icc
      have h2 : Measurable (box2R R) := measurable_const.indicator measurableSet_Icc
      exact ((h1.comp (measurable_const.sub measurable_id)).mul h2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := box1R_bounds R (y - u)
      have h2 : 0 ≤ box2R R u := Set.indicator_nonneg (fun _ _ => by positivity) _
      rw [abs_of_nonneg h1.1, abs_of_nonneg h2]
      exact mul_le_of_le_one_left h2 h1.2
  constructor
  · exact integral_nonneg fun u => mul_nonneg (box1R_bounds R (y - u)).1
      (Set.indicator_nonneg (fun _ _ => by positivity) _)
  · calc ∫ u : ℝ, box1R R (y - u) * box2R R u
        ≤ ∫ u : ℝ, box2R R u := by
          refine integral_mono hint_prod (integrable_box2R R) fun u => ?_
          exact mul_le_of_le_one_left (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (box1R_bounds R (y - u)).2
      _ = 1 := integral_box2R hR

lemma box12_eq_one {R y : ℝ} (hR : 0 < R) (hy : |y| ≤ 19 / 2 * R) :
    (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) y = 1 := by
  rw [box12_eq_integral, ← integral_box2R hR]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Set.Icc (-R / 2) (R / 2)
  · have hy' := abs_le.mp hy
    have hmem : y - u ∈ Set.Icc (-10 * R) (10 * R) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    dsimp only
    unfold box1R
    rw [Set.indicator_of_mem hmem, one_mul]
  · simp [box2R, hu]

lemma integrable_box12 (R : ℝ) :
    Integrable (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) :=
  (integrable_box1R R).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_box2R R)

lemma integrable_mollR {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Integrable (mollR a R) :=
  (integrable_box12 R).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (integrable_gaussRR ha hR)

lemma mollR_eq_integral (a R s : ℝ) :
    mollR a R s =
      ∫ t : ℝ, (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (s - t) * gaussRR a R t := by
  unfold mollR
  have h := congrFun (convolution_flip (L := ContinuousLinearMap.mul ℝ ℝ)
    (f := box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (g := gaussRR a R) (μ := volume)) s
  simpa [convolution_def, ContinuousLinearMap.flip_apply, mul_comm] using h.symm

lemma continuous_mollR {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : Continuous (mollR a R) := by
  have hsig := sigmaR_pos ha hR
  change Continuous (fun s => ∫ u : ℝ,
    (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) u * gaussRR a R (s - u))
  refine continuous_of_dominated (bound := fun u => (sigmaR a R)⁻¹ *
      |(box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) u|) ?_ ?_ ?_ ?_
  · intro s
    have hg : Continuous (fun u => gaussRR a R (s - u)) := by unfold gaussRR; fun_prop
    exact (integrable_box12 R).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro s
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hg : |gaussRR a R (s - u)| ≤ (sigmaR a R)⁻¹ := by
      unfold gaussRR
      rw [abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by
          have h1 : -π * (s - u) ^ 2 / sigmaR a R ^ 2 = -(π * (s - u) ^ 2 / sigmaR a R ^ 2) := by ring
          rw [h1]
          have h2 : 0 ≤ π * (s - u) ^ 2 / sigmaR a R ^ 2 := by positivity
          linarith))
    calc |(box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) u| * |gaussRR a R (s - u)|
        ≤ |(box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) u| * (sigmaR a R)⁻¹ := by gcongr
      _ = (sigmaR a R)⁻¹ * |(box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) u| := by ring
  · exact (integrable_box12 R).abs.const_mul _
  · refine Eventually.of_forall fun u => ?_
    have hg : Continuous (fun s => gaussRR a R (s - u)) := by unfold gaussRR; fun_prop
    exact continuous_const.mul hg

/-- `0 ≤ h_R(s) ≤ 1` for all `s : ℝ`. -/
theorem mollR_nonneg_le_one {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (s : ℝ) :
    0 ≤ mollR a R s ∧ mollR a R s ≤ 1 := by
  rw [mollR_eq_integral]
  have hsig := sigmaR_pos ha hR
  have hint : Integrable (fun t : ℝ =>
      (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (s - t) * gaussRR a R t) := by
    refine (integrable_gaussRR ha hR).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((integrable_box12 R).comp_sub_left s).aestronglyMeasurable.mul
        (integrable_gaussRR ha hR).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hb := box12_bounds hR (s - t)
      have hg : 0 ≤ gaussRR a R t := by unfold gaussRR; positivity
      rw [abs_of_nonneg hb.1, abs_of_nonneg hg]
      exact mul_le_of_le_one_left hg hb.2
  constructor
  · exact integral_nonneg fun t =>
      mul_nonneg (box12_bounds hR (s - t)).1 (by unfold gaussRR; positivity)
  · calc ∫ t : ℝ, (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (s - t) * gaussRR a R t
        ≤ ∫ t : ℝ, gaussRR a R t := by
          refine integral_mono hint (integrable_gaussRR ha hR) fun t => ?_
          exact mul_le_of_le_one_left (by unfold gaussRR; positivity) (box12_bounds hR (s - t)).2
      _ = 1 := integral_gaussRR ha hR

/-- Gaussian tail bound via FTC: for `σ > 0` and `A > 0`,
`∫ t in Ioi A, σ⁻¹ exp(-π t² / σ²) ≤ (σ / (2 π A)) exp(-π A² / σ²)`. -/
lemma gaussian_tail_le {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A) :
    ∫ t in Ioi A, σ⁻¹ * Real.exp (-π * t ^ 2 / σ ^ 2) ≤
      (σ / (2 * π * A)) * Real.exp (-π * A ^ 2 / σ ^ 2) := by
  have hint_g : IntegrableOn (fun t : ℝ => σ⁻¹ * Real.exp (-π * t ^ 2 / σ ^ 2)) (Ioi A) := by
    have hc : 0 < π / σ ^ 2 := by positivity
    have h1 := (integrable_exp_neg_mul_sq hc).const_mul σ⁻¹
    refine (h1.congr (Eventually.of_forall fun t => ?_)).integrableOn
    dsimp only; congr 2; ring
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => -((σ / (2 * π * A)) * Real.exp (-π * x ^ 2 / σ ^ 2)))
      ((t / (A * σ)) * Real.exp (-π * t ^ 2 / σ ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -π * x ^ 2 / σ ^ 2) (-2 * π * t / σ ^ 2) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact ((hp.const_mul (-π)).div_const (σ ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-π * x ^ 2 / σ ^ 2))
        (Real.exp (-π * t ^ 2 / σ ^ 2) * (-2 * π * t / σ ^ 2)) t :=
      (Real.hasDerivAt_exp _).comp t h1
    refine ((h2.const_mul (σ / (2 * π * A))).neg).congr_deriv ?_
    field_simp [hσ.ne', hA.ne', Real.pi_pos.ne']
  have hlim : Tendsto (fun x : ℝ => -((σ / (2 * π * A)) * Real.exp (-π * x ^ 2 / σ ^ 2)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => π * x ^ 2 / σ ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop Real.pi_pos).atTop_div_const
        (sq_pos_of_pos hσ)
    have hexp : Tendsto (fun x : ℝ => Real.exp (-π * x ^ 2 / σ ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).congr
        (fun x => by simp only [Function.comp_def]; congr 1; ring)
    simpa using (hexp.const_mul (σ / (2 * π * A))).neg
  have hint_t : IntegrableOn (fun t : ℝ => (t / (A * σ)) * Real.exp (-π * t ^ 2 / σ ^ 2)) (Ioi A) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv A).continuousAt.continuousWithinAt
      (fun t _ => hderiv t)
      (fun t ht => by have : 0 < t := lt_trans hA ht; positivity) hlim
  have hftc : ∫ t in Ioi A, (t / (A * σ)) * Real.exp (-π * t ^ 2 / σ ^ 2) =
      (σ / (2 * π * A)) * Real.exp (-π * A ^ 2 / σ ^ 2) := by
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv A).continuousAt.continuousWithinAt
      (fun t _ => hderiv t) hint_t hlim
    linarith
  rw [← hftc]
  refine setIntegral_mono_on hint_g hint_t measurableSet_Ioi fun t ht => ?_
  have h1 : σ⁻¹ ≤ t / (A * σ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hσ (mul_pos hA hσ)]
    have : A < t := ht
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Exponential closeness to `1` on `|s| ≤ 8R`:
`1 - h_R(s) ≤ 2 exp(-36 π √a R)`. -/
theorem one_sub_mollR_le {a R s : ℝ} (ha : 2 ≤ a) (hR : 1 ≤ R) (hs : |s| ≤ 8 * R) :
    1 - mollR a R s ≤ 2 * Real.exp (-36 * π * Real.sqrt a * R) := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by linarith
  have hsig := sigmaR_pos ha0 hR0
  have hint_prod : Integrable (fun t : ℝ =>
      (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (s - t) * gaussRR a R t) := by
    refine (integrable_gaussRR ha0 hR0).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((integrable_box12 R).comp_sub_left s).aestronglyMeasurable.mul
        (integrable_gaussRR ha0 hR0).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hb := box12_bounds hR0 (s - t)
      have hg : 0 ≤ gaussRR a R t := by unfold gaussRR; positivity
      rw [abs_of_nonneg hb.1, abs_of_nonneg hg]
      exact mul_le_of_le_one_left hg hb.2
  have hdiff : 1 - mollR a R s =
      ∫ t : ℝ, (1 - (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (s - t)) * gaussRR a R t := by
    rw [mollR_eq_integral]
    conv_lhs => rw [← integral_gaussRR ha0 hR0]
    rw [← integral_sub (integrable_gaussRR ha0 hR0) hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  let A : ℝ := 3 / 2 * R
  have hA : 0 < A := by dsimp [A]; linarith
  have hle_ind : ∫ t : ℝ, (1 - (box1R R ⋆[ContinuousLinearMap.mul ℝ ℝ] box2R R) (s - t)) * gaussRR a R t ≤
      ∫ t in {t : ℝ | A < |t|}, gaussRR a R t := by
    rw [← integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
    refine integral_mono (((integrable_gaussRR ha0 hR0).sub hint_prod).congr
        (Eventually.of_forall fun t => by dsimp only [Pi.sub_apply]; ring))
      ((integrable_gaussRR ha0 hR0).indicator (isOpen_lt continuous_const continuous_abs).measurableSet)
      fun t => ?_
    by_cases ht : A < |t|
    · rw [Set.indicator_of_mem ht]
      have hb := box12_bounds hR0 (s - t)
      have hg : 0 ≤ gaussRR a R t := by unfold gaussRR; positivity
      nlinarith
    · rw [Set.indicator_of_notMem ht]
      push Not at ht
      have hst : |s - t| ≤ 19 / 2 * R := by
        have htri : |s - t| ≤ |s| + |t| := abs_sub s t
        dsimp [A] at ht; linarith
      rw [box12_eq_one hR0 hst]; simp
  have hsymm : ∫ t in {t : ℝ | A < |t|}, gaussRR a R t =
      2 * ∫ t in Ioi A, gaussRR a R t := by
    have hset : {t : ℝ | A < |t|} = Iio (-A) ∪ Ioi A := by
      ext t; simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
      constructor
      · rintro (h | h)
        · right; exact h
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; exact h
    rw [hset, setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by
      simp only [mem_Iio, mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
      (integrable_gaussRR ha0 hR0).integrableOn (integrable_gaussRR ha0 hR0).integrableOn]
    have hneg : ∫ t in Iio (-A), gaussRR a R t = ∫ t in Ioi A, gaussRR a R t := by
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
      have hcomp := integral_comp_neg_Ioi (f := gaussRR a R) A
      have heven : ∀ t, gaussRR a R (-t) = gaussRR a R t := fun t => by unfold gaussRR; simp
      simpa [heven] using hcomp.symm
    rw [hneg, two_mul]
  have htail := gaussian_tail_le hsig hA
  have hpref : sigmaR a R / (2 * π * A) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsig_le : sigmaR a R ≤ R := by
      unfold sigmaR
      refine Real.sqrt_le_iff.mpr ⟨hR0.le, ?_⟩
      have hsqa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by linarith)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    dsimp [A]
    nlinarith [Real.pi_gt_three]
  have hexp_eq : -π * A ^ 2 / sigmaR a R ^ 2 = -36 * π * Real.sqrt a * R := by
    rw [sigmaR_sq ha0 hR0]
    dsimp [A]
    field_simp [hR0.ne', (Real.sqrt_pos.mpr ha0).ne']
    ring
  calc 1 - mollR a R s
      ≤ 2 * ∫ t in Ioi A, gaussRR a R t := by rw [hdiff, ← hsymm]; exact hle_ind
    _ ≤ 2 * ((sigmaR a R / (2 * π * A)) * Real.exp (-π * A ^ 2 / sigmaR a R ^ 2)) :=
        mul_le_mul_of_nonneg_left htail two_pos.le
    _ ≤ 2 * (1 * Real.exp (-π * A ^ 2 / sigmaR a R ^ 2)) := by gcongr
    _ = 2 * Real.exp (-36 * π * Real.sqrt a * R) := by rw [one_mul, hexp_eq]

/-! ### Exact Fourier transforms of `box1R`, `box2R`, `gaussRR`, `mollR`, and `phiR` -/

lemma fourier_indicator_Icc {L : ℝ} (hL : 0 ≤ L) (w : ℝ) :
    𝓕 (fun t : ℝ => ((Set.Icc (-L) L).indicator (fun _ => (1 : ℝ)) t : ℂ)) w =
      ((sincBox L w : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hind : (fun t : ℝ => 𝐞 (-inner ℝ t w) •
      ((Set.Icc (-L) L).indicator (fun _ => (1 : ℝ)) t : ℂ)) =
      (Set.Icc (-L) L).indicator (fun t : ℝ => Complex.exp (-2 * π * Complex.I * w * t)) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-L) L
    · simp only [Set.indicator_of_mem ht, Complex.ofReal_one, Circle.smul_def, smul_eq_mul,
        mul_one, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      congr 1; push_cast; ring
    · simp [Set.indicator_of_notMem ht]
  rw [hind, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  by_cases hw : w = 0
  · subst hw
    simp [sincBox, intervalIntegral.integral_const]
    ring
  · have hcoeff : (-2 * π * Complex.I * (w : ℂ)) ≠ 0 := by
      simp [Real.pi_pos.ne', hw]
    have hderiv : ∀ t ∈ Set.uIcc (-L) L,
        HasDerivAt (fun x : ℝ => Complex.exp (-2 * π * Complex.I * w * x) /
            (-2 * π * Complex.I * w))
          (Complex.exp (-2 * π * Complex.I * w * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (-2 * π * Complex.I * (w : ℂ)) * (x : ℂ))
          (-2 * π * Complex.I * (w : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-2 * π * Complex.I * (w : ℂ))
      have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const (-2 * π * Complex.I * (w : ℂ))
      exact h2.congr_deriv (mul_div_cancel_right₀ _ hcoeff)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
    unfold sincBox
    rw [ite_eq_right_iff.mpr (fun h => absurd h hw), Complex.ofReal_div, Complex.ofReal_sin,
      Complex.sin]
    have h1 : -2 * π * Complex.I * (w : ℂ) * (L : ℂ) = -(((2 * π * L * w : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h2 : -2 * π * Complex.I * (w : ℂ) * ((-L : ℝ) : ℂ) = ((2 * π * L * w : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2]
    have hpi_ne : ((π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    field_simp [hcoeff, Complex.I_ne_zero, hpi_ne, hw_ne]
    simp only [Complex.I_sq, Complex.ofReal_mul]
    ring

lemma fourier_gaussRR {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (w : ℝ) :
    𝓕 (fun t : ℝ => (gaussRR a R t : ℂ)) w =
      ((Real.exp (-π * sigmaR a R ^ 2 * w ^ 2) : ℝ) : ℂ) := by
  have hsig := sigmaR_pos ha hR
  set b : ℂ := (((sigmaR a R ^ 2)⁻¹ : ℝ) : ℂ) with hb_def
  have hb_re : 0 < b.re := by rw [hb_def, Complex.ofReal_re]; positivity
  have hfg := congrFun (fourier_gaussian_pi hb_re) w
  have heq : (fun t : ℝ => (gaussRR a R t : ℂ)) =
      fun t : ℝ => (((sigmaR a R)⁻¹ : ℝ) : ℂ) * Complex.exp (-π * b * (t : ℂ) ^ 2) := by
    ext t
    unfold gaussRR
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, b]
    congr 2; push_cast; rw [div_eq_mul_inv]; ring
  rw [heq, Real.fourier_eq]
  have hpull : (∫ t : ℝ, 𝐞 (-inner ℝ t w) •
      ((((sigmaR a R)⁻¹ : ℝ) : ℂ) * Complex.exp (-π * b * (t : ℂ) ^ 2))) =
      (((sigmaR a R)⁻¹ : ℝ) : ℂ) * 𝓕 (fun t : ℝ => Complex.exp (-π * b * (t : ℂ) ^ 2)) w := by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hpull, hfg]
  have hcpow : b ^ (1 / 2 : ℂ) = (((sigmaR a R)⁻¹ : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hb_def, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (sigmaR a R ^ 2)⁻¹)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hsig.le]
  rw [hcpow]
  have hsig_ne : ((sigmaR a R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsig.ne'
  rw [Complex.ofReal_exp]
  have hexp : -π / b * (w : ℂ) ^ 2 = ((-π * sigmaR a R ^ 2 * w ^ 2 : ℝ) : ℂ) := by
    simp only [b]; push_cast; field_simp [hsig_ne]
  rw [hexp]
  push_cast
  field_simp [hsig_ne]

lemma fourier_mollR_eq_phiR {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (w : ℝ) :
    𝓕 (fun s : ℝ => (mollR a R s : ℂ)) w = ((phiR a R w : ℝ) : ℂ) := by
  have hlift_conv : ∀ (f g : ℝ → ℝ),
      (fun s : ℝ => ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) s : ℂ)) =
        (fun s => (f s : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun s => (g s : ℂ)) := by
    intro f g
    ext s
    change ((∫ t : ℝ, f t * g (s - t) : ℝ) : ℂ) = ∫ t : ℝ, (f t : ℂ) * (g (s - t) : ℂ)
    simp only [← Complex.coe_algebraMap, ← integral_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => by simp [Complex.coe_algebraMap])
  have h1 : (fun s : ℝ => (mollR a R s : ℂ)) =
      ((fun s => (box1R R s : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun s => (box2R R s : ℂ)))
        ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun s => (gaussRR a R s : ℂ)) := by
    unfold mollR
    rw [hlift_conv, hlift_conv]
  have hb1_int : Integrable (fun s : ℝ => (box1R R s : ℂ)) := (integrable_box1R R).ofReal
  have hb2_int : Integrable (fun s : ℝ => (box2R R s : ℂ)) := (integrable_box2R R).ofReal
  have hg_int : Integrable (fun s : ℝ => (gaussRR a R s : ℂ)) := (integrable_gaussRR ha hR).ofReal
  have hc1 := Real.fourier_bilin_convolution_eq (ContinuousLinearMap.mul ℂ ℂ)
    (hb1_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hb2_int) hg_int w
  have hc2 := Real.fourier_bilin_convolution_eq (ContinuousLinearMap.mul ℂ ℂ) hb1_int hb2_int w
  rw [h1]
  refine hc1.trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  rw [hc2]
  simp only [ContinuousLinearMap.mul_apply']
  have hb1 : 𝓕 (fun s => (box1R R s : ℂ)) w = ((sincBox (10 * R) w : ℝ) : ℂ) := by
    have heq : (fun s : ℝ => (box1R R s : ℂ)) =
        fun t : ℝ => ((Set.Icc (-(10 * R)) (10 * R)).indicator (fun _ => (1 : ℝ)) t : ℂ) := by
      ext s; unfold box1R; rw [show (-10 * R : ℝ) = -(10 * R) by ring]
      by_cases hs : s ∈ Set.Icc (-(10 * R)) (10 * R) <;> simp [hs]
    rw [heq]; exact fourier_indicator_Icc (L := 10 * R) (by linarith) w
  have hb2 : 𝓕 (fun s => (box2R R s : ℂ)) w = (((1 / R) * sincBox (R / 2) w : ℝ) : ℂ) := by
    have heq : (fun s => (box2R R s : ℂ)) =
        fun s => ((1 / R : ℝ) : ℂ) * ((Set.Icc (-(R / 2)) (R / 2)).indicator (fun _ => (1 : ℝ)) s : ℂ) := by
      ext s; unfold box2R; rw [show (-R / 2 : ℝ) = -(R / 2) by ring]
      by_cases hs : s ∈ Set.Icc (-(R / 2)) (R / 2) <;> simp [hs]
    rw [heq, Real.fourier_eq]
    have hpull : (∫ s : ℝ, 𝐞 (-inner ℝ s w) •
        (((1 / R : ℝ) : ℂ) * ((Set.Icc (-(R / 2)) (R / 2)).indicator (fun _ => (1 : ℝ)) s : ℂ))) =
        ((1 / R : ℝ) : ℂ) * 𝓕 (fun s : ℝ => ((Set.Icc (-(R / 2)) (R / 2)).indicator (fun _ => (1 : ℝ)) s : ℂ)) w := by
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hpull, fourier_indicator_Icc (L := R / 2) (by linarith) w]
    push_cast; rfl
  rw [hb1, hb2, fourier_gaussRR ha hR w]
  unfold phiR
  push_cast; rfl

/-- Exact Fourier inversion for `phiR`:
`∫ w, exp(2π i w s) φ_R(w) = h_R(s)`. -/
theorem fourierInv_phiR_eq_mollR {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (s : ℝ) :
    ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (w : ℂ) * (s : ℂ)) * (phiR a R w : ℂ) =
      (mollR a R s : ℂ) := by
  have hR0 : 0 < R := by linarith
  have hf_cont : Continuous (fun t : ℝ => (mollR a R t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_mollR ha hR0)
  have hf_int : Integrable (fun t : ℝ => (mollR a R t : ℂ)) := (integrable_mollR ha hR0).ofReal
  have hF_eq : 𝓕 (fun t : ℝ => (mollR a R t : ℂ)) = fun w => (phiR a R w : ℂ) :=
    funext (fourier_mollR_eq_phiR ha hR0)
  have hF_int : Integrable (𝓕 (fun t : ℝ => (mollR a R t : ℂ))) := by
    rw [hF_eq]; exact (integrable_phiR ha hR).ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) s
  rw [hF_eq, Real.fourierInv_eq] at hinv
  rw [← hinv]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

/-! ### Decomposition `Φ = Φ *_{r_L} φ_R + E_R` on `SpinTestClass` -/

lemma spinTestClass_fourier_eval {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (rL rR : ℝ) :
    (Φ (rL, rR) : ℂ) =
      -(∫ p : ℝ × ℝ, (Φ p : ℂ) *
        Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)))) := by
  let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![rL, rR]
  have hx0 : x 0 = rL := rfl
  have hx1 : x 1 = rR := rfl
  have hfo := congrFun hΦ.fourier_odd x
  simp only [Real.fourier_eq, Pi.neg_apply, spinToEuc, hx0, hx1] at hfo
  have hneg : (Φ (rL, rR) : ℂ) = -(∫ v : EuclideanSpace ℝ (Fin 2),
      𝐞 (-inner ℝ v x) • (Φ (v 0, v 1) : ℂ)) := by
    rw [hfo, neg_neg]
  rw [hneg]
  congr 1
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
  have hmpe : Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin 2))) = volume :=
    ((volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 2))).map_eq
  have h1 := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) e
    (fun p : ℝ × ℝ => (Φ p : ℂ) *
      Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))))
  rw [hmpe] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hinner : inner ℝ v x = v 0 * rL + v 1 * rR := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct, hx0, hx1, mul_comm]
  have hev : e v = (v 0, v 1) := rfl
  simp only [hev, hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [mul_comm]
  congr 2; push_cast; ring

/-- **Convolution + error bound for `Φ ∈ SpinTestClass a`** (`spinnotes:L0b`(1)):
`|Φ(r_L, r_R)| ≤ (∫ u_L, |Φ(u_L, r_R)| |φ_R(r_L - u_L)|) + ∫ p, |Φ(p)| (1 - h_R(p.1))`. -/
theorem abs_Phi_le_conv_add_err {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (rL rR : ℝ) :
    |Φ (rL, rR)| ≤
      (∫ uL : ℝ, |Φ (uL, rR)| * |phiR a R (rL - uL)|) +
        ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a R p.1) := by
  have hR0 : 0 < R := by linarith
  have hphi_int : Integrable (phiR a R) := integrable_phiR ha hR
  have hconv_eq : ((∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL) : ℝ) : ℂ) =
      -(∫ p : ℝ × ℝ, (Φ p : ℂ) * (mollR a R p.1 : ℂ) *
        Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)))) := by
    have hofR : ((∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL) : ℝ) : ℂ) =
        ∫ uL : ℝ, ((Φ (uL, rR) * phiR a R (rL - uL) : ℝ) : ℂ) := by
      simp only [← Complex.coe_algebraMap, ← integral_ofReal]
    rw [hofR]
    have hsub : (fun uL : ℝ => ((Φ (uL, rR) * phiR a R (rL - uL) : ℝ) : ℂ)) =
        fun uL => -(∫ p : ℝ × ℝ, (phiR a R (rL - uL) : ℂ) * ((Φ p : ℂ) *
          Complex.exp (-2 * π * Complex.I * ((uL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))))) := by
      ext uL
      rw [Complex.ofReal_mul, spinTestClass_fourier_eval hΦ uL rR, neg_mul, mul_comm,
        ← integral_const_mul]
    rw [hsub, integral_neg]
    congr 1
    have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        (phiR a R (rL - q.1) : ℂ) * ((Φ q.2 : ℂ) *
          Complex.exp (-2 * π * Complex.I * ((q.1 : ℂ) * (q.2.1 : ℂ) + (rR : ℂ) * (q.2.2 : ℂ)))))
        (volume.prod volume) := by
      have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => |phiR a R (rL - q.1)| * |Φ q.2|)
          (volume.prod volume) :=
        ((hphi_int.comp_sub_left rL).abs).mul_prod hΦ.int.abs
      refine hdom.mono' ?_ (Eventually.of_forall fun q => ?_)
      · have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => (phiR a R (rL - q.1) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_phiR a R).comp (continuous_const.sub continuous_fst))
        have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => (Φ q.2 : ℂ)) :=
          Complex.continuous_ofReal.comp (hΦ.cont.comp continuous_snd)
        have h3 : Continuous (fun q : ℝ × (ℝ × ℝ) =>
            Complex.exp (-2 * π * Complex.I * ((q.1 : ℂ) * (q.2.1 : ℂ) + (rR : ℂ) * (q.2.2 : ℂ)))) := by
          fun_prop
        exact (h1.mul (h2.mul h3)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have hexp : ‖Complex.exp (-2 * π * Complex.I *
            ((q.1 : ℂ) * (q.2.1 : ℂ) + (rR : ℂ) * (q.2.2 : ℂ)))‖ = 1 := by
          have : -2 * π * Complex.I * ((q.1 : ℂ) * (q.2.1 : ℂ) + (rR : ℂ) * (q.2.2 : ℂ)) =
              ((-2 * π * (q.1 * q.2.1 + rR * q.2.2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hinner : (∫ uL : ℝ, (phiR a R (rL - uL) : ℂ) * ((Φ p : ℂ) *
        Complex.exp (-2 * π * Complex.I * ((uL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))))) =
        (Φ p : ℂ) * Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))) *
          ∫ w : ℝ, Complex.exp (2 * π * Complex.I * (w : ℂ) * (p.1 : ℂ)) * (phiR a R w : ℂ) := by
      have hchg := integral_sub_left_eq_self (μ := volume) (f := fun w : ℝ =>
        (phiR a R w : ℂ) * ((Φ p : ℂ) *
          Complex.exp (-2 * π * Complex.I * (((rL - w : ℝ) : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))))) rL
      simp_rw [sub_sub_cancel] at hchg
      rw [hchg, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have hexp : Complex.exp (-2 * π * Complex.I * (((rL - w : ℝ) : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))) =
          Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ))) *
            Complex.exp (2 * π * Complex.I * (w : ℂ) * (p.1 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only
      rw [hexp]; ring
    dsimp only
    rw [hinner, fourierInv_phiR_eq_mollR ha hR p.1]
    ring
  have herr_eq : ((Φ (rL, rR) - ∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL) : ℝ) : ℂ) =
      -(∫ p : ℝ × ℝ, (Φ p : ℂ) * ((1 - mollR a R p.1 : ℝ) : ℂ) *
        Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)))) := by
    rw [Complex.ofReal_sub, spinTestClass_fourier_eval hΦ rL rR, hconv_eq]
    have hint1 : Integrable (fun p : ℝ × ℝ => (Φ p : ℂ) *
        Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)))) := by
      refine hΦ.int.abs.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((Complex.continuous_ofReal.comp hΦ.cont).mul
          (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : -2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)) =
            ((-2 * π * (rL * p.1 + rR * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hint2 : Integrable (fun p : ℝ × ℝ => (Φ p : ℂ) * (mollR a R p.1 : ℂ) *
        Complex.exp (-2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)))) := by
      refine hΦ.int.abs.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((Complex.continuous_ofReal.comp hΦ.cont).mul
          (Complex.continuous_ofReal.comp ((continuous_mollR ha hR0).comp continuous_fst))).mul
          (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have : -2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)) =
            ((-2 * π * (rL * p.1 + rR * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hb := mollR_nonneg_le_one ha hR0 p.1
        rw [abs_of_nonneg hb.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hb.2
    rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← integral_sub hint1 hint2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    push_cast; ring
  have herr_norm : |Φ (rL, rR) - ∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL)| ≤
      ∫ p : ℝ × ℝ, |Φ p| * (1 - mollR a R p.1) := by
    have h1 : |Φ (rL, rR) - ∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL)| =
        ‖((Φ (rL, rR) - ∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, herr_eq, norm_neg]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have : -2 * π * Complex.I * ((rL : ℂ) * (p.1 : ℂ) + (rR : ℂ) * (p.2 : ℂ)) =
        ((-2 * π * (rL * p.1 + rR * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg (sub_nonneg.mpr (mollR_nonneg_le_one ha hR0 p.1).2)]
  have hconv_norm : |∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL)| ≤
      ∫ uL : ℝ, |Φ (uL, rR)| * |phiR a R (rL - uL)| := by
    simpa [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (fun uL : ℝ => Φ (uL, rR) * phiR a R (rL - uL))
  have htri : |Φ (rL, rR)| ≤
      |∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL)| +
        |Φ (rL, rR) - ∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL)| := by
    have := abs_add_le (∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL))
      (Φ (rL, rR) - ∫ uL : ℝ, Φ (uL, rR) * phiR a R (rL - uL))
    simpa using this
  linarith

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.abs_phiR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.abs_phiR_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.one_sub_mollR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.one_sub_mollR_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.abs_Phi_le_conv_add_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.abs_Phi_le_conv_add_err

end FormalResearch.ModularBootstrap.Spin.SpinZ
