module

public import FormalResearch.Special.AiryCftQUnfold

/-!
# Lemma H' (`ap:lemHp`, `CFT/common/airy_poisson.tex`), scope `s = 0`

From Hardy control to the Airy class.  `airyQG f z = z f(-z²) exp((4/3) i z³)` is the unfolded function
`G` of the paper, `airyEnv` the envelope `e`.  If `f` is real entire (`f(z̄) = conj f(z)`) and
`∫_ℝ |G(x+iy)| dx ≤ B` for every `y > 0` (stated as a lintegral, so the integral may a priori be
infinite), then `|f(u)| ≤ C B (1+|u|)^{1/2} e(u)` on `ℂ` with an absolute constant `C`; the class
statement `f ∈ L¹ ⇒ f ∈ 𝒢_{1/2}` is `airy_lemHp_class`, in the exact input form of
`airy_sign_uncertainty`.

Proof (a variant of the paper's, with the same disc): area mean-value inequality on the disc of radius
`r = (4(1+|z|²))⁻¹` (`lemHp_area_mean`: circle averages in polar coordinates), the lower half of the disc
reflected with the factor `e⁴` (`lemHp_refl`, `lemHp_refl_factor`), both halves lying in strips of height
`≤ 2r` resp. `r` (`lemHp_strip`, Tonelli on `ℂ`), giving `|G(z)| ≤ 4(2+e⁴) B (1+|z|²)`
(`lemHp_point`); divide by `|z|` for `|u| ≥ 1` (`lemHp_large`); the unit disc by the maximum modulus
principle.  Only `s = 0` is formalised.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal

namespace FormalResearch.Special

/-- Tonelli on `ℂ`, slicing by the imaginary part. -/
lemma lemHp_lintegral_complex (φ : ℂ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ w, φ w = ∫⁻ y : ℝ, ∫⁻ x : ℝ, φ ((x : ℂ) + (y : ℂ) * I) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [Measure.volume_eq_prod]
  rw [lintegral_prod_symm (fun p : ℝ × ℝ => φ (Complex.measurableEquivRealProd.symm p))
    (hφ.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  simp [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

/-- The mass of `‖G‖` in a horizontal strip `a ≤ Im w ≤ b` with `0 ≤ a` is at most `B (b - a)`. -/
lemma lemHp_strip {G : ℂ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖G ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ w, {w : ℂ | w.im ∈ Icc a b}.indicator (fun w => ‖G w‖ₑ) w ≤
      ENNReal.ofReal B * ENNReal.ofReal (b - a) := by
  have hms : MeasurableSet {w : ℂ | w.im ∈ Icc a b} :=
    measurableSet_Icc.preimage Complex.measurable_im
  have hmeas : Measurable ({w : ℂ | w.im ∈ Icc a b}.indicator (fun w => ‖G w‖ₑ)) :=
    (hG.measurable.eNorm).indicator hms
  rw [lemHp_lintegral_complex _ hmeas]
  have h1 : ∀ y : ℝ, ∫⁻ x : ℝ, {w : ℂ | w.im ∈ Icc a b}.indicator (fun w => ‖G w‖ₑ)
      ((x : ℂ) + (y : ℂ) * I) = (Icc a b).indicator
        (fun y : ℝ => ∫⁻ x : ℝ, ‖G ((x : ℂ) + (y : ℂ) * I)‖ₑ) y := by
    intro y
    by_cases hy : y ∈ Icc a b
    · simp [Set.indicator, hy.1, hy.2]
    · simp only [mem_Icc] at hy
      simp [Set.indicator, hy]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Icc, ← setLIntegral_congr Ioc_ae_eq_Icc]
  calc ∫⁻ y in Ioc a b, ∫⁻ x : ℝ, ‖G ((x : ℂ) + (y : ℂ) * I)‖ₑ
      ≤ ∫⁻ y in Ioc a b, ENNReal.ofReal B := by
        refine setLIntegral_mono' measurableSet_Ioc (fun y hy => hB y (lt_of_le_of_lt ha hy.1))
    _ = ENNReal.ofReal B * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioc]

/-- Circle mean-value inequality, as a lower bound for a lintegral over `θ ∈ (-π, π)`. -/
lemma lemHp_circle_lower {G : ℂ → ℂ} (hG : Differentiable ℂ G) (z : ℂ) (a : ℝ) :
    ENNReal.ofReal (2 * π * ‖G z‖) ≤ ∫⁻ θ in Ioo (-π) π, ‖G (circleMap z a θ)‖ₑ := by
  have hpi := Real.pi_pos
  have hmv : Real.circleAverage G z a = G z :=
    (hG.diffContOnCl (s := Metric.ball z |a|)).circleAverage
  have hcont : Continuous (fun θ : ℝ => ‖G (circleMap z a θ)‖) :=
    (hG.continuous.comp (continuous_circleMap _ _)).norm
  have h1 : ‖G z‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖G (circleMap z a θ)‖ := by
    have hmv' := hmv
    rw [Real.circleAverage_def] at hmv'
    calc ‖G z‖ = ‖(2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, G (circleMap z a θ)‖ := by rw [hmv']
      _ ≤ _ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        gcongr
        exact intervalIntegral.norm_integral_le_integral_norm (by positivity)
  have h2 : ∫ θ in (-π)..(-π + 2 * π), ‖G (circleMap z a θ)‖ =
      ∫ θ in (0 : ℝ)..(0 + 2 * π), ‖G (circleMap z a θ)‖ :=
    Function.Periodic.intervalIntegral_add_eq
      (fun x => by
        show ‖G (circleMap z a (x + 2 * π))‖ = ‖G (circleMap z a x)‖
        rw [periodic_circleMap]) (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h2
  have h3 : 2 * π * ‖G z‖ ≤ ∫ θ in (-π)..π, ‖G (circleMap z a θ)‖ := by
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have hint : IntegrableOn (fun θ : ℝ => ‖G (circleMap z a θ)‖) (Ioo (-π) π) :=
    (hcont.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  calc ENNReal.ofReal (2 * π * ‖G z‖) ≤ ENNReal.ofReal (∫ θ in (-π)..π, ‖G (circleMap z a θ)‖) :=
        ENNReal.ofReal_le_ofReal h3
    _ = ∫⁻ θ in Ioo (-π) π, ‖G (circleMap z a θ)‖ₑ := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal]
        · simp_rw [ofReal_norm]
        · exact hint
        · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)

/-- Area mean-value inequality for holomorphic `G`, in lintegral form. -/
lemma lemHp_area_mean {G : ℂ → ℂ} (hG : Differentiable ℂ G) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (π * r ^ 2 * ‖G z‖) ≤
      ∫⁻ w, (ball z r).indicator (fun w => ‖G w‖ₑ) w := by
  have hpi := Real.pi_pos
  have hshift : ∫⁻ w, (ball z r).indicator (fun w => ‖G w‖ₑ) w =
      ∫⁻ w, (ball (0 : ℂ) r).indicator (fun w => ‖G (z + w)‖ₑ) w := by
    rw [← lintegral_add_left_eq_self (fun w => (ball z r).indicator (fun w => ‖G w‖ₑ) w) z]
    congr 1; ext w
    simp [Set.indicator, mem_ball, dist_eq_norm]
  rw [hshift, ← Complex.lintegral_comp_polarCoord_symm]
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
    push_cast; ring
  set f : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r).indicator (fun w => ‖G (z + w)‖ₑ) with hf
  have hfm : Measurable f :=
    (((hG.continuous.comp (continuous_const.add continuous_id)).measurable).eNorm).indicator
      measurableSet_ball
  have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono (fun a ha => ha.1) subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  simp_rw [hsymm]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f (circleMap 0 p.1 p.2)) := by
    have hc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
      unfold circleMap; fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hfm.comp hc.measurable)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
  have hid : ∫⁻ a in Ioo (0 : ℝ) r, ENNReal.ofReal a = ENNReal.ofReal (r ^ 2 / 2) := by
    have hint : IntegrableOn (fun a : ℝ => a) (Ioo 0 r) :=
      (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
    have := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioo (0 : ℝ) r)) hint
      (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioo) (fun a ha => ha.1.le))
    rw [← this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_id]
    ring_nf
  calc ENNReal.ofReal (π * r ^ 2 * ‖G z‖)
      = ENNReal.ofReal (r ^ 2 / 2) * ENNReal.ofReal (2 * π * ‖G z‖) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ∫⁻ a in Ioo (0 : ℝ) r, ENNReal.ofReal a * ENNReal.ofReal (2 * π * ‖G z‖) := by
        rw [← hid, lintegral_mul_const _ ENNReal.measurable_ofReal]
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo (fun a ha => ?_)
        have hnorm : ∀ θ : ℝ, ‖circleMap 0 a θ‖ = a := fun θ => by
          simp [abs_of_pos ha.1]
        have h1 : ∀ θ : ℝ, f (circleMap 0 a θ) = ‖G (circleMap z a θ)‖ₑ := by
          intro θ
          simp only [hf, Set.indicator, mem_ball, dist_zero_right, hnorm, ha.2, ite_true]
          congr 2
          simp [circleMap]
        simp_rw [smul_eq_mul, h1]
        rw [lintegral_const_mul _ (by
          exact (hG.continuous.comp (continuous_circleMap _ _)).measurable.eNorm)]
        exact mul_le_mul_right (lemHp_circle_lower hG z a) _

/-- Reflection in the real axis: `‖G(w)‖ = ‖G(w̄)‖ exp(-(8/3) Im w³)` for real entire `f`. -/
lemma lemHp_refl {f : ℂ → ℂ} (hreal : ∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (w : ℂ) :
    ‖airyQG f w‖ = ‖airyQG f ((starRingEnd ℂ) w)‖ * Real.exp (-(8 / 3) * (w ^ 3).im) := by
  have h1 : f (-((starRingEnd ℂ) w ^ 2)) = (starRingEnd ℂ) (f (-(w ^ 2))) := by
    rw [← hreal]; simp
  have e1 : ((4 / 3 : ℂ) * I * w ^ 3).re = -(4 / 3) * (w ^ 3).im := by
    simp [Complex.mul_re, Complex.mul_im]
  have e2 : ((4 / 3 : ℂ) * I * (starRingEnd ℂ) w ^ 3).re = (4 / 3) * (w ^ 3).im := by
    have h3 : ((starRingEnd ℂ) w ^ 3).im = -(w ^ 3).im := by
      rw [← map_pow]; exact Complex.conj_im _
    simp [Complex.mul_re, Complex.mul_im, h3]
  unfold airyQG
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h1, Complex.norm_exp, Complex.norm_exp, e1, e2,
    RCLike.norm_conj, Complex.norm_conj]
  have : Real.exp (-(4 / 3) * (w ^ 3).im) =
      Real.exp (4 / 3 * (w ^ 3).im) * Real.exp (-(8 / 3) * (w ^ 3).im) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- Mass of the reflected strip `-r ≤ Im w ≤ 0` of `‖G(w̄)‖` equals that of `0 ≤ Im w ≤ r` of `‖G‖`. -/
lemma lemHp_conj_strip (G : ℂ → ℂ) (hG : Continuous G) (r : ℝ) :
    ∫⁻ w, {w : ℂ | w.im ∈ Icc (-r) 0}.indicator (fun w => ‖G ((starRingEnd ℂ) w)‖ₑ) w =
      ∫⁻ w, {w : ℂ | w.im ∈ Icc 0 r}.indicator (fun w => ‖G w‖ₑ) w := by
  have hms : MeasurableSet {w : ℂ | w.im ∈ Icc 0 r} :=
    measurableSet_Icc.preimage Complex.measurable_im
  have hmeas : Measurable ({w : ℂ | w.im ∈ Icc 0 r}.indicator (fun w => ‖G w‖ₑ)) :=
    (hG.measurable.eNorm).indicator hms
  rw [← Complex.conjLIE.measurePreserving.lintegral_comp hmeas]
  congr 1; ext w
  simp only [Complex.conjLIE_apply, Set.indicator, mem_ofPred_eq, Complex.conj_im, mem_Icc]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The reflection factor on the lower part of the disc: for `z` in the closed upper half plane,
`r = (4(1+|z|²))⁻¹` and `w ∈ B(z, r)` with `Im w ≤ 0`, `-(8/3) Im w³ ≤ 4`. -/
lemma lemHp_refl_factor {z w : ℂ} (hz : 0 ≤ z.im) {r : ℝ} (hr : r = (4 * (1 + ‖z‖ ^ 2))⁻¹)
    (hw : w ∈ ball z r) (hwim : w.im ≤ 0) : -(8 / 3) * (w ^ 3).im ≤ 4 := by
  have ht : 0 ≤ ‖z‖ := norm_nonneg z
  have hpos : 0 < 4 * (1 + ‖z‖ ^ 2) := by positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrr : r * (4 * (1 + ‖z‖ ^ 2)) = 1 := by rw [hr]; field_simp
  have hr4 : r ≤ 1 / 4 := by nlinarith [sq_nonneg ‖z‖]
  rw [mem_ball, Complex.dist_eq] at hw
  have hre := (Complex.abs_re_le_norm (w - z)).trans_lt hw
  have him := (Complex.abs_im_le_norm (w - z)).trans_lt hw
  simp only [Complex.sub_re, Complex.sub_im] at hre him
  have hzre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have ha : |w.re| ≤ ‖z‖ + r := by
    have : |w.re| ≤ |z.re| + |w.re - z.re| := by
      have := abs_add_le z.re (w.re - z.re); simpa using this
    linarith
  have hb : -r ≤ w.im := by
    have := (abs_lt.1 him).1; linarith
  have h3 : (w ^ 3).im = 3 * w.re ^ 2 * w.im - w.im ^ 3 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [h3]
  have ha2 : w.re ^ 2 ≤ (‖z‖ + r) ^ 2 := by
    have := sq_abs w.re
    nlinarith [abs_nonneg w.re]
  have hkey : w.re ^ 2 * (-w.im) ≤ (‖z‖ + r) ^ 2 * r :=
    mul_le_mul ha2 (by linarith) (by linarith) (by positivity)
  have hq : (‖z‖ + r) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z‖ - r)]
  have hq2 : (‖z‖ + r) ^ 2 * r ≤ 1 / 2 * 1 := by
    have := mul_le_mul_of_nonneg_right hq hr0.le
    nlinarith
  have hbb : w.im ^ 3 ≤ 0 := by
    have : w.im ^ 3 = w.im * w.im ^ 2 := by ring
    rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hwim (sq_nonneg _)
  linarith only [hkey, hq2, hbb]

/-- **Pointwise bound for `G` in the closed upper half plane** (the disc argument of Lemma H'):
`‖G(z)‖ ≤ 4 (2 + e⁴) B (1 + |z|²)` for `Im z ≥ 0`. -/
lemma lemHp_point {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ‖airyQG f z‖ ≤ 4 * (2 + Real.exp 4) * B * (1 + ‖z‖ ^ 2) := by
  have hG : Differentiable ℂ (airyQG f) := airyQ_differentiable_G hf
  have hGc : Continuous (airyQG f) := hG.continuous
  set G := airyQG f with hGdef
  have hpi := Real.pi_pos
  have hpi3 : 1 ≤ π := by linarith [Real.pi_gt_three]
  have ht : 0 ≤ ‖z‖ := norm_nonneg z
  set r : ℝ := (4 * (1 + ‖z‖ ^ 2))⁻¹ with hr
  have hpos : 0 < 4 * (1 + ‖z‖ ^ 2) := by positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrr : r * (4 * (1 + ‖z‖ ^ 2)) = 1 := by rw [hr]; field_simp
  set E : ℝ := Real.exp 4 with hE
  have hE0 : 0 ≤ E := (Real.exp_pos 4).le
  -- majorants
  set y := z.im with hy
  set U : ℂ → ℝ≥0∞ := {w : ℂ | w.im ∈ Icc (max 0 (y - r)) (y + r)}.indicator
    (fun w => ‖G w‖ₑ) with hU
  set L : ℂ → ℝ≥0∞ := {w : ℂ | w.im ∈ Icc (-r) 0}.indicator
    (fun w => ‖G ((starRingEnd ℂ) w)‖ₑ) with hL
  have hmaj : ∀ w, (ball z r).indicator (fun w => ‖G w‖ₑ) w ≤ U w + ENNReal.ofReal E * L w := by
    intro w
    by_cases hw : w ∈ ball z r
    · rw [Set.indicator_of_mem hw]
      have him := (Complex.abs_im_le_norm (w - z)).trans_lt (by simpa [Complex.dist_eq] using hw)
      simp only [Complex.sub_im] at him
      obtain ⟨him1, him2⟩ := abs_lt.1 him
      by_cases hwim : 0 < w.im
      · have : w ∈ {w : ℂ | w.im ∈ Icc (max 0 (y - r)) (y + r)} := by
          simp only [mem_ofPred_eq, mem_Icc]
          exact ⟨max_le hwim.le (by linarith), by linarith⟩
        have h1 : U w = ‖G w‖ₑ := by rw [hU, Set.indicator_of_mem this]
        rw [h1]; exact le_self_add
      · push Not at hwim
        have hmem : w ∈ {w : ℂ | w.im ∈ Icc (-r) 0} := by
          simp only [mem_ofPred_eq, mem_Icc]
          exact ⟨by linarith, hwim⟩
        have h1 : L w = ‖G ((starRingEnd ℂ) w)‖ₑ := by rw [hL, Set.indicator_of_mem hmem]
        have h2 := lemHp_refl hreal w
        have h3 := lemHp_refl_factor hz hr hw hwim
        have h4 : ‖G w‖ ≤ E * ‖G ((starRingEnd ℂ) w)‖ := by
          rw [hGdef, h2, mul_comm]
          gcongr
          exact Real.exp_le_exp.2 h3
        rw [h1]
        refine le_trans ?_ le_add_self
        calc ‖G w‖ₑ = ENNReal.ofReal ‖G w‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (E * ‖G ((starRingEnd ℂ) w)‖) := ENNReal.ofReal_le_ofReal h4
          _ = ENNReal.ofReal E * ‖G ((starRingEnd ℂ) w)‖ₑ := by
            rw [ENNReal.ofReal_mul hE0, ofReal_norm]
    · rw [Set.indicator_of_notMem hw]; exact bot_le
  have hUm : Measurable U :=
    (hGc.measurable.eNorm).indicator (measurableSet_Icc.preimage Complex.measurable_im)
  have hint : ∫⁻ w, (ball z r).indicator (fun w => ‖G w‖ₑ) w ≤
      ENNReal.ofReal B * ENNReal.ofReal (2 * r) +
        ENNReal.ofReal E * (ENNReal.ofReal B * ENNReal.ofReal r) := by
    refine (lintegral_mono hmaj).trans ?_
    rw [lintegral_add_left hUm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hL, hU,
      lemHp_conj_strip G hGc r]
    gcongr
    · refine (lemHp_strip hGc hB (le_max_left _ _)).trans ?_
      gcongr
      rcases le_total 0 (y - r) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · refine (lemHp_strip hGc hB le_rfl).trans ?_
      simp
  have hmean := lemHp_area_mean hG z hr0
  have hfin := hmean.trans hint
  rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hE0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have hg0 : 0 ≤ ‖G z‖ := norm_nonneg _
  have h1 : π * r * ‖G z‖ ≤ (2 + E) * B := by
    have : r * (π * r * ‖G z‖) ≤ r * ((2 + E) * B) := by nlinarith
    exact le_of_mul_le_mul_left this hr0
  have h2 : r * ‖G z‖ ≤ (2 + E) * B := by
    nlinarith [mul_nonneg hr0.le hg0]
  calc ‖G z‖ = (r * ‖G z‖) * (4 * (1 + ‖z‖ ^ 2)) := by linear_combination (-‖G z‖) * hrr
    _ ≤ ((2 + E) * B) * (4 * (1 + ‖z‖ ^ 2)) := by gcongr
    _ = 4 * (2 + Real.exp 4) * B * (1 + ‖z‖ ^ 2) := by rw [hE]; ring

/-- **Lemma H', the range `|u| ≥ 1`.** -/
lemma lemHp_large {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B)
    {v : ℂ} (hv : 1 ≤ ‖v‖) :
    ‖f v‖ ≤ 8 * (2 + Real.exp 4) * B * (1 + ‖v‖) ^ (1 / 2 : ℝ) * airyEnv v := by
  set z : ℂ := I * v ^ (1 / 2 : ℂ) with hz
  have hzv : -(z ^ 2) = v := by
    rw [hz, mul_pow, cpow_half_sq, Complex.I_sq]; ring
  have hzim : 0 ≤ z.im := by
    rw [hz]; simpa using cpow_half_re_nonneg v
  have hzn : ‖z‖ ^ 2 = ‖v‖ := by
    rw [hz, norm_mul, Complex.norm_I, one_mul]; exact norm_cpow_half_sq v
  have ht1 : 1 ≤ ‖z‖ := by
    by_contra h; push Not at h
    nlinarith [norm_nonneg z]
  have hp := lemHp_point hf hreal hB0 hB hzim
  have hnG := airyQ_norm_G f hzim
  rw [hzv] at hnG
  have he := airyEnv_pos v
  set t := ‖z‖ with ht
  -- ‖f v‖ = ‖G z‖ e / t
  have h1 : ‖f v‖ = ‖airyQG f z‖ * airyEnv v / t := by
    rw [hnG]; field_simp
  have h2 : ‖airyQG f z‖ ≤ 4 * (2 + Real.exp 4) * B * (1 + ‖v‖) := by rw [← hzn]; exact hp
  have ht0 : 0 < t := by linarith
  have h3 : t ≤ (1 + ‖v‖) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h4 : (1 + ‖v‖) / t ≤ 2 * t := by
    rw [div_le_iff₀ ht0]; nlinarith
  have hK : 0 ≤ 4 * (2 + Real.exp 4) * B := by positivity
  calc ‖f v‖ = ‖airyQG f z‖ * airyEnv v / t := h1
    _ ≤ (4 * (2 + Real.exp 4) * B * (1 + ‖v‖)) * airyEnv v / t := by gcongr
    _ = 4 * (2 + Real.exp 4) * B * ((1 + ‖v‖) / t) * airyEnv v := by ring
    _ ≤ 4 * (2 + Real.exp 4) * B * (2 * t) * airyEnv v := by gcongr
    _ ≤ 4 * (2 + Real.exp 4) * B * (2 * (1 + ‖v‖) ^ (1 / 2 : ℝ)) * airyEnv v := by gcongr
    _ = _ := by ring

/-- On the closed unit disc the envelope is bounded above and below by absolute constants. -/
lemma lemHp_env_bounds {u : ℂ} (hu : ‖u‖ ≤ 1) :
    Real.exp (-(4 / 3)) ≤ airyEnv u ∧ airyEnv u ≤ Real.exp (4 / 3) := by
  have h1 : ‖u ^ (1 / 2 : ℂ)‖ ^ 2 = ‖u‖ := norm_cpow_half_sq u
  have h2 : ‖u ^ (1 / 2 : ℂ)‖ ≤ 1 := by
    set s := ‖u ^ (1 / 2 : ℂ)‖
    have hs0 : 0 ≤ s := norm_nonneg _
    nlinarith
  have h3 : |(u ^ (3 / 2 : ℂ)).re| ≤ 1 := by
    rw [← cpow_half_cube]
    calc |(((u ^ (1 / 2 : ℂ)) ^ 3)).re| ≤ ‖(u ^ (1 / 2 : ℂ)) ^ 3‖ := Complex.abs_re_le_norm _
      _ = ‖u ^ (1 / 2 : ℂ)‖ ^ 3 := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  unfold airyEnv
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- **Lemma H' at `s = 0`, explicit constant.**  For real entire `f` (`f(z̄) = conj f(z)`) such that
`G(z) = z f(-z²) exp((4/3) i z³)` satisfies `∫_ℝ |G(x+iy)| dx ≤ B` for all `y > 0`:
`|f(u)| ≤ C₀ B (1+|u|)^{1/2} e(u)` on `ℂ`, `C₀ = 16 (2 + e⁴) e^{8/3}`. -/
theorem airy_lemHp_explicit {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B)
    (u : ℂ) :
    ‖f u‖ ≤ 16 * (2 + Real.exp 4) * Real.exp (8 / 3) * B * (1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u := by
  have hK : 0 ≤ 8 * (2 + Real.exp 4) * B := by positivity
  have hexp1 : 1 ≤ Real.exp (8 / 3) := Real.one_le_exp (by norm_num)
  have hmono : ∀ v : ℂ, 1 ≤ ‖v‖ → ‖f v‖ ≤
      16 * (2 + Real.exp 4) * Real.exp (8 / 3) * B * (1 + ‖v‖) ^ (1 / 2 : ℝ) * airyEnv v := by
    intro v hv
    refine (lemHp_large hf hreal hB0 hB hv).trans ?_
    have : 0 ≤ (1 + ‖v‖) ^ (1 / 2 : ℝ) * airyEnv v :=
      mul_nonneg (by positivity) (airyEnv_pos v).le
    have hc : 8 * (2 + Real.exp 4) * B ≤ 16 * (2 + Real.exp 4) * Real.exp (8 / 3) * B := by
      have h0 : 0 ≤ (2 + Real.exp 4) * B := by positivity
      nlinarith
    calc 8 * (2 + Real.exp 4) * B * (1 + ‖v‖) ^ (1 / 2 : ℝ) * airyEnv v
        = (8 * (2 + Real.exp 4) * B) * ((1 + ‖v‖) ^ (1 / 2 : ℝ) * airyEnv v) := by ring
      _ ≤ (16 * (2 + Real.exp 4) * Real.exp (8 / 3) * B) *
            ((1 + ‖v‖) ^ (1 / 2 : ℝ) * airyEnv v) := by gcongr
      _ = _ := by ring
  by_cases hu : 1 ≤ ‖u‖
  · exact hmono u hu
  · push Not at hu
    -- maximum modulus on the unit disc
    have hsph : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖f w‖ ≤
        16 * (2 + Real.exp 4) * Real.exp (4 / 3) * B := by
      intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have h1 := lemHp_large hf hreal hB0 hB (v := w) hw.ge
      have h2 := (lemHp_env_bounds (u := w) hw.le).2
      have h3 : (1 + ‖w‖) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [hw, ← Real.sqrt_eq_rpow]
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h0 : 0 ≤ 8 * (2 + Real.exp 4) * B := hK
      have h4 : 0 ≤ (1 + ‖w‖) ^ (1 / 2 : ℝ) := by positivity
      calc ‖f w‖ ≤ 8 * (2 + Real.exp 4) * B * (1 + ‖w‖) ^ (1 / 2 : ℝ) * airyEnv w := h1
        _ ≤ 8 * (2 + Real.exp 4) * B * 2 * Real.exp (4 / 3) := by
            have := mul_le_mul h3 h2 (airyEnv_pos w).le (by norm_num)
            calc _ = 8 * (2 + Real.exp 4) * B * ((1 + ‖w‖) ^ (1 / 2 : ℝ) * airyEnv w) := by ring
              _ ≤ 8 * (2 + Real.exp 4) * B * (2 * Real.exp (4 / 3)) := by gcongr
              _ = _ := by ring
        _ = _ := by ring
    have hmm := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball)
      hf.diffContOnCl hsph (z := u) (by rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using hu.le)
    refine hmm.trans ?_
    have h1 : Real.exp (-(4 / 3)) ≤ airyEnv u := (lemHp_env_bounds hu.le).1
    have h2 : 1 ≤ (1 + ‖u‖) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [norm_nonneg u]) (by norm_num)
    have h5 : Real.exp (4 / 3) * Real.exp (-(4 / 3)) * Real.exp (4 / 3) = Real.exp (4 / 3) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h6 : Real.exp (8 / 3) = Real.exp (4 / 3) * Real.exp (4 / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    have h0 : 0 ≤ 16 * (2 + Real.exp 4) * B := by positivity
    have h7 : Real.exp (4 / 3) ≤ Real.exp (8 / 3) * ((1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u) := by
      have : Real.exp (-(4 / 3)) ≤ (1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u := by
        nlinarith [airyEnv_pos u]
      calc Real.exp (4 / 3) = Real.exp (4 / 3) * Real.exp (-(4 / 3)) * Real.exp (4 / 3) := h5.symm
        _ ≤ Real.exp (4 / 3) * ((1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u) * Real.exp (4 / 3) := by
            gcongr
        _ = Real.exp (8 / 3) * ((1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u) := by rw [h6]; ring
    calc 16 * (2 + Real.exp 4) * Real.exp (4 / 3) * B
        = (16 * (2 + Real.exp 4) * B) * Real.exp (4 / 3) := by ring
      _ ≤ (16 * (2 + Real.exp 4) * B) *
            (Real.exp (8 / 3) * ((1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u)) := by gcongr
      _ = _ := by ring

/-- **Lemma H' (`ap:lemHp`, `CFT/common/airy_poisson.tex`), scope `s = 0`, absolute constant.**
There is an absolute `C > 0` such that for every real entire `f` (`f(z̄) = conj f(z)`) and `B ≥ 0` with
`∫_ℝ |G(x+iy)| dx ≤ B` for all `y > 0`, where `G(z) = z f(-z²) exp((4/3) i z³)` (`airyQG f`),
`‖f u‖ ≤ C B (1+|u|)^{1/2} e(u)` for all `u ∈ ℂ`.  The hypothesis `0 ≤ B` is harmless (`B` bounds a
nonnegative quantity); the general `s > 0` case is not formalised. -/
theorem airy_lemHp :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ}, Differentiable ℂ f →
      (∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) → ∀ {B : ℝ}, 0 ≤ B →
      (∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B) →
      ∀ u : ℂ, ‖f u‖ ≤ C * B * (1 + ‖u‖) ^ (1 / 2 : ℝ) * airyEnv u := by
  refine ⟨16 * (2 + Real.exp 4) * Real.exp (8 / 3), by positivity, ?_⟩
  intro f hf hreal B hB0 hB u
  have := airy_lemHp_explicit hf hreal hB0 hB u
  calc ‖f u‖ ≤ _ := this
    _ = _ := by ring

/-- A real entire function is real on `ℝ`. -/
lemma lemHp_real_on_real {f : ℂ → ℂ} (hreal : ∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z))
    (x : ℝ) : (f (x : ℂ)).im = 0 := by
  have h := hreal (x : ℂ)
  rw [Complex.conj_ofReal] at h
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-- **Lemma H', corollary `f ∈ 𝒢_{1/2}` (`s = 0`).**  In the input form of `airy_sign_uncertainty`
(`‖f u‖ ≤ C (1+‖u‖)^ν airyEnv u` with `0 ≤ C`, `f` real on `ℝ`; entire and `L¹(ℝ)` are the other
hypotheses there): under the Hardy control of `airy_lemHp`, `f` satisfies the class bound with `ν = 1/2`.
So if moreover `f ∈ L¹(ℝ)` then `f ∈ 𝒢_{1/2}`. -/
theorem airy_lemHp_class {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ z : ℂ, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖airyQG f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤ ENNReal.ofReal B) :
    ∃ C ν : ℝ, 0 ≤ C ∧ (∀ u : ℂ, ‖f u‖ ≤ C * (1 + ‖u‖) ^ ν * airyEnv u) ∧
      (∀ x : ℝ, (f (x : ℂ)).im = 0) := by
  refine ⟨16 * (2 + Real.exp 4) * Real.exp (8 / 3) * B, 1 / 2, by positivity, fun u => ?_,
    lemHp_real_on_real hreal⟩
  exact airy_lemHp_explicit hf hreal hB0 hB u

/-- info: 'FormalResearch.Special.airy_lemHp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.Special.airy_lemHp

/-- info: 'FormalResearch.Special.airy_lemHp_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.Special.airy_lemHp_class

end FormalResearch.Special
