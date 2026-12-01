/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingHol
public import FormalResearch.SignUncertainty.FctSplittingResidue
public import FormalResearch.SignUncertainty.FctSplittingSegment
public import FormalResearch.SignUncertainty.FctKernelBandClass
public import FormalResearch.SignUncertainty.FctKernelBandStar

/-!
# The Cauchy splitting integrals `F_±`: holomorphy and the contour shift (`fct:splitting` (2))

Paper I (`constant_terms_five.tex`), proof of `fct:splitting` (2) (`(fct:Fpm-def)`, the paragraph "shifting the contour ... residue `F_-(ζ) - F_+(ζ) = K_sp(ζ,ζ)F(ζ) = F(ζ)`").

Everything here takes as hypotheses only the data of `D_{τ₁}` (`CompData`-type: holomorphic on `S`, continuous and bounded on `S̄`), `c > 0`, and a uniform bound
`‖F(σ+iy)‖ ≤ B` on the contour lines (the consequence of the descent bound `(fct:F-38-bnd)` = `FctDescentStmt`, see `FctSplittingWarp`).

* (`fctKsp_div_le_unif`, in `FctSplittingDescent`): the kernel bound `|K_sp(t,ζ)/(t-ζ)| ≤ K (1+|y|)⁻²` on `Re t = σ`, uniform for `ζ` in a set with `|ζ| ≤ R`, `|ζ+1| ≥ m`, `|Re ζ - σ| ≥ δ`.
* `fctKsp_div_le_horiz`: on horizontal segments `Re t ∈ [3/8, 7/16]`, `|Im t| ≥ Y₀`: `|K_sp/(t-ζ)| ≤ K/|y|²`.
* `fctCauchy_differentiableOn`: `ζ ↦ fctCauchy σ ζ` is holomorphic on any open set of `ζ` with `Re ζ > -1`, `Re ζ ≠ σ`.
* `fctCauchy_shift`: **`F_-^{7/16}(ζ) - F_+^{3/8}(ζ) = F(ζ)` for `3/8 < Re ζ < 7/16`** (rectangle residue `rectInt_residue`, horizontal sides `→ 0`), and
  `fctCauchy_shift_left`: the two contours agree for `0 < Re ζ < 3/8` (Cauchy's theorem).

Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter

open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD
namespace FormalResearch.SignUncertainty

/-- **Horizontal kernel bound**: for `Re t = x ∈ [3/8, 7/16]` and `|Im t| = |y| ≥ Y₀`, `|K_sp(t,ζ)/(t-ζ)| ≤ K/y²`. -/
lemma fctKsp_div_le_horiz (ζ : ℂ) :
    ∃ K Y0 : ℝ, 0 ≤ K ∧ 1 ≤ Y0 ∧ ∀ x y : ℝ, 3 / 8 ≤ x → x ≤ 7 / 16 → Y0 ≤ |y| →
      ‖fctKsp ((x : ℂ) + y * Complex.I) ζ / ((x : ℂ) + y * Complex.I - ζ)‖ ≤ K / y ^ 2 := by
  refine ⟨18 * ‖ζ‖ ^ 3 * (‖ζ + 1‖⁻¹) ^ 2, 2 * |ζ.im| + 1, by positivity, by linarith [abs_nonneg ζ.im], fun x y hx hx' hy => ?_⟩
  set t : ℂ := (x : ℂ) + y * Complex.I with ht
  have hy1 : 1 ≤ |y| := by linarith [abs_nonneg ζ.im]
  have hypos : 0 < |y| := by linarith
  have h1 : |y| ≤ ‖t‖ := by simpa [ht] using Complex.abs_im_le_norm t
  have h2 : ‖t + 1‖ ≤ 3 * |y| := by
    have : t + 1 = ((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by rw [ht]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
    linarith
  have h3 : |y| / 2 ≤ ‖t - ζ‖ := by
    have := Complex.abs_im_le_norm (t - ζ)
    have him : (t - ζ).im = y - ζ.im := by simp [ht]
    rw [him] at this
    have h4 : |y| - |ζ.im| ≤ |y - ζ.im| := by
      have := abs_sub_abs_le_abs_sub y ζ.im; linarith
    linarith
  have htpos : 0 < ‖t‖ := hypos.trans_le h1
  have hts : 0 < ‖t - ζ‖ := by linarith
  set a := ‖ζ + 1‖⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  have key : ‖fctKsp t ζ / (t - ζ)‖ = ‖ζ‖ ^ 3 / ‖t‖ ^ 3 * (‖t + 1‖ * a) ^ 2 / ‖t - ζ‖ := by
    simp only [fctKsp, norm_div, norm_pow, norm_mul, ha]; ring
  rw [key]
  have e1 : |y| ^ 3 ≤ ‖t‖ ^ 3 := pow_le_pow_left₀ hypos.le h1 3
  have e2 : ‖t + 1‖ ^ 2 ≤ (3 * |y|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hnum : ‖ζ‖ ^ 3 / ‖t‖ ^ 3 * (‖t + 1‖ * a) ^ 2 ≤ ‖ζ‖ ^ 3 / |y| ^ 3 * ((3 * |y|) * a) ^ 2 := by
    rw [mul_pow, mul_pow]
    gcongr
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  calc ‖ζ‖ ^ 3 / ‖t‖ ^ 3 * (‖t + 1‖ * a) ^ 2 / ‖t - ζ‖
      ≤ (‖ζ‖ ^ 3 / |y| ^ 3 * ((3 * |y|) * a) ^ 2) / (|y| / 2) := by
        apply div_le_div₀ (by positivity) hnum (by positivity) h3
    _ = 18 * ‖ζ‖ ^ 3 * a ^ 2 / y ^ 2 := by rw [hy2]; field_simp; ring

lemma fctKsp_diag {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ζ + 1 ≠ 0) : fctKsp ζ ζ = 1 := by
  unfold fctKsp
  rw [div_self h0, div_self h1]; norm_num

lemma fctKsp_differentiableOn (ζ : ℂ) : DifferentiableOn ℂ (fun t : ℂ => fctKsp t ζ) {t : ℂ | 0 < t.re} := by
  intro t ht
  have ht0 : t ≠ 0 := fun h => by rw [h] at ht; simp at ht
  unfold fctKsp
  refine DifferentiableAt.differentiableWithinAt ?_
  fun_prop (disch := exact ht0)

/-- The rectangle `[3/8, 7/16] × [-Y, Y]` lies in the band `0 < Re < 1/2`. -/
lemma rectSet_band_subset (Y : ℝ) : rectSet (3 / 8) (7 / 16) (-Y) Y ⊆ {t : ℂ | 0 < t.re ∧ t.re < 1 / 2} := by
  intro t ht
  have := ht.1
  rw [Set.uIcc_of_le (by norm_num)] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Measurability of `F` along a vertical line `Re t = σ`, `0 < σ < 1`** (so that the Cauchy integrands of `(fct:Fpm-def)` are measurable): the
segment integral `ζ ↦ ∫₀¹ f(sζ) ds` is measurable (parametric integral of the measurable extension of `f` by `0`), and `K₀`, `D_{τ₁}`, `H_*/G_ε` are continuous. -/
lemma fctFint_line_measurableK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α σ : ℝ} (hc : 0 < c) (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Measurable (fun y : ℝ => fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)) := by
  set R : Set ℂ := {t : ℂ | 0 ≤ t.re ∧ t.re < 1 ∧ t ≠ 0} with hR
  have hRm : MeasurableSet R := by
    have h1 : MeasurableSet {t : ℂ | 0 ≤ t.re} := measurableSet_le (measurable_const : Measurable fun _ : ℂ => (0 : ℝ)) Complex.measurable_re
    have h2 : MeasurableSet {t : ℂ | t.re < 1} := measurableSet_lt Complex.measurable_re (measurable_const : Measurable fun _ : ℂ => (1 : ℝ))
    have h3 : MeasurableSet {t : ℂ | t ≠ 0} := (measurableSet_singleton (0 : ℂ)).compl
    exact h1.inter (h2.inter h3)
  classical
  set fext : ℂ → ℂ := R.piecewise (fctWarpKAK kind K4 ε c L1 α) (fun _ => 0) with hfext
  have hfm : Measurable fext :=
    (fctWarpKAK_continuousOn kind hc hDc (KernelBandFacts.cont ε)).measurable_piecewise continuousOn_const hRm
  have hΦ : StronglyMeasurable (fun ζ : ℂ => ∫ s in Ioc (0 : ℝ) 1, fext ((s : ℂ) * ζ)) := by
    refine StronglyMeasurable.integral_prod_right (f := fun (ζ : ℂ) (s : ℝ) => fext ((s : ℂ) * ζ)) ?_
    exact (hfm.comp (by fun_prop : Measurable fun p : ℂ × ℝ => (p.2 : ℂ) * p.1)).stronglyMeasurable
  set line : ℝ → ℂ := fun y => (σ : ℂ) + y * Complex.I with hline
  have hlc : Continuous line := by fun_prop
  have hlre : ∀ y, (line y).re = σ := fun y => by simp [hline]
  have hlne : ∀ y, line y ≠ 0 := fun y h => by
    have := congrArg Complex.re h; rw [hlre] at this; simp at this; linarith
  have hlS : ∀ y, line y ∈ edgeStrip := fun y => by
    show |(line y).re| < 1
    rw [hlre, abs_lt]; constructor <;> linarith
  have hlC : ∀ y, line y ∈ closedStrip := fun y => ⟨by rw [hlre]; linarith, by rw [hlre]; linarith⟩
  have hK0 : Continuous fun y => mellinK0 c (line y) (fctXi1 L1) :=
    ((differentiableOn_mellinK0 hc _).continuousOn).comp_continuous hlc hlS
  have hD : Continuous fun y => fctDcompAtK kind K4 c α (line y) := hDc.comp_continuous hlc hlC
  have hH : Continuous fun y => ctHGk kind ε (line y) := by
    refine (KernelBandFacts.cont ε).comp_continuous hlc fun y => ⟨hlC y, hlne y, fun h => ?_⟩
    have := congrArg Complex.re h; rw [hlre] at this; simp at this; linarith
  have hΦl : Measurable fun y : ℝ => ∫ s in Ioc (0 : ℝ) 1, fext ((s : ℂ) * line y) := hΦ.measurable.comp hlc.measurable
  have hI : ∀ y : ℝ, (∫ s in (0 : ℝ)..1, fctWarpKAK kind K4 ε c L1 α ((s : ℂ) * line y)) =
      ∫ s in Ioc (0 : ℝ) 1, fext ((s : ℂ) * line y) := by
    intro y
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)) fun s hs => ?_
    have hmem : (s : ℂ) * line y ∈ R := by
      refine ⟨?_, ?_, mul_ne_zero (by exact_mod_cast hs.1.ne') (hlne y)⟩
      · have : ((s : ℂ) * line y).re = s * σ := by simp [hline]
        rw [this]; nlinarith [hs.1]
      · have : ((s : ℂ) * line y).re = s * σ := by simp [hline]
        rw [this]; nlinarith [hs.1, hs.2]
    simp only [hfext, Set.piecewise_eq_of_mem _ _ _ hmem]
  have heq : (fun y : ℝ => fctFintK kind K4 ε c L1 α (line y)) = fun y =>
      (c : ℂ) * ((mellinK0 c (line y) (fctXi1 L1))⁻¹ * (line y * ∫ s in Ioc (0 : ℝ) 1, fext ((s : ℂ) * line y))) /
        (fctDcompAtK kind K4 c α (line y) * ctHGk kind ε (line y)) - 1 := by
    funext y
    unfold fctFintK fctPhiCK fctPsiK
    rw [← hI y]
    rfl
  show Measurable (fun y : ℝ => fctFintK kind K4 ε c L1 α (line y))
  rw [heq]
  exact (((measurable_const.mul (hK0.measurable.inv.mul ((hlc.measurable).mul hΦl))).div (hD.measurable.mul hH.measurable))).sub measurable_const

/-- **Measurability of the Cauchy integrand in `y`** (`0 < σ < 1`, any `ζ`). -/
lemma fctCauchyIntegrand_measurableK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α σ : ℝ} (hc : 0 < c)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip) (hσ0 : 0 < σ) (hσ1 : σ < 1) (ζ : ℂ) :
    Measurable (fctCauchyIntegrandK kind K4 ε c L1 α σ ζ) := by
  have hFm := fctFint_line_measurableK kind (ε := ε) (L1 := L1) (α := α) hc hDc hσ0 hσ1
  unfold fctCauchyIntegrandK fctKsp
  exact ((((by fun_prop : Measurable fun y : ℝ => (ζ / ((σ : ℂ) + y * Complex.I)) ^ 3).mul
    (by fun_prop : Measurable fun y : ℝ => (((σ : ℂ) + y * Complex.I + 1) / (ζ + 1)) ^ 2)).mul hFm).div
    (by fun_prop : Measurable fun y : ℝ => (σ : ℂ) + y * Complex.I - ζ))

/-- **The Cauchy integrand of `(fct:Fpm-def)` is integrable on `Re t = σ`** (`3/8 ≤ σ ≤ 7/16`, `Re ζ ≠ σ`) when `F` is bounded there. -/
lemma fctCauchyIntegrand_integrableK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α σ : ℝ} (hc : 0 < c) (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hσ : 3 / 8 ≤ σ) (hσ' : σ ≤ 7 / 16) {ζ : ℂ} (hd : ζ.re ≠ σ) {B : ℝ}
    (hF : ∀ y : ℝ, ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B) :
    Integrable (fctCauchyIntegrandK kind K4 ε c L1 α σ ζ) := by
  obtain ⟨K, hK0, hK⟩ := fctKsp_div_le hσ hσ' hd
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF 0)
  have hm := fctCauchyIntegrand_measurableK kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDc (by linarith : 0 < σ) (by linarith : σ < 1) ζ
  refine Integrable.mono' (integrable_inv_one_add_abs_sq.const_mul (K * B)) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  unfold fctCauchyIntegrandK
  rw [mul_div_right_comm, norm_mul]
  calc _ ≤ (K / (1 + |y|) ^ 2) * B := mul_le_mul (hK y) (hF y) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Holomorphy of the Cauchy integral `ζ ↦ fctCauchy σ ζ`** in `ζ`, on any open set with `Re ζ > -1` and `Re ζ ≠ σ` (`3/8 ≤ σ ≤ 7/16`),
when `‖F(σ+iy)‖ ≤ B` on the contour (`(fct:Fpm-def)`: `F_±` holomorphic).  Parameter integral with the dominating function `K B (1+|y|)⁻²`. -/
theorem fctCauchy_differentiableOnK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α σ B : ℝ} (hc : 0 < c)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip) (hσ : 3 / 8 ≤ σ) (hσ' : σ ≤ 7 / 16)
    (hF : ∀ y : ℝ, ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {U : Set ℂ} (hU : IsOpen U) (hUσ : ∀ w ∈ U, -1 < w.re ∧ w.re ≠ σ) :
    DifferentiableOn ℂ (fctCauchyK kind K4 ε c L1 α σ) U := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF 0)
  unfold fctCauchyK
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_integral_param (μ := volume) (Φ := fun w y => fctCauchyIntegrandK kind K4 ε c L1 α σ w y) hU
    (fun w _ => (fctCauchyIntegrand_measurableK kind hc hDc (by linarith) (by linarith) w).aestronglyMeasurable) ?_ ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    intro w hw
    have hre := hUσ w hw
    set t : ℂ := (σ : ℂ) + y * Complex.I with ht
    have htre : t.re = σ := by simp [ht]
    have ht0 : t ≠ 0 := fun h => by rw [h] at htre; simp at htre; linarith
    have hw1 : w + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hre.1]
    have htw : t - w ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [Complex.sub_re, htre] at this; simp at this; exact hre.2 (by linarith)
    unfold fctCauchyIntegrandK fctKsp
    have : DifferentiableAt ℂ (fun w : ℂ => (w / t) ^ 3 * ((t + 1) / (w + 1)) ^ 2 * fctFintK kind K4 ε c L1 α t / (t - w)) w := by
      refine DifferentiableAt.div ?_ (by fun_prop) htw
      refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) (differentiableAt_const _)
      · fun_prop (disch := exact ht0)
      · have h5 : DifferentiableAt ℂ (fun w : ℂ => (t + 1) / (w + 1)) w :=
          (differentiableAt_const _).div (by fun_prop) hw1
        exact h5.fun_pow 2
    exact this.differentiableWithinAt
  · intro w0 hw0
    obtain ⟨hre0, hne0⟩ := hUσ w0 hw0
    set δ0 : ℝ := |w0.re - σ| with hδ0
    have hδ0pos : 0 < δ0 := abs_pos.mpr (sub_ne_zero.mpr hne0)
    set r : ℝ := min (min 1 (δ0 / 2)) ((1 + w0.re) / 2) with hr
    have hrpos : 0 < r := lt_min (lt_min one_pos (by positivity)) (by linarith)
    obtain ⟨K, hK0, hK⟩ := fctKsp_div_le_unif hσ hσ' (R := ‖w0‖ + 1) (m := (1 + w0.re) / 2) (δ := δ0 / 2) (by positivity) (by linarith) (by positivity)
    refine ⟨r, hrpos, fun y => K / (1 + |y|) ^ 2 * B, (integrable_inv_one_add_abs_sq.const_mul (K * B)).congr
      (Filter.Eventually.of_forall fun y => by ring), Filter.Eventually.of_forall fun y w hw => ?_⟩
    have hwd : ‖w - w0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hr2 : r ≤ δ0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hr3 : r ≤ (1 + w0.re) / 2 := min_le_right _ _
    have hwre : |w.re - w0.re| ≤ ‖w - w0‖ := by simpa using Complex.abs_re_le_norm (w - w0)
    have h1 : ‖w‖ ≤ ‖w0‖ + 1 := by
      calc ‖w‖ = ‖w0 + (w - w0)‖ := by ring_nf
        _ ≤ ‖w0‖ + ‖w - w0‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h2 : (1 + w0.re) / 2 ≤ ‖w + 1‖ := by
      have hwre' : (w0.re - 1) / 2 ≤ w.re := by
        have := (abs_le.mp (hwre.trans hwd.le)).1; linarith
      have := Complex.re_le_norm (w + 1)
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    have h3 : δ0 / 2 ≤ |w.re - σ| := by
      have := abs_sub_abs_le_abs_sub (w0.re - σ) (w.re - σ)
      have h5 : |(w0.re - σ) - (w.re - σ)| = |w.re - w0.re| := by rw [abs_sub_comm]; ring_nf
      rw [h5] at this
      linarith
    have hk := hK w h1 h2 h3 y
    unfold fctCauchyIntegrandK
    rw [mul_div_right_comm, norm_mul]
    exact mul_le_mul hk (hF y) (norm_nonneg _) (by positivity)

/-- The horizontal sides of the rectangle contribute `→ 0` (`F` bounded by `B`, kernel `O(y⁻²)`). -/
lemma horiz_tendstoK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α B : ℝ} (ζ : ℂ) {yf : ℝ → ℝ} (hyf : Tendsto (fun Y => |yf Y|) atTop atTop)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B) :
    Tendsto (fun Y => ∫ x : ℝ in (3 / 8 : ℝ)..(7 / 16 : ℝ),
      fctKsp ((x : ℂ) + (yf Y : ℝ) * Complex.I) ζ * fctFintK kind K4 ε c L1 α ((x : ℂ) + (yf Y : ℝ) * Complex.I) /
        ((x : ℂ) + (yf Y : ℝ) * Complex.I - ζ)) atTop (𝓝 0) := by
  obtain ⟨K, Y0, hK0, hY0, hK⟩ := fctKsp_div_le_horiz ζ
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF (3 / 8) 0 le_rfl (by norm_num))
  have hlim : Tendsto (fun Y => K * B / (yf Y) ^ 2 * (1 / 16)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Y => (yf Y) ^ 2) atTop atTop := by
      have := (tendsto_pow_atTop (n := 2) (by norm_num)).comp hyf
      refine this.congr fun Y => ?_
      simp [sq_abs]
    have := (tendsto_const_nhds (x := K * B)).div_atTop h1
    simpa using this.mul_const (1 / 16 : ℝ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hyf.eventually_ge_atTop Y0] with Y hY
  have hy2 : 0 < (yf Y) ^ 2 := by
    have : 0 < |yf Y| := by linarith
    have := pow_pos this 2
    rwa [sq_abs] at this
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * B / (yf Y) ^ 2) fun x hx => ?_).trans ?_
  · rw [Set.uIoc_of_le (by norm_num)] at hx
    set t : ℂ := (x : ℂ) + (yf Y : ℝ) * Complex.I
    rw [mul_div_right_comm, norm_mul]
    calc _ ≤ K / (yf Y) ^ 2 * B :=
          mul_le_mul (hK x (yf Y) hx.1.le hx.2 hY) (hF x (yf Y) hx.1.le hx.2) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_of_nonneg (by norm_num)]
    apply le_of_eq; norm_num

/-- **The rectangle integral computes `F_-^{7/16} - F_+^{3/8}`**: if the boundary integrals of `K_sp F/(t-ζ)` over `[3/8, 7/16] × [-Y, Y]` are eventually `V`, then
`V = 2πi (fctCauchy (7/16) ζ - fctCauchy (3/8) ζ)` (`Re ζ ∉ {3/8, 7/16}`; the sides `Re t = σ` give `i ∫ = 2πi · C_σ`, the horizontal sides tend to `0`). -/
theorem fctCauchy_rect_limitK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {ζ : ℂ} (hζ7 : ζ.re ≠ 7 / 16) (hζ3 : ζ.re ≠ 3 / 8) {V : ℂ}
    (hV : ∀ᶠ Y : ℝ in atTop,
      rectInt (fun t => fctKsp t ζ * fctFintK kind K4 ε c L1 α t / (t - ζ)) (3 / 8) (7 / 16) (-Y) Y = V) :
    V = 2 * π * Complex.I * (fctCauchyK kind K4 ε c L1 α (7 / 16) ζ - fctCauchyK kind K4 ε c L1 α (3 / 8) ζ) := by
  have hI7 := fctCauchyIntegrand_integrableK kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) (σ := 7 / 16) hc hDc
    (by norm_num) le_rfl hζ7 (fun y => hF _ y (by norm_num) le_rfl)
  have hI3 := fctCauchyIntegrand_integrableK kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) (σ := 3 / 8) hc hDc
    le_rfl (by norm_num) hζ3 (fun y => hF _ y le_rfl (by norm_num))
  have hR := intervalIntegral_tendsto_integral hI7 tendsto_neg_atTop_atBot tendsto_id
  have hL := intervalIntegral_tendsto_integral hI3 tendsto_neg_atTop_atBot tendsto_id
  have habs : Tendsto (fun Y : ℝ => |Y|) atTop atTop :=
    (tendsto_id (α := ℝ)).congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY; simp [abs_of_nonneg hY])
  have hbot := horiz_tendstoK kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) (B := B) ζ (yf := fun Y => -Y)
    (by simpa [abs_neg] using habs) hF
  have htop := horiz_tendstoK kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) (B := B) ζ (yf := fun Y => Y) habs hF
  have hlim : Tendsto (fun Y : ℝ => rectInt (fun t => fctKsp t ζ * fctFintK kind K4 ε c L1 α t / (t - ζ)) (3 / 8) (7 / 16) (-Y) Y)
      atTop (𝓝 (0 - 0 + Complex.I * (∫ y : ℝ, fctCauchyIntegrandK kind K4 ε c L1 α (7 / 16) ζ y) -
        Complex.I * (∫ y : ℝ, fctCauchyIntegrandK kind K4 ε c L1 α (3 / 8) ζ y))) := by
    unfold rectInt
    exact ((hbot.sub htop).add (tendsto_const_nhds.mul hR)).sub (tendsto_const_nhds.mul hL)
  have hV' : Tendsto (fun Y : ℝ => rectInt (fun t => fctKsp t ζ * fctFintK kind K4 ε c L1 α t / (t - ζ)) (3 / 8) (7 / 16) (-Y) Y)
      atTop (𝓝 V) := tendsto_const_nhds.congr' (hV.mono fun Y h => h.symm)
  rw [tendsto_nhds_unique hV' hlim]
  unfold fctCauchyK
  have h2π : (2 * π : ℂ) * (((1 / (2 * π) : ℝ) : ℂ)) = 1 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp
  linear_combination (-(Complex.I * (∫ y : ℝ, fctCauchyIntegrandK kind K4 ε c L1 α (7 / 16) ζ y) -
    Complex.I * (∫ y : ℝ, fctCauchyIntegrandK kind K4 ε c L1 α (3 / 8) ζ y))) * h2π


/-- **The contour shift** (`fct:splitting` (2)): for `3/8 < Re ζ < 7/16`,
`F_-^{7/16}(ζ) - F_+^{3/8}(ζ) = K_sp(ζ,ζ) F(ζ) = F(ζ)` (rectangle residue; `F` holomorphic on the band, horizontal sides `→ 0`). -/
theorem fctCauchy_shiftK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {ζ : ℂ} (h0 : 3 / 8 < ζ.re) (h1 : ζ.re < 7 / 16) :
    fctCauchyK kind K4 ε c L1 α (7 / 16) ζ - fctCauchyK kind K4 ε c L1 α (3 / 8) ζ = fctFintK kind K4 ε c L1 α ζ := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h] at h0; simp at h0; linarith
  have hζ1 : ζ + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hband : IsOpen {t : ℂ | 0 < t.re ∧ t.re < 1 / 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hhol : DifferentiableOn ℂ (fun t : ℂ => fctKsp t ζ * fctFintK kind K4 ε c L1 α t) {t : ℂ | 0 < t.re ∧ t.re < 1 / 2} :=
    ((fctKsp_differentiableOn ζ).mono (fun t (ht : t ∈ {t : ℂ | 0 < t.re ∧ t.re < 1 / 2}) => ht.1)).mul (fctFintK_differentiableOn_band kind hc hDh hDc hDb (KernelBandFacts.diff ε) (KernelBandFacts.cont ε) (kernelBand_hHb kind ε) (fun ζ h0 h1 => KernelBandFacts.ne_band ε h0 h1))
  have hres : ∀ᶠ Y : ℝ in atTop, rectInt (fun t => fctKsp t ζ * fctFintK kind K4 ε c L1 α t / (t - ζ)) (3 / 8) (7 / 16) (-Y) Y =
      2 * π * Complex.I * fctFintK kind K4 ε c L1 α ζ := by
    filter_upwards [eventually_gt_atTop |ζ.im|] with Y hY
    have hy := abs_lt.mp hY
    have := rectInt_residue (h := fun t : ℂ => fctKsp t ζ * fctFintK kind K4 ε c L1 α t) (ζ := ζ) hband hhol
      (rectSet_band_subset Y) h0 h1 (by linarith) (by linarith)
    rw [this, fctKsp_diag hζ0 hζ1, one_mul]
  have := fctCauchy_rect_limitK kind hc hDc hF (by linarith) (by linarith) hres
  have h2π : (2 * π * Complex.I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this]
  exact (mul_left_cancel₀ h2π this).symm

/-- **The two contours agree to the left of `Re t = 3/8`**: for `0 < Re ζ < 3/8`, `F_-^{7/16}(ζ) = F_-^{3/8}(ζ)` (Cauchy's theorem on the rectangle). -/
theorem fctCauchy_shift_leftK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {ζ : ℂ} (h1 : ζ.re < 3 / 8) :
    fctCauchyK kind K4 ε c L1 α (7 / 16) ζ = fctCauchyK kind K4 ε c L1 α (3 / 8) ζ := by
  have hhol : DifferentiableOn ℂ (fun t : ℂ => fctKsp t ζ * fctFintK kind K4 ε c L1 α t) {t : ℂ | 0 < t.re ∧ t.re < 1 / 2} :=
    ((fctKsp_differentiableOn ζ).mono (fun t (ht : t ∈ {t : ℂ | 0 < t.re ∧ t.re < 1 / 2}) => ht.1)).mul (fctFintK_differentiableOn_band kind hc hDh hDc hDb (KernelBandFacts.diff ε) (KernelBandFacts.cont ε) (kernelBand_hHb kind ε) (fun ζ h0 h1 => KernelBandFacts.ne_band ε h0 h1))
  have hres : ∀ᶠ Y : ℝ in atTop, rectInt (fun t => fctKsp t ζ * fctFintK kind K4 ε c L1 α t / (t - ζ)) (3 / 8) (7 / 16) (-Y) Y = 0 :=
    Filter.Eventually.of_forall fun Y => by
      refine rectInt_eq_zero_of_not_mem (h := fun t : ℂ => fctKsp t ζ * fctFintK kind K4 ε c L1 α t) hhol
        (rectSet_band_subset Y) fun hζ => ?_
      have := hζ.1
      rw [Set.uIcc_of_le (by norm_num)] at this
      linarith [this.1]
  have := fctCauchy_rect_limitK kind hc hDc hF (by linarith) (by linarith) hres
  have h2π : (2 * π * Complex.I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this]
  have h3 := mul_eq_zero.mp this.symm
  rcases h3 with h3 | h3
  · exact absurd h3 h2π
  · exact sub_eq_zero.mp h3




/-- **The Cauchy integral near `ζ = 0` is `O(|ζ|³)`** (the factor `ζ³` of `K_sp`): for `3/8 ≤ σ ≤ 7/16`, `K ≥ 0` (depending only on `σ`) with
`‖C_σ(ζ)‖ ≤ K B ‖ζ‖³` for `‖ζ‖ ≤ 1/4` whenever `|F(σ+iy)| ≤ B` for all `y`. -/
lemma fctCauchy_norm_le_cubicK (kind : StripKernelChoice) [KernelBandFacts kind] {σ : ℝ} (hσ : 3 / 8 ≤ σ) (hσ' : σ ≤ 7 / 16) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ K4 ε c L1 α B : ℝ, 0 ≤ B →
      (∀ y : ℝ, ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B) → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 →
        ‖fctCauchyK kind K4 ε c L1 α σ ζ‖ ≤ K * B * ‖ζ‖ ^ 3 := by
  obtain ⟨K, hK0, hK⟩ := fctKsp_div_le_unif_cubic hσ hσ' (R := 1 / 4) (m := 3 / 4) (δ := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(1 / (2 * π)) * K * ∫ y : ℝ, 1 / (1 + |y|) ^ 2, ?_, fun K4 ε c L1 α B hB hF ζ hζ => ?_⟩
  · have : 0 ≤ ∫ y : ℝ, 1 / (1 + |y|) ^ 2 := integral_nonneg fun y => by positivity
    positivity
  have h1 : (3 / 4 : ℝ) ≤ ‖ζ + 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ζ)
    simp only [norm_neg, norm_one, sub_neg_eq_add, add_comm] at this
    linarith
  have h2 : (1 / 8 : ℝ) ≤ |ζ.re - σ| := by
    have : ζ.re ≤ 1 / 4 := (Complex.re_le_norm ζ).trans hζ
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  unfold fctCauchyK
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ y : ℝ, fctCauchyIntegrandK kind K4 ε c L1 α σ ζ y‖ ≤ ∫ y : ℝ, K * B * ‖ζ‖ ^ 3 * (1 / (1 + |y|) ^ 2) := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_abs_sq.const_mul (K * B * ‖ζ‖ ^ 3)) (Filter.Eventually.of_forall fun y => ?_)
    unfold fctCauchyIntegrandK
    rw [mul_div_right_comm, norm_mul]
    calc _ ≤ (K * ‖ζ‖ ^ 3 / (1 + |y|) ^ 2) * B := by
          exact mul_le_mul (hK ζ hζ h1 h2 y) (hF y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [integral_const_mul] at hint
  calc 1 / (2 * π) * ‖∫ y : ℝ, fctCauchyIntegrandK kind K4 ε c L1 α σ ζ y‖
      ≤ 1 / (2 * π) * (K * B * ‖ζ‖ ^ 3 * ∫ y : ℝ, 1 / (1 + |y|) ^ 2) := by gcongr
    _ = _ := by ring
/-- **Holomorphy of the Cauchy integral `ζ ↦ fctCauchy σ ζ`** in `ζ`, on any open set with `Re ζ > -1` and `Re ζ ≠ σ` (`3/8 ≤ σ ≤ 7/16`),
when `‖F(σ+iy)‖ ≤ B` on the contour (`(fct:Fpm-def)`: `F_±` holomorphic).  Parameter integral with the dominating function `K B (1+|y|)⁻²`. -/
theorem fctCauchy_differentiableOn {K4 ε c L1 α σ B : ℝ} (hc : 0 < c)
    (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip) (hσ : 3 / 8 ≤ σ) (hσ' : σ ≤ 7 / 16)
    (hF : ∀ y : ℝ, ‖fctFint K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {U : Set ℂ} (hU : IsOpen U) (hUσ : ∀ w ∈ U, -1 < w.re ∧ w.re ≠ σ) :
    DifferentiableOn ℂ (fctCauchy K4 ε c L1 α σ) U :=
  fctCauchy_differentiableOnK .star hc hDc hσ hσ' hF hU hUσ

/-- The horizontal sides of the rectangle contribute `→ 0` (`F` bounded by `B`, kernel `O(y⁻²)`). -/
lemma horiz_tendsto {K4 ε c L1 α B : ℝ} (ζ : ℂ) {yf : ℝ → ℝ} (hyf : Tendsto (fun Y => |yf Y|) atTop atTop)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFint K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B) :
    Tendsto (fun Y => ∫ x : ℝ in (3 / 8 : ℝ)..(7 / 16 : ℝ),
      fctKsp ((x : ℂ) + (yf Y : ℝ) * Complex.I) ζ * fctFint K4 ε c L1 α ((x : ℂ) + (yf Y : ℝ) * Complex.I) /
        ((x : ℂ) + (yf Y : ℝ) * Complex.I - ζ)) atTop (𝓝 0) :=
  horiz_tendstoK .star ζ hyf hF

/-- **The rectangle integral computes `F_-^{7/16} - F_+^{3/8}`**: if the boundary integrals of `K_sp F/(t-ζ)` over `[3/8, 7/16] × [-Y, Y]` are eventually `V`, then
`V = 2πi (fctCauchy (7/16) ζ - fctCauchy (3/8) ζ)` (`Re ζ ∉ {3/8, 7/16}`; the sides `Re t = σ` give `i ∫ = 2πi · C_σ`, the horizontal sides tend to `0`). -/
theorem fctCauchy_rect_limit {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFint K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {ζ : ℂ} (hζ7 : ζ.re ≠ 7 / 16) (hζ3 : ζ.re ≠ 3 / 8) {V : ℂ}
    (hV : ∀ᶠ Y : ℝ in atTop,
      rectInt (fun t => fctKsp t ζ * fctFint K4 ε c L1 α t / (t - ζ)) (3 / 8) (7 / 16) (-Y) Y = V) :
    V = 2 * π * Complex.I * (fctCauchy K4 ε c L1 α (7 / 16) ζ - fctCauchy K4 ε c L1 α (3 / 8) ζ) :=
  fctCauchy_rect_limitK .star hc hDc hF hζ7 hζ3 hV

/-- **The contour shift** (`fct:splitting` (2)): for `3/8 < Re ζ < 7/16`,
`F_-^{7/16}(ζ) - F_+^{3/8}(ζ) = K_sp(ζ,ζ) F(ζ) = F(ζ)` (rectangle residue; `F` holomorphic on the band, horizontal sides `→ 0`). -/
theorem fctCauchy_shift {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAt K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFint K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {ζ : ℂ} (h0 : 3 / 8 < ζ.re) (h1 : ζ.re < 7 / 16) :
    fctCauchy K4 ε c L1 α (7 / 16) ζ - fctCauchy K4 ε c L1 α (3 / 8) ζ = fctFint K4 ε c L1 α ζ :=
  fctCauchy_shiftK .star hc hDh hDc hDb hF h0 h1

/-- **The two contours agree to the left of `Re t = 3/8`**: for `0 < Re ζ < 3/8`, `F_-^{7/16}(ζ) = F_-^{3/8}(ζ)` (Cauchy's theorem on the rectangle). -/
theorem fctCauchy_shift_left {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAt K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFint K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    {ζ : ℂ} (h1 : ζ.re < 3 / 8) :
    fctCauchy K4 ε c L1 α (7 / 16) ζ = fctCauchy K4 ε c L1 α (3 / 8) ζ :=
  fctCauchy_shift_leftK .star hc hDh hDc hDb hF h1

/-- info: 'FormalResearch.SignUncertainty.fctCauchy_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctCauchy_differentiableOn

/-- info: 'FormalResearch.SignUncertainty.fctCauchy_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctCauchy_shift

/-- info: 'FormalResearch.SignUncertainty.fctCauchy_shift_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctCauchy_shift_left


end FormalResearch.SignUncertainty
