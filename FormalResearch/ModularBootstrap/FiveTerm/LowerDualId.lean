module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualIdRight
public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualAsymp

/-!
# General-Weight and Virasoro Cauchy Dual Identity (`cts:dual-id`, `ctu:five` lower half)

Unwraps the `η = 0` Cauchy strip identity `gwDual_contour_eq` (`GeneralWeight.LeadingDualId`)
together with the two-term Cardy weight expansion `cardyLeading_sub_cardyV_three_term`
(`ctu:weight`, `LowerDualAsymp`) and the two-term edge Hankel expansion
`generalWeight_edge_hankel_two` (`ctu:strip` (2), `LowerDualAsymp`) into the unconditional
general-weight Cauchy dual identity `fixedWeight_dual_id` (`cts:dual-id`, `ctu:main` Step 0):

For any `prob : FixedWeightProblem`, `c ≥ c₀`, `ε ∈ (0, 1/2)`, and nonzero
`g ∈ TestClass prob (c/12)`:

  `∫_{t(ξ_*)}^∞ (g(t) V_{w,Q}(t) / M[g]) (1 - ω^{(w,Q)}(x) / c) W̃_ε(y) sin(θ̃_ε^{(w,Q)}(y) - 2π c N(x)) dt`
  `+ ∫_{t(ξ_*/2)}^∞ (g(t') V_{w,Q}(t') / M[g]) [(1 - ω^{(w,Q)}(x') / c) K_{edge}^{ε,(w,Q)}(x'; c)`
  `  - (3 (4p² - 1) / (16π x' c)) K_{edge,1}^{ε,(w,Q)}(x'; c)] dt'`
  `= O_{w,Q}(c^{-2} + c^{-3/2} log(2/ε))`,

where `p = prob.w - 1`, `x = √(3 t / c)`, `x' = √(3 t' / c)`, `y = lowerY x`, and
`ω^{(w,Q)}(x) = V₁^{(w,Q)}(x) / Q(e^{-4π x}) = gwOmega prob x`.

Main exports:
* `fixedWeightDualW`: the `ε = c⁻²` edge kernel combination for `(prob, c, t)`.
* `fixedWeight_dual_left_integral_eq`, `fixedWeight_dual_right_integral_eq`: left- and right-edge
  `O(M[g] / c²)` and `O(M[g] c^{-3/2} log(2/ε))` reductions of `gwDualPsi`.
* `fixedWeight_dual_id_unnorm`, `fixedWeight_dual_id`, `fixedWeight_dual_id_eps`: general-weight
  Cauchy dual identity (unnormalized, normalized, and specialized to `ε = c⁻²`).
* `lowerDualPsi_right_integral_eq`, `virasoro_dual_id_unnorm`, `virasoro_dual_id`: exact
  Virasoro specializations re-derived directly from the general-weight theorems.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Integration
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

noncomputable section

/-! ### 1. General-weight dual-identity kernel combination at `ε = c⁻²` -/

/-- General-weight edge kernel combination of `cts:dual-id` / `ctu:main` Step 0 at `ε = c⁻²`:
`(1 - ω^{(w,Q)}(x) / c) K_{edge}^{c⁻²,(w,Q)}(x; c) - (3(4p²-1)/(16π x c)) K_{edge,1}^{c⁻²,(w,Q)}(x; c)`,
where `p = prob.w - 1` and `x = √(3 t / c)`. At `prob = virasoroProblem` (`p = 0`), `-(4p² - 1) = +1`,
recovering `virasoroDualW`. -/
def fixedWeightDualW (prob : FixedWeightProblem) (c t : ℝ) : ℝ :=
  (1 - gwOmega prob (√(3 * t / c)) / c) *
      gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c)) -
    (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t / c) * c)) *
      gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))

/-! ### 2. Left-edge `O(M[g] / c²)` reduction of `gwDualPsi` -/

private lemma continuousOn_gwLeftOsc (prob : FixedWeightProblem) {c ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun x : ℝ =>
      lowerWeps ε (lowerY x) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) -
          2 * π * c * cumulN x)) (Ioi xiStar) := by
  have hA := jetAmplitude_nullAmp prob
  have hy_mem : MapsTo lowerY (Ioi xiStar) (Ioo (-1) 1) := fun x hx => by
    have hx' := mem_Ioi.mp hx
    have hch : √2 < Real.cosh (π * x) := by
      rw [← FiveTerm.cosh_pi_xiStar]
      exact Real.cosh_lt_cosh.mpr (by
        rw [abs_of_pos (mul_pos Real.pi_pos xiStar_pos), abs_of_pos (mul_pos Real.pi_pos (xiStar_pos.trans hx'))]
        exact mul_lt_mul_of_pos_left hx' Real.pi_pos)
    have hden : 0 < Real.cosh (π * x) + √2 := by positivity [Real.cosh_pos (π * x)]
    have hy0 : 0 < lowerY x := Real.sqrt_pos.mpr (div_pos (by linarith) hden)
    have hy1 : lowerY x < 1 := by
      unfold lowerY; rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]; linarith [Real.sqrt_pos.mpr zero_lt_two]
    exact ⟨by linarith, hy1⟩
  have hy_c : ContinuousOn lowerY (Ioi xiStar) := by
    unfold lowerY
    exact Real.continuous_sqrt.continuousOn.comp
      (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn.div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const).continuousOn
        fun _ _ => (add_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr zero_lt_two)).ne')
      fun _ _ => mem_univ _
  have hmt_c : ContinuousOn (fun y : ℝ => lowerMt ε (Complex.I * (y : ℂ))) (Ioo (-1) 1) := by
    unfold lowerMt
    refine (continuous_const.mul (continuous_const.add ((continuous_const.mul
      Complex.continuous_ofReal).pow 2))).continuousOn.div
      ((continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).pow 2)).add
        (continuous_const.mul (continuous_const.add (continuous_const.mul
          Complex.continuous_ofReal)))).continuousOn fun y hy => by
        intro h
        rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
          ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
          rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
        nlinarith [hy.1, hy.2]
  have hmt_ne : ∀ y ∈ Ioo (-1 : ℝ) 1, lowerMt ε (Complex.I * (y : ℂ)) ≠ 0 := fun y hy => by
    unfold lowerMt
    have h1 : (1 + (ε : ℂ)) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 ≠ 0 := by
      rw [mul_pow, Complex.I_sq]
      intro h; have := congrArg Complex.re h
      rw [show (1 : ℂ) + -1 * (y : ℂ) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, Complex.zero_re] at this
      nlinarith [hy.1, hy.2]
    have hden : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) ≠ 0 := by
      intro h
      rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
        ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
        rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
      nlinarith [hy.1, hy.2]
    exact div_ne_zero (mul_ne_zero h1 h2) hden
  have hF_im_eq : EqOn (fun x => lowerWeps ε (lowerY x) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) - 2 * π * c * cumulN x))
      (fun x => lowerWeps ε (lowerY x) *
        (Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))) : ℂ)) *
          (lowerMt ε (Complex.I * (lowerY x : ℂ)) / (‖lowerMt ε (Complex.I * (lowerY x : ℂ))‖ : ℂ)) ^ 2 *
          Complex.exp (-Complex.I * ((2 * π * c * cumulN x : ℝ) : ℂ))).im) (Ioi xiStar) := fun x hx => by
    have hyx := hy_mem hx
    have hmt_pol : lowerMt ε (Complex.I * (lowerY x : ℂ)) / (‖lowerMt ε (Complex.I * (lowerY x : ℂ))‖ : ℂ) =
        Complex.exp (Complex.I * (Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))) : ℂ)) := by
      rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hmt_ne _ hyx))),
        mul_comm _ (‖lowerMt ε (Complex.I * (lowerY x : ℂ))‖ : ℂ),
        mul_comm Complex.I (Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))) : ℂ)]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm
    dsimp only
    rw [hmt_pol, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    have harg : Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))) : ℂ) +
        (2 : ℕ) * (Complex.I * (Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))) : ℂ)) +
        -Complex.I * ((2 * π * c * cumulN x : ℝ) : ℂ) =
        ((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I := by
      unfold lowerThetaEps; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hW_c : ContinuousOn (fun x => lowerWeps ε (lowerY x)) (Ioi xiStar) :=
    ((hmt_c.norm.pow 2).comp hy_c hy_mem)
  have hmt_unit_c : ContinuousOn (fun y : ℝ =>
      lowerMt ε (Complex.I * (y : ℂ)) / (‖lowerMt ε (Complex.I * (y : ℂ))‖ : ℂ)) (Ioo (-1) 1) :=
    hmt_c.div (Complex.continuous_ofReal.comp_continuousOn hmt_c.norm) fun y hy =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hmt_ne y hy))
  have hN_c : ContinuousOn (fun x => Complex.exp (-Complex.I * ((2 * π * c * cumulN x : ℝ) : ℂ))) (Ioi xiStar) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.comp
      ((continuousOn_const.mul (continuousOn_cumulN.mono Ioi_subset_Ici_self))) fun _ _ => mem_univ _
  exact (hW_c.mul (Complex.continuous_im.comp_continuousOn
    ((((continuousOn_exp_I_arg_goutWA prob.w hA).comp hy_c hy_mem).mul
      ((hmt_unit_c.pow 2).comp hy_c hy_mem)).mul hN_c))).congr hF_im_eq

/-- Sharp left-edge (`s = -i τ`) integral reduction of `cts:dual-id` / `ctu:main` Step 0
with `O_{w,Q}(M[g] / c²)` error. -/
lemma fixedWeight_dual_left_integral_eq (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c ε : ℝ}, c₀ ≤ c → 0 < ε → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∃ E : ℝ, |E| ≤ C * prob.cardyNorm (c / 12) g / c ^ 2 ∧
          ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re =
            -gwDualPref prob c *
              ((∫ t in Ioi (c * xiStar ^ 2 / 3),
                  g t * prob.cardyV (c / 12) t * (1 - gwOmega prob (√(3 * t / c)) / c) *
                    lowerWeps ε (lowerY (√(3 * t / c))) *
                    Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
                      2 * π * c * cumulN (√(3 * t / c)))) + E) := by
  obtain ⟨c3t, C3t, hc3t, hC3t, hV3t⟩ := cardyLeading_sub_cardyV_three_term prob xiStar_pos
  obtain ⟨Mω, hMω, hω_bd⟩ := gwOmega_abs_le prob xiStar_pos
  refine ⟨max c3t (max 1 (24 * prob.totalShift)), C3t, le_max_right _ _, hC3t, ?_⟩
  intro c ε hc hε g hg
  have hc_3t : c3t ≤ c := (le_max_left _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  obtain ⟨hVx_int, hVx_le⟩ := integrableOn_Ioi_comp_xT_gw prob hc1 hcS hg
  let F : ℝ → ℝ := fun x =>
    lowerWeps ε (lowerY x) *
      Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) - 2 * π * c * cumulN x)
  have hF_bd : ∀ x : ℝ, xiStar < x → |F x| ≤ 1 := fun x hx => by
    have hW := lowerWeps_mem_Icc hε.le hx
    dsimp [F]
    rw [abs_mul, abs_of_nonneg hW.1]
    exact (mul_le_mul hW.2 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hF_cont : ContinuousOn F (Ioi xiStar) := continuousOn_gwLeftOsc prob hε
  have hV_cont : Continuous (prob.cardyV (c / 12)) := by
    have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
      ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
  have hxT_c : Continuous xT := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xT t).continuousAt
  let φ : ℝ → ℝ := fun τ => c * xT τ ^ 2 / 3
  let φ' : ℝ → ℝ := fun τ => 2 * c * xT τ / 3 * xD τ
  have hφ_c : Continuous φ := ((hxT_c.pow 2).const_mul c).div_const 3
  have hφ'_c : Continuous φ' := by
    dsimp [φ']; unfold xD
    exact ((hxT_c.const_mul (2 * c)).div_const 3).mul
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (continuous_const.mul ((Real.continuous_sqrt.comp (Real.continuous_cosh.comp
          (continuous_const.mul continuous_id))).mul
          (Real.continuous_sqrt.comp (continuous_const.add (Real.continuous_cosh.comp
            (continuous_const.mul continuous_id))))))
        fun τ => by positivity [Real.cosh_pos (π * τ)])
  let mainτ : ℝ → ℝ := fun τ =>
    g (φ τ) * prob.cardyV (c / 12) (φ τ) * (1 - gwOmega prob (xT τ) / c) * F (xT τ) * φ' τ
  let remτ : ℝ → ℝ := fun τ =>
    g (φ τ) * (cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ) * (1 - gwOmega prob (xT τ) / c)) *
      F (xT τ) * φ' τ
  have hω_cont : ContinuousOn (fun τ : ℝ => 1 - gwOmega prob (xT τ) / c) (Ioi 0) :=
    continuousOn_const.sub (((continuousOn_gwOmega prob).comp hxT_c.continuousOn
      fun τ hτ => lt_trans xiStar_pos (xT_gt_xiStar (mem_Ioi.mp hτ))).div_const c)
  have hmain_int : IntegrableOn mainτ (Ioi 0) := by
    refine (hVx_int.const_mul (1 + Mω / c)).mono' ?_ ?_
    · exact (((((hg.cont.comp_continuous hφ_c fun _ => show 0 ≤ φ _ by dsimp [φ]; positivity).mul
        (hV_cont.comp hφ_c)).continuousOn.mono (subset_univ _)).mul hω_cont).mul
        (hF_cont.comp hxT_c.continuousOn fun τ hτ => xT_gt_xiStar (mem_Ioi.mp hτ)) |>.mul
        hφ'_c.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      have hx_gt : xiStar < xT τ := xT_gt_xiStar hτ_pos
      have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ τ) := prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
      have hφ'_nn : 0 ≤ φ' τ := by dsimp [φ']; positivity [xT_pos τ, xD_pos τ hτ_pos]
      have h1ω : |1 - gwOmega prob (xT τ) / c| ≤ 1 + Mω / c := by
        calc |1 - gwOmega prob (xT τ) / c| ≤ |1| + |gwOmega prob (xT τ) / c| := abs_sub _ _
          _ = 1 + |gwOmega prob (xT τ)| / c := by rw [abs_one, abs_div, abs_of_pos hc0]
          _ ≤ 1 + Mω / c := by gcongr; exact hω_bd hx_gt.le
      dsimp only [mainτ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hV_nn, abs_of_nonneg hφ'_nn]
      calc |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * |1 - gwOmega prob (xT τ) / c| * |F (xT τ)| * φ' τ
          ≤ |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * (1 + Mω / c) * 1 * φ' τ := by
            gcongr; exact hF_bd _ hx_gt
        _ = (1 + Mω / c) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) := by ring
  have hrem_pt : ∀ τ ∈ Ioi (0 : ℝ),
      ‖remτ τ‖ ≤ (C3t / c ^ 2) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hx_gt : xiStar < xT τ := xT_gt_xiStar hτ_pos
    have hφ'_nn : 0 ≤ φ' τ := by dsimp [φ']; positivity [xT_pos τ, xD_pos τ hτ_pos]
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ τ) := prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
    have h3t := hV3t hc_3t hx_gt.le
    dsimp only [remτ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ'_nn]
    calc |g (φ τ)| * |cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ) * (1 - gwOmega prob (xT τ) / c)| *
          |F (xT τ)| * φ' τ
        ≤ |g (φ τ)| * (C3t * prob.cardyV (c / 12) (φ τ) / c ^ 2) * 1 * φ' τ := by
          gcongr; exact hF_bd _ hx_gt
      _ = (C3t / c ^ 2) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) := by ring
  have hrem_int : IntegrableOn remτ (Ioi 0) := by
    refine (hVx_int.const_mul (C3t / c ^ 2)).mono' ?_ ?_
    · have hlead_c : ContinuousOn (fun τ => cardyLeading prob c (xT τ)) (Ioi 0) := by
        unfold cardyLeading nullAmp
        have hq_c : Continuous fun x => prob.nullPoly (Real.exp (-4 * π * x)) := by
          have : (fun x => prob.nullPoly (Real.exp (-4 * π * x))) =
              fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
            funext (nullAmp_eq_prod prob)
          rw [this]; fun_prop
        have has_c : ContinuousOn (fun τ => Bessel.besselAs (c * (2 * π * xT τ / 3))) (Ioi 0) := by
          unfold Bessel.besselAs
          refine (Real.continuous_exp.comp (by fun_prop)).continuousOn.div
            (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun τ _ =>
              (Real.sqrt_pos.mpr (by positivity [xT_pos τ])).ne'
        exact (((continuous_const.mul hxT_c).pow (prob.w - 1)).continuousOn.mul has_c).mul
          (hq_c.comp hxT_c).continuousOn
      have hdiff_c : ContinuousOn (fun τ =>
          cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ) * (1 - gwOmega prob (xT τ) / c)) (Ioi 0) :=
        hlead_c.sub ((hV_cont.comp hφ_c).continuousOn.mul hω_cont)
      exact ((((hg.cont.comp_continuous hφ_c fun _ => show 0 ≤ φ _ by dsimp [φ]; positivity).continuousOn.mul
        hdiff_c).mul (hF_cont.comp hxT_c.continuousOn fun τ hτ => xT_gt_xiStar (mem_Ioi.mp hτ))).mul
        hφ'_c.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      exact hrem_pt τ hτ
  have hcov : ∫ τ in Ioi (0 : ℝ), mainτ τ =
      ∫ t in Ioi (c * xiStar ^ 2 / 3),
        g t * prob.cardyV (c / 12) t * (1 - gwOmega prob (√(3 * t / c)) / c) * F (√(3 * t / c)) := by
    have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' τ) (Ioi 0) τ := fun τ _ =>
      (((((hasDerivAt_xT τ).pow 2).const_mul c).div_const 3).congr_deriv (by dsimp [φ']; ring)).hasDerivWithinAt
    have hinj : InjOn φ (Ioi 0) := by
      intro a ha b hb hab
      have hsq : xT a ^ 2 = xT b ^ 2 := by dsimp [φ] at hab; nlinarith [hc0]
      have hx_eq : xT a = xT b := by nlinarith [xT_pos a, xT_pos b]
      exact xT_strictMonoOn_Ici.injOn (mem_Ioi.mp ha).le (mem_Ioi.mp hb).le hx_eq
    have him : φ '' Ioi (0 : ℝ) = Ioi (c * xiStar ^ 2 / 3) := by
      ext t; constructor
      · rintro ⟨τ, hτ, rfl⟩
        show c * xiStar ^ 2 / 3 < c * xT τ ^ 2 / 3
        have hgt := xT_gt_xiStar (mem_Ioi.mp hτ)
        have hsq : xiStar ^ 2 < xT τ ^ 2 := pow_lt_pow_left₀ hgt xiStar_pos.le two_ne_zero
        nlinarith [hc0]
      · intro ht
        have ht_gt : c * xiStar ^ 2 / 3 < t := mem_Ioi.mp ht
        have ht_pos : 0 < t := lt_trans (by positivity [xiStar_pos]) ht_gt
        have hrt_gt : xiStar < √(3 * t / c) := by
          rw [Real.lt_sqrt xiStar_pos.le, lt_div_iff₀ hc0]; linarith
        refine ⟨tauOfX (√(3 * t / c)), mem_Ioi.mpr ?_, ?_⟩
        · unfold tauOfX
          have hch : √2 < Real.cosh (π * √(3 * t / c)) := by
            rw [← FiveTerm.cosh_pi_xiStar]
            exact Real.cosh_lt_cosh.mpr (by
              rw [abs_of_pos (mul_pos Real.pi_pos xiStar_pos),
                abs_of_pos (mul_pos Real.pi_pos (xiStar_pos.trans hrt_gt))]
              exact mul_lt_mul_of_pos_left hrt_gt Real.pi_pos)
          have h1 : 1 < Real.cosh (π * √(3 * t / c)) / √2 :=
            (one_lt_div (Real.sqrt_pos.mpr zero_lt_two)).mpr hch
          exact mul_pos (by positivity [Real.pi_pos]) (by
            unfold Real.arcosh
            exact Real.log_pos (by linarith [Real.sqrt_nonneg ((Real.cosh (π * √(3 * t / c)) / √2) ^ 2 - 1)]))
        · dsimp [φ]; rw [xT_tauOfX hrt_gt, Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
    have htr := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := φ) (f' := φ')
      (g := fun t => g t * prob.cardyV (c / 12) t * (1 - gwOmega prob (√(3 * t / c)) / c) * F (√(3 * t / c)))
      measurableSet_Ioi hderiv hinj
    rw [him] at htr
    rw [htr]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hφ'_pos : 0 < φ' τ := by dsimp [φ']; positivity [xT_pos τ, xD_pos τ hτ_pos]
    have hx_eq : √(3 * φ τ / c) = xT τ := by
      dsimp [φ]; rw [show 3 * (c * xT τ ^ 2 / 3) / c = xT τ ^ 2 by field_simp [hc0.ne'],
        Real.sqrt_sq (xT_pos τ).le]
    rw [smul_eq_mul, abs_of_pos hφ'_pos, hx_eq]; dsimp [mainτ]; ring
  refine ⟨∫ τ in Ioi (0 : ℝ), remτ τ, ?_, ?_⟩
  · calc |∫ τ in Ioi (0 : ℝ), remτ τ|
        = ‖∫ τ in Ioi (0 : ℝ), remτ τ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in Ioi (0 : ℝ), ‖remτ τ‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), (C3t / c ^ 2) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) :=
          setIntegral_mono_on hrem_int.norm (hVx_int.const_mul _) measurableSet_Ioi hrem_pt
      _ = (C3t / c ^ 2) * ∫ τ in Ioi (0 : ℝ), |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (C3t / c ^ 2) * prob.cardyNorm (c / 12) g := by gcongr
      _ = C3t * prob.cardyNorm (c / 12) g / c ^ 2 := by ring
  · have hcongr : EqOn (fun τ : ℝ => (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re)
        (fun τ : ℝ => -gwDualPref prob c * (mainτ τ + remτ τ)) (Ioi 0) := fun τ hτ => by
      dsimp only
      rw [gwDualPsi_left_re_eq prob hc0 hg (mem_Ioi.mp hτ)]
      dsimp [mainτ, remτ, F, φ, φ']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hmain_int hrem_int, hcov]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => by dsimp [F]; ring

/-! ### 3. Right-edge `O(M[g] c^{-3/2} log(2/ε))` reduction of `gwDualPsi` -/

private def gwDualRightFub2 (prob : FixedWeightProblem) (c ε : ℝ) (g : ℝ → ℝ) (τ x' : ℝ) : ℂ :=
  ((gwDualPref prob c * -(√(2 * c / 3)) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
    ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
    (gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ) *
        ((1 - gwOmega prob x' / c : ℝ) : ℂ) -
      gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
        ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ) *
        ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ))

private lemma gwDualRightFub2_eq (prob : FixedWeightProblem) {c ε : ℝ} (hc0 : 0 < c)
    (g : ℝ → ℝ) {τ x' : ℝ} (hτ : 0 < τ) (hx' : xiStar / 2 < x') :
    gwDualRightFub2 prob c ε g τ x' =
      gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
        (edgeLeadingPref prob.w (vT τ) *
          (((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
            ((1 : ℂ) - ((gwOmega prob x' / c : ℝ) : ℂ) -
              (3 * Complex.I * ((4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
                (32 * (π : ℂ) * (c : ℂ) * (x' : ℂ) * ((vT τ : ℂ) + Complex.I / 2))) *
            Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ)) *
            ((2 * c * x' / 3 : ℝ) : ℂ))) *
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  have hqx'_ne : (nullAmp prob x' : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hq0_pos (hq_bds hx'.le).1).ne'
  have hx'_pos : 0 < x' := lt_trans (half_pos xiStar_pos) hx'
  have hx'c : (x' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx'_pos.ne'
  have hc'c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hpic : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hb_ne : (vT τ : ℂ) + Complex.I / 2 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  have hcp_ne : ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hb_ne)
  have hv1_ne : (1 : ℂ) - 2 * Complex.I * (vT τ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hv_id : (vT τ : ℂ) + Complex.I / 2 = (Complex.I / 2) * ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ)) := by
    linear_combination (vT τ : ℂ) * Complex.I_sq
  have hβ_eq : (3 * Complex.I * ((4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
        (32 * (π : ℂ) * (c : ℂ) * (x' : ℂ) * ((vT τ : ℂ) + Complex.I / 2)) =
      ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ *
        ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ) := by
    rw [hv_id]
    push_cast
    field_simp [hpic, hc'c, hx'c, hv1_ne, Complex.I_ne_zero]
    ring
  let C_core : ℝ := π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)
  have hcancel : gwDualRightBpow prob τ * edgeLeadingPref prob.w (vT τ) =
      (-((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ)) * Complex.exp (Complex.I * (π : ℂ) / 4) := by
    unfold gwDualRightBpow edgeLeadingPref
    have hpow_c : (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
        (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) ^ (prob.w - 1) =
        ((1 / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) := by
      rw [← mul_pow]
      have hbase : (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) *
          (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) = (1 / 2 : ℂ) := by
        have h2ne : (2 : ℂ) * ((vT τ : ℂ) + Complex.I / 2) ≠ 0 := mul_ne_zero two_ne_zero hb_ne
        rw [mul_div_assoc', div_eq_iff h2ne]
        linear_combination -((vT τ : ℂ) + Complex.I / 2) * Complex.I_sq
      rw [hbase, div_pow, one_pow]; push_cast; rfl
    calc ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) * (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
          (-(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4)) /
            ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
            (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) ^ (prob.w - 1))
        = (((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) / ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)) *
            ((-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
              (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) ^ (prob.w - 1)) *
            (-(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4))) := by ring
      _ = 1 * ((1 / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) *
            (-(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4))) := by
          rw [div_self hcp_ne, hpow_c]
      _ = _ := by push_cast; ring
  have hpref : (((gwDualPref prob c * -(√(2 * c / 3)) : ℝ) : ℂ)) =
      ((C_core : ℂ)) * (-((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    unfold gwDualPref; dsimp [C_core]
    have hsq23 : √(2 * c / 3) = √2 * √c / √3 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    rw [hsq23, mul_pow]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr xiStar_pos).ne',
      hAxi.ne', (pow_pos xiStar_pos (prob.w - 1)).ne']
  have hexp_split : Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ)) *
      Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) =
      Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    have hx_gt : xiStar ≤ xT τ := (xT_gt_xiStar hτ).le
    have hv_tip : vTip (xT τ) = vT τ := vTip_xT hτ.le
    have hb_eq : bTip (xT τ) = (vT τ : ℂ) + Complex.I / 2 := by unfold bTip; rw [hv_tip]
    have hre0 : (edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)).re = 0 := edgePhi0Blaschke_re_edge (vT τ)
    have hbl_eq : edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2) =
        Complex.I * ((edgePhi0Blaschke (bTip (xT τ))).im : ℂ) := by
      apply Complex.ext <;> simp [hre0, hb_eq]
    have hpl := phaseLock_identity hx_gt
    rw [hv_tip] at hpl
    have him_eq : (edgePhi0Blaschke (bTip (xT τ))).im = 2 * π * cumulN (xT τ) - 4 * π / 3 * xT τ * vT τ := by
      linarith
    rw [hbl_eq, him_eq]; push_cast; ring
  unfold gwDualRightFub2
  rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) hτ.le, hpref, ← hexp_split, hβ_eq]
  set E1 := lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2
  set E2 := Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ))
  set E3 := Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ))
  set E4 := Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))
  set br : ℂ := (1 : ℂ) - ((gwOmega prob x' / c : ℝ) : ℂ) -
    ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ *
      ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ)
  have hbr_eq : ((1 - gwOmega prob x' / c : ℝ) : ℂ) -
      ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ *
        ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ) = br := by
    dsimp [br]; push_cast; ring
  have hcore_eq : gwDualRightCore prob ε τ =
      (C_core : ℂ) * (nullAmp prob (xT τ) : ℂ) * (√(edgeF' (vT τ)) : ℂ) * (vD τ : ℂ) * E1 * E2 := by
    unfold gwDualRightCore; dsimp only [C_core, E1, E2]; push_cast; ring
  have hr1 : ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
      ((nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) : ℝ) : ℂ) =
      ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
      ((2 * c * x' / 3 : ℝ) : ℂ) * (nullAmp prob (xT τ) : ℂ) * (√(edgeF' (vT τ)) : ℂ) := by
    push_cast; field_simp [hqx'_ne]
  have h1 : (C_core : ℂ) * -((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
        (E1 * E2 * ((nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) : ℝ) : ℂ) * (E3 * E4) * (vD τ : ℂ) *
            ((1 - gwOmega prob x' / c : ℝ) : ℂ) -
          E1 * E2 * ((nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) : ℝ) : ℂ) * (E3 * E4) *
            ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ) *
            ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ)) =
      gwDualRightCore prob ε τ * (-((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4)) *
        (((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
          br * E3 * ((2 * c * x' / 3 : ℝ) : ℂ)) * E4 := by
    rw [hcore_eq, ← hbr_eq]
    linear_combination -((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
      E1 * E2 * E3 * E4 * (vD τ : ℂ) * (C_core : ℂ) *
      (((1 - gwOmega prob x' / c : ℝ) : ℂ) - ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ *
        ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ)) * hr1
  rw [h1, ← hcancel]; ring

private lemma integrableOn_Ioi_half_abs_gw (prob : FixedWeightProblem) {c : ℝ}
    (hc0 : 0 < c) (_ha : prob.totalShift ≤ c / 12) {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g) :
    IntegrableOn (fun x' : ℝ =>
      |g (c * x' ^ 2 / 3)| * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3))
      (Ioi (xiStar / 2)) := by
  let φ : ℝ → ℝ := fun x' => c * x' ^ 2 / 3
  let φ' : ℝ → ℝ := fun x' => 2 * c * x' / 3
  have ht₀_pos : 0 < c * (xiStar / 2) ^ 2 / 3 := by positivity [xiStar_pos]
  have him : φ '' Ioi (xiStar / 2) = Ioi (c * (xiStar / 2) ^ 2 / 3) := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨x', hx', rfl⟩; dsimp [φ]
      have : (xiStar / 2) ^ 2 < x' ^ 2 := pow_lt_pow_left₀ hx' (by positivity [xiStar_pos]) two_ne_zero
      gcongr
    · intro ht
      have ht_pos : 0 < t := lt_trans ht₀_pos ht
      refine ⟨√(3 * t / c), ?_, ?_⟩
      · rw [Real.lt_sqrt (by positivity [xiStar_pos]), lt_div_iff₀ hc0]; linarith
      · dsimp [φ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
  have hderiv : ∀ x' ∈ Ioi (xiStar / 2), HasDerivWithinAt φ (φ' x') (Ioi (xiStar / 2)) x' :=
    fun x' _ => ((hasDerivAt_pow 2 x').const_mul c |>.div_const 3).congr_deriv (by ring) |>.hasDerivWithinAt
  have hinj : InjOn φ (Ioi (xiStar / 2)) := fun a ha b hb hab => by
    have hsq : a ^ 2 = b ^ 2 := by have h1 : c * a ^ 2 / 3 = c * b ^ 2 / 3 := hab; nlinarith [hc0]
    nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb, xiStar_pos]
  have h1 := hg.int_cardy.mono_set (Ioi_subset_Ioi ht₀_pos.le)
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := φ') measurableSet_Ioi
    hderiv hinj] at h1
  refine h1.congr_fun (fun x' hx' => ?_) measurableSet_Ioi
  dsimp only [Function.comp_apply]
  rw [smul_eq_mul, abs_of_pos (by dsimp [φ']; have := lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hx'); positivity), mul_comm]

private lemma gwDualRightFub2_integrable (prob : FixedWeightProblem) {c ε : ℝ}
    (hc1 : 1 ≤ c) (hcS : 24 * prob.totalShift ≤ c) (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g) :
    Integrable (fun p : ℝ × ℝ => gwDualRightFub2 prob c ε g p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (xiStar / 2)))) := by
  have hA := jetAmplitude_nullAmp prob
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  obtain ⟨Mω, hMω, hω_bd⟩ := gwOmega_abs_le prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  obtain ⟨hW_int, _⟩ := lowerWeps_tanh_Ioi_bound hε
  have hVx_int := integrableOn_Ioi_half_abs_gw prob hc0 ha_le hg
  let p : ℕ := prob.w - 1
  let B_w : ℝ := (1 + Mω / c) + |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2) * c)
  have hBw_nn : 0 ≤ B_w := by dsimp [B_w]; positivity [xiStar_pos]
  let bτ : ℝ → ℝ := fun τ => (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4))
  let bx : ℝ → ℝ := fun x' => (gwDualPref prob c * √(2 * c / 3) * B_w) *
    (|g (c * x' ^ 2 / 3)| * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3))
  have hbτ_int : Integrable bτ (volume.restrict (Ioi (0 : ℝ))) := hW_int.const_mul (1 / q₀)
  have hbx_int : Integrable bx (volume.restrict (Ioi (xiStar / 2))) := hVx_int.const_mul _
  have hcont : ContinuousOn (fun p : ℝ × ℝ => gwDualRightFub2 prob c ε g p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) := by
    have hV_cont : Continuous (prob.cardyV (c / 12)) := by
      have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
        ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
      rw [heq]
      exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
    have hφ2 : Continuous fun p : ℝ × ℝ => c * p.2 ^ 2 / 3 := by fun_prop
    have hgV_cont : ContinuousOn (fun p : ℝ × ℝ =>
        ((g (c * p.2 ^ 2 / 3) * prob.cardyV (c / 12) (c * p.2 ^ 2 / 3) * (2 * c * p.2 / 3) : ℝ) : ℂ))
        (Ioi 0 ×ˢ Ioi (xiStar / 2)) :=
      (Complex.continuous_ofReal.comp
        (((hg.cont.comp_continuous hφ2 fun _ => show 0 ≤ c * _ ^ 2 / 3 by positivity).mul
          (hV_cont.comp hφ2)).mul (by fun_prop))).continuousOn
    have hk_cont : ContinuousOn (fun p : ℝ × ℝ =>
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) * (vD p.1 : ℂ))
        (Ioi 0 ×ˢ Ioi (xiStar / 2)) := by
      have hk_eq : EqOn (fun p : ℝ × ℝ =>
            gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) * (vD p.1 : ℂ))
          (fun p : ℝ × ℝ =>
            lowerMt ε (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ)) ^ 2 *
              Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
                (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ))) : ℂ)) *
              ((nullAmp prob (xT p.1) * √(edgeF' (vT p.1)) * vD p.1 : ℝ) : ℂ) *
              ((nullAmp prob p.2 : ℝ) : ℂ)⁻¹ *
              Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 -
                2 * π * cumulN (xT p.1)) : ℝ) : ℂ)))
          (Ioi 0 ×ˢ Ioi (xiStar / 2)) := fun p hp => by
        dsimp only
        rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) (mem_Ioi.mp hp.1).le]
        push_cast; ring
      have htanh_c : Continuous fun τ : ℝ => Real.tanh (π * τ / 4) := by
        have : (fun τ : ℝ => Real.tanh (π * τ / 4)) = fun τ => Real.sinh (π * τ / 4) / Real.cosh (π * τ / 4) :=
          funext fun _ => Real.tanh_eq_sinh_div_cosh _
        rw [this]
        exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop))
          fun _ => (Real.cosh_pos _).ne'
      have hmt_c : Continuous fun τ : ℝ => lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 := by
        refine Continuous.pow ?_ 2
        unfold lowerMt
        refine (continuous_const.mul (continuous_const.add ((continuous_const.mul
          (Complex.continuous_ofReal.comp htanh_c)).pow 2))).div
          ((continuous_const.add ((continuous_const.mul (Complex.continuous_ofReal.comp htanh_c)).pow 2)).add
            (continuous_const.mul (continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp htanh_c))))) fun τ => by
            intro h
            set y := Real.tanh (π * τ / 4)
            rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
              ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
              rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
            have hre := congrArg Complex.re h
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
            have hy2 : y ^ 2 < 1 := tanh_sq_lt_one _
            nlinarith [hε.1]
      have harg_c : Continuous fun τ : ℝ =>
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) :=
        (continuousOn_exp_I_arg_goutWA prob.w hA).comp_continuous htanh_c fun τ =>
          ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      have hxT_c : Continuous xT := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xT t).continuousAt
      have hF'_c : Continuous edgeF' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF' t).continuousAt
      have hq_c : Continuous (nullAmp prob) := by
        have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
          funext (nullAmp_eq_prod prob)
        rw [this]; fun_prop
      have hxN_c : Continuous fun τ : ℝ => cumulN (xT τ) := by
        refine continuousOn_cumulN.comp_continuous hxT_c fun τ => ?_
        rw [← xT_zero]
        by_cases hτ : 0 ≤ τ
        · rcases hτ.eq_or_lt with rfl | hp; exact le_rfl
          exact (xT_strictMonoOn_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr hτ) hp).le
        · have h_even : xT τ = xT (-τ) := by unfold xT; rw [mul_neg, Real.cosh_neg]
          rw [h_even]
          exact (xT_strictMonoOn_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith)).le
      have h1_c : Continuous fun p : ℝ × ℝ => lowerMt ε (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ)) ^ 2 :=
        hmt_c.comp continuous_fst
      have h2_c : Continuous fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ))) : ℂ)) := harg_c.comp continuous_fst
      have h3_c : Continuous fun p : ℝ × ℝ =>
          ((nullAmp prob (xT p.1) * √(edgeF' (vT p.1)) * vD p.1 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          (((hq_c.comp (hxT_c.comp continuous_fst)).mul
            (Real.continuous_sqrt.comp (hF'_c.comp (continuous_vT.comp continuous_fst)))).mul
            (continuous_vD.comp continuous_fst))
      have h4_c : ContinuousOn (fun p : ℝ × ℝ => ((nullAmp prob p.2 : ℝ) : ℂ)⁻¹) (Ioi 0 ×ˢ Ioi (xiStar / 2)) :=
        (Complex.continuous_ofReal.comp (hq_c.comp continuous_snd)).continuousOn.inv₀ fun p hp =>
          Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hq0_pos (hq_bds (mem_Ioi.mp hp.2).le).1).ne'
      have h5_c : Continuous fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 -
            2 * π * cumulN (xT p.1)) : ℝ) : ℂ)) := by
        have hxT1 : Continuous fun p : ℝ × ℝ => xT p.1 := hxT_c.comp continuous_fst
        have hvT1 : Continuous fun p : ℝ × ℝ => vT p.1 := continuous_vT.comp continuous_fst
        have hxN1 : Continuous fun p : ℝ × ℝ => cumulN (xT p.1) := hxN_c.comp continuous_fst
        have harg : Continuous fun p : ℝ × ℝ =>
            c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 - 2 * π * cumulN (xT p.1)) := by fun_prop
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp harg))
      exact ((((h1_c.mul h2_c).mul h3_c).continuousOn.mul h4_c).mul h5_c.continuousOn).congr hk_eq
    have hinv_c : ContinuousOn (fun p : ℝ × ℝ => ((1 : ℂ) - 2 * Complex.I * (vT p.1 : ℂ))⁻¹)
        (Ioi 0 ×ˢ Ioi (xiStar / 2)) :=
      (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_vT.comp continuous_fst)))).continuousOn.inv₀ fun p _ => by
        intro h; have := congrArg Complex.re h; simp at this
    have hr1_c : ContinuousOn (fun p : ℝ × ℝ => ((1 - gwOmega prob p.2 / c : ℝ) : ℂ))
        (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) := by
      have hω2 : ContinuousOn (fun p : ℝ × ℝ => gwOmega prob p.2) (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) :=
        (continuousOn_gwOmega prob).comp continuous_snd.continuousOn fun p hp =>
          lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hp.2)
      exact Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.sub (hω2.div_const c))
        fun _ _ => mem_univ _
    have hr2_c : ContinuousOn (fun p : ℝ × ℝ =>
        ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * p.2 * c) : ℝ) : ℂ))
        (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) := by
      have hden2 : ContinuousOn (fun p : ℝ × ℝ => 16 * π * p.2 * c) (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) := by
        fun_prop
      have hq2 : ContinuousOn (fun p : ℝ × ℝ =>
          3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * p.2 * c))
          (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) :=
        continuousOn_const.div hden2 fun p hp =>
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne')
            (lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hp.2)).ne') hc0.ne'
      exact Complex.continuous_ofReal.continuousOn.comp hq2 fun _ _ => mem_univ _
    have hterm2 : ContinuousOn (fun p : ℝ × ℝ =>
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) *
          ((1 : ℂ) - 2 * Complex.I * (vT p.1 : ℂ))⁻¹ * (vD p.1 : ℂ) *
          ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * p.2 * c) : ℝ) : ℂ))
        (Ioi 0 ×ˢ Ioi (xiStar / 2)) :=
      ((hk_cont.mul hinv_c).mul hr2_c).congr fun p _ => by dsimp only [Pi.mul_apply]; ring
    exact ((continuousOn_const.mul hgV_cont).mul ((hk_cont.mul hr1_c).sub hterm2)).congr fun p _ => by
      unfold gwDualRightFub2; rfl
  refine (hbτ_int.mul_prod hbx_int).mono' ?_ ?_
  · have hae := hcont.aestronglyMeasurable (μ := (volume : Measure (ℝ × ℝ)))
      (measurableSet_Ioi.prod measurableSet_Ioi)
    simpa only [← Measure.volume_eq_prod, Measure.prod_restrict] using hae
  · rw [show (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (xiStar / 2))) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p' hp'
    have hτ : 0 ≤ p'.1 := (mem_Ioi.mp hp'.1).le
    have hx' : xiStar / 2 ≤ p'.2 := (mem_Ioi.mp hp'.2).le
    have hx'_pos : 0 < p'.2 := lt_of_lt_of_le (half_pos xiStar_pos) hx'
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (c * p'.2 ^ 2 / 3) := prob.cardyV_nonneg ha_le (by positivity)
    have hdx_nn : 0 ≤ 2 * c * p'.2 / 3 := by positivity
    have hC₀ : 0 < gwDualPref prob c := gwDualPref_pos prob hc0
    have h1_bd : ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) * (vD p'.1 : ℂ)‖ ≤ bτ p'.1 :=
      gwKedgeEpsIntegrand_vT_norm_le prob hx' hτ
    have hinv_le1 : ‖((1 : ℂ) - 2 * Complex.I * (vT p'.1 : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      rw [show (1 : ℂ) - 2 * Complex.I * (vT p'.1 : ℂ) =
        (1 : ℝ) + ((-2 * vT p'.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_add_mul_I]
      exact Real.one_le_sqrt.mpr (by nlinarith)
    have h2_bd : ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) *
          ((1 : ℂ) - 2 * Complex.I * (vT p'.1 : ℂ))⁻¹ * (vD p'.1 : ℂ)‖ ≤ bτ p'.1 := by
      rw [mul_assoc (gwKedgeEpsIntegrand _ _ _ _ _ _), mul_comm _ (vD p'.1 : ℂ), ← mul_assoc, norm_mul]
      exact (mul_le_mul h1_bd hinv_le1 (norm_nonneg _)
        (mul_nonneg (by positivity) (sq_nonneg _))).trans_eq (mul_one _)
    have hr1_le : |1 - gwOmega prob p'.2 / c| ≤ 1 + Mω / c := by
      calc |1 - gwOmega prob p'.2 / c| ≤ |1| + |gwOmega prob p'.2 / c| := abs_sub _ _
        _ = 1 + |gwOmega prob p'.2| / c := by rw [abs_one, abs_div, abs_of_pos hc0]
        _ ≤ 1 + Mω / c := by gcongr; exact hω_bd hx'
    have hr2_le : |3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * p'.2 * c)| ≤
        |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2) * c) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 16 * π * p'.2 * c)]
      have hden_pos : 0 < 16 * π * (xiStar / 2) * c := by positivity [xiStar_pos]
      gcongr
    have hbτ_nn : 0 ≤ bτ p'.1 := mul_nonneg (by positivity) (sq_nonneg _)
    have hbr_bd : ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) * (vD p'.1 : ℂ) *
          ((1 - gwOmega prob p'.2 / c : ℝ) : ℂ) -
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) *
          ((1 : ℂ) - 2 * Complex.I * (vT p'.1 : ℂ))⁻¹ * (vD p'.1 : ℂ) *
          ((3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * p'.2 * c) : ℝ) : ℂ)‖ ≤ bτ p'.1 * B_w := by
      calc _ ≤ ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) * (vD p'.1 : ℂ) *
              ((1 - gwOmega prob p'.2 / c : ℝ) : ℂ)‖ +
            ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) *
              ((1 : ℂ) - 2 * Complex.I * (vT p'.1 : ℂ))⁻¹ * (vD p'.1 : ℂ) *
              ((3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * p'.2 * c) : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) * (vD p'.1 : ℂ)‖ *
              |1 - gwOmega prob p'.2 / c| +
            ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p'.2 (vT p'.1) *
              ((1 : ℂ) - 2 * Complex.I * (vT p'.1 : ℂ))⁻¹ * (vD p'.1 : ℂ)‖ *
              |3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * p'.2 * c)| := by
              rw [norm_mul _ ((1 - gwOmega prob p'.2 / c : ℝ) : ℂ),
                norm_mul _ ((3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * p'.2 * c) : ℝ) : ℂ),
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ bτ p'.1 * (1 + Mω / c) +
              bτ p'.1 * (|3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2) * c)) :=
            add_le_add (mul_le_mul h1_bd hr1_le (abs_nonneg _) hbτ_nn)
              (mul_le_mul h2_bd hr2_le (abs_nonneg _) hbτ_nn)
        _ = bτ p'.1 * B_w := by dsimp [B_w]; ring
    dsimp [gwDualRightFub2]
    rw [norm_mul, norm_mul, norm_mul,
      show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos hC₀, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hV_nn, abs_of_nonneg hdx_nn]
    calc (gwDualPref prob c * √(2 * c / 3)) *
          (|g (c * p'.2 ^ 2 / 3)| * prob.cardyV (c / 12) (c * p'.2 ^ 2 / 3) * (2 * c * p'.2 / 3)) * _
        ≤ (gwDualPref prob c * √(2 * c / 3)) *
          (|g (c * p'.2 ^ 2 / 3)| * prob.cardyV (c / 12) (c * p'.2 ^ 2 / 3) * (2 * c * p'.2 / 3)) *
          (bτ p'.1 * B_w) := by gcongr
      _ = bτ p'.1 * bx p'.2 := by dsimp [bx]; ring

/-- Sharp right-edge (`s = 1 - i τ`) integral reduction of `cts:dual-id` / `ctu:main` Step 0
with `O_{w,Q}(M[g] c^{-3/2} log(2/ε))` error. -/
lemma fixedWeight_dual_right_integral_eq (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      ∃ E : ℝ, |E| ≤ C * prob.cardyNorm (c / 12) g * (Real.log (2 / ε) / c ^ (3 / 2 : ℝ)) ∧
        ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)).re =
          gwDualPref prob c *
            ((∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
                g t' * prob.cardyV (c / 12) t' *
                  ((1 - gwOmega prob (√(3 * t' / c)) / c) *
                      gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
                    (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
                      gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c)))) + E) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨c_H, C_H, hc_H, hCH_pos, hH_two⟩ := generalWeight_edge_hankel_two prob
  obtain ⟨c_cont, hc_cont, hH_cont⟩ := continuousOn_hankelContinuationW prob
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  let c₀ : ℝ := max c_H c_cont
  let C_out : ℝ := 7 * (2 : ℝ) ^ (prob.w - 1) * C_H / (π * √3)
  refine ⟨c₀, C_out, hc_H.trans (le_max_left _ _), by positivity [Real.pi_pos], ?_⟩
  intro c hc g hg ε hε
  have hc_H' : c_H ≤ c := (le_max_left _ _).trans hc
  have hc_cont' : c_cont ≤ c := (le_max_right _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := (hc_H.trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have hC₀ : 0 < gwDualPref prob c := gwDualPref_pos prob hc0
  set M : ℝ := prob.cardyNorm (c / 12) g
  obtain ⟨hW_int, hW_le⟩ := lowerWeps_tanh_Ioi_bound hε
  have hF2_int := gwDualRightFub2_integrable prob hc1 hcS hε hg
  let C_core : ℝ := π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)
  have hCcore_pos : 0 < C_core := by dsimp [C_core]; positivity [Real.pi_pos, xiStar_pos, hAxi]
  have hCore_bd : ∀ τ ∈ Ioi (0 : ℝ), ‖gwDualRightCore prob ε τ‖ ≤ C_core * lowerWeps ε (Real.tanh (π * τ / 4)) := by
    intro τ hτ
    have hmt_n : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
        lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
    have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
      unfold edgeF'
      exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
    have hq_le1 : nullAmp prob (xT τ) ≤ 1 := by
      unfold nullAmp
      exact prob.nullPoly_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos τ]))
    have hq_nn : 0 ≤ nullAmp prob (xT τ) := by
      unfold nullAmp
      exact (prob.nullPoly_pos (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos τ]))).le
    unfold gwDualRightCore
    rw [norm_mul, norm_mul, hmt_n,
      show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity [hq_nn, (vD_pos τ).le])]
    have hfac : C_core * nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ ≤ C_core := by
      have h1 : nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ ≤ 1 := by
        calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hq_le1 (Real.sqrt_le_one.mpr hF'_le1)
              (Real.sqrt_nonneg _) zero_le_one) (vD_le_one τ) (vD_pos τ).le (by norm_num)
          _ = 1 := by ring
      nlinarith [hCcore_pos]
    exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
  have hBpow_bd : ∀ τ ∈ Ioi (0 : ℝ),
      ‖gwDualRightBpow prob τ‖ ≤ (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) := by
    intro τ hτ
    have hv : 0 ≤ vT τ := vT_nonneg (mem_Ioi.mp hτ).le
    unfold gwDualRightBpow
    rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have h12 : ‖((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)‖ ≤ √(1 + vT τ) :=
      norm_cpow_half_v_add_half_I_le hv
    have hnb : ‖(vT τ : ℂ) + Complex.I / 2‖ ≤ 1 + vT τ := by
      have : (vT τ : ℂ) + Complex.I / 2 = (vT τ : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_add_mul_I, Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hpow : ‖(vT τ : ℂ) + Complex.I / 2‖ ^ (prob.w - 1) ≤ (1 + vT τ) ^ (prob.w - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hnb (prob.w - 1)
    rw [Real.rpow_add (by linarith : 0 < 1 + vT τ), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    calc ‖((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)‖ * ‖(vT τ : ℂ) + Complex.I / 2‖ ^ (prob.w - 1)
        ≤ √(1 + vT τ) * (1 + vT τ) ^ (prob.w - 1) :=
          mul_le_mul h12 hpow (pow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)
      _ = (1 + vT τ) ^ (prob.w - 1) * √(1 + vT τ) := mul_comm _ _
  let PsiR : ℝ → ℂ := fun τ => gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)
  let Mainτ : ℝ → ℂ := fun τ =>
    gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
      edgeTwoIntegral prob c g (vT τ) *
      Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))
  have hMain_eq_int : ∀ τ ∈ Ioi (0 : ℝ),
      Mainτ τ = ∫ x' in Ioi (xiStar / 2), gwDualRightFub2 prob c ε g τ x' := by
    intro τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have heq : EqOn (fun x' => gwDualRightFub2 prob c ε g τ x')
        (fun x' => (gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
            edgeLeadingPref prob.w (vT τ) *
            Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))) *
          (((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
            ((1 : ℂ) - ((gwOmega prob x' / c : ℝ) : ℂ) -
              (3 * Complex.I * ((4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
                (32 * (π : ℂ) * (c : ℂ) * (x' : ℂ) * ((vT τ : ℂ) + Complex.I / 2))) *
            Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ)) *
            ((2 * c * x' / 3 : ℝ) : ℂ))) (Ioi (xiStar / 2)) := fun x' hx' => by
      dsimp only
      rw [gwDualRightFub2_eq prob hc0 g hτ_pos (mem_Ioi.mp hx')]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul]
    dsimp [Mainτ]; unfold edgeTwoIntegral; ring
  have hMain_int : IntegrableOn Mainτ (Ioi 0) := by
    have hL : IntegrableOn (fun τ => ∫ x' in Ioi (xiStar / 2), gwDualRightFub2 prob c ε g τ x') (Ioi 0) :=
      hF2_int.integral_prod_left
    exact hL.congr_fun (fun τ hτ => (hMain_eq_int τ hτ).symm) measurableSet_Ioi
  have hMain_eval : ∫ τ in Ioi (0 : ℝ), (Mainτ τ).re =
      gwDualPref prob c * ∫ x' in Ioi (xiStar / 2),
        g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) *
          ((1 - gwOmega prob x' / c) * gwKedgeEps prob.w (nullAmp prob) c ε x' -
            (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c)) *
              gwKedge1Eps prob.w (nullAmp prob) c ε x') *
          (2 * c * x' / 3) := by
    have hre1 : ∫ τ in Ioi (0 : ℝ), (Mainτ τ).re = (∫ τ in Ioi (0 : ℝ), Mainτ τ).re := integral_re hMain_int
    have hswap := MeasureTheory.integral_integral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioi (xiStar / 2))) (f := fun τ x' => gwDualRightFub2 prob c ε g τ x') hF2_int
    have hMain_swap : ∫ τ in Ioi (0 : ℝ), Mainτ τ =
        ∫ x' in Ioi (xiStar / 2), ∫ τ in Ioi (0 : ℝ), gwDualRightFub2 prob c ε g τ x' := by
      rw [setIntegral_congr_fun measurableSet_Ioi hMain_eq_int]; exact hswap
    have hGx_int : IntegrableOn (fun x' => ∫ τ in Ioi (0 : ℝ), gwDualRightFub2 prob c ε g τ x')
        (Ioi (xiStar / 2)) := hF2_int.integral_prod_right
    have hre2 : (∫ x' in Ioi (xiStar / 2), ∫ τ in Ioi (0 : ℝ), gwDualRightFub2 prob c ε g τ x').re =
        ∫ x' in Ioi (xiStar / 2), (∫ τ in Ioi (0 : ℝ), gwDualRightFub2 prob c ε g τ x').re :=
      (integral_re hGx_int).symm
    rw [hre1, hMain_swap, hre2, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x' hx' => ?_
    have hx'_le : xiStar / 2 ≤ x' := (mem_Ioi.mp hx').le
    obtain ⟨_, hcov0⟩ := gwKedgeEps_integrable_and_tau_eq prob c hε hx'_le
    obtain ⟨_, hcov1⟩ := gwKedge1Eps_integrable_and_tau_eq prob c hε hx'_le
    obtain ⟨hq0_pos, _⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
    set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
    have h_τ0 : IntegrableOn (fun τ : ℝ =>
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) (Ioi 0) := by
      refine (hW_int.const_mul (1 / q₀)).mono' ?_ ?_
      · exact (((continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x').comp continuous_vT.continuousOn
          fun τ hτ => vT_nonneg (mem_Ioi.mp hτ).le).mul
          (Complex.continuous_ofReal.comp continuous_vD).continuousOn).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        exact gwKedgeEpsIntegrand_vT_norm_le prob hx'_le (mem_Ioi.mp hτ).le
    have h_τ1 : IntegrableOn (fun τ : ℝ =>
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
          ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)) (Ioi 0) := by
      have hc1_inv : ContinuousOn (fun τ : ℝ => ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹) (Ioi 0) :=
        (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_vT))).continuousOn.inv₀
          fun τ _ h => by have := congrArg Complex.re h; simp at this
      refine h_τ0.norm.mono' ?_ ?_
      · exact ((((continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x').comp continuous_vT.continuousOn
          fun τ hτ => vT_nonneg (mem_Ioi.mp hτ).le).mul hc1_inv).mul
          (Complex.continuous_ofReal.comp continuous_vD).continuousOn).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
        rw [mul_assoc (gwKedgeEpsIntegrand _ _ _ _ _ _), mul_comm _ (vD τ : ℂ), ← mul_assoc, norm_mul]
        have hinv1 : ‖((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          refine inv_le_one_of_one_le₀ ?_
          rw [show (1 : ℂ) - 2 * Complex.I * (vT τ : ℂ) =
            (1 : ℝ) + ((-2 * vT τ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_add_mul_I]
          exact Real.one_le_sqrt.mpr (by nlinarith)
        exact mul_le_of_le_one_right (norm_nonneg _) hinv1
    have hτ_fac : ∫ τ in Ioi (0 : ℝ), gwDualRightFub2 prob c ε g τ x' =
        ((gwDualPref prob c * -(√(2 * c / 3)) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
          ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
          (((∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) *
              ((1 - gwOmega prob x' / c : ℝ) : ℂ)) -
            ((∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
                ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)) *
              ((3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c) : ℝ) : ℂ))) := by
      dsimp [gwDualRightFub2]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub (h_τ0.mul_const _) (h_τ1.mul_const _),
        MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
    rw [hτ_fac, ← hcov0, ← hcov1]
    set z0 : ℂ := Complex.exp (Complex.I * (π : ℂ) / 4) *
      ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v
    set z1 : ℂ := Complex.exp (Complex.I * (π : ℂ) / 4) *
      ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v *
        ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹
    set r1 : ℝ := 1 - gwOmega prob x' / c
    set r2 : ℝ := 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c)
    set gx : ℝ := g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3)
    have hid : ((gwDualPref prob c * -(√(2 * c / 3)) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        (gx : ℂ) * ((∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v) * (r1 : ℂ) -
          (∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v *
            ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹) * (r2 : ℂ)) =
        ((gwDualPref prob c * gx * (-(√(2 * c / 3))) : ℝ) : ℂ) * (z0 * (r1 : ℂ) - z1 * (r2 : ℂ)) := by
      dsimp [z0, z1]; push_cast; ring
    have hre_mul_r : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => by simp
    rw [hid, Complex.re_ofReal_mul, Complex.sub_re, hre_mul_r, hre_mul_r]
    dsimp [gx, r1, r2, z0, z1]
    unfold gwKedgeEps gwKedge1Eps
    ring
  have hcov_t' : ∫ x' in Ioi (xiStar / 2),
        g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) *
          ((1 - gwOmega prob x' / c) * gwKedgeEps prob.w (nullAmp prob) c ε x' -
            (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x' * c)) *
              gwKedge1Eps prob.w (nullAmp prob) c ε x') *
          (2 * c * x' / 3) =
      ∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
        g t' * prob.cardyV (c / 12) t' *
          ((1 - gwOmega prob (√(3 * t' / c)) / c) *
              gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
            (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
              gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c))) := by
    let φx : ℝ → ℝ := fun x' => c * x' ^ 2 / 3
    let φx' : ℝ → ℝ := fun x' => 2 * c * x' / 3
    have hderiv : ∀ x' ∈ Ioi (xiStar / 2), HasDerivWithinAt φx (φx' x') (Ioi (xiStar / 2)) x' := fun x' _ =>
      ((((hasDerivAt_id' x').pow 2).const_mul c).div_const 3).congr_deriv (by dsimp [φx']; ring) |>.hasDerivWithinAt
    have hinj : InjOn φx (Ioi (xiStar / 2)) := fun a ha b hb hab => by
      have hsq : a ^ 2 = b ^ 2 := by dsimp [φx] at hab; nlinarith [hc0]
      nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb, xiStar_pos]
    have him : φx '' Ioi (xiStar / 2) = Ioi (c * (xiStar / 2) ^ 2 / 3) := by
      ext t; constructor
      · rintro ⟨x', hx', rfl⟩
        show c * (xiStar / 2) ^ 2 / 3 < c * x' ^ 2 / 3
        have := mem_Ioi.mp hx'; have := xiStar_pos; gcongr
      · intro ht
        have ht_gt : c * (xiStar / 2) ^ 2 / 3 < t := mem_Ioi.mp ht
        refine ⟨√(3 * t / c), mem_Ioi.mpr ?_, ?_⟩
        · rw [Real.lt_sqrt (by positivity [xiStar_pos]), lt_div_iff₀ hc0]; linarith
        · have ht_pos : 0 < t := lt_trans (by positivity [xiStar_pos]) ht_gt
          dsimp [φx]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := φx) (f' := φx')
      (g := fun t' => g t' * prob.cardyV (c / 12) t' *
        ((1 - gwOmega prob (√(3 * t' / c)) / c) *
            gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
          (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
            gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c))))
      measurableSet_Ioi hderiv hinj
    rw [him] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun x' hx' => ?_
    have hpos : 0 < φx' x' := by
      have hx'_pos : 0 < x' := lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hx')
      dsimp [φx']; positivity
    have hx_eq : √(3 * φx x' / c) = x' := by
      dsimp [φx]; rw [show 3 * (c * x' ^ 2 / 3) / c = x' ^ 2 by field_simp [hc0.ne'],
        Real.sqrt_sq (by linarith [mem_Ioi.mp hx', xiStar_pos])]
    rw [smul_eq_mul, abs_of_pos hpos, hx_eq]; dsimp [φx, φx']; ring
  have hrem_pt : ∀ τ ∈ Ioi (0 : ℝ),
      ‖(PsiR τ).re - (Mainτ τ).re‖ ≤ (C_core * (C_H * M / c ^ 2)) * lowerWeps ε (Real.tanh (π * τ / 4)) := by
    intro τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hPsi_eq : PsiR τ = gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
        hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) :=
      gwDualRightCore_def_eq prob hτ_pos g
    have hdiff : PsiR τ - Mainτ τ =
        gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
          (hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) -
            edgeTwoIntegral prob c g (vT τ)) *
          Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by
      rw [hPsi_eq]; dsimp [Mainτ]; ring
    have hexp1 : ‖Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))‖ = 1 := by
      rw [Complex.norm_exp]; simp [edgePhi0Blaschke_re_edge]
    have hH_err := hH_two hc_H' hg (vT_nonneg hτ_pos.le)
    have h1v_pos : 0 < (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith [vT_nonneg hτ_pos.le]) _
    calc ‖(PsiR τ).re - (Mainτ τ).re‖
        = |(PsiR τ - Mainτ τ).re| := by rw [Real.norm_eq_abs, Complex.sub_re]
      _ ≤ ‖PsiR τ - Mainτ τ‖ := Complex.abs_re_le_norm _
      _ = ‖gwDualRightCore prob ε τ‖ * ‖gwDualRightBpow prob τ‖ *
            ‖hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) - edgeTwoIntegral prob c g (vT τ)‖ := by
          rw [hdiff, norm_mul, norm_mul, norm_mul, hexp1, mul_one]
      _ ≤ (C_core * lowerWeps ε (Real.tanh (π * τ / 4))) *
            (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) *
            (C_H * M / (c ^ 2 * (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)))) := by
          have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
          have h12 : ‖gwDualRightCore prob ε τ‖ * ‖gwDualRightBpow prob τ‖ ≤
              (C_core * lowerWeps ε (Real.tanh (π * τ / 4))) *
                (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) :=
            mul_le_mul (hCore_bd τ hτ) (hBpow_bd τ hτ) (norm_nonneg _)
              (mul_nonneg hCcore_pos.le hW_nn)
          exact mul_le_mul h12 hH_err (norm_nonneg _)
            (mul_nonneg (mul_nonneg hCcore_pos.le hW_nn) h1v_pos.le)
      _ = (C_core * (C_H * M / c ^ 2)) * lowerWeps ε (Real.tanh (π * τ / 4)) := by
          have hdiv : (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) /
              (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) = 1 := div_self h1v_pos.ne'
          calc (C_core * lowerWeps ε (Real.tanh (π * τ / 4))) *
                (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) *
                (C_H * M / (c ^ 2 * (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))))
              = (C_core * (C_H * M / c ^ 2)) * lowerWeps ε (Real.tanh (π * τ / 4)) *
                  ((1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) /
                    (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))) := by ring
            _ = (C_core * (C_H * M / c ^ 2)) * lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [hdiv, mul_one]
  have hPsiR_cont : ContinuousOn PsiR (Ioi 0) := by
    have hPsi_eq : EqOn PsiR (fun τ =>
        gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
          hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
          Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))) (Ioi 0) :=
      fun τ hτ => gwDualRightCore_def_eq prob (mem_Ioi.mp hτ) g
    have htanh_c : Continuous fun τ : ℝ => Real.tanh (π * τ / 4) := by
      have : (fun τ : ℝ => Real.tanh (π * τ / 4)) = fun τ => Real.sinh (π * τ / 4) / Real.cosh (π * τ / 4) :=
        funext fun _ => Real.tanh_eq_sinh_div_cosh _
      rw [this]
      exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop))
        fun _ => (Real.cosh_pos _).ne'
    have hmt_c : Continuous fun τ : ℝ => lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 := by
      refine Continuous.pow ?_ 2
      unfold lowerMt
      refine (continuous_const.mul (continuous_const.add ((continuous_const.mul
        (Complex.continuous_ofReal.comp htanh_c)).pow 2))).div
        ((continuous_const.add ((continuous_const.mul (Complex.continuous_ofReal.comp htanh_c)).pow 2)).add
          (continuous_const.mul (continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp htanh_c))))) fun τ => by
          intro h
          set y := Real.tanh (π * τ / 4)
          rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
            ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
          have hy2 : y ^ 2 < 1 := tanh_sq_lt_one _
          nlinarith [hε.1]
    have harg_c : Continuous fun τ : ℝ =>
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) :=
      (continuousOn_exp_I_arg_goutWA prob.w hA).comp_continuous htanh_c fun τ =>
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have hxT_c : Continuous xT := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xT t).continuousAt
    have hF'_c : Continuous edgeF' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF' t).continuousAt
    have hq_c : Continuous (nullAmp prob) := by
      have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
        funext (nullAmp_eq_prod prob)
      rw [this]; fun_prop
    have hCore_c : ContinuousOn (gwDualRightCore prob ε) (Ioi 0) := by
      unfold gwDualRightCore
      exact ((Complex.continuous_ofReal.comp
        ((((continuous_const.mul (hq_c.comp hxT_c)).mul
          (Real.continuous_sqrt.comp (hF'_c.comp continuous_vT))).mul continuous_vD))).mul hmt_c |>.mul
        harg_c).continuousOn
    have hb_c : Continuous fun τ : ℝ => (vT τ : ℂ) + Complex.I / 2 :=
      (Complex.continuous_ofReal.comp continuous_vT).add continuous_const
    have hBpow_c : ContinuousOn (gwDualRightBpow prob) (Ioi 0) := by
      unfold gwDualRightBpow
      have hcp : ContinuousOn (fun τ : ℝ => ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)) (Ioi 0) := fun τ _ => by
        have h1 : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((vT τ : ℂ) + Complex.I / 2) :=
          ((differentiableAt_id (x := (vT τ : ℂ) + Complex.I / 2)).cpow_const
            (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp : ((vT τ : ℂ) + Complex.I / 2).im ≠ 0)))).continuousAt
        exact (ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
          (f := fun τ : ℝ => (vT τ : ℂ) + Complex.I / 2) h1 (hb_c.continuousAt (x := τ))).continuousWithinAt
      exact hcp.mul ((continuous_const.mul hb_c).pow _).continuousOn
    have hH_c : ContinuousOn (fun τ : ℝ => hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2)) (Ioi 0) :=
      (hH_cont hc_cont' hg).comp hb_c.continuousOn fun τ _ => by simp
    have hBl_c : ContinuousOn (fun τ : ℝ =>
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))) (Ioi 0) := by
      have heq_bl : EqOn (fun τ : ℝ =>
            Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))))
          (fun τ : ℝ => Complex.exp (Complex.I *
            ((c * (4 * π / 3 * xT τ * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ))) (Ioi 0) := fun τ hτ => by
        dsimp only; congr 1
        have hx_gt : xiStar ≤ xT τ := (xT_gt_xiStar (mem_Ioi.mp hτ)).le
        have hv_tip : vTip (xT τ) = vT τ := vTip_xT (mem_Ioi.mp hτ).le
        have hb_eq : bTip (xT τ) = (vT τ : ℂ) + Complex.I / 2 := by unfold bTip; rw [hv_tip]
        have hre0 : (edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)).re = 0 := edgePhi0Blaschke_re_edge (vT τ)
        have hbl_eq : edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2) =
            Complex.I * ((edgePhi0Blaschke (bTip (xT τ))).im : ℂ) := by
          apply Complex.ext <;> simp [hre0, hb_eq]
        have hpl := phaseLock_identity hx_gt
        rw [hv_tip] at hpl
        have him_eq : (edgePhi0Blaschke (bTip (xT τ))).im = 2 * π * cumulN (xT τ) - 4 * π / 3 * xT τ * vT τ := by
          linarith
        rw [hbl_eq, him_eq]; push_cast; ring
      have hxN_c : ContinuousOn (fun τ : ℝ => cumulN (xT τ)) (Ioi 0) :=
        continuousOn_cumulN.comp hxT_c.continuousOn fun τ hτ => (xT_gt_xiStar (mem_Ioi.mp hτ)).le
      exact (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
          (((continuousOn_const.mul hxT_c.continuousOn).mul continuous_vT.continuousOn).sub
            (continuousOn_const.mul hxN_c)))))).congr heq_bl
    exact (((hCore_c.mul hBpow_c).mul hH_c).mul hBl_c).congr hPsi_eq
  have hPsiR_int : IntegrableOn (fun τ => (PsiR τ).re) (Ioi 0) := by
    refine ((hW_int.const_mul (C_core * (C_H * M / c ^ 2))).add (Complex.reCLM.integrable_comp hMain_int).norm).mono' ?_ ?_
    · exact (Complex.continuous_re.comp_continuousOn hPsiR_cont).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h1 := hrem_pt τ hτ
      have htri : |(PsiR τ).re| ≤ |(PsiR τ).re - (Mainτ τ).re| + |(Mainτ τ).re| := by
        have := abs_add_le ((PsiR τ).re - (Mainτ τ).re) (Mainτ τ).re
        simpa using this
      simpa [Real.norm_eq_abs] using htri.trans (add_le_add h1 le_rfl)
  have hrem_int : IntegrableOn (fun τ => (PsiR τ).re - (Mainτ τ).re) (Ioi 0) :=
    hPsiR_int.sub (Complex.reCLM.integrable_comp hMain_int)
  let E : ℝ := (∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)) / gwDualPref prob c
  refine ⟨E, ?_, ?_⟩
  · have hratio : C_core * 7 / gwDualPref prob c = 7 * (2 : ℝ) ^ (prob.w - 1) * √c / (π * √3) := by
      dsimp [C_core]; unfold gwDualPref
      rw [mul_pow]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
        (Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr xiStar_pos).ne',
        hAxi.ne', (pow_pos xiStar_pos (prob.w - 1)).ne', Real.pi_pos.ne']
    have hpow : √c / c ^ 2 = 1 / c ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two c, ← Real.rpow_sub hc0,
        show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hc0.le, ← one_div]
    have hM_nn : 0 ≤ M := prob.cardyNorm_nonneg (by linarith [prob.totalShift_nonneg]) g
    have hrem_abs : |∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)| ≤
        C_core * (C_H * M / c ^ 2) * (7 * Real.log (2 / ε)) := by
      calc |∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)|
          = ‖∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ τ in Ioi (0 : ℝ), ‖(PsiR τ).re - (Mainτ τ).re‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ τ in Ioi (0 : ℝ), (C_core * (C_H * M / c ^ 2)) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
            setIntegral_mono_on hrem_int.norm (hW_int.const_mul _) measurableSet_Ioi hrem_pt
        _ = (C_core * (C_H * M / c ^ 2)) * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (C_core * (C_H * M / c ^ 2)) * (7 * Real.log (2 / ε)) :=
            mul_le_mul_of_nonneg_left hW_le (by positivity)
    calc |E| = |∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)| / gwDualPref prob c := by
          dsimp [E]; rw [abs_div, abs_of_pos hC₀]
      _ ≤ (C_core * (C_H * M / c ^ 2) * (7 * Real.log (2 / ε))) / gwDualPref prob c :=
          div_le_div_of_nonneg_right hrem_abs hC₀.le
      _ = (C_core * 7 / gwDualPref prob c) * (C_H * M * Real.log (2 / ε) / c ^ 2) := by ring
      _ = (7 * (2 : ℝ) ^ (prob.w - 1) * √c / (π * √3)) * (C_H * M * Real.log (2 / ε) / c ^ 2) := by rw [hratio]
      _ = C_out * M * (Real.log (2 / ε) * (√c / c ^ 2)) := by dsimp [C_out]; ring
      _ = C_out * M * (Real.log (2 / ε) / c ^ (3 / 2 : ℝ)) := by rw [hpow]; ring
  · have hsplit : ∫ τ in Ioi (0 : ℝ), (PsiR τ).re =
        ∫ τ in Ioi (0 : ℝ), ((Mainτ τ).re + ((PsiR τ).re - (Mainτ τ).re)) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
    have hMain_re_int : IntegrableOn (fun τ => (Mainτ τ).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hMain_int
    dsimp only [E]
    rw [show (∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)).re) =
        ∫ τ in Ioi (0 : ℝ), (PsiR τ).re from rfl, hsplit,
      MeasureTheory.integral_add hMain_re_int hrem_int, hMain_eval, hcov_t', mul_add,
      mul_div_cancel₀ _ hC₀.ne']

/-! ### 4. Unconditional general-weight Cauchy dual identity (`cts:dual-id`, `ctu:five` lower half) -/

/-- Un-normalized general-weight Cauchy dual identity (`cts:dual-id` / `ctu:main` Step 0 before
dividing by `M[g]`). -/
lemma fixedWeight_dual_id_unnorm (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      |(∫ t in Ioi (c * xiStar ^ 2 / 3),
          g t * prob.cardyV (c / 12) t * (1 - gwOmega prob (√(3 * t / c)) / c) *
            lowerWeps ε (lowerY (√(3 * t / c))) *
            Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
              2 * π * c * cumulN (√(3 * t / c)))) +
       (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
          g t' * prob.cardyV (c / 12) t' *
            ((1 - gwOmega prob (√(3 * t' / c)) / c) *
                gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
              (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
                gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c))))| ≤
        C * prob.cardyNorm (c / 12) g *
          (c ^ (-2 : ℝ) + c ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε)) := by
  obtain ⟨cL, CL, hcL, hCL, hL⟩ := fixedWeight_dual_left_integral_eq prob
  obtain ⟨cR, CR, hcR, hCR, hR⟩ := fixedWeight_dual_right_integral_eq prob
  obtain ⟨cC, hcC, hC⟩ := gwDual_contour_eq prob
  refine ⟨max (max cL cR) cC, max CL CR, hcL.trans ((le_max_left _ _).trans (le_max_left _ _)),
    by positivity, ?_⟩
  intro c hc g hg ε hε
  have hcL' : cL ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcR' : cR ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcC' : cC ≤ c := (le_max_right _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hcL.trans hcL'
  have hc0 : 0 < c := by linarith [(le_max_left _ _).trans hcm]
  have hC₀ : 0 < gwDualPref prob c := gwDualPref_pos prob hc0
  obtain ⟨EL, hEL_bd, hEL_eq⟩ := hL hcL' hε.1 hg
  obtain ⟨ER, hER_bd, hER_eq⟩ := hR hcR' hg hε
  have hcontour := hC hcC' hε.1 hg
  rw [hEL_eq, hER_eq] at hcontour
  have hsum_eq :
      (∫ t in Ioi (c * xiStar ^ 2 / 3),
          g t * prob.cardyV (c / 12) t * (1 - gwOmega prob (√(3 * t / c)) / c) *
            lowerWeps ε (lowerY (√(3 * t / c))) *
            Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
              2 * π * c * cumulN (√(3 * t / c)))) +
       (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
          g t' * prob.cardyV (c / 12) t' *
            ((1 - gwOmega prob (√(3 * t' / c)) / c) *
                gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
              (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
                gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c)))) = -(EL + ER) := by
    nlinarith [hC₀]
  rw [hsum_eq, abs_neg]
  have hc2 : (1 : ℝ) / c ^ 2 = c ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hc0.le, Real.rpow_two, one_div]
  have hc32 : Real.log (2 / ε) / c ^ (3 / 2 : ℝ) = c ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε) := by
    rw [Real.rpow_neg hc0.le, div_eq_mul_inv, mul_comm]
  have hM_nn : 0 ≤ prob.cardyNorm (c / 12) g :=
    prob.cardyNorm_nonneg (by linarith [(le_max_right _ _).trans hcm, prob.totalShift_nonneg]) g
  have hlog_nn : 0 ≤ Real.log (2 / ε) := by
    have : 1 < 2 / ε := by rw [lt_div_iff₀ hε.1]; linarith [hε.2]
    exact (Real.log_pos this).le
  have ht1_nn : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  have ht2_nn : 0 ≤ c ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε) :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) hlog_nn
  calc |EL + ER| ≤ |EL| + |ER| := abs_add_le EL ER
    _ ≤ CL * prob.cardyNorm (c / 12) g / c ^ 2 +
          CR * prob.cardyNorm (c / 12) g * (Real.log (2 / ε) / c ^ (3 / 2 : ℝ)) :=
        add_le_add hEL_bd hER_bd
    _ = CL * prob.cardyNorm (c / 12) g * c ^ (-2 : ℝ) +
          CR * prob.cardyNorm (c / 12) g * (c ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε)) := by
        rw [← hc2, hc32]; ring
    _ ≤ max CL CR * prob.cardyNorm (c / 12) g * c ^ (-2 : ℝ) +
          max CL CR * prob.cardyNorm (c / 12) g * (c ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn) ht1_nn)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn) ht2_nn)
    _ = _ := by ring

/-- **Paper labels `cts:dual-id`, `ctu:five` lower half, `ctu:main` Step 0**:
Unconditional general-weight Cauchy dual identity, uniform in `ε ∈ (0, 1/2)`, for every
`prob : FixedWeightProblem`. -/
theorem fixedWeight_dual_id (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
      (∃ t : ℝ, 0 ≤ t ∧ g t ≠ 0) →
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      |(∫ t in Ioi (c * xiStar ^ 2 / 3),
          (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
            (1 - gwOmega prob (√(3 * t / c)) / c) *
            lowerWeps ε (lowerY (√(3 * t / c))) *
            Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
              2 * π * c * cumulN (√(3 * t / c)))) +
       (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
          (g t' * prob.cardyV (c / 12) t' / prob.cardyNorm (c / 12) g) *
            ((1 - gwOmega prob (√(3 * t' / c)) / c) *
                gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
              (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
                gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c))))| ≤
        C * (c ^ (-2 : ℝ) + c ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε)) := by
  obtain ⟨c₀, C, hc₀, hC, hu⟩ := fixedWeight_dual_id_unnorm prob
  refine ⟨c₀, C, hc₀, hC, ?_⟩
  intro c hc g hg hnz ε hε
  have hshift : prob.totalShift ≤ c / 12 := by
    have := (le_max_right _ _).trans (hc₀.trans hc); linarith [prob.totalShift_nonneg]
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := cardyNorm_pos_of_nonzero_general prob hshift hg hnz
  set M := prob.cardyNorm (c / 12) g
  have h1_congr : EqOn
      (fun t : ℝ => (g t * prob.cardyV (c / 12) t / M) *
        (1 - gwOmega prob (√(3 * t / c)) / c) *
        lowerWeps ε (lowerY (√(3 * t / c))) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
          2 * π * c * cumulN (√(3 * t / c))))
      (fun t : ℝ => M⁻¹ * (g t * prob.cardyV (c / 12) t *
        (1 - gwOmega prob (√(3 * t / c)) / c) *
        lowerWeps ε (lowerY (√(3 * t / c))) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
          2 * π * c * cumulN (√(3 * t / c))))) (Ioi (c * xiStar ^ 2 / 3)) := fun _ _ => by ring
  have h2_congr : EqOn
      (fun t' : ℝ => (g t' * prob.cardyV (c / 12) t' / M) *
        ((1 - gwOmega prob (√(3 * t' / c)) / c) *
            gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
          (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
            gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c))))
      (fun t' : ℝ => M⁻¹ * (g t' * prob.cardyV (c / 12) t' *
        ((1 - gwOmega prob (√(3 * t' / c)) / c) *
            gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) -
          (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
            gwKedge1Eps prob.w (nullAmp prob) c ε (√(3 * t' / c)))))
      (Ioi (c * (xiStar / 2) ^ 2 / 3)) := fun _ _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1_congr, MeasureTheory.integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi h2_congr, MeasureTheory.integral_const_mul,
    ← mul_add, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), ← div_eq_inv_mul, div_le_iff₀ hM_pos]
  exact (hu hc hg hε).trans_eq (by ring)

/-- **Paper labels `cts:dual-id`, `ctu:five` lower half**: general-weight dual identity
specialized to `ε = c⁻²`, in the notation `lowerSc`, `gwOmega`, and `fixedWeightDualW`. -/
theorem fixedWeight_dual_id_eps (prob : FixedWeightProblem) :
    ∃ cc C : ℝ, max 10000 (24 * prob.totalShift) ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
          |(∫ t in Ioi (virasoroDeltaChart c 0),
              (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                ((1 - gwOmega prob (√(3 * t / c)) / c) *
                  lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))) +
            (∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3),
              (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                fixedWeightDualW prob c t)| ≤
            C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨c₀, C, hc₀, hC, hD⟩ := fixedWeight_dual_id prob
  refine ⟨max c₀ (max 10000 (24 * prob.totalShift)), 14 * C, le_max_right _ _, by positivity,
    fun {c T g} hc hwf => ?_⟩
  have hc_0 : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc10000 : 10000 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith only [hc10000]
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hD' := hD hc_0 hwf.1 hwf.2.1 hε
  have hΔ0 : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have h1 : (∫ t in Ioi (virasoroDeltaChart c 0),
      (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
        ((1 - gwOmega prob (√(3 * t / c)) / c) *
          lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))) =
      ∫ t in Ioi (c * xiStar ^ 2 / 3),
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
          (1 - gwOmega prob (√(3 * t / c)) / c) *
          lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
          Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
            2 * π * c * cumulN (√(3 * t / c))) := by
    rw [hΔ0]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => by unfold lowerSc; ring
  have h2 : (∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3),
      (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * fixedWeightDualW prob c t) =
      ∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
        (g t' * prob.cardyV (c / 12) t' / prob.cardyNorm (c / 12) g) *
          ((1 - gwOmega prob (√(3 * t' / c)) / c) *
              gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t' / c)) -
            (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c) * c)) *
              gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t' / c))) := rfl
  rw [h1, h2]
  refine hD'.trans ?_
  have hc16 : 1 ≤ c ^ (1 / 6 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
  have hlog : Real.log (2 / c ^ (-2 : ℝ)) ≤ 13 * c ^ (1 / 6 : ℝ) := by
    have e : 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2l : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
    have hlc : Real.log c ≤ c ^ (1 / 6 : ℝ) / (1 / 6) := Real.log_le_rpow_div hc0.le (by norm_num)
    have hlc' : Real.log c ≤ 6 * c ^ (1 / 6 : ℝ) := by
      have : c ^ (1 / 6 : ℝ) / (1 / 6) = 6 * c ^ (1 / 6 : ℝ) := by ring
      linarith only [hlc, this]
    push_cast
    nlinarith only [h2l, hlc', hc16]
  have hm : c ^ (-(3 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc0]; congr 1; norm_num
  have h2le : c ^ (-2 : ℝ) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hlog_bd : c ^ (-(3 / 2 : ℝ)) * Real.log (2 / c ^ (-2 : ℝ)) ≤ 13 * c ^ (-(4 / 3 : ℝ)) := by
    calc c ^ (-(3 / 2 : ℝ)) * Real.log (2 / c ^ (-2 : ℝ))
        ≤ c ^ (-(3 / 2 : ℝ)) * (13 * c ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hc0.le _)
      _ = 13 * (c ^ (-(3 / 2 : ℝ)) * c ^ (1 / 6 : ℝ)) := by ring
      _ = 13 * c ^ (-(4 / 3 : ℝ)) := by rw [hm]
  nlinarith only [hC, h2le, hlog_bd]

/-! ### 5. Exact Virasoro re-derivations from the general-weight theorems -/

private lemma gwDualPref_virasoroProblem (c : ℝ) :
    gwDualPref virasoroProblem c = virasoroDualPref c := by
  unfold gwDualPref virasoroDualPref
  rw [virasoroProblem_w, nullAmp_virasoroProblem]
  simp only [Nat.sub_self, pow_zero, show -4 * π * xiStar = -(4 * π * xiStar) by ring]
  ring

private lemma gwDualPsi_virasoroProblem_right_eq {c' ε τ : ℝ} (hc' : 0 ≤ c') (hε : 0 ≤ ε)
    (g : ℝ → ℝ) (hτ : 0 < τ) :
    gwDualPsi virasoroProblem c' ε 0 g (1 - (τ : ℂ) * Complex.I) =
      lowerDualPsi c' ε 0 g (1 - (τ : ℂ) * Complex.I) := by
  rw [gwDualRightCore_def_eq virasoroProblem hτ g, lowerDualPsi_right_factor_eq hε g hτ]
  unfold lowerDualRightCore
  rw [virasoroProblem_w, nullAmp_virasoroProblem, nullAmp_virasoroProblem,
    hankelContinuationW_one_eq hc', goutWA_virasoroProblem_eq]
  have hy_pos : Real.tanh (π * τ / 4) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) (Real.cosh_pos _),
      Real.tanh_lt_one _⟩
  have hy_mem : Real.tanh (π * τ / 4) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy_pos.1], hy_pos.2⟩
  have harg : Complex.exp (Complex.I * (Complex.arg (Gout (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) =
      Complex.exp (Complex.I * (thetaOut (Real.tanh (π * τ / 4)) : ℂ)) := by
    have hpol := gout_polar hy_pos
    have h1 := Complex.norm_mul_exp_arg_mul_I (Gout (Complex.I * (Real.tanh (π * τ / 4) : ℂ)))
    rw [gout_modulus hy_pos, mul_comm (Complex.arg _ : ℂ) Complex.I] at h1
    have h2 : ((Wslit (Real.tanh (π * τ / 4)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (Gout (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) =
        ((Wslit (Real.tanh (π * τ / 4)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (thetaOut (Real.tanh (π * τ / 4)) : ℂ)) := by
      rw [h1, hpol]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Wslit_pos' hy_pos).ne') h2
  rw [harg]
  simp only [Nat.sub_self, pow_zero, mul_one,
    show -4 * π * xiStar = -(4 * π * xiStar) by ring,
    show -4 * π * xT τ = -(4 * π * xT τ) by ring]

/-- Right-edge integral reduction of `cts:dual-id` (re-derived from
`fixedWeight_dual_right_integral_eq virasoroProblem`). -/
lemma lowerDualPsi_right_integral_eq :
    ∃ c₀ C : ℝ, 10000 ≤ c₀ ∧ 0 < C ∧ ∀ {c' : ℝ}, c₀ ≤ c' →
      ∀ {g : ℝ → ℝ}, TestClass virasoroProblem (c' / 12) g →
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      ∃ E : ℝ, |E| ≤ C * virasoroProblem.cardyNorm (c' / 12) g *
          (Real.log (2 / ε) / c' ^ (3 / 2 : ℝ)) ∧
        ∫ τ in Ioi (0 : ℝ), (lowerDualPsi c' ε 0 g (1 - (τ : ℂ) * Complex.I)).re =
          virasoroDualPref c' *
            ((∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
                g t' * Bessel.besselV (c' / 12) t' *
                  ((1 - virasoroV1 (√(3 * t' / c')) /
                      (c' * (1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2)) *
                    virasoroKedgeEps c' ε (√(3 * t' / c')) +
                    (3 / (16 * π * √(3 * t' / c') * c')) *
                      virasoroKedge1Eps c' ε (√(3 * t' / c')))) + E) := by
  obtain ⟨c₀, C, _, hC, hR⟩ := fixedWeight_dual_right_integral_eq virasoroProblem
  refine ⟨max 10000 c₀, C, le_max_left _ _, hC, fun {c'} hc' {g} hg {ε} hε => ?_⟩
  have hc10k : 10000 ≤ c' := (le_max_left _ _).trans hc'
  have hc0 : 0 < c' := by linarith
  have ha : (2 : ℝ) ≤ c' / 12 := by linarith
  obtain ⟨E, hE_bd, hE_eq⟩ := hR ((le_max_right _ _).trans hc') hg hε
  refine ⟨E, hE_bd, ?_⟩
  have hL_eq : ∫ τ in Ioi (0 : ℝ), (lowerDualPsi c' ε 0 g (1 - (τ : ℂ) * Complex.I)).re =
      ∫ τ in Ioi (0 : ℝ), (gwDualPsi virasoroProblem c' ε 0 g (1 - (τ : ℂ) * Complex.I)).re :=
    setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
      rw [gwDualPsi_virasoroProblem_right_eq hc0.le hε.1.le g (mem_Ioi.mp hτ)]
  rw [hL_eq, hE_eq, gwDualPref_virasoroProblem]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t' ht' => ?_
  have ht0 : 0 ≤ t' := (lt_trans (by positivity [xiStar_pos]) (mem_Ioi.mp ht')).le
  rw [virasoroProblem_w, Integration.virasoro_cardyV_eq_besselV ha ht0, gwOmega_virasoroProblem,
    gwKedgeEps_virasoroProblem, gwKedge1Eps_virasoroProblem, div_div,
    mul_comm ((1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2) c']
  simp only [Nat.sub_self, Nat.cast_zero]; ring

/-- Un-normalized Cauchy dual identity (`cts:dual-id` before dividing by `M[g]`;
re-derived from `fixedWeight_dual_id_unnorm virasoroProblem`). -/
lemma virasoro_dual_id_unnorm :
    ∃ c₀ C : ℝ, 10000 ≤ c₀ ∧ 0 < C ∧ ∀ {c' : ℝ}, c₀ ≤ c' →
      ∀ {g : ℝ → ℝ}, TestClass virasoroProblem (c' / 12) g →
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      |(∫ t in Ioi (c' * xiStar ^ 2 / 3),
          g t * Bessel.besselV (c' / 12) t *
            (1 - virasoroV1 (√(3 * t / c')) /
              (c' * (1 - Real.exp (-4 * π * √(3 * t / c'))) ^ 2)) *
            lowerWeps ε (lowerY (√(3 * t / c'))) *
            Real.sin (lowerThetaEps Gout ε (lowerY (√(3 * t / c'))) -
              2 * π * c' * cumulN (√(3 * t / c')))) +
       (∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
          g t' * Bessel.besselV (c' / 12) t' *
            ((1 - virasoroV1 (√(3 * t' / c')) /
                (c' * (1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2)) *
              virasoroKedgeEps c' ε (√(3 * t' / c')) +
              (3 / (16 * π * √(3 * t' / c') * c')) *
                virasoroKedge1Eps c' ε (√(3 * t' / c'))))| ≤
        C * virasoroProblem.cardyNorm (c' / 12) g *
          (c' ^ (-2 : ℝ) + c' ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε)) := by
  obtain ⟨c₀, C, _, hC, hu⟩ := fixedWeight_dual_id_unnorm virasoroProblem
  refine ⟨max 10000 c₀, C, le_max_left _ _, hC, fun {c'} hc' {g} hg {ε} hε => ?_⟩
  have hc10k : 10000 ≤ c' := (le_max_left _ _).trans hc'
  have hc0 : 0 < c' := by linarith
  have ha : (2 : ℝ) ≤ c' / 12 := by linarith
  have h1 : (∫ t in Ioi (c' * xiStar ^ 2 / 3),
        g t * Bessel.besselV (c' / 12) t *
          (1 - virasoroV1 (√(3 * t / c')) /
            (c' * (1 - Real.exp (-4 * π * √(3 * t / c'))) ^ 2)) *
          lowerWeps ε (lowerY (√(3 * t / c'))) *
          Real.sin (lowerThetaEps Gout ε (lowerY (√(3 * t / c'))) -
            2 * π * c' * cumulN (√(3 * t / c')))) =
      ∫ t in Ioi (c' * xiStar ^ 2 / 3),
        g t * virasoroProblem.cardyV (c' / 12) t *
          (1 - gwOmega virasoroProblem (√(3 * t / c')) / c') *
          lowerWeps ε (lowerY (√(3 * t / c'))) *
          Real.sin (lowerThetaEps (GoutWA virasoroProblem.w (nullAmp virasoroProblem)) ε
            (lowerY (√(3 * t / c'))) - 2 * π * c' * cumulN (√(3 * t / c'))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := (lt_trans (by positivity [xiStar_pos]) (mem_Ioi.mp ht)).le
    rw [virasoroProblem_w, goutWA_virasoroProblem_eq, gwOmega_virasoroProblem,
      Integration.virasoro_cardyV_eq_besselV ha ht0, div_div,
      mul_comm ((1 - Real.exp (-4 * π * √(3 * t / c'))) ^ 2) c']
  have h2 : (∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
        g t' * Bessel.besselV (c' / 12) t' *
          ((1 - virasoroV1 (√(3 * t' / c')) /
              (c' * (1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2)) *
            virasoroKedgeEps c' ε (√(3 * t' / c')) +
            (3 / (16 * π * √(3 * t' / c') * c')) *
              virasoroKedge1Eps c' ε (√(3 * t' / c')))) =
      ∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
        g t' * virasoroProblem.cardyV (c' / 12) t' *
          ((1 - gwOmega virasoroProblem (√(3 * t' / c')) / c') *
              gwKedgeEps virasoroProblem.w (nullAmp virasoroProblem) c' ε (√(3 * t' / c')) -
            (3 * (4 * ((virasoroProblem.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c') * c')) *
              gwKedge1Eps virasoroProblem.w (nullAmp virasoroProblem) c' ε (√(3 * t' / c'))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t' ht' => ?_
    have ht0 : 0 ≤ t' := (lt_trans (by positivity [xiStar_pos]) (mem_Ioi.mp ht')).le
    rw [virasoroProblem_w, gwOmega_virasoroProblem, gwKedgeEps_virasoroProblem,
      gwKedge1Eps_virasoroProblem, Integration.virasoro_cardyV_eq_besselV ha ht0,
      div_div, mul_comm ((1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2) c']
    simp only [Nat.sub_self, Nat.cast_zero]; ring
  rw [h1, h2]
  exact hu ((le_max_right _ _).trans hc') hg hε

/-- **Paper label `cts:dual-id`** (`cts:cauchy-dual`, Lemma C6):
Uniform-in-`ε ∈ (0, 1/2)` Cauchy dual identity on `[t(ξ_*), ∞)` and `[t(ξ_*/2), ∞)`
(re-derived from `fixedWeight_dual_id virasoroProblem`). -/
theorem virasoro_dual_id :
    ∃ c₀ C : ℝ, 10000 ≤ c₀ ∧ 0 < C ∧ ∀ {c' : ℝ}, c₀ ≤ c' →
      ∀ {g : ℝ → ℝ}, TestClass virasoroProblem (c' / 12) g →
      (∃ t : ℝ, 0 ≤ t ∧ g t ≠ 0) →
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      |(∫ t in Ioi (c' * xiStar ^ 2 / 3),
          (g t * Bessel.besselV (c' / 12) t / virasoroProblem.cardyNorm (c' / 12) g) *
            (1 - virasoroV1 (√(3 * t / c')) /
              (c' * (1 - Real.exp (-4 * π * √(3 * t / c'))) ^ 2)) *
            lowerWeps ε (lowerY (√(3 * t / c'))) *
            Real.sin (lowerThetaEps Gout ε (lowerY (√(3 * t / c'))) -
              2 * π * c' * cumulN (√(3 * t / c')))) +
       (∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
          (g t' * Bessel.besselV (c' / 12) t' / virasoroProblem.cardyNorm (c' / 12) g) *
            ((1 - virasoroV1 (√(3 * t' / c')) /
                (c' * (1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2)) *
              virasoroKedgeEps c' ε (√(3 * t' / c')) +
              (3 / (16 * π * √(3 * t' / c') * c')) *
                virasoroKedge1Eps c' ε (√(3 * t' / c'))))| ≤
        C * (c' ^ (-2 : ℝ) + c' ^ (-(3 / 2 : ℝ)) * Real.log (2 / ε)) := by
  obtain ⟨c₀, C, _, hC, hu⟩ := fixedWeight_dual_id virasoroProblem
  refine ⟨max 10000 c₀, C, le_max_left _ _, hC, fun {c'} hc' {g} hg hnz {ε} hε => ?_⟩
  have hc10k : 10000 ≤ c' := (le_max_left _ _).trans hc'
  have hc0 : 0 < c' := by linarith
  have ha : (2 : ℝ) ≤ c' / 12 := by linarith
  have h1 : (∫ t in Ioi (c' * xiStar ^ 2 / 3),
        (g t * Bessel.besselV (c' / 12) t / virasoroProblem.cardyNorm (c' / 12) g) *
          (1 - virasoroV1 (√(3 * t / c')) /
            (c' * (1 - Real.exp (-4 * π * √(3 * t / c'))) ^ 2)) *
          lowerWeps ε (lowerY (√(3 * t / c'))) *
          Real.sin (lowerThetaEps Gout ε (lowerY (√(3 * t / c'))) -
            2 * π * c' * cumulN (√(3 * t / c')))) =
      ∫ t in Ioi (c' * xiStar ^ 2 / 3),
        (g t * virasoroProblem.cardyV (c' / 12) t / virasoroProblem.cardyNorm (c' / 12) g) *
          (1 - gwOmega virasoroProblem (√(3 * t / c')) / c') *
          lowerWeps ε (lowerY (√(3 * t / c'))) *
          Real.sin (lowerThetaEps (GoutWA virasoroProblem.w (nullAmp virasoroProblem)) ε
            (lowerY (√(3 * t / c'))) - 2 * π * c' * cumulN (√(3 * t / c'))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := (lt_trans (by positivity [xiStar_pos]) (mem_Ioi.mp ht)).le
    rw [virasoroProblem_w, goutWA_virasoroProblem_eq, gwOmega_virasoroProblem,
      Integration.virasoro_cardyV_eq_besselV ha ht0, div_div,
      mul_comm ((1 - Real.exp (-4 * π * √(3 * t / c'))) ^ 2) c']
  have h2 : (∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
        (g t' * Bessel.besselV (c' / 12) t' / virasoroProblem.cardyNorm (c' / 12) g) *
          ((1 - virasoroV1 (√(3 * t' / c')) /
              (c' * (1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2)) *
            virasoroKedgeEps c' ε (√(3 * t' / c')) +
            (3 / (16 * π * √(3 * t' / c') * c')) *
              virasoroKedge1Eps c' ε (√(3 * t' / c')))) =
      ∫ t' in Ioi (c' * (xiStar / 2) ^ 2 / 3),
        (g t' * virasoroProblem.cardyV (c' / 12) t' / virasoroProblem.cardyNorm (c' / 12) g) *
          ((1 - gwOmega virasoroProblem (√(3 * t' / c')) / c') *
              gwKedgeEps virasoroProblem.w (nullAmp virasoroProblem) c' ε (√(3 * t' / c')) -
            (3 * (4 * ((virasoroProblem.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t' / c') * c')) *
              gwKedge1Eps virasoroProblem.w (nullAmp virasoroProblem) c' ε (√(3 * t' / c'))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t' ht' => ?_
    have ht0 : 0 ≤ t' := (lt_trans (by positivity [xiStar_pos]) (mem_Ioi.mp ht')).le
    rw [virasoroProblem_w, gwOmega_virasoroProblem, gwKedgeEps_virasoroProblem,
      gwKedge1Eps_virasoroProblem, Integration.virasoro_cardyV_eq_besselV ha ht0,
      div_div, mul_comm ((1 - Real.exp (-4 * π * √(3 * t' / c'))) ^ 2) c']
    simp only [Nat.sub_self, Nat.cast_zero]; ring
  rw [h1, h2]
  exact hu ((le_max_right _ _).trans hc') hg hnz hε

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_id

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_id_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_id_eps

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_dual_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_dual_id
