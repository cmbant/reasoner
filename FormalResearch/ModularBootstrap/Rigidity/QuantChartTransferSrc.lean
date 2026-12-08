module

public import FormalResearch.ModularBootstrap.Rigidity.QuantChartTransfer
public import FormalResearch.ModularBootstrap.Mixtures.SourceSlack
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityFullLine

/-!
# Quantitative Chart Transfer for Common Sources (`bl:norm`(b), `m₀ = 1`, `N = Ai`)

Paper sources:
* `CFT/modular_bootstrap/paper/blowup_limit.tex` (Lemma BL-N, `bl:norm`(b) at `m₀ = 1`, `N = Ai`,
  and Proposition T definition of the exact linear-`b` tip blow-up `Φ_{c̃}`).
* `CFT/modular_bootstrap/paper/positive_mixtures.tex` (Lemma PM.2, `pmix:weight`: structural
  properties `(W1)`–`(W4)` for the common source class).

Defines the complex linear-`b` tip blow-up `tipRescaleSrc src c' g` for any `ShiftSource`
(agreeing with `tipRescaleW prob c' g` on `ShiftSource.ofProblem prob` and with `fullLineSrc`
on `ℝ` when extended by `0` below `tipSMin c'`), establishes its strip holomorphy, unit-norm
conservation, and exact holomorphic Langer-to-linear Jacobian identity against `psiTildeSrc`,
and proves quantitative `bl:norm`(b) at `m₀ = 1`, `N = Ai` for every `CommonSource`:
* `blnorm_slack_chart_setup_src`: threshold and `DensityHyp` bookkeeping from
  `Mixtures.densityHyp_of_slack_src`, with `quantAiryEps ≤ C_E * quantBlnormEps`.
* `airy_blnorm_s_quant_src` and `airy_blnorm_s_quant_of_common`: global `L¹(ℝ)` rate, normalised
  vacuum integral rate, and compact `C¹` / all-order `iteratedDeriv k` rates of order
  `(quantBlnormEps c' T η)^{1/6}` for `tipRescaleSrc C.src c' g` against `phiStar`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap
open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Mixtures

/-! ### Section 1: Complex Linear-`b` Tip Blow-up `tipRescaleSrc` for `ShiftSource` -/

/-- Rescaled complex tip weight factor for a `ShiftSource`:
`W_src(b) = ε (2c'/3) b V_src(c' b² / 3)` (`blowup_limit.tex`, §1). -/
noncomputable def W_C_src (src : ShiftSource) (c' : ℝ) (b : ℂ) : ℂ :=
  ((tipEps c' : ℝ) : ℂ) * ((2 * c' / 3 : ℝ) : ℂ) * b *
    src.cardyVC (c' / 12) ((c' : ℂ) * b ^ 2 / 3)

/-- Rescaled complex tip blow-up functional for a `ShiftSource`:
`Φ_c'(ζ) = W_src(b(ζ)) G(b(ζ)) / M_src[g]` with `b(ζ) = ξ_* + c'^{-2/3} ζ`
(`blowup_limit.tex`, `bl:T`). -/
noncomputable def tipRescaleSrc (src : ShiftSource) (c' : ℝ) (g : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  W_C_src src c' (bScale c' ζ) * hankelContinuationW src.w c' g (bScale c' ζ) /
    (src.cardyNorm (c' / 12) g : ℂ)

lemma W_C_src_ofProblem_eq (prob : FixedWeightProblem) (c' : ℝ) (b : ℂ) :
    W_C_src (ShiftSource.ofProblem prob) c' b = W_C_prob prob c' b := by
  unfold W_C_src W_C_prob
  rw [ofProblem_cardyVC]

/-- On a fixed-weight problem `(H_w)`, `tipRescaleSrc` coincides identically with `tipRescaleW`. -/
lemma tipRescaleSrc_ofProblem_eq (prob : FixedWeightProblem) (c' : ℝ) (g : ℝ → ℝ) (ζ : ℂ) :
    tipRescaleSrc (ShiftSource.ofProblem prob) c' g ζ = tipRescaleW prob c' g ζ := by
  unfold tipRescaleSrc tipRescaleW
  rw [W_C_src_ofProblem_eq, ofProblem_w, ofProblem_cardyNorm]

lemma tipRescaleSrc_real_on_real {src : ShiftSource} {c' : ℝ} (hc' : 0 < c')
    {g : ℝ → ℝ} (hg : TestClass src (c' / 12) g) (s : ℝ) :
    tipRescaleSrc src c' g (s : ℂ) =
      ((tipEps c' * (2 * c' / 3) * tipBReal c' s *
        src.cardyV (c' / 12) (tipTReal c' s) * g (tipTReal c' s) /
        src.cardyNorm (c' / 12) g : ℝ) : ℂ) := by
  unfold tipRescaleSrc W_C_src tipTReal
  rw [bScale_ofReal]
  have ht_cast : ((c' : ℂ) * ((tipBReal c' s : ℝ) : ℂ) ^ 2 / 3) =
      (((c' * tipBReal c' s ^ 2 / 3 : ℝ) : ℂ)) := by push_cast; ring
  rw [ht_cast, src.cardyVC_ofReal,
    WeightAxioms.hankelContinuationW_ofReal src.hw hc' hg.cont hg.int_lift hg.fourier_odd]
  push_cast; ring

lemma tipRescaleSrc_im_eq_zero {src : ShiftSource} {c' : ℝ} (hc' : 0 < c')
    {g : ℝ → ℝ} (hg : TestClass src (c' / 12) g) (s : ℝ) :
    (tipRescaleSrc src c' g (s : ℂ)).im = 0 := by
  rw [tipRescaleSrc_real_on_real hc' hg s, Complex.ofReal_im]

/-- Zero-extending `tipRescaleSrc src c' g` below `tipSMin c'` on `ℝ` gives `fullLineSrc`
identically (`blowup_limit.tex`, `bl:T` and `rig:R`(R2)). -/
lemma indicator_tipRescaleSrc_eq_fullLineSrc (src : ShiftSource) {c' : ℝ} (hc' : 0 < c')
    (g : ℝ → ℝ) (s : ℝ) :
    (Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleSrc src c' g (t : ℂ)) s =
      fullLineSrc src c' g s := by
  have hb_iff : s ∈ Ioi (tipSMin c') ↔ 0 < xiStar + c' ^ (-(2 / 3 : ℝ)) * s := by
    rw [mem_Ioi]
    simpa only [tipBReal, tipEps] using (tipBReal_pos_iff hc' (s := s)).symm
  unfold fullLineSrc
  by_cases hs : s ∈ Ioi (tipSMin c')
  · have hb : 0 < xiStar + c' ^ (-(2 / 3 : ℝ)) * s := hb_iff.mp hs
    rw [Set.indicator_of_mem hs, ite_eq_left hb]
    unfold tipRescaleSrc W_C_src
    rw [bScale_ofReal]
    unfold tipBReal tipEps
    have ht_cast : ((c' : ℂ) * ((xiStar + c' ^ (-(2 / 3 : ℝ)) * s : ℝ) : ℂ) ^ 2 / 3) =
        (((c' * (xiStar + c' ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3 : ℝ) : ℂ)) := by push_cast; ring
    rw [ht_cast, src.cardyVC_ofReal]
    push_cast; ring
  · have hb : ¬ (0 < xiStar + c' ^ (-(2 / 3 : ℝ)) * s) := fun h => hs (hb_iff.mpr h)
    rw [Set.indicator_of_notMem hs, ite_eq_right hb]

lemma W_C_src_entire (src : ShiftSource) (c' : ℝ) :
    Differentiable ℂ (W_C_src src c') := by
  intro b
  have h1 : DifferentiableAt ℂ
      (fun z : ℂ => ((tipEps c' : ℝ) : ℂ) * ((2 * c' / 3 : ℝ) : ℂ) * z) b :=
    ((differentiableAt_const _).mul (differentiableAt_const _)).mul differentiableAt_id
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ => src.cardyVC (c' / 12) ((c' : ℂ) * z ^ 2 / 3)) b :=
    (src.cardyVC_entire (c' / 12) _).comp b
      (((differentiableAt_const _).mul (differentiableAt_id.pow 2)).div_const _)
  exact h1.mul h2

/-- Strip holomorphy of `tipRescaleSrc C.src c' g` on `{ζ : ℂ | |ζ.im| < 1 / (2 * tipEps c')}`
for `c' ≥ c₀_H` (`blowup_limit.tex`, `bl:T`(i) via `pmix:weight`(c)). -/
theorem tipRescaleSrc_holo_exists (C : CommonSource) :
    ∃ c₀_H : ℝ, max 1 (24 * C.a₀) ≤ c₀_H ∧
      ∀ {c' : ℝ} {g : ℝ → ℝ}, c₀_H ≤ c' → TestClass C.src (c' / 12) g →
        DifferentiableOn ℂ (tipRescaleSrc C.src c' g)
          {ζ : ℂ | |ζ.im| < 1 / (2 * tipEps c')} := by
  obtain ⟨c_hw, hc_hw_ge, hdiff⟩ := WeightAxioms.differentiableOn_hankelContinuationW C.F.prob
  let c₀_H : ℝ := max c_hw (max 1 (24 * C.a₀))
  refine ⟨c₀_H, le_max_right _ _, fun {c' g} hc' hg => ?_⟩
  have hc'_hw : c_hw ≤ c' := (le_max_left _ _).trans hc'
  have hc'_ge1 : 1 ≤ c' := ((le_max_left _ _).trans (le_max_right _ _)).trans hc'
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  have ha : C.a₀ ≤ c' / 12 := by
    have h24 : 24 * C.a₀ ≤ c' := ((le_max_right _ _).trans (le_max_right _ _)).trans hc'
    have ha0 : 0 < C.a₀ := (C.at_ le_rfl).pos
    linarith only [h24, ha0]
  have hg_prob : Crossing.TestClass C.F.prob (c' / 12) g := (C.at_ ha).testClass_prob hg
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'_pos
  have hb_entire : Differentiable ℂ (bScale c') := by
    unfold bScale
    exact (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hW : DifferentiableOn ℂ (fun ζ => W_C_src C.src c' (bScale c' ζ))
      {ζ : ℂ | |ζ.im| < 1 / (2 * tipEps c')} := fun ζ _ =>
    ((W_C_src_entire C.src c' (bScale c' ζ)).comp ζ (hb_entire ζ)).differentiableWithinAt
  have hG : DifferentiableOn ℂ (fun ζ => hankelContinuationW C.src.w c' g (bScale c' ζ))
      {ζ : ℂ | |ζ.im| < 1 / (2 * tipEps c')} := by
    rw [← C.F.prob_w]
    refine (hdiff hc'_hw hg_prob).comp hb_entire.differentiableOn fun ζ hζ => ?_
    rw [mem_ofPred_eq] at hζ ⊢
    have him : (bScale c' ζ).im = tipEps c' * ζ.im := by
      unfold bScale; simp [Complex.add_im, Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hε_pos]
    have hlt : |ζ.im| * (2 * tipEps c') < 1 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * tipEps c')).mp hζ
    linarith only [hlt]
  intro ζ hζ
  unfold tipRescaleSrc
  exact (((hW ζ hζ).mul (hG ζ hζ)).div_const _)

lemma tipRescaleSrc_holo_ball {src : ShiftSource} {c' R : ℝ} (hc' : 0 < c')
    (hR : 2 * R * tipEps c' < 1) {g : ℝ → ℝ}
    (hholo : DifferentiableOn ℂ (tipRescaleSrc src c' g)
      {ζ : ℂ | |ζ.im| < 1 / (2 * tipEps c')}) :
    DifferentiableOn ℂ (tipRescaleSrc src c' g) (ball 0 R) := by
  refine hholo.mono fun ζ hζ => ?_
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'
  have him : |ζ.im| < R := (Complex.abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.mp hζ)
  rw [mem_ofPred_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * tipEps c')]
  nlinarith only [him, hR, hε_pos]

/-- Exact holomorphic Langer-to-linear Jacobian identity for any `ShiftSource`:
`tipRescaleSrc src c' g ζ = -(uOfTip c')'(ζ) · psiTildeSrc src c' g (uOfTip c' ζ)`
for `tipEps c' * ‖ζ‖ ≤ quantLangerR`. -/
theorem uOfTip_holo_id_src {c' : ℝ} (hc' : 0 < c') {ζ : ℂ}
    (hζ : tipEps c' * ‖ζ‖ ≤ quantLangerR) (src : ShiftSource) (g : ℝ → ℝ) :
    tipRescaleSrc src c' g ζ =
      -(deriv (uOfTip c') ζ) * psiTildeSrc src c' g (uOfTip c' ζ) := by
  obtain ⟨hr_pos, _, _, hφ_an, _⟩ := quantLanger_spec
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'
  let R_ζ : ℝ := quantLangerR / tipEps c'
  have hRζ_pos : 0 < R_ζ := div_pos hr_pos hε_pos
  have hmem_iff : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) R_ζ ↔ tipEps c' * ‖w‖ ≤ quantLangerR := by
    intro w
    rw [mem_closedBall_zero_iff, le_div_iff₀' hε_pos]
  have hmem_open : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) R_ζ ↔ tipEps c' * ‖w‖ < quantLangerR := by
    intro w
    rw [mem_ball_zero_iff, lt_div_iff₀' hε_pos]
  let lhs : ℂ → ℂ := fun w => deriv (virasoroDeltaChartC c') (uOfTip c' w) * deriv (uOfTip c') w
  let rhs : ℂ → ℂ := fun w => ((tipEps c' : ℝ) : ℂ) * ((2 * c' / 3 : ℝ) : ℂ) * bScale c' w
  have heq_open : EqOn lhs rhs (ball (0 : ℂ) R_ζ) := fun w hw => by
    have hw_lt : tipEps c' * ‖w‖ < quantLangerR := hmem_open.mp hw
    have hw_le : tipEps c' * ‖w‖ ≤ quantLangerR := hw_lt.le
    obtain ⟨hu_ball, _, _, hd_u, _⟩ := uOfTip_spec_and_holo_id hc' hw_le
    have hev_Δ : (fun v => virasoroDeltaChartC c' (uOfTip c' v)) =ᶠ[𝓝 w]
        (fun v => (c' : ℂ) * (bScale c' v) ^ 2 / (3 : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact (uOfTip_spec_and_holo_id hc' (hmem_open.mp hv).le).2.1
    have hd_lhs : HasDerivAt (fun v => virasoroDeltaChartC c' (uOfTip c' v)) (lhs w) w := by
      have hd_Δ :=
        (virasoroDeltaChartC_analyticOnNhd hc' (uOfTip c' w) hu_ball).differentiableAt.hasDerivAt
      exact hd_Δ.comp w (hd_u.deriv ▸ hd_u)
    have hd_rhs : HasDerivAt (fun v => (c' : ℂ) * (bScale c' v) ^ 2 / (3 : ℂ)) (rhs w) w := by
      have hd_b : HasDerivAt (bScale c') ((tipEps c' : ℝ) : ℂ) w := by
        unfold bScale
        simpa using ((hasDerivAt_id w).const_mul ((tipEps c' : ℝ) : ℂ)).const_add (xiStar : ℂ)
      have hd1 := ((hd_b.pow 2).const_mul (c' : ℂ)).div_const (3 : ℂ)
      refine hd1.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, rhs]
      push_cast; ring
    exact (hd_lhs.congr_of_eventuallyEq hev_Δ.symm).unique hd_rhs
  have hcont_u : ContinuousOn (uOfTip c') (closedBall (0 : ℂ) R_ζ) :=
    fun w hw => (uOfTip_spec_and_holo_id hc' (hmem_iff.mp hw)).2.2.2.1.continuousAt.continuousWithinAt
  have hcont_du : ContinuousOn (deriv (uOfTip c')) (closedBall (0 : ℂ) R_ζ) := by
    have hcont_dφ : ContinuousOn (fun w : ℂ =>
        deriv langerPhi (((tipEps c' : ℝ) : ℂ) * w)) (closedBall (0 : ℂ) R_ζ) := by
      refine hφ_an.deriv.continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn fun w hw => ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hw_le := hmem_iff.mp hw
      linarith only [hw_le, hr_pos]
    refine hcont_dφ.congr fun w hw => ?_
    exact (uOfTip_spec_and_holo_id hc' (hmem_iff.mp hw)).2.2.2.1.deriv
  have hcont_lhs : ContinuousOn lhs (closedBall (0 : ℂ) R_ζ) := by
    refine ((virasoroDeltaChartC_analyticOnNhd hc').deriv.continuousOn.comp hcont_u
      fun w hw => (uOfTip_spec_and_holo_id hc' (hmem_iff.mp hw)).1).mul hcont_du
  have hcont_rhs : ContinuousOn rhs (closedBall (0 : ℂ) R_ζ) := by
    unfold rhs bScale
    fun_prop
  have hjac_cl : EqOn lhs rhs (closedBall (0 : ℂ) R_ζ) :=
    heq_open.of_subset_closure hcont_lhs hcont_rhs ball_subset_closedBall
      (closure_ball (0 : ℂ) hRζ_pos.ne').ge
  have hjac : lhs ζ = rhs ζ := hjac_cl (hmem_iff.mpr hζ)
  obtain ⟨_, hΔ_eq, hb_eq, _⟩ := uOfTip_spec_and_holo_id hc' hζ
  dsimp only [lhs, rhs] at hjac
  unfold tipRescaleSrc W_C_src psiTildeSrc
  rw [hΔ_eq, hb_eq, ← hjac, div_eq_mul_inv]
  ring

/-- Unit-norm conservation and integrability of `tipRescaleSrc src c' g` on `Ioi (tipSMin c')`
(and of `fullLineSrc src c' g` on `ℝ`) for any test `g` with `0 < cardyNorm` and `0 ≤ cardyV`. -/
theorem tipRescaleSrc_norm_integral_of_pos {src : ShiftSource} {c' : ℝ} (hc' : 0 < c')
    (hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ src.cardyV (c' / 12) t) {g : ℝ → ℝ}
    (hg : TestClass src (c' / 12) g) (hM_pos : 0 < src.cardyNorm (c' / 12) g) :
    IntegrableOn (fun s : ℝ => tipRescaleSrc src c' g (s : ℂ)) (Ioi (tipSMin c')) ∧
    Integrable (fullLineSrc src c' g) ∧
    ∫ s in Ioi (tipSMin c'), ‖tipRescaleSrc src c' g (s : ℂ)‖ = 1 := by
  let M : ℝ := src.cardyNorm (c' / 12) g
  have him : tipTReal c' '' Ioi (tipSMin c') = Ioi 0 := by
    have ht0 : tipTReal c' (tipSMin c') = 0 := by
      unfold tipTReal tipBReal
      rw [tipSMin_eq_neg_div_tipEps hc']
      field_simp [(tipEps_pos hc').ne']; ring
    rw [tipTReal_image_Ioi hc' le_rfl, ht0]
  have hint_dom : IntegrableOn (fun s : ℝ => tipRescaleSrc src c' g (s : ℂ)) (Ioi (tipSMin c')) := by
    have hint_t : IntegrableOn (fun t => g t * src.cardyV (c' / 12) t * M⁻¹) (Ioi 0) := by
      refine (hg.int_cardy.mul_const M⁻¹).mono' ?_ ?_
      · exact (((hg.cont.mul (src.continuous_cardyV (c' / 12)).continuousOn).mono
          Ioi_subset_Ici_self).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hMinv : |M⁻¹| = M⁻¹ := abs_of_nonneg (inv_nonneg.mpr hM_pos.le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hV_nn (mem_Ioi.mp ht).le), hMinv]
    have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (tipTReal_deriv (c' := c') (s := s)).hasDerivWithinAt)
      (tipTReal_injOn hc') (fun t => g t * src.cardyV (c' / 12) t * M⁻¹)).mp (by rwa [him])
    refine hcomp.ofReal.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hder_nn : 0 ≤ tipEps c' * (2 * c' / 3) * tipBReal c' s :=
      mul_nonneg (mul_nonneg (tipEps_pos hc').le (by positivity))
        ((tipBReal_pos_iff hc').mpr hs).le
    have hscalar : tipEps c' * (2 * c' / 3) * tipBReal c' s *
        src.cardyV (c' / 12) (tipTReal c' s) * g (tipTReal c' s) / M =
        |tipEps c' * (2 * c' / 3) * tipBReal c' s| •
          (g (tipTReal c' s) * src.cardyV (c' / 12) (tipTReal c' s) * M⁻¹) := by
      rw [smul_eq_mul, abs_of_nonneg hder_nn, div_eq_mul_inv]; ring
    dsimp only
    rw [tipRescaleSrc_real_on_real hc' hg s]
    dsimp [M] at hscalar
    rw [hscalar]; rfl
  have hind_eq : (Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleSrc src c' g (t : ℂ)) =
      fullLineSrc src c' g :=
    funext (indicator_tipRescaleSrc_eq_fullLineSrc src hc' g)
  have hint_full : Integrable (fullLineSrc src c' g) := by
    rw [← hind_eq]
    exact hint_dom.integrable_indicator measurableSet_Ioi
  have hnorm_dom : ∫ s in Ioi (tipSMin c'), ‖tipRescaleSrc src c' g (s : ℂ)‖ = 1 := by
    have hfull := fullLineSrc_integral_norm src hc' hg (fun t ht => hV_nn ht) hM_pos
    rw [← hind_eq] at hfull
    have hnorm_ind : ∀ s : ℝ,
        ‖(Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleSrc src c' g (t : ℂ)) s‖ =
          (Ioi (tipSMin c')).indicator (fun t : ℝ => ‖tipRescaleSrc src c' g (t : ℂ)‖) s :=
      fun s => by by_cases hs : s ∈ Ioi (tipSMin c') <;> simp [hs]
    simp_rw [hnorm_ind] at hfull
    rwa [integral_indicator measurableSet_Ioi] at hfull
  exact ⟨hint_dom, hint_full, hnorm_dom⟩

/-! ### Section 2: Slack Chart Setup and Quantitative `bl:norm`(b) for `CommonSource` -/

/-- **`E_c` and threshold bookkeeping for `bl:norm`(b) at `m₀ = 1`, `N = Ai` for a `CommonSource`.**
For `c' ≥ c_setup` and `quantBlnormEps c' T η ≤ 1/4`, `T` lies strictly inside the Langer chart,
`psiTildeSrc C.src c' g` satisfies `DensityHyp`, `quantAiryEps ≤ C_E * quantBlnormEps`,
`c'^{-1/18} ≤ quantBlnormEps^{1/6}`, and the normalised vacuum integral differs from the truncated
real chart integral by at most `C_vac * quantBlnormEps`. -/
theorem blnorm_slack_chart_setup_src (C : CommonSource) (Q : LemmaQSrcData C) :
    ∃ (c_setup C₀ C_E C_vac : ℝ),
      max (Real.exp 1) Q.cQ ≤ c_setup ∧ 0 < C₀ ∧ 0 < C_E ∧ 0 < C_vac ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ},
        c_setup ≤ c' → 0 ≤ η →
        C.src.IsSlackFeasible (c' / 12) T η g →
        quantBlnormEps c' T η ≤ 1 / 4 →
        let A := chartAC Q.r_1 c'
        let ς := generalSigma Q.D.p_e c'
        let uT := chartUT c' T
        let d := max 0 (airyZero 1 - uT)
        let η_tr := deltaLobeSrc C.src Q.r_1 c' g + η
        0 < T ∧
        0 < quantBlnormEps c' T η ∧
        c' ^ (-(1 / 18 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
        2 ≤ A ∧ 0 ≤ ς ∧ 0 ≤ d ∧ 0 ≤ η_tr ∧
        airyZero 1 - d ≤ uT ∧
        DensityHyp C₀ (A ^ 2) ς η_tr (psiTildeSrc C.src c' g) uT ∧
        0 < quantAiryEps A ς d η_tr ∧
        quantAiryEps A ς d η_tr ≤ C_E * quantBlnormEps c' T η ∧
        |(C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t| ≤
          |∫ x in (-(A ^ 2))..(A ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re| +
            C_vac * quantBlnormEps c' T η := by
  obtain ⟨c_S, C₀, C_gap, κ_gap, _, _, hC₀, hC_gap, hκ_gap, hslack⟩ :=
    densityHyp_of_slack_src C Q
  obtain ⟨hr_φ_pos, _, hM_φ_pos, _⟩ := quantLanger_spec
  have hb_pos : 0 < betaTip := betaTip_pos
  have hξ_pos : 0 < xiStar := xiStar_pos
  set b_V : ℝ := chartBV Q.r_1
  have hbV_pos : 0 < b_V := chartBV_pos Q.hr1_pos
  have hsq2bV_pos : 0 < √2 * b_V := by positivity
  set C₁ : ℝ := generalEnvC1 Q.D.p_e
  have hC₁_pos : 0 < C₁ := generalEnvC1_pos Q.D.hp_e_nn
  set M_a : ℝ := |airyZero 1| + 1
  have hMa_pos : 0 < M_a := by dsimp [M_a]; have := abs_nonneg (airyZero 1); linarith only [this]
  set C_uT : ℝ := quantLangerM * M_a ^ 2 / betaTip ^ 2
  have hCuT_pos : 0 < C_uT := by dsimp [C_uT]; positivity
  set c_A1 : ℝ := (max (2 / (√2 * b_V)) (√2 * b_V)) ^ (3 : ℝ)
  set c_Tpos : ℝ := ((M_a + 1) / (betaTip * xiStar)) ^ (3 / 2 : ℝ)
  set c_Tchart : ℝ :=
    (max (M_a / (betaTip * quantLangerR)) (max C_uT ((M_a + 2) / (2 * b_V ^ 2)))) ^ (3 / 2 : ℝ)
  set c_setup : ℝ := max (max (Real.exp 1) (max Q.cQ c_S)) (max c_A1 (max c_Tpos c_Tchart))
  have hc_setup_ge : max (Real.exp 1) Q.cQ ≤ c_setup :=
    (max_le_max_left _ (le_max_left _ _)).trans (le_max_left _ _)
  set C_Δ : ℝ := max (4 * C₁) (40 * π / (√2 * b_V))
  have hCΔ_pos : 0 < C_Δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_E : ℝ := C_Δ + C_uT + C_gap / κ_gap + 1
  have hCE_pos : 0 < C_E := by dsimp [C_E]; positivity
  set C_vac : ℝ := C_gap / κ_gap + 1
  have hCvac_pos : 0 < C_vac := by dsimp [C_vac]; positivity
  refine ⟨c_setup, C₀, C_E, C_vac, hc_setup_ge, hC₀, hCE_pos, hCvac_pos, ?_⟩
  intro c' T η g hc' hη0 hsf hEb_le
  have hc'_exp : Real.exp 1 ≤ c' :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
  have hc'_Q : Q.cQ ≤ c' :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc'
  have hc'_S : c_S ≤ c' :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc'
  have hc'_A1 : c_A1 ≤ c' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hc'
  have hc'_Tpos : c_Tpos ≤ c' :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc'
  have hc'_Tch : c_Tchart ≤ c' :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc'
  have hexp1_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
  have hc'_ge1 : 1 ≤ c' := hexp1_gt1.le.trans hc'_exp
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  have hlog_ge1 : 1 ≤ Real.log c' := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c' := Real.log_le_log (Real.exp_pos 1) hc'_exp
  have hc_m13_pos : 0 < c' ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc'_pos _
  set L_c : ℝ := c' ^ (-(1 / 3 : ℝ)) * Real.log c'
  have hLc_pos : 0 < L_c := mul_pos hc_m13_pos (lt_of_lt_of_le zero_lt_one hlog_ge1)
  have hc_m13_le_Lc : c' ^ (-(1 / 3 : ℝ)) ≤ L_c := by
    dsimp [L_c]; exact le_mul_of_one_le_right hc_m13_pos.le hlog_ge1
  set E_b : ℝ := quantBlnormEps c' T η
  have hdu_nn : 0 ≤ |uAiry c' T - airyZero 1| := abs_nonneg _
  have hEb_pos : 0 < E_b := by
    change 0 < L_c + |uAiry c' T - airyZero 1| + η
    linarith only [hLc_pos, hdu_nn, hη0]
  have hη_le_q : η ≤ 1 / 4 := by
    have : η ≤ E_b := by
      change η ≤ L_c + |uAiry c' T - airyZero 1| + η; linarith only [hLc_pos, hdu_nn]
    exact this.trans hEb_le
  have hdu_le_q : |uAiry c' T - airyZero 1| ≤ 1 / 4 := by
    have : |uAiry c' T - airyZero 1| ≤ E_b := by
      change |uAiry c' T - airyZero 1| ≤ L_c + |uAiry c' T - airyZero 1| + η
      linarith only [hLc_pos, hη0]
    exact this.trans hEb_le
  have hc18_le : c' ^ (-(1 / 18 : ℝ)) ≤ E_b ^ (1 / 6 : ℝ) := by
    have h1 : c' ^ (-(1 / 3 : ℝ)) ≤ E_b := by
      change c' ^ (-(1 / 3 : ℝ)) ≤ L_c + |uAiry c' T - airyZero 1| + η
      linarith only [hc_m13_le_Lc, hdu_nn, hη0]
    calc c' ^ (-(1 / 18 : ℝ))
        = (c' ^ (-(1 / 3 : ℝ))) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul hc'_pos.le]; norm_num
      _ ≤ E_b ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hc_m13_pos.le h1 (by norm_num)
  have hε_le_Lc : tipEps c' ≤ L_c := by
    unfold tipEps
    exact (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc_m13_le_Lc
  have huAiry_abs : |uAiry c' T| ≤ M_a := by
    have htri : |uAiry c' T| ≤ |uAiry c' T - airyZero 1| + |airyZero 1| := by
      simpa only [sub_add_cancel] using abs_add_le (uAiry c' T - airyZero 1) (airyZero 1)
    dsimp [M_a]; linarith only [htri, hdu_le_q]
  have hc23_Tpos : (M_a + 1) / (betaTip * xiStar) ≤ c' ^ ((2 : ℝ) / 3) := by
    calc (M_a + 1) / (betaTip * xiStar)
        = (c_Tpos) ^ ((2 : ℝ) / 3) := by
            dsimp [c_Tpos]; rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ c' ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hc'_Tpos (by norm_num)
  have hT_pos : 0 < T := by
    by_contra hle
    push Not at hle
    have hsq0 : √(3 * T / c') = 0 :=
      Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) hc'_pos.le)
    have hu_val : uAiry c' T = (betaTip * xiStar) * c' ^ ((2 : ℝ) / 3) := by
      unfold uAiry; rw [hsq0]; ring
    have hu_big : M_a + 1 ≤ uAiry c' T := by
      rw [hu_val]
      have hbx : 0 < betaTip * xiStar := mul_pos hb_pos hξ_pos
      calc M_a + 1 = (betaTip * xiStar) * ((M_a + 1) / (betaTip * xiStar)) :=
            (mul_div_cancel₀ _ hbx.ne').symm
        _ ≤ (betaTip * xiStar) * c' ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hc23_Tpos hbx.le
    have hu_hi := (abs_le.mp huAiry_abs).2
    linarith only [hu_big, hu_hi]
  have hc23_Tch :
      max (M_a / (betaTip * quantLangerR)) (max C_uT ((M_a + 2) / (2 * b_V ^ 2))) ≤
        c' ^ ((2 : ℝ) / 3) := by
    calc max (M_a / (betaTip * quantLangerR)) (max C_uT ((M_a + 2) / (2 * b_V ^ 2)))
        = c_Tchart ^ ((2 : ℝ) / 3) := by
            dsimp [c_Tchart]; rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ c' ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hc'_Tch (by norm_num)
  have hc_mul_ε : c' ^ ((2 : ℝ) / 3) * tipEps c' = 1 := by
    unfold tipEps; rw [← Real.rpow_add hc'_pos]; norm_num
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'_pos
  have hu_in_R : tipEps c' * (|uAiry c' T| / betaTip) ≤ quantLangerR := by
    have h1 : M_a / (betaTip * quantLangerR) ≤ c' ^ ((2 : ℝ) / 3) :=
      (le_max_left _ _).trans hc23_Tch
    have h2 : tipEps c' * (M_a / (betaTip * quantLangerR)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
      rw [hc_mul_ε, mul_comm] at hm
      exact hm
    have h3 : tipEps c' * (M_a / betaTip) ≤ quantLangerR := by
      have hm := mul_le_mul_of_nonneg_right h2 hr_φ_pos.le
      have hid : tipEps c' * (M_a / (betaTip * quantLangerR)) * quantLangerR =
          tipEps c' * (M_a / betaTip) := by field_simp [hb_pos.ne', hr_φ_pos.ne']
      rwa [hid, one_mul] at hm
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huAiry_abs hb_pos.le)
      hε_pos.le).trans h3
  obtain ⟨hΔ_uT, huT_err_raw⟩ := chartUT_sub_uAiry_and_delta_eq hc'_pos hT_pos.le hu_in_R
  have huT_err : |chartUT c' T - uAiry c' T| ≤ C_uT * tipEps c' := by
    have hsq : (uAiry c' T) ^ 2 ≤ M_a ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huAiry_abs 2
    refine huT_err_raw.trans ?_
    calc (quantLangerM / betaTip ^ 2) * tipEps c' * (uAiry c' T) ^ 2
        ≤ (quantLangerM / betaTip ^ 2) * tipEps c' * M_a ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C_uT * tipEps c' := by dsimp [C_uT]; ring
  have hCuT_ε_le1 : C_uT * tipEps c' ≤ 1 := by
    have h1 : C_uT ≤ c' ^ ((2 : ℝ) / 3) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hc23_Tch
    have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
    rwa [hc_mul_ε] at hm
  set A : ℝ := chartAC Q.r_1 c'
  set ς : ℝ := generalSigma Q.D.p_e c'
  set uT : ℝ := chartUT c' T
  set d : ℝ := max 0 (airyZero 1 - uT)
  set η_tr : ℝ := deltaLobeSrc C.src Q.r_1 c' g + η
  have huT_abs : |uT| ≤ M_a + 1 := by
    have htri : |uT| ≤ |uT - uAiry c' T| + |uAiry c' T| := by
      simpa only [sub_add_cancel] using abs_add_le (uT - uAiry c' T) (uAiry c' T)
    linarith only [htri, huT_err, hCuT_ε_le1, huAiry_abs]
  have hA2_gt : M_a + 2 ≤ A ^ 2 := by
    have h1 : (M_a + 2) / (2 * b_V ^ 2) ≤ c' ^ ((2 : ℝ) / 3) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hc23_Tch
    have h2bV_pos : 0 < 2 * b_V ^ 2 := by positivity
    rw [show A ^ 2 = 2 * b_V ^ 2 * c' ^ (2 / 3 : ℝ) from chartAC_sq Q.r_1 c' hc'_pos.le]
    calc M_a + 2 = (2 * b_V ^ 2) * ((M_a + 2) / (2 * b_V ^ 2)) :=
          (mul_div_cancel₀ _ h2bV_pos.ne').symm
      _ ≤ 2 * b_V ^ 2 * c' ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left h1 h2bV_pos.le
  have hT_int : T < virasoroDeltaChart c' (-(A ^ 2)) := by
    rw [← hΔ_uT]
    have hanti := virasoroDeltaChart_strictAnti hc'_pos
    have hA2_vir : A ^ 2 ≤ virasoroAC c' ^ 2 := chartAC_sq_le_virasoroAC_sq Q.hr1_pos hc'_pos.le
    have huT_lo := (abs_le.mp huT_abs).1
    have huT_hi := (abs_le.mp huT_abs).2
    exact hanti (a := -(A ^ 2)) (b := uT)
      ⟨by linarith only [hA2_vir], by linarith only [hA2_gt, hMa_pos, hA2_vir]⟩
      ⟨by linarith only [huT_lo, hA2_gt, hA2_vir], by linarith only [huT_hi, hA2_gt, hA2_vir]⟩
      (by linarith only [huT_lo, hA2_gt])
  obtain ⟨hdl_nn, hdl_bd, hDH, hT_lo, _⟩ := hslack hc'_S hη0 hη_le_q hsf hT_int
  have hc13_A : max (2 / (√2 * b_V)) (√2 * b_V) ≤ c' ^ (1 / 3 : ℝ) := by
    calc max (2 / (√2 * b_V)) (√2 * b_V)
        = c_A1 ^ (1 / 3 : ℝ) := by
            dsimp [c_A1]; rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ c' ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_A1 (by norm_num)
  have hA_ge2 : 2 ≤ A := by
    have h1 : 2 / (√2 * b_V) ≤ c' ^ (1 / 3 : ℝ) := (le_max_left _ _).trans hc13_A
    dsimp [A]; unfold chartAC; change 2 ≤ (√2 * b_V) * c' ^ (1 / 3 : ℝ)
    calc (2 : ℝ) = (√2 * b_V) * (2 / (√2 * b_V)) := (mul_div_cancel₀ _ hsq2bV_pos.ne').symm
      _ ≤ (√2 * b_V) * c' ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 hsq2bV_pos.le
  have hA_le_c : A ≤ c' := by
    have h1 : √2 * b_V ≤ c' ^ (1 / 3 : ℝ) := (le_max_right _ _).trans hc13_A
    calc A = (√2 * b_V) * c' ^ (1 / 3 : ℝ) := by dsimp [A]; unfold chartAC; rfl
      _ ≤ c' ^ (1 / 3 : ℝ) * c' ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc'_pos.le _)
      _ = c' ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hc'_pos]; norm_num
      _ ≤ c' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)
      _ = c' := Real.rpow_one c'
  have hA_pos : 0 < A := by linarith only [hA_ge2]
  have hlogA_le : Real.log A ≤ Real.log c' := Real.log_le_log hA_pos hA_le_c
  have hς_pos : 0 < ς := by
    dsimp [ς]; unfold generalSigma
    exact mul_pos (mul_pos hC₁_pos hc_m13_pos) (lt_of_lt_of_le zero_lt_one hlog_ge1)
  have hd_nn : 0 ≤ d := le_max_left _ _
  have hηtr_nn : 0 ≤ η_tr := add_nonneg hdl_nn hη0
  have ha1_sub_d : airyZero 1 - d ≤ uT := by
    have : airyZero 1 - uT ≤ d := le_max_right _ _
    linarith only [this]
  have hΔ_pos : 0 < quantAiryDelta A ς :=
    lt_of_lt_of_le (by positivity : 0 < 4 * ς) (le_max_left _ _)
  have hE_airy_pos : 0 < quantAiryEps A ς d η_tr := by
    unfold quantAiryEps; linarith only [hΔ_pos, hd_nn, hηtr_nn]
  have hΔ_le : quantAiryDelta A ς ≤ C_Δ * L_c := by
    refine max_le ?_ ?_
    · have h4ς : 4 * ς = (4 * C₁) * L_c := by dsimp [ς, L_c, C₁]; unfold generalSigma; ring
      rw [h4ς]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hLc_pos.le
    · have hinvA : A⁻¹ = (√2 * b_V)⁻¹ * c' ^ (-(1 / 3 : ℝ)) := by
        dsimp [A, b_V]; unfold chartAC
        rw [mul_inv, ← Real.rpow_neg hc'_pos.le]
      have h1 : 40 * π * Real.log A / A ≤ (40 * π / (√2 * b_V)) * L_c := by
        rw [div_eq_mul_inv, hinvA]
        calc 40 * π * Real.log A * ((√2 * b_V)⁻¹ * c' ^ (-(1 / 3 : ℝ)))
            ≤ 40 * π * Real.log c' * ((√2 * b_V)⁻¹ * c' ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogA_le (by positivity [Real.pi_pos])) (by positivity)
          _ = (40 * π / (√2 * b_V)) * L_c := by dsimp [L_c]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hLc_pos.le)
  have hd_le : d ≤ |uAiry c' T - airyZero 1| + C_uT * L_c := by
    refine max_le (by positivity) ?_
    have h1 : airyZero 1 - uAiry c' T ≤ |uAiry c' T - airyZero 1| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : uAiry c' T - uT ≤ C_uT * tipEps c' := by
      rw [abs_sub_comm] at huT_err; exact (le_abs_self _).trans huT_err
    have h3 : C_uT * tipEps c' ≤ C_uT * L_c :=
      mul_le_mul_of_nonneg_left hε_le_Lc hCuT_pos.le
    linarith only [h1, h2, h3]
  have hdl_le_Lc : deltaLobeSrc C.src Q.r_1 c' g ≤ (C_gap / κ_gap) * L_c := by
    have hκc_pos : 0 < κ_gap * c' := mul_pos hκ_gap hc'_pos
    have hexp_ge : κ_gap * c' ≤ Real.exp (κ_gap * c') := by
      have := Real.add_one_le_exp (κ_gap * c'); linarith only [this]
    have hexp_neg : Real.exp (-κ_gap * c') ≤ (κ_gap * c')⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ hκc_pos hexp_ge
    have hc_inv_le : c'⁻¹ ≤ c' ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)
    calc deltaLobeSrc C.src Q.r_1 c' g
        ≤ C_gap * Real.exp (-κ_gap * c') := hdl_bd
      _ ≤ C_gap * (κ_gap * c')⁻¹ := mul_le_mul_of_nonneg_left hexp_neg hC_gap.le
      _ = (C_gap / κ_gap) * c'⁻¹ := by rw [mul_inv]; ring
      _ ≤ (C_gap / κ_gap) * c' ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_inv_le (by positivity)
      _ ≤ (C_gap / κ_gap) * L_c := mul_le_mul_of_nonneg_left hc_m13_le_Lc (by positivity)
  have hE_airy_le : quantAiryEps A ς d η_tr ≤ C_E * E_b := by
    unfold quantAiryEps
    change quantAiryDelta A ς + d + (deltaLobeSrc C.src Q.r_1 c' g + η) ≤
      (C_Δ + C_uT + C_gap / κ_gap + 1) * (L_c + |uAiry c' T - airyZero 1| + η)
    have hpos_sum : 0 ≤ C_Δ + C_uT + C_gap / κ_gap := by positivity
    nlinarith only [hΔ_le, hd_le, hdl_le_Lc, hLc_pos, hdu_nn, hη0, hpos_sum]
  have ha : C.a₀ ≤ c' / 12 := by
    have h24 : 24 * C.a₀ ≤ c' := Q.hcQ_src_shift.trans hc'_Q
    have ha0 : 0 < C.a₀ := (C.at_ le_rfl).pos
    linarith only [h24, ha0]
  have hvac_bd :
      |(C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t| ≤
        |∫ x in (-(A ^ 2))..(A ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re| + C_vac * E_b := by
    obtain ⟨hg, hM_pos, hvac_hi_raw, htail⟩ := hsf
    have hA2_nn : 0 ≤ A ^ 2 := sq_nonneg A
    have hA2_vir : A ^ 2 ≤ virasoroAC c' ^ 2 := chartAC_sq_le_virasoroAC_sq Q.hr1_pos hc'_pos.le
    have hre_eq := psiTildeSrc_re_integral_eq C.src hc'_pos hg (a := -(A ^ 2)) (b := A ^ 2)
      (by linarith only [hA2_vir]) hA2_vir (by linarith only [hA2_nn])
    set t_lo := virasoroDeltaChart c' (A ^ 2)
    set t_hi := virasoroDeltaChart c' (-(A ^ 2))
    have ht_lo_pos : 0 < t_lo := virasoroDeltaChart_pos hc'_pos
      (chart_real_abs_le_virasoro Q.hr1_pos hc'_pos (by rw [abs_of_nonneg hA2_nn]))
    have ht_lo_hi : t_lo ≤ t_hi := (hT_lo.trans hT_int).le
    have ht_hi_nn : 0 ≤ t_hi := ht_lo_pos.le.trans ht_lo_hi
    have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ C.src.cardyV (c' / 12) t := fun {t} ht =>
      (C.at_ ha).nonneg_V ht
    have hgv_int : IntegrableOn (fun t => g t * C.src.cardyV (c' / 12) t) (Ioi 0) :=
      hg.int_cardy.norm.mono'
        (((hg.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
    have hsplit1 : ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t =
        (∫ t in (0 : ℝ)..t_hi, g t * C.src.cardyV (c' / 12) t) +
        ∫ t in Ioi t_hi, g t * C.src.cardyV (c' / 12) t := by
      rw [intervalIntegral.integral_of_le ht_hi_nn, ← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hgv_int.mono_set Ioc_subset_Ioi_self)
        (hgv_int.mono_set (Ioi_subset_Ioi ht_hi_nn)), Ioc_union_Ioi_eq_Ioi ht_hi_nn]
    have hsplit2 : ∫ t in (0 : ℝ)..t_hi, g t * C.src.cardyV (c' / 12) t =
        (∫ t in (0 : ℝ)..t_lo, g t * C.src.cardyV (c' / 12) t) +
        ∫ t in t_lo..t_hi, g t * C.src.cardyV (c' / 12) t := by
      have hcont : ContinuousOn (fun t => g t * C.src.cardyV (c' / 12) t) (Ici 0) :=
        hg.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht_lo_pos.le)
        ((hcont.mono (fun t (ht : t ∈ Set.Icc (_ : ℝ) _) => ht_lo_pos.le.trans ht.1)).intervalIntegrable_of_Icc
          (μ := volume) ht_lo_hi)).symm
    have htail_nn : 0 ≤ ∫ t in Ioi t_hi, g t * C.src.cardyV (c' / 12) t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (htail t (hT_int.le.trans (mem_Ioi.mp ht).le))
          (hV_nn (ht_hi_nn.trans (mem_Ioi.mp ht).le))
    have h_lobe_bd : -(C.src.cardyNorm (c' / 12) g * deltaLobeSrc C.src Q.r_1 c' g) ≤
        ∫ t in (0 : ℝ)..t_lo, g t * C.src.cardyV (c' / 12) t := by
      have hlobe_eq : ∫ t in (0 : ℝ)..t_lo, |g t| * C.src.cardyV (c' / 12) t =
          C.src.cardyNorm (c' / 12) g * deltaLobeSrc C.src Q.r_1 c' g := by
        rw [deltaLobeSrc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      have hcont1 : ContinuousOn (fun t => -(g t * C.src.cardyV (c' / 12) t)) (Icc 0 t_lo) :=
        ((hg.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono Icc_subset_Ici_self).neg
      have hcont2 : ContinuousOn (fun t => |g t| * C.src.cardyV (c' / 12) t) (Icc 0 t_lo) :=
        (hg.cont.abs.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono Icc_subset_Ici_self
      have hm := intervalIntegral.integral_mono_on ht_lo_pos.le
        (hcont1.intervalIntegrable_of_Icc (μ := volume) ht_lo_pos.le)
        (hcont2.intervalIntegrable_of_Icc (μ := volume) ht_lo_pos.le) fun t ht => by
          calc -(g t * C.src.cardyV (c' / 12) t) = (-g t) * C.src.cardyV (c' / 12) t := by ring
            _ ≤ |g t| * C.src.cardyV (c' / 12) t :=
                mul_le_mul_of_nonneg_right (neg_le_abs _) (hV_nn ht.1)
      rw [intervalIntegral.integral_neg, hlobe_eq] at hm
      linarith only [hm]
    have hv_lo : (∫ x in (-(A ^ 2))..(A ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re) -
        deltaLobeSrc C.src Q.r_1 c' g ≤
        (C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t := by
      have h_int_ineq : (∫ t in t_lo..t_hi, g t * C.src.cardyV (c' / 12) t) -
          C.src.cardyNorm (c' / 12) g * deltaLobeSrc C.src Q.r_1 c' g ≤
          ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t := by
        linarith only [hsplit1, hsplit2, htail_nn, h_lobe_bd]
      have hmul := mul_le_mul_of_nonneg_left h_int_ineq (inv_nonneg.mpr hM_pos.le)
      have hid : (C.src.cardyNorm (c' / 12) g)⁻¹ *
          ((∫ t in t_lo..t_hi, g t * C.src.cardyV (c' / 12) t) -
            C.src.cardyNorm (c' / 12) g * deltaLobeSrc C.src Q.r_1 c' g) =
          (C.src.cardyNorm (c' / 12) g)⁻¹ * (∫ t in t_lo..t_hi, g t * C.src.cardyV (c' / 12) t) -
            deltaLobeSrc C.src Q.r_1 c' g := by
        field_simp [hM_pos.ne']
      rw [hid, ← hre_eq] at hmul
      exact hmul
    have hv_hi : (C.src.cardyNorm (c' / 12) g)⁻¹ *
        ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t ≤ η := by
      have hmul := mul_le_mul_of_nonneg_left hvac_hi_raw (inv_nonneg.mpr hM_pos.le)
      have hid : (C.src.cardyNorm (c' / 12) g)⁻¹ * (η * C.src.cardyNorm (c' / 12) g) = η := by
        field_simp [hM_pos.ne']
      rwa [hid] at hmul
    have hre_abs_lo :=
      neg_abs_le (∫ x in (-(A ^ 2))..(A ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re)
    have hre_abs_hi :=
      abs_nonneg (∫ x in (-(A ^ 2))..(A ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re)
    have hdl_η_le : deltaLobeSrc C.src Q.r_1 c' g + η ≤ C_vac * E_b := by
      change deltaLobeSrc C.src Q.r_1 c' g + η ≤
        (C_gap / κ_gap + 1) * (L_c + |uAiry c' T - airyZero 1| + η)
      have h1 : 0 ≤ C_gap / κ_gap := by positivity
      nlinarith only [hdl_le_Lc, hLc_pos, hdu_nn, hη0, h1]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hv_lo, hre_abs_lo, hdl_nn, hη0, hdl_η_le]
    · linarith only [hv_hi, hre_abs_hi, hdl_nn, hdl_η_le]
  exact ⟨hT_pos, hEb_pos, hc18_le, hA_ge2, hς_pos.le, hd_nn, hηtr_nn, ha1_sub_d, hDH,
    hE_airy_pos, hE_airy_le, hvac_bd⟩

/-- **Quantitative Lemma BL-N (`bl:norm`(b), `blowup_limit.tex`) at `m₀ = 1`, `N = Ai`,
for the exact linear-`b` tip blow-up `tipRescaleSrc C.src c' g` of a `CommonSource` against
`phiStar`.**

For any `C : CommonSource` with Lemma Q data `Q`:
1. **Global `L¹(ℝ)` and normalised vacuum integral rates**: there exist `(c₀, ε₀, C_glob)`
   depending only on `(C, Q)` such that for all `c' ≥ c₀`, `η ≥ 0`,
   `C.src.IsSlackFeasible (c' / 12) T η g`, and `E_c := quantBlnormEps c' T η ≤ ε₀`:
   * `∫ s : ℝ, ‖1_{(tipSMin c', ∞)}(s) tipRescaleSrc C.src c' g s - phiStar s‖ ≤ C_glob * E_c^{1/6}`,
   * `|(M_src[g])⁻¹ ∫₀^∞ g V_src| ≤ C_glob * E_c^{1/6}`.
2. **Compact `C¹` and all-order derivative rates**: for every `R > 0`, there exist `(c_R, ε_R, C_R)`
   depending only on `(C, Q, R)` such that for all `c' ≥ c_R`, `η ≥ 0`,
   `C.src.IsSlackFeasible (c' / 12) T η g`, `E_c ≤ ε_R`, and `z ∈ closedBall 0 R`:
   * `‖tipRescaleSrc C.src c' g z - phiStar z‖ ≤ C_R * E_c^{1/6}`,
   * `‖deriv (tipRescaleSrc C.src c' g) z - deriv phiStar z‖ ≤ C_R * E_c^{1/6}`,
   * `∀ k : ℕ, ‖iteratedDeriv k (tipRescaleSrc C.src c' g - phiStar) z‖ ≤ k! * C_R * E_c^{1/6}`. -/
theorem airy_blnorm_s_quant_src (C : CommonSource) (Q : LemmaQSrcData C) :
    (∃ (c₀ ε₀ C_glob : ℝ),
      max (Real.exp 1) Q.cQ ≤ c₀ ∧ 0 < ε₀ ∧ 0 < C_glob ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ},
        c₀ ≤ c' → 0 ≤ η →
        C.src.IsSlackFeasible (c' / 12) T η g →
        quantBlnormEps c' T η ≤ ε₀ →
        (∫ s : ℝ,
          ‖(Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleSrc C.src c' g (t : ℂ)) s -
            phiStar (s : ℂ)‖) ≤
          C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
        |(C.src.cardyNorm (c' / 12) g)⁻¹ *
            ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t| ≤
          C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) ∧
    (∀ {R : ℝ}, 0 < R →
      ∃ (c_R ε_R C_R : ℝ),
        max (Real.exp 1) Q.cQ ≤ c_R ∧ 0 < ε_R ∧ 0 < C_R ∧
        ∀ {c' T η : ℝ} {g : ℝ → ℝ},
          c_R ≤ c' → 0 ≤ η →
          C.src.IsSlackFeasible (c' / 12) T η g →
          quantBlnormEps c' T η ≤ ε_R →
          ∀ z ∈ closedBall (0 : ℂ) R,
            ‖tipRescaleSrc C.src c' g z - phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ‖deriv (tipRescaleSrc C.src c' g) z - deriv phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ∀ k : ℕ, ‖iteratedDeriv k (fun w => tipRescaleSrc C.src c' g w - phiStar w) z‖ ≤
              (k.factorial : ℝ) * C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) := by
  obtain ⟨c_setup, C₀, C_E, C_vac, hc_setup, hC₀, hCE_pos, hCvac_pos, hsetup⟩ :=
    blnorm_slack_chart_setup_src C Q
  obtain ⟨ε_u, _, C_L1_u, hε_u_pos, _, hCL1_u_pos, h_l1_u, h_sup_u⟩ :=
    airy_densityHyp_rates hC₀
  obtain ⟨c₀_H, _, hholo_tip⟩ := tipRescaleSrc_holo_exists C
  obtain ⟨H₀, H₁, hH₀_pos, hH₁_pos, hG_c1⟩ := airyProfile_global_c1_bounds
  obtain ⟨K_φ, hK_φ_pos, hφ_tail⟩ := phiStar_tail_rpow_le
  obtain ⟨hr_φ_pos, _, hM_φ_pos, _⟩ := quantLanger_spec
  have hb_pos : 0 < betaTip := betaTip_pos
  have hξ_pos : 0 < xiStar := xiStar_pos
  set b_V : ℝ := chartBV Q.r_1
  have hbV_pos : 0 < b_V := chartBV_pos Q.hr1_pos
  refine ⟨?_, ?_⟩
  · -- Part 1: Global `L¹(ℝ)` rate via `R_c = c'^{1/6}` truncation and unit-norm conservation
    set c_tr1 : ℝ := (max (1 / quantLangerR) (max (2 * quantLangerM / betaTip)
      (max ((1 + 1) / xiStar) ((betaTip + quantLangerM) / (2 * b_V ^ 2))))) ^ (2 : ℝ)
    set c_tr2 : ℝ := (betaTip⁻¹) ^ (6 : ℝ)
    set c₀ : ℝ := max (max c_setup c₀_H) (max c_tr1 c_tr2)
    have hc₀_ge : max (Real.exp 1) Q.cQ ≤ c₀ :=
      hc_setup.trans ((le_max_left _ _).trans (le_max_left _ _))
    set ε₀ : ℝ := min (1 / 4) (ε_u / C_E)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hε_u_pos hCE_pos)
    set C_in : ℝ := C_L1_u * C_E ^ (1 / 6 : ℝ) + 2 * quantLangerM * H₀ +
      2 * betaTip * H₁ * quantLangerM
    set C_glob : ℝ := max (2 * C_in + 2 * K_φ) (C_L1_u * C_E ^ (1 / 6 : ℝ) + C_vac)
    have hCglob_pos : 0 < C_glob :=
      lt_of_lt_of_le (by dsimp [C_in]; positivity) (le_max_left _ _)
    refine ⟨c₀, ε₀, C_glob, hc₀_ge, hε₀_pos, hCglob_pos, ?_⟩
    intro c' T η g hc' hη0 hsf hEb_le
    have hc'_setup : c_setup ≤ c' := ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
    have hc'_H : c₀_H ≤ c' := ((le_max_right _ _).trans (le_max_left _ _)).trans hc'
    have hc'_tr1 : c_tr1 ≤ c' := ((le_max_left _ _).trans (le_max_right _ _)).trans hc'
    have hc'_tr2 : c_tr2 ≤ c' := ((le_max_right _ _).trans (le_max_right _ _)).trans hc'
    have hc'_Q : Q.cQ ≤ c' := ((le_max_right _ _).trans hc₀_ge).trans hc'
    have hEb_q : quantBlnormEps c' T η ≤ 1 / 4 := hEb_le.trans (min_le_left _ _)
    have hEb_u : quantBlnormEps c' T η ≤ ε_u / C_E := hEb_le.trans (min_le_right _ _)
    obtain ⟨_, hEb_pos, hc18_le, hA2, hς0, hd0, hηtr0, ha1_d, hDH, hEa_pos, hEa_le_CE, hvac_bd⟩ :=
      hsetup hc'_setup hη0 hsf hEb_q
    have hc'_ge1 : 1 ≤ c' := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      exact hexp1.trans (((le_max_left _ _).trans hc₀_ge).trans hc')
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
    have hEa_le_εu : quantAiryEps (chartAC Q.r_1 c') (generalSigma Q.D.p_e c')
        (max 0 (airyZero 1 - chartUT c' T)) (deltaLobeSrc C.src Q.r_1 c' g + η) ≤ ε_u :=
      hEa_le_CE.trans ((mul_le_mul_of_nonneg_left hEb_u hCE_pos.le).trans_eq
        (mul_div_cancel₀ _ hCE_pos.ne'))
    obtain ⟨_, hl1_u_bd, hre_u_bd⟩ :=
      h_l1_u hA2 hς0 hd0 hηtr0 hDH ha1_d hEa_pos hEa_le_εu
    have hEa_sixth :
        (quantAiryEps (chartAC Q.r_1 c') (generalSigma Q.D.p_e c')
          (max 0 (airyZero 1 - chartUT c' T)) (deltaLobeSrc C.src Q.r_1 c' g + η)) ^ (1 / 6 : ℝ) ≤
          C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (C_E * quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEa_pos.le hEa_le_CE (by norm_num)
        _ = C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.mul_rpow hCE_pos.le hEb_pos.le
    have hvac_rate : |(C.src.cardyNorm (c' / 12) g)⁻¹ *
        ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t| ≤
        C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hEb_le1 : quantBlnormEps c' T η ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        calc quantBlnormEps c' T η = (quantBlnormEps c' T η) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hEb_pos (hEb_q.trans (by norm_num)) (by norm_num)
      have hm1 := hre_u_bd.trans (mul_le_mul_of_nonneg_left hEa_sixth hCL1_u_pos.le)
      have hm2 := mul_le_mul_of_nonneg_left hEb_le1 hCvac_pos.le
      have hsum : |∫ x in (-(chartAC Q.r_1 c' ^ 2))..(chartAC Q.r_1 c' ^ 2),
          (psiTildeSrc C.src c' g (x : ℂ)).re| + C_vac * quantBlnormEps c' T η ≤
          (C_L1_u * C_E ^ (1 / 6 : ℝ) + C_vac) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        linarith only [hm1, hm2]
      exact (hvac_bd.trans hsum).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hEb_pos.le _))
    set R_c : ℝ := c' ^ (1 / 6 : ℝ)
    have hRc_pos : 0 < R_c := Real.rpow_pos_of_pos hc'_pos _
    have hc_half_ge :
        max (1 / quantLangerR) (max (2 * quantLangerM / betaTip)
          (max ((1 + 1) / xiStar) ((betaTip + quantLangerM) / (2 * b_V ^ 2)))) ≤
        c' ^ (1 / 2 : ℝ) := by
      calc _ = c_tr1 ^ (1 / 2 : ℝ) := by
              dsimp [c_tr1]; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ c' ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_tr1 (by norm_num)
    have hc_mhalf_mul : c' ^ (1 / 2 : ℝ) * c' ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc'_pos]; norm_num
    have hε_Rc : tipEps c' * R_c = c' ^ (-(1 / 2 : ℝ)) := by
      dsimp [R_c]; unfold tipEps; rw [← Real.rpow_add hc'_pos]; norm_num
    have hc_mhalf_le_R : c' ^ (-(1 / 2 : ℝ)) ≤ quantLangerR := by
      have h1 : 1 / quantLangerR ≤ c' ^ (1 / 2 : ℝ) := (le_max_left _ _).trans hc_half_ge
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc'_pos.le (-(1 / 2 : ℝ)))
      rw [hc_mhalf_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm hr_φ_pos.le
      have hid : quantLangerR * (1 / quantLangerR * c' ^ (-(1 / 2 : ℝ))) = c' ^ (-(1 / 2 : ℝ)) := by
        field_simp [hr_φ_pos.ne']
      rwa [hid, mul_one] at hm2
    have hc_mhalf_le_b : quantLangerM * c' ^ (-(1 / 2 : ℝ)) ≤ betaTip / 2 := by
      have h1 : 2 * quantLangerM / betaTip ≤ c' ^ (1 / 2 : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hc_half_ge
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc'_pos.le (-(1 / 2 : ℝ)))
      rw [hc_mhalf_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (half_pos hb_pos).le
      have hid : (betaTip / 2) * ((2 * quantLangerM / betaTip) * c' ^ (-(1 / 2 : ℝ))) =
          quantLangerM * c' ^ (-(1 / 2 : ℝ)) := by field_simp [hb_pos.ne']
      rwa [hid, mul_one] at hm2
    have hSMin_lt : tipSMin c' < -R_c := by
      rw [tipSMin_eq_neg_div_tipEps hc'_pos, neg_div]
      have h1 : (1 + 1) / xiStar ≤ c' ^ (1 / 2 : ℝ) :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc_half_ge
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hξ_pos.le) hRc_pos.le
      have hid1 : xiStar * ((1 + 1) / xiStar) * R_c = 2 * R_c := by field_simp [hξ_pos.ne']; ring
      have hid2 : xiStar * c' ^ (1 / 2 : ℝ) * R_c = xiStar / tipEps c' := by
        dsimp [R_c]; unfold tipEps
        rw [Real.rpow_neg hc'_pos.le, div_inv_eq_mul, mul_assoc, ← Real.rpow_add hc'_pos]
        norm_num
      rw [hid1, hid2] at hm
      linarith only [hm, hRc_pos]
    let uR : ℝ → ℝ := fun s => (uOfTip c' (s : ℂ)).re
    let duR : ℝ → ℝ := fun s => (deriv (uOfTip c') (s : ℂ)).re
    have hs_in_R : ∀ {s : ℝ}, s ∈ Icc (-R_c) R_c → tipEps c' * |s| ≤ quantLangerR :=
      fun {s} hs => by
        have habs : |s| ≤ R_c := abs_le.mpr hs
        calc tipEps c' * |s| ≤ tipEps c' * R_c :=
              mul_le_mul_of_nonneg_left habs (tipEps_pos hc'_pos).le
          _ = c' ^ (-(1 / 2 : ℝ)) := hε_Rc
          _ ≤ quantLangerR := hc_mhalf_le_R
    have huR_A2 : ∀ {s : ℝ}, s ∈ Icc (-R_c) R_c →
        uR s ∈ Icc (-(chartAC Q.r_1 c' ^ 2)) (chartAC Q.r_1 c' ^ 2) := fun {s} hs => by
      obtain ⟨_, _, _, _, _, hu_tay, _⟩ := uOfTip_real_spec hc'_pos (hs_in_R hs)
      have habs : |s| ≤ R_c := abs_le.mpr hs
      have hsq : s ^ 2 ≤ R_c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hε_R2 : tipEps c' * R_c ^ 2 ≤ R_c := by
        have h1 : tipEps c' * R_c ^ 2 = c' ^ (-(1 / 3 : ℝ)) := by
          dsimp [R_c]; unfold tipEps
          rw [← Real.rpow_natCast (c' ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hc'_pos.le,
            ← Real.rpow_add hc'_pos]; norm_num
        rw [h1]; dsimp [R_c]
        exact Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)
      have hu_abs : |uR s| ≤ (betaTip + quantLangerM) * R_c := by
        have htri : |uR s| ≤ |uR s + betaTip * s| + |betaTip * s| := by
          simpa only [add_sub_cancel_right] using abs_sub (uR s + betaTip * s) (betaTip * s)
        have h1 : |uR s + betaTip * s| ≤ quantLangerM * R_c := by
          calc |uR s + betaTip * s| ≤ quantLangerM * tipEps c' * s ^ 2 := hu_tay
            _ ≤ quantLangerM * tipEps c' * R_c ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)
            _ = quantLangerM * (tipEps c' * R_c ^ 2) := by ring
            _ ≤ quantLangerM * R_c := mul_le_mul_of_nonneg_left hε_R2 hM_φ_pos.le
        have h2 : |betaTip * s| ≤ betaTip * R_c := by
          rw [abs_mul, abs_of_pos hb_pos]; exact mul_le_mul_of_nonneg_left habs hb_pos.le
        linarith only [htri, h1, h2]
      have hRc_A2 : (betaTip + quantLangerM) * R_c ≤ chartAC Q.r_1 c' ^ 2 := by
        have h1 : (betaTip + quantLangerM) / (2 * b_V ^ 2) ≤ c' ^ (1 / 2 : ℝ) :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc_half_ge
        have h2bV_pos : 0 < 2 * b_V ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2bV_pos.le) hRc_pos.le
        have hid1 : 2 * b_V ^ 2 * ((betaTip + quantLangerM) / (2 * b_V ^ 2)) * R_c =
            (betaTip + quantLangerM) * R_c := by field_simp [h2bV_pos.ne']
        have hid2 : 2 * b_V ^ 2 * c' ^ (1 / 2 : ℝ) * R_c = chartAC Q.r_1 c' ^ 2 := by
          dsimp [R_c, b_V]; rw [chartAC_sq Q.r_1 c' hc'_pos.le, mul_assoc, ← Real.rpow_add hc'_pos]
          norm_num
        rwa [hid1, hid2] at hm
      exact abs_le.mp (hu_abs.trans hRc_A2)
    have hduR_neg : ∀ {s : ℝ}, s ∈ Icc (-R_c) R_c → duR s ≤ -(betaTip / 2) := fun {s} hs => by
      obtain ⟨_, _, _, _, _, _, hd_tay⟩ := uOfTip_real_spec hc'_pos (hs_in_R hs)
      have habs : |s| ≤ R_c := abs_le.mpr hs
      have h1 : |duR s + betaTip| ≤ betaTip / 2 := by
        calc |duR s + betaTip| ≤ quantLangerM * tipEps c' * |s| := hd_tay
          _ ≤ quantLangerM * tipEps c' * R_c :=
              mul_le_mul_of_nonneg_left habs (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)
          _ = quantLangerM * c' ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hε_Rc]
          _ ≤ betaTip / 2 := hc_mhalf_le_b
      linarith only [(abs_le.mp h1).2]
    let f_ind : ℝ → ℂ :=
      (Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleSrc C.src c' g (t : ℂ))
    have hG_lip_R : ∀ x y : ℝ, ‖airyProfile (x : ℂ) - airyProfile (y : ℂ)‖ ≤ H₁ * |x - y| :=
      fun x y => by
        let gR : ℝ → ℂ := fun t => airyProfile (t : ℂ)
        have hgR_d : ∀ t : ℝ, HasDerivAt gR (deriv airyProfile (t : ℂ)) t := fun t =>
          (normProfile_differentiable airyExtremalProfile (t : ℂ)).hasDerivAt.comp_ofReal
        have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := gR)
          (fun t _ => (hgR_d t).differentiableAt)
          (fun t _ => by rw [(hgR_d t).deriv]; exact (hG_c1 t).2) (mem_univ y) (mem_univ x)
        simpa only [gR, Real.norm_eq_abs] using hm
    have hwin_L1 : (∫ s in (-R_c)..R_c, ‖f_ind s - phiStar (s : ℂ)‖) ≤
        C_in * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hRc_le : -R_c ≤ R_c := by linarith only [hRc_pos]
      let errU : ℝ → ℝ := fun u => ‖psiTildeSrc C.src c' g (u : ℂ) - airyProfile (u : ℂ)‖
      have hpt_in : ∀ s ∈ Icc (-R_c) R_c,
          ‖f_ind s - phiStar (s : ℂ)‖ ≤
            (-duR s) * errU (uR s) +
              (quantLangerM * H₀ * c' ^ (-(1 / 2 : ℝ)) +
                betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ))) := fun s hs => by
        have hs_dom : s ∈ Ioi (tipSMin c') := mem_Ioi.mpr (lt_of_lt_of_le hSMin_lt hs.1)
        have hind_s : f_ind s = tipRescaleSrc C.src c' g (s : ℂ) := indicator_of_mem hs_dom _
        have hs_R := hs_in_R hs
        have hs_norm : tipEps c' * ‖(s : ℂ)‖ ≤ quantLangerR := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hs_R
        have htip_id := uOfTip_holo_id_src hc'_pos hs_norm C.src g
        obtain ⟨_, hu_cast, _, _, hdu_cast, hu_tay, hd_tay⟩ := uOfTip_real_spec hc'_pos hs_R
        have htip_s : tipRescaleSrc C.src c' g (s : ℂ) =
            ((-duR s : ℝ) : ℂ) * psiTildeSrc C.src c' g (uR s : ℂ) := by
          rw [htip_id, hu_cast, hdu_cast]; push_cast; ring
        have hphi_s : phiStar (s : ℂ) =
            (betaTip : ℂ) * airyProfile (((-betaTip * s : ℝ)) : ℂ) := by
          rw [← normProfileS_airyExtremal_eq_phiStar_pt]
          unfold normProfileS
          rw [show normProfile airyExtremal = airyProfile from rfl]
          congr 2; push_cast; ring
        have hid : f_ind s - phiStar (s : ℂ) =
            ((-duR s : ℝ) : ℂ) * (psiTildeSrc C.src c' g (uR s : ℂ) - airyProfile (uR s : ℂ)) +
              ((-(duR s + betaTip) : ℝ) : ℂ) * airyProfile (uR s : ℂ) +
              (betaTip : ℂ) * (airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)) := by
          rw [hind_s, htip_s, hphi_s]; push_cast; ring
        have hnd_pos : 0 < -duR s := by have := hduR_neg hs; linarith only [this, hb_pos]
        have habs : |s| ≤ R_c := abs_le.mpr hs
        have hsq : s ^ 2 ≤ R_c ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hε_R2 : tipEps c' * R_c ^ 2 = c' ^ (-(1 / 3 : ℝ)) := by
          dsimp [R_c]; unfold tipEps
          rw [← Real.rpow_natCast (c' ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hc'_pos.le,
            ← Real.rpow_add hc'_pos]; norm_num
        have ht2 : |-(duR s + betaTip)| * ‖airyProfile (uR s : ℂ)‖ ≤
            quantLangerM * H₀ * c' ^ (-(1 / 2 : ℝ)) := by
          rw [abs_neg]
          have hd_le : |duR s + betaTip| ≤ quantLangerM * c' ^ (-(1 / 2 : ℝ)) :=
            hd_tay.trans ((mul_le_mul_of_nonneg_left habs
              (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)).trans_eq
              (by rw [mul_assoc, hε_Rc]))
          exact (mul_le_mul hd_le (hG_c1 (uR s)).1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have ht3 : betaTip * ‖airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)‖ ≤
            betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ)) := by
          have hlip := hG_lip_R (uR s) (-betaTip * s)
          rw [show uR s - (-betaTip * s) = uR s + betaTip * s by ring] at hlip
          have hu_le : |uR s + betaTip * s| ≤ quantLangerM * c' ^ (-(1 / 3 : ℝ)) :=
            hu_tay.trans ((mul_le_mul_of_nonneg_left hsq
              (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)).trans_eq
              (by rw [mul_assoc, hε_R2]))
          calc betaTip * ‖airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)‖
              ≤ betaTip * (H₁ * (quantLangerM * c' ^ (-(1 / 3 : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (hlip.trans (mul_le_mul_of_nonneg_left hu_le hH₁_pos.le)) hb_pos.le
            _ = betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ)) := by ring
        rw [hid]
        have htri1 := norm_add_le
          (((-duR s : ℝ) : ℂ) * (psiTildeSrc C.src c' g (uR s : ℂ) - airyProfile (uR s : ℂ)) +
            ((-(duR s + betaTip) : ℝ) : ℂ) * airyProfile (uR s : ℂ))
          ((betaTip : ℂ) * (airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)))
        have htri2 := norm_add_le
          (((-duR s : ℝ) : ℂ) * (psiTildeSrc C.src c' g (uR s : ℂ) - airyProfile (uR s : ℂ)))
          (((-(duR s + betaTip) : ℝ) : ℂ) * airyProfile (uR s : ℂ))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos] at htri1
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hnd_pos] at htri2
        dsimp only [errU]
        linarith only [htri1, htri2, ht2, ht3]
      have hcont_tip_in : ContinuousOn (fun s : ℝ => f_ind s) (Icc (-R_c) R_c) := by
        have hcont_w : ContinuousOn (fun s : ℝ => tipRescaleSrc C.src c' g (s : ℂ))
            (Icc (-R_c) R_c) := by
          refine (hholo_tip hc'_H hsf.1).continuousOn.comp continuous_ofReal.continuousOn fun s _ => ?_
          simp [tipEps_pos hc'_pos]
        refine hcont_w.congr fun s hs =>
          indicator_of_mem (mem_Ioi.mpr (lt_of_lt_of_le hSMin_lt hs.1)) _
      have hcont_lhs : ContinuousOn (fun s : ℝ => ‖f_ind s - phiStar (s : ℂ)‖) (Icc (-R_c) R_c) :=
        (hcont_tip_in.sub
          (differentiable_phiStar_all.continuous.comp continuous_ofReal).continuousOn).norm
      have hcont_duR : ContinuousOn duR (Icc (-R_c) R_c) := by
        obtain ⟨_, _, _, hφ_an, _⟩ := quantLanger_spec
        have hcont_dφ : ContinuousOn (fun s : ℝ =>
            deriv langerPhi (((tipEps c' : ℝ) : ℂ) * (s : ℂ))) (Icc (-R_c) R_c) := by
          refine hφ_an.deriv.continuousOn.comp
            (continuous_const.mul continuous_ofReal).continuousOn fun s hs => ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (tipEps_pos hc'_pos)]
          have := hs_in_R hs
          linarith only [this, hr_φ_pos]
        refine (Complex.continuous_re.comp_continuousOn hcont_dφ).congr fun s hs => ?_
        have hs_norm : tipEps c' * ‖(s : ℂ)‖ ≤ quantLangerR := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hs_in_R hs
        have hd_u := (uOfTip_spec_and_holo_id hc'_pos hs_norm).2.2.2.1
        dsimp [duR, Function.comp]
        rw [hd_u.deriv]
      have hcont_errU : ContinuousOn errU (Icc (-(chartAC Q.r_1 c' ^ 2)) (chartAC Q.r_1 c' ^ 2)) :=
        (hDH.cont_real.sub
          (((normProfile_differentiable airyExtremalProfile).continuous.comp
            continuous_ofReal).continuousOn)).norm
      have hcont_uR : ContinuousOn uR (Icc (-R_c) R_c) := fun s hs =>
        ((uOfTip_real_spec hc'_pos (hs_in_R hs)).2.2.1).continuousAt.continuousWithinAt
      have hcont_term1 : ContinuousOn (fun s => (-duR s) * errU (uR s)) (Icc (-R_c) R_c) :=
        hcont_duR.neg.mul (hcont_errU.comp hcont_uR fun s hs => huR_A2 hs)
      set K_rem : ℝ := quantLangerM * H₀ * c' ^ (-(1 / 2 : ℝ)) +
        betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ))
      have hi_lhs := hcont_lhs.intervalIntegrable_of_Icc (μ := volume) hRc_le
      have hi_t1 := hcont_term1.intervalIntegrable_of_Icc (μ := volume) hRc_le
      have hi_c : IntervalIntegrable (fun _ : ℝ => K_rem) volume (-R_c) R_c :=
        intervalIntegrable_const (μ := volume)
      have hmono := intervalIntegral.integral_mono_on hRc_le hi_lhs (hi_t1.add hi_c) hpt_in
      change (∫ s in (-R_c)..R_c, ‖f_ind s - phiStar (s : ℂ)‖) ≤
        ∫ s in (-R_c)..R_c, ((-duR s) * errU (uR s) + K_rem) at hmono
      rw [intervalIntegral.integral_add hi_t1 hi_c, intervalIntegral.integral_const,
        smul_eq_mul, show R_c - -R_c = 2 * R_c by ring] at hmono
      have hcov_t1 : (∫ s in (-R_c)..R_c, (-duR s) * errU (uR s)) ≤
          C_L1_u * C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        have hderiv_uR : ∀ s ∈ Set.uIcc (-R_c) R_c, HasDerivAt uR (duR s) s := fun s hs => by
          rw [Set.uIcc_of_le hRc_le] at hs
          exact (uOfTip_real_spec hc'_pos (hs_in_R hs)).2.2.1
        have hcont_duR_u : ContinuousOn duR (Set.uIcc (-R_c) R_c) := by
          rwa [Set.uIcc_of_le hRc_le]
        have hcont_err_img : ContinuousOn errU (uR '' Set.uIcc (-R_c) R_c) := by
          refine hcont_errU.mono ?_
          rintro u ⟨s, hs, rfl⟩
          rw [Set.uIcc_of_le hRc_le] at hs
          exact huR_A2 hs
        have hcov := intervalIntegral.integral_comp_mul_deriv' hderiv_uR hcont_duR_u hcont_err_img
        simp only [Function.comp] at hcov
        have hrew : (∫ s in (-R_c)..R_c, (-duR s) * errU (uR s)) =
            -(∫ s in (-R_c)..R_c, errU (uR s) * duR s) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => by ring
        rw [hrew, hcov, ← intervalIntegral.integral_symm (uR (-R_c)) (uR R_c)]
        have huR_ord : uR R_c ≤ uR (-R_c) := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uR
            (hcont_duR.intervalIntegrable_of_Icc (μ := volume) hRc_le)
          have hneg_int : ∫ s in (-R_c)..R_c, duR s ≤ 0 := by
            have hm := intervalIntegral.integral_mono_on hRc_le
              (hcont_duR.intervalIntegrable_of_Icc (μ := volume) hRc_le)
              (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
              fun s hs => (hduR_neg hs).trans (by linarith only [hb_pos])
            simpa using hm
          linarith only [hftc, hneg_int]
        rw [intervalIntegral.integral_of_le huR_ord]
        let errGlob : ℝ → ℝ := fun u =>
          ‖(Icc (-(chartAC Q.r_1 c' ^ 2)) (chartAC Q.r_1 c' ^ 2)).indicator
            (fun t : ℝ => psiTildeSrc C.src c' g (t : ℂ)) u - airyProfile (u : ℂ)‖
        have hint_glob : Integrable errGlob :=
          (((hDH.cont_real.integrableOn_Icc).integrable_indicator measurableSet_Icc).sub
            (normProfile_integrable airyExtremalProfile)).norm
        have huR_lo := (huR_A2 ⟨hRc_le, le_rfl⟩).1
        have huR_hi := (huR_A2 ⟨le_rfl, hRc_le⟩).2
        have hcongr : ∫ u in Ioc (uR R_c) (uR (-R_c)), errU u =
            ∫ u in Ioc (uR R_c) (uR (-R_c)), errGlob u :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu => by
            have hu_mem : u ∈ Icc (-(chartAC Q.r_1 c' ^ 2)) (chartAC Q.r_1 c' ^ 2) :=
              ⟨huR_lo.trans hu.1.le, hu.2.trans huR_hi⟩
            dsimp [errU, errGlob]; rw [indicator_of_mem hu_mem]
        rw [hcongr]
        exact (setIntegral_le_integral hint_glob (Eventually.of_forall fun _ => norm_nonneg _)).trans
          (hl1_u_bd.trans ((mul_le_mul_of_nonneg_left hEa_sixth hCL1_u_pos.le).trans_eq (by ring)))
      have hrem_bd : 2 * R_c * K_rem ≤
          (2 * quantLangerM * H₀ + 2 * betaTip * H₁ * quantLangerM) *
            (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        have hr1 : R_c * c' ^ (-(1 / 2 : ℝ)) = c' ^ (-(1 / 3 : ℝ)) := by
          dsimp [R_c]; rw [← Real.rpow_add hc'_pos]; norm_num
        have hr2 : R_c * c' ^ (-(1 / 3 : ℝ)) = c' ^ (-(1 / 6 : ℝ)) := by
          dsimp [R_c]; rw [← Real.rpow_add hc'_pos]; norm_num
        have hc3_18 : c' ^ (-(1 / 3 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
        have hc6_18 : c' ^ (-(1 / 6 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
        have hexp : 2 * R_c * K_rem =
            (2 * quantLangerM * H₀) * (R_c * c' ^ (-(1 / 2 : ℝ))) +
              (2 * betaTip * H₁ * quantLangerM) * (R_c * c' ^ (-(1 / 3 : ℝ))) := by
          dsimp [K_rem]; ring
        rw [hexp, hr1, hr2]
        have hm1 := mul_le_mul_of_nonneg_left hc3_18 (by positivity : 0 ≤ 2 * quantLangerM * H₀)
        have hm2 := mul_le_mul_of_nonneg_left hc6_18
          (by positivity : 0 ≤ 2 * betaTip * H₁ * quantLangerM)
        linarith only [hm1, hm2]
      dsimp only [C_in]
      linarith only [hmono, hcov_t1, hrem_bd]
    have ha : C.a₀ ≤ c' / 12 := by
      have h24 : 24 * C.a₀ ≤ c' := Q.hcQ_src_shift.trans hc'_Q
      have ha0 : 0 < C.a₀ := (C.at_ le_rfl).pos
      linarith only [h24, ha0]
    obtain ⟨hint_dom, _, hnorm_dom⟩ := tipRescaleSrc_norm_integral_of_pos hc'_pos
      (fun {t} ht => (C.at_ ha).nonneg_V ht) hsf.1 hsf.2.1
    have hint_f : Integrable f_ind := hint_dom.integrable_indicator measurableSet_Ioi
    have hf1 : ∫ s : ℝ, ‖f_ind s‖ = 1 := by
      have h1 : ∀ s : ℝ, ‖f_ind s‖ =
          (Ioi (tipSMin c')).indicator (fun t : ℝ => ‖tipRescaleSrc C.src c' g (t : ℂ)‖) s :=
        fun s => by by_cases hs : s ∈ Ioi (tipSMin c') <;> simp [f_ind, hs]
      simp_rw [h1]
      rw [integral_indicator measurableSet_Ioi, hnorm_dom]
    have hg1 : ∫ s : ℝ, ‖phiStar (s : ℂ)‖ = 1 := by
      simp_rw [← normProfileS_airyExtremal_eq_phiStar_pt]
      exact normProfileS_integral_norm airyExtremalProfile
    have hb_inv_Rc : betaTip⁻¹ ≤ R_c := by
      calc betaTip⁻¹ = c_tr2 ^ (1 / 6 : ℝ) := by
            dsimp [c_tr2]; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ R_c := Real.rpow_le_rpow (by positivity) hc'_tr2 (by norm_num)
    have htail_Rc : 1 - (∫ s in (-R_c)..R_c, ‖phiStar (s : ℂ)‖) ≤
        K_φ * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have h1 := hφ_tail hb_inv_Rc
      have hr : R_c ^ (-(1 / 2 : ℝ)) = c' ^ (-(1 / 12 : ℝ)) := by
        dsimp [R_c]; rw [← Real.rpow_mul hc'_pos.le]; norm_num
      rw [hr] at h1
      have hc12_18 : c' ^ (-(1 / 12 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
      exact h1.trans (mul_le_mul_of_nonneg_left hc12_18 hK_φ_pos.le)
    have hglob_raw := l1_dist_le_two_window_add_two_tail_of_unit_norm
      hint_f integrable_phiStar_real hf1 hg1 hRc_pos.le
    have hglob_rate : (∫ s : ℝ, ‖f_ind s - phiStar (s : ℂ)‖) ≤
        C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hsum : (∫ s : ℝ, ‖f_ind s - phiStar (s : ℂ)‖) ≤
          (2 * C_in + 2 * K_φ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        linarith only [hglob_raw, hwin_L1, htail_Rc]
      exact hsum.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hEb_pos.le _))
    exact ⟨hglob_rate, hvac_rate⟩
  · -- Part 2: Compact `C¹` and `iteratedDeriv k` rates on `closedBall 0 R`
    intro R hR_pos
    set R₁ : ℝ := max 1 ((betaTip + 1) * (R + 2))
    have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
    obtain ⟨ε₁_u, C_sup_u, hε₁_pos, hCsup_pos, h_c1_u⟩ := h_sup_u hR₁_ge1
    have hG_entire : Differentiable ℂ airyProfile := normProfile_differentiable airyExtremalProfile
    have hG_an_univ : AnalyticOnNhd ℂ airyProfile univ :=
      (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hG_entire.differentiableOn
    obtain ⟨M_G0_raw, hMG0_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn hG_entire.continuous.continuousOn
    obtain ⟨M_G1_raw, hMG1_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
        (hG_an_univ.deriv.continuousOn.mono (subset_univ _))
    set M_G0 : ℝ := max M_G0_raw 1
    have hMG0_pos : 0 < M_G0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set M_G1 : ℝ := max M_G1_raw 1
    have hMG1_pos : 0 < M_G1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set c_disc : ℝ := (max ((R + 1) / quantLangerR)
      (max (quantLangerM * (R + 1)) (4 * (R + 2)))) ^ (3 / 2 : ℝ)
    set c_R : ℝ := max (max c_setup c₀_H) c_disc
    have hc_R_ge : max (Real.exp 1) Q.cQ ≤ c_R :=
      hc_setup.trans ((le_max_left _ _).trans (le_max_left _ _))
    set ε_R : ℝ := min (1 / 4) (ε₁_u / C_E)
    have hε_R_pos : 0 < ε_R := lt_min (by norm_num) (div_pos hε₁_pos hCE_pos)
    set C_R : ℝ := (betaTip + 1) * C_sup_u * C_E ^ (1 / 6 : ℝ) +
      quantLangerM * (R + 1) * M_G0 + betaTip * M_G1 * quantLangerM * (R + 1) ^ 2
    have hC_R_pos : 0 < C_R := by dsimp [C_R]; positivity
    refine ⟨c_R, ε_R, C_R, hc_R_ge, hε_R_pos, hC_R_pos, ?_⟩
    intro c' T η g hc' hη0 hsf hEb_le z hz
    have hc'_setup : c_setup ≤ c' := ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
    have hc'_H : c₀_H ≤ c' := ((le_max_right _ _).trans (le_max_left _ _)).trans hc'
    have hc'_disc : c_disc ≤ c' := (le_max_right _ _).trans hc'
    have hEb_q : quantBlnormEps c' T η ≤ 1 / 4 := hEb_le.trans (min_le_left _ _)
    have hEb_u1 : quantBlnormEps c' T η ≤ ε₁_u / C_E := hEb_le.trans (min_le_right _ _)
    obtain ⟨_, hEb_pos, hc18_le, hA2, hς0, hd0, hηtr0, ha1_d, hDH, hEa_pos, hEa_le_CE, _⟩ :=
      hsetup hc'_setup hη0 hsf hEb_q
    have hc'_ge1 : 1 ≤ c' := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      exact hexp1.trans (((le_max_left _ _).trans hc_R_ge).trans hc')
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
    have hEa_le_ε1 : quantAiryEps (chartAC Q.r_1 c') (generalSigma Q.D.p_e c')
        (max 0 (airyZero 1 - chartUT c' T)) (deltaLobeSrc C.src Q.r_1 c' g + η) ≤ ε₁_u :=
      hEa_le_CE.trans ((mul_le_mul_of_nonneg_left hEb_u1 hCE_pos.le).trans_eq
        (mul_div_cancel₀ _ hCE_pos.ne'))
    have hEa_sixth :
        (quantAiryEps (chartAC Q.r_1 c') (generalSigma Q.D.p_e c')
          (max 0 (airyZero 1 - chartUT c' T)) (deltaLobeSrc C.src Q.r_1 c' g + η)) ^ (1 / 6 : ℝ) ≤
          C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (C_E * quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEa_pos.le hEa_le_CE (by norm_num)
        _ = C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.mul_rpow hCE_pos.le hEb_pos.le
    have hc23_disc :
        max ((R + 1) / quantLangerR) (max (quantLangerM * (R + 1)) (4 * (R + 2))) ≤
        c' ^ (2 / 3 : ℝ) := by
      calc _ = c_disc ^ (2 / 3 : ℝ) := by
              dsimp [c_disc]; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ c' ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_disc (by norm_num)
    have hc_mul_ε : c' ^ (2 / 3 : ℝ) * tipEps c' = 1 := by
      unfold tipEps; rw [← Real.rpow_add hc'_pos]; norm_num
    have hε_pos : 0 < tipEps c' := tipEps_pos hc'_pos
    have hε_sixth : tipEps c' ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      unfold tipEps
      exact (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
    have h2R2_ε_lt1 : 2 * (R + 2) * tipEps c' < 1 := by
      have h1 : 4 * (R + 2) ≤ c' ^ (2 / 3 : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hc23_disc
      have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
      rw [hc_mul_ε] at hm
      have hpos : 0 < (R + 2) * tipEps c' := by positivity
      linarith only [hm, hpos]
    have htip_ball : DifferentiableOn ℂ (tipRescaleSrc C.src c' g) (ball (0 : ℂ) (R + 2)) :=
      tipRescaleSrc_holo_ball hc'_pos h2R2_ε_lt1 (hholo_tip hc'_H hsf.1)
    let h_err : ℂ → ℂ := fun w => tipRescaleSrc C.src c' g w - phiStar w
    have hh_diff : DifferentiableOn ℂ h_err (ball (0 : ℂ) (R + 2)) :=
      htip_ball.sub differentiable_phiStar_all.differentiableOn
    have hh_sup : ∀ w ∈ closedBall (0 : ℂ) (R + 1),
        ‖h_err w‖ ≤ C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      intro w hw
      have hwn : ‖w‖ ≤ R + 1 := mem_closedBall_zero_iff.mp hw
      have hw_in_R : tipEps c' * ‖w‖ ≤ quantLangerR := by
        have h1 : (R + 1) / quantLangerR ≤ c' ^ (2 / 3 : ℝ) := (le_max_left _ _).trans hc23_disc
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 hε_pos.le) hr_φ_pos.le
        rw [hc_mul_ε, mul_one] at hm
        have hid : quantLangerR * ((R + 1) / quantLangerR * tipEps c') = tipEps c' * (R + 1) := by
          field_simp [hr_φ_pos.ne']
        rw [hid] at hm
        exact (mul_le_mul_of_nonneg_left hwn hε_pos.le).trans hm
      obtain ⟨_, _, _, _, hu_tay, hd_tay, _⟩ := uOfTip_spec_and_holo_id hc'_pos hw_in_R
      have htip_id := uOfTip_holo_id_src hc'_pos hw_in_R C.src g
      have hM_R1_ε_le1 : quantLangerM * (R + 1) * tipEps c' ≤ 1 := by
        have h1 : quantLangerM * (R + 1) ≤ c' ^ (2 / 3 : ℝ) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hc23_disc
        have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
        rwa [hc_mul_ε] at hm
      have hd_err1 : ‖deriv (uOfTip c') w + (betaTip : ℂ)‖ ≤
          quantLangerM * (R + 1) * tipEps c' :=
        hd_tay.trans ((mul_le_mul_of_nonneg_left hwn (by positivity)).trans_eq (by ring))
      have hd_norm_le : ‖-(deriv (uOfTip c') w)‖ ≤ betaTip + 1 := by
        rw [norm_neg]
        have htri : ‖deriv (uOfTip c') w‖ ≤
            ‖deriv (uOfTip c') w + (betaTip : ℂ)‖ + ‖(betaTip : ℂ)‖ := by
          simpa only [add_sub_cancel_right] using
            norm_sub_le (deriv (uOfTip c') w + (betaTip : ℂ)) (betaTip : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos] at htri
        linarith only [htri, hd_err1, hM_R1_ε_le1]
      have hu_err_w : ‖uOfTip c' w + (betaTip : ℂ) * w‖ ≤
          quantLangerM * (R + 1) ^ 2 * tipEps c' := by
        have hsq : ‖w‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
        exact hu_tay.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
      have hu_mem_R1 : uOfTip c' w ∈ closedBall (0 : ℂ) R₁ := by
        rw [mem_closedBall_zero_iff]
        have htri : ‖uOfTip c' w‖ ≤
            ‖uOfTip c' w + (betaTip : ℂ) * w‖ + ‖(betaTip : ℂ) * w‖ := by
          simpa only [add_sub_cancel_right] using
            norm_sub_le (uOfTip c' w + (betaTip : ℂ) * w) ((betaTip : ℂ) * w)
        have h1 : quantLangerM * (R + 1) ^ 2 * tipEps c' ≤ R + 1 := by
          calc quantLangerM * (R + 1) ^ 2 * tipEps c'
              = (quantLangerM * (R + 1) * tipEps c') * (R + 1) := by ring
            _ ≤ 1 * (R + 1) := mul_le_mul_of_nonneg_right hM_R1_ε_le1 (by positivity)
            _ = R + 1 := one_mul _
        have h2 : ‖(betaTip : ℂ) * w‖ ≤ betaTip * (R + 1) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
          exact mul_le_mul_of_nonneg_left hwn hb_pos.le
        have h3 : (betaTip + 1) * (R + 1) ≤ R₁ :=
          (mul_le_mul_of_nonneg_left (by linarith only) (by positivity)).trans (le_max_right _ _)
        linarith only [htri, hu_err_w, h1, h2, h3]
      have hbw_mem_R1 : -(betaTip : ℂ) * w ∈ closedBall (0 : ℂ) R₁ := by
        rw [mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hb_pos]
        exact (mul_le_mul_of_nonneg_left (by linarith only [hwn] : ‖w‖ ≤ R + 2) hb_pos.le).trans
          ((mul_le_mul_of_nonneg_right (by linarith only : betaTip ≤ betaTip + 1)
            (by positivity)).trans (le_max_right _ _))
      have hid : h_err w =
          (-(deriv (uOfTip c') w)) *
            (psiTildeSrc C.src c' g (uOfTip c' w) - airyProfile (uOfTip c' w)) +
          (-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w) +
          (betaTip : ℂ) * (airyProfile (uOfTip c' w) - airyProfile (-(betaTip : ℂ) * w)) := by
        dsimp [h_err]
        rw [htip_id, ← normProfileS_airyExtremal_eq_phiStar_pt]
        unfold normProfileS
        rw [show normProfile airyExtremal = airyProfile from rfl]
        ring
      have h_u := (h_c1_u hA2 hς0 hd0 hηtr0 hDH ha1_d hEa_pos hEa_le_ε1
        (uOfTip c' w) hu_mem_R1).1
      have ht1 : ‖(-(deriv (uOfTip c') w)) *
          (psiTildeSrc C.src c' g (uOfTip c' w) - airyProfile (uOfTip c' w))‖ ≤
          (betaTip + 1) * C_sup_u * C_E ^ (1 / 6 : ℝ) *
            (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        rw [norm_mul]
        exact (mul_le_mul hd_norm_le
          (h_u.trans (mul_le_mul_of_nonneg_left hEa_sixth hCsup_pos.le))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : ‖(-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w)‖ ≤
          quantLangerM * (R + 1) * M_G0 * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        rw [norm_mul, norm_neg]
        have hG0 : ‖airyProfile (uOfTip c' w)‖ ≤ M_G0 :=
          (hMG0_raw _ hu_mem_R1).trans (le_max_left _ _)
        exact (mul_le_mul (hd_err1.trans (mul_le_mul_of_nonneg_left hε_sixth (by positivity)))
          hG0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht3 : ‖(betaTip : ℂ) *
          (airyProfile (uOfTip c' w) - airyProfile (-(betaTip : ℂ) * w))‖ ≤
          betaTip * M_G1 * quantLangerM * (R + 1) ^ 2 *
            (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
        have hmvt := (convex_closedBall (0 : ℂ) R₁).norm_image_sub_le_of_norm_deriv_le
          (f := airyProfile) (fun u _ => hG_entire u)
          (fun u hu => (hMG1_raw u hu).trans (le_max_left M_G1_raw 1)) hbw_mem_R1 hu_mem_R1
        have h_sub_eq : uOfTip c' w - (-(betaTip : ℂ) * w) = uOfTip c' w + (betaTip : ℂ) * w := by
          ring
        rw [h_sub_eq] at hmvt
        have hm1 := hmvt.trans (mul_le_mul_of_nonneg_left
          (hu_err_w.trans (mul_le_mul_of_nonneg_left hε_sixth (by positivity))) hMG1_pos.le)
        exact (mul_le_mul_of_nonneg_left hm1 hb_pos.le).trans_eq (by ring)
      rw [hid]
      have htri1 := norm_add_le
        ((-(deriv (uOfTip c') w)) *
          (psiTildeSrc C.src c' g (uOfTip c' w) - airyProfile (uOfTip c' w)) +
          (-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w))
        ((betaTip : ℂ) * (airyProfile (uOfTip c' w) - airyProfile (-(betaTip : ℂ) * w)))
      have htri2 := norm_add_le
        ((-(deriv (uOfTip c') w)) *
          (psiTildeSrc C.src c' g (uOfTip c' w) - airyProfile (uOfTip c' w)))
        ((-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w))
      dsimp only [C_R]
      linarith only [htri1, htri2, ht1, ht2, ht3]
    obtain ⟨h0, hd1, hdk⟩ := cauchy_all_derivs_of_sup_ball hh_diff hh_sup hz
    have hz_ball : z ∈ ball (0 : ℂ) (R + 2) :=
      (closedBall_subset_ball (by linarith only)).trans (ball_subset_ball le_rfl) hz
    have hderiv_eq : deriv h_err z = deriv (tipRescaleSrc C.src c' g) z - deriv phiStar z :=
      ((htip_ball.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt.sub
        (differentiable_phiStar_all z).hasDerivAt).deriv
    rw [hderiv_eq] at hd1
    exact ⟨h0, hd1, fun k => (hdk k).trans_eq (by ring)⟩

/-- `LemmaQSrcData`-free wrapper for `airy_blnorm_s_quant_src` at any `C : CommonSource`
(with `fullLineSrc C.src c' g` on `ℝ`). -/
theorem airy_blnorm_s_quant_of_common (C : CommonSource) :
    (∃ (c₀ ε₀ C_glob : ℝ),
      max (Real.exp 1) (24 * C.a₀) ≤ c₀ ∧ 0 < ε₀ ∧ 0 < C_glob ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ},
        c₀ ≤ c' → 0 ≤ η →
        C.src.IsSlackFeasible (c' / 12) T η g →
        quantBlnormEps c' T η ≤ ε₀ →
        (∫ s : ℝ, ‖fullLineSrc C.src c' g s - phiStar (s : ℂ)‖) ≤
          C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
        |(C.src.cardyNorm (c' / 12) g)⁻¹ *
            ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t| ≤
          C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) ∧
    (∀ {R : ℝ}, 0 < R →
      ∃ (c_R ε_R C_R : ℝ),
        max (Real.exp 1) (24 * C.a₀) ≤ c_R ∧ 0 < ε_R ∧ 0 < C_R ∧
        ∀ {c' T η : ℝ} {g : ℝ → ℝ},
          c_R ≤ c' → 0 ≤ η →
          C.src.IsSlackFeasible (c' / 12) T η g →
          quantBlnormEps c' T η ≤ ε_R →
          ∀ z ∈ closedBall (0 : ℂ) R,
            ‖tipRescaleSrc C.src c' g z - phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ‖deriv (tipRescaleSrc C.src c' g) z - deriv phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ∀ k : ℕ, ‖iteratedDeriv k (fun w => tipRescaleSrc C.src c' g w - phiStar w) z‖ ≤
              (k.factorial : ℝ) * C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  obtain ⟨⟨c₀, ε₀, C_glob, hc₀, hε₀, hCg, hglob⟩, hloc⟩ := airy_blnorm_s_quant_src C Q
  refine ⟨⟨c₀, ε₀, C_glob, (max_le_max_left _ Q.hcQ_src_shift).trans hc₀, hε₀, hCg,
    fun {c' T η g} hc' hη0 hsf hEb => ?_⟩, fun {R} hR => ?_⟩
  · obtain ⟨hl1, hvac⟩ := hglob hc' hη0 hsf hEb
    have hc'_pos : 0 < c' :=
      lt_of_lt_of_le (Real.exp_pos 1) (((le_max_left _ _).trans hc₀).trans hc')
    simp_rw [indicator_tipRescaleSrc_eq_fullLineSrc C.src hc'_pos g] at hl1
    exact ⟨hl1, hvac⟩
  · obtain ⟨c_R, ε_R, C_R, hcR, hεR, hCR, hR_bd⟩ := hloc hR
    exact ⟨c_R, ε_R, C_R, (max_le_max_left _ Q.hcQ_src_shift).trans hcR, hεR, hCR, hR_bd⟩

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_blnorm_s_quant_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_s_quant_src

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_blnorm_s_quant_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_s_quant_of_common

end FormalResearch.ModularBootstrap.Rigidity
