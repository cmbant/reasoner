module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerChartMain
public import FormalResearch.ModularBootstrap.Mixtures.PmixJets

/-!
# General-Weight Outer Phase and Shifted Airy Chart (`ctu:jets`, `cts:cauchy-dual` (1), Step A2)

Parameterises the Virasoro shifted Airy chart construction (`FiveTerm/LowerVirasoroPsi`,
`FiveTerm/LowerChartMain`) over the general outer function `GoutWA w A` (`Mixtures/JetsOuter`,
`Mixtures/JetsG1`, `Mixtures/JetsG3`) for any integer weight `w ≥ 1` and `JetAmplitude A`,
reusing the universal fold-tip geometry `psiBase`, the edge-multiplier factor `virasoroTM`,
`odd_holomorphic_factor`, and `fj_inverse_chart`:

* `goutWA_log_taylor`: local holomorphic logarithm `L` of `GoutWA w A` near `0`, real-symmetric,
  with Taylor coefficients `(0, g₁(w, A), g₂(w, A), g₃(w, A))`.
* `gwPsiEps` and `gwPsiEps_spec`: analytic real-symmetric fold-chart shift family `ψ_ε^{(w, A)}`
  with uniform `C¹` bounds, `ψ_0(0) = (jMinWA / cStar) / betaTip`,
  `ψ_0'(0) = gamma0Of g₁ g₃`, and exact phase matching on the negative real band.
* `generalWeight_lowerChart_WA`: `LowerChart (jMinWA w hw hA) (gamma0WA w hw hA) (gwC1 w hw hA) (gwPhi w hw hA) (gwUhat w hw hA)`.
* `generalWeight_lowerChart`: for every `prob : FixedWeightProblem` with `hw : 1 ≤ prob.w`,
  `∃ γ0 c1 phi uhat, 0 < c1 ∧ LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat`.
* `gwUhat_phase_match`: exact phase-transfer identity on `-5 c₁² c^{2/3} ≤ u < 0` for `GoutWA w A`,
  matching `cts:phic-exp` and `cts:boas` for downstream Steps A6–A8.
-/

@[expose] public section

open Complex Metric Set Filter Topology Real
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.SignUncertainty.CtOuter

noncomputable section

/-! ### 1. Constant-identity bridge and complex-conjugation helper -/

private lemma sqrt_slitY_div_two_betaTip_gw :
    √slitY / (2 * betaTip ^ (3 / 2 : ℝ)) = 3 / (8 * √2) := by
  have hpi := Real.pi_pos
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hY_pos : 0 < slitY := by unfold slitY; positivity
  have hsY_pos : 0 < √slitY := Real.sqrt_pos.mpr hY_pos
  have hsY_sq : √slitY ^ 2 = π / (2 * √2) := by
    rw [Real.sq_sqrt hY_pos.le]; rfl
  have hk_eq : KTip = 2 * π * kTip := rfl
  have hbt : betaTip ^ (3 / 2 : ℝ) = (3 / 4 : ℝ) * KTip := by
    linarith only [four_thirds_betaTip_rpow]
  have hbt' : betaTip ^ (3 / 2 : ℝ) = 8 / (3 * √2) * √slitY := by
    rw [hbt, hk_eq, kTip_eq_slit]
    have hc3 : √slitY ^ 3 = (π / (2 * √2)) * √slitY := by
      rw [pow_succ, hsY_sq]
    rw [hc3]
    field_simp [hpi.ne', h2pos.ne']
    norm_num
  rw [hbt']
  field_simp [hsY_pos.ne', h2pos.ne']
  nlinarith only [h2sq]

/-- For any real first jet `g1`, the fold-tip prefactor converts `g1` to `(alphaTip * g1 / cStar) / betaTip`. -/
lemma psi0_const_eq_alphaTip_div_cStar_betaTip (g1 : ℝ) :
    √slitY / (2 * betaTip ^ (3 / 2 : ℝ)) * g1 = (alphaTip * g1 / cStar) / betaTip := by
  rw [sqrt_slitY_div_two_betaTip_gw]
  unfold alphaTip cStar
  have hxi : xiStar ≠ 0 := xiStar_pos.ne'
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  have h2 : √2 ≠ 0 := by positivity
  field_simp
  ring

/-- For any real first and third jets `g1, g3`, the fold-tip derivative equals `gamma0Of g1 g3`. -/
lemma psi0_deriv_eq_gamma0Of (g1 g3 : ℝ) :
    √slitY / (2 * betaTip ^ (3 / 2 : ℝ)) * (slitY * g3 - slitB / 2 * g1) = gamma0Of g1 g3 := by
  rw [sqrt_slitY_div_two_betaTip_gw]
  unfold gamma0Of slitY slitB
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := by positivity
  field_simp
  rw [h2sq]
  ring

private lemma hasDerivAt_conj_conj_gw {g : ℂ → ℂ} {z d : ℂ}
    (hg : HasDerivAt g d (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ d) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hcont : Continuous fun t : ℂ => starRingEnd ℂ t := Complex.continuous_conj
  have htend : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, map_eq_zero] using ht
  have hlim := (hcont.tendsto d).comp (hg.comp htend)
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [map_mul, map_inv₀, Complex.conj_conj, map_sub, map_add]

private lemma conj_symm_of_real_ball_gw {g : ℂ → ℂ} {r : ℝ} (_hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r))
    (hreal : ∃ δ > 0, δ ≤ r ∧ ∀ x : ℝ, 0 < x → x < δ → (g (x : ℂ)).im = 0) :
    ∀ w ∈ ball (0 : ℂ) r, g (starRingEnd ℂ w) = starRingEnd ℂ (g w) := by
  obtain ⟨δ, hδ_pos, hδ_le, him⟩ := hreal
  let g_c : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
  have hgc_diff : DifferentiableOn ℂ g_c (ball 0 r) := fun w hw => by
    have hw' : starRingEnd ℂ w ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw
    exact (hasDerivAt_conj_conj_gw
      ((hg.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt)).differentiableAt.differentiableWithinAt
  have han_g : AnalyticOnNhd ℂ g (ball 0 r) := hg.analyticOnNhd isOpen_ball
  have han_gc : AnalyticOnNhd ℂ g_c (ball 0 r) := hgc_diff.analyticOnNhd isOpen_ball
  set w0 : ℝ := δ / 2
  have hw0_pos : 0 < w0 := half_pos hδ_pos
  have hw0_mem : (w0 : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0_pos]
    dsimp [w0]; linarith only [hδ_pos, hδ_le]
  have h_eqon : EqOn g g_c (ball 0 r) := by
    refine han_g.eqOn_of_preconnected_of_frequently_eq han_gc
      (convex_ball _ _).isPreconnected hw0_mem ?_
    rw [frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hw0V, hVU⟩ := hU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (w0 : ℂ) hw0V
    set x : ℝ := w0 + min (ε / 2) (δ / 4)
    have hxw : x ≠ w0 := by
      have : 0 < min (ε / 2) (δ / 4) := lt_min (half_pos hε_pos) (by positivity)
      linarith only [this]
    have hx_pos : 0 < x := by
      have : 0 ≤ min (ε / 2) (δ / 4) := le_min (half_pos hε_pos).le (by positivity)
      linarith only [hw0_pos, this]
    have hx_lt : x < δ := by
      have h1 : min (ε / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
      dsimp [x, w0]; linarith only [hδ_pos, h1]
    have hx_eq : g (x : ℂ) = g_c (x : ℂ) := by
      dsimp [g_c]
      apply Complex.ext <;> simp [him x hx_pos hx_lt]
    refine ⟨(x : ℂ), hVU ⟨hball ?_, Complex.ofReal_injective.ne hxw⟩, hx_eq⟩
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [x]
    rw [add_sub_cancel_left, abs_of_nonneg (le_min (half_pos hε_pos).le (by positivity))]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  intro w hw
  have hwc : starRingEnd ℂ w ∈ ball (0 : ℂ) r := by
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw
  have h := h_eqon hwc
  dsimp [g_c] at h
  simpa only [Complex.conj_conj] using h

private lemma mem_closure_halfDisc_of_re_zero {y : ℝ} (hy : |y| < 1) :
    (y : ℂ) * Complex.I ∈ closure halfDisc := by
  rw [Metric.mem_closure_iff]
  intro ε hε_pos
  set δ : ℝ := min (ε / 2) ((1 - |y|) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by linarith only [hy])
  refine ⟨(δ : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hnorm_d : ‖(δ : ℂ) + (y : ℂ) * Complex.I‖ ≤ δ + |y| := by
        calc ‖(δ : ℂ) + (y : ℂ) * Complex.I‖
            ≤ ‖(δ : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = δ + |y| := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have : δ ≤ (1 - |y|) / 2 := min_le_right _ _
      linarith only [hnorm_d, this, hy]
    · simp [hδ_pos]
  · rw [dist_eq_norm]
    have hsub : (y : ℂ) * Complex.I - ((δ : ℂ) + (y : ℂ) * Complex.I) = -(δ : ℂ) := by ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)

private lemma three_deriv_comp_const_mul_gw {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    iteratedDeriv 3 (fun z : ℂ => F (a * z)) 0 = a ^ 3 * iteratedDeriv 3 F 0 := by
  have h1 : ∀ z ∈ ball (0 : ℂ) ρ,
      deriv (fun w => F (a * w)) z = a * deriv F (a * z) := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have haz : a * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ = ‖z‖ := one_mul _
        _ < ρ := hz
    have hdF : HasDerivAt F (deriv F (a * z)) (a * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds haz)).hasDerivAt
    have hdz : HasDerivAt (fun w : ℂ => a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    have hdc : HasDerivAt (fun w => F (a * w)) (deriv F (a * z) * a) z := hdF.comp z hdz
    simpa [mul_comm] using hdc.deriv
  have hF1 : DifferentiableOn ℂ (deriv F) (ball 0 ρ) := hF.deriv isOpen_ball
  have h2 : ∀ z ∈ ball (0 : ℂ) ρ,
      deriv (deriv (fun w => F (a * w))) z = a ^ 2 * deriv (deriv F) (a * z) := fun z hz => by
    have heq : deriv (fun w => F (a * w)) =ᶠ[𝓝 z] (fun w => a * deriv F (a * w)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using h1 w hw
    rw [heq.deriv_eq]
    rw [mem_ball_zero_iff] at hz
    have haz : a * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ = ‖z‖ := one_mul _
        _ < ρ := hz
    have hdF1 : HasDerivAt (deriv F) (deriv (deriv F) (a * z)) (a * z) :=
      (hF1.differentiableAt (isOpen_ball.mem_nhds haz)).hasDerivAt
    have hdz : HasDerivAt (fun w : ℂ => a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    have hdc0 : HasDerivAt (fun w => deriv F (a * w)) (deriv (deriv F) (a * z) * a) z :=
      hdF1.comp z hdz
    have hdc := hdc0.const_mul a
    rw [hdc.deriv]; ring
  have hF2 : DifferentiableOn ℂ (deriv (deriv F)) (ball 0 ρ) := hF1.deriv isOpen_ball
  have h3 : deriv (deriv (deriv (fun w => F (a * w)))) 0 = a ^ 3 * deriv (deriv (deriv F)) 0 := by
    have heq : deriv (deriv (fun w => F (a * w))) =ᶠ[𝓝 0] (fun w => a ^ 2 * deriv (deriv F) (a * w)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw using h2 w hw
    rw [heq.deriv_eq]
    have hdF2 : HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) 0) 0 :=
      (hF2.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).hasDerivAt
    have hdz : HasDerivAt (fun w : ℂ => a * w) a 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul a
    have hdc0 : HasDerivAt (fun w => deriv (deriv F) (a * w)) (deriv (deriv (deriv F)) 0 * a) 0 := by
      simpa [Function.comp_def, mul_zero] using hdF2.comp_of_eq 0 hdz (mul_zero a).symm
    have hdc := hdc0.const_mul (a ^ 2)
    rw [hdc.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact h3

/-! ### 2. Local holomorphic logarithm `L` of `GoutWA w A` and its cubic Taylor jet -/

/-- **Holomorphic logarithm of `GoutWA w A` near `0` (`ctu:jets`)**:
for every `w ≥ 1` and `JetAmplitude A`, there exist `ρ > 0` and `L : ℂ → ℂ` holomorphic and
real-symmetric on `ball 0 ρ` such that `GoutWA w A z = exp (L z)` on `closure halfDisc ∩ ball 0 ρ`,
with Taylor coefficients `L(0) = 0`, `L'(0) = g₁(w, A)`, `L''(0)/2 = g₂(w, A)`,
and `L'''(0)/6 = g₃(w, A)`. -/
theorem goutWA_log_taylor (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, L (starRingEnd ℂ z) = starRingEnd ℂ (L z)) ∧
      (∀ z ∈ closure halfDisc, ‖z‖ < ρ → GoutWA w A z = Complex.exp (L z)) ∧
      L 0 = 0 ∧
      deriv L 0 = (g1OutWA w hw hA : ℂ) ∧
      deriv (deriv L) 0 / 2 = (g2OutWA w hw hA : ℂ) ∧
      deriv (deriv (deriv L)) 0 / 6 = (g3OutWA w hw hA : ℂ) := by
  obtain ⟨Gl, ρ0, hρ0_pos, hρ0_le, hGl_diff, hGl_eq⟩ := goutWA_local w hA
  have hGl0 : Gl 0 = 1 := by
    rw [← hGl_eq 0 zero_mem_closure_halfDisc (by simpa using hρ0_pos)]
    exact goutWA_zero w hA
  have hGl_cont : ContinuousAt Gl 0 :=
    (hGl_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ0_pos))).continuousAt
  have hev : ∀ᶠ z : ℂ in 𝓝 0, ‖Gl z - 1‖ < 1 / 2 := by
    have : Tendsto Gl (𝓝 0) (𝓝 1) := by simpa [hGl0] using hGl_cont.tendsto
    have hball : ∀ᶠ z : ℂ in 𝓝 0, Gl z ∈ ball (1 : ℂ) (1 / 2) :=
      this.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num))
    exact hball.mono fun _ hz => by simpa [Metric.mem_ball, dist_eq_norm] using hz
  obtain ⟨ρ1, hρ1_pos, hρ1_ball⟩ := Metric.mem_nhds_iff.mp hev
  set ρ : ℝ := min ρ0 (min ρ1 (1 / 4))
  have hρ_pos : 0 < ρ := lt_min hρ0_pos (lt_min hρ1_pos (by norm_num))
  have hρ_le_ρ0 : ρ ≤ ρ0 := min_le_left _ _
  have hρ_le_ρ1 : ρ ≤ ρ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_14 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hGl_slit : ∀ z ∈ ball (0 : ℂ) ρ, Gl z ∈ Complex.slitPlane := fun z hz => by
    have hnorm : ‖Gl z - 1‖ < 1 / 2 := hρ1_ball (ball_subset_ball hρ_le_ρ1 hz)
    have habs : |(Gl z - 1).re| ≤ ‖Gl z - 1‖ := Complex.abs_re_le_norm _
    have hre : 1 / 2 < (Gl z).re := by
      have : (Gl z - 1).re = (Gl z).re - 1 := by simp
      rw [this] at habs
      linarith only [(abs_lt.mp (habs.trans_lt hnorm)).1]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hre]))
  let L : ℂ → ℂ := fun z => Complex.log (Gl z)
  have hL_diff : DifferentiableOn ℂ L (ball (0 : ℂ) ρ) := fun z hz => by
    have hdGl : DifferentiableAt ℂ Gl z :=
      hGl_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hρ_le_ρ0 hz))
    exact ((Complex.hasDerivAt_log (hGl_slit z hz)).differentiableAt.comp z hdGl).differentiableWithinAt
  have hL_exp : ∀ z ∈ closure halfDisc, ‖z‖ < ρ → GoutWA w A z = Complex.exp (L z) := by
    intro z hz hzn
    have hz_ball : z ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr hzn
    have hne : Gl z ≠ 0 := Complex.slitPlane_ne_zero (hGl_slit z hz_ball)
    rw [hGl_eq z hz (hzn.trans_le hρ_le_ρ0)]
    exact (Complex.exp_log hne).symm
  have hL_real : ∀ x : ℝ, 0 < x → x < ρ → L (x : ℂ) = ((logGoutWAR w A x : ℝ) : ℂ) := by
    intro x hx0 hxρ
    have hx4 : x < 1 / 4 := hxρ.trans_le hρ_le_14
    have hx1 : x < 1 := by linarith
    have hxc : (x : ℂ) ∈ closure halfDisc :=
      subset_closure ⟨by simpa [abs_of_pos hx0] using hx1, by simpa using hx0⟩
    have hx_ρ0 : ‖(x : ℂ)‖ < ρ0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      exact hxρ.trans_le hρ_le_ρ0
    obtain ⟨hG_re, hG_pos, _⟩ := goutWA_real_eq hA hx0 hx4
    dsimp [L, logGoutWAR]
    rw [← hGl_eq (x : ℂ) hxc hx_ρ0]
    conv_lhs => rw [hG_re]
    exact (Complex.ofReal_log hG_pos.le).symm
  have hL_conj : ∀ z ∈ ball (0 : ℂ) ρ, L (starRingEnd ℂ z) = starRingEnd ℂ (L z) := by
    refine conj_symm_of_real_ball_gw hρ_pos hL_diff ?_
    refine ⟨ρ, hρ_pos, le_rfl, fun x hx0 hxρ => ?_⟩
    rw [hL_real x hx0 hxρ, Complex.ofReal_im]
  obtain ⟨h0, h1, h2, h3⟩ := taylor_of_real_segment hρ_pos hL_diff hL_real (jet_logGoutWAR hw hA)
  refine ⟨ρ, hρ_pos, L, hL_diff, hL_conj, hL_exp, ?_, h1, h2, h3⟩
  simpa using h0

/-! ### 3. General outer odd factor `T_out^{(w, A)}` via `odd_holomorphic_factor` -/

private lemma gwTout_exists (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ rTout yTout Mout : ℝ,
      0 < rTout ∧ 0 < yTout ∧ yTout ^ 2 ≤ rTout / 4 ∧ yTout ≤ 1 / 2 ∧ 0 ≤ Mout ∧
      ∃ T_out : ℂ → ℂ,
        DifferentiableOn ℂ T_out (ball 0 rTout) ∧
        (∀ z ∈ ball (0 : ℂ) rTout, T_out (starRingEnd ℂ z) = starRingEnd ℂ (T_out z)) ∧
        T_out 0 = (g1OutWA w hw hA : ℂ) ∧
        deriv T_out 0 = ((-g3OutWA w hw hA : ℝ) : ℂ) ∧
        (∀ z ∈ closedBall (0 : ℂ) (rTout / 4), ‖T_out z‖ ≤ Mout ∧ ‖deriv T_out z‖ ≤ Mout) ∧
        (∀ y : ℝ, 0 < y → y < yTout →
          y * (T_out ((y ^ 2 : ℝ) : ℂ)).re = Complex.arg (GoutWA w A (Complex.I * (y : ℂ)))) := by
  obtain ⟨ρL, hρL, L, hL_diff, hL_conj, hL_exp, hL0, hdL0, _, hdddL0⟩ := goutWA_log_taylor w hw hA
  have hL_cont : ContinuousAt L 0 :=
    (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρL))).continuousAt
  have hev_L : ∀ᶠ z : ℂ in 𝓝 0, ‖L z‖ < π / 4 := by
    have : Tendsto L (𝓝 0) (𝓝 0) := by simpa [hL0] using hL_cont.tendsto
    have hball : ∀ᶠ z : ℂ in 𝓝 0, L z ∈ ball (0 : ℂ) (π / 4) :=
      this.eventually (Metric.ball_mem_nhds (0 : ℂ) (div_pos Real.pi_pos (by norm_num)))
    exact hball.mono fun _ h => by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨δL, hδL_pos, hδL_ball⟩ := Metric.mem_nhds_iff.mp hev_L
  let oL : ℂ → ℂ := fun z => (L (Complex.I * z) - L (-Complex.I * z)) / (2 * Complex.I)
  have hoL_diff : DifferentiableOn ℂ oL (ball 0 ρL) := fun z hz => by
    have hz1 : Complex.I * z ∈ ball (0 : ℂ) ρL := by
      simpa [mem_ball_zero_iff, norm_mul, Complex.norm_I] using hz
    have hz2 : -Complex.I * z ∈ ball (0 : ℂ) ρL := by
      simpa [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I] using hz
    have hd1 := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).comp z
      ((hasDerivAt_id z).const_mul Complex.I).differentiableAt
    have hd2 := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz2)).comp z
      ((hasDerivAt_id z).const_mul (-Complex.I)).differentiableAt
    exact ((hd1.sub hd2).div_const (2 * Complex.I)).differentiableWithinAt
  have hoL_odd : ∀ z ∈ ball (0 : ℂ) ρL, oL (-z) = -oL z := fun z _ => by
    dsimp [oL]
    rw [show Complex.I * -z = -Complex.I * z by ring,
      show -Complex.I * -z = Complex.I * z by ring]
    ring
  have hoL_conj : ∀ z ∈ ball (0 : ℂ) ρL, oL (starRingEnd ℂ z) = starRingEnd ℂ (oL z) := fun z hz => by
    have hz1 : Complex.I * z ∈ ball (0 : ℂ) ρL := by
      simpa [mem_ball_zero_iff, norm_mul, Complex.norm_I] using hz
    have hz2 : -Complex.I * z ∈ ball (0 : ℂ) ρL := by
      simpa [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I] using hz
    have hc1 : Complex.I * starRingEnd ℂ z = starRingEnd ℂ (-Complex.I * z) := by
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg]
    have hc2 : -Complex.I * starRingEnd ℂ z = starRingEnd ℂ (Complex.I * z) := by
      simp only [map_mul, Complex.conj_I]
    dsimp [oL]
    rw [hc1, hc2, hL_conj _ hz2, hL_conj _ hz1]
    have h2I : starRingEnd ℂ (2 * Complex.I) = -(2 * Complex.I) := by
      simp only [map_mul, map_ofNat, Complex.conj_I]; ring
    rw [map_div₀, map_sub, h2I]
    ring
  have hdoL_0 : deriv oL 0 = (g1OutWA w hw hA : ℂ) := by
    have h0 : HasDerivAt L (g1OutWA w hw hA : ℂ) 0 := by
      simpa [hdL0] using (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρL))).hasDerivAt
    have hd_iz : HasDerivAt (fun z : ℂ => Complex.I * z) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    have hd_niz : HasDerivAt (fun z : ℂ => -Complex.I * z) (-Complex.I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-Complex.I)
    have h1 : HasDerivAt (fun z => L (Complex.I * z)) (Complex.I * (g1OutWA w hw hA : ℂ)) 0 := by
      simpa [Function.comp_def, mul_comm] using h0.comp_of_eq 0 hd_iz (mul_zero _).symm
    have h2 : HasDerivAt (fun z => L (-Complex.I * z)) (-Complex.I * (g1OutWA w hw hA : ℂ)) 0 := by
      simpa [Function.comp_def, mul_comm] using h0.comp_of_eq 0 hd_niz (mul_zero _).symm
    have h12 := (h1.sub h2).div_const (2 * Complex.I)
    have hval : (Complex.I * (g1OutWA w hw hA : ℂ) - -Complex.I * (g1OutWA w hw hA : ℂ)) / (2 * Complex.I) =
        (g1OutWA w hw hA : ℂ) := by
      field_simp [Complex.I_ne_zero]
      ring
    rw [hval] at h12
    exact h12.deriv
  have hddd_oL0 : iteratedDeriv 3 oL 0 / 6 = ((-g3OutWA w hw hA : ℝ) : ℂ) := by
    have h1 : iteratedDeriv 3 (fun z => L (Complex.I * z)) 0 = Complex.I ^ 3 * iteratedDeriv 3 L 0 :=
      three_deriv_comp_const_mul_gw hρL hL_diff (by simp)
    have h2 : iteratedDeriv 3 (fun z => L (-Complex.I * z)) 0 = (-Complex.I) ^ 3 * iteratedDeriv 3 L 0 :=
      three_deriv_comp_const_mul_gw hρL hL_diff (by simp)
    have hoL_fun : oL = ((1 / (2 * Complex.I)) • fun z => L (Complex.I * z) - L (-Complex.I * z)) := by
      ext z; simp [oL, div_eq_inv_mul, smul_eq_mul]
    have hd1 : ContDiffAt ℂ 3 (fun z => L (Complex.I * z)) 0 := by
      have hdiff1 : DifferentiableOn ℂ (fun z => L (Complex.I * z)) (ball 0 ρL) := fun z hz => by
        have hz1 : Complex.I * z ∈ ball (0 : ℂ) ρL := by simpa [mem_ball_zero_iff, norm_mul] using hz
        exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz1)).comp z
          ((hasDerivAt_id z).const_mul Complex.I).differentiableAt).differentiableWithinAt
      exact ((hdiff1.analyticOnNhd isOpen_ball) 0 (mem_ball_self hρL)).contDiffAt
    have hd2 : ContDiffAt ℂ 3 (fun z => L (-Complex.I * z)) 0 := by
      have hdiff2 : DifferentiableOn ℂ (fun z => L (-Complex.I * z)) (ball 0 ρL) := fun z hz => by
        have hz2 : -Complex.I * z ∈ ball (0 : ℂ) ρL := by
          simpa [mem_ball_zero_iff, norm_mul, norm_neg] using hz
        exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz2)).comp z
          ((hasDerivAt_id z).const_mul (-Complex.I)).differentiableAt).differentiableWithinAt
      exact ((hdiff2.analyticOnNhd isOpen_ball) 0 (mem_ball_self hρL)).contDiffAt
    rw [hoL_fun, iteratedDeriv_const_smul (hd1.sub hd2),
      show (fun z => L (Complex.I * z) - L (-Complex.I * z)) =
        (fun z => L (Complex.I * z)) - (fun z => L (-Complex.I * z)) from rfl,
      iteratedDeriv_sub hd1 hd2, h1, h2]
    have hL3 : iteratedDeriv 3 L 0 / 6 = (g3OutWA w hw hA : ℂ) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdddL0
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have hnI3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
        _ = -((-1) * Complex.I) := by rw [Complex.I_sq]
        _ = Complex.I := by ring
    rw [hI3, hnI3, smul_eq_mul]
    calc (1 / (2 * Complex.I) * (-Complex.I * iteratedDeriv 3 L 0 - Complex.I * iteratedDeriv 3 L 0)) / 6
        = -(iteratedDeriv 3 L 0 / 6) := by field_simp [Complex.I_ne_zero]; ring
      _ = -(g3OutWA w hw hA : ℂ) := by rw [hL3]
      _ = ((-g3OutWA w hw hA : ℝ) : ℂ) := by push_cast; ring
  set rL : ℝ := min (ρL / 2) (1 / 2)
  have hrL_pos : 0 < rL := by positivity
  have hrL_lt : rL < ρL := (min_le_left _ _).trans_lt (half_lt_self hρL)
  have h_bdd : BddAbove ((fun z => ‖oL z‖) '' closedBall (0 : ℂ) rL) :=
    ((isCompact_closedBall (0 : ℂ) rL).image_of_continuousOn
      ((hoL_diff.mono (closedBall_subset_ball hrL_lt)).continuousOn.norm)).bddAbove
  set Bout : ℝ := max (sSup ((fun z => ‖oL z‖) '' closedBall (0 : ℂ) rL)) 0
  have hBout_nn : 0 ≤ Bout := le_max_right _ _
  have hBout_bd : ∀ z ∈ closedBall (0 : ℂ) rL, ‖oL z‖ ≤ Bout := fun z hz =>
    (le_csSup h_bdd ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  obtain ⟨T_out, hT_diff, hT_conj, hT_eq, hT0, hdT0, hT_bd, hdT_bd⟩ :=
    odd_holomorphic_factor hρL hrL_pos hrL_lt hBout_nn hoL_diff hBout_bd hoL_odd hoL_conj
  rw [hdoL_0] at hT0
  rw [hddd_oL0] at hdT0
  set yTout : ℝ := min (min (rL / 3) δL) (1 / 2)
  have hyTout_pos : 0 < yTout := lt_min (lt_min (by positivity) hδL_pos) (by norm_num)
  have hyTout_rL3 : yTout ≤ rL / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hyTout_half : yTout ≤ 1 / 2 := min_le_right _ _
  let rTout : ℝ := rL ^ 2 / 2
  have hrTout_pos : 0 < rTout := by positivity
  have hy2_le : yTout ^ 2 ≤ rTout / 4 := by
    have h1 : yTout ^ 2 ≤ (rL / 3) ^ 2 := pow_le_pow_left₀ hyTout_pos.le hyTout_rL3 2
    have h2 : (rL / 3) ^ 2 ≤ rTout / 4 := by dsimp [rTout]; nlinarith only [sq_nonneg rL]
    linarith only [h1, h2]
  let Mout : ℝ := max (4 / 3 * Bout / rL) (32 / 3 * Bout / rL ^ 3)
  have hMout_nn : 0 ≤ Mout := le_max_of_le_left (by positivity)
  refine ⟨rTout, yTout, Mout, hrTout_pos, hyTout_pos, hy2_le, hyTout_half, hMout_nn, T_out,
    hT_diff.mono (ball_subset_ball (by dsimp [rTout]; nlinarith only [hrL_pos])),
    fun z hz => hT_conj z (ball_subset_ball (by dsimp [rTout]; nlinarith only [hrL_pos]) hz),
    hT0, hdT0, fun z hz => ?_, fun y hy0 hy_lt => ?_⟩
  · have hw4 : z ∈ closedBall (0 : ℂ) (rL ^ 2 / 4) :=
      closedBall_subset_closedBall (by dsimp [rTout]; nlinarith only [hrL_pos]) hz
    have hw8 : z ∈ closedBall (0 : ℂ) (rL ^ 2 / 8) :=
      closedBall_subset_closedBall (by dsimp [rTout]; linarith only []) hz
    exact ⟨(hT_bd z hw4).trans (le_max_left _ _), (hdT_bd z hw8).trans (le_max_right _ _)⟩
  · have hy_rL : y < rL := hy_lt.trans_le (hyTout_rL3.trans (by linarith only [hrL_pos]))
    have hy_δL : y < δL := hy_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hy_1 : y < 1 := hy_lt.trans_le hyTout_half |>.trans (by norm_num)
    have hy_ρL : ‖Complex.I * (y : ℂ)‖ < ρL := by
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0] using
        hy_rL.trans hrL_lt
    have hy_cl : Complex.I * (y : ℂ) ∈ closure halfDisc := by
      rw [mul_comm]; exact mem_closure_halfDisc_of_re_zero (by rw [abs_of_pos hy0]; exact hy_1)
    have hG_exp : GoutWA w A (Complex.I * (y : ℂ)) = Complex.exp (L (Complex.I * (y : ℂ))) :=
      hL_exp _ hy_cl hy_ρL
    have hL_im_eq : L (-Complex.I * (y : ℂ)) = starRingEnd ℂ (L (Complex.I * (y : ℂ))) := by
      have h1 : Complex.I * (y : ℂ) ∈ ball (0 : ℂ) ρL := mem_ball_zero_iff.mpr hy_ρL
      rw [show -Complex.I * (y : ℂ) = starRingEnd ℂ (Complex.I * (y : ℂ)) by simp [Complex.conj_I]]
      exact hL_conj _ h1
    have hoL_y : oL (y : ℂ) = ((L (Complex.I * (y : ℂ))).im : ℂ) := by
      dsimp [oL]
      rw [hL_im_eq]
      have hsub : L (Complex.I * (y : ℂ)) - starRingEnd ℂ (L (Complex.I * (y : ℂ))) =
          ((2 * (L (Complex.I * (y : ℂ))).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [hsub]
      field_simp [Complex.I_ne_zero]
      push_cast; ring
    have hT_y : (y : ℂ) * T_out ((y ^ 2 : ℝ) : ℂ) = oL (y : ℂ) := by
      have hy_ball : (y : ℂ) ∈ ball (0 : ℂ) rL := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]; exact hy_rL
      simpa [← Complex.ofReal_pow] using (hT_eq (y : ℂ) hy_ball).symm
    have hT_re : y * (T_out ((y ^ 2 : ℝ) : ℂ)).re = (L (Complex.I * (y : ℂ))).im := by
      have hre := congrArg Complex.re hT_y
      rw [hoL_y, Complex.ofReal_re] at hre
      simpa [Complex.mul_re] using hre
    have hLim_bd : |(L (Complex.I * (y : ℂ))).im| < π / 4 := by
      have hIy_mem : Complex.I * (y : ℂ) ∈ ball (0 : ℂ) δL := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hy0]
        exact hy_δL
      have hL_norm : ‖L (Complex.I * (y : ℂ))‖ < π / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hδL_ball hIy_mem
      exact (Complex.abs_im_le_norm _).trans_lt hL_norm
    have harg_eq : Complex.arg (GoutWA w A (Complex.I * (y : ℂ))) = (L (Complex.I * (y : ℂ))).im := by
      rw [hG_exp]
      have hsplit : Complex.exp (L (Complex.I * (y : ℂ))) =
          ((Real.exp (L (Complex.I * (y : ℂ))).re : ℝ) : ℂ) *
            Complex.exp (((L (Complex.I * (y : ℂ))).im : ℂ) * Complex.I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      rw [hsplit, Complex.arg_real_mul _ (Real.exp_pos _), Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I
        ⟨by linarith [(abs_lt.mp hLim_bd).1, Real.pi_pos],
         by linarith [(abs_lt.mp hLim_bd).2, Real.pi_pos]⟩
    rw [hT_re, harg_eq]

/-! ### 4. General-weight fold phase shift `gwPsiEps` and its specification -/

/-- Packaged general-weight outer odd factor `T_out^{(w, A)}`. -/
structure GwToutPack (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) where
  rTout : ℝ
  yTout : ℝ
  Mout : ℝ
  hrTout_pos : 0 < rTout
  hyTout_pos : 0 < yTout
  hy2_le : yTout ^ 2 ≤ rTout / 4
  hyTout_half : yTout ≤ 1 / 2
  hMout_nn : 0 ≤ Mout
  Tout : ℂ → ℂ
  hTout_diff : DifferentiableOn ℂ Tout (ball 0 rTout)
  hTout_conj : ∀ z ∈ ball (0 : ℂ) rTout, Tout (starRingEnd ℂ z) = starRingEnd ℂ (Tout z)
  hTout_0 : Tout 0 = (g1OutWA w hw hA : ℂ)
  hdTout_0 : deriv Tout 0 = ((-g3OutWA w hw hA : ℝ) : ℂ)
  hTout_bd : ∀ z ∈ closedBall (0 : ℂ) (rTout / 4), ‖Tout z‖ ≤ Mout ∧ ‖deriv Tout z‖ ≤ Mout
  hTout_real : ∀ y : ℝ, 0 < y → y < yTout →
    y * (Tout ((y ^ 2 : ℝ) : ℂ)).re = Complex.arg (GoutWA w A (Complex.I * (y : ℂ)))

lemma gwToutPack_nonempty (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    Nonempty (GwToutPack w hw hA) := by
  obtain ⟨rTout, yTout, Mout, hrTout_pos, hyTout_pos, hy2_le, hyTout_half, hMout_nn,
    Tout, hTout_diff, hTout_conj, hTout_0, hdTout_0, hTout_bd, hTout_real⟩ := gwTout_exists w hw hA
  exact ⟨⟨rTout, yTout, Mout, hrTout_pos, hyTout_pos, hy2_le, hyTout_half, hMout_nn,
    Tout, hTout_diff, hTout_conj, hTout_0, hdTout_0, hTout_bd, hTout_real⟩⟩

/-- Canonical `GwToutPack` for `(w, A)`. -/
def gwToutPack (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) : GwToutPack w hw hA :=
  Classical.choice (gwToutPack_nonempty w hw hA)

/-- Boundary phase derivative `γ₀(w, A) = gamma0Of (g₁(w, A)) (g₃(w, A))` (`cts:phic-exp`). -/
def gamma0WA (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) : ℝ :=
  gamma0Of (g1OutWA w hw hA) (g3OutWA w hw hA)

/-- General-weight fold-chart phase shift `ψ_ε^{(w, A)}(a)` (`ε ∈ [0, 1/4]`). -/
def gwPsiEps (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) (ε : ℝ) (a : ℂ) : ℂ :=
  if 0 ≤ ε ∧ ε ≤ 1 / 4 then
    (psiBase.Y0 (-a)) ^ ((1 / 2 : ℝ) : ℂ) / ((2 * betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((gwToutPack w hw hA).Tout (-a * psiBase.Y0 (-a)) + virasoroTM ε (-a * psiBase.Y0 (-a)))
  else 0

/-- Complete analytic, jet, and real-band phase-matching specification of `gwPsiEps`
for general `(w, A)` (`cts:cauchy-dual` (1), `cts:phic-exp`, `ctu:jets`). -/
theorem gwPsiEps_spec (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ ρ_ψ r_ψ M_ψ C_ψ r_τ : ℝ,
      0 < r_ψ ∧ r_ψ < ρ_ψ ∧ 0 ≤ M_ψ ∧ 0 ≤ C_ψ ∧ 0 < r_τ ∧ r_τ ≤ 1 / (10 * π) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 4 →
        DifferentiableOn ℂ (gwPsiEps w hw hA ε) (ball 0 ρ_ψ) ∧
        (∀ a ∈ ball (0 : ℂ) ρ_ψ,
          gwPsiEps w hw hA ε (starRingEnd ℂ a) = starRingEnd ℂ (gwPsiEps w hw hA ε a)) ∧
        (∀ a ∈ closedBall (0 : ℂ) r_ψ,
          ‖gwPsiEps w hw hA ε a‖ ≤ M_ψ ∧ ‖deriv (gwPsiEps w hw hA ε) a‖ ≤ M_ψ) ∧
        |(gwPsiEps w hw hA ε 0).re - (jMinWA w hw hA / cStar) / betaTip| ≤ C_ψ * ε ∧
        |(deriv (gwPsiEps w hw hA ε) 0).re - gamma0WA w hw hA| ≤ C_ψ * ε) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 4 →
        ∀ x : ℝ, xiStar < x → tauPhase x < r_ψ →
          x < xiStar + r_τ ∧
          lowerYVal x ∈ Ioo (0 : ℝ) 1 ∧
          2 * betaTip ^ (3 / 2 : ℝ) * √(tauPhase x) *
              (gwPsiEps w hw hA ε ((-(tauPhase x) : ℝ) : ℂ)).re =
            Complex.arg (GoutWA w A (Complex.I * (lowerYVal x : ℂ))) +
              2 * Complex.arg ((1 + ε : ℂ) * (1 + (Complex.I * (lowerYVal x : ℂ)) ^ 2) /
                (1 + (Complex.I * (lowerYVal x : ℂ)) ^ 2 +
                  (ε : ℂ) * (1 + Complex.I * (lowerYVal x : ℂ))))) := by
  let tp := gwToutPack w hw hA
  let wRad : ℝ := min (tp.rTout / 4) (1 / 32)
  have hwRad_pos : 0 < wRad := lt_min (div_pos tp.hrTout_pos (by norm_num)) (by norm_num)
  let g0 : ℂ → ℂ := fun a =>
    (psiBase.Y0 (-a)) ^ ((1 / 2 : ℝ) : ℂ) / ((2 * betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  let argW : ℂ → ℂ := fun a => -a * psiBase.Y0 (-a)
  let psiOut : ℂ → ℂ := fun a => g0 a * tp.Tout (argW a)
  have hargW0 : argW 0 = 0 := by simp [argW]
  have hargW_cont : ContinuousAt argW 0 := by
    have hY0c : ContinuousAt psiBase.Y0 (-0) := by
      simpa using (psiBase.hY0_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))).continuousAt
    exact (continuousAt_id.neg).mul (hY0c.comp continuous_neg.continuousAt)
  have hev_argW : ∀ᶠ a : ℂ in 𝓝 0, ‖argW a‖ < wRad := by
    have : Tendsto argW (𝓝 0) (𝓝 0) := by simpa [hargW0] using hargW_cont.tendsto
    have hball : ∀ᶠ a : ℂ in 𝓝 0, argW a ∈ ball (0 : ℂ) wRad :=
      this.eventually (Metric.ball_mem_nhds (0 : ℂ) hwRad_pos)
    exact hball.mono fun _ h => by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨rA, hrA_pos, hrA_ball⟩ := Metric.mem_nhds_iff.mp hev_argW
  let rHalf : ℝ := min (psiBase.rY / 2) rA
  have hrHalf_pos : 0 < rHalf := lt_min (half_pos psiBase.hrY_pos) hrA_pos
  have hY0_bdd : BddAbove ((fun τ => ‖psiBase.Y0 τ‖) '' closedBall (0 : ℂ) rHalf) :=
    ((isCompact_closedBall (0 : ℂ) rHalf).image_of_continuousOn
      ((psiBase.hY0_diff.mono (closedBall_subset_ball
        (by dsimp [rHalf]; linarith only [min_le_left (psiBase.rY / 2) rA, psiBase.hrY_pos]))).continuousOn.norm)).bddAbove
  set MY0 : ℝ := max (sSup ((fun τ => ‖psiBase.Y0 τ‖) '' closedBall (0 : ℂ) rHalf)) 1
  have hMY0_pos : 0 < MY0 := by positivity
  let ρ_ψ : ℝ := min rHalf (tp.yTout ^ 2 / (2 * MY0))
  have hρψ_pos : 0 < ρ_ψ := lt_min hrHalf_pos (by have := tp.hyTout_pos; positivity)
  let r_ψ : ℝ := ρ_ψ / 2
  have hrψ_pos : 0 < r_ψ := half_pos hρψ_pos
  have hrψ_lt : r_ψ < ρ_ψ := half_lt_self hρψ_pos
  have hg0_diff : DifferentiableOn ℂ g0 (ball 0 ρ_ψ) := fun a ha => by
    have ha' : -a ∈ ball (0 : ℂ) psiBase.rY := by
      rw [mem_ball_zero_iff, norm_neg]
      exact (mem_ball_zero_iff.mp ha).trans_le
        ((min_le_left _ _).trans (min_le_left _ _) |>.trans (half_le_self psiBase.hrY_pos.le))
    have hdY := ((psiBase.hY0_diff.differentiableAt
      (isOpen_ball.mem_nhds ha')).comp a (hasDerivAt_neg a).differentiableAt).hasDerivAt
    have hdPow := hdY.cpow_const (c := ((1 / 2 : ℝ) : ℂ)) (psiBase.hY0_pos _ ha').2
    exact (hdPow.div_const _).differentiableAt.differentiableWithinAt
  have hargW_diff : DifferentiableOn ℂ argW (ball 0 ρ_ψ) := fun a ha => by
    have ha' : -a ∈ ball (0 : ℂ) psiBase.rY := by
      rw [mem_ball_zero_iff, norm_neg]
      exact (mem_ball_zero_iff.mp ha).trans_le
        ((min_le_left _ _).trans (min_le_left _ _) |>.trans (half_le_self psiBase.hrY_pos.le))
    have hdY := (psiBase.hY0_diff.differentiableAt
      (isOpen_ball.mem_nhds ha')).comp a (hasDerivAt_neg a).differentiableAt
    exact (differentiableAt_id.neg.mul hdY).differentiableWithinAt
  have hpsiOut_diff : DifferentiableOn ℂ psiOut (ball 0 ρ_ψ) := fun a ha => by
    have ha_rA : a ∈ ball (0 : ℂ) rA :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ha
    have haw : argW a ∈ ball (0 : ℂ) tp.rTout := by
      have h1 : ‖argW a‖ < wRad := hrA_ball ha_rA
      exact mem_ball_zero_iff.mpr
        (h1.trans_le ((min_le_left _ _).trans (div_le_self tp.hrTout_pos.le (by norm_num))))
    have hdT := (tp.hTout_diff.differentiableAt (isOpen_ball.mem_nhds haw)).comp a
      (hargW_diff.differentiableAt (isOpen_ball.mem_nhds ha))
    exact ((hg0_diff.differentiableAt (isOpen_ball.mem_nhds ha)).mul hdT).differentiableWithinAt
  have hcomp_bdd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (ball 0 ρ_ψ) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ closedBall (0 : ℂ) r_ψ, ‖F a‖ ≤ B := fun {F} hF => by
    have hb : BddAbove ((fun a => ‖F a‖) '' closedBall (0 : ℂ) r_ψ) :=
      ((isCompact_closedBall (0 : ℂ) r_ψ).image_of_continuousOn
        ((hF.mono (closedBall_subset_ball hrψ_lt)).continuousOn.norm)).bddAbove
    refine ⟨max (sSup ((fun a => ‖F a‖) '' closedBall (0 : ℂ) r_ψ)) 0, le_max_right _ _, fun a ha =>
      (le_csSup hb ⟨a, ha, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨Mg0, hMg0, hMg0_bd⟩ := hcomp_bdd hg0_diff
  obtain ⟨Mg0', hMg0', hMg0'_bd⟩ := hcomp_bdd (hg0_diff.deriv isOpen_ball)
  obtain ⟨Marg', hMarg', hMarg'_bd⟩ := hcomp_bdd (hargW_diff.deriv isOpen_ball)
  obtain ⟨MpOut, hMpOut, hMpOut_bd⟩ := hcomp_bdd hpsiOut_diff
  obtain ⟨MpOut', hMpOut', hMpOut'_bd⟩ := hcomp_bdd (hpsiOut_diff.deriv isOpen_ball)
  let CM : ℝ := max (Mg0 * (32 / 3)) (Mg0' * (32 / 3) + Mg0 * (Marg' * (1024 / 3)))
  have hCM_nn : 0 ≤ CM := le_max_of_le_left (by positivity)
  let M_ψ : ℝ := max MpOut MpOut' + CM * (1 / 4)
  have hMψ_nn : 0 ≤ M_ψ := by positivity
  have hg0_0 : g0 0 = ((√slitY / (2 * betaTip ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
    dsimp [g0]
    rw [neg_zero, psiBase.hY0_0]
    have hYpos : 0 < slitY := by unfold slitY; positivity
    rw [← Complex.ofReal_cpow hYpos.le, Real.sqrt_eq_rpow]
    push_cast; rfl
  have hdg0_0 : deriv g0 0 =
      ((-(√slitY / (2 * betaTip ^ (3 / 2 : ℝ)) * (slitB / 2)) : ℝ) : ℂ) := by
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) psiBase.rY := mem_ball_self psiBase.hrY_pos
    have hdY : HasDerivAt (fun a => psiBase.Y0 (-a)) (-((slitY * slitB : ℝ) : ℂ)) 0 := by
      have h1 : HasDerivAt psiBase.Y0 (deriv psiBase.Y0 0) 0 :=
        (psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
      rw [psiBase.hd_Y0] at h1
      have h2 := h1.comp_of_eq (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
      simpa [Function.comp_def] using h2
    have hY_slit : psiBase.Y0 (-0) ∈ Complex.slitPlane := by
      rw [neg_zero]; exact (psiBase.hY0_pos 0 h0_mem).2
    have hpow := hdY.cpow_const hY_slit (c := ((1 / 2 : ℝ) : ℂ))
    have hg0d := hpow.div_const ((2 * betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ)
    rw [hg0d.deriv, neg_zero, psiBase.hY0_0]
    have hYpos : 0 < slitY := by unfold slitY; positivity
    have hsY_ne : √slitY ≠ 0 := (Real.sqrt_pos.mpr hYpos).ne'
    have hcp : (slitY : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) = (((√slitY)⁻¹ : ℝ) : ℂ) := by
      have hm : ((1 / 2 : ℝ) : ℂ) - 1 = ((- (1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hm, ← Complex.ofReal_cpow hYpos.le, Real.rpow_neg hYpos.le, ← Real.sqrt_eq_rpow,
        Complex.ofReal_inv]
    rw [hcp]
    have hs_inv : (√slitY)⁻¹ * slitY = √slitY := by
      field_simp [hsY_ne]; rw [Real.sq_sqrt hYpos.le]
    push_cast
    have h1 : ((√slitY)⁻¹ : ℂ) * (slitY : ℂ) = (√slitY : ℂ) := by exact_mod_cast hs_inv
    calc (1 / 2 : ℂ) * ((√slitY)⁻¹ : ℂ) * -((slitY : ℂ) * (slitB : ℂ)) /
            (2 * ((betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ))
        = -(1 / 2 * (((√slitY)⁻¹ : ℂ) * (slitY : ℂ)) * (slitB : ℂ) /
            (2 * ((betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ))) := by ring
      _ = -(1 / 2 * (√slitY : ℂ) * (slitB : ℂ) /
            (2 * ((betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ))) := by rw [h1]
      _ = -((√slitY : ℂ) / (2 * ((betaTip ^ (3 / 2 : ℝ) : ℝ) : ℂ)) * ((slitB : ℂ) / 2)) := by ring
  have hpsiOut0 : psiOut 0 = (((jMinWA w hw hA / cStar) / betaTip : ℝ) : ℂ) := by
    dsimp [psiOut]
    rw [hg0_0, hargW0, tp.hTout_0, ← Complex.ofReal_mul]
    unfold jMinWA
    rw [psi0_const_eq_alphaTip_div_cStar_betaTip]
  have hd_psiOut0 : deriv psiOut 0 = (gamma0WA w hw hA : ℂ) := by
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) ρ_ψ := mem_ball_self hρψ_pos
    have hdg0 : HasDerivAt g0 (deriv g0 0) 0 :=
      (hg0_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hd_arg : HasDerivAt argW (-(slitY : ℂ)) 0 := by
      have h0Y : (0 : ℂ) ∈ ball (0 : ℂ) psiBase.rY := mem_ball_self psiBase.hrY_pos
      have hdY := ((psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds h0Y)).hasDerivAt).comp_of_eq
        (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
      have h := (hasDerivAt_neg (0 : ℂ)).mul hdY
      simpa only [argW, Function.comp_def, Pi.mul_def, neg_zero, psiBase.hY0_0, one_mul, neg_one_mul,
        zero_mul, add_zero] using h
    have hdT : HasDerivAt tp.Tout ((-g3OutWA w hw hA : ℝ) : ℂ) (argW 0) := by
      rw [hargW0, ← tp.hdTout_0]
      exact (tp.hTout_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self tp.hrTout_pos))).hasDerivAt
    have hdp : HasDerivAt psiOut
        (deriv g0 0 * tp.Tout (argW 0) + g0 0 * ((-g3OutWA w hw hA : ℝ) : ℂ) * -(slitY : ℂ)) 0 := by
      simpa only [Function.comp_def, Pi.mul_def, mul_assoc] using hdg0.mul (hdT.comp 0 hd_arg)
    rw [hdp.deriv, hdg0_0, hg0_0, hargW0, tp.hTout_0]
    rw [show ((-(√slitY / (2 * betaTip ^ (3 / 2 : ℝ)) * (slitB / 2)) : ℝ) : ℂ) *
            (g1OutWA w hw hA : ℂ) +
          ((√slitY / (2 * betaTip ^ (3 / 2 : ℝ)) : ℝ) : ℂ) * ((-g3OutWA w hw hA : ℝ) : ℂ) *
            -(slitY : ℂ) =
        ((√slitY / (2 * betaTip ^ (3 / 2 : ℝ)) *
          (slitY * g3OutWA w hw hA - slitB / 2 * g1OutWA w hw hA) : ℝ) : ℂ) by
      push_cast; ring]
    rw [psi0_deriv_eq_gamma0Of]
    rfl
  refine ⟨ρ_ψ, r_ψ, M_ψ, CM, psiBase.sY, hrψ_pos, hrψ_lt, hMψ_nn, hCM_nn,
    psiBase.hsY_pos, psiBase.hsY_le,
    fun ε hε0 hε1 => ?_, fun ε hε0 hε1 x hx_gt htau_lt => ?_⟩
  · have hTM := Classical.choose_spec (virasoro_TM_exists ε hε0 hε1)
    set TM := Classical.choose (virasoro_TM_exists ε hε0 hε1)
    obtain ⟨hTM_diff, hTM_conj, hTM_bd, hdTM_bd, _⟩ := hTM
    have h_eq : ∀ a : ℂ, gwPsiEps w hw hA ε a = psiOut a + g0 a * TM (argW a) := fun a => by
      dsimp [gwPsiEps, virasoroTM, psiOut, g0, argW, tp]
      simp only [hε0, hε1, and_self, ↓reduceIte, ↓reduceDIte]
      ring
    have hTM_comp_diff : DifferentiableOn ℂ (fun a => g0 a * TM (argW a)) (ball 0 ρ_ψ) := fun a ha => by
      have ha_rA : a ∈ ball (0 : ℂ) rA :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ha
      have haw : argW a ∈ ball (0 : ℂ) (1 / 4) := by
        have h1 : ‖argW a‖ < wRad := hrA_ball ha_rA
        exact mem_ball_zero_iff.mpr (h1.trans_le ((min_le_right _ _).trans (by norm_num)))
      have hdTM := (hTM_diff.differentiableAt (isOpen_ball.mem_nhds haw)).comp a
        (hargW_diff.differentiableAt (isOpen_ball.mem_nhds ha))
      exact ((hg0_diff.differentiableAt (isOpen_ball.mem_nhds ha)).mul hdTM).differentiableWithinAt
    have hψ_diff : DifferentiableOn ℂ (gwPsiEps w hw hA ε) (ball 0 ρ_ψ) := fun a ha => by
      have h1 : gwPsiEps w hw hA ε = fun z => psiOut z + g0 z * TM (argW z) := funext h_eq
      rw [h1]
      exact ((hpsiOut_diff.differentiableAt (isOpen_ball.mem_nhds ha)).add
        (hTM_comp_diff.differentiableAt (isOpen_ball.mem_nhds ha))).differentiableWithinAt
    have hψ_conj : ∀ a ∈ ball (0 : ℂ) ρ_ψ,
        gwPsiEps w hw hA ε (starRingEnd ℂ a) = starRingEnd ℂ (gwPsiEps w hw hA ε a) := fun a ha => by
      have haY : -a ∈ ball (0 : ℂ) psiBase.rY := by
        rw [mem_ball_zero_iff, norm_neg]
        exact (mem_ball_zero_iff.mp ha).trans_le
          ((min_le_left _ _).trans (min_le_left _ _) |>.trans (half_le_self psiBase.hrY_pos.le))
      have ha_rA : a ∈ ball (0 : ℂ) rA :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ha
      have haw_rad : ‖argW a‖ < wRad := hrA_ball ha_rA
      have hY_conj : psiBase.Y0 (-starRingEnd ℂ a) = starRingEnd ℂ (psiBase.Y0 (-a)) := by
        rw [show -starRingEnd ℂ a = starRingEnd ℂ (-a) by simp]
        exact psiBase.hY0_conj _ haY
      have hg0_conj : g0 (starRingEnd ℂ a) = starRingEnd ℂ (g0 a) := by
        dsimp [g0]
        rw [hY_conj, Complex.conj_cpow (psiBase.Y0 (-a)) ((1 / 2 : ℝ) : ℂ)
          (Complex.slitPlane_arg_ne_pi (psiBase.hY0_pos _ haY).2)]
        have h12 : starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [h12]
        simp only [map_div₀, Complex.conj_ofReal]
      have hargW_conj : argW (starRingEnd ℂ a) = starRingEnd ℂ (argW a) := by
        dsimp [argW]; rw [hY_conj]; simp only [map_mul, map_neg]
      have hTout_conj : tp.Tout (argW (starRingEnd ℂ a)) = starRingEnd ℂ (tp.Tout (argW a)) := by
        rw [hargW_conj]
        exact tp.hTout_conj _ (mem_ball_zero_iff.mpr
          (haw_rad.trans_le ((min_le_left _ _).trans (div_le_self tp.hrTout_pos.le (by norm_num)))))
      have hTM_c : TM (argW (starRingEnd ℂ a)) = starRingEnd ℂ (TM (argW a)) := by
        rw [hargW_conj]
        exact hTM_conj _ (mem_ball_zero_iff.mpr
          (haw_rad.trans_le ((min_le_right _ _).trans (by norm_num))))
      rw [h_eq, h_eq]
      dsimp [psiOut]
      rw [hg0_conj, hTout_conj, hTM_c]
      simp only [map_add, map_mul]
    have hM_part : ∀ a ∈ closedBall (0 : ℂ) r_ψ,
        ‖g0 a * TM (argW a)‖ ≤ CM * ε ∧ ‖deriv (fun z => g0 z * TM (argW z)) a‖ ≤ CM * ε := fun a ha => by
      have ha_ball : a ∈ ball (0 : ℂ) ρ_ψ := closedBall_subset_ball hrψ_lt ha
      have ha_rA : a ∈ ball (0 : ℂ) rA :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ha_ball
      have haw_rad : ‖argW a‖ < wRad := hrA_ball ha_rA
      have haw16 : argW a ∈ closedBall (0 : ℂ) (1 / 16) :=
        mem_closedBall_zero_iff.mpr (haw_rad.le.trans ((min_le_right _ _).trans (by norm_num)))
      have haw32 : argW a ∈ closedBall (0 : ℂ) (1 / 32) :=
        mem_closedBall_zero_iff.mpr (haw_rad.le.trans (min_le_right _ _))
      have haw14 : argW a ∈ ball (0 : ℂ) (1 / 4) :=
        mem_ball_zero_iff.mpr (haw_rad.trans_le ((min_le_right _ _).trans (by norm_num)))
      have hb1 : ‖g0 a * TM (argW a)‖ ≤ CM * ε := by
        rw [norm_mul]
        calc ‖g0 a‖ * ‖TM (argW a)‖ ≤ Mg0 * (32 / 3 * ε) :=
              mul_le_mul (hMg0_bd a ha) (hTM_bd _ haw16) (norm_nonneg _) hMg0
          _ = (Mg0 * (32 / 3)) * ε := by ring
          _ ≤ CM * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε0
      have hb2 : ‖deriv (fun z => g0 z * TM (argW z)) a‖ ≤ CM * ε := by
        have hdg : HasDerivAt g0 (deriv g0 a) a :=
          (hg0_diff.differentiableAt (isOpen_ball.mem_nhds ha_ball)).hasDerivAt
        have hda : HasDerivAt argW (deriv argW a) a :=
          (hargW_diff.differentiableAt (isOpen_ball.mem_nhds ha_ball)).hasDerivAt
        have hdTM := ((hTM_diff.differentiableAt (isOpen_ball.mem_nhds haw14)).hasDerivAt).comp a hda
        have hprod : HasDerivAt (fun z => g0 z * TM (argW z))
            (deriv g0 a * TM (argW a) + g0 a * (deriv TM (argW a) * deriv argW a)) a :=
          hdg.mul hdTM
        rw [hprod.deriv]
        calc ‖deriv g0 a * TM (argW a) + g0 a * (deriv TM (argW a) * deriv argW a)‖
            ≤ ‖deriv g0 a‖ * ‖TM (argW a)‖ + ‖g0 a‖ * (‖deriv TM (argW a)‖ * ‖deriv argW a‖) := by
              exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (by rw [norm_mul, norm_mul]))
          _ ≤ Mg0' * (32 / 3 * ε) + Mg0 * ((1024 / 3 * ε) * Marg') := by
              gcongr
              · exact hMg0'_bd a ha
              · exact hTM_bd _ haw16
              · exact hMg0_bd a ha
              · exact hdTM_bd _ haw32
              · exact hMarg'_bd a ha
          _ = (Mg0' * (32 / 3) + Mg0 * (Marg' * (1024 / 3))) * ε := by ring
          _ ≤ CM * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε0
      exact ⟨hb1, hb2⟩
    have hψ_bd : ∀ a ∈ closedBall (0 : ℂ) r_ψ,
        ‖gwPsiEps w hw hA ε a‖ ≤ M_ψ ∧ ‖deriv (gwPsiEps w hw hA ε) a‖ ≤ M_ψ := fun a ha => by
      obtain ⟨h1, h2⟩ := hM_part a ha
      have ha_ball : a ∈ ball (0 : ℂ) ρ_ψ := closedBall_subset_ball hrψ_lt ha
      have hcM14 : CM * ε ≤ CM * (1 / 4) := mul_le_mul_of_nonneg_left hε1 hCM_nn
      refine ⟨?_, ?_⟩
      · rw [h_eq]
        calc ‖psiOut a + g0 a * TM (argW a)‖ ≤ ‖psiOut a‖ + ‖g0 a * TM (argW a)‖ := norm_add_le _ _
          _ ≤ MpOut + CM * ε := add_le_add (hMpOut_bd a ha) h1
          _ ≤ max MpOut MpOut' + CM * (1 / 4) := add_le_add (le_max_left _ _) hcM14
      · have hdp1 : HasDerivAt psiOut (deriv psiOut a) a :=
          (hpsiOut_diff.differentiableAt (isOpen_ball.mem_nhds ha_ball)).hasDerivAt
        have hdp2 : HasDerivAt (fun z => g0 z * TM (argW z))
            (deriv (fun z => g0 z * TM (argW z)) a) a :=
          (hTM_comp_diff.differentiableAt (isOpen_ball.mem_nhds ha_ball)).hasDerivAt
        have hder_eq : deriv (gwPsiEps w hw hA ε) a =
            deriv psiOut a + deriv (fun z => g0 z * TM (argW z)) a := by
          have : gwPsiEps w hw hA ε = fun z => psiOut z + g0 z * TM (argW z) := funext h_eq
          rw [this]
          exact (hdp1.add hdp2).deriv
        rw [hder_eq]
        calc ‖deriv psiOut a + deriv (fun z => g0 z * TM (argW z)) a‖
            ≤ ‖deriv psiOut a‖ + ‖deriv (fun z => g0 z * TM (argW z)) a‖ := norm_add_le _ _
          _ ≤ MpOut' + CM * ε := add_le_add (hMpOut'_bd a ha) h2
          _ ≤ max MpOut MpOut' + CM * (1 / 4) := add_le_add (le_max_right _ _) hcM14
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r_ψ := mem_closedBall_self hrψ_pos.le
    have h0_val : |(gwPsiEps w hw hA ε 0).re - (jMinWA w hw hA / cStar) / betaTip| ≤ CM * ε := by
      have hre : (gwPsiEps w hw hA ε 0).re - (jMinWA w hw hA / cStar) / betaTip =
          (g0 0 * TM (argW 0)).re := by
        rw [h_eq, Complex.add_re, hpsiOut0, Complex.ofReal_re]; ring
      rw [hre]
      exact (Complex.abs_re_le_norm _).trans (hM_part 0 h0_mem).1
    have h0_der : |(deriv (gwPsiEps w hw hA ε) 0).re - gamma0WA w hw hA| ≤ CM * ε := by
      have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) ρ_ψ := mem_ball_self hρψ_pos
      have hdp1 : HasDerivAt psiOut (deriv psiOut 0) 0 :=
        (hpsiOut_diff.differentiableAt (isOpen_ball.mem_nhds h0_ball)).hasDerivAt
      have hdp2 : HasDerivAt (fun z => g0 z * TM (argW z))
          (deriv (fun z => g0 z * TM (argW z)) 0) 0 :=
        (hTM_comp_diff.differentiableAt (isOpen_ball.mem_nhds h0_ball)).hasDerivAt
      have hder_eq : deriv (gwPsiEps w hw hA ε) 0 =
          deriv psiOut 0 + deriv (fun z => g0 z * TM (argW z)) 0 := by
        have : gwPsiEps w hw hA ε = fun z => psiOut z + g0 z * TM (argW z) := funext h_eq
        rw [this]
        exact (hdp1.add hdp2).deriv
      have hre : (deriv (gwPsiEps w hw hA ε) 0).re - gamma0WA w hw hA =
          (deriv (fun z => g0 z * TM (argW z)) 0).re := by
        rw [hder_eq, Complex.add_re, hd_psiOut0, Complex.ofReal_re]; ring
      rw [hre]
      exact (Complex.abs_re_le_norm _).trans (hM_part 0 h0_mem).2
    exact ⟨hψ_diff, hψ_conj, hψ_bd, h0_val, h0_der⟩
  · set τ : ℝ := tauPhase x
    have hτ_pos : 0 < τ := by
      dsimp [τ]; unfold tauPhase
      have hcum : 0 < cumulN x := by
        have h1 := cumulN_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx_gt.le) hx_gt
        rwa [cumulN_xiStar] at h1
      exact Real.rpow_pos_of_pos (div_pos hcum kTip_pos) _
    have hτ_rY : τ < psiBase.rY := by
      have h1 : ρ_ψ ≤ psiBase.rY / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [htau_lt, hrψ_lt, h1, psiBase.hrY_pos]
    obtain ⟨hr_pos, hr_sY, _, htau_r, _, hτY⟩ := psiBase.hY0_band τ hτ_pos hτ_rY
    set r : ℝ := (psiBase.rC (τ : ℂ)).re
    have hx_eq : x = xiStar + r := by
      have hx_mem : x ∈ Ici xiStar := Set.mem_Ici.mpr hx_gt.le
      have hr_mem : xiStar + r ∈ Ici xiStar := Set.mem_Ici.mpr (by linarith only [hr_pos])
      exact tauPhase_strictMonoOn.injOn hx_mem hr_mem htau_r.symm
    have hx_lt_sY : x < xiStar + psiBase.sY := by linarith only [hx_eq, hr_sY]
    have hτ_ball : (τ : ℂ) ∈ ball (0 : ℂ) psiBase.rY := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ_pos]; exact hτ_rY
    have hY0_im : (psiBase.Y0 (τ : ℂ)).im = 0 := by
      have h := psiBase.hY0_conj (τ : ℂ) hτ_ball
      simp only [Complex.conj_ofReal] at h
      have := congrArg Complex.im h
      simp only [Complex.conj_im] at this
      linarith only [this]
    have hY0_re_pos : 0 < (psiBase.Y0 (τ : ℂ)).re := (psiBase.hY0_pos (τ : ℂ) hτ_ball).1
    have hY0_bd : ‖psiBase.Y0 (τ : ℂ)‖ ≤ MY0 := by
      have hτ_half : (τ : ℂ) ∈ closedBall (0 : ℂ) rHalf := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ_pos]
        exact (htau_lt.trans hrψ_lt).le.trans (min_le_left _ _)
      exact (le_csSup hY0_bdd ⟨_, hτ_half, rfl⟩).trans (le_max_left _ _)
    set y : ℝ := lowerYVal x
    have hy_sq : y ^ 2 = τ * (psiBase.Y0 (τ : ℂ)).re := by
      change lowerYVal x ^ 2 = _
      rw [hx_eq, hτY]
    have hy_pos : 0 < y := by
      have hC_gt : √2 < Real.cosh (π * x) := by
        rw [← cosh_pi_xiStar]
        exact Real.cosh_lt_cosh.mpr (by
          rw [abs_of_pos (mul_pos Real.pi_pos xiStar_pos),
            abs_of_pos (mul_pos Real.pi_pos (by linarith only [xiStar_pos, hx_gt]))]
          exact mul_lt_mul_of_pos_left (by linarith only [hx_gt]) Real.pi_pos)
      exact Real.sqrt_pos.mpr (div_pos (by linarith only [hC_gt]) (by positivity))
    have hy_sq_lt : y ^ 2 < tp.yTout ^ 2 := by
      rw [hy_sq]
      have hre_le : (psiBase.Y0 (τ : ℂ)).re ≤ MY0 := (Complex.re_le_norm _).trans hY0_bd
      have hτ_lt' : τ < tp.yTout ^ 2 / (2 * MY0) :=
        htau_lt.trans (hrψ_lt.trans_le (min_le_right _ _))
      calc τ * (psiBase.Y0 (τ : ℂ)).re ≤ τ * MY0 := mul_le_mul_of_nonneg_left hre_le hτ_pos.le
        _ < (tp.yTout ^ 2 / (2 * MY0)) * MY0 := mul_lt_mul_of_pos_right hτ_lt' hMY0_pos
        _ = tp.yTout ^ 2 / 2 := by field_simp [hMY0_pos.ne']
        _ < tp.yTout ^ 2 := half_lt_self (sq_pos_of_pos tp.hyTout_pos)
    have hy_lt_yTout : y < tp.yTout := by
      have := Real.sqrt_lt_sqrt (sq_nonneg y) hy_sq_lt
      rwa [Real.sqrt_sq hy_pos.le, Real.sqrt_sq tp.hyTout_pos.le] at this
    have hy_1 : y < 1 := hy_lt_yTout.trans_le tp.hyTout_half |>.trans (by norm_num)
    have hy_half : y < 1 / 2 := lt_of_lt_of_le hy_lt_yTout tp.hyTout_half
    have hTM := Classical.choose_spec (virasoro_TM_exists ε hε0 hε1)
    set TM := Classical.choose (virasoro_TM_exists ε hε0 hε1)
    obtain ⟨_, _, _, _, hTM_arg⟩ := hTM
    have hTM_y := hTM_arg y hy_pos hy_half
    have hTout_y := tp.hTout_real y hy_pos hy_lt_yTout
    have h_argW_eq : -(((-τ : ℝ) : ℂ)) * psiBase.Y0 (-((-τ : ℝ) : ℂ)) = ((y ^ 2 : ℝ) : ℂ) := by
      have hY0_c : psiBase.Y0 (τ : ℂ) = (((psiBase.Y0 (τ : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hY0_im
      rw [show -((-τ : ℝ) : ℂ) = (τ : ℂ) by push_cast; ring, hY0_c, ← Complex.ofReal_mul, ← hy_sq]
    have h_g0_eq : g0 ((-τ : ℝ) : ℂ) =
        ((√(psiBase.Y0 (τ : ℂ)).re / (2 * betaTip ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
      dsimp [g0]
      have hY0_c : psiBase.Y0 (τ : ℂ) = (((psiBase.Y0 (τ : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hY0_im
      rw [show -((-τ : ℝ) : ℂ) = (τ : ℂ) by push_cast; ring, hY0_c,
        ← Complex.ofReal_cpow hY0_re_pos.le, ← Real.sqrt_eq_rpow]
      push_cast; rfl
    have h_psi_re : (gwPsiEps w hw hA ε ((-τ : ℝ) : ℂ)).re =
        √(psiBase.Y0 (τ : ℂ)).re / (2 * betaTip ^ (3 / 2 : ℝ)) *
          ((tp.Tout ((y ^ 2 : ℝ) : ℂ)).re + (TM ((y ^ 2 : ℝ) : ℂ)).re) := by
      have h_eq : gwPsiEps w hw hA ε ((-τ : ℝ) : ℂ) =
          g0 ((-τ : ℝ) : ℂ) * (tp.Tout (argW ((-τ : ℝ) : ℂ)) + TM (argW ((-τ : ℝ) : ℂ))) := by
        dsimp [gwPsiEps, virasoroTM, g0, argW, tp]
        split_ifs with h <;> first | rfl | exact False.elim (h ⟨hε0, hε1⟩)
      rw [h_eq, h_g0_eq]
      dsimp [argW]
      rw [h_argW_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re]
    have hy_prod : √τ * √(psiBase.Y0 (τ : ℂ)).re = y := by
      rw [← Real.sqrt_mul hτ_pos.le, ← hy_sq, Real.sqrt_sq hy_pos.le]
    have h_lhs : 2 * betaTip ^ (3 / 2 : ℝ) * √τ * (gwPsiEps w hw hA ε ((-τ : ℝ) : ℂ)).re =
        Complex.arg (GoutWA w A (Complex.I * (y : ℂ))) +
          2 * Complex.arg ((1 + ε : ℂ) * (1 + (Complex.I * (y : ℂ)) ^ 2) /
            (1 + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)))) := by
      rw [h_psi_re]
      have hbt_ne : betaTip ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos betaTip_pos _).ne'
      calc 2 * betaTip ^ (3 / 2 : ℝ) * √τ *
            (√(psiBase.Y0 (τ : ℂ)).re / (2 * betaTip ^ (3 / 2 : ℝ)) *
              ((tp.Tout ((y ^ 2 : ℝ) : ℂ)).re + (TM ((y ^ 2 : ℝ) : ℂ)).re))
          = (√τ * √(psiBase.Y0 (τ : ℂ)).re) *
              ((tp.Tout ((y ^ 2 : ℝ) : ℂ)).re + (TM ((y ^ 2 : ℝ) : ℂ)).re) := by
            field_simp [hbt_ne]
        _ = y * (tp.Tout ((y ^ 2 : ℝ) : ℂ)).re + y * (TM ((y ^ 2 : ℝ) : ℂ)).re := by
            rw [hy_prod]; ring
        _ = _ := by rw [hTout_y, hTM_y]
    exact ⟨hx_lt_sY, ⟨hy_pos, hy_1⟩, h_lhs⟩

/-! ### 5. General-weight shifted Airy chart `gwC1`, `gwUhat`, `gwPhi` and `LowerChart` -/

/-- General-weight fold-chart shift family `ψ_c^{(w, A)} := ψ_{c^{-2}}^{(w, A)}`. -/
def gwPsiChart (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) (c : ℝ) (z : ℂ) : ℂ :=
  gwPsiEps w hw hA (c ^ (-2 : ℝ)) z

/-- Explicit real-axis inverse coordinate `û_c^{(w, A)}(ũ) = ũ + λ_c Re(ψ_c^{(w, A)}(μ_c ũ))`. -/
def gwUhat (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) (c u : ℝ) : ℝ :=
  fjUhat virasoroLam virasoroMu (gwPsiChart w hw hA) c u

/-- Packaged analytic shift parameters for general `(w, A)`. -/
structure GwChartParamsPack (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) where
  ρ_ψ : ℝ
  r_ψ : ℝ
  M_ψ : ℝ
  C_ψ : ℝ
  r_τ : ℝ
  hrψ_pos : 0 < r_ψ
  hrψ_lt : r_ψ < ρ_ψ
  hMψ_nn : 0 ≤ M_ψ
  hCψ_nn : 0 ≤ C_ψ
  hrτ_pos : 0 < r_τ
  hrτ_le : r_τ ≤ 1 / (10 * π)
  hψ_spec : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 4 →
    DifferentiableOn ℂ (gwPsiEps w hw hA ε) (ball 0 ρ_ψ) ∧
    (∀ a ∈ ball (0 : ℂ) ρ_ψ,
      gwPsiEps w hw hA ε (starRingEnd ℂ a) = starRingEnd ℂ (gwPsiEps w hw hA ε a)) ∧
    (∀ a ∈ closedBall (0 : ℂ) r_ψ,
      ‖gwPsiEps w hw hA ε a‖ ≤ M_ψ ∧ ‖deriv (gwPsiEps w hw hA ε) a‖ ≤ M_ψ) ∧
    |(gwPsiEps w hw hA ε 0).re - (jMinWA w hw hA / cStar) / betaTip| ≤ C_ψ * ε ∧
    |(deriv (gwPsiEps w hw hA ε) 0).re - gamma0WA w hw hA| ≤ C_ψ * ε
  hψ_phase : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 4 →
    ∀ x : ℝ, xiStar < x → tauPhase x < r_ψ →
      x < xiStar + r_τ ∧
      lowerYVal x ∈ Ioo (0 : ℝ) 1 ∧
      2 * betaTip ^ (3 / 2 : ℝ) * √(tauPhase x) *
          (gwPsiEps w hw hA ε ((-(tauPhase x) : ℝ) : ℂ)).re =
        Complex.arg (GoutWA w A (Complex.I * (lowerYVal x : ℂ))) +
          2 * Complex.arg ((1 + ε : ℂ) * (1 + (Complex.I * (lowerYVal x : ℂ)) ^ 2) /
            (1 + (Complex.I * (lowerYVal x : ℂ)) ^ 2 +
              (ε : ℂ) * (1 + Complex.I * (lowerYVal x : ℂ))))

lemma gwChartParams_nonempty (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    Nonempty (GwChartParamsPack w hw hA) := by
  obtain ⟨ρ_ψ, r_ψ, M_ψ, C_ψ, r_τ, hrψ_pos, hrψ_lt, hMψ_nn, hCψ_nn, hrτ_pos, hrτ_le,
    hψ_spec, hψ_phase⟩ := gwPsiEps_spec w hw hA
  exact ⟨⟨ρ_ψ, r_ψ, M_ψ, C_ψ, r_τ, hrψ_pos, hrψ_lt, hMψ_nn, hCψ_nn, hrτ_pos, hrτ_le,
    hψ_spec, hψ_phase⟩⟩

/-- Canonical parameter witness for `gwC1` and `gwPhi`. -/
def gwChartParams (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    GwChartParamsPack w hw hA :=
  Classical.choice (gwChartParams_nonempty w hw hA)

/-- Unconditional outer-band chart radius constant `c_1^{(w, A)} > 0`. -/
def gwC1 (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) : ℝ :=
  min (virasoroBVChoice / 10)
    (min (√((gwChartParams w hw hA).r_ψ * betaTip / 16)) (√(chartParams.δ_band / 10)))

lemma gwC1_pos (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    0 < gwC1 w hw hA := by
  have h1 : 0 < virasoroBVChoice / 10 := div_pos virasoroBVChoice_pos (by norm_num)
  have h2 : 0 < √((gwChartParams w hw hA).r_ψ * betaTip / 16) :=
    Real.sqrt_pos.mpr (by have := (gwChartParams w hw hA).hrψ_pos; have := betaTip_pos; positivity)
  have h3 : 0 < √(chartParams.δ_band / 10) :=
    Real.sqrt_pos.mpr (by have := chartParams.hδ_band_pos; positivity)
  exact lt_min h1 (lt_min h2 h3)

private lemma gwC1_small (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    10 * gwC1 w hw hA ≤ virasoroBVChoice := by
  have h1 : gwC1 w hw hA ≤ virasoroBVChoice / 10 := min_le_left _ _
  linarith only [h1]

private lemma gwC1_r0_cond (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    4 * (gwC1 w hw hA) ^ 2 * betaTip⁻¹ ≤ (gwChartParams w hw hA).r_ψ / 4 := by
  have h1 : gwC1 w hw hA ≤ √((gwChartParams w hw hA).r_ψ * betaTip / 16) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsq : (gwC1 w hw hA) ^ 2 ≤ (gwChartParams w hw hA).r_ψ * betaTip / 16 := by
    have hnn : 0 ≤ (gwChartParams w hw hA).r_ψ * betaTip / 16 := by
      have := (gwChartParams w hw hA).hrψ_pos; have := betaTip_pos; positivity
    calc (gwC1 w hw hA) ^ 2
        ≤ (√((gwChartParams w hw hA).r_ψ * betaTip / 16)) ^ 2 :=
          pow_le_pow_left₀ (gwC1_pos w hw hA).le h1 2
      _ = (gwChartParams w hw hA).r_ψ * betaTip / 16 := Real.sq_sqrt hnn
  have hβ := betaTip_pos
  calc 4 * (gwC1 w hw hA) ^ 2 * betaTip⁻¹
      ≤ 4 * ((gwChartParams w hw hA).r_ψ * betaTip / 16) * betaTip⁻¹ := by gcongr
    _ = (gwChartParams w hw hA).r_ψ / 4 := by field_simp [hβ.ne']; ring

private lemma gwC1_band_cond (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    5 * (gwC1 w hw hA) ^ 2 ≤ chartParams.δ_band / 2 := by
  have h1 : gwC1 w hw hA ≤ √(chartParams.δ_band / 10) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsq : (gwC1 w hw hA) ^ 2 ≤ chartParams.δ_band / 10 := by
    have hnn : 0 ≤ chartParams.δ_band / 10 := by have := chartParams.hδ_band_pos; positivity
    calc (gwC1 w hw hA) ^ 2
        ≤ (√(chartParams.δ_band / 10)) ^ 2 := pow_le_pow_left₀ (gwC1_pos w hw hA).le h1 2
      _ = chartParams.δ_band / 10 := Real.sq_sqrt hnn
  linarith only [hsq]

lemma gwChart_exists (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ phi : ℝ → ℂ → ℂ,
      LowerChart (jMinWA w hw hA) (gamma0WA w hw hA) (gwC1 w hw hA) phi (gwUhat w hw hA) := by
  have hβ := betaTip_pos
  let cp := gwChartParams w hw hA
  have hc2 : ∀ {c : ℝ}, 2 ≤ c → 0 ≤ c ^ (-2 : ℝ) ∧ c ^ (-2 : ℝ) ≤ 1 / 4 := by
    intro c hc
    have hc_pos : 0 < c := by linarith only [hc]
    have hnn : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc_pos.le _
    have hle : c ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hc_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      norm_num
      nlinarith only [hc]
    have h14 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    exact ⟨hnn, hle.trans_eq h14⟩
  refine fj_inverse_chart (mu := virasoroMu) (lam := virasoroLam) (ψ := gwPsiChart w hw hA)
    (c1 := gwC1 w hw hA) (ρ0 := cp.ρ_ψ) (r0 := cp.r_ψ) (M := cp.M_ψ)
    (c_ψ := 2) (Cμ := betaTip⁻¹) (Clam := betaTip) (β := (jMinWA w hw hA / cStar) / betaTip)
    (γ := gamma0WA w hw hA) (C_jet := cp.C_ψ) (c0_const := jMinWA w hw hA)
    (gwC1_pos w hw hA) (lt_trans cp.hrψ_pos cp.hrψ_lt) cp.hrψ_pos
    cp.hrψ_lt cp.hMψ_nn (inv_pos.mpr hβ) hβ cp.hCψ_nn
    (fun c hc => mul_pos (inv_pos.mpr hβ) (Real.rpow_pos_of_pos hc _))
    (fun c hc => mul_pos hβ (Real.rpow_pos_of_pos hc _))
    (fun c hc => by
      dsimp [virasoroLam, virasoroMu]
      calc betaTip * c ^ (-(1 / 3 : ℝ)) * (betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)))
          = (betaTip * betaTip⁻¹) * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by ring
        _ = 1 * c ^ (-1 : ℝ) := by
          rw [mul_inv_cancel₀ hβ.ne', ← Real.rpow_add hc]; congr 2; norm_num
        _ = c⁻¹ := by rw [one_mul, Real.rpow_neg_one])
    (fun c _ => le_rfl) (fun c _ => le_rfl) (gwC1_r0_cond w hw hA)
    (fun c hc => (cp.hψ_spec _ (hc2 hc).1 (hc2 hc).2).1)
    (fun c hc => (cp.hψ_spec _ (hc2 hc).1 (hc2 hc).2).2.1)
    (fun c hc => (cp.hψ_spec _ (hc2 hc).1 (hc2 hc).2).2.2.1)
    (fun c hc => by
      have h1 := (cp.hψ_spec _ (hc2 hc).1 (hc2 hc).2).2.2.2.1
      have hc1 : 1 ≤ c := by linarith only [hc]
      have hpow : c ^ (-2 : ℝ) ≤ c ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow cp.hCψ_nn))
    (fun c hc => by
      have h1 := (cp.hψ_spec _ (hc2 hc).1 (hc2 hc).2).2.2.2.2
      have hc1 : 1 ≤ c := by linarith only [hc]
      have hpow : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow cp.hCψ_nn))
    (fun c _ => by dsimp [virasoroLam]; field_simp [hβ.ne'])

/-- Canonical shifted Airy chart `φ_c^{(w, A)}` (`cts:cauchy-dual` (1)). -/
def gwPhi (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) : ℝ → ℂ → ℂ :=
  Classical.choose (gwChart_exists w hw hA)

/-- **`cts:cauchy-dual` (1) and `cts:phic-exp` at general `(w, A)`**: `gwPhi` and `gwUhat`
satisfy `LowerChart (jMinWA w hw hA) (gamma0WA w hw hA) (gwC1 w hw hA)` unconditionally. -/
theorem generalWeight_lowerChart_WA (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    LowerChart (jMinWA w hw hA) (gamma0WA w hw hA) (gwC1 w hw hA)
      (gwPhi w hw hA) (gwUhat w hw hA) :=
  Classical.choose_spec (gwChart_exists w hw hA)

/-- **Step A2 (`generalWeight_lowerChart`, `cts:cauchy-dual` (1), `ctu:jets`)**:
for every `prob : FixedWeightProblem` with `hw : 1 ≤ prob.w`, there exist `γ0`, `c1 > 0`, `phi`,
`uhat` satisfying `LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat`. -/
theorem generalWeight_lowerChart (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ (γ0 c1 : ℝ) (phi : ℝ → ℂ → ℂ) (uhat : ℝ → ℝ → ℝ),
      0 < c1 ∧ LowerChart (c0StarOf prob.w hw prob) γ0 c1 phi uhat :=
  ⟨gamma0WA prob.w hw (jetAmplitude_nullAmp prob),
   gwC1 prob.w hw (jetAmplitude_nullAmp prob),
   gwPhi prob.w hw (jetAmplitude_nullAmp prob),
   gwUhat prob.w hw (jetAmplitude_nullAmp prob),
   gwC1_pos prob.w hw (jetAmplitude_nullAmp prob),
   generalWeight_lowerChart_WA prob.w hw (jetAmplitude_nullAmp prob)⟩

/-- **Exact phase transfer on the outer band at general `(w, A)` (`cts:boas` / `cts:phic-exp`)**:
for `c ≥ 2` and `-5 (gwC1)^2 c^{2/3} ≤ u < 0`, setting `x = √(3 Δ_c(u)/c)` and `y = lowerYVal x`:
`2 √(-u) (gwUhat c u - u) = arg(GoutWA w A (iy)) + 2 arg(M̃_{c^{-2}}(iy))`. -/
theorem gwUhat_phase_match (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {c u : ℝ} (hc2 : 2 ≤ c)
    (hu1 : -(5 * (gwC1 w hw hA) ^ 2 * c ^ (2 / 3 : ℝ)) ≤ u) (hu2 : u < 0) :
    let x := √(3 * virasoroDeltaChart c u / c)
    xiStar < x ∧ lowerYVal x ∈ Ioo (0 : ℝ) 1 ∧
    2 * √(-u) * (gwUhat w hw hA c u - u) =
      Complex.arg (GoutWA w A (Complex.I * (lowerYVal x : ℂ))) +
        2 * Complex.arg ((1 + ((c ^ (-2 : ℝ) : ℝ) : ℂ)) * (1 + (Complex.I * (lowerYVal x : ℂ)) ^ 2) /
          (1 + (Complex.I * (lowerYVal x : ℂ)) ^ 2 +
            ((c ^ (-2 : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (lowerYVal x : ℂ)))) := by
  intro x
  have hc0 : 0 < c := by linarith only [hc2]
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 (2 / 3)
  have hu_band : -(chartParams.δ_band * c ^ (2 / 3 : ℝ)) ≤ u := by
    have h1 : 5 * (gwC1 w hw hA) ^ 2 ≤ chartParams.δ_band :=
      (gwC1_band_cond w hw hA).trans (half_le_self chartParams.hδ_band_pos.le)
    nlinarith only [hu1, h1, hc23]
  have htau : tauPhase x = -u / (betaTip * c ^ (2 / 3 : ℝ)) := chartParams.hband hc0 hu_band hu2
  have hτ_lt : tauPhase x < (gwChartParams w hw hA).r_ψ := by
    rw [htau]
    have hβ := betaTip_pos
    have hneg_u : -u ≤ 5 * (gwC1 w hw hA) ^ 2 * c ^ (2 / 3 : ℝ) := by linarith only [hu1]
    have hdiv : -u / (betaTip * c ^ (2 / 3 : ℝ)) ≤ 5 * (gwC1 w hw hA) ^ 2 * betaTip⁻¹ := by
      rw [div_le_iff₀ (mul_pos hβ hc23)]
      calc -u ≤ 5 * (gwC1 w hw hA) ^ 2 * c ^ (2 / 3 : ℝ) := hneg_u
        _ = 5 * (gwC1 w hw hA) ^ 2 * betaTip⁻¹ * (betaTip * c ^ (2 / 3 : ℝ)) := by
          field_simp [hβ.ne']
    have hr : 5 * (gwC1 w hw hA) ^ 2 * betaTip⁻¹ < (gwChartParams w hw hA).r_ψ := by
      have h4 := gwC1_r0_cond w hw hA
      have hrψ := (gwChartParams w hw hA).hrψ_pos
      linarith only [h4, hrψ]
    exact hdiv.trans_lt hr
  have hx_gt : xiStar < x := by
    have hA2 : virasoroAC c ^ 2 = 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ) := virasoroAC_sq c hc0.le
    have h5bv : 5 * (gwC1 w hw hA) ^ 2 ≤ 2 * virasoroBV ^ 2 := by
      have hbv := (gwC1_small w hw hA).trans virasoroBVChoice_le
      have hsq : (10 * gwC1 w hw hA) ^ 2 ≤ virasoroBV ^ 2 :=
        pow_le_pow_left₀ (by linarith only [gwC1_pos w hw hA]) hbv 2
      nlinarith only [hsq, virasoroBV_pos]
    have hu_mem : u ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
      ⟨by rw [hA2]; nlinarith only [hu1, h5bv, hc23],
       by linarith only [hu2, sq_nonneg (virasoroAC c)]⟩
    have h0_mem : (0 : ℝ) ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
      ⟨by linarith [sq_nonneg (virasoroAC c)], by positivity⟩
    have hΔ_gt : virasoroDeltaChart c 0 < virasoroDeltaChart c u :=
      (virasoroDeltaChart_strictAnti hc0) hu_mem h0_mem hu2
    rw [virasoroDeltaChart_zero] at hΔ_gt
    dsimp only [x]
    rw [Real.lt_sqrt xiStar_pos.le, lt_div_iff₀ hc0]
    have hxiBar : xiBar = xiStar ^ 2 / 3 := rfl
    rw [hxiBar] at hΔ_gt
    linarith only [hΔ_gt]
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith only [hc2])
      _ = 1 / 4 := by norm_num
  obtain ⟨_, hy, h_eq⟩ := (gwChartParams w hw hA).hψ_phase (c ^ (-2 : ℝ)) hε0 hε1 x hx_gt hτ_lt
  refine ⟨hx_gt, hy, ?_⟩
  have hβ := betaTip_pos
  have hneg_u : -u = betaTip * c ^ (2 / 3 : ℝ) * tauPhase x := by
    rw [htau]; field_simp [hβ.ne', hc23.ne']
  have hmu_u : virasoroMu c * u = -(tauPhase x) := by
    dsimp [virasoroMu]
    rw [htau, Real.rpow_neg hc0.le]
    field_simp [hβ.ne', hc23.ne']
  have hdiff : gwUhat w hw hA c u - u =
      virasoroLam c * (gwPsiEps w hw hA (c ^ (-2 : ℝ)) ((-(tauPhase x) : ℝ) : ℂ)).re := by
    dsimp [gwUhat, fjUhat, gwPsiChart]
    rw [hmu_u]; ring
  have hsqrt_prod : √(-u) * virasoroLam c = betaTip ^ (3 / 2 : ℝ) * √(tauPhase x) := by
    rw [hneg_u, Real.sqrt_mul (mul_pos hβ hc23).le, Real.sqrt_mul hβ.le]
    dsimp [virasoroLam]
    have hc_prod : √(c ^ (2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]
      norm_num
    have hβ_prod : √betaTip * betaTip = betaTip ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one betaTip]
      rw [← Real.rpow_add hβ]
      norm_num
    calc (√betaTip * √(c ^ (2 / 3 : ℝ)) * √(tauPhase x)) * (betaTip * c ^ (-(1 / 3 : ℝ)))
        = (√betaTip * betaTip) * (√(c ^ (2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) * √(tauPhase x) := by ring
      _ = betaTip ^ (3 / 2 : ℝ) * 1 * √(tauPhase x) := by rw [hβ_prod, hc_prod]
      _ = betaTip ^ (3 / 2 : ℝ) * √(tauPhase x) := by ring
  calc 2 * √(-u) * (gwUhat w hw hA c u - u)
      = 2 * (√(-u) * virasoroLam c) *
          (gwPsiEps w hw hA (c ^ (-2 : ℝ)) ((-(tauPhase x) : ℝ) : ℂ)).re := by
        rw [hdiff]; ring
    _ = 2 * betaTip ^ (3 / 2 : ℝ) * √(tauPhase x) *
          (gwPsiEps w hw hA (c ^ (-2 : ℝ)) ((-(tauPhase x) : ℝ) : ℂ)).re := by
        rw [hsqrt_prod]; ring
    _ = _ := h_eq

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.goutWA_log_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.goutWA_log_taylor

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_lowerChart_WA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_lowerChart_WA

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_lowerChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_lowerChart

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gwUhat_phase_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gwUhat_phase_match
