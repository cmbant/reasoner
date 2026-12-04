module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualId
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeSigned
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedWindowExtra

/-!
# Helper Lemmas for Two-Circle Dual Pairing (`LowerCombinedDualR2Base`)

Provides general fixed-weight building blocks for the two-circle dual pairing (`cts:dual-id`,
`ctu:weight`, `ctu:five` lower half) over `(prob : FixedWeightProblem)` and `RoscDiscData prob`,
and re-derives every Virasoro declaration with its exact original name and statement:

* `lowerChart_mono_c1`: narrowing `c1` to `c₂ ∈ (0, c1]` preserves `LowerChart`;
* `virasoro_cauchy_airyUpE_bound`, `fixedWeight_X0_le_eta`, `virasoro_X0_le_eta`: upper half-disc
  Cauchy bound against `airyUpE`;
* `fixedWeight_kedgeEps_unif_bound`, `virasoro_kedgeEps_unif_bound`: `O(√c' log(2/ε))` uniform
  bound on `gwKedgeEps` / `gwKedge1Eps` (and `virasoroKedgeEps` / `virasoroKedge1Eps`) on `[ξ_*/2, ∞)`;
* `gwV1C`, `gwB1C`, `gwB2C`, `lowerPhiInv`, `fixedWeight_v1Weights_xp` (and Virasoro specializations
  `virasoroV1C`, `virasoroB1C`, `virasoroB2C`, `virasoro_v1Weights_xp`): holomorphic
  `ω^{(w,Q)}(z) = V₁^{(w,Q)}(z) / Q(e^{-4π z})` and `-(3(4p² - 1)) / (16π z)` weights near `ξ_*`;
* `fixedWeight_phi1_lipschitz`, `virasoro_phi1_lipschitz`: Lipschitz continuity of `ω^{(w,Q)}(x)`
  on `[ξ_*, 2 ξ_*]`;
* `virasoro_outer_delta_lb`: `δ_τ ≤ τ(x) → ξ_* + δ_hi ≤ x` via `cumulN` continuity and monotonicity;
* `fixedWeight_window_dm_to_F`, `virasoro_window_dm_to_F`: change of variables `t = Δ_c(φ_c(x))`
  between `[Δ_c(φ_c(R)), Δ_c(φ_c(-R))]` and `[-R, R]`;
* `fixedWeight_omitted_lobe_mass`, `virasoro_omitted_lobe_mass`: exponential bound on
  `M⁻¹ ∫ |g| V` over `Ioc (c(ξ_*/2)²/3) (Δ_c(φ_c(R₂)))`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

private noncomputable def lowerPhiRe (phi : ℝ → ℂ → ℂ) (c x : ℝ) : ℝ := (phi c (x : ℂ)).re

private lemma one_sub_exp_sq_ge_quarter {x' : ℝ} (hx' : xiStar / 2 ≤ x') :
    1 / 4 ≤ (1 - Real.exp (-4 * π * x')) ^ 2 := by
  have hx'1 : (1 : ℝ) / 10 ≤ x' := by linarith [Bessel.one_fifth_le_xiStar]
  have h4x : 1 ≤ 4 * π * x' := by nlinarith [Real.pi_gt_three]
  have hexp_le : Real.exp (-4 * π * x') ≤ 1 / 2 := by
    rw [show -4 * π * x' = -(4 * π * x') by ring, Real.exp_neg]
    calc (Real.exp (4 * π * x'))⁻¹ ≤ (1 + 4 * π * x')⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * π * x')])
      _ ≤ 2⁻¹ := inv_anti₀ zero_lt_two (by linarith)
      _ = 1 / 2 := by norm_num
  nlinarith

/-! ### 1. Monotonicity of `LowerChart` in `c1` -/

/-- Narrowing `c1` to `c₂ ∈ (0, c1]` preserves `LowerChart`. -/
lemma lowerChart_mono_c1 {c0 γ0 c1 c2 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hc2_pos : 0 < c2) (hc2_le : c2 ≤ c1)
    (hchart : LowerChart c0 γ0 c1 phi uhat) :
    LowerChart c0 γ0 c2 phi uhat := by
  obtain ⟨cc, C, hC, hspec⟩ := hchart
  refine ⟨max cc 0, C, hC, fun c hc => ?_⟩
  have hc_cc : cc ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 ≤ c := (le_max_right _ _).trans hc
  have hc23_nn : 0 ≤ c ^ (2 / 3 : ℝ) := Real.rpow_nonneg hc0 _
  have hrm_le : lowerRmax c2 c ≤ lowerRmax c1 c := by
    unfold lowerRmax
    have hsq : c2 ^ 2 ≤ c1 ^ 2 := pow_le_pow_left₀ hc2_pos.le hc2_le 2
    nlinarith only [hsq, hc23_nn]
  obtain ⟨⟨ρ, hρ, hdiff⟩, him, hbd, huhat, ha1⟩ := hspec c hc_cc
  exact ⟨⟨ρ, hrm_le.trans_lt hρ, hdiff⟩,
    fun x hx => him x (hx.trans hrm_le),
    fun u hu => hbd u (hu.trans hrm_le),
    fun x hx => huhat x (hx.trans hrm_le),
    ha1⟩

/-! ### 2. Upper half-disc Cauchy bound against `airyUpE` -/

/-- Half-disc Cauchy bound against `airyUpE`:
for any real-symmetric holomorphic `F` on `ball 0 ρ` (`0 < R < ρ`),
`|∫_{-R}^R (Re F(x)) (Im airyUpE(x)) dx| ≤ ∫_0^π R ‖F(R e^{iθ})‖ / e(R e^{iθ}) dθ`. -/
lemma virasoro_cauchy_airyUpE_bound {F : ℂ → ℂ} {ρ R : ℝ}
    (hR0 : 0 < R) (hRρ : R < ρ)
    (hF_diff : DifferentiableOn ℂ F (ball 0 ρ))
    (hF_real : ∀ x : ℝ, |x| ≤ R → (F (x : ℂ)).im = 0) :
    |∫ x in (-R)..R, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im| ≤
      ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
  have hK_bd : ∀ θ ∈ Icc (0 : ℝ) π,
      ‖airyUpE (circleMap 0 R θ)‖ ≤ 1 * ‖airyUpE (circleMap 0 R θ)‖ := fun _ _ => by simp
  have hmain := halfDisc_im_bound (F := F) (K := airyUpE) hR0 hRρ zero_le_one
    hF_diff hF_real (continuousOn_airyUpE.mono fun _ hu => hu.2)
    (fun _ hu => (differentiableAt_airyUpE hu.2).differentiableWithinAt) hK_bd
  have hcongr : 1 * ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ =
      ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
    rw [one_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have huim : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [div_eq_mul_inv, ← norm_airyUpE huim]
  rwa [hcongr] at hmain

private lemma fixedWeight_X0_le_eta_of_cont (prob : FixedWeightProblem) {phi : ℝ → ℂ → ℂ}
    {c : ℝ} {g : ℝ → ℝ} {ρ R : ℝ}
    (hR0 : 0 < R) (hRρ : R < ρ)
    (hψ_cont : ContinuousOn (psiTilde prob c g) (sphere 0 R))
    (hF_diff : DifferentiableOn ℂ (lowerF prob phi c g) (ball 0 ρ))
    (hF_real : ∀ x : ℝ, |x| ≤ R → (lowerF prob phi c g (x : ℂ)).im = 0) :
    |∫ v in (0 : ℝ)..R,
        (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      lowerEta prob phi c g R := by
  let F := lowerF prob phi c g
  have hF_c : ContinuousOn (fun x : ℝ => (F (x : ℂ)).re) (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRρ))
  have hE_c : ContinuousOn (fun x : ℝ => (airyUpE (x : ℂ)).im) (Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn
      fun _ _ => by simp)
  have hi_tot : IntervalIntegrable (fun x : ℝ => (F (x : ℂ)).re * (airyUpE (x : ℂ)).im) volume (-R) R :=
    (hF_c.mul hE_c).intervalIntegrable_of_Icc (by linarith only [hR0])
  have h0_mem : (0 : ℝ) ∈ uIcc (-R) R := by
    rw [uIcc_of_le (by linarith only [hR0])]; exact ⟨by linarith only [hR0], hR0.le⟩
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hi_tot.mono_set (uIcc_subset_uIcc_left h0_mem)) (hi_tot.mono_set (uIcc_subset_uIcc_right h0_mem))
  have h_right : ∫ x in (0 : ℝ)..R, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im = 0 := by
    have h0 : EqOn (fun x : ℝ => (F (x : ℂ)).re * (airyUpE (x : ℂ)).im) (fun _ => 0) (uIcc 0 R) := by
      intro x hx
      rw [uIcc_of_le hR0.le] at hx
      dsimp only
      simp only [airyUpE_im_real, not_lt.mpr hx.1, ↓reduceIte, mul_zero]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have h_left : ∫ x in (-R)..0, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im =
      -(∫ v in (0 : ℝ)..R, (F ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x : ℝ => (F (x : ℂ)).re * (airyUpE (x : ℂ)).im)
    simp only [neg_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hR0.le] at hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · have h0im : (airyUpE (0 : ℂ)).im = 0 := by
        rw [← Complex.ofReal_zero, airyUpE_im_real]
        simp only [lt_irrefl, ↓reduceIte]
      rw [neg_zero, Complex.ofReal_zero, h0im, mul_zero,
        show (0 : ℝ) ^ (3 / 2 : ℝ) = 0 by norm_num, mul_zero, Real.sin_zero, mul_zero, neg_zero]
    · simp only [airyUpE_im_real, neg_lt_zero.mpr hv_pos, ↓reduceIte, neg_neg]; ring
  have hX0_eq : |∫ v in (0 : ℝ)..R, (F ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| =
      |∫ x in (-R)..R, (F (x : ℂ)).re * (airyUpE (x : ℂ)).im| := by
    rw [← hsp, h_right, add_zero, h_left, abs_neg]
  have hF_sph : ContinuousOn F (sphere 0 R) :=
    hF_diff.continuousOn.mono fun z hz => mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm] at hz; linarith only [hz, hRρ])
  have heta_half := ctEta_ge_half hR0 hψ_cont hF_sph
  have hcau := virasoro_cauchy_airyUpE_bound hR0 hRρ hF_diff hF_real
  have heq_pi : (∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) =
      ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have huim : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [div_eq_mul_inv, ← norm_airyUpE huim]
  rw [hX0_eq]
  exact hcau.trans ((heq_pi ▸ heta_half).trans_eq (by unfold lowerEta; rfl))

/-- General fixed-weight specialization of `virasoro_cauchy_airyUpE_bound` to the oscillatory
window integral `X₀(R)` over `RoscDiscData prob` (`cts:rosc-uncond`, `ctu:five`):
`|∫_0^R (Re F(-v)) sin(4/3 v^{3/2}) dv| ≤ lowerEta prob phi c g R`. -/
lemma fixedWeight_X0_le_eta (prob : FixedWeightProblem) (D : RoscDiscData prob)
    {phi : ℝ → ℂ → ℂ} {c : ℝ} {g : ℝ → ℝ} {ρ R : ℝ}
    (hc : D.c_disc ≤ c) (hwf_tc : TestClass prob (c / 12) g)
    (hR0 : 0 < R) (hRρ : R < ρ) (hR_A2 : R ≤ chartACAt D.b_disc c ^ 2)
    (hF_diff : DifferentiableOn ℂ (lowerF prob phi c g) (ball 0 ρ))
    (hF_real : ∀ x : ℝ, |x| ≤ R → (lowerF prob phi c g (x : ℂ)).im = 0) :
    |∫ v in (0 : ℝ)..R,
        (lowerF prob phi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      lowerEta prob phi c g R := by
  have hc0 : 0 < c := by linarith only [hc, D.hc_10000]
  have hψ_cont : ContinuousOn (psiTilde prob c g) (sphere 0 R) := by
    refine (D.analytic hc hwf_tc).continuousOn.mono fun z hz => ?_
    refine D.closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr ?_)
    rw [mem_sphere_zero_iff_norm] at hz
    exact hz.le.trans hR_A2
  exact fixedWeight_X0_le_eta_of_cont prob hR0 hRρ hψ_cont hF_diff hF_real

/-- Specialization of `virasoro_cauchy_airyUpE_bound` to the oscillatory window integral `X₀(R)`:
`|∫_0^R (Re F(-v)) sin(4/3 v^{3/2}) dv| ≤ lowerEta virasoroProblem virasoroPhi c g R`. -/
lemma virasoro_X0_le_eta {c : ℝ} {g : ℝ → ℝ} {ρ R : ℝ}
    (hc_1000 : 1000 ≤ c) (hwf_tc : TestClass virasoroProblem (c / 12) g)
    (hR0 : 0 < R) (hRρ : R < ρ) (hR_A2 : R ≤ virasoroAC c ^ 2)
    (hF_diff : DifferentiableOn ℂ (lowerF virasoroProblem virasoroPhi c g) (ball 0 ρ))
    (hF_real : ∀ x : ℝ, |x| ≤ R → (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).im = 0) :
    |∫ v in (0 : ℝ)..R,
        (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))| ≤
      lowerEta virasoroProblem virasoroPhi c g R := by
  have hc0 : 0 < c := by linarith only [hc_1000]
  have hψ_cont : ContinuousOn (psiTilde virasoroProblem c g) (sphere 0 R) := by
    have heq : psiTilde virasoroProblem c g = virasoroPsiTilde c g :=
      funext (psiTilde_virasoroProblem hc0.le g)
    rw [heq]
    refine (virasoroPsiTilde_analyticOnNhd hc_1000 hwf_tc).continuousOn.mono fun z hz => ?_
    refine virasoro_closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr ?_)
    rw [mem_sphere_zero_iff_norm] at hz
    exact hz.le.trans hR_A2
  exact fixedWeight_X0_le_eta_of_cont virasoroProblem hR0 hRρ hψ_cont hF_diff hF_real

/-! ### 3. Uniform `O(√c' log(2/ε))` bound for `K_edge^ε` and `K_{edge,1}^ε` on `[ξ_*/2, ∞)` -/

/-- General fixed-weight uniform pointwise bound
`|gwKedgeEps prob.w (nullAmp prob) c' ε x'|, |gwKedge1Eps prob.w (nullAmp prob) c' ε x'| ≤ √(2 c'/3) ((7 / q₀) log(2/ε))`
for all `x' ≥ ξ_*/2` and `ε ∈ (0, 1/2)` (`cts:dual-id`, `ctu:five`). -/
lemma fixedWeight_kedgeEps_unif_bound (prob : FixedWeightProblem) {c' ε x' : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hx' : xiStar / 2 ≤ x') :
    let q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
    |gwKedgeEps prob.w (nullAmp prob) c' ε x'| ≤ √(2 * c' / 3) * ((7 / q₀) * Real.log (2 / ε)) ∧
    |gwKedge1Eps prob.w (nullAmp prob) c' ε x'| ≤ √(2 * c' / 3) * ((7 / q₀) * Real.log (2 / ε)) :=
  gwKedgeEps_unif_bound prob hε hx'

/-- Uniform pointwise bound `|virasoroKedgeEps c' ε x'|, |virasoroKedge1Eps c' ε x'| ≤ √(2 c'/3) (28 log(2/ε))`
for all `x' ≥ ξ_*/2` and `ε ∈ (0, 1/2)`. -/
lemma virasoro_kedgeEps_unif_bound {c' ε x' : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hx' : xiStar / 2 ≤ x') :
    |virasoroKedgeEps c' ε x'| ≤ √(2 * c' / 3) * (28 * Real.log (2 / ε)) ∧
    |virasoroKedge1Eps c' ε x'| ≤ √(2 * c' / 3) * (28 * Real.log (2 / ε)) := by
  obtain ⟨h0, h1⟩ := fixedWeight_kedgeEps_unif_bound virasoroProblem (c' := c') hε hx'
  rw [virasoroProblem_w, gwKedgeEps_virasoroProblem] at h0
  rw [virasoroProblem_w, gwKedge1Eps_virasoroProblem] at h1
  have hq0 : (1 / 4 : ℝ) ≤ virasoroProblem.nullPoly (Real.exp (-4 * π * (xiStar / 2))) := by
    rw [virasoroProblem_nullPoly]; exact one_sub_exp_sq_ge_quarter le_rfl
  have h7 : 7 / virasoroProblem.nullPoly (Real.exp (-4 * π * (xiStar / 2))) ≤ 28 := by
    rw [div_le_iff₀ (by linarith only [hq0])]; linarith only [hq0]
  have hlog : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by
    rw [one_le_div hε.1]; linarith only [hε.2])
  have hfac : (7 / virasoroProblem.nullPoly (Real.exp (-4 * π * (xiStar / 2)))) * Real.log (2 / ε) ≤
      28 * Real.log (2 / ε) := mul_le_mul_of_nonneg_right h7 hlog
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left hfac (Real.sqrt_nonneg _)),
    h1.trans (mul_le_mul_of_nonneg_left hfac (Real.sqrt_nonneg _))⟩

/-! ### 4. Holomorphic `V₁` weights via `virXPrime ∘ lowerPhiInv` -/

/-- Complexification of the general-weight `O(1/c)` Cardy numerator `V₁^{(w,Q)}(z)` (`ctu:weight`):
`∑_{s ⊆ Fin prob.m} (-1)^{|s|} e^{-4π r_s z} ((6w - 3) r_s - 12π r_s² z - 3(4p² - 1)/(16π z))`. -/
def gwV1C (prob : FixedWeightProblem) (z : ℂ) : ℂ :=
  ∑ s : Finset (Fin prob.m), (-1 : ℂ) ^ s.card *
    Complex.exp (-4 * (π : ℂ) * (prob.shiftSum s : ℂ) * z) *
    ((6 * (prob.w : ℂ) - 3) * (prob.shiftSum s : ℂ) -
      12 * (π : ℂ) * (prob.shiftSum s : ℂ) ^ 2 * z -
      3 * (4 * ((prob.w - 1 : ℕ) : ℂ) ^ 2 - 1) / (16 * (π : ℂ) * z))

lemma gwV1C_ofReal (prob : FixedWeightProblem) (x : ℝ) :
    gwV1C prob (x : ℂ) = (gwV1 prob x : ℂ) := by
  unfold gwV1C gwV1
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : (-4 * (π : ℂ) * (prob.shiftSum s : ℂ) * (x : ℂ)) =
      ((-4 * π * prob.shiftSum s * x : ℝ) : ℂ) := by push_cast; ring
  rw [he, ← Complex.ofReal_exp]

/-- Complex general-weight slit weight `b₁C^{(w,Q)}(z) := gwV1C prob z / nullPolyExpC prob z`
(`ctu:weight`, `cts:dual-id`). -/
def gwB1C (prob : FixedWeightProblem) (z : ℂ) : ℂ :=
  gwV1C prob z / nullPolyExpC prob z

/-- Complex general-weight `K_{edge,1}` coefficient
`b₂C^{(w)}(z) := -(3 (4 (w - 1)² - 1)) / (16 π z)` (`ctu:strip` (2), `ctu:main` Step 0).
At `w = 1` (`p = 0`) this equals `+3 / (16 π z)`; at `w = 2` (`p = 1`) it equals `-9 / (16 π z)`. -/
def gwB2C (prob : FixedWeightProblem) (z : ℂ) : ℂ :=
  -(3 * (4 * ((prob.w - 1 : ℕ) : ℂ) ^ 2 - 1)) / (16 * (π : ℂ) * z)

/-- Rescaled complex inverse fold chart `aInv_c(z) = 2^{2/3} c^{-2/3} φ_c(z)` for a general
Airy chart `phi`. Equals `virPhiInv` when `phi = virasoroPhi`. -/
def lowerPhiInv (phi : ℝ → ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  (((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * phi c z

/-- Complexification of `virasoroV1`:
`3 / (16π z) * (1 - e^{-4π z})² - 2 e^{-4π z} (3 - 12π z) + e^{-8π z} (6 - 48π z)`. -/
def virasoroV1C (z : ℂ) : ℂ :=
  3 / (16 * (π : ℂ) * z) * (1 - Complex.exp (-4 * (π : ℂ) * z)) ^ 2 -
    2 * Complex.exp (-4 * (π : ℂ) * z) * (3 - 12 * (π : ℂ) * z) +
    Complex.exp (-8 * (π : ℂ) * z) * (6 - 48 * (π : ℂ) * z)

lemma gwV1C_virasoroProblem (z : ℂ) : gwV1C virasoroProblem z = virasoroV1C z := by
  dsimp only [gwV1C, virasoroV1C, virasoroProblem]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
    FixedWeightProblem.shiftSum, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
  have h1 : Complex.exp (-4 * (π : ℂ) * ((1 + 1 : ℝ) : ℂ) * z) =
      Complex.exp (-4 * (π : ℂ) * z) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Complex.exp (-8 * (π : ℂ) * z) = Complex.exp (-4 * (π : ℂ) * z) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2]
  have h0 : Complex.exp (-4 * (π : ℂ) * ((0 : ℝ) : ℂ) * z) = 1 := by simp
  rw [h0]
  push_cast; ring

lemma nullPolyExpC_virasoroProblem (z : ℂ) :
    nullPolyExpC virasoroProblem z = (1 - Complex.exp (-4 * (π : ℂ) * z)) ^ 2 := by
  dsimp only [nullPolyExpC, virasoroProblem]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, mul_one]
  ring

lemma virasoroV1C_ofReal (x : ℝ) : virasoroV1C (x : ℂ) = (virasoroV1 x : ℂ) := by
  rw [← gwV1C_virasoroProblem, gwV1C_ofReal, gwV1_virasoroProblem]

/-- Complex slit-weight `b₁C z := virasoroV1C z / (1 - e^{-4π z})²`. -/
def virasoroB1C (z : ℂ) : ℂ :=
  virasoroV1C z / (1 - Complex.exp (-4 * (π : ℂ) * z)) ^ 2

/-- Complex leading `K_{edge,1}` weight `b₂C z := 3 / (16π z)`. -/
def virasoroB2C (z : ℂ) : ℂ :=
  3 / (16 * (π : ℂ) * z)

lemma gwB1C_virasoroProblem (z : ℂ) : gwB1C virasoroProblem z = virasoroB1C z := by
  unfold gwB1C virasoroB1C
  rw [gwV1C_virasoroProblem, nullPolyExpC_virasoroProblem]

lemma gwB2C_virasoroProblem (z : ℂ) : gwB2C virasoroProblem z = virasoroB2C z := by
  unfold gwB2C virasoroB2C
  simp only [virasoroProblem_w, Nat.sub_self, Nat.cast_zero]
  ring

/-- General fixed-weight analyticity and uniform bounds for `gwB1C prob ∘ virXPrime` and
`gwB2C prob ∘ virXPrime` on a neighborhood of `0`, matching the physical weights `gwOmega prob`
and `-(3(4p² - 1)) / (16π x_R)` at `x_R(x) = √(3 Δ_c(φ_c(x))/c)` via `lowerPhiInv phi`
(`ctu:weight`, `ctu:strip` (2), `cts:dual-id`). -/
lemma fixedWeight_v1Weights_xp (prob : FixedWeightProblem) (phi : ℝ → ℂ → ℂ) :
    ∃ r_xp B1 B2 : ℝ, 0 < r_xp ∧ 0 ≤ B1 ∧ 0 ≤ B2 ∧
      (∀ z ∈ ball (0 : ℂ) r_xp,
        DifferentiableAt ℂ (fun a => gwB1C prob (virXPrime a)) z ∧
        DifferentiableAt ℂ (fun a => gwB2C prob (virXPrime a)) z ∧
        xiStar / 2 ≤ (virXPrime z).re ∧
        (virXPrime z ^ 2 / 3 = virasoroXiInf (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) * z))) ∧
      (∀ z ∈ closedBall (0 : ℂ) (r_xp / 2),
        ‖gwB1C prob (virXPrime z)‖ ≤ B1 ∧ ‖gwB2C prob (virXPrime z)‖ ≤ B2) ∧
      (∀ {c x : ℝ}, 2 ≤ c → ‖lowerPhiInv phi c (x : ℂ)‖ < r_xp →
        (lowerPhiInv phi c (x : ℂ)).im = 0 → (phi c (x : ℂ)).im = 0 →
        (virXPrime (lowerPhiInv phi c (x : ℂ))).im = 0 ∧
        (virXPrime (lowerPhiInv phi c (x : ℂ))).re =
          √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c) ∧
        (gwB1C prob (virXPrime (lowerPhiInv phi c (x : ℂ)))).im = 0 ∧
        (gwB2C prob (virXPrime (lowerPhiInv phi c (x : ℂ)))).im = 0 ∧
        (gwB1C prob (virXPrime (lowerPhiInv phi c (x : ℂ)))).re =
          gwOmega prob (√(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)) ∧
        (gwB2C prob (virXPrime (lowerPhiInv phi c (x : ℂ)))).re =
          -(3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)) /
            (16 * π * √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c))) := by
  have han_xp : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), DifferentiableAt ℂ virXPrime a := by
    obtain ⟨u, hu_nhds, hu_cd⟩ := contDiffAt_virXPrime.contDiffOn (m := 1) (by simp) (fun h => by simp at h)
    have hu_diff : DifferentiableOn ℂ virXPrime u := hu_cd.differentiableOn (by simp)
    filter_upwards [interior_mem_nhds.mpr hu_nhds] with a ha
    exact (hu_diff a (interior_subset ha)).differentiableAt (mem_nhds_iff.mpr ⟨interior u, interior_subset, isOpen_interior, ha⟩)
  have hev_re : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), xiStar / 2 ≤ (virXPrime a).re := by
    have hc := Complex.continuous_re.continuousAt.comp contDiffAt_virXPrime.continuousAt
    have h0 : xiStar / 2 < (virXPrime 0).re := by
      rw [virXPrime_zero, Complex.ofReal_re]; linarith [xiStar_pos]
    exact (hc.eventually (isOpen_Ioi.mem_nhds h0)).mono fun _ h => h.le
  obtain ⟨r_xp, hr_xp, hspec⟩ := Metric.eventually_nhds_iff_ball.mp
    (han_xp.and (hev_re.and (virXPrime_conj.and virXPrime_eq_virasoroXiInf)))
  have hdiff_pts : ∀ z ∈ ball (0 : ℂ) r_xp,
      DifferentiableAt ℂ (fun a => gwB1C prob (virXPrime a)) z ∧
      DifferentiableAt ℂ (fun a => gwB2C prob (virXPrime a)) z := fun z hz => by
    obtain ⟨hxp_diff, hre, _, _⟩ := hspec z hz
    have hre_pos : 0 < (virXPrime z).re := lt_of_lt_of_le (half_pos xiStar_pos) hre
    have hxp_ne : virXPrime z ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hden_ne : 16 * (π : ℂ) * virXPrime z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hxp_ne
    have hq_ne : nullPolyExpC prob (virXPrime z) ≠ 0 := nullPolyExpC_ne_zero prob hre_pos
    have hv1 : DifferentiableAt ℂ (gwV1C prob) (virXPrime z) := by
      unfold gwV1C
      refine DifferentiableAt.fun_sum fun s _ => ?_
      have hexp : DifferentiableAt ℂ (fun w : ℂ =>
          (-1 : ℂ) ^ s.card * Complex.exp (-4 * (π : ℂ) * (prob.shiftSum s : ℂ) * w)) (virXPrime z) :=
        (differentiableAt_const _).mul ((differentiableAt_id.const_mul _).cexp)
      have hlin : DifferentiableAt ℂ (fun w : ℂ =>
          (6 * (prob.w : ℂ) - 3) * (prob.shiftSum s : ℂ) -
            12 * (π : ℂ) * (prob.shiftSum s : ℂ) ^ 2 * w) (virXPrime z) :=
        (differentiableAt_const _).sub (differentiableAt_id.const_mul _)
      have hinv : DifferentiableAt ℂ (fun w : ℂ =>
          3 * (4 * ((prob.w - 1 : ℕ) : ℂ) ^ 2 - 1) / (16 * (π : ℂ) * w)) (virXPrime z) :=
        (differentiableAt_const _).div (differentiableAt_id.const_mul _) hden_ne
      exact hexp.mul (hlin.sub hinv)
    have hb1 : DifferentiableAt ℂ (gwB1C prob) (virXPrime z) :=
      hv1.div (nullPolyExpC_entire prob (virXPrime z)) hq_ne
    have hb2 : DifferentiableAt ℂ (gwB2C prob) (virXPrime z) :=
      (differentiableAt_const _).div (differentiableAt_id.const_mul _) hden_ne
    exact ⟨hb1.comp z hxp_diff, hb2.comp z hxp_diff⟩
  have h_cb_sub : closedBall (0 : ℂ) (r_xp / 2) ⊆ ball (0 : ℂ) r_xp :=
    closedBall_subset_ball (half_lt_self hr_xp)
  have hb1_cont : ContinuousOn (fun a => gwB1C prob (virXPrime a)) (closedBall 0 (r_xp / 2)) :=
    fun z hz => (hdiff_pts z (h_cb_sub hz)).1.continuousAt.continuousWithinAt
  have hb2_cont : ContinuousOn (fun a => gwB2C prob (virXPrime a)) (closedBall 0 (r_xp / 2)) :=
    fun z hz => (hdiff_pts z (h_cb_sub hz)).2.continuousAt.continuousWithinAt
  have hcomp : IsCompact (closedBall (0 : ℂ) (r_xp / 2)) := isCompact_closedBall 0 _
  have hne : (closedBall (0 : ℂ) (r_xp / 2)).Nonempty :=
    nonempty_closedBall.mpr (half_pos hr_xp).le
  obtain ⟨z1, _, hz1_max⟩ := hcomp.exists_isMaxOn hne hb1_cont.norm
  obtain ⟨z2, _, hz2_max⟩ := hcomp.exists_isMaxOn hne hb2_cont.norm
  refine ⟨r_xp, ‖gwB1C prob (virXPrime z1)‖, ‖gwB2C prob (virXPrime z2)‖,
    hr_xp, norm_nonneg _, norm_nonneg _, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, hre, _, hxi⟩ := hspec z hz
    exact ⟨(hdiff_pts z hz).1, (hdiff_pts z hz).2, hre, hxi⟩
  · intro z hz; exact ⟨hz1_max hz, hz2_max hz⟩
  · intro c x hc hnorm him_inv him_phi
    have hc0 : 0 < c := by linarith
    set a : ℝ := (lowerPhiInv phi c (x : ℂ)).re
    have ha_c : (a : ℂ) = lowerPhiInv phi c (x : ℂ) := Complex.ext rfl him_inv.symm
    have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) r_xp := by rwa [mem_ball_zero_iff, ha_c]
    obtain ⟨_, hre_ge, hconj, hxi⟩ := hspec (a : ℂ) ha_ball
    have hx_im : (virXPrime (a : ℂ)).im = 0 := by
      have h1 := hconj; rw [Complex.conj_ofReal] at h1
      exact Complex.conj_eq_iff_im.mp h1.symm
    have hx_pos : 0 < (virXPrime (a : ℂ)).re := lt_of_lt_of_le (half_pos xiStar_pos) hre_ge
    set ut : ℝ := (phi c (x : ℂ)).re
    have hut_c : (ut : ℂ) = phi c (x : ℂ) := Complex.ext rfl him_phi.symm
    have hmul : (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (a : ℂ) =
        (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
      rw [ha_c]; unfold lowerPhiInv; rw [← hut_c]
      have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; simp
      calc (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (ut : ℂ))
          = ((((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (ut : ℂ) := by
            push_cast; ring
        _ = (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by rw [h2, one_mul]; ring
    have hxi_re : ((virXPrime (a : ℂ)).re) ^ 2 / 3 = (virasoroXiChartC c (ut : ℂ)).re := by
      have hsq : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx_im
      have hre := congrArg Complex.re hxi
      rw [hmul] at hre
      change (virXPrime (a : ℂ) ^ 2 / 3).re = (virasoroXiChartC c (ut : ℂ)).re at hre
      rw [hsq, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re] at hre
      exact hre
    have hx_eq : (virXPrime (lowerPhiInv phi c (x : ℂ))).re = √(3 * virasoroDeltaChart c ut / c) := by
      rw [← ha_c]
      have hΔ : virasoroDeltaChart c ut = c * (virasoroXiChartC c (ut : ℂ)).re := rfl
      have h3 : 3 * virasoroDeltaChart c ut / c = ((virXPrime (a : ℂ)).re) ^ 2 := by
        rw [hΔ, ← hxi_re]; field_simp [hc0.ne']
      rw [h3, Real.sqrt_sq hx_pos.le]
    have hxp_c : virXPrime (lowerPhiInv phi c (x : ℂ)) =
        (((√(3 * virasoroDeltaChart c ut / c) : ℝ) : ℂ)) := by
      have h1 : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx_im
      rw [← ha_c] at hx_eq
      rw [← ha_c, h1, hx_eq]
    set xr := √(3 * virasoroDeltaChart c ut / c)
    have hb1_r : gwB1C prob (virXPrime (lowerPhiInv phi c (x : ℂ))) =
        ((gwOmega prob xr : ℝ) : ℂ) := by
      rw [hxp_c]; unfold gwB1C gwOmega nullAmp
      rw [gwV1C_ofReal, nullPolyExpC_ofReal]
      push_cast; rfl
    have hb2_r : gwB2C prob (virXPrime (lowerPhiInv phi c (x : ℂ))) =
        ((-(3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)) / (16 * π * xr) : ℝ) : ℂ) := by
      rw [hxp_c]; unfold gwB2C; push_cast; ring
    refine ⟨ha_c ▸ hx_im, hx_eq, ?_, ?_, ?_, ?_⟩
    · rw [hb1_r, Complex.ofReal_im]
    · rw [hb2_r, Complex.ofReal_im]
    · rw [hb1_r, Complex.ofReal_re]
    · rw [hb2_r, Complex.ofReal_re]

/-- Existence of `r_xp > 0` and uniform bounds `B1, B2 ≥ 0` on `closedBall 0 (r_xp / 2)` where
`b₁C ∘ virXPrime` and `b₂C ∘ virXPrime` are holomorphic, bounded, real on ℝ, and match
the physical weights at `x_R(x) = √(3 Δ_c(φ_c(x))/c)` via `virPhiInv`. -/
lemma virasoro_v1Weights_xp :
    ∃ r_xp B1 B2 : ℝ, 0 < r_xp ∧ 0 ≤ B1 ∧ 0 ≤ B2 ∧
      (∀ z ∈ ball (0 : ℂ) r_xp,
        DifferentiableAt ℂ (fun a => virasoroB1C (virXPrime a)) z ∧
        DifferentiableAt ℂ (fun a => virasoroB2C (virXPrime a)) z ∧
        xiStar / 2 ≤ (virXPrime z).re ∧
        (virXPrime z ^ 2 / 3 = virasoroXiInf (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) * z))) ∧
      (∀ z ∈ closedBall (0 : ℂ) (r_xp / 2),
        ‖virasoroB1C (virXPrime z)‖ ≤ B1 ∧ ‖virasoroB2C (virXPrime z)‖ ≤ B2) ∧
      (∀ {c x : ℝ}, 2 ≤ c → ‖virPhiInv c (x : ℂ)‖ < r_xp →
        (virPhiInv c (x : ℂ)).im = 0 → (virasoroPhi c (x : ℂ)).im = 0 →
        (virXPrime (virPhiInv c (x : ℂ))).im = 0 ∧
        (virXPrime (virPhiInv c (x : ℂ))).re =
          √(3 * virasoroDeltaChart c ((virasoroPhi c (x : ℂ)).re) / c) ∧
        (virasoroB1C (virXPrime (virPhiInv c (x : ℂ)))).im = 0 ∧
        (virasoroB2C (virXPrime (virPhiInv c (x : ℂ)))).im = 0 ∧
        (virasoroB1C (virXPrime (virPhiInv c (x : ℂ)))).re =
          virasoroV1 (√(3 * virasoroDeltaChart c ((virasoroPhi c (x : ℂ)).re) / c)) /
            (1 - Real.exp (-4 * π * √(3 * virasoroDeltaChart c ((virasoroPhi c (x : ℂ)).re) / c))) ^ 2 ∧
        (virasoroB2C (virXPrime (virPhiInv c (x : ℂ)))).re =
          3 / (16 * π * √(3 * virasoroDeltaChart c ((virasoroPhi c (x : ℂ)).re) / c))) := by
  obtain ⟨r_xp, B1, B2, hr, hB1, hB2, hball, hcb, hreal⟩ :=
    fixedWeight_v1Weights_xp virasoroProblem virasoroPhi
  refine ⟨r_xp, B1, B2, hr, hB1, hB2, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨d1, d2, hre, hxi⟩ := hball z hz
    have e1 : (fun a => gwB1C virasoroProblem (virXPrime a)) = (fun a => virasoroB1C (virXPrime a)) :=
      funext fun a => gwB1C_virasoroProblem _
    have e2 : (fun a => gwB2C virasoroProblem (virXPrime a)) = (fun a => virasoroB2C (virXPrime a)) :=
      funext fun a => gwB2C_virasoroProblem _
    exact ⟨e1 ▸ d1, e2 ▸ d2, hre, hxi⟩
  · intro z hz
    obtain ⟨b1, b2⟩ := hcb z hz
    rw [gwB1C_virasoroProblem] at b1
    rw [gwB2C_virasoroProblem] at b2
    exact ⟨b1, b2⟩
  · intro c x hc hnorm him_inv him_phi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hreal hc hnorm him_inv him_phi
    rw [gwB1C_virasoroProblem] at h3 h5
    rw [gwB2C_virasoroProblem] at h4 h6
    rw [gwOmega_virasoroProblem] at h5
    simp only [virasoroProblem_w, Nat.sub_self, Nat.cast_zero] at h6
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    rw [show virPhiInv c (x : ℂ) = lowerPhiInv virasoroPhi c (x : ℂ) from rfl, h6]; ring

/-! ### 5. Lipschitz bound for `gwOmega prob` on `[ξ_*, 2 ξ_*]` -/

private lemma abs_exp_neg_mul_sub_le {α x y : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-α * x) - Real.exp (-α * y)| ≤ α * |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (Real.exp (-α * x)), abs_sub_comm x y]
    exact this hα hy hx (le_of_not_ge hxy)
  have hle : Real.exp (-α * y) ≤ Real.exp (-α * x) := Real.exp_le_exp.mpr (by nlinarith)
  have hx1 : Real.exp (-α * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : Real.exp (-α * x) - Real.exp (-α * y) =
      Real.exp (-α * x) * (1 - Real.exp (-(α * (y - x)))) := by
    rw [show -α * y = -α * x + -(α * (y - x)) by ring, Real.exp_add]; ring
  have hexp_ge : 1 - α * (y - x) ≤ Real.exp (-(α * (y - x))) := by
    linarith [Real.add_one_le_exp (-(α * (y - x)))]
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), hdiff]
  calc Real.exp (-α * x) * (1 - Real.exp (-(α * (y - x))))
      ≤ 1 * (α * (y - x)) := mul_le_mul hx1 (by linarith) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) zero_le_one
    _ = α * (y - x) := one_mul _

private lemma nullAmp_eq_sum_shift (prob : FixedWeightProblem) (x : ℝ) :
    nullAmp prob x =
      ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) := by
  unfold nullAmp FixedWeightProblem.nullPoly
  have hterm : ∀ l : Fin prob.m,
      1 - (Real.exp (-4 * π * x)) ^ prob.μ l = 1 + (-Real.exp (-4 * π * prob.μ l * x)) := fun l => by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring_nf
  simp_rw [hterm]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc ∏ l ∈ s, -Real.exp (-4 * π * prob.μ l * x)
      = ∏ l ∈ s, ((-1 : ℝ) * Real.exp (-4 * π * prob.μ l * x)) := by
        refine Finset.prod_congr rfl fun l _ => by ring
    _ = (∏ _l ∈ s, (-1 : ℝ)) * ∏ l ∈ s, Real.exp (-4 * π * prob.μ l * x) := Finset.prod_mul_distrib
    _ = (-1 : ℝ) ^ s.card * Real.exp (∑ l ∈ s, (-4 * π * prob.μ l * x)) := by
        rw [Finset.prod_const, Real.exp_sum]
    _ = (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) := by
        congr 2; unfold FixedWeightProblem.shiftSum; rw [Finset.mul_sum, Finset.sum_mul]

/-- General fixed-weight Lipschitz bound `|gwOmega prob x - gwOmega prob xiStar| ≤ L (x - ξ_*)`
for `x ∈ [ξ_*, 2 ξ_*]` (`ctu:weight`, `cts:dual-id`). -/
lemma fixedWeight_phi1_lipschitz (prob : FixedWeightProblem) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {x : ℝ}, xiStar ≤ x → x ≤ 2 * xiStar →
      |gwOmega prob x - gwOmega prob xiStar| ≤ L * (x - xiStar) := by
  have hxi := xiStar_pos
  have hpi := Real.pi_pos
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hxi
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * xiStar))
  set α_w : ℝ := 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)
  set c_w : ℝ := 6 * (prob.w : ℝ) - 3
  have hcw_nn : 0 ≤ c_w := by
    have hw : (1 : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast prob.hw
    dsimp [c_w]; linarith
  let num : ℝ → ℝ := fun y =>
    ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * y) *
      (c_w * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * y)
  let L_num : ℝ := ∑ s : Finset (Fin prob.m),
    (4 * π * prob.shiftSum s * (c_w * prob.shiftSum s + 12 * π * prob.shiftSum s ^ 2 * (2 * xiStar)) +
      12 * π * prob.shiftSum s ^ 2)
  let M_num : ℝ := ∑ s : Finset (Fin prob.m),
    (c_w * prob.shiftSum s + 12 * π * prob.shiftSum s ^ 2 * (2 * xiStar))
  let L_den : ℝ := ∑ s : Finset (Fin prob.m), 4 * π * prob.shiftSum s
  have hLnum_nn : 0 ≤ L_num := Finset.sum_nonneg fun s _ => by
    have := prob.shiftSum_nonneg s; positivity
  have hMnum_nn : 0 ≤ M_num := Finset.sum_nonneg fun s _ => by
    have := prob.shiftSum_nonneg s; positivity
  have hLden_nn : 0 ≤ L_den := Finset.sum_nonneg fun s _ => by
    have := prob.shiftSum_nonneg s; positivity
  let L_tot : ℝ := |α_w| / (16 * π * xiStar ^ 2) + (L_num + L_den * M_num) / q₀ ^ 2
  refine ⟨L_tot, by dsimp [L_tot]; positivity, fun {x} hx_lo hx_hi => ?_⟩
  have h_split : ∀ y : ℝ, xiStar ≤ y →
      gwOmega prob y = -(α_w / (16 * π * y)) + num y / nullAmp prob y := fun y hy => by
    have hq_pos : 0 < nullAmp prob y := lt_of_lt_of_le hq0_pos (hq_bds hy).1
    have hv1_eq : gwV1 prob y = -(α_w / (16 * π * y)) * nullAmp prob y + num y := by
      rw [nullAmp_eq_sum_shift, Finset.mul_sum]
      unfold gwV1; dsimp only [num, α_w, c_w]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    unfold gwOmega
    rw [hv1_eq, add_div, mul_div_cancel_right₀ _ hq_pos.ne']
  rw [h_split x hx_lo, h_split xiStar le_rfl]
  have h_inv_bd : |(-(α_w / (16 * π * x))) - (-(α_w / (16 * π * xiStar)))| ≤
      (|α_w| / (16 * π * xiStar ^ 2)) * (x - xiStar) := by
    have hx0 : 0 < x := by linarith
    have hid : (-(α_w / (16 * π * x))) - (-(α_w / (16 * π * xiStar))) =
        α_w * (x - xiStar) / (16 * π * x * xiStar) := by
      field_simp [hx0.ne', hxi.ne', hpi.ne']; ring
    rw [hid, abs_div, abs_mul, abs_of_nonneg (a := x - xiStar) (sub_nonneg.mpr hx_lo),
      abs_of_pos (by positivity : 0 < 16 * π * x * xiStar)]
    calc |α_w| * (x - xiStar) / (16 * π * x * xiStar)
        ≤ |α_w| * (x - xiStar) / (16 * π * xiStar * xiStar) := by gcongr
      _ = (|α_w| / (16 * π * xiStar ^ 2)) * (x - xiStar) := by ring
  have he_bd : ∀ s : Finset (Fin prob.m),
      |Real.exp (-4 * π * prob.shiftSum s * x) - Real.exp (-4 * π * prob.shiftSum s * xiStar)| ≤
        4 * π * prob.shiftSum s * (x - xiStar) := fun s => by
    have hr := prob.shiftSum_nonneg s
    have h1 := abs_exp_neg_mul_sub_le (α := 4 * π * prob.shiftSum s) (by positivity)
      (by linarith : 0 ≤ x) hxi.le
    rw [abs_of_nonneg (sub_nonneg.mpr hx_lo)] at h1
    simpa only [neg_mul] using h1
  have he_le1 : ∀ (s : Finset (Fin prob.m)) {y : ℝ}, 0 ≤ y →
      Real.exp (-4 * π * prob.shiftSum s * y) ≤ 1 := fun s {y} hy => by
    have hr := prob.shiftSum_nonneg s
    have hnn : 0 ≤ 4 * π * prob.shiftSum s * y := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hnum_diff : |num x - num xiStar| ≤ L_num * (x - xiStar) := by
    dsimp only [num, L_num]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hr := prob.shiftSum_nonneg s
    set r := prob.shiftSum s
    have hid : (-1 : ℝ) ^ s.card * Real.exp (-4 * π * r * x) * (c_w * r - 12 * π * r ^ 2 * x) -
          (-1 : ℝ) ^ s.card * Real.exp (-4 * π * r * xiStar) * (c_w * r - 12 * π * r ^ 2 * xiStar) =
        (-1 : ℝ) ^ s.card *
          ((Real.exp (-4 * π * r * x) - Real.exp (-4 * π * r * xiStar)) * (c_w * r - 12 * π * r ^ 2 * xiStar) +
            Real.exp (-4 * π * r * x) * (-12 * π * r ^ 2 * (x - xiStar))) := by ring
    rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hlin_bd : |c_w * r - 12 * π * r ^ 2 * xiStar| ≤ c_w * r + 12 * π * r ^ 2 * (2 * xiStar) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : 0 ≤ 12 * π * r ^ 2 * xiStar := by positivity
      linarith
    calc |(Real.exp (-4 * π * r * x) - Real.exp (-4 * π * r * xiStar)) * (c_w * r - 12 * π * r ^ 2 * xiStar) +
            Real.exp (-4 * π * r * x) * (-12 * π * r ^ 2 * (x - xiStar))|
        ≤ |Real.exp (-4 * π * r * x) - Real.exp (-4 * π * r * xiStar)| * |c_w * r - 12 * π * r ^ 2 * xiStar| +
            |Real.exp (-4 * π * r * x)| * |-12 * π * r ^ 2 * (x - xiStar)| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (4 * π * r * (x - xiStar)) * (c_w * r + 12 * π * r ^ 2 * (2 * xiStar)) +
            1 * (12 * π * r ^ 2 * (x - xiStar)) := by
          gcongr
          · exact he_bd s
          · rw [abs_of_pos (Real.exp_pos _)]; exact he_le1 s (by linarith)
          · rw [show -12 * π * r ^ 2 * (x - xiStar) = -(12 * π * r ^ 2 * (x - xiStar)) by ring,
              abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx_lo))]
      _ = (4 * π * r * (c_w * r + 12 * π * r ^ 2 * (2 * xiStar)) + 12 * π * r ^ 2) * (x - xiStar) := by ring
  have hnum0 : |num xiStar| ≤ M_num := by
    dsimp only [num, M_num]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hr := prob.shiftSum_nonneg s
    set r := prob.shiftSum s
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    have hlin_bd : |c_w * r - 12 * π * r ^ 2 * xiStar| ≤ c_w * r + 12 * π * r ^ 2 * (2 * xiStar) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : 0 ≤ 12 * π * r ^ 2 * xiStar := by positivity
      linarith
    calc Real.exp (-4 * π * r * xiStar) * |c_w * r - 12 * π * r ^ 2 * xiStar|
        ≤ 1 * (c_w * r + 12 * π * r ^ 2 * (2 * xiStar)) :=
          mul_le_mul (he_le1 s hxi.le) hlin_bd (abs_nonneg _) zero_le_one
      _ = c_w * r + 12 * π * r ^ 2 * (2 * xiStar) := one_mul _
  have hden_diff : |nullAmp prob x - nullAmp prob xiStar| ≤ L_den * (x - xiStar) := by
    rw [nullAmp_eq_sum_shift, nullAmp_eq_sum_shift, ← Finset.sum_sub_distrib]
    dsimp only [L_den]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact he_bd s
  have hden_x_lo : q₀ ≤ nullAmp prob x := (hq_bds hx_lo).1
  have hden_xi_lo : q₀ ≤ nullAmp prob xiStar := (hq_bds le_rfl).1
  have hden_xi_le1 : nullAmp prob xiStar ≤ 1 := (hq_bds le_rfl).2
  have hquot_bd : |num x / nullAmp prob x - num xiStar / nullAmp prob xiStar| ≤
      ((L_num + L_den * M_num) / q₀ ^ 2) * (x - xiStar) := by
    have hdx_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hden_x_lo
    have hd0_pos : 0 < nullAmp prob xiStar := lt_of_lt_of_le hq0_pos hden_xi_lo
    have hid : num x / nullAmp prob x - num xiStar / nullAmp prob xiStar =
        ((num x - num xiStar) * nullAmp prob xiStar +
          num xiStar * (nullAmp prob xiStar - nullAmp prob x)) /
          (nullAmp prob x * nullAmp prob xiStar) := by
      field_simp [hdx_pos.ne', hd0_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hdx_pos hd0_pos)]
    have hnum_top : |(num x - num xiStar) * nullAmp prob xiStar +
          num xiStar * (nullAmp prob xiStar - nullAmp prob x)| ≤
        (L_num + L_den * M_num) * (x - xiStar) := by
      calc _ ≤ |num x - num xiStar| * |nullAmp prob xiStar| +
              |num xiStar| * |nullAmp prob x - nullAmp prob xiStar| := by
            rw [abs_sub_comm (nullAmp prob x) (nullAmp prob xiStar)]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ L_num * (x - xiStar) * 1 + M_num * (L_den * (x - xiStar)) := by
            gcongr; rwa [abs_of_pos hd0_pos]
        _ = (L_num + L_den * M_num) * (x - xiStar) := by ring
    calc |(num x - num xiStar) * nullAmp prob xiStar +
            num xiStar * (nullAmp prob xiStar - nullAmp prob x)| /
          (nullAmp prob x * nullAmp prob xiStar)
        ≤ (L_num + L_den * M_num) * (x - xiStar) / (q₀ * q₀) :=
          div_le_div₀ (by positivity [sub_nonneg.mpr hx_lo]) hnum_top (mul_pos hq0_pos hq0_pos)
            (mul_le_mul hden_x_lo hden_xi_lo hq0_pos.le hdx_pos.le)
      _ = ((L_num + L_den * M_num) / q₀ ^ 2) * (x - xiStar) := by ring
  calc |(-(α_w / (16 * π * x)) + num x / nullAmp prob x) -
          (-(α_w / (16 * π * xiStar)) + num xiStar / nullAmp prob xiStar)|
      = |((-(α_w / (16 * π * x))) - (-(α_w / (16 * π * xiStar)))) +
          (num x / nullAmp prob x - num xiStar / nullAmp prob xiStar)| := by ring_nf
    _ ≤ |(-(α_w / (16 * π * x))) - (-(α_w / (16 * π * xiStar)))| +
          |num x / nullAmp prob x - num xiStar / nullAmp prob xiStar| := abs_add_le _ _
    _ ≤ (|α_w| / (16 * π * xiStar ^ 2)) * (x - xiStar) +
          ((L_num + L_den * M_num) / q₀ ^ 2) * (x - xiStar) := add_le_add h_inv_bd hquot_bd
    _ = L_tot * (x - xiStar) := by dsimp only [L_tot]; ring

/-- Lipschitz bound `|virasoroV1(x)/(1-e^{-4πx})² - virasoroV1(ξ_*)/(1-e^{-4πξ_*})²| ≤ L |x - ξ_*|`
for `x ∈ [ξ_*, 2 ξ_*]`. -/
lemma virasoro_phi1_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {x : ℝ}, xiStar ≤ x → x ≤ 2 * xiStar →
      |virasoroV1 x / (1 - Real.exp (-4 * π * x)) ^ 2 -
          virasoroV1 xiStar / (1 - Real.exp (-4 * π * xiStar)) ^ 2| ≤ L * (x - xiStar) := by
  obtain ⟨L, hL, hlip⟩ := fixedWeight_phi1_lipschitz virasoroProblem
  refine ⟨L, hL, fun {x} hx1 hx2 => ?_⟩
  have h := hlip hx1 hx2
  rwa [gwOmega_virasoroProblem, gwOmega_virasoroProblem] at h

/-! ### 6. Outer-band edge gap `ξ_* + δ_hi ≤ x` from `δ_τ ≤ τ(x)` -/

/-- Any uniform positive lower bound on `tauPhase x` (`x ≥ ξ_*`) yields a fixed shift `ξ_* + δ_hi ≤ x`. -/
lemma virasoro_outer_delta_lb {δ_τ : ℝ} (hδτ : 0 < δ_τ) :
    ∃ δ_hi : ℝ, 0 < δ_hi ∧ ∀ {x : ℝ}, xiStar ≤ x → δ_τ ≤ tauPhase x → xiStar + δ_hi ≤ x := by
  have hcont : ContinuousOn tauPhase (Ici xiStar) := by
    unfold tauPhase
    refine (continuousOn_cumulN.div_const kTip).rpow_const fun _ _ => Or.inr (by norm_num)
  have h0 : tauPhase xiStar = 0 := by unfold tauPhase; rw [cumulN_xiStar, zero_div]; norm_num
  have hlim : Tendsto tauPhase (𝓝[≥] xiStar) (𝓝 0) := by
    rw [← h0]; exact hcont xiStar (Set.mem_Ici.mpr le_rfl)
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim δ_τ hδτ
  let δ_hi : ℝ := r / 2
  have hδ_pos : 0 < δ_hi := half_pos hr_pos
  have hτ_lt : tauPhase (xiStar + δ_hi) < δ_τ := by
    have hmem_Ici : xiStar + δ_hi ∈ Ici xiStar := by dsimp [Ici]; linarith only [hδ_pos]
    have hdist_r : dist (xiStar + δ_hi) xiStar < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact half_lt_self hr_pos
    have hdist := hr_lt hmem_Ici hdist_r
    rw [Real.dist_eq, sub_zero, abs_of_pos (tauPhase_pos (by linarith only [hδ_pos]))] at hdist
    exact hdist
  refine ⟨δ_hi, hδ_pos, fun {x} hx hτ_ge => ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt' : tauPhase x < tauPhase (xiStar + δ_hi) :=
    tauPhase_strictMonoOn (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith only [hδ_pos])) hlt
  linarith only [hlt', hτ_ge, hτ_lt]

/-! ### 7. Window `dm(t)` change of variables and omitted positive-lobe bound -/

/-- General fixed-weight oriented change of variables `t = Δ_c(φ_c(x))` on `x ∈ [-R, R]`:
for any `W_t : ℝ → ℝ` continuous on `[Δ_c(φ_c(R).re), Δ_c(φ_c(-R).re)]`,
`∫ t in (Δ_c(φ_c(R).re))..(Δ_c(φ_c(-R).re)), dm(t) * W_t(t) =
  ∫ x in (-R)..R, (Re F(x)) * W_t(Δ_c(φ_c(x).re))`. -/
lemma fixedWeight_window_dm_to_F (prob : FixedWeightProblem) {phi : ℝ → ℂ → ℂ}
    {c R : ℝ} {g W_t : ℝ → ℝ}
    (hc0 : 0 < c) (hR0 : 0 < R)
    (hg_tc : TestClass prob (c / 12) g)
    (hψ_re_cont : ContinuousOn (fun ut : ℝ => (psiTilde prob c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)))
    (hphiR_diff : ∀ x ∈ Icc (-R) R, HasDerivAt (fun x : ℝ => (phi c (x : ℂ)).re)
      (deriv (phi c) (x : ℂ)).re x)
    (hphiR_deriv_cont : ContinuousOn (fun x : ℝ => (deriv (phi c) (x : ℂ)).re) (Icc (-R) R))
    (hphiR_strictMono : StrictMonoOn (fun x : ℝ => (phi c (x : ℂ)).re) (Icc (-R) R))
    (hphiR_A2 : ∀ x ∈ Icc (-R) R, |(phi c (x : ℂ)).re| ≤ virasoroAC c ^ 2)
    (h_re_f_eq : ∀ x ∈ Icc (-R) R,
      (lowerF prob phi c g (x : ℂ)).re =
        (psiTilde prob c g (((phi c (x : ℂ)).re : ℝ) : ℂ)).re *
          (deriv (phi c) (x : ℂ)).re)
    (hWt_cont : ContinuousOn W_t (Icc (virasoroDeltaChart c (phi c (R : ℂ)).re)
      (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re))) :
    ∫ t in (virasoroDeltaChart c (phi c (R : ℂ)).re)..
        (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t =
      ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re *
        W_t (virasoroDeltaChart c (phi c (x : ℂ)).re) := by
  have hsA := virasoroDeltaChart_strictAnti hc0
  have himg_x : lowerPhiRe phi c '' uIcc (-R) R = Icc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R) := by
    rw [uIcc_of_le (by linarith only [hR0])]
    have hmono := hphiR_strictMono.monotoneOn
    refine Subset.antisymm ?_ ?_
    · rintro ut ⟨x, hx, rfl⟩
      exact ⟨hmono ⟨le_rfl, by linarith only [hR0]⟩ hx hx.1, hmono hx ⟨by linarith only [hR0], le_rfl⟩ hx.2⟩
    · intro ut hut
      exact intermediate_value_Icc (by linarith only [hR0])
        (fun x hx => (hphiR_diff x hx).continuousAt.continuousWithinAt) hut
  have hphi_negR_le_R : lowerPhiRe phi c (-R) ≤ lowerPhiRe phi c R :=
    hphiR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩ ⟨by linarith only [hR0], le_rfl⟩ (by linarith only [hR0])
  have hphi_A2 : ∀ ut ∈ Icc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R), |ut| ≤ virasoroAC c ^ 2 := fun ut hut => by
    rw [← himg_x, uIcc_of_le (by linarith only [hR0])] at hut
    rcases hut with ⟨x, hx, rfl⟩
    exact hphiR_A2 x hx
  have hΔ_img : virasoroDeltaChart c '' uIcc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R) =
      Icc (virasoroDeltaChart c (lowerPhiRe phi c R)) (virasoroDeltaChart c (lowerPhiRe phi c (-R))) := by
    rw [uIcc_of_le hphi_negR_le_R]
    refine Subset.antisymm ?_ ?_
    · rintro t ⟨ut, hut, rfl⟩
      exact ⟨hsA.antitoneOn (abs_le.mp (hphi_A2 ut hut)) (abs_le.mp (hphi_A2 _ ⟨hphi_negR_le_R, le_rfl⟩)) hut.2,
        hsA.antitoneOn (abs_le.mp (hphi_A2 _ ⟨le_rfl, hphi_negR_le_R⟩)) (abs_le.mp (hphi_A2 ut hut)) hut.1⟩
    · intro t ht
      have hcΔ : ContinuousOn (virasoroDeltaChart c) (Icc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R)) := fun ut hut =>
        (virasoroDeltaChart_hasDerivAt hc0 (hphi_A2 ut hut)).continuousAt.continuousWithinAt
      exact intermediate_value_Icc' hphi_negR_le_R hcΔ ht
  have h_dm_cont : ContinuousOn (fun t =>
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t)
      (Icc (virasoroDeltaChart c (lowerPhiRe phi c R)) (virasoroDeltaChart c (lowerPhiRe phi c (-R)))) := by
    have hΔR_pos : 0 < virasoroDeltaChart c (lowerPhiRe phi c R) :=
      virasoroDeltaChart_pos hc0 (hphi_A2 _ ⟨hphi_negR_le_R, le_rfl⟩)
    have hdm_c : ContinuousOn (fun t =>
          g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g)
        (Icc (virasoroDeltaChart c (lowerPhiRe phi c R)) (virasoroDeltaChart c (lowerPhiRe phi c (-R)))) :=
      ((hg_tc.cont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
        fun t ht => hΔR_pos.le.trans ht.1
    exact hdm_c.mul hWt_cont
  have h1 : ∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re *
        W_t (virasoroDeltaChart c (phi c (x : ℂ)).re) =
      ∫ ut in (lowerPhiRe phi c (-R))..(lowerPhiRe phi c R),
        (psiTilde prob c g (ut : ℂ)).re * W_t (virasoroDeltaChart c ut) := by
    have hfn : EqOn (fun x : ℝ => (lowerF prob phi c g (x : ℂ)).re *
          W_t (virasoroDeltaChart c (phi c (x : ℂ)).re))
        (fun x : ℝ => ((psiTilde prob c g ((lowerPhiRe phi c x : ℝ) : ℂ)).re *
          W_t (virasoroDeltaChart c (lowerPhiRe phi c x))) * (deriv (phi c) (x : ℂ)).re)
        (uIcc (-R) R) := by
      intro x hx
      rw [uIcc_of_le (by linarith only [hR0])] at hx
      dsimp only
      rw [h_re_f_eq x hx]; dsimp [lowerPhiRe]; ring
    have hcw : ContinuousOn (fun ut : ℝ => (psiTilde prob c g (ut : ℂ)).re *
          W_t (virasoroDeltaChart c ut)) (lowerPhiRe phi c '' uIcc (-R) R) := by
      rw [himg_x]
      have hcΔ : ContinuousOn (virasoroDeltaChart c) (Icc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R)) := fun ut hut =>
        (virasoroDeltaChart_hasDerivAt hc0 (hphi_A2 ut hut)).continuousAt.continuousWithinAt
      have hmaps : MapsTo (virasoroDeltaChart c) (Icc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R))
          (Icc (virasoroDeltaChart c (lowerPhiRe phi c R)) (virasoroDeltaChart c (lowerPhiRe phi c (-R)))) := fun ut hut =>
        ⟨hsA.antitoneOn (abs_le.mp (hphi_A2 ut hut)) (abs_le.mp (hphi_A2 _ ⟨hphi_negR_le_R, le_rfl⟩)) hut.2,
          hsA.antitoneOn (abs_le.mp (hphi_A2 _ ⟨le_rfl, hphi_negR_le_R⟩)) (abs_le.mp (hphi_A2 ut hut)) hut.1⟩
      exact (hψ_re_cont.mono fun ut hut => abs_le.mp (hphi_A2 ut hut)).mul (hWt_cont.comp hcΔ hmaps)
    rw [intervalIntegral.integral_congr hfn]
    refine intervalIntegral.integral_comp_mul_deriv'
      (fun x hx => hphiR_diff x (by rwa [uIcc_of_le (by linarith only [hR0])] at hx))
      (hphiR_deriv_cont.mono (by rw [uIcc_of_le (by linarith only [hR0])])) hcw
  have h2 : ∫ ut in (lowerPhiRe phi c (-R))..(lowerPhiRe phi c R),
        (psiTilde prob c g (ut : ℂ)).re * W_t (virasoroDeltaChart c ut) =
      -(∫ ut in (lowerPhiRe phi c (-R))..(lowerPhiRe phi c R),
        ((g (virasoroDeltaChart c ut) * prob.cardyV (c / 12) (virasoroDeltaChart c ut) /
          prob.cardyNorm (c / 12) g) * W_t (virasoroDeltaChart c ut)) *
          deriv (virasoroDeltaChart c) ut) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ut hut => ?_
    rw [uIcc_of_le hphi_negR_le_R] at hut
    rw [psiTilde_re_ofReal prob hc0 hg_tc (hphi_A2 ut hut)]; ring
  have h3 : ∫ ut in (lowerPhiRe phi c (-R))..(lowerPhiRe phi c R),
        ((g (virasoroDeltaChart c ut) * prob.cardyV (c / 12) (virasoroDeltaChart c ut) /
          prob.cardyNorm (c / 12) g) * W_t (virasoroDeltaChart c ut)) *
          deriv (virasoroDeltaChart c) ut =
      ∫ t in (virasoroDeltaChart c (lowerPhiRe phi c (-R)))..(virasoroDeltaChart c (lowerPhiRe phi c R)),
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) * W_t t := by
    have hder : ∀ ut ∈ uIcc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R),
        HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) ut) ut := fun ut hut => by
      rw [uIcc_of_le hphi_negR_le_R] at hut
      have hd := virasoroDeltaChart_hasDerivAt hc0 (hphi_A2 ut hut)
      exact hd.deriv ▸ hd
    have hc_der : ContinuousOn (deriv (virasoroDeltaChart c)) (uIcc (lowerPhiRe phi c (-R)) (lowerPhiRe phi c R)) :=
      deltaChart_deriv_continuousOn hc0 hphi_negR_le_R fun ut hut => hphi_A2 ut hut
    exact intervalIntegral.integral_comp_mul_deriv' hder hc_der (hΔ_img.symm ▸ h_dm_cont)
  rw [h1, h2, h3, ← intervalIntegral.integral_symm]; rfl

/-- Oriented change of variables `t = Δ_c(φ_c(x))` on `x ∈ [-R, R]`:
for any `W_t : ℝ → ℝ` continuous on `[Δ_c(φ_c(R).re), Δ_c(φ_c(-R).re)]`,
`∫ t in (Δ_c(φ_c(R).re))..(Δ_c(φ_c(-R).re)), dm(t) * W_t(t) =
  ∫ x in (-R)..R, (Re F(x)) * W_t(Δ_c(φ_c(x).re))`. -/
lemma virasoro_window_dm_to_F {c R : ℝ} {g W_t : ℝ → ℝ}
    (_hc_Q : virasoroCQEnv ≤ c) (hc_1000 : 1000 ≤ c) (hR0 : 0 < R)
    (hg_tc : TestClass virasoroProblem (c / 12) g)
    (hψ_re_cont : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)))
    (hphiR_diff : ∀ x ∈ Icc (-R) R, HasDerivAt (fun x : ℝ => (virasoroPhi c (x : ℂ)).re)
      (deriv (virasoroPhi c) (x : ℂ)).re x)
    (hphiR_deriv_cont : ContinuousOn (fun x : ℝ => (deriv (virasoroPhi c) (x : ℂ)).re) (Icc (-R) R))
    (hphiR_strictMono : StrictMonoOn (fun x : ℝ => (virasoroPhi c (x : ℂ)).re) (Icc (-R) R))
    (hphiR_A2 : ∀ x ∈ Icc (-R) R, |(virasoroPhi c (x : ℂ)).re| ≤ virasoroAC c ^ 2)
    (h_re_f_eq : ∀ x ∈ Icc (-R) R,
      (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).re =
        (psiTilde virasoroProblem c g (((virasoroPhi c (x : ℂ)).re : ℝ) : ℂ)).re *
          (deriv (virasoroPhi c) (x : ℂ)).re)
    (hWt_cont : ContinuousOn W_t (Icc (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)
      (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re))) :
    ∫ t in (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re)..
        (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
        (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) * W_t t =
      ∫ x in (-R)..R, (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).re *
        W_t (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re) :=
  fixedWeight_window_dm_to_F virasoroProblem (by linarith only [hc_1000]) hR0 hg_tc hψ_re_cont
    hphiR_diff hphiR_deriv_cont hphiR_strictMono hphiR_A2 h_re_f_eq hWt_cont

private lemma omitted_lobe_mass_core (prob : FixedWeightProblem) {phi : ℝ → ℂ → ℂ}
    {b_disc C0 c R₂ C_gap κ_gap : ℝ} {g : ℝ → ℝ}
    (hb_pos : 0 < b_disc) (hb_le : b_disc ≤ virasoroBV) (hc0 : 0 < c)
    (hCgap : 0 ≤ C_gap)
    (hwf_tc : TestClass prob (c / 12) g)
    (ha_shift : prob.totalShift ≤ c / 12) (hM_pos : 0 < prob.cardyNorm (c / 12) g)
    (hψ_cont : ContinuousOn (psiTilde prob c g) (closedBall 0 (chartACAt b_disc c ^ 2)))
    (hdl_bd : deltaLobeAt prob b_disc c g ≤ C_gap * Real.exp (-κ_gap * c))
    (hnorm_bd : ∫ u in ((phi c (R₂ : ℂ)).re)..(chartACAt b_disc c ^ 2), ‖psiTilde prob c g (u : ℂ)‖ ≤
      (6 / 5 : ℝ) * C0 * Real.exp (-(5 / 6 : ℝ) * (phi c (R₂ : ℂ)).re))
    (hphiR_ge1 : 1 ≤ (phi c (R₂ : ℂ)).re)
    (hphiR_A2 : (phi c (R₂ : ℂ)).re ≤ chartACAt b_disc c ^ 2) :
    ∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (phi c (R₂ : ℂ)).re),
        |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g ≤
      C_gap * Real.exp (-κ_gap * c) +
        (6 / 5 : ℝ) * C0 * Real.exp (-(5 / 6 : ℝ) * (phi c (R₂ : ℂ)).re) := by
  set M := prob.cardyNorm (c / 12) g
  set φR := (phi c (R₂ : ℂ)).re
  set A2 := chartACAt b_disc c ^ 2
  set t_half : ℝ := c * (xiStar / 2) ^ 2 / 3
  set t_A2 : ℝ := virasoroDeltaChart c A2
  set t_lo : ℝ := virasoroDeltaChart c φR
  have hA2_pos : 0 < A2 := by rw [show A2 = 2 * b_disc ^ 2 * c ^ (2 / 3 : ℝ) from chartACAt_sq b_disc c hc0.le]; positivity
  have hA2_le_V : A2 ≤ virasoroAC c ^ 2 := by
    rw [show A2 = 2 * b_disc ^ 2 * c ^ (2 / 3 : ℝ) from chartACAt_sq b_disc c hc0.le,
      virasoroAC_sq c hc0.le]
    have hsq : b_disc ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ hb_pos.le hb_le 2
    have hc23 : 0 ≤ c ^ (2 / 3 : ℝ) := Real.rpow_nonneg hc0.le _
    nlinarith only [hsq, hc23]
  have ht_half_pos : 0 < t_half := by have := xiStar_pos; positivity
  have htA2_pos : 0 < t_A2 := virasoroDeltaChart_pos hc0 (by rw [abs_of_pos hA2_pos]; exact hA2_le_V)
  have hsA := virasoroDeltaChart_strictAnti hc0
  have h_A2_lo : t_A2 ≤ t_lo :=
    hsA.antitoneOn ⟨by linarith only [hphiR_ge1, hA2_pos, hA2_le_V], hphiR_A2.trans hA2_le_V⟩
      ⟨by linarith only [hA2_pos, hA2_le_V], hA2_le_V⟩ hphiR_A2
  have h_dm_abs_int : IntegrableOn (fun t => |g t| * prob.cardyV (c / 12) t / M) (Ioi 0) :=
    hwf_tc.int_cardy.div_const M
  have h_tail_bd : ∫ t in Ioc t_A2 t_lo, |g t| * prob.cardyV (c / 12) t / M ≤
      (6 / 5 : ℝ) * C0 * Real.exp (-(5 / 6 : ℝ) * φR) := by
    rw [← intervalIntegral.integral_of_le h_A2_lo]
    have heq_cov : ∫ t in t_A2..t_lo, |g t| * prob.cardyV (c / 12) t / M =
        ∫ u in φR..A2, |(psiTilde prob c g (u : ℂ)).re| := by
      have hu_A2 : ∀ u ∈ uIcc φR A2, |u| ≤ virasoroAC c ^ 2 := fun u hu => by
        rw [uIcc_of_le hphiR_A2] at hu
        exact abs_le.mpr ⟨by linarith only [hphiR_ge1, hA2_pos, hA2_le_V, hu.1], hu.2.trans hA2_le_V⟩
      have hψ_eq : ∫ u in φR..A2, |(psiTilde prob c g (u : ℂ)).re| =
          -(∫ u in φR..A2,
            (|g (virasoroDeltaChart c u)| * prob.cardyV (c / 12) (virasoroDeltaChart c u) / M) *
              deriv (virasoroDeltaChart c) u) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hA2u := hu_A2 u hu
        rw [psiTilde_re_ofReal prob hc0 hwf_tc hA2u]
        have hder_neg : deriv (virasoroDeltaChart c) u ≤ 0 := by
          have hder_le := virasoroDeltaChart_deriv_le hc0 (abs_le.mp hA2u)
          have hc13 := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)
          nlinarith only [hder_le, hc13, cStar_pos]
        have ht_pos := virasoroDeltaChart_pos hc0 hA2u
        have hV_nn := prob.cardyV_nonneg ha_shift ht_pos.le
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hM_pos, abs_of_nonneg (neg_nonneg.mpr hder_neg),
          abs_mul, abs_of_nonneg hV_nn]
        ring
      have hsub : ∫ u in φR..A2,
            (|g (virasoroDeltaChart c u)| * prob.cardyV (c / 12) (virasoroDeltaChart c u) / M) *
              deriv (virasoroDeltaChart c) u =
          ∫ t in t_lo..t_A2, |g t| * prob.cardyV (c / 12) t / M := by
        have hder : ∀ u ∈ uIcc φR A2,
            HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) u) u := fun u hu => by
          have hd := virasoroDeltaChart_hasDerivAt hc0 (hu_A2 u hu); exact hd.deriv ▸ hd
        have hc_der : ContinuousOn (deriv (virasoroDeltaChart c)) (uIcc φR A2) :=
          deltaChart_deriv_continuousOn hc0 hphiR_A2 fun u hu =>
            hu_A2 u (by rw [uIcc_of_le hphiR_A2]; exact hu)
        have h_dm_c : ContinuousOn (fun t => |g t| * prob.cardyV (c / 12) t / M) (Icc t_A2 t_lo) :=
          ((hwf_tc.cont.abs.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const M).mono
            fun t ht => htA2_pos.le.trans ht.1
        have himg_t : virasoroDeltaChart c '' uIcc φR A2 = Icc t_A2 t_lo := by
          rw [uIcc_of_le hphiR_A2]
          refine Subset.antisymm ?_ ?_
          · rintro t ⟨u, hu, rfl⟩
            exact ⟨hsA.antitoneOn ⟨by linarith only [hphiR_ge1, hA2_pos, hA2_le_V, hu.1], hu.2.trans hA2_le_V⟩
                ⟨by linarith only [hA2_pos, hA2_le_V], hA2_le_V⟩ hu.2,
              hsA.antitoneOn ⟨by linarith only [hphiR_ge1, hA2_pos, hA2_le_V], hphiR_A2.trans hA2_le_V⟩
                ⟨by linarith only [hphiR_ge1, hA2_pos, hA2_le_V, hu.1], hu.2.trans hA2_le_V⟩ hu.1⟩
          · intro t ht
            have hcΔ : ContinuousOn (virasoroDeltaChart c) (Icc φR A2) := fun u hu =>
              (virasoroDeltaChart_hasDerivAt hc0
                (abs_le.mpr ⟨by linarith only [hphiR_ge1, hA2_pos, hA2_le_V, hu.1], hu.2.trans hA2_le_V⟩)).continuousAt.continuousWithinAt
            exact intermediate_value_Icc' hphiR_A2 hcΔ ht
        exact intervalIntegral.integral_comp_mul_deriv' hder hc_der (himg_t.symm ▸ h_dm_c)
      rw [hψ_eq, hsub, intervalIntegral.integral_symm]
    rw [heq_cov]
    have hψ_on : ContinuousOn (fun u : ℝ => psiTilde prob c g (u : ℂ)) (Icc φR A2) :=
      hψ_cont.comp Complex.continuous_ofReal.continuousOn fun u hu =>
        mem_closedBall_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hphiR_ge1, hu.1])]
          exact hu.2)
    have hi_abs : IntervalIntegrable (fun u => |(psiTilde prob c g (u : ℂ)).re|) volume φR A2 :=
      (Complex.continuous_re.comp_continuousOn hψ_on).abs.intervalIntegrable_of_Icc hphiR_A2
    have hi_norm : IntervalIntegrable (fun u => ‖psiTilde prob c g (u : ℂ)‖) volume φR A2 :=
      (continuous_norm.comp_continuousOn hψ_on).intervalIntegrable_of_Icc hphiR_A2
    calc ∫ u in φR..A2, |(psiTilde prob c g (u : ℂ)).re|
        ≤ ∫ u in φR..A2, ‖psiTilde prob c g (u : ℂ)‖ :=
          intervalIntegral.integral_mono_on hphiR_A2 hi_abs hi_norm fun u _ => Complex.abs_re_le_norm _
      _ ≤ (6 / 5 : ℝ) * C0 * Real.exp (-(5 / 6 : ℝ) * φR) := hnorm_bd
  have hdl_eq : deltaLobeAt prob b_disc c g =
      ∫ t in Ioc 0 t_A2, |g t| * prob.cardyV (c / 12) t / M := by
    unfold deltaLobeAt
    rw [intervalIntegral.integral_of_le htA2_pos.le, MeasureTheory.integral_div]
    simp only [M]; ring
  rcases le_or_gt t_A2 t_half with hle | hlt
  · have hsub : Ioc t_half t_lo ⊆ Ioc t_A2 t_lo := Ioc_subset_Ioc_left hle
    have h1 := MeasureTheory.setIntegral_mono_set
      (h_dm_abs_int.mono_set (Ioc_subset_Ioi_self.trans' (Ioc_subset_Ioc_left htA2_pos.le)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        div_nonneg (mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_shift (htA2_pos.le.trans ht.1.le))) hM_pos.le)
      hsub.eventuallySubset
    have hgap_nn : 0 ≤ C_gap * Real.exp (-κ_gap * c) := mul_nonneg hCgap (Real.exp_pos _).le
    linarith only [h1, h_tail_bd, hgap_nn]
  · have h_head_bd : ∫ t in Ioc t_half t_A2, |g t| * prob.cardyV (c / 12) t / M ≤
        C_gap * Real.exp (-κ_gap * c) := by
      refine (MeasureTheory.setIntegral_mono_set (h_dm_abs_int.mono_set Ioc_subset_Ioi_self) ?_
        (Ioc_subset_Ioc_left ht_half_pos.le).eventuallySubset).trans (hdl_eq ▸ hdl_bd)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_shift ht.1.le)) hM_pos.le
    have h1_sub : Ioc t_half t_A2 ⊆ Ioi 0 := (Ioc_subset_Ioc_left ht_half_pos.le).trans Ioc_subset_Ioi_self
    have h2_sub : Ioc t_A2 t_lo ⊆ Ioi 0 := (Ioc_subset_Ioc_left htA2_pos.le).trans Ioc_subset_Ioi_self
    have hU : Ioc t_half t_A2 ∪ Ioc t_A2 t_lo = Ioc t_half t_lo := Ioc_union_Ioc_eq_Ioc hlt.le h_A2_lo
    have hadd := MeasureTheory.setIntegral_union
      (Ioc_disjoint_Ioc_of_le (le_rfl : t_A2 ≤ t_A2) : Disjoint (Ioc t_half t_A2) (Ioc t_A2 t_lo))
      measurableSet_Ioc (h_dm_abs_int.mono_set h1_sub) (h_dm_abs_int.mono_set h2_sub)
    rw [hU] at hadd
    linarith only [hadd, h_head_bd, h_tail_bd]

/-- General fixed-weight exponential bound on the omitted positive-lobe mass
`M⁻¹ ∫_{Ioc (c(ξ_*/2)²/3) (Δ_c(φ_c(R₂).re))} |g| V` over `RoscDiscData prob`
(`cts:rosc-uncond`, `ctu:five`). -/
lemma fixedWeight_omitted_lobe_mass (prob : FixedWeightProblem) (D : RoscDiscData prob)
    {phi : ℝ → ℂ → ℂ} :
    ∃ c_om C_gap κ_gap : ℝ, D.c_disc ≤ c_om ∧ 0 < C_gap ∧ 0 < κ_gap ∧
      ∀ {c T R₂ : ℝ} {g : ℝ → ℝ}, c_om ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        1 ≤ (phi c (R₂ : ℂ)).re →
        (phi c (R₂ : ℂ)).re ≤ chartACAt D.b_disc c ^ 2 →
        ∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (phi c (R₂ : ℂ)).re),
            |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g ≤
          C_gap * Real.exp (-κ_gap * c) +
            (6 / 5 : ℝ) * D.C0 * Real.exp (-(5 / 6 : ℝ) * (phi c (R₂ : ℂ)).re) := by
  obtain ⟨c_t, hct_disc, htail⟩ := D.pos_tail
  obtain ⟨c_g, C_g, κ_g, hcg_disc, hCg, hκg, hdl⟩ := D.deltaLobe_exp
  refine ⟨max c_t c_g, C_g, κ_g, hct_disc.trans (le_max_left _ _), hCg, hκg,
    fun {c T R₂ g} hc hwf hphiR_ge1 hphiR_A2 => ?_⟩
  have hc_t : c_t ≤ c := (le_max_left _ _).trans hc
  have hc_g : c_g ≤ c := (le_max_right _ _).trans hc
  have hc_disc : D.c_disc ≤ c := hct_disc.trans hc_t
  have hc0 : 0 < c := by linarith only [hc_disc, D.hc_10000]
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := D.cardyNorm_pos hc_disc hwf
  have hψ_cont : ContinuousOn (psiTilde prob c g) (closedBall 0 (chartACAt D.b_disc c ^ 2)) :=
    (D.analytic hc_disc hwf.1).continuousOn.mono (D.closedBall_subset_psiDom hc0)
  exact omitted_lobe_mass_core prob D.hb_pos D.hb_le hc0 hCg.le hwf.1 (D.totalShift_le hc_disc)
    hM_pos hψ_cont (hdl hc_g hwf) (htail hc_t hphiR_ge1 hphiR_A2 le_rfl hwf.1 hM_pos)
    hphiR_ge1 hphiR_A2

/-- Exponential bound on the omitted positive-lobe mass `M⁻¹ ∫_{Ioc (c(ξ_*/2)²/3) (Δ_c(φ_c(R₂).re))} |g| V`. -/
lemma virasoro_omitted_lobe_mass {c R₂ C_gap κ_gap : ℝ} {g : ℝ → ℝ}
    (hc_Q : virasoroCQEnv ≤ c) (hc_1000 : 1000 ≤ c) (_hR2_pos : 0 < R₂)
    (hCgap : 0 ≤ C_gap)
    (hwf_tc : TestClass virasoroProblem (c / 12) g)
    (ha_shift : virasoroProblem.totalShift ≤ c / 12) (hM_pos : 0 < virasoroProblem.cardyNorm (c / 12) g)
    (hdl_bd : virasoroDeltaLobe c g ≤ C_gap * Real.exp (-κ_gap * c))
    (hsig_nn : 0 ≤ virasoroSigma c) (hsig_half : virasoroSigma c ≤ 1 / 2)
    (hphiR_ge1 : 1 ≤ (virasoroPhi c (R₂ : ℂ)).re)
    (hphiR_A2 : (virasoroPhi c (R₂ : ℂ)).re ≤ virasoroAC c ^ 2) :
    ∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (virasoroPhi c (R₂ : ℂ)).re),
        |g t| * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g ≤
      C_gap * Real.exp (-κ_gap * c) +
        (6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * (virasoroPhi c (R₂ : ℂ)).re) := by
  have hc0 : 0 < c := by linarith only [hc_1000]
  have heq : psiTilde virasoroProblem c g = virasoroPsiTilde c g :=
    funext (psiTilde_virasoroProblem hc0.le g)
  have hAC : chartACAt virasoroBV c ^ 2 = virasoroAC c ^ 2 := by
    rw [chartACAt_sq virasoroBV c hc0.le, virasoroAC_sq c hc0.le]
  have hψ_cont : ContinuousOn (psiTilde virasoroProblem c g) (closedBall 0 (chartACAt virasoroBV c ^ 2)) := by
    rw [heq, hAC]
    exact (virasoroPsiTilde_analyticOnNhd hc_1000 hwf_tc).continuousOn.mono
      (virasoro_closedBall_subset_psiDom hc0)
  have hnorm_bd : ∫ u in ((virasoroPhi c (R₂ : ℂ)).re)..(chartACAt virasoroBV c ^ 2),
      ‖psiTilde virasoroProblem c g (u : ℂ)‖ ≤
      (6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * (virasoroPhi c (R₂ : ℂ)).re) := by
    rw [heq, hAC]
    exact virasoro_pos_real_norm_tail_le hc_Q hsig_nn hsig_half hphiR_ge1 hphiR_A2 le_rfl hwf_tc hM_pos
  have hdl_eq : deltaLobeAt virasoroProblem virasoroBV c g = virasoroDeltaLobe c g := by
    unfold deltaLobeAt virasoroDeltaLobe
    rw [hAC]
  exact omitted_lobe_mass_core virasoroProblem virasoroBV_pos le_rfl hc0 hCgap hwf_tc ha_shift
    hM_pos hψ_cont (hdl_eq ▸ hdl_bd) hnorm_bd hphiR_ge1 (hAC.symm ▸ hphiR_A2)

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_v1Weights_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_v1Weights_xp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_phi1_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_phi1_lipschitz

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_omitted_lobe_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_omitted_lobe_mass
