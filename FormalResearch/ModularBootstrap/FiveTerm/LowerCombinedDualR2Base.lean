module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualId
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeSigned
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedWindowExtra

/-!
# Helper Lemmas for Two-Circle Dual Pairing (`LowerCombinedDualR2Base`)

Provides modular building blocks for `LowerCombinedDualR2`:

* `lowerChart_mono_c1`: narrowing `virasoroC1` to `c₂ ∈ (0, virasoroC1]` preserves `LowerChart`;
* `virasoro_cauchy_airyUpE_bound`, `virasoro_X0_le_eta`: upper half-disc Cauchy bound against `airyUpE`;
* `virasoro_kedgeEps_unif_bound`: `O(√c' log(2/ε))` uniform bound on `K_edge^ε` and `K_{edge,1}^ε` for `x' ≥ ξ_*/2`;
* `virasoroV1C`, `virasoroB1C`, `virasoroB2C`, `virasoro_v1Weights_xp`: analytic `V₁/(1-e^{-4πx})²` and `3/(16πx)` weights near `ξ_*`;
* `virasoro_phi1_lipschitz`: Lipschitz continuity of `virasoroV1(x)/(1-e^{-4πx})²` on `[ξ_*, 2 ξ_*]`;
* `virasoro_outer_delta_lb`: `δ_τ ≤ τ(x) → ξ_* + δ_hi ≤ x` via `cumulN` continuity and monotonicity;
* `virasoro_window_dm_to_F`: change of variables `t = Δ_c(φ_c(x))` between `[Δ_c(φ_c(R)), Δ_c(φ_c(-R))]` and `[-R, R]`;
* `virasoro_omitted_lobe_mass`: exponential bound on `M⁻¹ ∫ |g| V` over `Ioc (c(ξ_*/2)²/3) (Δ_c(φ_c(R₂)))`.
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
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

private noncomputable def virasoroPhiR (c x : ℝ) : ℝ := (virasoroPhi c (x : ℂ)).re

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
  let F := lowerF virasoroProblem virasoroPhi c g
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
  have hψ_cont : ContinuousOn (psiTilde virasoroProblem c g) (sphere 0 R) := by
    have heq : psiTilde virasoroProblem c g = virasoroPsiTilde c g :=
      funext (psiTilde_virasoroProblem hc0.le g)
    rw [heq]
    refine (virasoroPsiTilde_analyticOnNhd hc_1000 hwf_tc).continuousOn.mono fun z hz => ?_
    refine virasoro_closedBall_subset_psiDom hc0 (mem_closedBall_zero_iff.mpr ?_)
    rw [mem_sphere_zero_iff_norm] at hz
    exact hz.le.trans hR_A2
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

/-! ### 3. Uniform `O(√c' log(2/ε))` bound for `K_edge^ε` and `K_{edge,1}^ε` on `[ξ_*/2, ∞)` -/

/-- Uniform pointwise bound `|virasoroKedgeEps c' ε x'|, |virasoroKedge1Eps c' ε x'| ≤ √(2 c'/3) (28 log(2/ε))`
for all `x' ≥ ξ_*/2` and `ε ∈ (0, 1/2)`. -/
lemma virasoro_kedgeEps_unif_bound {c' ε x' : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hx' : xiStar / 2 ≤ x') :
    |virasoroKedgeEps c' ε x'| ≤ √(2 * c' / 3) * (28 * Real.log (2 / ε)) ∧
    |virasoroKedge1Eps c' ε x'| ≤ √(2 * c' / 3) * (28 * Real.log (2 / ε)) := by
  have hpi := Real.pi_pos
  have hq4' : 1 / 4 ≤ (1 - Real.exp (-(4 * π * x'))) ^ 2 := by
    rw [show -(4 * π * x') = -4 * π * x' by ring]; exact one_sub_exp_sq_ge_quarter hx'
  have hinv_le1 : ∀ v : ℝ, ‖((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹‖ ≤ 1 := fun v => by
    rw [norm_inv]
    have hge1 : 1 ≤ ‖(1 : ℂ) - 2 * Complex.I * (v : ℂ)‖ := by
      rw [show (1 : ℂ) - 2 * Complex.I * (v : ℂ) = (1 : ℝ) + ((-2 * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_add_mul_I]
      exact Real.one_le_sqrt.mpr (by nlinarith)
    exact inv_le_one_of_one_le₀ hge1
  have hτ_bd : ∀ τ : ℝ, 0 ≤ τ →
      ‖kedgeEpsIntegrand c' ε x' (vT τ) * (vD τ : ℂ)‖ ≤
        4 * lowerWeps ε (Real.tanh (π * τ / 4)) := fun τ hτ => by
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · rw [vT_zero, show Real.tanh (π * 0 / 4) = 0 by simp]
      have hk0 : kedgeEpsIntegrand c' ε x' 0 = 0 := by
        unfold kedgeEpsIntegrand
        have hF'0 : edgeF' 0 = 0 := by unfold edgeF'; simp
        simp [hF'0]
      rw [hk0, zero_mul, norm_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · have hmt_n : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
          lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
      have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
        unfold edgeF'
        exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
      have hsub1 : (1 - Real.exp (-(4 * π * xT τ))) ^ 2 ≤ 1 := by
        have : 0 ≤ Real.exp (-(4 * π * xT τ)) := (Real.exp_pos _).le
        have : Real.exp (-(4 * π * xT τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos τ])
        nlinarith
      rw [kedgeEpsIntegrand_vT hτ_pos.le, norm_mul, norm_mul, norm_mul, norm_mul, hmt_n,
        show Complex.I * (thetaOut (Real.tanh (π * τ / 4)) : ℂ) =
          (thetaOut (Real.tanh (π * τ / 4)) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show Complex.I * ((c' * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) =
          ((c' * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_real, Real.norm_of_nonneg (vD_pos τ).le]
      have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
      have hfac : (1 - Real.exp (-(4 * π * xT τ))) ^ 2 / (1 - Real.exp (-(4 * π * x'))) ^ 2 *
          √(edgeF' (vT τ)) * vD τ ≤ 4 := by
        calc _ ≤ (1 / (1 / 4 : ℝ)) * 1 * 1 := mul_le_mul
              (mul_le_mul (div_le_div₀ zero_le_one hsub1 (by norm_num) hq4')
                (Real.sqrt_le_one.mpr hF'_le1) (Real.sqrt_nonneg _) (by norm_num))
              (vD_le_one τ) (vD_pos τ).le (by norm_num)
          _ = 4 := by norm_num
      nlinarith
  obtain ⟨hW_int, hW_le⟩ := lowerWeps_tanh_Ioi_bound hε
  obtain ⟨_, _, hcov0, hcov1⟩ := kedgeEps_integrable_and_tau_eq c' hε hx'
  have hk_bd : ∀ (H : ℝ → ℂ),
      (∀ τ : ℝ, 0 ≤ τ → ‖H τ‖ ≤ 4 * lowerWeps ε (Real.tanh (π * τ / 4))) →
      ContinuousOn H (Ici 0) →
      ‖∫ τ in Ioi (0 : ℝ), H τ‖ ≤ 28 * Real.log (2 / ε) := fun H hbd hHc => by
    have hHint : IntegrableOn H (Ioi 0) :=
      (hW_int.const_mul 4).mono' ((hHc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => hbd τ (mem_Ioi.mp hτ).le)
    calc ‖∫ τ in Ioi (0 : ℝ), H τ‖ ≤ ∫ τ in Ioi (0 : ℝ), ‖H τ‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), 4 * lowerWeps ε (Real.tanh (π * τ / 4)) :=
          integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => norm_nonneg _)
            (hW_int.const_mul 4) (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => hbd τ (mem_Ioi.mp hτ).le)
      _ = 4 * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4)) := MeasureTheory.integral_const_mul _ _
      _ ≤ 4 * (7 * Real.log (2 / ε)) := by gcongr
      _ = 28 * Real.log (2 / ε) := by ring
  refine ⟨?_, ?_⟩
  · unfold virasoroKedgeEps
    rw [hcov0, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hre_n : |(Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ τ in Ioi (0 : ℝ), kedgeEpsIntegrand c' ε x' (vT τ) * (vD τ : ℂ)).re| ≤
        28 * Real.log (2 / ε) := by
      calc _ ≤ ‖Complex.exp (Complex.I * (π : ℂ) / 4) *
            ∫ τ in Ioi (0 : ℝ), kedgeEpsIntegrand c' ε x' (vT τ) * (vD τ : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖∫ τ in Ioi (0 : ℝ), kedgeEpsIntegrand c' ε x' (vT τ) * (vD τ : ℂ)‖ := by
            rw [norm_mul, show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ 28 * Real.log (2 / ε) := hk_bd _ hτ_bd
            (((continuousOn_kedgeEpsIntegrand c' hε.1 x').comp continuous_vT.continuousOn
              fun τ hτ => vT_nonneg (mem_Ici.mp hτ)).mul
              (Complex.continuous_ofReal.comp continuous_vD).continuousOn)
    exact mul_le_mul_of_nonneg_left hre_n (Real.sqrt_nonneg _)
  · unfold virasoroKedge1Eps
    rw [hcov1, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbd1 : ∀ τ : ℝ, 0 ≤ τ → ‖kedgeEpsIntegrand c' ε x' (vT τ) *
          ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)‖ ≤
        4 * lowerWeps ε (Real.tanh (π * τ / 4)) := fun τ hτ => by
      rw [mul_assoc (kedgeEpsIntegrand c' ε x' (vT τ)), mul_comm _ (vD τ : ℂ), ← mul_assoc, norm_mul]
      exact (mul_le_mul (hτ_bd τ hτ) (hinv_le1 _) (norm_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq (mul_one _)
    have hc1 : ContinuousOn (fun τ : ℝ => ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹) (Ici 0) :=
      (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_vT))).continuousOn.inv₀
        fun τ _ => by intro h; have := congrArg Complex.re h; simp at this
    have hre_n : |(Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ τ in Ioi (0 : ℝ), kedgeEpsIntegrand c' ε x' (vT τ) *
            ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)).re| ≤
        28 * Real.log (2 / ε) := by
      calc _ ≤ ‖Complex.exp (Complex.I * (π : ℂ) / 4) *
            ∫ τ in Ioi (0 : ℝ), kedgeEpsIntegrand c' ε x' (vT τ) *
              ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖∫ τ in Ioi (0 : ℝ), kedgeEpsIntegrand c' ε x' (vT τ) *
              ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)‖ := by
            rw [norm_mul, show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ 28 * Real.log (2 / ε) := hk_bd _ hbd1
            ((((continuousOn_kedgeEpsIntegrand c' hε.1 x').comp continuous_vT.continuousOn
              fun τ hτ => vT_nonneg (mem_Ici.mp hτ)).mul hc1).mul
              (Complex.continuous_ofReal.comp continuous_vD).continuousOn)
    exact mul_le_mul_of_nonneg_left hre_n (Real.sqrt_nonneg _)

/-! ### 4. Holomorphic `V₁` weights via `virXPrime ∘ virPhiInv` -/

/-- Complexification of `virasoroV1`:
`3 / (16π z) * (1 - e^{-4π z})² - 2 e^{-4π z} (3 - 12π z) + e^{-8π z} (6 - 48π z)`. -/
def virasoroV1C (z : ℂ) : ℂ :=
  3 / (16 * (π : ℂ) * z) * (1 - Complex.exp (-4 * (π : ℂ) * z)) ^ 2 -
    2 * Complex.exp (-4 * (π : ℂ) * z) * (3 - 12 * (π : ℂ) * z) +
    Complex.exp (-8 * (π : ℂ) * z) * (6 - 48 * (π : ℂ) * z)

lemma virasoroV1C_ofReal (x : ℝ) : virasoroV1C (x : ℂ) = (virasoroV1 x : ℂ) := by
  unfold virasoroV1C virasoroV1
  have h4 : (-4 * (π : ℂ) * (x : ℂ)) = ((-4 * π * x : ℝ) : ℂ) := by push_cast; ring
  have h8 : (-8 * (π : ℂ) * (x : ℂ)) = ((-8 * π * x : ℝ) : ℂ) := by push_cast; ring
  rw [h4, h8, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  push_cast; ring

/-- Complex slit-weight `b₁C z := virasoroV1C z / (1 - e^{-4π z})²`. -/
def virasoroB1C (z : ℂ) : ℂ :=
  virasoroV1C z / (1 - Complex.exp (-4 * (π : ℂ) * z)) ^ 2

/-- Complex leading `K_{edge,1}` weight `b₂C z := 3 / (16π z)`. -/
def virasoroB2C (z : ℂ) : ℂ :=
  3 / (16 * (π : ℂ) * z)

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
      DifferentiableAt ℂ (fun a => virasoroB1C (virXPrime a)) z ∧
      DifferentiableAt ℂ (fun a => virasoroB2C (virXPrime a)) z := fun z hz => by
    obtain ⟨hxp_diff, hre, _, _⟩ := hspec z hz
    have hre_pos : 0 < (virXPrime z).re := lt_of_lt_of_le (half_pos xiStar_pos) hre
    have hxp_ne : virXPrime z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hq_ne : 1 - Complex.exp (-4 * (π : ℂ) * virXPrime z) ≠ 0 := by
      intro h0
      have heq : Complex.exp (-4 * (π : ℂ) * virXPrime z) = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖Complex.exp (-4 * (π : ℂ) * virXPrime z)‖ = 1 := by rw [heq, norm_one]
      rw [Complex.norm_exp, show (-4 * (π : ℂ) * virXPrime z).re = -4 * π * (virXPrime z).re by simp] at hn
      have hlt : -4 * π * (virXPrime z).re < 0 := by nlinarith [Real.pi_pos]
      linarith [Real.exp_lt_one_iff.mpr hlt]
    have hexp4 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-4 * (π : ℂ) * w)) (virXPrime z) :=
      (differentiableAt_id.const_mul (-4 * (π : ℂ))).cexp
    have hexp8 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-8 * (π : ℂ) * w)) (virXPrime z) :=
      (differentiableAt_id.const_mul (-8 * (π : ℂ))).cexp
    have hv1 : DifferentiableAt ℂ virasoroV1C (virXPrime z) := by
      unfold virasoroV1C
      have hterm1 : DifferentiableAt ℂ (fun w : ℂ =>
          3 / (16 * (π : ℂ) * w) * (1 - Complex.exp (-4 * (π : ℂ) * w)) ^ 2) (virXPrime z) :=
        ((differentiableAt_const _).div (differentiableAt_id.const_mul _)
          (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hxp_ne)).mul
          ((differentiableAt_const _ |>.sub hexp4).pow 2)
      have hterm2 : DifferentiableAt ℂ (fun w : ℂ =>
          2 * Complex.exp (-4 * (π : ℂ) * w) * (3 - 12 * (π : ℂ) * w)) (virXPrime z) :=
        ((differentiableAt_const _).mul hexp4).mul
          ((differentiableAt_const _).sub (differentiableAt_id.const_mul _))
      have hterm3 : DifferentiableAt ℂ (fun w : ℂ =>
          Complex.exp (-8 * (π : ℂ) * w) * (6 - 48 * (π : ℂ) * w)) (virXPrime z) :=
        hexp8.mul ((differentiableAt_const _).sub (differentiableAt_id.const_mul _))
      exact (hterm1.sub hterm2).add hterm3
    have hb1 : DifferentiableAt ℂ virasoroB1C (virXPrime z) :=
      hv1.div ((differentiableAt_const _ |>.sub hexp4).pow 2) (pow_ne_zero 2 hq_ne)
    have hb2 : DifferentiableAt ℂ virasoroB2C (virXPrime z) :=
      (differentiableAt_const _).div (differentiableAt_id.const_mul _)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hxp_ne)
    exact ⟨hb1.comp z hxp_diff, hb2.comp z hxp_diff⟩
  have h_cb_sub : closedBall (0 : ℂ) (r_xp / 2) ⊆ ball (0 : ℂ) r_xp :=
    closedBall_subset_ball (half_lt_self hr_xp)
  have hb1_cont : ContinuousOn (fun a => virasoroB1C (virXPrime a)) (closedBall 0 (r_xp / 2)) :=
    fun z hz => (hdiff_pts z (h_cb_sub hz)).1.continuousAt.continuousWithinAt
  have hb2_cont : ContinuousOn (fun a => virasoroB2C (virXPrime a)) (closedBall 0 (r_xp / 2)) :=
    fun z hz => (hdiff_pts z (h_cb_sub hz)).2.continuousAt.continuousWithinAt
  have hcomp : IsCompact (closedBall (0 : ℂ) (r_xp / 2)) := isCompact_closedBall 0 _
  have hne : (closedBall (0 : ℂ) (r_xp / 2)).Nonempty :=
    nonempty_closedBall.mpr (half_pos hr_xp).le
  obtain ⟨z1, _, hz1_max⟩ := hcomp.exists_isMaxOn hne hb1_cont.norm
  obtain ⟨z2, _, hz2_max⟩ := hcomp.exists_isMaxOn hne hb2_cont.norm
  refine ⟨r_xp, ‖virasoroB1C (virXPrime z1)‖, ‖virasoroB2C (virXPrime z2)‖,
    hr_xp, norm_nonneg _, norm_nonneg _, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, hre, _, hxi⟩ := hspec z hz
    exact ⟨(hdiff_pts z hz).1, (hdiff_pts z hz).2, hre, hxi⟩
  · intro z hz; exact ⟨hz1_max hz, hz2_max hz⟩
  · intro c x hc hnorm him_inv him_phi
    have hc0 : 0 < c := by linarith
    set a : ℝ := (virPhiInv c (x : ℂ)).re
    have ha_c : (a : ℂ) = virPhiInv c (x : ℂ) := Complex.ext rfl him_inv.symm
    have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) r_xp := by rwa [mem_ball_zero_iff, ha_c]
    obtain ⟨_, hre_ge, hconj, hxi⟩ := hspec (a : ℂ) ha_ball
    have hx_im : (virXPrime (a : ℂ)).im = 0 := by
      have h1 := hconj; rw [Complex.conj_ofReal] at h1
      exact Complex.conj_eq_iff_im.mp h1.symm
    have hx_pos : 0 < (virXPrime (a : ℂ)).re := lt_of_lt_of_le (half_pos xiStar_pos) hre_ge
    set ut : ℝ := (virasoroPhi c (x : ℂ)).re
    have hut_c : (ut : ℂ) = virasoroPhi c (x : ℂ) := Complex.ext rfl him_phi.symm
    have hmul : (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * (a : ℂ) =
        (ut : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
      rw [ha_c]; unfold virPhiInv; rw [← hut_c]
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
    have hx_eq : (virXPrime (virPhiInv c (x : ℂ))).re = √(3 * virasoroDeltaChart c ut / c) := by
      rw [← ha_c]
      have hΔ : virasoroDeltaChart c ut = c * (virasoroXiChartC c (ut : ℂ)).re := rfl
      have h3 : 3 * virasoroDeltaChart c ut / c = ((virXPrime (a : ℂ)).re) ^ 2 := by
        rw [hΔ, ← hxi_re]; field_simp [hc0.ne']
      rw [h3, Real.sqrt_sq hx_pos.le]
    have hxp_c : virXPrime (virPhiInv c (x : ℂ)) =
        (((√(3 * virasoroDeltaChart c ut / c) : ℝ) : ℂ)) := by
      have h1 : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx_im
      rw [← ha_c] at hx_eq
      rw [← ha_c, h1, hx_eq]
    set xr := √(3 * virasoroDeltaChart c ut / c)
    have hb1_r : virasoroB1C (virXPrime (virPhiInv c (x : ℂ))) =
        ((virasoroV1 xr / (1 - Real.exp (-4 * π * xr)) ^ 2 : ℝ) : ℂ) := by
      rw [hxp_c]; unfold virasoroB1C; rw [virasoroV1C_ofReal]
      have h4 : (-4 * (π : ℂ) * (xr : ℂ)) = ((-4 * π * xr : ℝ) : ℂ) := by push_cast; ring
      rw [h4, ← Complex.ofReal_exp]; push_cast; ring
    have hb2_r : virasoroB2C (virXPrime (virPhiInv c (x : ℂ))) =
        ((3 / (16 * π * xr) : ℝ) : ℂ) := by
      rw [hxp_c]; unfold virasoroB2C; push_cast; ring
    refine ⟨ha_c ▸ hx_im, hx_eq, ?_, ?_, ?_, ?_⟩
    · rw [hb1_r, Complex.ofReal_im]
    · rw [hb2_r, Complex.ofReal_im]
    · rw [hb1_r, Complex.ofReal_re]
    · rw [hb2_r, Complex.ofReal_re]

/-! ### 5. Lipschitz bound for `V₁(x) / (1 - e^{-4πx})²` on `[ξ_*, 2 ξ_*]` -/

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

/-- Lipschitz bound `|virasoroV1(x)/(1-e^{-4πx})² - virasoroV1(ξ_*)/(1-e^{-4πξ_*})²| ≤ L |x - ξ_*|`
for `x ∈ [ξ_*, 2 ξ_*]`. -/
lemma virasoro_phi1_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {x : ℝ}, xiStar ≤ x → x ≤ 2 * xiStar →
      |virasoroV1 x / (1 - Real.exp (-4 * π * x)) ^ 2 -
          virasoroV1 xiStar / (1 - Real.exp (-4 * π * xiStar)) ^ 2| ≤ L * (x - xiStar) := by
  have hxi := xiStar_pos
  have hpi := Real.pi_pos
  let L_num : ℝ := 2 * (4 * π * (3 + 12 * π * (2 * xiStar)) + 12 * π) +
    (8 * π * (6 + 48 * π * (2 * xiStar)) + 48 * π)
  let M_num : ℝ := 2 * (3 + 12 * π * (2 * xiStar)) + (6 + 48 * π * (2 * xiStar))
  let L_tot : ℝ := 3 / (16 * π * xiStar ^ 2) + 16 * (L_num + 8 * π * M_num)
  refine ⟨L_tot, by dsimp [L_tot, L_num, M_num]; positivity, fun {x} hx_lo hx_hi => ?_⟩
  let num : ℝ → ℝ := fun y =>
    -2 * Real.exp (-4 * π * y) * (3 - 12 * π * y) + Real.exp (-8 * π * y) * (6 - 48 * π * y)
  let den : ℝ → ℝ := fun y => (1 - Real.exp (-4 * π * y)) ^ 2
  have h_split : ∀ y : ℝ, xiStar ≤ y →
      virasoroV1 y / den y = 3 / (16 * π * y) + num y / den y := fun y hy => by
    have hq4 : 1 / 4 ≤ den y := one_sub_exp_sq_ge_quarter (by linarith only [hy, hxi])
    have hden_ne : den y ≠ 0 := by linarith only [hq4]
    have hv1_eq : virasoroV1 y = 3 / (16 * π * y) * den y + num y := by
      unfold virasoroV1; dsimp [num, den]; ring
    rw [hv1_eq, add_div, mul_div_cancel_right₀ _ hden_ne]
  rw [h_split x hx_lo, h_split xiStar le_rfl]
  have h_inv_bd : |3 / (16 * π * x) - 3 / (16 * π * xiStar)| ≤
      (3 / (16 * π * xiStar ^ 2)) * (x - xiStar) := by
    have hx0 : 0 < x := by linarith
    have h1 : 3 / (16 * π * x) - 3 / (16 * π * xiStar) =
        -(3 * (x - xiStar) / (16 * π * x * xiStar)) := by
      field_simp [hx0.ne', hxi.ne', hpi.ne']; ring
    rw [h1, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_three (sub_nonneg.mpr hx_lo)) (by positivity))]
    calc 3 * (x - xiStar) / (16 * π * x * xiStar)
        ≤ 3 * (x - xiStar) / (16 * π * xiStar * xiStar) := by gcongr
      _ = (3 / (16 * π * xiStar ^ 2)) * (x - xiStar) := by ring
  have he4_bd : |Real.exp (-4 * π * x) - Real.exp (-4 * π * xiStar)| ≤ 4 * π * (x - xiStar) := by
    have h1 := abs_exp_neg_mul_sub_le (by positivity : 0 ≤ 4 * π) (by linarith : 0 ≤ x) hxi.le
    rw [abs_of_nonneg (sub_nonneg.mpr hx_lo)] at h1
    simpa only [neg_mul] using h1
  have he8_bd : |Real.exp (-8 * π * x) - Real.exp (-8 * π * xiStar)| ≤ 8 * π * (x - xiStar) := by
    have h1 := abs_exp_neg_mul_sub_le (by positivity : 0 ≤ 8 * π) (by linarith : 0 ≤ x) hxi.le
    rw [abs_of_nonneg (sub_nonneg.mpr hx_lo)] at h1
    simpa only [neg_mul] using h1
  have he4_le1 : ∀ y, 0 ≤ y → Real.exp (-4 * π * y) ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith)
  have he8_le1 : ∀ y, 0 ≤ y → Real.exp (-8 * π * y) ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hnum_diff : |num x - num xiStar| ≤ L_num * (x - xiStar) := by
    have hA : |(-2 * Real.exp (-4 * π * x) * (3 - 12 * π * x)) -
        (-2 * Real.exp (-4 * π * xiStar) * (3 - 12 * π * xiStar))| ≤
        2 * (4 * π * (3 + 12 * π * (2 * xiStar)) + 12 * π) * (x - xiStar) := by
      have hid : (-2 * Real.exp (-4 * π * x) * (3 - 12 * π * x)) -
          (-2 * Real.exp (-4 * π * xiStar) * (3 - 12 * π * xiStar)) =
          (-2) * ((Real.exp (-4 * π * x) - Real.exp (-4 * π * xiStar)) * (3 - 12 * π * xiStar) +
            Real.exp (-4 * π * x) * (-12 * π * (x - xiStar))) := by ring
      rw [hid, abs_mul, abs_neg, abs_two]
      have h312 : |3 - 12 * π * xiStar| ≤ 3 + 12 * π * (2 * xiStar) :=
        (abs_sub _ _).trans (by rw [abs_of_pos zero_lt_three, abs_of_nonneg (by positivity)]; nlinarith)
      calc 2 * |(Real.exp (-4 * π * x) - Real.exp (-4 * π * xiStar)) * (3 - 12 * π * xiStar) +
            Real.exp (-4 * π * x) * (-12 * π * (x - xiStar))|
          ≤ 2 * (|Real.exp (-4 * π * x) - Real.exp (-4 * π * xiStar)| * |3 - 12 * π * xiStar| +
              |Real.exp (-4 * π * x)| * |-12 * π * (x - xiStar)|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 2 * (4 * π * (x - xiStar) * (3 + 12 * π * (2 * xiStar)) +
              1 * (12 * π * (x - xiStar))) := by
            gcongr
            · rw [abs_of_pos (Real.exp_pos _)]; exact he4_le1 x (by linarith)
            · rw [show (-12 * π * (x - xiStar)) = -(12 * π * (x - xiStar)) by ring,
                abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx_lo))]
        _ = 2 * (4 * π * (3 + 12 * π * (2 * xiStar)) + 12 * π) * (x - xiStar) := by ring
    have hB : |(Real.exp (-8 * π * x) * (6 - 48 * π * x)) -
        (Real.exp (-8 * π * xiStar) * (6 - 48 * π * xiStar))| ≤
        (8 * π * (6 + 48 * π * (2 * xiStar)) + 48 * π) * (x - xiStar) := by
      have hid : (Real.exp (-8 * π * x) * (6 - 48 * π * x)) -
          (Real.exp (-8 * π * xiStar) * (6 - 48 * π * xiStar)) =
          (Real.exp (-8 * π * x) - Real.exp (-8 * π * xiStar)) * (6 - 48 * π * xiStar) +
            Real.exp (-8 * π * x) * (-48 * π * (x - xiStar)) := by ring
      rw [hid]
      have h648 : |6 - 48 * π * xiStar| ≤ 6 + 48 * π * (2 * xiStar) :=
        (abs_sub _ _).trans (by rw [abs_of_pos (by norm_num), abs_of_nonneg (by positivity)]; nlinarith)
      calc |(Real.exp (-8 * π * x) - Real.exp (-8 * π * xiStar)) * (6 - 48 * π * xiStar) +
            Real.exp (-8 * π * x) * (-48 * π * (x - xiStar))|
          ≤ |Real.exp (-8 * π * x) - Real.exp (-8 * π * xiStar)| * |6 - 48 * π * xiStar| +
              |Real.exp (-8 * π * x)| * |-48 * π * (x - xiStar)| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 8 * π * (x - xiStar) * (6 + 48 * π * (2 * xiStar)) + 1 * (48 * π * (x - xiStar)) := by
            gcongr
            · rw [abs_of_pos (Real.exp_pos _)]; exact he8_le1 x (by linarith)
            · rw [show (-48 * π * (x - xiStar)) = -(48 * π * (x - xiStar)) by ring,
                abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx_lo))]
        _ = (8 * π * (6 + 48 * π * (2 * xiStar)) + 48 * π) * (x - xiStar) := by ring
    dsimp [num, L_num]
    calc |(-2 * Real.exp (-4 * π * x) * (3 - 12 * π * x) + Real.exp (-8 * π * x) * (6 - 48 * π * x)) -
          (-2 * Real.exp (-4 * π * xiStar) * (3 - 12 * π * xiStar) + Real.exp (-8 * π * xiStar) * (6 - 48 * π * xiStar))|
        = |((-2 * Real.exp (-4 * π * x) * (3 - 12 * π * x)) - (-2 * Real.exp (-4 * π * xiStar) * (3 - 12 * π * xiStar))) +
            ((Real.exp (-8 * π * x) * (6 - 48 * π * x)) - (Real.exp (-8 * π * xiStar) * (6 - 48 * π * xiStar)))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hA hB |>.trans_eq (by ring))
  have hnum0 : |num xiStar| ≤ M_num := by
    dsimp [num, M_num]
    have h3 : |3 - 12 * π * xiStar| ≤ 3 + 12 * π * (2 * xiStar) :=
      (abs_sub _ _).trans (by rw [abs_of_pos zero_lt_three, abs_of_nonneg (by positivity)]; nlinarith)
    have h6 : |6 - 48 * π * xiStar| ≤ 6 + 48 * π * (2 * xiStar) :=
      (abs_sub _ _).trans (by rw [abs_of_pos (by norm_num), abs_of_nonneg (by positivity)]; nlinarith)
    calc |-2 * Real.exp (-4 * π * xiStar) * (3 - 12 * π * xiStar) + Real.exp (-8 * π * xiStar) * (6 - 48 * π * xiStar)|
        ≤ 2 * |Real.exp (-4 * π * xiStar)| * |3 - 12 * π * xiStar| +
            |Real.exp (-8 * π * xiStar)| * |6 - 48 * π * xiStar| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
          rw [abs_mul, abs_mul, abs_neg, abs_two]
      _ ≤ 2 * 1 * (3 + 12 * π * (2 * xiStar)) + 1 * (6 + 48 * π * (2 * xiStar)) := by
          gcongr; exact (abs_of_pos (Real.exp_pos _)).le.trans (he4_le1 xiStar hxi.le)
          exact (abs_of_pos (Real.exp_pos _)).le.trans (he8_le1 xiStar hxi.le)
      _ = 2 * (3 + 12 * π * (2 * xiStar)) + (6 + 48 * π * (2 * xiStar)) := by ring
  have hden_diff : |den x - den xiStar| ≤ 8 * π * (x - xiStar) := by
    have hq_sum : |(1 - Real.exp (-4 * π * x)) + (1 - Real.exp (-4 * π * xiStar))| ≤ 2 := by
      have h1 : 0 ≤ 1 - Real.exp (-4 * π * x) := sub_nonneg.mpr (he4_le1 x (by linarith))
      have h2 : 0 ≤ 1 - Real.exp (-4 * π * xiStar) := sub_nonneg.mpr (he4_le1 xiStar hxi.le)
      have h1' : 1 - Real.exp (-4 * π * x) ≤ 1 := by linarith [Real.exp_pos (-4 * π * x)]
      have h2' : 1 - Real.exp (-4 * π * xiStar) ≤ 1 := by linarith [Real.exp_pos (-4 * π * xiStar)]
      rw [abs_of_nonneg (by linarith)]; linarith
    have hid : den x - den xiStar =
        ((1 - Real.exp (-4 * π * x)) + (1 - Real.exp (-4 * π * xiStar))) *
          (Real.exp (-4 * π * xiStar) - Real.exp (-4 * π * x)) := by dsimp [den]; ring
    rw [hid, abs_mul, abs_sub_comm (Real.exp (-4 * π * xiStar))]
    calc |(1 - Real.exp (-4 * π * x)) + (1 - Real.exp (-4 * π * xiStar))| *
          |Real.exp (-4 * π * x) - Real.exp (-4 * π * xiStar)|
        ≤ 2 * (4 * π * (x - xiStar)) := mul_le_mul hq_sum he4_bd (abs_nonneg _) zero_le_two
      _ = 8 * π * (x - xiStar) := by ring
  have hden_x : 1 / 4 ≤ den x := one_sub_exp_sq_ge_quarter (by linarith)
  have hden_xi : 1 / 4 ≤ den xiStar := one_sub_exp_sq_ge_quarter (by linarith)
  have hden_xi_le1 : den xiStar ≤ 1 := by
    have h1 : 0 ≤ 1 - Real.exp (-4 * π * xiStar) := sub_nonneg.mpr (he4_le1 xiStar hxi.le)
    have h2 : 1 - Real.exp (-4 * π * xiStar) ≤ 1 := by linarith [Real.exp_pos (-4 * π * xiStar)]
    dsimp [den]; nlinarith
  have hquot_bd : |num x / den x - num xiStar / den xiStar| ≤ 16 * (L_num + 8 * π * M_num) * (x - xiStar) := by
    have hdx_pos : 0 < den x := by linarith only [hden_x]
    have hd0_pos : 0 < den xiStar := by linarith only [hden_xi]
    have hid : num x / den x - num xiStar / den xiStar =
        ((num x - num xiStar) * den xiStar + num xiStar * (den xiStar - den x)) / (den x * den xiStar) := by
      field_simp [hdx_pos.ne', hd0_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hdx_pos hd0_pos)]
    have hnum_top : |(num x - num xiStar) * den xiStar + num xiStar * (den xiStar - den x)| ≤
        (L_num + 8 * π * M_num) * (x - xiStar) := by
      calc _ ≤ |num x - num xiStar| * |den xiStar| + |num xiStar| * |den x - den xiStar| := by
            rw [abs_sub_comm (den x) (den xiStar)]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ L_num * (x - xiStar) * 1 + M_num * (8 * π * (x - xiStar)) := by
            gcongr; rwa [abs_of_nonneg (by linarith)]
        _ = (L_num + 8 * π * M_num) * (x - xiStar) := by ring
    calc |(num x - num xiStar) * den xiStar + num xiStar * (den xiStar - den x)| / (den x * den xiStar)
        ≤ (L_num + 8 * π * M_num) * (x - xiStar) / ((1 / 4) * (1 / 4)) :=
          div_le_div₀ (by positivity [sub_nonneg.mpr hx_lo]) hnum_top (by norm_num) (mul_le_mul hden_x hden_xi (by norm_num) (by linarith))
      _ = 16 * (L_num + 8 * π * M_num) * (x - xiStar) := by ring
  calc |(3 / (16 * π * x) + num x / den x) - (3 / (16 * π * xiStar) + num xiStar / den xiStar)|
      = |(3 / (16 * π * x) - 3 / (16 * π * xiStar)) + (num x / den x - num xiStar / den xiStar)| := by ring_nf
    _ ≤ |3 / (16 * π * x) - 3 / (16 * π * xiStar)| + |num x / den x - num xiStar / den xiStar| := abs_add_le _ _
    _ ≤ (3 / (16 * π * xiStar ^ 2)) * (x - xiStar) + 16 * (L_num + 8 * π * M_num) * (x - xiStar) :=
        add_le_add h_inv_bd hquot_bd
    _ = L_tot * (x - xiStar) := by dsimp [L_tot]; ring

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
        W_t (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re) := by
  have hc0 : 0 < c := by linarith only [hc_1000]
  have hsA := virasoroDeltaChart_strictAnti hc0
  have himg_x : virasoroPhiR c '' uIcc (-R) R = Icc (virasoroPhiR c (-R)) (virasoroPhiR c R) := by
    rw [uIcc_of_le (by linarith only [hR0])]
    have hmono := hphiR_strictMono.monotoneOn
    refine Subset.antisymm ?_ ?_
    · rintro ut ⟨x, hx, rfl⟩
      exact ⟨hmono ⟨le_rfl, by linarith only [hR0]⟩ hx hx.1, hmono hx ⟨by linarith only [hR0], le_rfl⟩ hx.2⟩
    · intro ut hut
      exact intermediate_value_Icc (by linarith only [hR0])
        (fun x hx => (hphiR_diff x hx).continuousAt.continuousWithinAt) hut
  have hphi_negR_le_R : virasoroPhiR c (-R) ≤ virasoroPhiR c R :=
    hphiR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩ ⟨by linarith only [hR0], le_rfl⟩ (by linarith only [hR0])
  have hphi_A2 : ∀ ut ∈ Icc (virasoroPhiR c (-R)) (virasoroPhiR c R), |ut| ≤ virasoroAC c ^ 2 := fun ut hut => by
    rw [← himg_x, uIcc_of_le (by linarith only [hR0])] at hut
    rcases hut with ⟨x, hx, rfl⟩
    exact hphiR_A2 x hx
  have hΔ_img : virasoroDeltaChart c '' uIcc (virasoroPhiR c (-R)) (virasoroPhiR c R) =
      Icc (virasoroDeltaChart c (virasoroPhiR c R)) (virasoroDeltaChart c (virasoroPhiR c (-R))) := by
    rw [uIcc_of_le hphi_negR_le_R]
    refine Subset.antisymm ?_ ?_
    · rintro t ⟨ut, hut, rfl⟩
      exact ⟨hsA.antitoneOn (abs_le.mp (hphi_A2 ut hut)) (abs_le.mp (hphi_A2 _ ⟨hphi_negR_le_R, le_rfl⟩)) hut.2,
        hsA.antitoneOn (abs_le.mp (hphi_A2 _ ⟨le_rfl, hphi_negR_le_R⟩)) (abs_le.mp (hphi_A2 ut hut)) hut.1⟩
    · intro t ht
      have hcΔ : ContinuousOn (virasoroDeltaChart c) (Icc (virasoroPhiR c (-R)) (virasoroPhiR c R)) := fun ut hut =>
        (virasoroDeltaChart_hasDerivAt hc0 (hphi_A2 ut hut)).continuousAt.continuousWithinAt
      exact intermediate_value_Icc' hphi_negR_le_R hcΔ ht
  have h_dm_cont : ContinuousOn (fun t =>
        (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) * W_t t)
      (Icc (virasoroDeltaChart c (virasoroPhiR c R)) (virasoroDeltaChart c (virasoroPhiR c (-R)))) := by
    have hΔR_pos : 0 < virasoroDeltaChart c (virasoroPhiR c R) :=
      virasoroDeltaChart_pos hc0 (hphi_A2 _ ⟨hphi_negR_le_R, le_rfl⟩)
    have hdm_c : ContinuousOn (fun t =>
          g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g)
        (Icc (virasoroDeltaChart c (virasoroPhiR c R)) (virasoroDeltaChart c (virasoroPhiR c (-R)))) :=
      ((hg_tc.cont.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).div_const _).mono
        fun t ht => hΔR_pos.le.trans ht.1
    exact hdm_c.mul hWt_cont
  have h1 : ∫ x in (-R)..R, (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).re *
        W_t (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re) =
      ∫ ut in (virasoroPhiR c (-R))..(virasoroPhiR c R),
        (psiTilde virasoroProblem c g (ut : ℂ)).re * W_t (virasoroDeltaChart c ut) := by
    have hfn : EqOn (fun x : ℝ => (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).re *
          W_t (virasoroDeltaChart c (virasoroPhi c (x : ℂ)).re))
        (fun x : ℝ => ((psiTilde virasoroProblem c g ((virasoroPhiR c x : ℝ) : ℂ)).re *
          W_t (virasoroDeltaChart c (virasoroPhiR c x))) * (deriv (virasoroPhi c) (x : ℂ)).re)
        (uIcc (-R) R) := by
      intro x hx
      rw [uIcc_of_le (by linarith only [hR0])] at hx
      dsimp only
      rw [h_re_f_eq x hx]; dsimp [virasoroPhiR]; ring
    have hcw : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re *
          W_t (virasoroDeltaChart c ut)) (virasoroPhiR c '' uIcc (-R) R) := by
      rw [himg_x]
      have hcΔ : ContinuousOn (virasoroDeltaChart c) (Icc (virasoroPhiR c (-R)) (virasoroPhiR c R)) := fun ut hut =>
        (virasoroDeltaChart_hasDerivAt hc0 (hphi_A2 ut hut)).continuousAt.continuousWithinAt
      have hmaps : MapsTo (virasoroDeltaChart c) (Icc (virasoroPhiR c (-R)) (virasoroPhiR c R))
          (Icc (virasoroDeltaChart c (virasoroPhiR c R)) (virasoroDeltaChart c (virasoroPhiR c (-R)))) := fun ut hut =>
        ⟨hsA.antitoneOn (abs_le.mp (hphi_A2 ut hut)) (abs_le.mp (hphi_A2 _ ⟨hphi_negR_le_R, le_rfl⟩)) hut.2,
          hsA.antitoneOn (abs_le.mp (hphi_A2 _ ⟨le_rfl, hphi_negR_le_R⟩)) (abs_le.mp (hphi_A2 ut hut)) hut.1⟩
      exact (hψ_re_cont.mono fun ut hut => abs_le.mp (hphi_A2 ut hut)).mul (hWt_cont.comp hcΔ hmaps)
    rw [intervalIntegral.integral_congr hfn]
    refine intervalIntegral.integral_comp_mul_deriv'
      (fun x hx => hphiR_diff x (by rwa [uIcc_of_le (by linarith only [hR0])] at hx))
      (hphiR_deriv_cont.mono (by rw [uIcc_of_le (by linarith only [hR0])])) hcw
  have h2 : ∫ ut in (virasoroPhiR c (-R))..(virasoroPhiR c R),
        (psiTilde virasoroProblem c g (ut : ℂ)).re * W_t (virasoroDeltaChart c ut) =
      -(∫ ut in (virasoroPhiR c (-R))..(virasoroPhiR c R),
        ((g (virasoroDeltaChart c ut) * virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c ut) /
          virasoroProblem.cardyNorm (c / 12) g) * W_t (virasoroDeltaChart c ut)) *
          deriv (virasoroDeltaChart c) ut) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ut hut => ?_
    rw [uIcc_of_le hphi_negR_le_R] at hut
    rw [psiTilde_re_ofReal virasoroProblem hc0 hg_tc (hphi_A2 ut hut)]; ring
  have h3 : ∫ ut in (virasoroPhiR c (-R))..(virasoroPhiR c R),
        ((g (virasoroDeltaChart c ut) * virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c ut) /
          virasoroProblem.cardyNorm (c / 12) g) * W_t (virasoroDeltaChart c ut)) *
          deriv (virasoroDeltaChart c) ut =
      ∫ t in (virasoroDeltaChart c (virasoroPhiR c (-R)))..(virasoroDeltaChart c (virasoroPhiR c R)),
        (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) * W_t t := by
    have hder : ∀ ut ∈ uIcc (virasoroPhiR c (-R)) (virasoroPhiR c R),
        HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) ut) ut := fun ut hut => by
      rw [uIcc_of_le hphi_negR_le_R] at hut
      have hd := virasoroDeltaChart_hasDerivAt hc0 (hphi_A2 ut hut)
      exact hd.deriv ▸ hd
    have hc_der : ContinuousOn (deriv (virasoroDeltaChart c)) (uIcc (virasoroPhiR c (-R)) (virasoroPhiR c R)) :=
      deltaChart_deriv_continuousOn hc0 hphi_negR_le_R fun ut hut => hphi_A2 ut hut
    exact intervalIntegral.integral_comp_mul_deriv' hder hc_der (hΔ_img.symm ▸ h_dm_cont)
  rw [h1, h2, h3, ← intervalIntegral.integral_symm]; rfl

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
  set M := virasoroProblem.cardyNorm (c / 12) g
  set φR := (virasoroPhi c (R₂ : ℂ)).re
  set t_half : ℝ := c * (xiStar / 2) ^ 2 / 3
  set t_A2 : ℝ := virasoroDeltaChart c (virasoroAC c ^ 2)
  set t_lo : ℝ := virasoroDeltaChart c φR
  have hA2_pos : 0 < virasoroAC c ^ 2 := by rw [virasoroAC_sq c hc0.le]; have := virasoroBV_pos; positivity
  have ht_half_pos : 0 < t_half := by have := xiStar_pos; positivity
  have htA2_pos : 0 < t_A2 := virasoroDeltaChart_pos hc0 (by rw [abs_of_pos hA2_pos])
  have hsA := virasoroDeltaChart_strictAnti hc0
  have h_A2_lo : t_A2 ≤ t_lo :=
    hsA.antitoneOn ⟨by linarith only [hphiR_ge1, hA2_pos], hphiR_A2⟩
      ⟨by linarith only [hA2_pos], le_rfl⟩ hphiR_A2
  have h_dm_abs_int : IntegrableOn (fun t => |g t| * virasoroProblem.cardyV (c / 12) t / M) (Ioi 0) :=
    hwf_tc.int_cardy.div_const M
  have h_tail_bd : ∫ t in Ioc t_A2 t_lo, |g t| * virasoroProblem.cardyV (c / 12) t / M ≤
      (6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * φR) := by
    rw [← intervalIntegral.integral_of_le h_A2_lo]
    have heq_cov : ∫ t in t_A2..t_lo, |g t| * virasoroProblem.cardyV (c / 12) t / M =
        ∫ u in φR..(virasoroAC c ^ 2), |(virasoroPsiTilde c g (u : ℂ)).re| := by
      have hu_A2 : ∀ u ∈ uIcc φR (virasoroAC c ^ 2), |u| ≤ virasoroAC c ^ 2 := fun u hu => by
        rw [uIcc_of_le hphiR_A2] at hu; exact abs_le.mpr ⟨by linarith only [hphiR_ge1, hA2_pos, hu.1], hu.2⟩
      have hψ_eq : ∫ u in φR..(virasoroAC c ^ 2), |(virasoroPsiTilde c g (u : ℂ)).re| =
          -(∫ u in φR..(virasoroAC c ^ 2),
            (|g (virasoroDeltaChart c u)| * virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c u) / M) *
              deriv (virasoroDeltaChart c) u) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hA2u := hu_A2 u hu
        rw [virasoroPsiTilde_re_ofReal hc0 hwf_tc hA2u]
        have hder_neg : deriv (virasoroDeltaChart c) u ≤ 0 := by
          have hder_le := virasoroDeltaChart_deriv_le hc0 (abs_le.mp hA2u)
          have hc13 := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)
          nlinarith only [hder_le, hc13, cStar_pos]
        have ht_pos := virasoroDeltaChart_pos hc0 hA2u
        have hV_nn := virasoroProblem.cardyV_nonneg ha_shift ht_pos.le
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hM_pos, abs_of_nonneg (neg_nonneg.mpr hder_neg),
          abs_mul, abs_of_nonneg hV_nn]
        ring
      have hsub : ∫ u in φR..(virasoroAC c ^ 2),
            (|g (virasoroDeltaChart c u)| * virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c u) / M) *
              deriv (virasoroDeltaChart c) u =
          ∫ t in t_lo..t_A2, |g t| * virasoroProblem.cardyV (c / 12) t / M := by
        have hder : ∀ u ∈ uIcc φR (virasoroAC c ^ 2),
            HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) u) u := fun u hu => by
          have hd := virasoroDeltaChart_hasDerivAt hc0 (hu_A2 u hu); exact hd.deriv ▸ hd
        have hc_der : ContinuousOn (deriv (virasoroDeltaChart c)) (uIcc φR (virasoroAC c ^ 2)) :=
          deltaChart_deriv_continuousOn hc0 hphiR_A2 fun u hu => hu_A2 u (by rw [uIcc_of_le hphiR_A2]; exact hu)
        have h_dm_c : ContinuousOn (fun t => |g t| * virasoroProblem.cardyV (c / 12) t / M)
            (Icc t_A2 t_lo) :=
          ((hwf_tc.cont.abs.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).div_const M).mono
            fun t ht => htA2_pos.le.trans ht.1
        have himg_t : virasoroDeltaChart c '' uIcc φR (virasoroAC c ^ 2) = Icc t_A2 t_lo := by
          rw [uIcc_of_le hphiR_A2]
          refine Subset.antisymm ?_ ?_
          · rintro t ⟨u, hu, rfl⟩
            exact ⟨hsA.antitoneOn ⟨by linarith only [hphiR_ge1, hA2_pos, hu.1], hu.2⟩ ⟨by linarith only [hA2_pos], le_rfl⟩ hu.2,
              hsA.antitoneOn ⟨by linarith only [hphiR_ge1, hA2_pos], hphiR_A2⟩ ⟨by linarith only [hphiR_ge1, hA2_pos, hu.1], hu.2⟩ hu.1⟩
          · intro t ht
            have hcΔ : ContinuousOn (virasoroDeltaChart c) (Icc φR (virasoroAC c ^ 2)) := fun u hu =>
              (virasoroDeltaChart_hasDerivAt hc0 (abs_le.mpr ⟨by linarith only [hphiR_ge1, hA2_pos, hu.1], hu.2⟩)).continuousAt.continuousWithinAt
            exact intermediate_value_Icc' hphiR_A2 hcΔ ht
        exact intervalIntegral.integral_comp_mul_deriv' hder hc_der (himg_t.symm ▸ h_dm_c)
      rw [hψ_eq, hsub, intervalIntegral.integral_symm]
    rw [heq_cov]
    have hnorm_bd := virasoro_pos_real_norm_tail_le hc_Q hsig_nn hsig_half hphiR_ge1 hphiR_A2 le_rfl hwf_tc hM_pos
    have hi_abs : IntervalIntegrable (fun u => |(virasoroPsiTilde c g (u : ℂ)).re|) volume φR (virasoroAC c ^ 2) :=
      (Complex.continuous_re.comp_continuousOn ((virasoroPsiTilde_analyticOnNhd hc_1000 hwf_tc).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun u hu => virasoro_closedBall_subset_psiDom hc0
          (mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hphiR_ge1, hu.1])]; exact hu.2)))).abs.intervalIntegrable_of_Icc hphiR_A2
    have hi_norm : IntervalIntegrable (fun u => ‖virasoroPsiTilde c g (u : ℂ)‖) volume φR (virasoroAC c ^ 2) :=
      (continuous_norm.comp_continuousOn ((virasoroPsiTilde_analyticOnNhd hc_1000 hwf_tc).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun u hu => virasoro_closedBall_subset_psiDom hc0
          (mem_closedBall_zero_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hphiR_ge1, hu.1])]; exact hu.2)))).intervalIntegrable_of_Icc hphiR_A2
    calc ∫ u in φR..(virasoroAC c ^ 2), |(virasoroPsiTilde c g (u : ℂ)).re|
        ≤ ∫ u in φR..(virasoroAC c ^ 2), ‖virasoroPsiTilde c g (u : ℂ)‖ :=
          intervalIntegral.integral_mono_on hphiR_A2 hi_abs hi_norm fun u _ => Complex.abs_re_le_norm _
      _ ≤ (6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * φR) := hnorm_bd
  have hdl_eq : virasoroDeltaLobe c g =
      ∫ t in Ioc 0 t_A2, |g t| * virasoroProblem.cardyV (c / 12) t / M := by
    unfold virasoroDeltaLobe
    rw [intervalIntegral.integral_of_le htA2_pos.le, MeasureTheory.integral_div]
    simp only [M]; ring
  rcases le_or_gt t_A2 t_half with hle | hlt
  · have hsub : Ioc t_half t_lo ⊆ Ioc t_A2 t_lo := Ioc_subset_Ioc_left hle
    have h1 := MeasureTheory.setIntegral_mono_set
      (h_dm_abs_int.mono_set (Ioc_subset_Ioi_self.trans' (Ioc_subset_Ioc_left htA2_pos.le)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        div_nonneg (mul_nonneg (abs_nonneg _) (virasoroProblem.cardyV_nonneg ha_shift (htA2_pos.le.trans ht.1.le))) hM_pos.le)
      hsub.eventuallySubset
    have hgap_nn : 0 ≤ C_gap * Real.exp (-κ_gap * c) := mul_nonneg hCgap (Real.exp_pos _).le
    linarith only [h1, h_tail_bd, hgap_nn]
  · have h_head_bd : ∫ t in Ioc t_half t_A2, |g t| * virasoroProblem.cardyV (c / 12) t / M ≤
        C_gap * Real.exp (-κ_gap * c) := by
      refine (MeasureTheory.setIntegral_mono_set (h_dm_abs_int.mono_set Ioc_subset_Ioi_self) ?_
        (Ioc_subset_Ioc_left ht_half_pos.le).eventuallySubset).trans (hdl_eq ▸ hdl_bd)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (mul_nonneg (abs_nonneg _) (virasoroProblem.cardyV_nonneg ha_shift ht.1.le)) hM_pos.le
    have h1_sub : Ioc t_half t_A2 ⊆ Ioi 0 := (Ioc_subset_Ioc_left ht_half_pos.le).trans Ioc_subset_Ioi_self
    have h2_sub : Ioc t_A2 t_lo ⊆ Ioi 0 := (Ioc_subset_Ioc_left htA2_pos.le).trans Ioc_subset_Ioi_self
    have hU : Ioc t_half t_A2 ∪ Ioc t_A2 t_lo = Ioc t_half t_lo := Ioc_union_Ioc_eq_Ioc hlt.le h_A2_lo
    have hadd := MeasureTheory.setIntegral_union
      (Ioc_disjoint_Ioc_of_le (le_rfl : t_A2 ≤ t_A2) : Disjoint (Ioc t_half t_A2) (Ioc t_A2 t_lo))
      measurableSet_Ioc (h_dm_abs_int.mono_set h1_sub) (h_dm_abs_int.mono_set h2_sub)
    rw [hU] at hadd
    linarith only [hadd, h_head_bd, h_tail_bd]

end

end FormalResearch.ModularBootstrap.FiveTerm
