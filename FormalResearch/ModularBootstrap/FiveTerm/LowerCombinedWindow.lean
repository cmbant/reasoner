module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedEc
public import FormalResearch.ModularBootstrap.FiveTerm.LowerChartMain
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasFreezeWeps

/-!
# Virasoro Slit-Phase Window Cancellation (`LowerCombinedWindow`)

Uses `lowerEc` (`LowerCombinedEc`) and `virasoroUhat_phase_match` (`LowerChartMain`) to prove:

* `virasoro_slit_phase_window_bound`:
  `|I_win(R) + X₀(R)| ≤ C (c⁻¹ lowerEta(R) + c^{-4/3})` for all `cl c^{2/3} ≤ R ≤ lowerRmax virasoroC1 c`,
  where `I_win(R)` is the normalized slit window integral over `[Δ_c(0), Δ_c(φ_c(-R))]` and
  `X₀(R) = ∫_0^R Re f(-v) sin(4/3 v^{3/2}) dv`.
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
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty

noncomputable section

/-! ### 1. Real-axis `lowerEc` evaluation and uniform `1 - W̃_ε` window bound -/

private lemma lowerEc_ofReal_neg_sin {c u ut : ℝ} (hc2 : 2 ≤ c)
    (hut_lo : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut) (hut_neg : ut < 0)
    (hu_eq : virasoroUhat c ut = u) :
    let x := √(3 * virasoroDeltaChart c ut / c)
    (Complex.exp ((4 / 3 : ℂ) * (ut : ℂ) * airyUpSqrt (ut : ℂ) +
      2 * airyUpSqrt (ut : ℂ) * ((u : ℂ) - (ut : ℂ)))).im =
      Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) - 2 * π * c * cumulN x) := by
  intro x
  have hc0 : 0 < c := by linarith only [hc2]
  have hv_pos : 0 < -ut := by linarith only [hut_neg]
  have hsqrt : airyUpSqrt (ut : ℂ) = ((√(-ut) : ℝ) : ℂ) * I := by
    simpa only [neg_neg] using airyUpSqrt_ofReal_neg hv_pos
  rw [hsqrt]
  have hexp_eq : (4 / 3 : ℂ) * (ut : ℂ) * (((√(-ut) : ℝ) : ℂ) * I) +
      2 * (((√(-ut) : ℝ) : ℂ) * I) * ((u : ℂ) - (ut : ℂ)) =
      (((2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * I) := by
    have hpow : -ut * √(-ut) = (-ut) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc -ut * (-ut) ^ (1 / 2 : ℝ) = (-ut) ^ (1 : ℝ) * (-ut) ^ (1 / 2 : ℝ) := by simp
        _ = (-ut) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hv_pos 1 (1 / 2)).symm
        _ = (-ut) ^ (3 / 2 : ℝ) := by norm_num
    have hpowC : ((ut : ℂ) * ((√(-ut) : ℝ) : ℂ)) = -(((-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show ut * √(-ut) = -(-ut * √(-ut)) by ring, hpow, Complex.ofReal_neg]
    calc (4 / 3 : ℂ) * (ut : ℂ) * (((√(-ut) : ℝ) : ℂ) * I) +
          2 * (((√(-ut) : ℝ) : ℂ) * I) * ((u : ℂ) - (ut : ℂ))
        = (4 / 3 : ℂ) * ((ut : ℂ) * ((√(-ut) : ℝ) : ℂ)) * I +
            2 * ((√(-ut) : ℝ) : ℂ) * ((u : ℂ) - (ut : ℂ)) * I := by ring
      _ = (-(4 / 3 : ℂ) * (((-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) +
            2 * ((√(-ut) : ℝ) : ℂ) * ((u : ℂ) - (ut : ℂ))) * I := by rw [hpowC]; ring
      _ = (((2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * I) := by
          push_cast; ring
  have him : (Complex.exp (((2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * I)).im =
      Real.sin (2 * √(-ut) * (u - ut) - 4 / 3 * (-ut) ^ (3 / 2 : ℝ)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hexp_eq, him]
  have hpm := virasoroUhat_phase_match hc2 hut_lo hut_neg
  have hth_eq : 2 * √(-ut) * (u - ut) = lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) := by
    rw [← hu_eq]
    unfold lowerThetaEps lowerMt lowerY
    exact hpm.2.2
  have htau : tauPhase x = -ut / (betaTip * c ^ (2 / 3 : ℝ)) :=
    (lowerLangerPhase_band hc0 hut_lo hut_neg).1
  have hcum_eq : 4 / 3 * (-ut) ^ (3 / 2 : ℝ) = 2 * π * c * cumulN x := by
    have hbeta : betaTip ^ (3 / 2 : ℝ) = 3 * KTip / 4 := by
      unfold betaTip
      rw [← Real.rpow_mul (by unfold KTip kTip; have := Real.pi_pos; positivity)]
      norm_num
    have htau_pow : tauPhase x ^ (3 / 2 : ℝ) = cumulN x / kTip := by
      unfold tauPhase
      have hc_nn : 0 ≤ cumulN x := by
        have hlt := (lowerLangerPhase_band hc0 hut_lo hut_neg).2.2
        have h1 := cumulN_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlt.le) hlt
        rw [cumulN_xiStar] at h1; exact h1.le
      rw [← Real.rpow_mul (div_nonneg hc_nn kTip_pos.le)]
      norm_num
    have hut_eq : -ut = betaTip * c ^ (2 / 3 : ℝ) * tauPhase x := by
      rw [htau]; have hβ := betaTip_pos.ne'; have hc23 := (Real.rpow_pos_of_pos hc0 (2 / 3 : ℝ)).ne'
      field_simp [hβ, hc23]
    have htau_nn : 0 ≤ tauPhase x := by
      rw [htau]; exact div_nonneg hv_pos.le (mul_nonneg betaTip_pos.le (Real.rpow_nonneg hc0.le _))
    rw [hut_eq, Real.mul_rpow (mul_nonneg betaTip_pos.le (Real.rpow_nonneg hc0.le _)) htau_nn,
      Real.mul_rpow betaTip_pos.le (Real.rpow_nonneg hc0.le _),
      ← Real.rpow_mul hc0.le, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      hbeta, htau_pow]
    unfold KTip
    have hk := kTip_pos.ne'
    field_simp [hk]
  rw [hth_eq, hcum_eq]

private lemma one_sub_lowerWeps_le_on_window {c x X_hi : ℝ} (hc2 : 2 ≤ c)
    (hx_gt : xiStar < x) (hx_le : x ≤ X_hi) :
    |1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY x)| ≤
      (4 / slitA X_hi ^ 2) * c ^ (-2 : ℝ) := by
  have hc0 : 0 < c := by linarith only [hc2]
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith only [hc2])
      _ = 1 / 4 := by norm_num
  have hW_eq := lowerWeps_eq hε0 hx_gt
  set ε := c ^ (-2 : ℝ)
  set a := slitA x
  have ha_pos : 0 < a := slitA_pos x
  have ha_lt1 : a < 1 := slitA_lt_one hx_gt
  have hden_ge : a ^ 2 ≤ mtDen ε a := by
    unfold mtDen
    have h1 : 0 ≤ ε ^ 2 * (1 - a) := mul_nonneg (sq_nonneg _) (by linarith only [ha_lt1])
    nlinarith only [ha_pos, hε0, h1]
  have hsub_eq : 1 - lowerWeps ε (lowerY x) =
      (2 * a * (1 - a) * ε + (2 - a - a ^ 2) * ε ^ 2) / mtDen ε a := by
    rw [hW_eq]
    have hden_pos : 0 < mtDen ε a := by linarith only [sq_pos_of_pos ha_pos, hden_ge]
    unfold mtDen
    field_simp [hden_pos.ne']
    ring
  have hnum_nn : 0 ≤ 2 * a * (1 - a) * ε + (2 - a - a ^ 2) * ε ^ 2 := by
    have h1 : 0 ≤ 2 * a * (1 - a) * ε :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith only [ha_lt1])) hε0
    have h2 : 0 ≤ (2 - a - a ^ 2) * ε ^ 2 := by
      have ha2 : a ^ 2 < 1 := by nlinarith only [ha_pos, ha_lt1]
      exact mul_nonneg (by linarith only [ha_lt1, ha2]) (sq_nonneg _)
    linarith only [h1, h2]
  have hnum_le : 2 * a * (1 - a) * ε + (2 - a - a ^ 2) * ε ^ 2 ≤ 4 * ε := by
    have h1 : 2 * a * (1 - a) * ε ≤ 2 * ε := by
      have hm : a * (1 - a) ≤ 1 := by nlinarith only [ha_pos, ha_lt1]
      nlinarith only [hm, hε0]
    have h2 : (2 - a - a ^ 2) * ε ^ 2 ≤ 2 * ε := by
      have hesq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
      have hbd : 2 - a - a ^ 2 ≤ 2 := by nlinarith only [ha_pos]
      calc (2 - a - a ^ 2) * ε ^ 2 ≤ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
        _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hesq (by norm_num)
    linarith only [h1, h2]
  have ha_ge : slitA X_hi ≤ a := by
    unfold slitA
    have hX_pos : 0 < X_hi := xiStar_pos.trans (hx_gt.trans_le hx_le)
    have hcosh : Real.cosh (π * x) ≤ Real.cosh (π * X_hi) := by
      rw [Real.cosh_le_cosh, abs_of_pos (mul_pos Real.pi_pos (xiStar_pos.trans hx_gt)),
        abs_of_pos (mul_pos Real.pi_pos hX_pos)]
      exact mul_le_mul_of_nonneg_left hx_le Real.pi_pos.le
    exact div_le_div_of_nonneg_left (by positivity) (by have := Real.cosh_pos (π * x); positivity)
      (by linarith only [hcosh])
  have hden_ge_hi : slitA X_hi ^ 2 ≤ mtDen ε a :=
    (pow_le_pow_left₀ (slitA_pos X_hi).le ha_ge 2).trans hden_ge
  have hden_pos : 0 < mtDen ε a := lt_of_lt_of_le (sq_pos_of_pos (slitA_pos X_hi)) hden_ge_hi
  rw [hsub_eq, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  calc (2 * a * (1 - a) * ε + (2 - a - a ^ 2) * ε ^ 2) / mtDen ε a
      ≤ (4 * ε) / slitA X_hi ^ 2 :=
        div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos (slitA_pos X_hi)) hden_ge_hi
    _ = (4 / slitA X_hi ^ 2) * ε := by ring

/-! ### 2. Window change-of-variables and `(1 - W̃_ε)` residual helpers -/

private lemma slit_phase_window_pullback {c T R R' ρ_ch Cφ : ℝ} {g : ℝ → ℝ}
    (hc_10000 : 10000 ≤ c) (hR4 : 4 ≤ R) (hRρ' : R < R') (hR_hi : R ≤ lowerRmax virasoroC1 c)
    (hR_lt_ρch : R < ρ_ch) (hCφ_c13 : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4)
    (h12_rmin : (1 / 2 : ℝ) ≤ virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))
    (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    (hf_diff : DifferentiableOn ℂ (lowerF virasoroProblem virasoroPhi c g) (ball 0 R'))
    (hφ_diff : DifferentiableOn ℂ (virasoroPhi c) (ball 0 ρ_ch))
    (hφ_real_R : ∀ x : ℝ, |x| ≤ R → (virasoroPhi c (x : ℂ)).im = 0)
    (hφ_deriv_im0 : ∀ x : ℝ, |x| ≤ R → (deriv (virasoroPhi c) (x : ℂ)).im = 0)
    (hφ_close_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖virasoroPhi c z - z‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)))
    (hφ_der_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (virasoroPhi c) z - 1‖ ≤ 1 / 2)
    (hφ_uhat_ch : ∀ x : ℝ, |x| ≤ lowerRmax virasoroC1 c →
      virasoroUhat c (virasoroPhi c (x : ℂ)).re = x)
    (hK_cont_ec : ContinuousOn (lowerEc virasoroPhi c) (closedHalfDisc R)) :
    let φR := (virasoroPhi c ((-R : ℝ) : ℂ)).re
    let gV : ℝ → ℝ := fun t => g t * virasoroProblem.cardyV (c / 12) t
    let sinF : ℝ → ℝ := fun t =>
      Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
        2 * π * c * cumulN (√(3 * t / c)))
    let Wf : ℝ → ℝ := fun t => lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c)))
    virasoroDeltaChart c 0 ≤ virasoroDeltaChart c φR ∧
    |(virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c φR), gV t * Wf t * sinF t) -
      (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c φR), gV t * sinF t)| ≤
      (4 / slitA (xiStar + chartParams.r_τ) ^ 2) * c ^ (-(4 / 3 : ℝ)) ∧
    ∫ u in (-R)..R, (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re *
        (Complex.exp (lowerEc virasoroPhi c (u : ℂ)) - airyUpE (u : ℂ)).im =
      ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c φR), gV t * sinF t)) +
      (∫ v in (0 : ℝ)..R, (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
        Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc2 : 2 ≤ c := by linarith only [hc_10000]
  have hR0 : 0 < R := by linarith only [hR4]
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  let X_hi := xiStar + chartParams.r_τ
  let C_w := 4 / slitA X_hi ^ 2
  let F_re : ℝ → ℝ := fun u => (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re
  have hF_re_cont : ContinuousOn F_re (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hRρ')
  have hi_ec : IntervalIntegrable (fun u : ℝ => F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im)
      volume (-R) R := by
    have hcont : ContinuousOn (fun u : ℝ => F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im)
        (Icc (-R) R) := by
      refine hF_re_cont.mul (Complex.continuous_im.comp_continuousOn (hK_cont_ec.cexp.comp
        Complex.continuous_ofReal.continuousOn fun u hu => ?_))
      exact ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu, by simp⟩
    exact hcont.intervalIntegrable_of_Icc (by linarith only [hR0])
  have hi_airy : IntervalIntegrable (fun u : ℝ => F_re u * (airyUpE (u : ℂ)).im) volume (-R) R := by
    have hcont : ContinuousOn (fun u : ℝ => F_re u * (airyUpE (u : ℂ)).im) (Icc (-R) R) := by
      refine hF_re_cont.mul (Complex.continuous_im.comp_continuousOn
        (continuousOn_airyUpE.comp Complex.continuous_ofReal.continuousOn fun u _ => by simp))
    exact hcont.intervalIntegrable_of_Icc (by linarith only [hR0])
  have hK_split :
      ∫ u in (-R)..R, F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ)) - airyUpE (u : ℂ)).im =
        (∫ u in (-R)..R, F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im) -
          ∫ u in (-R)..R, F_re u * (airyUpE (u : ℂ)).im := by
    rw [← intervalIntegral.integral_sub hi_ec hi_airy]
    refine intervalIntegral.integral_congr fun u _ => by simp only [Complex.sub_im]; ring
  have hAiry_eq :
      -(∫ u in (-R)..R, F_re u * (airyUpE (u : ℂ)).im) =
        ∫ v in (0 : ℝ)..R, (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
          Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) := by
    have h0_mem : (0 : ℝ) ∈ uIcc (-R) R := by
      rw [uIcc_of_le (by linarith only [hR0])]; exact ⟨by linarith only [hR0], hR0.le⟩
    have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
      (hi_airy.mono_set (uIcc_subset_uIcc_left h0_mem))
      (hi_airy.mono_set (uIcc_subset_uIcc_right h0_mem))
    have hi_pos0 : ∫ u in (0 : ℝ)..R, F_re u * (airyUpE (u : ℂ)).im = 0 := by
      have hfn0 : EqOn (fun u => F_re u * (airyUpE (u : ℂ)).im) (fun _ => 0) (uIcc 0 R) := fun u hu => by
        rw [uIcc_of_le hR0.le] at hu
        dsimp only
        rw [airyUpE_im_real]
        simp only [not_lt.mpr hu.1, ↓reduceIte, mul_zero]
      rw [intervalIntegral.integral_congr hfn0, intervalIntegral.integral_zero]
    have hneg_comp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun v => -(F_re v * (airyUpE (v : ℂ)).im))
    simp only [neg_zero] at hneg_comp
    rw [← hsplit0, hi_pos0, add_zero, ← intervalIntegral.integral_neg, ← hneg_comp]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu0 hu_mem
    rw [uIoc_of_le hR0.le] at hu_mem
    have hneg_lt : -u < 0 := by linarith only [hu_mem.1, hu0]
    rw [airyUpE_im_real]
    simp only [hneg_lt, ↓reduceIte]
    dsimp [F_re]; simp only [neg_neg]; ring
  let φR : ℝ → ℝ := fun u => (virasoroPhi c (u : ℂ)).re
  let φR' : ℝ → ℝ := fun u => (deriv (virasoroPhi c) (u : ℂ)).re
  have hφR_deriv : ∀ u ∈ Icc (-R) R, HasDerivAt φR (φR' u) u := fun u hu => by
    have hz_ball : (u : ℂ) ∈ ball (0 : ℂ) ρ_ch :=
      mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hR_lt_ρch)
    have h_at := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := by
      have h1 := Complex.ofRealCLM.hasDerivAt (x := u)
      exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hcomp := (h_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hof
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    exact h1.congr_deriv (by simp [φR', Complex.reCLM_apply])
  have hφR_deriv_pos : ∀ u ∈ Icc (-R) R, (1 / 2 : ℝ) ≤ φR' u := fun u hu => by
    have hbd := hφ_der_R (u : ℂ) (mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu))
    have hre : 1 - φR' u ≤ ‖deriv (virasoroPhi c) (u : ℂ) - 1‖ := by
      have h1 : |1 - φR' u| ≤ ‖(1 : ℂ) - deriv (virasoroPhi c) (u : ℂ)‖ := by
        simpa [φR'] using Complex.abs_re_le_norm ((1 : ℂ) - deriv (virasoroPhi c) (u : ℂ))
      rw [norm_sub_rev] at h1
      exact (le_abs_self _).trans h1
    linarith only [hbd, hre]
  have hφR_strictMono : StrictMonoOn φR (Icc (-R) R) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-R) R)
    · exact fun u hu => (hφR_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu; exact (hφR_deriv u (interior_subset hu)).hasDerivWithinAt
    · intro u hu; linarith only [hφR_deriv_pos u (interior_subset hu)]
  have hφR_negR : φR (-R) < 0 := by
    have h1 := hφ_close_R ((-R : ℝ) : ℂ) (mem_closedBall_zero_iff.mpr (by simp [abs_of_pos hR0]))
    have hre : |φR (-R) - (-R)| ≤ 1 / 4 := by
      rw [show φR (-R) - (-R) = (virasoroPhi c ((-R : ℝ) : ℂ) - ((-R : ℝ) : ℂ)).re by simp [φR] ]
      exact ((Complex.abs_re_le_norm _).trans h1).trans hCφ_c13
    linarith only [(abs_le.mp hre).2, hR4]
  have hφR_posR : 0 < φR R := by
    have h1 := hφ_close_R (R : ℂ) (mem_closedBall_zero_iff.mpr (by simp [abs_of_pos hR0]))
    have hre : |φR R - R| ≤ 1 / 4 := by
      rw [show φR R - R = (virasoroPhi c (R : ℂ) - (R : ℂ)).re by simp [φR] ]
      exact ((Complex.abs_re_le_norm _).trans h1).trans hCφ_c13
    linarith only [(abs_le.mp hre).1, hR4]
  obtain ⟨u_star, hu_star_mem, hu_star_eq⟩ := intermediate_value_Icc (by linarith only [hR0] : -R ≤ R)
    (fun u hu => (hφR_deriv u hu).continuousAt.continuousWithinAt) ⟨hφR_negR.le, hφR_posR.le⟩
  have h_band_phiR : ∀ u ∈ Icc (-R) R, -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ φR u ∧
      |φR u| ≤ virasoroAC c ^ 2 := fun u hu => by
    have hu_abs : |u| ≤ R := abs_le.mpr hu
    have h1 := hφ_close_R (u : ℂ) (mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hu_abs))
    have hre : |φR u - u| ≤ 1 / 4 := by
      rw [show φR u - u = (virasoroPhi c (u : ℂ) - (u : ℂ)).re by simp [φR] ]
      exact ((Complex.abs_re_le_norm _).trans h1).trans hCφ_c13
    have hrm : R ≤ 4 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      simpa [lowerRmax] using hR_hi
    have hphi_abs : |φR u| ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      have hsub := abs_sub_abs_le_abs_sub (φR u) u
      linarith only [hsub, hre, hu_abs, hrm, h12_rmin]
    have h5bv : 5 * virasoroC1 ^ 2 ≤ 2 * virasoroBV ^ 2 := by
      have hbv := virasoroC1_small.trans virasoroBVChoice_le
      have hsq : (10 * virasoroC1) ^ 2 ≤ virasoroBV ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) virasoroC1_pos.le) hbv 2
      nlinarith only [hsq]
    have hA2_bd : |φR u| ≤ virasoroAC c ^ 2 := by
      rw [virasoroAC_sq c hc0.le]
      nlinarith only [hphi_abs, h5bv, hc23_pos]
    exact ⟨(abs_le.mp hphi_abs).1, hA2_bd⟩
  have hF_re_eq : ∀ u ∈ Icc (-R) R,
      F_re u = (psiTilde virasoroProblem c g (φR u : ℂ)).re * φR' u := fun u hu => by
    have him0 : (virasoroPhi c (u : ℂ)).im = 0 := hφ_real_R u (abs_le.mpr hu)
    have hφ_c : virasoroPhi c (u : ℂ) = (φR u : ℂ) := Complex.ext rfl him0
    have hdφ_c : deriv (virasoroPhi c) (u : ℂ) = (φR' u : ℂ) :=
      Complex.ext rfl (hφ_deriv_im0 u (abs_le.mpr hu))
    dsimp [F_re, lowerF]
    rw [hφ_c, hdφ_c, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
  have hu_star_uicc : u_star ∈ uIcc (-R) R := by
    rw [uIcc_of_le (by linarith only [hR0])]; exact hu_star_mem
  have hi_ec_1 := hi_ec.mono_set (uIcc_subset_uIcc_left hu_star_uicc)
  have hi_ec_2 := hi_ec.mono_set (uIcc_subset_uIcc_right hu_star_uicc)
  have h_ec_split := intervalIntegral.integral_add_adjacent_intervals hi_ec_1 hi_ec_2
  have h_ec_right :
      ∫ u in u_star..R, F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im = 0 := by
    have hfn0 : EqOn (fun u => F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im) (fun _ => 0)
        (uIcc u_star R) := fun u hu => by
      rw [uIcc_of_le hu_star_mem.2] at hu
      dsimp only
      have hu_in : u ∈ Icc (-R) R := ⟨hu_star_mem.1.trans hu.1, hu.2⟩
      have hphi_nn : 0 ≤ φR u := by
        have hm := hφR_strictMono.monotoneOn hu_star_mem hu_in hu.1
        rwa [hu_star_eq] at hm
      have him0 : (virasoroPhi c (u : ℂ)).im = 0 := hφ_real_R u (abs_le.mpr hu_in)
      have hφ_c : virasoroPhi c (u : ℂ) = (φR u : ℂ) := Complex.ext rfl him0
      have hsqrt_re : airyUpSqrt (φR u : ℂ) = ((√(φR u) : ℝ) : ℂ) := airyUpSqrt_ofReal_nonneg hphi_nn
      have hec_re : (lowerEc virasoroPhi c (u : ℂ)).im = 0 := by
        unfold lowerEc; rw [hφ_c, hsqrt_re]; push_cast; simp
      rw [Complex.exp_im, hec_re, Real.sin_zero, mul_zero, mul_zero]
    rw [intervalIntegral.integral_congr hfn0, intervalIntegral.integral_zero]
  let K_ut : ℝ → ℝ := fun ut =>
    (Complex.exp ((4 / 3 : ℂ) * (ut : ℂ) * airyUpSqrt (ut : ℂ) +
      2 * airyUpSqrt (ut : ℂ) * ((virasoroUhat c ut : ℂ) - (ut : ℂ)))).im
  have h_uhat_cont : ContinuousOn (virasoroUhat c)
      (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) 0) := by
    unfold virasoroUhat fjUhat virasoroPsiChart
    have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le (-2)
    have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (c ^ 2)⁻¹ ≤ (10000 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith only [hc_10000])
        _ ≤ 1 / 4 := by norm_num
    have hψc := (chartParams.hψ_spec (c ^ (-2 : ℝ)) hε0 hε1).1.continuousOn
    have hc1_r0 : 5 * virasoroC1 ^ 2 * betaTip⁻¹ ≤ chartParams.r_ψ := by
      have h1 : virasoroC1 ≤ √(chartParams.r_ψ * betaTip / 16) := (min_le_right _ _).trans (min_le_left _ _)
      have hnn : 0 ≤ chartParams.r_ψ * betaTip / 16 := by
        have := chartParams.hrψ_pos; have := betaTip_pos; positivity
      have hsq : virasoroC1 ^ 2 ≤ chartParams.r_ψ * betaTip / 16 :=
        (pow_le_pow_left₀ virasoroC1_pos.le h1 2).trans_eq (Real.sq_sqrt hnn)
      have hβ := betaTip_pos
      calc 5 * virasoroC1 ^ 2 * betaTip⁻¹ ≤ 5 * (chartParams.r_ψ * betaTip / 16) * betaTip⁻¹ := by gcongr
        _ = 5 / 16 * chartParams.r_ψ := by field_simp [hβ.ne']
        _ ≤ chartParams.r_ψ := by linarith only [chartParams.hrψ_pos]
    have hmaps : MapsTo (fun w : ℝ => ((virasoroMu c * w : ℝ) : ℂ))
        (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) 0) (ball 0 chartParams.ρ_ψ) := by
      intro w hw
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by unfold virasoroMu; have := betaTip_pos; positivity)]
      have hmu_le : virasoroMu c * |w| ≤ 5 * virasoroC1 ^ 2 * betaTip⁻¹ := by
        unfold virasoroMu
        have hβ := betaTip_pos
        have hwabs : |w| ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
          rw [abs_of_nonpos hw.2]; linarith only [hw.1]
        calc betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * |w|
            ≤ betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * (5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) := by gcongr
          _ = 5 * virasoroC1 ^ 2 * betaTip⁻¹ * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
          _ = 5 * virasoroC1 ^ 2 * betaTip⁻¹ := by rw [← Real.rpow_add hc0]; norm_num
      exact hmu_le.trans_lt (lt_of_le_of_lt hc1_r0 chartParams.hrψ_lt)
    refine continuousOn_id.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (hψc.comp (Complex.continuous_ofReal.continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn (mapsTo_univ _ _)) hmaps)))
  have hK_ut_cont : ContinuousOn K_ut (Icc (φR (-R)) 0) := by
    have hband_sub : Icc (φR (-R)) 0 ⊆ Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) 0 :=
      Icc_subset_Icc_left (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1
    have huc := h_uhat_cont.mono hband_sub
    have hsqrt_c : ContinuousOn (fun ut : ℝ => airyUpSqrt (ut : ℂ)) (Icc (φR (-R)) 0) :=
      continuousOn_airyUpSqrt_half.comp Complex.continuous_ofReal.continuousOn fun _ _ => by simp
    dsimp [K_ut]
    exact Complex.continuous_im.comp_continuousOn
      ((((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hsqrt_c).add
        ((continuousOn_const.mul hsqrt_c).mul
          ((Complex.continuous_ofReal.comp_continuousOn huc).sub
            Complex.continuous_ofReal.continuousOn))).cexp)
  have hψ_re_cont_A2 : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
    rw [funext (psiTilde_virasoroProblem hc0.le g)]
    exact Complex.continuous_re.comp_continuousOn
      (((virasoroPsiTilde_analyticOnNhd (by linarith only [hc_10000]) hwf.1).continuousOn.mono
        (virasoro_closedBall_subset_psiDom hc0)).comp Complex.continuous_ofReal.continuousOn
        fun ut hut => mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using abs_le.mpr hut))
  have hφR_deriv_cont : ContinuousOn φR' (Icc (-R) R) := by
    have hd_an : AnalyticOnNhd ℂ (deriv (virasoroPhi c)) (ball 0 ρ_ch) :=
      (hφ_diff.analyticOnNhd isOpen_ball).deriv
    exact Complex.continuous_re.comp_continuousOn (hd_an.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun u hu => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.mpr hu).trans_lt hR_lt_ρch)
  have h_ec_eq_ut :
      ∫ u in (-R)..u_star, F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im =
        ∫ ut in (φR (-R))..0, (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut := by
    have hfn : EqOn (fun u => F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im)
        (fun u => ((psiTilde virasoroProblem c g (φR u : ℂ)).re * K_ut (φR u)) * φR' u)
        (uIcc (-R) u_star) := fun u hu => by
      rw [uIcc_of_le hu_star_mem.1] at hu
      have hu_in : u ∈ Icc (-R) R := ⟨hu.1, hu.2.trans hu_star_mem.2⟩
      have him0 : (virasoroPhi c (u : ℂ)).im = 0 := hφ_real_R u (abs_le.mpr hu_in)
      have hφ_c : virasoroPhi c (u : ℂ) = (φR u : ℂ) := Complex.ext rfl him0
      have hu_eq : virasoroUhat c (φR u) = u := hφ_uhat_ch u ((abs_le.mpr hu_in).trans hR_hi)
      have hK_eq : (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im = K_ut (φR u) := by
        unfold lowerEc K_ut; rw [hφ_c, hu_eq]
      dsimp only
      rw [hK_eq, hF_re_eq u hu_in]; ring
    rw [intervalIntegral.integral_congr hfn]
    have himg : φR '' uIcc (-R) u_star ⊆ Icc (φR (-R)) 0 := by
      rintro ut ⟨u, hu, rfl⟩
      rw [uIcc_of_le hu_star_mem.1] at hu
      have hu_in : u ∈ Icc (-R) R := ⟨hu.1, hu.2.trans hu_star_mem.2⟩
      exact ⟨hφR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩ hu_in hu.1,
        (hφR_strictMono.monotoneOn hu_in hu_star_mem hu.2).trans_eq hu_star_eq⟩
    have hcont_ut : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut)
        (φR '' uIcc (-R) u_star) := by
      refine (hψ_re_cont_A2.mono ?_).mul (hK_ut_cont.mono himg)
      intro ut hut
      have hle := himg hut
      have hA2 := (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2
      exact ⟨(abs_le.mp hA2).1.trans hle.1, hle.2.trans (sq_nonneg _)⟩
    have hcov := intervalIntegral.integral_comp_mul_deriv'
      (fun u hu => hφR_deriv u (by rw [uIcc_of_le hu_star_mem.1] at hu; exact ⟨hu.1, hu.2.trans hu_star_mem.2⟩))
      (hφR_deriv_cont.mono (by rw [uIcc_of_le hu_star_mem.1]; exact Icc_subset_Icc_right hu_star_mem.2))
      hcont_ut
    simpa only [Function.comp_def, hu_star_eq] using hcov
  have ha_shift : virasoroProblem.totalShift ≤ c / 12 := by
    rw [virasoroProblem_totalShift]; linarith only [hc_10000]
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; positivity)
  have hΔ_le : virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (φR (-R)) := by
    have h1 := (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
      (abs_le.mp h1) ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ hφR_negR.le
  have hut_A2 : ∀ ut ∈ Icc (φR (-R)) 0, |ut| ≤ virasoroAC c ^ 2 := fun ut hut =>
    abs_le.mpr ⟨(abs_le.mp (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2).1.trans hut.1,
      hut.2.trans (sq_nonneg _)⟩
  have h_ut_to_t :
      ∫ ut in (φR (-R))..0, (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut =
        (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            (g t * virasoroProblem.cardyV (c / 12) t) * K_ut (virasoroUChart c (t / c)) := by
    have hd_all : ∀ ut ∈ uIcc (φR (-R)) 0,
        HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) ut) ut := fun ut hut => by
      rw [uIcc_of_le hφR_negR.le] at hut
      exact (virasoroDeltaChart_hasDerivAt hc0 (hut_A2 ut hut)).differentiableAt.hasDerivAt
    have hcont_der : ContinuousOn (deriv (virasoroDeltaChart c)) (uIcc (φR (-R)) 0) := by
      rw [uIcc_of_le hφR_negR.le]
      let G : ℝ → ℝ := fun ut => c ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((ut * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re
      have hG : ContinuousOn G (Icc (φR (-R)) 0) := fun ut hut => by
        have hw : ((ut * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) ∈ ball (0 : ℂ) virasoroRUInf := by
          have h1 := virasoro_u_mem_open_ball hc0 (u := (ut : ℂ))
            (mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hut_A2 ut hut))
          rwa [← Complex.ofReal_mul] at h1
        have hd_at := ((virasoroXiInf_an _ hw).deriv).continuousAt
        have h_of_mul : Continuous (fun r : ℝ => ((r * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
        exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
          (hd_at.comp_of_eq (h_of_mul.continuousAt (x := ut)) rfl))).continuousWithinAt
      exact hG.congr fun ut hut => (virasoroDeltaChart_hasDerivAt hc0 (hut_A2 ut hut)).deriv
    have h_uChart_cont : ContinuousOn (fun t : ℝ => virasoroUChart c (t / c))
        (virasoroDeltaChart c '' uIcc (φR (-R)) 0) := by
      rintro t ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_negR.le] at hut
      have hdiv := virasoroDeltaChart_div_mem hc0 (hut_A2 ut hut)
      have hξ_open : ((virasoroDeltaChart c ut / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |virasoroDeltaChart c ut / c - xiBar| ≤ virasoroChartR0 :=
          abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
        exact h1.trans_lt (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
      unfold virasoroUChart
      have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
        (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
      exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt
    have h_t_cont : ContinuousOn
        (fun t : ℝ => (g t * virasoroProblem.cardyV (c / 12) t) * K_ut (virasoroUChart c (t / c)))
        (virasoroDeltaChart c '' uIcc (φR (-R)) 0) := by
      refine ((hwf.1.cont.mul ?_).mono ?_).mul (hK_ut_cont.comp h_uChart_cont ?_)
      · exact (continuous_cardyV virasoroProblem (c / 12)).continuousOn
      · rintro t ⟨ut, hut, rfl⟩
        rw [uIcc_of_le hφR_negR.le] at hut
        exact (virasoroDeltaChart_pos hc0 (hut_A2 ut hut)).le
      · rintro t ⟨ut, hut, rfl⟩
        rw [uIcc_of_le hφR_negR.le] at hut
        dsimp only
        rw [virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
        exact hut
    have hfn_sub : EqOn
        (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut)
        (fun ut : ℝ => -((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          ((g (virasoroDeltaChart c ut) * virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c ut) *
            K_ut (virasoroUChart c (virasoroDeltaChart c ut / c))) *
          deriv (virasoroDeltaChart c) ut)))
        (uIcc (φR (-R)) 0) := fun ut hut => by
      rw [uIcc_of_le hφR_negR.le] at hut
      dsimp only
      rw [psiTilde_re_ofReal virasoroProblem hc0 hwf.1 (hut_A2 ut hut),
        virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
      ring
    rw [intervalIntegral.integral_congr hfn_sub, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_symm (virasoroDeltaChart c (φR (-R))) (virasoroDeltaChart c 0),
      mul_neg, neg_inj]
    congr 1
    simpa only [Function.comp_def] using
      intervalIntegral.integral_comp_mul_deriv' hd_all hcont_der h_t_cont
  have hM_pos : 0 < virasoroProblem.cardyNorm (c / 12) g :=
    cardyNorm_pos_of_nonzero ha_shift hwf.1 hwf.2.1
  have himg_eq : virasoroDeltaChart c '' uIcc (φR (-R)) 0 =
      Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := by
    refine Subset.antisymm ?_ ?_
    · rintro t ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_negR.le] at hut
      exact ⟨(virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp (hut_A2 ut hut))
          ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ hut.2,
        (virasoroDeltaChart_strictAnti hc0).antitoneOn
          (abs_le.mp (hut_A2 (φR (-R)) ⟨le_rfl, hφR_negR.le⟩)) (abs_le.mp (hut_A2 ut hut)) hut.1⟩
    · intro t ht
      have hcont_Δ : ContinuousOn (virasoroDeltaChart c) (Icc (φR (-R)) 0) := fun ut hut =>
        (virasoroDeltaChart_hasDerivAt hc0 (hut_A2 ut hut)).continuousAt.continuousWithinAt
      obtain ⟨ut, hut, hut_eq⟩ := intermediate_value_Icc' hφR_negR.le hcont_Δ ht
      exact ⟨ut, by rwa [uIcc_of_le hφR_negR.le], hut_eq⟩
  have h_ut_props : ∀ t ∈ Ioo (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))),
      let ut := virasoroUChart c (t / c)
      let x := √(3 * t / c)
      xiStar < x ∧ x ≤ X_hi ∧
        K_ut ut = Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) - 2 * π * c * cumulN x) := by
    intro t ht
    obtain ⟨ut, hut, hut_eq⟩ : ∃ ut ∈ Icc (φR (-R)) 0, virasoroDeltaChart c ut = t := by
      have hsub : t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := ⟨ht.1.le, ht.2.le⟩
      rw [← himg_eq] at hsub
      rcases hsub with ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_negR.le] at hut
      exact ⟨ut, hut, rfl⟩
    have hut_A2_pt := hut_A2 ut hut
    have hut_uc : virasoroUChart c (t / c) = ut := by
      rw [← hut_eq]; exact virasoroUChart_deltaChart hc0 hut_A2_pt
    have hut_neg : ut < 0 := by
      by_contra hge
      have hut0 : ut = 0 := le_antisymm hut.2 (not_lt.mp hge)
      rw [hut0] at hut_eq
      linarith only [ht.1, hut_eq]
    have hut_lo : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut :=
      (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1.trans hut.1
    have hlb := lowerLangerPhase_band hc0 hut_lo hut_neg
    have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le (-2)
    have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have : (4 : ℝ) ≤ c ^ (2 : ℕ) := by nlinarith only [hc_10000]
      exact inv_anti₀ (by positivity) this
    have hx_lt_X : √(3 * virasoroDeltaChart c ut / c) < X_hi :=
      (chartParams.hψ_phase (c ^ (-2 : ℝ)) hε0 hε1 _ hlb.2.2 hlb.2.1).1
    have hsin_eq := lowerEc_ofReal_neg_sin hc2 hut_lo hut_neg (rfl : virasoroUhat c ut = virasoroUhat c ut)
    rw [hut_eq] at hlb hx_lt_X hsin_eq
    refine ⟨hlb.2.2, hx_lt_X.le, ?_⟩
    rw [hut_uc, ← hsin_eq]
  let gV : ℝ → ℝ := fun t => g t * virasoroProblem.cardyV (c / 12) t
  let sinF : ℝ → ℝ := fun t =>
    Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
      2 * π * c * cumulN (√(3 * t / c)))
  let Wf : ℝ → ℝ := fun t => lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c)))
  have hcont_t_K : ContinuousOn (fun t => gV t * K_ut (virasoroUChart c (t / c)))
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have hcont_im : ContinuousOn gV (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
      (hwf.1.cont.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).mono
        fun t (ht : t ∈ Icc _ _) => hΔ0_pos.le.trans ht.1
    have h_uChart_c2 : ContinuousOn (fun t : ℝ => virasoroUChart c (t / c))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
      rw [← himg_eq]
      rintro t ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_negR.le] at hut
      have hdiv := virasoroDeltaChart_div_mem hc0 (hut_A2 ut hut)
      have hξ_open : ((virasoroDeltaChart c ut / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |virasoroDeltaChart c ut / c - xiBar| ≤ virasoroChartR0 :=
          abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
        exact h1.trans_lt (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
      unfold virasoroUChart
      have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
        (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
      exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt
    refine hcont_im.mul (hK_ut_cont.comp h_uChart_c2 ?_)
    intro t ht
    rw [← himg_eq] at ht
    rcases ht with ⟨ut, hut, rfl⟩
    rw [uIcc_of_le hφR_negR.le] at hut
    dsimp only
    rwa [virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
  have hi_t_K : IntervalIntegrable (fun t => gV t * K_ut (virasoroUChart c (t / c)))
      volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) :=
    hcont_t_K.intervalIntegrable_of_Icc hΔ_le
  have hi_t_sin : IntervalIntegrable (fun t => gV t * sinF t)
      volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := by
    refine hi_t_K.congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c (φR (-R)) := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_le hne1, ae_restrict_mem measurableSet_uIoc] with t ht1 ht_mem
    rw [uIoc_of_le hΔ_le] at ht_mem
    rw [(h_ut_props t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩).2.2]
  have h_ec_eq_sin :
      ∫ u in (-R)..u_star, F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im =
        (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), gV t * sinF t := by
    rw [h_ec_eq_ut, h_ut_to_t]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c (φR (-R)) := ae_iff.mpr (by simp)
    filter_upwards [hne1] with t ht1 ht_mem
    rw [uIoc_of_le hΔ_le] at ht_mem
    rw [(h_ut_props t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩).2.2]
  have hcosh_xiStar : Real.cosh (π * xiStar) = √2 := by
    have h := Real.cosh_sq_sub_sinh_sq (π * xiStar)
    rw [sinh_pi_mul_xiStar, one_pow] at h
    have hp : 0 < Real.cosh (π * xiStar) := Real.cosh_pos _
    rw [← Real.sqrt_sq hp.le]
    congr 1; linarith only [h]
  have hΔ0_eq : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have hWf_cont : ContinuousOn Wf (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    let ε := c ^ (-2 : ℝ)
    have hε0 : 0 ≤ ε := Real.rpow_nonneg hc0.le _
    let Wf_rat : ℝ → ℝ := fun t =>
      (1 + ε) ^ 2 * slitA (√(3 * t / c)) ^ 2 / mtDen ε (slitA (√(3 * t / c)))
    have h_eq : EqOn Wf Wf_rat (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · have hx0 : √(3 * virasoroDeltaChart c 0 / c) = xiStar := by
          rw [hΔ0_eq, show 3 * (c * xiStar ^ 2 / 3) / c = xiStar ^ 2 by field_simp [hc0.ne'],
            Real.sqrt_sq xiStar_pos.le]
        have hy0 : lowerY xiStar = 0 := by unfold lowerY; rw [hcosh_xiStar]; simp
        have ha0 : slitA xiStar = 1 := by
          unfold slitA; rw [hcosh_xiStar]
          have hsum : √2 + √2 ≠ 0 := by positivity
          field_simp [hsum]; ring
        dsimp [Wf, Wf_rat]; rw [hx0, hy0, ha0]
        unfold lowerWeps lowerMt mtDen
        have h1ε : (1 + ε : ℝ) ≠ 0 := by positivity
        have h1εC : (1 + (ε : ℂ)) ≠ 0 := by exact_mod_cast h1ε
        simp only [Complex.ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, mul_one]
        change ‖(1 + (ε : ℂ)) / (1 + (ε : ℂ))‖ ^ 2 = (1 + ε) ^ 2 * 1 ^ 2 / ((1 + ε) ^ 2 + ε ^ 2 * (1 - 1))
        rw [div_self h1εC, norm_one]; field_simp [h1ε]; ring
      · have hx_gt : xiStar < √(3 * t / c) := by
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · have hut_lo := (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1
            exact (lowerLangerPhase_band hc0 hut_lo hφR_negR).2.2
          · exact (h_ut_props t ⟨ht_gt, ht_lt⟩).1
        exact lowerWeps_eq hε0 hx_gt
    refine ContinuousOn.congr ?_ h_eq
    have hx_c : ContinuousOn (fun t : ℝ => √(3 * t / c))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
      ((continuousOn_const.mul continuousOn_id).div_const c).sqrt
    have ha_c : ContinuousOn (fun t : ℝ => slitA (√(3 * t / c)))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
      unfold slitA
      exact continuousOn_const.div
        ((Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul hx_c)).add continuousOn_const)
        fun t _ => by have := Real.cosh_pos (π * √(3 * t / c)); positivity
    dsimp [Wf_rat]
    refine (continuousOn_const.mul (ha_c.pow 2)).div ?_ ?_
    · unfold mtDen
      exact ((ha_c.add continuousOn_const).pow 2).add
        (continuousOn_const.mul (continuousOn_const.sub ha_c))
    · intro t ht
      have hx_nn : xiStar ≤ √(3 * t / c) := by
        have h3eq : 3 * virasoroDeltaChart c 0 / c = xiStar ^ 2 := by
          rw [hΔ0_eq]; field_simp [hc0.ne']
        rw [← Real.sqrt_sq xiStar_pos.le, ← h3eq]
        exact Real.sqrt_le_sqrt (by gcongr; exact ht.1)
      have ha_pos : 0 < slitA (√(3 * t / c)) := slitA_pos _
      have ha_lt1 : slitA (√(3 * t / c)) ≤ 1 := by
        rcases eq_or_lt_of_le hx_nn with heq | hgt
        · rw [← heq]; unfold slitA; rw [hcosh_xiStar]
          have h2p : (0 : ℝ) < √2 := by positivity
          exact le_of_eq (by field_simp [h2p.ne']; ring)
        · exact (slitA_lt_one hgt).le
      unfold mtDen; nlinarith only [ha_pos, ha_lt1, hε0]
  have hi_t_wsin : IntervalIntegrable (fun t => gV t * Wf t * sinF t)
      volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := by
    have h1 := hi_t_sin.mul_continuousOn (hWf_cont.mono (by rw [uIcc_of_le hΔ_le]))
    exact h1.congr_ae (ae_of_all _ fun t => by ring)
  refine ⟨hΔ_le, ?_, ?_⟩
  · rw [← mul_sub, ← intervalIntegral.integral_sub hi_t_wsin hi_t_sin, abs_mul,
      abs_of_pos (inv_pos.mpr hM_pos)]
    have hint_diff :
        |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            (gV t * Wf t * sinF t - gV t * sinF t)| ≤
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            (C_w * c ^ (-2 : ℝ)) * (|g t| * virasoroProblem.cardyV (c / 12) t) := by
      have h_norm_int : IntervalIntegrable
          (fun t => (C_w * c ^ (-2 : ℝ)) * (|g t| * virasoroProblem.cardyV (c / 12) t))
          volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) :=
        (((hwf.1.cont.abs.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).mono
          fun t (ht : t ∈ Icc _ _) => hΔ0_pos.le.trans ht.1).const_mul _).intervalIntegrable_of_Icc hΔ_le
      have h_le_norm :
          ‖∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
              (gV t * Wf t * sinF t - gV t * sinF t)‖ ≤
            ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
              ‖gV t * Wf t * sinF t - gV t * sinF t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hΔ_le
      rw [Real.norm_eq_abs] at h_le_norm
      refine h_le_norm.trans (intervalIntegral.integral_mono_ae_restrict hΔ_le (hi_t_wsin.sub hi_t_sin).norm h_norm_int ?_)
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c 0 := ae_iff.mpr (by simp)
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c (φR (-R)) := ae_iff.mpr (by simp)
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [hne0, hne1] with t ht0 ht1 ht_mem
      have hp := h_ut_props t ⟨lt_of_le_of_ne ht_mem.1 ht0.symm, lt_of_le_of_ne ht_mem.2 ht1⟩
      have hw1 := one_sub_lowerWeps_le_on_window hc2 hp.1 hp.2.1
      have hV_pt : 0 ≤ virasoroProblem.cardyV (c / 12) t :=
        virasoroProblem.cardyV_nonneg ha_shift (hΔ0_pos.le.trans ht_mem.1)
      have hsin_le : |sinF t| ≤ 1 := Real.abs_sin_le_one _
      have h_alg : gV t * Wf t * sinF t - gV t * sinF t =
          (g t * virasoroProblem.cardyV (c / 12) t) * (Wf t - 1) * sinF t := by
        dsimp [gV]; ring
      calc ‖gV t * Wf t * sinF t - gV t * sinF t‖
          = |g t| * virasoroProblem.cardyV (c / 12) t * |Wf t - 1| * |sinF t| := by
            rw [Real.norm_eq_abs, h_alg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hV_pt]
        _ ≤ |g t| * virasoroProblem.cardyV (c / 12) t * (C_w * c ^ (-2 : ℝ)) * 1 := by
            gcongr; rw [abs_sub_comm]; exact hw1
        _ = (C_w * c ^ (-2 : ℝ)) * (|g t| * virasoroProblem.cardyV (c / 12) t) := by ring
    have hM_le : ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
          |g t| * virasoroProblem.cardyV (c / 12) t ≤ virasoroProblem.cardyNorm (c / 12) g := by
      rw [intervalIntegral.integral_of_le hΔ_le]
      change ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))),
          |g t| * virasoroProblem.cardyV (c / 12) t ≤
        ∫ t in Ioi (0 : ℝ), |g t| * virasoroProblem.cardyV (c / 12) t
      refine setIntegral_mono_set hwf.1.int_cardy ?_
        ((Ioc_subset_Ioc_left hΔ0_pos.le).trans Ioc_subset_Ioi_self).eventuallySubset
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (abs_nonneg _) (virasoroProblem.cardyV_nonneg ha_shift ht.le)
    rw [intervalIntegral.integral_const_mul] at hint_diff
    have hC_w_nn : 0 ≤ C_w := by dsimp [C_w]; positivity
    have hcw_le : C_w * c ^ (-2 : ℝ) ≤ C_w * c ^ (-(4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hc_10000]) (by norm_num)) hC_w_nn
    calc (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
              (gV t * Wf t * sinF t - gV t * sinF t)|
        ≤ (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            ((C_w * c ^ (-2 : ℝ)) * virasoroProblem.cardyNorm (c / 12) g) := by
          gcongr; exact hint_diff.trans (mul_le_mul_of_nonneg_left hM_le (by positivity))
      _ = C_w * c ^ (-2 : ℝ) := by field_simp [hM_pos.ne']
      _ ≤ C_w * c ^ (-(4 / 3 : ℝ)) := hcw_le
  · rw [hK_split, sub_eq_add_neg, hAiry_eq, ← h_ec_split, h_ec_right, add_zero, h_ec_eq_sin]

/-! ### 3. Main window slit-phase theorem `virasoro_slit_phase_window_bound` -/

/-- **`cts:combined-residual` (window slit-phase cancellation)**:
for every fixed `cl > 0`, uniformly for `cl * c^{2/3} ≤ R ≤ lowerRmax virasoroC1 c` and weakly feasible
`g` of `virasoroProblem`,
`|I_win(R) + X₀(R)| ≤ C * (c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ)))`. -/
theorem virasoro_slit_phase_window_bound {cl : ℝ} (hcl : 0 < cl) :
    ∃ cc C : ℝ, virasoroCQEnv ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ lowerRmax virasoroC1 c →
          |((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
                (g t * virasoroProblem.cardyV (c / 12) t) *
                  lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                  Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                    2 * π * c * cumulN (√(3 * t / c))))) +
            (∫ v in (0 : ℝ)..R,
              (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
                Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))) := by
  obtain ⟨cc_h, _, hcc_hQ, _, hHolo⟩ := lowerF_virasoro_holo_real
  obtain ⟨cc_ch, Cφ, hCφ_nn, hCh⟩ := virasoroChart_holds
  let C_arc := 8 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2
  let C_w := 4 / slitA (xiStar + chartParams.r_τ) ^ 2
  let cc : ℝ := max (max cc_h cc_ch) (max (max ((4 / cl) ^ (3 / 2 : ℝ) + 1)
    ((max (4 * Cφ) (4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2) + 2) ^ 3 + 1))
    (max ((1 / (2 * virasoroC1 ^ 2)) ^ (3 / 2 : ℝ) + 1) 10000))
  refine ⟨cc, max C_arc C_w, hcc_hQ.trans ((le_max_left _ _).trans (le_max_left _ _)),
    le_max_of_le_left (by positivity), ?_⟩
  intro c T R g hc hwf hR_lo hR_hi
  have hc_h : cc_h ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_ch : cc_ch ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_R4 : (4 / cl) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_step : (max (4 * Cφ) (4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2) + 2) ^ 3 + 1 ≤ c :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_rmin : (1 / (2 * virasoroC1 ^ 2)) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc_10000 : 10000 ≤ c :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hR4 : 4 ≤ R := by
    have hp := Real.rpow_le_rpow (by positivity) (by linarith only [hc_R4] : (4 / cl) ^ (3 / 2 : ℝ) ≤ c)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    calc 4 = cl * (4 / cl) := by field_simp [hcl.ne']
      _ ≤ cl * c ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hp hcl.le
      _ ≤ R := hR_lo
  have hR0 : 0 < R := by linarith only [hR4]
  have hc_pos3 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc13_ge : max (4 * Cφ) (4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2) + 2 ≤ c ^ (1 / 3 : ℝ) := by
    have h1 : (max (4 * Cφ) (4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2) + 2) ^ (3 : ℕ) ≤ c := by
      linarith only [hc_step]
    have hp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hCφ_c13 : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le]
    have h4 : 4 * Cφ ≤ c ^ (1 / 3 : ℝ) := le_trans (le_trans (le_max_left _ _) (by linarith)) hc13_ge
    rw [← div_eq_mul_inv, div_le_iff₀ hc_pos3]; linarith only [h4]
  have hCφ_step : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ R / 4 := hCφ_c13.trans (by linarith only [hR4])
  have hsq_bd : 4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
    have hR12 : R ^ (-(1 / 2 : ℝ)) ≤ (cl * c ^ (2 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo (by norm_num)
    have hcl_pow : (cl * c ^ (2 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) =
        cl ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow hcl.le hc23_pos.le, ← Real.rpow_mul hc0.le]; norm_num
    rw [hcl_pow] at hR12
    have hpow3 : c ^ (-(1 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ))) ^ 2 = c⁻¹ := by
      rw [Real.rpow_neg hc0.le, show (c ^ (1 / 3 : ℝ))⁻¹ * ((c ^ (1 / 3 : ℝ))⁻¹) ^ 2 =
        ((c ^ (1 / 3 : ℝ)) ^ (3 : ℕ))⁻¹ by ring, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      norm_num
    have h1 : 4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤
        4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2 * c⁻¹ := by
      calc 4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2
          ≤ 4 * (cl ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 3 : ℝ))) * (Cφ ^ 2 * (c ^ (-(1 / 3 : ℝ))) ^ 2) := by
            rw [mul_pow]; gcongr
        _ = 4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2 * (c ^ (-(1 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
        _ = _ := by rw [hpow3]
    have h2 : 4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2 ≤ c := by
      have hle : 4 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2 ≤ c ^ (1 / 3 : ℝ) :=
        (le_max_right _ _).trans (by linarith only [hc13_ge])
      have h13_le_c : c ^ (1 / 3 : ℝ) ≤ c :=
        Real.rpow_le_self_of_one_le (by linarith only [hc_10000]) (by norm_num)
      exact hle.trans h13_le_c
    exact h1.trans (by rw [← div_eq_mul_inv, div_le_one hc0]; exact h2)
  have hCφ_c1 : Cφ * c ^ (-1 : ℝ) ≤ 1 / 2 := by
    have hc13_le_c : c ^ (-(1 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hc_10000]) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hc13_le_c hCφ_nn).trans (hCφ_c13.trans (by norm_num))
  have h12_rmin : (1 / 2 : ℝ) ≤ virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have hc1_pos := virasoroC1_pos
    have hp := Real.rpow_le_rpow (by positivity)
      (by linarith only [hc_rmin] : (1 / (2 * virasoroC1 ^ 2)) ^ (3 / 2 : ℝ) ≤ c) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    rw [show (virasoroC1 ^ 2)⁻¹ * (1 / 2) = 1 / (2 * virasoroC1 ^ 2) by ring,
      div_le_iff₀ (by positivity)] at hp
    linarith only [hp]
  let R_top := max R (lowerRmin virasoroC1 c)
  have hR_top_range : LowerRadiusRange virasoroC1 c R_top := by
    refine ⟨le_max_right _ _, max_le hR_hi ?_⟩
    unfold lowerRmin lowerRmax
    nlinarith only [hc23_pos, sq_nonneg virasoroC1]
  have hR_le_top : R ≤ R_top := le_max_left _ _
  obtain ⟨⟨R', hR_top_lt, hf_diff, _, hf_real, _, hφ_top⟩, _⟩ := hHolo hc_h hwf hR_top_range
  have hRρ' : R < R' := hR_le_top.trans_lt hR_top_lt
  obtain ⟨⟨ρ_ch, hrm_lt_ρ, hφ_diff⟩, hφ_im_ch, hφ_der_ch, hφ_uhat_ch, _⟩ := hCh c hc_ch
  have hR_lt_ρch : R < ρ_ch := hR_hi.trans_lt hrm_lt_ρ
  have hφ_real_R : ∀ x : ℝ, |x| ≤ R → (virasoroPhi c (x : ℂ)).im = 0 := fun x hx =>
    hφ_im_ch x (hx.trans hR_hi)
  have hφ_deriv_im0_R : ∀ x : ℝ, |x| ≤ R → (deriv (virasoroPhi c) (x : ℂ)).im = 0 := fun x hx =>
    (hφ_top x (hx.trans hR_le_top)).2.2.2.2
  have hφ_close_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖virasoroPhi c z - z‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) :=
    fun z hz => (hφ_der_ch z ((mem_closedBall_zero_iff.mp hz).trans hR_hi)).1
  have hφ_der_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (virasoroPhi c) z - 1‖ ≤ 1 / 2 :=
    fun z hz => ((hφ_der_ch z ((mem_closedBall_zero_iff.mp hz).trans hR_hi)).2).trans hCφ_c1
  have hf_real_R : ∀ x : ℝ, |x| ≤ R → (lowerF virasoroProblem virasoroPhi c g (x : ℂ)).im = 0 :=
    fun x hx => hf_real x (hx.trans hR_le_top)
  obtain ⟨hK_cont_ec, hK_diff_ec⟩ := lowerEc_holo_cont hR0.le hR_lt_ρch hφ_diff hφ_real_R hφ_der_R
  let K : ℂ → ℂ := fun u => Complex.exp (lowerEc virasoroPhi c u) - airyUpE u
  have hK_cont : ContinuousOn K (closedHalfDisc R) :=
    hK_cont_ec.cexp.sub (continuousOn_airyUpE.mono fun _ hu => hu.2)
  have hK_diff : DifferentiableOn ℂ K (openHalfDisc R) :=
    hK_diff_ec.cexp.sub fun _ hu => (differentiableAt_airyUpE hu.2).differentiableWithinAt
  have hK_circ_bd := exp_lowerEc_sub_airyUpE_circle_bound hR4 hR_lt_ρch hφ_diff hφ_real_R
    hφ_close_R hφ_der_R hCφ_step hsq_bd
  have him_bd := halfDisc_im_bound hR0 hRρ' (by positivity : 0 ≤ 8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2)
    hf_diff hf_real_R hK_cont hK_diff hK_circ_bd
  have hcoef_le : 8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ C_arc * c⁻¹ := by
    have hR12 : R ^ (-(1 / 2 : ℝ)) ≤ (cl * c ^ (2 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo (by norm_num)
    have hcl_pow : (cl * c ^ (2 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) =
        cl ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow hcl.le hc23_pos.le, ← Real.rpow_mul hc0.le]; norm_num
    rw [hcl_pow] at hR12
    have hpow3 : c ^ (-(1 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ))) ^ 2 = c⁻¹ := by
      rw [Real.rpow_neg hc0.le, show (c ^ (1 / 3 : ℝ))⁻¹ * ((c ^ (1 / 3 : ℝ))⁻¹) ^ 2 =
        ((c ^ (1 / 3 : ℝ)) ^ (3 : ℕ))⁻¹ by ring, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
      norm_num
    calc 8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2
        ≤ 8 * (cl ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 3 : ℝ))) * (Cφ ^ 2 * (c ^ (-(1 / 3 : ℝ))) ^ 2) := by
          rw [mul_pow]; gcongr
      _ = 8 * cl ^ (-(1 / 2 : ℝ)) * Cφ ^ 2 * (c ^ (-(1 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
      _ = C_arc * c⁻¹ := by dsimp [C_arc]; rw [hpow3]
  have hη_ge_half :
      (∫ θ in (0 : ℝ)..π, R * ‖lowerF virasoroProblem virasoroPhi c g (circleMap 0 R θ)‖ *
        ‖airyUpE (circleMap 0 R θ)‖) ≤ lowerEta virasoroProblem virasoroPhi c g R := by
    have hR_lt_A2 : R < virasoroAC c ^ 2 := by
      have hbv := virasoroC1_small.trans virasoroBVChoice_le
      have h4 : 4 * virasoroC1 ^ 2 < 2 * virasoroBV ^ 2 := by
        have := virasoroC1_pos; nlinarith only [hbv, this]
      rw [virasoroAC_sq c hc0.le]
      have hrm : R ≤ 4 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
        simpa [lowerRmax] using hR_hi
      nlinarith only [hrm, h4, hc23_pos]
    have hψ_cont : ContinuousOn (psiTilde virasoroProblem c g) (sphere (0 : ℂ) R) := by
      rw [funext (psiTilde_virasoroProblem hc0.le g)]
      exact (virasoroPsiTilde_analyticOnNhd (by linarith only [hc_10000]) hwf.1).continuousOn.mono
        (fun z hz => virasoro_closedBall_subset_psiDom hc0
          (mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).le.trans hR_lt_A2.le)))
    have hf_cont : ContinuousOn (lowerF virasoroProblem virasoroPhi c g) (sphere (0 : ℂ) R) :=
      hf_diff.continuousOn.mono fun z hz =>
        mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hRρ')
    exact ctEta_ge_half hR0 hψ_cont hf_cont
  have hdiff_win :
      |∫ u in (-R)..R, (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re * (K (u : ℂ)).im| ≤
        C_arc * c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R :=
    him_bd.trans (mul_le_mul hcoef_le hη_ge_half
      (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity)
      (by dsimp [C_arc]; positivity))
  obtain ⟨_, hw_res, h_all_eq⟩ := slit_phase_window_pullback hc_10000 hR4 hRρ' hR_hi hR_lt_ρch
    hCφ_c13 h12_rmin hwf hf_diff hφ_diff hφ_real_R hφ_deriv_im0_R hφ_close_R hφ_der_R hφ_uhat_ch hK_cont_ec
  have hC_eta_nn : 0 ≤ lowerEta virasoroProblem virasoroPhi c g R := by
    unfold lowerEta
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
      div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
  have h1 :
      |((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
            g t * virasoroProblem.cardyV (c / 12) t *
              lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
              Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                2 * π * c * cumulN (√(3 * t / c))))) +
        (∫ v in (0 : ℝ)..R, (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
          Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
      C_w * c ^ (-(4 / 3 : ℝ)) + C_arc * c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R := by
    dsimp only at hw_res h_all_eq
    have h_eq :
        ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
              g t * virasoroProblem.cardyV (c / 12) t *
                lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                  2 * π * c * cumulN (√(3 * t / c))))) +
          (∫ v in (0 : ℝ)..R, (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
            Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) =
        (((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
              g t * virasoroProblem.cardyV (c / 12) t *
                lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                  2 * π * c * cumulN (√(3 * t / c))))) -
          ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
              g t * virasoroProblem.cardyV (c / 12) t *
                Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                  2 * π * c * cumulN (√(3 * t / c)))))) +
          (∫ u in (-R)..R, (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re * (K (u : ℂ)).im) := by
      dsimp [K]
      simp_rw [Complex.sub_im] at h_all_eq ⊢
      rw [h_all_eq]
      ring
    rw [h_eq]
    exact (abs_add_le _ _).trans (add_le_add hw_res hdiff_win)
  exact h1.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (le_max_right C_arc C_w) (Real.rpow_nonneg hc0.le _))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_arc C_w) (inv_nonneg.mpr hc0.le))
      hC_eta_nn)).trans_eq (by ring))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_slit_phase_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_slit_phase_window_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
