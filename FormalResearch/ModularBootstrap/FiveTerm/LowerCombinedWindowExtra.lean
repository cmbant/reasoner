module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedWindow
public import FormalResearch.ModularBootstrap.FiveTerm.LowerRoscMass
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasBandBridge

/-!
# Weighted Slit-Phase Cancellation (`LowerCombinedWindowExtra`)

Proves the weighted slit-phase cancellation needed on the `R`-dependent side of
`cts:combined-residual`:
* `virasoro_slit_phase_weighted_bound`: `|X_w(R) + Y_win^w(R)| ≤ C c^{-4/3}` for
  `R ∈ [virasoroC1^2 c^{2/3}, 4 virasoroC1^2 c^{2/3}]`.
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

lemma cosh_pi_xiStar_eq : Real.cosh (π * xiStar) = √2 := by
  have h := Real.cosh_sq_sub_sinh_sq (π * xiStar)
  rw [sinh_pi_mul_xiStar, one_pow] at h
  have hp : 0 < Real.cosh (π * xiStar) := Real.cosh_pos _
  rw [← Real.sqrt_sq hp.le]
  congr 1; linarith only [h]

lemma one_sub_lowerWeps_le {c x X_hi : ℝ} (hc2 : 2 ≤ c)
    (hx_ge : xiStar ≤ x) (hx_le : x ≤ X_hi) :
    |1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY x)| ≤ (4 / slitA X_hi ^ 2) * c ^ (-2 : ℝ) := by
  have hc0 : 0 < c := by linarith only [hc2]
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  rcases eq_or_lt_of_le hx_ge with rfl | hx_gt
  · have hy0 : lowerY xiStar = 0 := by
      unfold lowerY; rw [FiveTerm.cosh_pi_xiStar, sub_self, zero_div, Real.sqrt_zero]
    have hw1 : lowerWeps (c ^ (-2 : ℝ)) 0 = 1 := by
      unfold lowerWeps lowerMt
      simp only [Complex.ofReal_zero, mul_zero, zero_pow two_ne_zero, add_zero, mul_one]
      have hne : (1 : ℂ) + ((c ^ (-2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
        rw [show (1 : ℂ) + ((c ^ (-2 : ℝ) : ℝ) : ℂ) = ((1 + c ^ (-2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [div_self hne, norm_one, one_pow]
    rw [hy0, hw1, sub_self, abs_zero]
    have := slitA_pos X_hi
    positivity
  · have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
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
      unfold mtDen; field_simp [hden_pos.ne']; ring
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
        nlinarith only [hesq, hbd, hε0]
      linarith only [h1, h2]
    have ha_ge : slitA X_hi ≤ a := by
      unfold slitA
      have hcosh : Real.cosh (π * x) ≤ Real.cosh (π * X_hi) :=
        Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (xiStar_pos.le.trans hx_gt.le)),
            abs_of_nonneg (mul_nonneg Real.pi_pos.le ((xiStar_pos.le.trans hx_gt.le).trans hx_le))]
          exact mul_le_mul_of_nonneg_left hx_le Real.pi_pos.le)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity [Real.cosh_pos (π * x)])
        (by linarith)
    have ha2_ge : slitA X_hi ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (slitA_pos X_hi).le ha_ge 2
    have hden_pos : 0 < mtDen ε a := lt_of_lt_of_le (sq_pos_of_pos ha_pos) hden_ge
    rw [hsub_eq, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    calc (2 * a * (1 - a) * ε + (2 - a - a ^ 2) * ε ^ 2) / mtDen ε a
        ≤ (4 * ε) / (slitA X_hi ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos (slitA_pos X_hi)) (ha2_ge.trans hden_ge)
      _ = (4 / slitA X_hi ^ 2) * ε := by ring

lemma uChart_continuousOn_deltaImg {c a b : ℝ} (hc0 : 0 < c)
    (hab : a ≤ b) (hA2 : ∀ ut ∈ Icc a b, |ut| ≤ virasoroAC c ^ 2) :
    ContinuousOn (fun t : ℝ => virasoroUChart c (t / c)) (virasoroDeltaChart c '' uIcc a b) := by
  rintro t ⟨ut, hut, rfl⟩
  rw [uIcc_of_le hab] at hut
  have hdiv := virasoroDeltaChart_div_mem hc0 (hA2 ut hut)
  have hξ_open : ((virasoroDeltaChart c ut / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |virasoroDeltaChart c ut / c - xiBar| ≤ virasoroChartR0 :=
      abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
    exact h1.trans_lt (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
  unfold virasoroUChart
  have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
    (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt

lemma deltaChart_deriv_continuousOn {c a b : ℝ} (hc0 : 0 < c)
    (hab : a ≤ b) (hA2 : ∀ ut ∈ Icc a b, |ut| ≤ virasoroAC c ^ 2) :
    ContinuousOn (deriv (virasoroDeltaChart c)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  let G : ℝ → ℝ := fun ut => c ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((ut * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re
  have hG : ContinuousOn G (Icc a b) := fun ut hut => by
    have hw : ((ut * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) ∈ ball (0 : ℂ) virasoroRUInf := by
      have h1 := virasoro_u_mem_open_ball hc0 (u := (ut : ℂ))
        (mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hA2 ut hut))
      rwa [← Complex.ofReal_mul] at h1
    have hd_at := ((virasoroXiInf_an _ hw).deriv).continuousAt
    have h_of_mul : Continuous (fun r : ℝ => ((r * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
    exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (hd_at.comp_of_eq (h_of_mul.continuousAt (x := ut)) rfl))).continuousWithinAt
  exact hG.congr fun ut hut => (virasoroDeltaChart_hasDerivAt hc0 (hA2 ut hut)).deriv

lemma uhat_continuousOn_band {c : ℝ} (hc_10000 : 10000 ≤ c)
    (hc_min : 16 ≤ lowerRmin virasoroC1 c) :
    ContinuousOn (virasoroUhat c) (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) := by
  have hc0 : 0 < c := by linarith only [hc_10000]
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
      (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) (ball 0 chartParams.ρ_ψ) := by
    intro w hw
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by unfold virasoroMu; have := betaTip_pos; positivity)]
    have hmu_le : virasoroMu c * |w| ≤ 5 * virasoroC1 ^ 2 * betaTip⁻¹ := by
      unfold virasoroMu
      have hwabs : |w| ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
        have h12 : (1 / 2 : ℝ) ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
          unfold lowerRmin at hc_min; linarith only [hc_min]
        exact abs_le.mpr ⟨hw.1, hw.2.trans h12⟩
      have hmu_nn : 0 ≤ betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) := by
        have := betaTip_pos; positivity
      calc betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * |w|
          ≤ betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * (5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) := by gcongr
        _ = 5 * virasoroC1 ^ 2 * betaTip⁻¹ * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
        _ = 5 * virasoroC1 ^ 2 * betaTip⁻¹ := by rw [← Real.rpow_add hc0]; norm_num
    exact hmu_le.trans_lt (lt_of_le_of_lt hc1_r0 chartParams.hrψ_lt)
  refine continuousOn_id.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (hψc.comp (Complex.continuous_ofReal.continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn (mapsTo_univ _ _)) hmaps)))

lemma virasoroUhat_sub_id_le_half {c ut : ℝ} (hc_10000 : 10000 ≤ c)
    (hc_min : 16 ≤ lowerRmin virasoroC1 c)
    (hc_strip : (2 * betaTip * chartParams.M_ψ + 2) ^ 3 + 1 ≤ c)
    (hut : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut) (hut0 : ut ≤ 1 / 2) :
    |virasoroUhat c ut - ut| ≤ 1 / 2 := by
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hβ := betaTip_pos
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le (-2)
  have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (10000 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith only [hc_10000])
      _ ≤ 1 / 4 := by norm_num
  have h1_r0 : virasoroC1 ≤ √(chartParams.r_ψ * betaTip / 16) := (min_le_right _ _).trans (min_le_left _ _)
  have hnn_r0 : 0 ≤ chartParams.r_ψ * betaTip / 16 := by have := chartParams.hrψ_pos; positivity
  have hsq_r0 : virasoroC1 ^ 2 ≤ chartParams.r_ψ * betaTip / 16 :=
    (pow_le_pow_left₀ virasoroC1_pos.le h1_r0 2).trans_eq (Real.sq_sqrt hnn_r0)
  have h516 : 5 * virasoroC1 ^ 2 * betaTip⁻¹ ≤ chartParams.r_ψ := by
    calc 5 * virasoroC1 ^ 2 * betaTip⁻¹
        ≤ 5 * (chartParams.r_ψ * betaTip / 16) * betaTip⁻¹ := by gcongr
      _ = 5 / 16 * chartParams.r_ψ := by field_simp [hβ.ne']
      _ ≤ chartParams.r_ψ := by linarith only [chartParams.hrψ_pos]
  have h_mu_le : virasoroMu c * |ut| ≤ chartParams.r_ψ := by
    unfold virasoroMu
    have hut_abs : |ut| ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      have h12 : (1 / 2 : ℝ) ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
        unfold lowerRmin at hc_min; linarith only [hc_min]
      exact abs_le.mpr ⟨hut, hut0.trans h12⟩
    calc betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * |ut|
        ≤ betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)) * (5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = 5 * virasoroC1 ^ 2 * betaTip⁻¹ * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
      _ = 5 * virasoroC1 ^ 2 * betaTip⁻¹ := by rw [← Real.rpow_add hc0]; norm_num
      _ ≤ chartParams.r_ψ := h516
  have hψ_cb : ((virasoroMu c * ut : ℝ) : ℂ) ∈ closedBall (0 : ℂ) chartParams.r_ψ := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by unfold virasoroMu; exact mul_pos (inv_pos.mpr hβ) (Real.rpow_pos_of_pos hc0 _))]
    exact h_mu_le
  have hψ_bd := ((chartParams.hψ_spec (c ^ (-2 : ℝ)) hε0 hε1).2.2.1 _ hψ_cb).1
  have hre_bd : |(virasoroPsiEps (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re| ≤ chartParams.M_ψ :=
    (Complex.abs_re_le_norm _).trans hψ_bd
  have hlam_bd : virasoroLam c * chartParams.M_ψ ≤ 1 / 2 := by
    have hmψ := chartParams.hMψ_nn
    have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
    have hbase : ((2 * betaTip * chartParams.M_ψ + 2 : ℝ) ^ (3 : ℕ)) ≤ c := by linarith only [hc_strip]
    have hpw := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hpw
    norm_num at hpw
    have hbm : 2 * betaTip * chartParams.M_ψ ≤ c ^ (1 / 3 : ℝ) := by linarith only [hpw]
    unfold virasoroLam
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv]
    calc betaTip * (c ^ (1 / 3 : ℝ))⁻¹ * chartParams.M_ψ
        = (2 * betaTip * chartParams.M_ψ) / (2 * c ^ (1 / 3 : ℝ)) := by ring
      _ ≤ c ^ (1 / 3 : ℝ) / (2 * c ^ (1 / 3 : ℝ)) := by gcongr
      _ = 1 / 2 := by field_simp [hc13_pos.ne']
  have hlam_nn : 0 ≤ virasoroLam c := by unfold virasoroLam; positivity
  unfold virasoroUhat fjUhat virasoroPsiChart
  rw [show ut + virasoroLam c * (virasoroPsiEps (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re - ut =
    virasoroLam c * (virasoroPsiEps (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re by ring,
    abs_mul, abs_of_nonneg hlam_nn]
  exact (mul_le_mul_of_nonneg_left hre_bd hlam_nn).trans hlam_bd

private lemma lowerEc_K_ut_sin_eq {c ut : ℝ} (hc2 : 2 ≤ c)
    (hut_lo : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut) (hut_neg : ut < 0) :
    let x := √(3 * virasoroDeltaChart c ut / c)
    (Complex.exp ((4 / 3 : ℂ) * (ut : ℂ) * airyUpSqrt (ut : ℂ) +
      2 * airyUpSqrt (ut : ℂ) * ((virasoroUhat c ut : ℂ) - (ut : ℂ)))).im =
      Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) - 2 * π * c * cumulN x) := by
  intro x
  have hc0 : 0 < c := by linarith only [hc2]
  have hv_pos : 0 < -ut := by linarith only [hut_neg]
  have hsqrt : airyUpSqrt (ut : ℂ) = ((√(-ut) : ℝ) : ℂ) * I := by
    simpa only [neg_neg] using airyUpSqrt_ofReal_neg hv_pos
  rw [hsqrt]
  set u : ℝ := virasoroUhat c ut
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

lemma continuousOn_lowerSc_Ioi_delta0 {c : ℝ} (hc_10000 : 10000 ≤ c) :
    ContinuousOn (fun t : ℝ => lowerSc Gout c (√(3 * t / c))) (Ioi (virasoroDeltaChart c 0)) := by
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; positivity)
  have hΔ0_eq : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have h3eq : 3 * virasoroDeltaChart c 0 / c = xiStar ^ 2 := by rw [hΔ0_eq]; field_simp [hc0.ne']
  obtain ⟨_, _, hWθ⟩ := lowerWeps_unwrappedTheta_deriv_bounds
  obtain ⟨_, _, θ', _, hspec⟩ := hWθ hc_10000
  have hW_c : ContinuousOn (fun ζ => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ))) (Ioi 0) :=
    fun ζ hζ => (hspec hζ).1.continuousAt.continuousWithinAt
  have hθ_c : ContinuousOn (fun ζ => unwrappedTheta (c ^ (-2 : ℝ)) (xOfZeta c ζ)) (Ioi 0) :=
    fun ζ hζ => (hspec hζ).2.2.1.continuousAt.continuousWithinAt
  let ζOfT : ℝ → ℝ := fun t => c * cumulN (√(3 * t / c))
  have hζ_cont : ContinuousOn ζOfT (Ioi (virasoroDeltaChart c 0)) := by
    have hx_c : ContinuousOn (fun t : ℝ => √(3 * t / c)) (Ioi (virasoroDeltaChart c 0)) :=
      ((continuousOn_const.mul continuousOn_id).div_const c).sqrt
    refine continuousOn_const.mul (continuousOn_cumulN.comp hx_c fun t ht => ?_)
    have hlt : virasoroDeltaChart c 0 < t := mem_Ioi.mp ht
    have h_gt : xiStar < √(3 * t / c) := by
      rw [← Real.sqrt_sq xiStar_pos.le, ← h3eq]
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith only [hΔ0_pos]) hc0.le)
        (div_lt_div_of_pos_right (by linarith only [hlt]) hc0)
    exact h_gt.le
  have hζ_maps : MapsTo ζOfT (Ioi (virasoroDeltaChart c 0)) (Ioi 0) := fun t ht => by
    have hlt : virasoroDeltaChart c 0 < t := mem_Ioi.mp ht
    have h_gt : xiStar < √(3 * t / c) := by
      rw [← Real.sqrt_sq xiStar_pos.le, ← h3eq]
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith only [hΔ0_pos]) hc0.le)
        (div_lt_div_of_pos_right (by linarith only [hlt]) hc0)
    have hcum := cumulN_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h_gt.le) h_gt
    rw [cumulN_xiStar] at hcum
    exact mul_pos hc0 hcum
  have h_eq : EqOn (fun t : ℝ => lowerSc Gout c (√(3 * t / c)))
      (fun t : ℝ => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c (ζOfT t))) *
        Real.sin (unwrappedTheta (c ^ (-2 : ℝ)) (xOfZeta c (ζOfT t)) - 2 * π * ζOfT t))
      (Ioi (virasoroDeltaChart c 0)) := fun t ht => by
    have hlt : virasoroDeltaChart c 0 < t := mem_Ioi.mp ht
    have hx_gt : xiStar < √(3 * t / c) := by
      rw [← Real.sqrt_sq xiStar_pos.le, ← h3eq]
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith only [hΔ0_pos]) hc0.le)
        (div_lt_div_of_pos_right (by linarith only [hlt]) hc0)
    have hζ_pos : 0 < ζOfT t := hζ_maps ht
    obtain ⟨hxζ_gt, hcumζ, _⟩ := xOfZeta_spec hc0 hζ_pos
    have hx_eq : xOfZeta c (ζOfT t) = √(3 * t / c) := by
      apply cumulN_strictMonoOn.injOn (Set.mem_Ici.mpr hxζ_gt.le) (Set.mem_Ici.mpr hx_gt.le)
      exact mul_left_cancel₀ hc0.ne' hcumζ
    dsimp only; unfold lowerSc
    rw [hx_eq, sin_lowerThetaEps_eq (Real.rpow_nonneg hc0.le (-2)) hx_gt]
    congr 2; dsimp [ζOfT]; ring
  refine ContinuousOn.congr ?_ h_eq
  exact (hW_c.comp hζ_cont hζ_maps).mul
    (Real.continuous_sin.comp_continuousOn ((hθ_c.comp hζ_cont hζ_maps).sub (continuousOn_const.mul hζ_cont)))

lemma lowerWR_bd_of_abs_le {R w : ℝ} (hR0 : 0 < R) (hw : |w| ≤ R) :
    0 ≤ lowerWR R w ∧ lowerWR R w ≤ 1 ∧ lowerWR R w ≤ 2 * (w / R) ^ 12 := by
  have hp0 : 0 ≤ (w / R) ^ 12 := (by decide : Even 12).pow_nonneg _
  have hp1 : (w / R) ^ 12 ≤ 1 := by
    have h1 : |w / R| ≤ 1 := by rw [abs_div, abs_of_pos hR0]; exact (div_le_one hR0).mpr hw
    have h12 := pow_le_pow_left₀ (abs_nonneg _) h1 12
    rwa [(by decide : Even 12).pow_abs, one_pow] at h12
  unfold lowerWR lowerW6
  have hneg : ((-w) / R) ^ 12 = (w / R) ^ 12 := by rw [neg_div, (by decide : Even 12).neg_pow]
  rw [hneg]
  have halg : 1 - (1 - (w / R) ^ 12) ^ 2 = (w / R) ^ 12 * (2 - (w / R) ^ 12) := by ring
  rw [halg]
  refine ⟨mul_nonneg hp0 (by linarith only [hp1]), ?_, ?_⟩
  · have : (w / R) ^ 12 * (2 - (w / R) ^ 12) = 1 - (1 - (w / R) ^ 12) ^ 2 := by ring
    rw [this]; linarith only [sq_nonneg (1 - (w / R) ^ 12)]
  · nlinarith only [hp0]

/-! ### 1. Weighted slit-phase cancellation `virasoro_slit_phase_weighted_bound` -/

private lemma weighted_tail_v_int_bd {c T R K_M v₁ R' : ℝ} {g : ℝ → ℝ}
    (hc_10000 : 10000 ≤ c) (hR : LowerRadiusRange virasoroC1 c R)
    (hR_AThr : 2 * (virasoroAThr + 1) ≤ R) (hR_AC : R ≤ virasoroAC c ^ 2)
    (hT_lo : virasoroDeltaChart c 0 ≤ T) (hT_R : T ≤ virasoroDeltaChart c (-R))
    (hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr))
    (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    (hmom_bd : virasoroBandB1 c R T g + virasoroBandB2 c R g ≤ K_M * c ^ (-(1 / 3 : ℝ)))
    (hM_pos : 0 < virasoroProblem.cardyNorm (c / 12) g)
    (hv1_4 : 4 ≤ v₁) (hR_v1 : v₁ ≤ R) (hRR' : R < R')
    (hf_diff : DifferentiableOn ℂ (lowerF virasoroProblem virasoroPhi c g) (ball 0 R'))
    (hL1_neg : ∫ v in (0 : ℝ)..R, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ ≤ 1)
    (hψ_re_cont_A2 : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)))
    (hφR_deriv : ∀ u : ℝ, u ∈ Icc (-R) R → HasDerivAt (fun x : ℝ => (virasoroPhi c (x : ℂ)).re)
      ((deriv (virasoroPhi c) (u : ℂ)).re) u)
    (hφR_deriv_pos : ∀ u : ℝ, u ∈ Icc (-R) R → (1 / 2 : ℝ) ≤ (deriv (virasoroPhi c) (u : ℂ)).re)
    (hφR_deriv_cont : ContinuousOn (fun u : ℝ => (deriv (virasoroPhi c) (u : ℂ)).re) (Icc (-R) R))
    (hφR_strictMono : StrictMonoOn (fun u : ℝ => (virasoroPhi c (u : ℂ)).re) (Icc (-R) R))
    (h_phiR_diff : ∀ u : ℝ, u ∈ Icc (-R) R → |(virasoroPhi c (u : ℂ)).re - u| ≤ 1 / 4)
    (h_band_phiR : ∀ u : ℝ, u ∈ Icc (-R) R → -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ (virasoroPhi c (u : ℂ)).re ∧
      |(virasoroPhi c (u : ℂ)).re| ≤ virasoroAC c ^ 2)
    (hF_re_eq : ∀ u : ℝ, u ∈ Icc (-R) R → (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re =
      (psiTilde virasoroProblem c g ((virasoroPhi c (u : ℂ)).re : ℂ)).re *
        (deriv (virasoroPhi c) (u : ℂ)).re) :
    ∫ v in v₁..R, (v / R) * |(lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re| ≤
      (virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) + 2 * K_M * c ^ (-(1 / 3 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc1_pos := virasoroC1_pos
  have ha_shift : virasoroProblem.totalShift ≤ c / 12 := by rw [virasoroProblem_totalShift]; linarith only [hc_10000]
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; positivity)
  have hR0 : 0 < R := by linarith only [hv1_4, hR_v1]
  have hv1_pos : 0 < v₁ := by linarith only [hv1_4]
  have hrmin_pos : 0 < lowerRmin virasoroC1 c := by unfold lowerRmin; positivity
  let φR : ℝ → ℝ := fun u => (virasoroPhi c (u : ℂ)).re
  let φR' : ℝ → ℝ := fun u => (deriv (virasoroPhi c) (u : ℂ)).re
  let F_re : ℝ → ℝ := fun u => (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re
  have hF_re_cont : ContinuousOn F_re (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hRR')
  let v₂ : ℝ := virasoroAThr + 1
  have hv2_ge : v₁ ≤ v₂ ∨ v₂ ≤ v₁ := le_total v₁ v₂
  have hv2_le_R : v₂ ≤ R := by linarith only [hR_AThr, virasoroAThr_pos]
  have h_F_cont_neg : ContinuousOn (fun v : ℝ => (v / R) * |F_re (-v)|) (Icc 0 R) := by
    have hF_neg : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc 0 R) :=
      hF_re_cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hR0]⟩
    exact ((continuous_id.div_const R).continuousOn).mul hF_neg.abs
  have hi_vR : IntervalIntegrable (fun v => (v / R) * |F_re (-v)|) volume v₁ R :=
    (h_F_cont_neg.mono (Icc_subset_Icc_left hv1_pos.le)).intervalIntegrable_of_Icc hR_v1
  -- Split at `max v₁ v₂`
  let v_cut : ℝ := max v₁ v₂
  have hvcut_mem : v_cut ∈ uIcc v₁ R := by
    rw [uIcc_of_le hR_v1]; exact ⟨le_max_left _ _, max_le hR_v1 hv2_le_R⟩
  have h_sp := intervalIntegral.integral_add_adjacent_intervals
    (hi_vR.mono_set (uIcc_subset_uIcc_left hvcut_mem))
    (hi_vR.mono_set (uIcc_subset_uIcc_right hvcut_mem))
  have hv_cut_le_R : v_cut ≤ R := max_le hR_v1 hv2_le_R
  have h_left_part : ∫ v in v₁..v_cut, (v / R) * |F_re (-v)| ≤
      (virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by
    rcases le_total v₂ v₁ with hle | hlt
    · have hvcut_eq : v_cut = v₁ := max_eq_left hle
      rw [hvcut_eq, intervalIntegral.integral_same]
      have := virasoroAThr_pos; positivity
    · have hvcut_eq : v_cut = v₂ := max_eq_right hlt
      rw [hvcut_eq]
      have hi_norm : IntervalIntegrable (fun v => (v₂ / R) * ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖)
          volume v₁ v₂ :=
        ((continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
          fun v hv => mem_ball_zero_iff.mpr (by
            dsimp only [Function.comp_def]; rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv1_pos.le.trans hv.1)]
            exact (hv.2.trans hv2_le_R).trans_lt hRR'))).const_mul _).intervalIntegrable_of_Icc hlt
      have h_L1_sub : ∫ v in v₁..v₂, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ ≤ 1 := by
        have hi_full : IntervalIntegrable (fun v => ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖) volume 0 R :=
          (continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp
            (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
            fun v hv => mem_ball_zero_iff.mpr (by
              dsimp only [Function.comp_def]; rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2.trans_lt hRR'))).intervalIntegrable_of_Icc hR0.le
        have hv1m : v₁ ∈ uIcc 0 R := by rw [uIcc_of_le hR0.le]; exact ⟨hv1_pos.le, hR_v1⟩
        have hv2m : v₂ ∈ uIcc v₁ R := by rw [uIcc_of_le hR_v1]; exact ⟨hlt, hv2_le_R⟩
        have hsp1 := intervalIntegral.integral_add_adjacent_intervals
          (hi_full.mono_set (uIcc_subset_uIcc_left hv1m)) (hi_full.mono_set (uIcc_subset_uIcc_right hv1m))
        have hsp2 := intervalIntegral.integral_add_adjacent_intervals
          ((hi_full.mono_set (uIcc_subset_uIcc_right hv1m)).mono_set (uIcc_subset_uIcc_left hv2m))
          ((hi_full.mono_set (uIcc_subset_uIcc_right hv1m)).mono_set (uIcc_subset_uIcc_right hv2m))
        have hnn1 : 0 ≤ ∫ v in (0 : ℝ)..v₁, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ :=
          intervalIntegral.integral_nonneg hv1_pos.le fun _ _ => norm_nonneg _
        have hnn2 : 0 ≤ ∫ v in v₂..R, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ :=
          intervalIntegral.integral_nonneg hv2_le_R fun _ _ => norm_nonneg _
        linarith only [hsp1, hsp2, hnn1, hnn2, hL1_neg]
      have hv2_nn : 0 ≤ v₂ := by dsimp [v₂]; have := virasoroAThr_pos; positivity
      have hv2R_le : v₂ / R ≤ (virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by
        have h1 : R⁻¹ ≤ (virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))⁻¹ :=
          inv_anti₀ hrmin_pos hR.1
        have h2 : (virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))⁻¹ = virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by
          rw [mul_inv, Real.rpow_neg hc1_pos.le, Real.rpow_neg hc0.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc v₂ / R = v₂ * R⁻¹ := div_eq_mul_inv _ _
          _ ≤ v₂ * (virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left (h1.trans_eq h2) hv2_nn
          _ = (virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by dsimp [v₂]; ring
      have hi_vR_12 : IntervalIntegrable (fun v => (v / R) * |F_re (-v)|) volume v₁ v₂ :=
        (h_F_cont_neg.mono (Icc_subset_Icc hv1_pos.le hv2_le_R)).intervalIntegrable_of_Icc hlt
      calc ∫ v in v₁..v₂, (v / R) * |F_re (-v)|
          ≤ ∫ v in v₁..v₂, (v₂ / R) * ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ := by
            refine intervalIntegral.integral_mono_on hlt hi_vR_12 hi_norm fun v hv => ?_
            exact mul_le_mul (div_le_div_of_nonneg_right hv.2 hR0.le) (Complex.abs_re_le_norm _)
              (abs_nonneg _) (div_nonneg hv2_nn hR0.le)
        _ = (v₂ / R) * ∫ v in v₁..v₂, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (v₂ / R) * 1 := mul_le_mul_of_nonneg_left h_L1_sub (div_nonneg hv2_nn hR0.le)
        _ ≤ (virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by linarith only [hv2R_le]
  -- Right part: `[v_cut, R]`. Here `φR (-v) ≤ -virasoroAThr`, so `Δ(φR(-v)) ≥ T`, `F_re(-v) ≥ 0`
  have h_right_part : ∫ v in v_cut..R, (v / R) * |F_re (-v)| ≤ 2 * K_M * c ^ (-(1 / 3 : ℝ)) := by
    have hvcut_ge_1 : 1 ≤ v_cut := by linarith only [hv1_4, le_max_left v₁ v₂]
    have h_phi_neg : ∀ v ∈ Icc v_cut R, φR (-v) ≤ -virasoroAThr ∧
        v ≤ 2 * (-φR (-v)) ∧ -v ∈ Icc (-R) R := fun v hv => by
      have hv_mem : -v ∈ Icc (-R) R := ⟨by linarith only [hv.2], by linarith only [hv.1, hvcut_ge_1, hR0]⟩
      have h1 := abs_le.mp (h_phiR_diff (-v) hv_mem)
      have hv_ge_thr : virasoroAThr + 1 ≤ v := (le_max_right v₁ v₂).trans hv.1
      have hv_ge_1 : 1 ≤ v := hvcut_ge_1.trans hv.1
      refine ⟨by linarith only [h1.2, hv_ge_thr], by linarith only [h1.2, hv_ge_1], hv_mem⟩
    have h_F_eq_t : ∀ v ∈ Icc v_cut R,
        (v / R) * |F_re (-v)| =
          (v / R) * (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re * φR' (-v) := fun v hv => by
      have hpn := h_phi_neg v hv
      have hA2 := (h_band_phiR (-v) hpn.2.2).2
      have hΔ_ge_T : T ≤ virasoroDeltaChart c (φR (-v)) := by
        have hthr_m : -virasoroAThr ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
          have h1 := virasoroAThr_pos; have h2 : virasoroAThr ≤ R := by linarith only [hR_AThr, h1]
          exact ⟨by linarith only [h2, hR_AC], by linarith only [h1, sq_nonneg (virasoroAC c)]⟩
        exact hT_hi.trans ((virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2) hthr_m hpn.1)
      have hψ_nn : 0 ≤ (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re := by
        rw [psiTilde_re_ofReal virasoroProblem hc0 hwf.1 hA2]
        have hΔ_pos := virasoroDeltaChart_pos hc0 hA2
        have hg_nn := hwf.2.2.2 _ hΔ_ge_T
        have hV_nn := virasoroProblem.cardyV_nonneg ha_shift hΔ_pos.le
        have hder_nonpos : deriv (virasoroDeltaChart c) (φR (-v)) ≤ 0 :=
          (virasoroDeltaChart_deriv_le hc0 (abs_le.mp hA2)).trans (mul_nonpos_of_nonpos_of_nonneg
            (by have := cStar_pos; linarith only [this]) (Real.rpow_nonneg hc0.le _))
        have hneg_prod : g (virasoroDeltaChart c (φR (-v))) *
            virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c (φR (-v))) *
            deriv (virasoroDeltaChart c) (φR (-v)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg_nn hV_nn) hder_nonpos
        have hinv_pos : 0 < (virasoroProblem.cardyNorm (c / 12) g)⁻¹ := inv_pos.mpr hM_pos
        nlinarith only [hneg_prod, hinv_pos]
      have hφ'_pos : 0 ≤ φR' (-v) := by linarith only [hφR_deriv_pos (-v) hpn.2.2]
      dsimp only [F_re, φR, φR']
      rw [hF_re_eq (-v) hpn.2.2, abs_of_nonneg (mul_nonneg hψ_nn hφ'_pos)]
      ring
    have h_le_ut :
        ∫ v in v_cut..R, (v / R) * |F_re (-v)| ≤
          2 * ∫ ut in (φR (-R))..(φR (-v_cut)),
            min 1 ((-ut) / R) * (psiTilde virasoroProblem c g (ut : ℂ)).re := by
      have hφ_le_cut : φR (-R) ≤ φR (-v_cut) :=
        hφR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩
          ⟨by linarith only [hv_cut_le_R], by linarith only [hvcut_ge_1, hR0]⟩ (by linarith only [hv_cut_le_R])
      -- Pull back `v ∈ [v_cut, R]` to `ut ∈ [φR(-R), φR(-v_cut)]`
      have h_F_le : ∀ v ∈ Icc v_cut R,
          (v / R) * |F_re (-v)| ≤
            2 * (min 1 ((-φR (-v)) / R) * (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re) * φR' (-v) := by
        intro v hv
        rw [h_F_eq_t v hv]
        have hpn := h_phi_neg v hv
        have hA2 := (h_band_phiR (-v) hpn.2.2).2
        have hΔ_ge_T : T ≤ virasoroDeltaChart c (φR (-v)) := by
          have hthr_m : -virasoroAThr ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
            have h1 := virasoroAThr_pos; have h2 : virasoroAThr ≤ R := by linarith only [hR_AThr, h1]
            exact ⟨by linarith only [h2, hR_AC], by linarith only [h1, sq_nonneg (virasoroAC c)]⟩
          exact hT_hi.trans ((virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hA2) hthr_m hpn.1)
        have hψ_nn : 0 ≤ (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re := by
          rw [psiTilde_re_ofReal virasoroProblem hc0 hwf.1 hA2]
          have hΔ_pos := virasoroDeltaChart_pos hc0 hA2
          have hg_nn := hwf.2.2.2 _ hΔ_ge_T
          have hV_nn := virasoroProblem.cardyV_nonneg ha_shift hΔ_pos.le
          have hder_nonpos : deriv (virasoroDeltaChart c) (φR (-v)) ≤ 0 :=
            (virasoroDeltaChart_deriv_le hc0 (abs_le.mp hA2)).trans (mul_nonpos_of_nonpos_of_nonneg
              (by have := cStar_pos; linarith only [this]) (Real.rpow_nonneg hc0.le _))
          have hneg_prod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg_nn hV_nn) hder_nonpos
          nlinarith only [hneg_prod, inv_pos.mpr hM_pos]
        have hφ'_pos : 0 ≤ φR' (-v) := by linarith only [hφR_deriv_pos (-v) hpn.2.2]
        have hmin_ge : v / R ≤ 2 * min 1 ((-φR (-v)) / R) := by
          rw [mul_min_of_nonneg _ _ (by norm_num)]
          exact le_min (by calc v / R ≤ 1 := (div_le_one hR0).mpr hv.2
            _ ≤ 2 * 1 := by norm_num) (by
            rw [show 2 * ((-φR (-v)) / R) = (2 * (-φR (-v))) / R by ring]
            exact div_le_div_of_nonneg_right hpn.2.1 hR0.le)
        calc (v / R) * (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re * φR' (-v)
            ≤ (2 * min 1 ((-φR (-v)) / R)) * (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re * φR' (-v) := by
              gcongr
          _ = 2 * (min 1 ((-φR (-v)) / R) * (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re) * φR' (-v) := by ring
      have h_neg_cov :
          ∫ v in v_cut..R, (2 * (min 1 ((-φR (-v)) / R) *
              (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re) * φR' (-v)) =
            2 * ∫ ut in (φR (-R))..(φR (-v_cut)),
              min 1 ((-ut) / R) * (psiTilde virasoroProblem c g (ut : ℂ)).re := by
        have hcomp := intervalIntegral.integral_comp_neg (a := v_cut) (b := R)
          (fun u => 2 * (min 1 ((-φR u) / R) * (psiTilde virasoroProblem c g (φR u : ℂ)).re) * φR' u)
        rw [hcomp]
        have h_pull :
            ∫ u in (-R)..(-v_cut), 2 * (min 1 ((-φR u) / R) *
                (psiTilde virasoroProblem c g (φR u : ℂ)).re) * φR' u =
              2 * ∫ u in (-R)..(-v_cut), (min 1 ((-φR u) / R) *
                (psiTilde virasoroProblem c g (φR u : ℂ)).re) * φR' u := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => by ring
        rw [h_pull]; congr 1
        have himg_u : φR '' uIcc (-R) (-v_cut) ⊆ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
          rintro ut ⟨u, hu, rfl⟩
          rw [uIcc_of_le (by linarith only [hv_cut_le_R])] at hu
          exact abs_le.mp (h_band_phiR u ⟨hu.1, hu.2.trans (by linarith only [hvcut_ge_1, hR0])⟩).2
        have hcont_ut : ContinuousOn (fun ut : ℝ => min 1 ((-ut) / R) *
            (psiTilde virasoroProblem c g (ut : ℂ)).re) (φR '' uIcc (-R) (-v_cut)) :=
          ((continuous_const.min (continuous_neg.div_const R)).continuousOn).mul (hψ_re_cont_A2.mono himg_u)
        exact intervalIntegral.integral_comp_mul_deriv'
          (fun u hu => hφR_deriv u (by
            rw [uIcc_of_le (by linarith only [hv_cut_le_R])] at hu
            exact ⟨hu.1, hu.2.trans (by linarith only [hvcut_ge_1, hR0])⟩))
          (hφR_deriv_cont.mono (by
            rw [uIcc_of_le (by linarith only [hv_cut_le_R])]
            exact Icc_subset_Icc_right (by linarith only [hvcut_ge_1, hR0])))
          hcont_ut
      have hi_rhs : IntervalIntegrable
          (fun v => 2 * (min 1 ((-φR (-v)) / R) * (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re) * φR' (-v))
          volume v_cut R := by
        have hcont_r : ContinuousOn (fun v => 2 * (min 1 ((-φR (-v)) / R) *
            (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re) * φR' (-v)) (Icc v_cut R) := by
          have hφ_c : ContinuousOn φR (Icc (-R) R) :=
            fun u hu => (hφR_deriv u hu).continuousAt.continuousWithinAt
          have hφ_neg_c : ContinuousOn (fun v : ℝ => φR (-v)) (Icc v_cut R) :=
            hφ_c.comp continuous_neg.continuousOn
              fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hvcut_ge_1, hR0]⟩
          have hφ'_neg_c : ContinuousOn (fun v : ℝ => φR' (-v)) (Icc v_cut R) :=
            hφR_deriv_cont.comp continuous_neg.continuousOn
              fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hvcut_ge_1, hR0]⟩
          have hψ_neg_c : ContinuousOn (fun v : ℝ => (psiTilde virasoroProblem c g (φR (-v) : ℂ)).re) (Icc v_cut R) :=
            hψ_re_cont_A2.comp hφ_neg_c fun v hv =>
              abs_le.mp (h_band_phiR (-v) ⟨by linarith only [hv.2], by linarith only [hv.1, hvcut_ge_1, hR0]⟩).2
          exact (continuousOn_const.mul (((continuous_const.min (continuous_neg.div_const R)).continuousOn.comp
            hφ_neg_c (mapsTo_univ _ _)).mul hψ_neg_c)).mul hφ'_neg_c
        exact hcont_r.intervalIntegrable_of_Icc hv_cut_le_R
      have hi_lhs := hi_vR.mono_set (uIcc_subset_uIcc_right hvcut_mem)
      exact (intervalIntegral.integral_mono_on hv_cut_le_R hi_lhs hi_rhs h_F_le).trans_eq h_neg_cov
    -- Change variables `ut ↦ t` on `[φR(-R), φR(-v_cut)]` and compare with `B₁(R) + B₂(R)`
    have h_ut_to_B :
        ∫ ut in (φR (-R))..(φR (-v_cut)),
            min 1 ((-ut) / R) * (psiTilde virasoroProblem c g (ut : ℂ)).re ≤
          virasoroBandB1 c R T g + virasoroBandB2 c R g := by
      have hφ_le_cut : φR (-R) ≤ φR (-v_cut) :=
        hφR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩
          ⟨by linarith only [hv_cut_le_R], by linarith only [hvcut_ge_1, hR0]⟩ (by linarith only [hv_cut_le_R])
      have hut_A2_cut : ∀ ut ∈ Icc (φR (-R)) (φR (-v_cut)), |ut| ≤ virasoroAC c ^ 2 := fun ut hut =>
        abs_le.mpr ⟨(abs_le.mp (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2).1.trans hut.1,
          hut.2.trans (abs_le.mp (h_band_phiR (-v_cut) ⟨by linarith only [hv_cut_le_R],
            by linarith only [hvcut_ge_1, hR0]⟩).2).2⟩
      have hd_all : ∀ ut ∈ uIcc (φR (-R)) (φR (-v_cut)),
          HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) ut) ut := fun ut hut => by
        rw [uIcc_of_le hφ_le_cut] at hut
        exact (virasoroDeltaChart_hasDerivAt hc0 (hut_A2_cut ut hut)).differentiableAt.hasDerivAt
      have hcont_der := deltaChart_deriv_continuousOn hc0 hφ_le_cut hut_A2_cut
      have h_uCh := uChart_continuousOn_deltaImg hc0 hφ_le_cut hut_A2_cut
      have himg_cut : virasoroDeltaChart c '' uIcc (φR (-R)) (φR (-v_cut)) =
          Icc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))) := by
        have hΔ_le_cut : virasoroDeltaChart c (φR (-v_cut)) ≤ virasoroDeltaChart c (φR (-R)) :=
          (virasoroDeltaChart_strictAnti hc0).antitoneOn
            (abs_le.mp (hut_A2_cut (φR (-R)) ⟨le_rfl, hφ_le_cut⟩))
            (abs_le.mp (hut_A2_cut (φR (-v_cut)) ⟨hφ_le_cut, le_rfl⟩)) hφ_le_cut
        refine Subset.antisymm ?_ ?_
        · rintro t ⟨ut, hut, rfl⟩
          rw [uIcc_of_le hφ_le_cut] at hut
          exact ⟨(virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp (hut_A2_cut ut hut))
              (abs_le.mp (hut_A2_cut (φR (-v_cut)) ⟨hφ_le_cut, le_rfl⟩)) hut.2,
            (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp (hut_A2_cut (φR (-R)) ⟨le_rfl, hφ_le_cut⟩))
              (abs_le.mp (hut_A2_cut ut hut)) hut.1⟩
        · intro t ht
          have hcont_Δ : ContinuousOn (virasoroDeltaChart c) (Icc (φR (-R)) (φR (-v_cut))) := fun ut hut =>
            (virasoroDeltaChart_hasDerivAt hc0 (hut_A2_cut ut hut)).continuousAt.continuousWithinAt
          obtain ⟨ut, hut, hut_eq⟩ := intermediate_value_Icc' hφ_le_cut hcont_Δ ht
          exact ⟨ut, by rwa [uIcc_of_le hφ_le_cut], hut_eq⟩
      have hcont_t : ContinuousOn
          (fun t : ℝ => min 1 ((-virasoroUChart c (t / c)) / R) * (g t * virasoroProblem.cardyV (c / 12) t))
          (virasoroDeltaChart c '' uIcc (φR (-R)) (φR (-v_cut))) := by
        rw [himg_cut] at h_uCh ⊢
        have hΔ_vcut_pos : 0 < virasoroDeltaChart c (φR (-v_cut)) :=
          virasoroDeltaChart_pos hc0 (hut_A2_cut (φR (-v_cut)) ⟨hφ_le_cut, le_rfl⟩)
        have hgV_c : ContinuousOn (fun t => g t * virasoroProblem.cardyV (c / 12) t)
            (Icc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R)))) :=
          (hwf.1.cont.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).mono
            fun t (ht : t ∈ Icc _ _) => hΔ_vcut_pos.le.trans ht.1
        exact ((continuous_const.min (continuous_neg.div_const R)).continuousOn.comp
          h_uCh (mapsTo_univ _ _)).mul hgV_c
      have hfn_sub : EqOn
          (fun ut : ℝ => min 1 ((-ut) / R) * (psiTilde virasoroProblem c g (ut : ℂ)).re)
          (fun ut : ℝ => -((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            ((min 1 ((-virasoroUChart c (virasoroDeltaChart c ut / c)) / R) *
              (g (virasoroDeltaChart c ut) * virasoroProblem.cardyV (c / 12) (virasoroDeltaChart c ut))) *
            deriv (virasoroDeltaChart c) ut)))
          (uIcc (φR (-R)) (φR (-v_cut))) := fun ut hut => by
        rw [uIcc_of_le hφ_le_cut] at hut
        dsimp only
        rw [psiTilde_re_ofReal virasoroProblem hc0 hwf.1 (hut_A2_cut ut hut),
          virasoroUChart_deltaChart hc0 (hut_A2_cut ut hut)]
        ring
      have hcov :
          ∫ ut in (φR (-R))..(φR (-v_cut)),
              min 1 ((-ut) / R) * (psiTilde virasoroProblem c g (ut : ℂ)).re =
            (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in (virasoroDeltaChart c (φR (-v_cut)))..(virasoroDeltaChart c (φR (-R))),
                min 1 ((-virasoroUChart c (t / c)) / R) * (g t * virasoroProblem.cardyV (c / 12) t) := by
        rw [intervalIntegral.integral_congr hfn_sub, intervalIntegral.integral_neg,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_symm (virasoroDeltaChart c (φR (-R))) (virasoroDeltaChart c (φR (-v_cut))),
          mul_neg]
        congr 1; congr 1
        simpa only [Function.comp_def] using
          intervalIntegral.integral_comp_mul_deriv' hd_all hcont_der hcont_t
      rw [hcov]
      -- Bound the `t`-integral over `[Δ(φR(-v_cut)), Δ(φR(-R))] ⊆ Ioi T` by `B₁(R) + B₂(R)`
      have hΔ_le_cut : virasoroDeltaChart c (φR (-v_cut)) ≤ virasoroDeltaChart c (φR (-R)) :=
        (virasoroDeltaChart_strictAnti hc0).antitoneOn
          (abs_le.mp (hut_A2_cut (φR (-R)) ⟨le_rfl, hφ_le_cut⟩))
          (abs_le.mp (hut_A2_cut (φR (-v_cut)) ⟨hφ_le_cut, le_rfl⟩)) hφ_le_cut
      have hT_le_vcut : T ≤ virasoroDeltaChart c (φR (-v_cut)) := by
        have h1 := (h_phi_neg v_cut ⟨le_rfl, hv_cut_le_R⟩).1
        have hthr_m : -virasoroAThr ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
          have h1' := virasoroAThr_pos; have h2' : virasoroAThr ≤ R := by linarith only [hR_AThr, h1']
          exact ⟨by linarith only [h2', hR_AC], by linarith only [h1', sq_nonneg (virasoroAC c)]⟩
        exact hT_hi.trans ((virasoroDeltaChart_strictAnti hc0).antitoneOn
          (abs_le.mp (hut_A2_cut (φR (-v_cut)) ⟨hφ_le_cut, le_rfl⟩)) hthr_m h1)
      have h_dm_int : IntegrableOn (fun t => min 1 ((-virasoroUChart c (t / c)) / R) *
          (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g))
          (Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R)))) := by
        rw [himg_cut] at hcont_t
        have h1 : ContinuousOn (fun t => (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            (min 1 ((-virasoroUChart c (t / c)) / R) * (g t * virasoroProblem.cardyV (c / 12) t)))
            (Icc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R)))) :=
          continuousOn_const.mul hcont_t
        exact (h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun t _ => by ring) measurableSet_Ioc
      have h_dm_full : IntegrableOn (fun t => g t * virasoroProblem.cardyV (c / 12) t /
          virasoroProblem.cardyNorm (c / 12) g) (Ioi T) := by
        have h1 : IntegrableOn (fun t => g t * virasoroProblem.cardyV (c / 12) t) (Ioi 0) := by
          refine hwf.1.int_cardy.mono'
            (((hwf.1.cont.mono Ioi_subset_Ici_self).mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).aestronglyMeasurable
              measurableSet_Ioi) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (virasoroProblem.cardyV_nonneg ha_shift (mem_Ioi.mp ht).le)]
        have h1' : IntegrableOn (fun t => g t * virasoroProblem.cardyV (c / 12) t /
            virasoroProblem.cardyNorm (c / 12) g) (Ioi 0) := h1.div_const _
        exact h1'.mono_set (Ioi_subset_Ioi (hT_lo.trans' hΔ0_pos.le))
      have h_split_TR : Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))) ⊆
          Ioc T (virasoroDeltaChart c (-R)) ∪ Ioi (virasoroDeltaChart c (-R)) := fun t ht => by
        rcases le_or_gt t (virasoroDeltaChart c (-R)) with hle | hgt
        · exact Or.inl ⟨hT_le_vcut.trans_lt ht.1, hle⟩
        · exact Or.inr hgt
      let dm : ℝ → ℝ := fun t => g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g
      let F_maj : ℝ → ℝ := fun t =>
        (if t ≤ virasoroDeltaChart c (-R) then (-virasoroUT c t) / R else 1) * dm t
      have h_dm_TR : IntegrableOn (fun t => ((-virasoroUT c t) / R) * dm t)
          (Ioc T (virasoroDeltaChart c (-R))) := by
        have h_eq_b1 : ∫ t in Ioc T (virasoroDeltaChart c (-R)), ((-virasoroUT c t) / R) * dm t =
            virasoroBandB1 c R T g := by
          rw [← intervalIntegral.integral_of_le hT_R]
          unfold virasoroBandB1
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; dsimp [dm]; ring
        have hcont_ut : ContinuousOn (fun t => ((-virasoroUT c t) / R) * dm t)
            (Icc T (virasoroDeltaChart c (-R))) := by
          have hRm : -R ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
            ⟨by linarith only [hR_AC], by linarith only [hR0, sq_nonneg (virasoroAC c)]⟩
          have hA2_TR : ∀ t ∈ Icc T (virasoroDeltaChart c (-R)),
              virasoroUT c t ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun t ht => by
            have hu := (virasoroUT_between hc0 hRm.1 (sq_nonneg _) (by linarith only [hR0])
              (hT_lo.trans ht.1) ht.2).1
            exact ⟨hRm.1.trans hu.1, hu.2.trans (sq_nonneg _)⟩
          have huc_TR : ContinuousOn (fun t => virasoroUT c t) (Icc T (virasoroDeltaChart c (-R))) := fun t ht => by
            have hu := hA2_TR t ht
            have hdiv := virasoroDeltaChart_div_mem hc0 (abs_le.mpr hu)
            have hut_eq : virasoroDeltaChart c (virasoroUT c t) = t :=
              (virasoroUT_between hc0 hRm.1 (sq_nonneg _) (by linarith only [hR0])
                (hT_lo.trans ht.1) ht.2).2
            have hξ_open : ((t / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
              rw [← hut_eq, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              have h1_d : |virasoroDeltaChart c (virasoroUT c t) / c - xiBar| ≤ virasoroChartR0 :=
                abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
              exact h1_d.trans_lt
                (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
            unfold virasoroUT virasoroUChart
            have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
              (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
            exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt
          have hdm_c : ContinuousOn dm (Icc T (virasoroDeltaChart c (-R))) :=
            ((hwf.1.cont.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).div_const _).mono
              fun t ht => hΔ0_pos.le.trans (hT_lo.trans ht.1)
          exact ((huc_TR.neg.div_const R).mul hdm_c)
        exact hcont_ut.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h_dm_tail : IntegrableOn dm (Ioi (virasoroDeltaChart c (-R))) :=
        h_dm_full.mono_set (Ioi_subset_Ioi hT_R)
      have h_F_maj_int : IntegrableOn F_maj (Ioi T) := by
        have hU : Ioi T = Ioc T (virasoroDeltaChart c (-R)) ∪ Ioi (virasoroDeltaChart c (-R)) :=
          (Ioc_union_Ioi_eq_Ioi hT_R).symm
        rw [hU]
        refine IntegrableOn.union ?_ ?_
        · refine h_dm_TR.congr_fun (fun t ht => ?_) measurableSet_Ioc
          dsimp [F_maj]; simp only [ht.2, ↓reduceIte]
        · refine h_dm_tail.congr_fun (fun t ht => ?_) measurableSet_Ioi
          dsimp [F_maj]; simp only [not_le.mpr (mem_Ioi.mp ht), ↓reduceIte, one_mul]
      have h_eq_cov :
          (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in (virasoroDeltaChart c (φR (-v_cut)))..(virasoroDeltaChart c (φR (-R))),
                min 1 ((-virasoroUChart c (t / c)) / R) * (g t * virasoroProblem.cardyV (c / 12) t) =
            ∫ t in Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))),
              min 1 ((-virasoroUChart c (t / c)) / R) * dm t := by
        rw [intervalIntegral.integral_of_le hΔ_le_cut, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        dsimp [dm]; ring
      rw [h_eq_cov]
      have h_le_maj :
          ∫ t in Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))),
              min 1 ((-virasoroUChart c (t / c)) / R) * dm t ≤
            ∫ t in Ioi T, F_maj t := by
        have h_mono_fn :
            ∫ t in Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))),
                min 1 ((-virasoroUChart c (t / c)) / R) * dm t ≤
              ∫ t in Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))),
                F_maj t := by
          refine MeasureTheory.setIntegral_mono_on h_dm_int (h_F_maj_int.mono_set fun t ht =>
            (hT_le_vcut.trans_lt ht.1)) measurableSet_Ioc fun t ht => ?_
          have hT_t : T ≤ t := hT_le_vcut.trans ht.1.le
          have hdm_nn : 0 ≤ dm t := div_nonneg (mul_nonneg (hwf.2.2.2 t hT_t)
            (virasoroProblem.cardyV_nonneg ha_shift (hΔ0_pos.le.trans (hT_lo.trans hT_t)))) hM_pos.le
          refine mul_le_mul_of_nonneg_right ?_ hdm_nn
          split_ifs with hle
          · have hu_eq : virasoroUChart c (t / c) = virasoroUT c t := rfl
            rw [hu_eq]; exact min_le_right _ _
          · exact min_le_left _ _
        have h_mono_set :
            ∫ t in Ioc (virasoroDeltaChart c (φR (-v_cut))) (virasoroDeltaChart c (φR (-R))), F_maj t ≤
              ∫ t in Ioi T, F_maj t := by
          refine MeasureTheory.setIntegral_mono_set h_F_maj_int ?_
            (Eventually.of_forall fun t ht => hT_le_vcut.trans_lt ht.1)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hT_t : T ≤ t := (mem_Ioi.mp ht).le
          have hdm_nn : 0 ≤ dm t := div_nonneg (mul_nonneg (hwf.2.2.2 t hT_t)
            (virasoroProblem.cardyV_nonneg ha_shift (hΔ0_pos.le.trans (hT_lo.trans hT_t)))) hM_pos.le
          dsimp [F_maj]
          split_ifs with hle
          · have hRm : -R ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
              ⟨by linarith only [hR_AC], by linarith only [hR0, sq_nonneg (virasoroAC c)]⟩
            have hu := (virasoroUT_between hc0 hRm.1 (sq_nonneg _) (by linarith only [hR0])
              (hT_lo.trans hT_t) hle).1
            exact mul_nonneg (div_nonneg (by linarith only [hu.2]) hR0.le) hdm_nn
          · rw [one_mul]; exact hdm_nn
        exact h_mono_fn.trans h_mono_set
      have h_F_maj_eq : ∫ t in Ioi T, F_maj t = virasoroBandB1 c R T g + virasoroBandB2 c R g := by
        have hU : Ioi T = Ioc T (virasoroDeltaChart c (-R)) ∪ Ioi (virasoroDeltaChart c (-R)) :=
          (Ioc_union_Ioi_eq_Ioi hT_R).symm
        rw [hU, MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (h_F_maj_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
          (h_F_maj_int.mono_set (Ioi_subset_Ioi hT_R))]
        have h1 : ∫ t in Ioc T (virasoroDeltaChart c (-R)), F_maj t = virasoroBandB1 c R T g := by
          have h1_eq : Set.EqOn F_maj (fun t => (-virasoroUT c t) / R * dm t)
              (Ioc T (virasoroDeltaChart c (-R))) := fun t ht => by
            dsimp only [F_maj]; simp only [ht.2, ↓reduceIte]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h1_eq,
            ← intervalIntegral.integral_of_le hT_R]
          unfold virasoroBandB1
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t; dsimp [dm]; ring
        have h2 : ∫ t in Ioi (virasoroDeltaChart c (-R)), F_maj t = virasoroBandB2 c R g := by
          have h2_eq : Set.EqOn F_maj dm (Ioi (virasoroDeltaChart c (-R))) := fun t ht => by
            dsimp only [F_maj]; simp only [not_le.mpr (mem_Ioi.mp ht), ↓reduceIte, one_mul]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h2_eq]
          unfold virasoroBandB2
          rw [← MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          dsimp [dm]; ring
        rw [h1, h2]
      exact h_le_maj.trans_eq h_F_maj_eq
    calc ∫ v in v_cut..R, (v / R) * |F_re (-v)|
        ≤ 2 * ∫ ut in (φR (-R))..(φR (-v_cut)),
            min 1 ((-ut) / R) * (psiTilde virasoroProblem c g (ut : ℂ)).re := h_le_ut
      _ ≤ 2 * (virasoroBandB1 c R T g + virasoroBandB2 c R g) := by gcongr
      _ ≤ 2 * (K_M * c ^ (-(1 / 3 : ℝ))) := by gcongr
      _ = 2 * K_M * c ^ (-(1 / 3 : ℝ)) := by ring
  linarith only [h_sp, h_left_part, h_right_part]

private lemma weighted_slit_v1_R_bd {c T R K_M C_ch v₁ R' ρ_ch : ℝ} {g : ℝ → ℝ}
    (hc_10000 : 10000 ≤ c)
    (hR : LowerRadiusRange virasoroC1 c R) (hR_v1 : v₁ ≤ R)
    (hR_AThr : 2 * (virasoroAThr + 1) ≤ R) (hR_AC : R ≤ virasoroAC c ^ 2)
    (hT_lo : virasoroDeltaChart c 0 ≤ T) (hT_R : T ≤ virasoroDeltaChart c (-R))
    (hT_hi : T ≤ virasoroDeltaChart c (-virasoroAThr))
    (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    (hmom_bd : virasoroBandB1 c R T g + virasoroBandB2 c R g ≤ K_M * c ^ (-(1 / 3 : ℝ)))
    (hM_pos : 0 < virasoroProblem.cardyNorm (c / 12) g)
    (hv1_4 : 4 ≤ v₁) (hRR' : R < R') (hR_lt_ρch : R < ρ_ch)
    (hf_diff : DifferentiableOn ℂ (lowerF virasoroProblem virasoroPhi c g) (ball 0 R'))
    (hφ_diff : DifferentiableOn ℂ (virasoroPhi c) (ball 0 ρ_ch))
    (hφ_real_R : ∀ x : ℝ, |x| ≤ R → (virasoroPhi c (x : ℂ)).im = 0)
    (hφ_close_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖virasoroPhi c z - z‖ ≤ C_ch * c ^ (-(1 / 3 : ℝ)))
    (hφ_der_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (virasoroPhi c) z - 1‖ ≤ 1 / 2)
    (hCch_c13 : C_ch * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4)
    (hsq_bd_v1 : ∀ v : ℝ, v₁ ≤ v → 4 * v ^ (-(1 / 2 : ℝ)) * (C_ch * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1)
    (h_L1_neg : ∫ v in (0 : ℝ)..R, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ ≤ 1)
    (hψ_re_cont_A2 : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)))
    (hφR_deriv : ∀ u : ℝ, u ∈ Icc (-R) R → HasDerivAt (fun x : ℝ => (virasoroPhi c (x : ℂ)).re)
      ((deriv (virasoroPhi c) (u : ℂ)).re) u)
    (hφR_deriv_pos : ∀ u : ℝ, u ∈ Icc (-R) R → (1 / 2 : ℝ) ≤ (deriv (virasoroPhi c) (u : ℂ)).re)
    (hφR_deriv_cont : ContinuousOn (fun u : ℝ => (deriv (virasoroPhi c) (u : ℂ)).re) (Icc (-R) R))
    (hφR_strictMono : StrictMonoOn (fun u : ℝ => (virasoroPhi c (u : ℂ)).re) (Icc (-R) R))
    (h_phiR_diff : ∀ u : ℝ, u ∈ Icc (-R) R → |(virasoroPhi c (u : ℂ)).re - u| ≤ 1 / 4)
    (h_band_phiR : ∀ u : ℝ, u ∈ Icc (-R) R → -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ (virasoroPhi c (u : ℂ)).re ∧
      |(virasoroPhi c (u : ℂ)).re| ≤ virasoroAC c ^ 2)
    (hF_re_eq : ∀ u : ℝ, u ∈ Icc (-R) R → (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re =
      (psiTilde virasoroProblem c g ((virasoroPhi c (u : ℂ)).re : ℂ)).re *
        (deriv (virasoroPhi c) (u : ℂ)).re)
    (h_diff_int : IntervalIntegrable (fun v : ℝ => lowerWR R v *
      (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
      (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im) volume 0 R) :
    |∫ v in v₁..R, lowerWR R v * (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
      (16 * C_ch ^ 2 * virasoroC1 ^ (-3 : ℝ) * (virasoroAThr + 1) +
        32 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ) * K_M) * c ^ (-(4 / 3 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc1 : 1 ≤ c := by linarith only [hc_10000]
  have hc1_pos := virasoroC1_pos
  have hv1_pos : 0 < v₁ := by linarith only [hv1_4]
  have hR0 : 0 < R := by linarith only [hv1_pos, hR_v1]
  have hrmin_pos : 0 < lowerRmin virasoroC1 c := by unfold lowerRmin; positivity
  have hv1_mem : v₁ ∈ uIcc 0 R := by rw [uIcc_of_le hR0.le]; exact ⟨hv1_pos.le, hR_v1⟩
  let F_re : ℝ → ℝ := fun u => (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re
  have hF_re_cont : ContinuousOn F_re (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hRR')
  let C_small : ℝ := 16 * C_ch ^ 2 * virasoroC1 ^ (-3 : ℝ) * (virasoroAThr + 1)
  let C_main : ℝ := 32 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ) * K_M
  let C_k := 16 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ)
  have hC_k_nn : 0 ≤ C_k := by dsimp [C_k]; positivity
  have h_pt_bd : ∀ v ∈ Icc v₁ R,
      |lowerWR R v * F_re (-v) *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
        C_k * c ^ (-1 : ℝ) * (v / R) * |F_re (-v)| := fun v hv => by
    have hv4 : 4 ≤ v := hv1_4.trans hv.1
    have hv0 : 0 < v := by linarith only [hv4]
    have hvR : |v| ≤ R := by rw [abs_of_pos hv0]; exact hv.2
    have hwb := lowerWR_bd_of_abs_le hR0 hvR
    have h_ec_circ := exp_lowerEc_sub_airyUpE_circle_bound (phi := virasoroPhi) (c := c) (R := v) (ρ := ρ_ch)
      (Cφ := C_ch) hv4 (hv.2.trans_lt hR_lt_ρch) hφ_diff
      (fun x hx => hφ_real_R x (hx.trans hv.2))
      (fun z hz => hφ_close_R z (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans hv.2)))
      (fun z hz => hφ_der_R z (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans hv.2)))
      (hCch_c13.trans (by linarith only [hv4])) (hsq_bd_v1 v hv.1) π ⟨Real.pi_pos.le, le_rfl⟩
    have h_circ_neg : circleMap 0 v π = ((-v : ℝ) : ℂ) := by
      rw [circleMap, zero_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.ofReal_neg]
    have h_norm_e : ‖airyUpE ((-v : ℝ) : ℂ)‖ = 1 := by
      rw [norm_airyUpE (by simp), airyEnv_ofReal_neg (by linarith only [hv0] : -v < 0), inv_one]
    rw [h_circ_neg, h_norm_e, mul_one] at h_ec_circ
    have him_ec : |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
        8 * C_ch ^ 2 * c ^ (-(2 / 3 : ℝ)) * v ^ (-(1 / 2 : ℝ)) := by
      refine (Complex.abs_im_le_norm _).trans (h_ec_circ.trans_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc0.le]
      norm_num; ring
    have hvr_pow : (v / R) ^ 11 * v ^ (-(1 / 2 : ℝ)) ≤ virasoroC1 ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ)) := by
      have hvR_le1 : v / R ≤ 1 := (div_le_one hR0).mpr hv.2
      have hvR_pos : 0 < v / R := div_pos hv0 hR0
      have h11_le : (v / R) ^ 11 ≤ (v / R) ^ (1 / 2 : ℝ) := by
        calc (v / R) ^ 11 = (v / R) ^ ((11 : ℕ) : ℝ) := (Real.rpow_natCast _ 11).symm
          _ ≤ (v / R) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hvR_pos hvR_le1 (by norm_num)
      have h_eq_R : (v / R) ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) = R ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow hv0.le hR0.le, Real.rpow_neg hv0.le, Real.rpow_neg hR0.le]
        have hvp : 0 < v ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hv0 _
        field_simp [hvp.ne']
      have hR12_le : R ^ (-(1 / 2 : ℝ)) ≤ virasoroC1 ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hrmin_pos hR.1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        have h2 : (lowerRmin virasoroC1 c) ^ (-(1 / 2 : ℝ)) = virasoroC1 ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ)) := by
          unfold lowerRmin
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast virasoroC1 2, ← Real.rpow_mul hc1_pos.le, ← Real.rpow_mul hc0.le]
          norm_num
        exact h1.trans_eq h2
      calc (v / R) ^ 11 * v ^ (-(1 / 2 : ℝ))
          ≤ (v / R) ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = R ^ (-(1 / 2 : ℝ)) := h_eq_R
        _ ≤ virasoroC1 ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ)) := hR12_le
    have hc_m1 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) = c ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have h_comb_bd : lowerWR R v * |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
        C_k * c ^ (-1 : ℝ) * (v / R) := by
      calc lowerWR R v * |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im|
          ≤ (2 * (v / R) ^ 12) * (8 * C_ch ^ 2 * c ^ (-(2 / 3 : ℝ)) * v ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hwb.2.2 him_ec (abs_nonneg _) (by positivity)
        _ = 16 * C_ch ^ 2 * (v / R) * c ^ (-(2 / 3 : ℝ)) * ((v / R) ^ 11 * v ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 16 * C_ch ^ 2 * (v / R) * c ^ (-(2 / 3 : ℝ)) * (virasoroC1 ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by gcongr
        _ = 16 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ) * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) * (v / R) := by ring
        _ = C_k * c ^ (-1 : ℝ) * (v / R) := by dsimp [C_k]; rw [hc_m1]
    rw [abs_mul, abs_mul, abs_of_nonneg hwb.1]
    calc lowerWR R v * |F_re (-v)| * |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im|
        = (lowerWR R v * |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im|) * |F_re (-v)| := by ring
      _ ≤ (C_k * c ^ (-1 : ℝ) * (v / R)) * |F_re (-v)| := by gcongr
  have h_v_int_bd : ∫ v in v₁..R, (v / R) * |F_re (-v)| ≤
      (virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) + 2 * K_M * c ^ (-(1 / 3 : ℝ)) :=
    weighted_tail_v_int_bd hc_10000 hR hR_AThr hR_AC hT_lo hT_R hT_hi hwf hmom_bd hM_pos hv1_4 hR_v1
      hRR' hf_diff h_L1_neg hψ_re_cont_A2 hφR_deriv hφR_deriv_pos hφR_deriv_cont hφR_strictMono
      h_phiR_diff h_band_phiR hF_re_eq
  have hi_abs := (h_diff_int.mono_set (uIcc_subset_uIcc_right hv1_mem)).abs
  have hi_rhs : IntervalIntegrable (fun v => C_k * c ^ (-1 : ℝ) * ((v / R) * |F_re (-v)|)) volume v₁ R := by
    have hF_neg : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc v₁ R) :=
      hF_re_cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith only [hv.2], by linarith only [hv1_pos, hv.1, hR0]⟩
    exact (continuousOn_const.mul ((continuous_id.div_const R).continuousOn.mul hF_neg.abs)).intervalIntegrable_of_Icc hR_v1
  have hc43_pow : c ^ (-1 : ℝ) * c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc0]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hc43_m13 : c ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have h_m_43 : C_k * c ^ (-1 : ℝ) * ((virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) +
      2 * K_M * c ^ (-(1 / 3 : ℝ))) ≤ (C_small + C_main) * c ^ (-(4 / 3 : ℝ)) := by
    have h1 : c ^ (-1 : ℝ) * c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have h2 : C_k * ((virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ)) = C_small := by
      have hpow : virasoroC1 ^ (-1 : ℝ) * virasoroC1 ^ (-2 : ℝ) = virasoroC1 ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hc1_pos]; norm_num
      dsimp [C_k, C_small]
      calc 16 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ) * ((virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ))
          = 16 * C_ch ^ 2 * (virasoroC1 ^ (-1 : ℝ) * virasoroC1 ^ (-2 : ℝ)) * (virasoroAThr + 1) := by ring
        _ = 16 * C_ch ^ 2 * virasoroC1 ^ (-3 : ℝ) * (virasoroAThr + 1) := by rw [hpow]
    have h3 : C_k * (2 * K_M) = C_main := by dsimp [C_k, C_main]; ring
    calc C_k * c ^ (-1 : ℝ) * ((virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) +
          2 * K_M * c ^ (-(1 / 3 : ℝ)))
        = C_k * ((virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ)) * (c ^ (-1 : ℝ) * c ^ (-(2 / 3 : ℝ))) +
            C_k * (2 * K_M) * (c ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ C_small * c ^ (-(4 / 3 : ℝ)) + C_main * c ^ (-(4 / 3 : ℝ)) := by
          rw [h2, h3, hc43_m13]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (by dsimp [C_small]; have := virasoroAThr_pos; positivity)) le_rfl
      _ = (C_small + C_main) * c ^ (-(4 / 3 : ℝ)) := by ring
  calc |∫ v in v₁..R, lowerWR R v * F_re (-v) *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im|
      ≤ ∫ v in v₁..R, |lowerWR R v * F_re (-v) *
          (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| :=
        intervalIntegral.abs_integral_le_integral_abs hR_v1
    _ ≤ ∫ v in v₁..R, C_k * c ^ (-1 : ℝ) * ((v / R) * |F_re (-v)|) := by
        refine intervalIntegral.integral_mono_on hR_v1 hi_abs hi_rhs fun v hv => ?_
        exact (h_pt_bd v hv).trans_eq (by ring)
    _ = C_k * c ^ (-1 : ℝ) * ∫ v in v₁..R, (v / R) * |F_re (-v)| :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ C_k * c ^ (-1 : ℝ) * ((virasoroAThr + 1) * virasoroC1 ^ (-2 : ℝ) * c ^ (-(2 / 3 : ℝ)) +
          2 * K_M * c ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left h_v_int_bd (by positivity)
    _ ≤ (C_small + C_main) * c ^ (-(4 / 3 : ℝ)) := h_m_43

/-- **`cts:combined-residual` (weighted slit-phase cancellation)**:
`|X_w(R) + Y_win^w(R)| ≤ C c^{-4/3}` for `R ∈ [virasoroC1^2 c^{2/3}, 4 virasoroC1^2 c^{2/3}]`. -/
theorem virasoro_slit_phase_weighted_bound :
    ∃ cc C : ℝ, virasoroCQEnv ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator virasoroPhi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange virasoroC1 c R →
          |(∫ v in (0 : ℝ)..R, lowerWR R v *
              (lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
            (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
                lowerTaper virasoroPhi virasoroUhat c R t * (g t * virasoroProblem.cardyV (c / 12) t) *
                  lowerSc Gout c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨cc_h, _, hcc_hQ, _, hHolo⟩ := lowerF_virasoro_holo_real
  obtain ⟨cc_ch, C_ch, hCch_nn, hCh⟩ := virasoroChart_holds
  obtain ⟨c_M, K_M, hcM_max, hKM_pos, hMom⟩ := virasoro_moments_any_radius
  let v₁ : ℝ := max 4 (2 * C_ch + 2)
  have hv1_4 : 4 ≤ v₁ := le_max_left _ _
  have hv1_pos : 0 < v₁ := by linarith only [hv1_4]
  let C_w := 4 / slitA (xiStar + chartParams.r_τ) ^ 2
  let C_st := 2 * virasoroC1 ^ (-24 : ℝ)
  let C_v1 := 4 * v₁ ^ 12 * virasoroC1 ^ (-24 : ℝ)
  let C_small := 16 * C_ch ^ 2 * virasoroC1 ^ (-3 : ℝ) * (virasoroAThr + 1)
  let C_main := 32 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ) * K_M
  let C_tot : ℝ := C_w + C_st + C_v1 + C_small + C_main
  have hC_tot_nn : 0 ≤ C_tot := by
    have := virasoroC1_pos; have := virasoroAThr_pos; positivity
  let cc : ℝ := max (max (max cc_h cc_ch) c_M)
    (max (max (((v₁ + 1) / virasoroC1 ^ 2) ^ (3 / 2 : ℝ) + 1)
      ((max (4 * C_ch) (max (2 * betaTip * chartParams.M_ψ + 2) (4 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ))) + 2) ^ 3 + 1))
      (max ((max 16 (2 * (virasoroAThr + 1)) / virasoroC1 ^ 2) ^ (3 / 2 : ℝ) + 1) 10000))
  have hcc_Q : virasoroCQEnv ≤ cc :=
    hcc_hQ.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨cc, C_tot, hcc_Q, hC_tot_nn, ?_⟩
  intro c T R g hc hwf hviol hT_hi hR
  have hc_h : cc_h ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_ch : cc_ch ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_M : c_M ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_v1 : ((v₁ + 1) / virasoroC1 ^ 2) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_c13 : (max (4 * C_ch) (max (2 * betaTip * chartParams.M_ψ + 2) (4 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ))) + 2) ^ 3 + 1 ≤ c :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_rmin : (max 16 (2 * (virasoroAThr + 1)) / virasoroC1 ^ 2) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc_10000 : 10000 ≤ c :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc1 : 1 ≤ c := by linarith only [hc_10000]
  have hc2 : 2 ≤ c := by linarith only [hc_10000]
  have hc1_pos := virasoroC1_pos
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have ha_shift : virasoroProblem.totalShift ≤ c / 12 := by
    rw [virasoroProblem_totalShift]; linarith only [hc_10000]
  obtain ⟨hT_lo, hT_a1, hR_thr, hR_AC, hT_R, hmom_bd, hB1_nn, hB2_nn, hM_pos, _⟩ :=
    hMom hc_M hwf hviol hT_hi hR
  have hRmin_ge : max 16 (2 * (virasoroAThr + 1)) ≤ lowerRmin virasoroC1 c := by
    have hbase : (max 16 (2 * (virasoroAThr + 1)) / virasoroC1 ^ 2) ^ (3 / 2 : ℝ) ≤ c := by linarith only [hc_rmin]
    have hp := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp
    unfold lowerRmin
    calc max 16 (2 * (virasoroAThr + 1))
        = (max 16 (2 * (virasoroAThr + 1)) / virasoroC1 ^ 2) * virasoroC1 ^ 2 := by field_simp [hc1_pos.ne']
      _ ≤ c ^ (2 / 3 : ℝ) * virasoroC1 ^ 2 := by gcongr
      _ = virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by ring
  have hRmin_v1 : v₁ + 1 ≤ lowerRmin virasoroC1 c := by
    have hbase : ((v₁ + 1) / virasoroC1 ^ 2) ^ (3 / 2 : ℝ) ≤ c := by linarith only [hc_v1]
    have hp := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp
    unfold lowerRmin
    calc v₁ + 1 = ((v₁ + 1) / virasoroC1 ^ 2) * virasoroC1 ^ 2 := by field_simp [hc1_pos.ne']
      _ ≤ c ^ (2 / 3 : ℝ) * virasoroC1 ^ 2 := by gcongr
      _ = virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by ring
  have hmin16 : 16 ≤ lowerRmin virasoroC1 c := (le_max_left _ _).trans hRmin_ge
  have hR_ge16 : 16 ≤ R := hmin16.trans hR.1
  have hR_AThr : 2 * (virasoroAThr + 1) ≤ R := (le_max_right _ _).trans (hRmin_ge.trans hR.1)
  have hR_v1 : v₁ ≤ R := by linarith only [hRmin_v1, hR.1]
  have hR4 : 4 ≤ R := hv1_4.trans hR_v1
  have hR0 : 0 < R := by linarith only [hR4]
  have hR_hi : R ≤ lowerRmax virasoroC1 c := hR.2
  have hc13_ge : max (4 * C_ch) (max (2 * betaTip * chartParams.M_ψ + 2) (4 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ))) + 2 ≤
      c ^ (1 / 3 : ℝ) := by
    have h1 : (max (4 * C_ch) (max (2 * betaTip * chartParams.M_ψ + 2) (4 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ))) + 2) ^ (3 : ℕ) ≤ c := by
      linarith only [hc_c13]
    have hp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hCch_c13 : C_ch * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le]
    have h4 : 4 * C_ch ≤ c ^ (1 / 3 : ℝ) := le_trans (le_trans (le_max_left _ _) (by linarith)) hc13_ge
    rw [← div_eq_mul_inv, div_le_iff₀ hc13_pos]; linarith only [h4]
  have hc_strip : (2 * betaTip * chartParams.M_ψ + 2) ^ 3 + 1 ≤ c := by
    have hbm : 0 ≤ 2 * betaTip * chartParams.M_ψ + 2 := by
      have := betaTip_pos; have := chartParams.hMψ_nn; positivity
    have hp : (2 * betaTip * chartParams.M_ψ + 2) ^ 3 ≤
        (max (4 * C_ch) (max (2 * betaTip * chartParams.M_ψ + 2) (4 * C_ch ^ 2 * virasoroC1 ^ (-1 : ℝ))) + 2) ^ 3 :=
      pow_le_pow_left₀ hbm (((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith)) 3
    linarith only [hp, hc_c13]
  have hCch_c1 : C_ch * c ^ (-1 : ℝ) ≤ 1 / 2 := by
    have hc13_le_c : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hc13_le_c hCch_nn).trans (hCch_c13.trans (by norm_num))
  have hsq_bd_v1 : ∀ v : ℝ, v₁ ≤ v → 4 * v ^ (-(1 / 2 : ℝ)) * (C_ch * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
    intro v hv
    have hv12 : v ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hv1_4, hv]) (by norm_num)
    have hc13_1 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have h1 : (C_ch * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (mul_nonneg hCch_nn (Real.rpow_nonneg hc0.le _)) hCch_c13 2
    calc 4 * v ^ (-(1 / 2 : ℝ)) * (C_ch * c ^ (-(1 / 3 : ℝ))) ^ 2
        ≤ 4 * 1 * (1 / 4 : ℝ) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
      _ ≤ 1 := by norm_num
  obtain ⟨⟨R', hRR', hf_diff, _, hf_real, hf_A2, hφ_real_h⟩, hL1⟩ := hHolo hc_h hwf hR
  obtain ⟨⟨ρ_ch, hrm_lt_ρ, hφ_diff⟩, hφ_im_ch, hφ_bd_ch, hφ_uhat_ch, _⟩ := hCh c hc_ch
  have hR_lt_ρch : R < ρ_ch := hR_hi.trans_lt hrm_lt_ρ
  have hφ_real_R : ∀ x : ℝ, |x| ≤ R → (virasoroPhi c (x : ℂ)).im = 0 := fun x hx =>
    hφ_im_ch x (hx.trans hR_hi)
  have hφ_close_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖virasoroPhi c z - z‖ ≤ C_ch * c ^ (-(1 / 3 : ℝ)) :=
    fun z hz => (hφ_bd_ch z ((mem_closedBall_zero_iff.mp hz).trans hR_hi)).1
  have hφ_der_R : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (virasoroPhi c) z - 1‖ ≤ 1 / 2 :=
    fun z hz => (hφ_bd_ch z ((mem_closedBall_zero_iff.mp hz).trans hR_hi)).2.trans hCch_c1
  let φR : ℝ → ℝ := fun u => (virasoroPhi c (u : ℂ)).re
  let φR' : ℝ → ℝ := fun u => (deriv (virasoroPhi c) (u : ℂ)).re
  have hφR_deriv : ∀ u ∈ Icc (-R) R, HasDerivAt φR (φR' u) u := fun u hu => by
    have hz_ball : (u : ℂ) ∈ ball (0 : ℂ) ρ_ch :=
      mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hR_lt_ρch)
    have h_at := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h_at.comp_ofReal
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
  have h_phiR_diff : ∀ u ∈ Icc (-R) R, |φR u - u| ≤ 1 / 4 := fun u hu => by
    have h1 := hφ_close_R (u : ℂ) (mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu))
    have h2 : φR u - u = (virasoroPhi c (u : ℂ) - (u : ℂ)).re := by simp [φR]
    rw [h2]
    exact ((Complex.abs_re_le_norm _).trans h1).trans hCch_c13
  have hφR_negR : φR (-R) < 0 := by
    have h1 := (abs_le.mp (h_phiR_diff (-R) ⟨le_rfl, by linarith only [hR0]⟩)).2
    linarith only [h1, hR4]
  have hφR_0_abs : |φR 0| ≤ 1 / 4 := by
    simpa [φR] using h_phiR_diff 0 ⟨by linarith only [hR0], hR0.le⟩
  have h_band_phiR : ∀ u ∈ Icc (-R) R, -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ φR u ∧ |φR u| ≤ virasoroAC c ^ 2 := by
    intro u hu
    have h1 := (abs_le.mp (h_phiR_diff u hu)).1
    have hA2 := (hφ_real_h u (abs_le.mpr hu)).2.1
    have h5 : 4 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) + 1 / 4 ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      have hr : 16 ≤ virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
        change 16 ≤ lowerRmin virasoroC1 c; exact hmin16
      linarith only [hr]
    have hur : -R ≤ u := hu.1
    have hrm : R ≤ 4 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := hR_hi
    refine ⟨by linarith only [h1, hur, hrm, h5], ?_⟩
    linarith only [h1, hA2, hR_AC, show (0 : ℝ) ≤ virasoroAC c ^ 2 by positivity]
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; positivity)
  have hΔ0_eq : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have hΔ_le : virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (φR (-R)) := by
    have h1 := (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2
    exact (virasoroDeltaChart_strictAnti hc0).antitoneOn
      (abs_le.mp h1) ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ hφR_negR.le
  have hut_A2 : ∀ ut ∈ Icc (φR (-R)) 0, |ut| ≤ virasoroAC c ^ 2 := fun ut hut =>
    abs_le.mpr ⟨(abs_le.mp (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2).1.trans hut.1,
      hut.2.trans (sq_nonneg _)⟩
  have hut_A2_0 : ∀ ut ∈ Icc (φR (-R)) (φR 0), |ut| ≤ virasoroAC c ^ 2 := fun ut hut => by
    have hA2_neg := (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2
    have hA2_0 := (h_band_phiR 0 ⟨by linarith only [hR0], hR0.le⟩).2
    exact abs_le.mpr ⟨(abs_le.mp hA2_neg).1.trans hut.1, hut.2.trans (abs_le.mp hA2_0).2⟩
  have hut_A2_00 : ∀ ut ∈ Icc (min (φR 0) 0) (max (φR 0) 0), |ut| ≤ virasoroAC c ^ 2 := fun ut hut => by
    have hA2_0 := (h_band_phiR 0 ⟨by linarith only [hR0], hR0.le⟩).2
    exact abs_le.mpr ⟨(le_min (abs_le.mp hA2_0).1 (by linarith only [hA2_0, sq_nonneg (virasoroAC c)])).trans hut.1,
      hut.2.trans (max_le (abs_le.mp hA2_0).2 (sq_nonneg _))⟩
  let X_hi := xiStar + chartParams.r_τ
  let K_ut : ℝ → ℝ := fun ut =>
    (Complex.exp ((4 / 3 : ℂ) * (ut : ℂ) * airyUpSqrt (ut : ℂ) +
      2 * airyUpSqrt (ut : ℂ) * ((virasoroUhat c ut : ℂ) - (ut : ℂ)))).im
  have h_uhat_cont : ContinuousOn (virasoroUhat c) (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) :=
    uhat_continuousOn_band hc_10000 hmin16
  have hK_ut_cont : ContinuousOn K_ut (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) := by
    have hsqrt_c : ContinuousOn (fun ut : ℝ => airyUpSqrt (ut : ℂ))
        (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) :=
      continuousOn_airyUpSqrt_half.comp Complex.continuous_ofReal.continuousOn fun _ _ => by simp
    dsimp [K_ut]
    exact Complex.continuous_im.comp_continuousOn
      ((((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hsqrt_c).add
        ((continuousOn_const.mul hsqrt_c).mul
          ((Complex.continuous_ofReal.comp_continuousOn h_uhat_cont).sub
            Complex.continuous_ofReal.continuousOn))).cexp)
  have hψ_re_cont_A2 : ContinuousOn (fun ut : ℝ => (psiTilde virasoroProblem c g (ut : ℂ)).re)
      (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) := by
    rw [funext (psiTilde_virasoroProblem hc0.le g)]
    exact Complex.continuous_re.comp_continuousOn
      (((virasoroPsiTilde_analyticOnNhd (by linarith only [hc_10000]) hwf.1).continuousOn.mono
        (virasoro_closedBall_subset_psiDom hc0)).comp Complex.continuous_ofReal.continuousOn
        fun ut hut => mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using abs_le.mpr hut))
  -- Bounds on `virasoroUhat c ut` for `ut ∈ [φR (-R), 0]`
  have huhat_bd_on_neg : ∀ ut ∈ Icc (φR (-R)) 0, |virasoroUhat c ut| ≤ R := by
    intro ut hut
    rcases le_total ut (φR 0) with hle | hge
    · have hcont_φR : ContinuousOn φR (Icc (-R) 0) := fun u hu =>
        (hφR_deriv u ⟨hu.1, hu.2.trans hR0.le⟩).continuousAt.continuousWithinAt
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc (by linarith only [hR0]) hcont_φR ⟨hut.1, hle⟩
      rw [← hu_eq, hφ_uhat_ch u ((abs_le.mpr ⟨hu.1, hu.2.trans hR0.le⟩).trans hR_hi)]
      exact abs_le.mpr ⟨hu.1, hu.2.trans hR0.le⟩
    · have hut_lo : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut :=
        (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1.trans hut.1
      have hsub := virasoroUhat_sub_id_le_half hc_10000 hmin16 hc_strip hut_lo (hut.2.trans (by norm_num))
      have hut_abs : |ut| ≤ 1 / 4 := abs_le.mpr ⟨(abs_le.mp hφR_0_abs).1.trans hge, hut.2.trans (by norm_num)⟩
      calc |virasoroUhat c ut| = |ut + (virasoroUhat c ut - ut)| := by ring_nf
        _ ≤ |ut| + |virasoroUhat c ut - ut| := abs_add_le _ _
        _ ≤ 1 / 4 + 1 / 2 := add_le_add hut_abs hsub
        _ ≤ R := by linarith only [hR4]
  let gV : ℝ → ℝ := fun t => g t * virasoroProblem.cardyV (c / 12) t
  let tap : ℝ → ℝ := fun t => lowerTaper virasoroPhi virasoroUhat c R t
  let sinF : ℝ → ℝ := fun t =>
    Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
      2 * π * c * cumulN (√(3 * t / c)))
  let Wf : ℝ → ℝ := fun t => lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c)))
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
        K_ut ut = Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY x) - 2 * π * c * cumulN x) ∧
        |tap t| ≤ 1 := by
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
    have hsin_eq := lowerEc_K_ut_sin_eq hc2 hut_lo hut_neg
    have htap_bd : |tap t| ≤ 1 := by
      have hcnd : virasoroDeltaChart c 0 ≤ t ∧ t ≤ virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re :=
        ⟨ht.1.le, ht.2.le⟩
      dsimp [tap]; unfold lowerTaper
      simp only [hcnd.1, hcnd.2, and_self, ↓reduceIte, hut_uc]
      have hwb := lowerWR_bd_of_abs_le hR0 (by rw [abs_neg]; exact huhat_bd_on_neg ut hut)
      rw [abs_of_nonneg hwb.1]; exact hwb.2.1
    rw [hut_eq] at hlb hx_lt_X hsin_eq
    refine ⟨hlb.2.2, hx_lt_X.le, ?_, htap_bd⟩
    rw [hut_uc, ← hsin_eq]
  have htap_cont : ContinuousOn tap (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have h_uChart_c2 := uChart_continuousOn_deltaImg hc0 hφR_negR.le hut_A2
    rw [himg_eq] at h_uChart_c2
    have heq_t : EqOn tap (fun t => lowerWR R (-virasoroUhat c (virasoroUChart c (t / c))))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := fun t ht => by
      have hcnd : virasoroDeltaChart c 0 ≤ t ∧ t ≤ virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re := ht
      dsimp [tap]; unfold lowerTaper; simp only [hcnd.1, hcnd.2, and_self, ↓reduceIte]
    refine ContinuousOn.congr ?_ heq_t
    have h_uc_maps : MapsTo (fun t => virasoroUChart c (t / c))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))))
        (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) := by
      intro t ht
      rw [← himg_eq] at ht
      rcases ht with ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_negR.le] at hut
      dsimp only
      rw [virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
      exact ⟨(h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1.trans hut.1, hut.2.trans (by norm_num)⟩
    have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
    exact hWR_c.continuousOn.comp (ContinuousOn.neg (h_uhat_cont.comp h_uChart_c2 h_uc_maps)) (mapsTo_univ _ _)
  have h_uChart_c2 : ContinuousOn (fun t : ℝ => virasoroUChart c (t / c))
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have h1 := uChart_continuousOn_deltaImg hc0 hφR_negR.le hut_A2
    rwa [himg_eq] at h1
  have hcont_t_K : ContinuousOn (fun t => tap t * gV t * K_ut (virasoroUChart c (t / c)))
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have hcont_gV : ContinuousOn gV (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
      (hwf.1.cont.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).mono
        fun t (ht : t ∈ Icc _ _) => hΔ0_pos.le.trans ht.1
    have h_uc_maps : MapsTo (fun t => virasoroUChart c (t / c))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))))
        (Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) := by
      intro t ht
      rw [← himg_eq] at ht
      rcases ht with ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_negR.le] at hut
      dsimp only
      rw [virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
      exact ⟨(h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1.trans hut.1, hut.2.trans (by norm_num)⟩
    exact (htap_cont.mul hcont_gV).mul (hK_ut_cont.comp h_uChart_c2 h_uc_maps)
  have hi_t_K : IntervalIntegrable (fun t => tap t * gV t * K_ut (virasoroUChart c (t / c)))
      volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) :=
    hcont_t_K.intervalIntegrable_of_Icc hΔ_le
  have hi_t_sin : IntervalIntegrable (fun t => tap t * gV t * sinF t)
      volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := by
    refine hi_t_K.congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c (φR (-R)) := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_le hne1, ae_restrict_mem measurableSet_uIoc] with t ht1 ht_mem
    rw [uIoc_of_le hΔ_le] at ht_mem
    rw [(h_ut_props t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩).2.2.1]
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
        have hy0 : lowerY xiStar = 0 := by unfold lowerY; rw [cosh_pi_xiStar_eq]; simp
        have ha0 : slitA xiStar = 1 := by
          unfold slitA; rw [cosh_pi_xiStar_eq]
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
        · rw [← heq]; unfold slitA; rw [cosh_pi_xiStar_eq]
          have h2p : (0 : ℝ) < √2 := by positivity
          exact le_of_eq (by field_simp [h2p.ne']; ring)
        · exact (slitA_lt_one hgt).le
      unfold mtDen; nlinarith only [ha_pos, ha_lt1, hε0]
  have hi_t_wsin : IntervalIntegrable (fun t => tap t * gV t * (Wf t * sinF t))
      volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := by
    have h1 := hi_t_sin.mul_continuousOn (hWf_cont.mono (by rw [uIcc_of_le hΔ_le]))
    exact h1.congr_ae (ae_of_all _ fun t => by ring)
  have hw_res :
      |(virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            tap t * gV t * (Wf t * sinF t)) -
        (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            tap t * gV t * sinF t)| ≤
        C_w * c ^ (-(4 / 3 : ℝ)) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hi_t_wsin hi_t_sin, abs_mul,
      abs_of_pos (inv_pos.mpr hM_pos)]
    have h_norm_int : IntervalIntegrable
        (fun t => (C_w * c ^ (-2 : ℝ)) * (|g t| * virasoroProblem.cardyV (c / 12) t))
        volume (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) :=
      (((hwf.1.cont.abs.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).mono
        fun t (ht : t ∈ Icc _ _) => hΔ0_pos.le.trans ht.1).const_mul _).intervalIntegrable_of_Icc hΔ_le
    have h_le_norm :
        ‖∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            (tap t * gV t * (Wf t * sinF t) - tap t * gV t * sinF t)‖ ≤
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            ‖tap t * gV t * (Wf t * sinF t) - tap t * gV t * sinF t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hΔ_le
    rw [Real.norm_eq_abs] at h_le_norm
    have hint_diff :
        |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            (tap t * gV t * (Wf t * sinF t) - tap t * gV t * sinF t)| ≤
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            (C_w * c ^ (-2 : ℝ)) * (|g t| * virasoroProblem.cardyV (c / 12) t) := by
      refine h_le_norm.trans (intervalIntegral.integral_mono_ae_restrict hΔ_le (hi_t_wsin.sub hi_t_sin).norm h_norm_int ?_)
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c 0 := ae_iff.mpr (by simp)
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c (φR (-R)) := ae_iff.mpr (by simp)
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [hne0, hne1] with t ht0 ht1 ht_mem
      have hp := h_ut_props t ⟨lt_of_le_of_ne ht_mem.1 ht0.symm, lt_of_le_of_ne ht_mem.2 ht1⟩
      have hw1 := one_sub_lowerWeps_le hc2 hp.1.le hp.2.1
      have hV_pt : 0 ≤ virasoroProblem.cardyV (c / 12) t :=
        virasoroProblem.cardyV_nonneg ha_shift (hΔ0_pos.le.trans ht_mem.1)
      have hsin_le : |sinF t| ≤ 1 := Real.abs_sin_le_one _
      have h_alg : tap t * gV t * (Wf t * sinF t) - tap t * gV t * sinF t =
          tap t * (g t * virasoroProblem.cardyV (c / 12) t) * (Wf t - 1) * sinF t := by
        dsimp [gV]; ring
      calc ‖tap t * gV t * (Wf t * sinF t) - tap t * gV t * sinF t‖
          = |tap t| * (|g t| * virasoroProblem.cardyV (c / 12) t) * |Wf t - 1| * |sinF t| := by
            rw [Real.norm_eq_abs, h_alg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hV_pt]
        _ ≤ 1 * (|g t| * virasoroProblem.cardyV (c / 12) t) * (C_w * c ^ (-2 : ℝ)) * 1 := by
            gcongr; exact hp.2.2.2; rw [abs_sub_comm]; exact hw1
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
        (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) hC_w_nn
    calc (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
              (tap t * gV t * (Wf t * sinF t) - tap t * gV t * sinF t)|
        ≤ (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            ((C_w * c ^ (-2 : ℝ)) * virasoroProblem.cardyNorm (c / 12) g) := by
          gcongr; exact hint_diff.trans (mul_le_mul_of_nonneg_left hM_le (by positivity))
      _ = C_w * c ^ (-2 : ℝ) := by field_simp [hM_pos.ne']
      _ ≤ C_w * c ^ (-(4 / 3 : ℝ)) := hcw_le
  -- Step 2: Pull back `∫_{Δ 0}^{Δ(φR(-R))} tap * gV * sinF` to `ut ∈ [φR (-R), 0]`
  have h_t_to_ut :
      (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * gV t * sinF t =
        ∫ ut in (φR (-R))..0, lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut := by
    have h_sin_eq :
        (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * gV t * sinF t =
          (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
            ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
              tap t * gV t * K_ut (virasoroUChart c (t / c)) := by
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ virasoroDeltaChart c (φR (-R)) := ae_iff.mpr (by simp)
      filter_upwards [hne1] with t ht1 ht_mem
      rw [uIoc_of_le hΔ_le] at ht_mem
      rw [(h_ut_props t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩).2.2.1]
    rw [h_sin_eq]
    have hd_all : ∀ ut ∈ uIcc (φR (-R)) 0,
        HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) ut) ut := fun ut hut => by
      rw [uIcc_of_le hφR_negR.le] at hut
      exact (virasoroDeltaChart_hasDerivAt hc0 (hut_A2 ut hut)).differentiableAt.hasDerivAt
    have hcont_der := deltaChart_deriv_continuousOn hc0 hφR_negR.le hut_A2
    have h_tap_K_cont : ContinuousOn (fun t : ℝ => tap t * gV t * K_ut (virasoroUChart c (t / c)))
        (virasoroDeltaChart c '' uIcc (φR (-R)) 0) := by
      rw [himg_eq]; exact hcont_t_K
    have hfn_sub : EqOn
        (fun ut : ℝ => lowerWR R (-virasoroUhat c ut) * (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut)
        (fun ut : ℝ => -((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          ((tap (virasoroDeltaChart c ut) * gV (virasoroDeltaChart c ut) *
            K_ut (virasoroUChart c (virasoroDeltaChart c ut / c))) *
          deriv (virasoroDeltaChart c) ut)))
        (uIcc (φR (-R)) 0) := fun ut hut => by
      rw [uIcc_of_le hφR_negR.le] at hut
      have hmem : virasoroDeltaChart c ut ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) :=
        himg_eq ▸ mem_image_of_mem _ (by rwa [uIcc_of_le hφR_negR.le])
      have htap_eq : tap (virasoroDeltaChart c ut) = lowerWR R (-virasoroUhat c ut) := by
        dsimp [tap]; unfold lowerTaper
        dsimp only [φR] at hmem
        simp only [hmem.1, hmem.2, and_self, ↓reduceIte]
        rw [virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
      dsimp only [gV]
      rw [htap_eq, psiTilde_re_ofReal virasoroProblem hc0 hwf.1 (hut_A2 ut hut),
        virasoroUChart_deltaChart hc0 (hut_A2 ut hut)]
      ring
    rw [intervalIntegral.integral_congr hfn_sub, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_symm (virasoroDeltaChart c (φR (-R))) (virasoroDeltaChart c 0),
      mul_neg]
    congr 1; congr 1
    simpa only [Function.comp_def] using
      (intervalIntegral.integral_comp_mul_deriv' hd_all hcont_der h_tap_K_cont).symm
  -- Step 3: Split `[φR (-R), 0]` at `φR 0`
  have hφR_neg_0 : φR (-R) ≤ φR 0 :=
    hφR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩ ⟨by linarith only [hR0], hR0.le⟩ (by linarith only [hR0])
  have h_int_ut_full : ContinuousOn (fun ut : ℝ => lowerWR R (-virasoroUhat c ut) *
      (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut)
      (Icc (min (φR (-R)) (φR 0)) (max (φR 0) 0)) := by
    have hband : Icc (min (φR (-R)) (φR 0)) (max (φR 0) 0) ⊆
        Icc (-(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2) := fun ut hut =>
      ⟨(le_min (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).1
        (h_band_phiR 0 ⟨by linarith only [hR0], hR0.le⟩).1).trans hut.1,
       hut.2.trans (max_le ((abs_le.mp hφR_0_abs).2.trans (by norm_num)) (by norm_num))⟩
    have hA2_full : Icc (min (φR (-R)) (φR 0)) (max (φR 0) 0) ⊆
        Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun ut hut =>
      (by
        have h1 := (abs_le.mp (h_band_phiR (-R) ⟨le_rfl, by linarith only [hR0]⟩).2).1
        have h2 := abs_le.mp (h_band_phiR 0 ⟨by linarith only [hR0], hR0.le⟩).2
        exact ⟨(le_min h1 h2.1).trans hut.1,
          hut.2.trans (max_le h2.2 (sq_nonneg _))⟩)
    have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
    exact ((hWR_c.continuousOn.comp (ContinuousOn.neg (h_uhat_cont.mono hband)) (mapsTo_univ _ _)).mul
      (hψ_re_cont_A2.mono hA2_full)).mul (hK_ut_cont.mono hband)
  have h_ut_split :
      (∫ ut in (φR (-R))..0, lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) =
        (∫ ut in (φR (-R))..(φR 0), lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) +
        (∫ ut in (φR 0)..0, lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) := by
    have hmin : min (φR (-R)) (φR 0) ≤ φR (-R) := min_le_left _ _
    have hmax : max (φR 0) 0 ≥ 0 := le_max_right _ _
    have hi1 : IntervalIntegrable (fun ut => lowerWR R (-virasoroUhat c ut) *
        (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) volume (φR (-R)) (φR 0) :=
      (h_int_ut_full.mono (Icc_subset_Icc hmin (le_max_left _ _))).intervalIntegrable_of_Icc hφR_neg_0
    have hi2 : IntervalIntegrable (fun ut => lowerWR R (-virasoroUhat c ut) *
        (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) volume (φR 0) 0 := by
      rcases le_total (φR 0) 0 with h | h
      · exact (h_int_ut_full.mono (Icc_subset_Icc (min_le_right _ _) hmax)).intervalIntegrable_of_Icc h
      · exact ((h_int_ut_full.mono (Icc_subset_Icc ((min_le_left _ _).trans hφR_negR.le)
          (le_max_left _ _))).intervalIntegrable_of_Icc h).symm
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  -- Bound the short strip `[φR 0, 0]` by `C_st * c^{-4/3}`
  have h_strip_bd : |∫ ut in (φR 0)..0, lowerWR R (-virasoroUhat c ut) *
      (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut| ≤ C_st * c ^ (-(4 / 3 : ℝ)) := by
    have hQ3_L1 : ∫ ut in (-(virasoroAC c ^ 2))..(virasoroAC c ^ 2),
        ‖psiTilde virasoroProblem c g (ut : ℂ)‖ ≤ 1 := by
      rw [funext (psiTilde_virasoroProblem hc0.le g)]
      exact (lemmaQ_part3 (hcc_Q.trans hc) hwf).2.1
    have hA2_pos : 0 < virasoroAC c ^ 2 := by rw [virasoroAC_sq c hc0.le]; have := virasoroBV_pos; positivity
    have h_int_A2 : IntervalIntegrable (fun ut : ℝ => ‖psiTilde virasoroProblem c g (ut : ℂ)‖)
        volume (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
      rw [funext (psiTilde_virasoroProblem hc0.le g)]
      exact (continuous_norm.comp_continuousOn ((virasoroPsiTilde_analyticOnNhd (by linarith only [hc_10000]) hwf.1).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun ut hut => virasoro_closedBall_subset_psiDom hc0
          (mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hut)))).intervalIntegrable_of_Icc
        (by linarith only [hA2_pos])
    have hlo : min (φR 0) 0 ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
      have h1 := abs_le.mp (h_band_phiR 0 ⟨by linarith only [hR0], hR0.le⟩).2
      exact ⟨le_min h1.1 (by linarith only [hA2_pos]), (min_le_right _ _).trans hA2_pos.le⟩
    have hhi : max (φR 0) 0 ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := by
      have h1 := abs_le.mp (h_band_phiR 0 ⟨by linarith only [hR0], hR0.le⟩).2
      exact ⟨(by linarith only [hA2_pos] : -(virasoroAC c ^ 2) ≤ 0).trans (le_max_right _ _),
        max_le h1.2 hA2_pos.le⟩
    have h_norm_sub : ∫ ut in (min (φR 0) 0)..(max (φR 0) 0), ‖psiTilde virasoroProblem c g (ut : ℂ)‖ ≤ 1 := by
      rw [intervalIntegral.integral_of_le min_le_max]
      have hle : ∫ ut in Ioc (min (φR 0) 0) (max (φR 0) 0), ‖psiTilde virasoroProblem c g (ut : ℂ)‖ ≤
          ∫ ut in Ioc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2), ‖psiTilde virasoroProblem c g (ut : ℂ)‖ :=
        setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hA2_pos])).mp h_int_A2)
          (ae_of_all _ fun _ => norm_nonneg _) (Ioc_subset_Ioc hlo.1 hhi.2).eventuallySubset
      have h_eq_A2 : ∫ ut in (-(virasoroAC c ^ 2))..(virasoroAC c ^ 2), ‖psiTilde virasoroProblem c g (ut : ℂ)‖ =
          ∫ ut in Ioc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2), ‖psiTilde virasoroProblem c g (ut : ℂ)‖ :=
        intervalIntegral.integral_of_le (by linarith only [hA2_pos])
      rw [← h_eq_A2] at hle
      exact hle.trans hQ3_L1
    have hK_bd1 : ∀ ut : ℝ, |K_ut ut| ≤ 1 := fun ut => by
      dsimp [K_ut]
      rcases le_or_gt 0 ut with hut_nn | hut_neg
      · have hs : airyUpSqrt (ut : ℂ) = ((√ut : ℝ) : ℂ) := airyUpSqrt_ofReal_nonneg hut_nn
        have him0 : ((4 / 3 : ℂ) * (ut : ℂ) * ((√ut : ℝ) : ℂ) +
            2 * ((√ut : ℝ) : ℂ) * ((virasoroUhat c ut : ℂ) - (ut : ℂ))).im = 0 := by simp
        rw [hs, Complex.exp_im, him0, Real.sin_zero, mul_zero, abs_zero]; norm_num
      · have hs : airyUpSqrt (ut : ℂ) = ((√(-ut) : ℝ) : ℂ) * I :=
          by simpa only [neg_neg] using airyUpSqrt_ofReal_neg (by linarith only [hut_neg] : 0 < -ut)
        have hre0 : ((4 / 3 : ℂ) * (ut : ℂ) * (((√(-ut) : ℝ) : ℂ) * I) +
            2 * (((√(-ut) : ℝ) : ℂ) * I) * ((virasoroUhat c ut : ℂ) - (ut : ℂ))).re = 0 := by simp
        have hnorm1 : ‖Complex.exp ((4 / 3 : ℂ) * (ut : ℂ) * airyUpSqrt (ut : ℂ) +
            2 * airyUpSqrt (ut : ℂ) * ((virasoroUhat c ut : ℂ) - (ut : ℂ)))‖ = 1 := by
          rw [hs, Complex.norm_exp, hre0, Real.exp_zero]
        exact (Complex.abs_im_le_norm _).trans_eq hnorm1
    have hWR_st : ∀ ut ∈ Icc (min (φR 0) 0) (max (φR 0) 0),
        |lowerWR R (-virasoroUhat c ut)| ≤ C_st * c ^ (-(4 / 3 : ℝ)) := fun ut hut => by
      have hut_abs : |ut| ≤ 1 / 4 := abs_le.mpr ⟨(le_min (abs_le.mp hφR_0_abs).1 (by norm_num)).trans hut.1,
        hut.2.trans (max_le (abs_le.mp hφR_0_abs).2 (by norm_num))⟩
      have hut_lo : -(5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut := by
        have : 16 ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
          unfold lowerRmin at hmin16; linarith only [hmin16]
        linarith only [(abs_le.mp hut_abs).1, this]
      have hsub := virasoroUhat_sub_id_le_half hc_10000 hmin16 hc_strip hut_lo ((abs_le.mp hut_abs).2.trans (by norm_num))
      have huhat_le1 : |virasoroUhat c ut| ≤ 1 := by
        calc |virasoroUhat c ut| = |ut + (virasoroUhat c ut - ut)| := by ring_nf
          _ ≤ |ut| + |virasoroUhat c ut - ut| := abs_add_le _ _
          _ ≤ 1 / 4 + 1 / 2 := add_le_add hut_abs hsub
          _ ≤ 1 := by norm_num
      have hwb := lowerWR_bd_of_abs_le hR0 (by rw [abs_neg]; exact huhat_le1.trans (by linarith only [hR_ge16]))
      have hpow12 : (-virasoroUhat c ut / R) ^ 12 ≤ R ^ (-12 : ℝ) := by
        have h1 : |-virasoroUhat c ut / R| ≤ 1 / R := by
          rw [abs_div, abs_neg, abs_of_pos hR0]; exact div_le_div_of_nonneg_right huhat_le1 hR0.le
        have h12 := pow_le_pow_left₀ (abs_nonneg _) h1 12
        rwa [(by decide : Even 12).pow_abs, one_div, inv_pow, ← Real.rpow_natCast R 12,
          ← Real.rpow_neg hR0.le] at h12
      have hrmin_pos : 0 < lowerRmin virasoroC1 c := by unfold lowerRmin; positivity
      have hR12_le : R ^ (-12 : ℝ) ≤ virasoroC1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hrmin_pos hR.1 (by norm_num : (-12 : ℝ) ≤ 0)
        have h2 : (lowerRmin virasoroC1 c) ^ (-12 : ℝ) = virasoroC1 ^ (-24 : ℝ) * c ^ (-8 : ℝ) := by
          unfold lowerRmin
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast virasoroC1 2, ← Real.rpow_mul hc1_pos.le, ← Real.rpow_mul hc0.le]
          norm_num
        calc R ^ (-12 : ℝ) ≤ virasoroC1 ^ (-24 : ℝ) * c ^ (-8 : ℝ) := h1.trans_eq h2
          _ ≤ virasoroC1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) (by positivity)
      rw [abs_of_nonneg hwb.1]
      calc lowerWR R (-virasoroUhat c ut) ≤ 2 * (-virasoroUhat c ut / R) ^ 12 := hwb.2.2
        _ ≤ 2 * R ^ (-12 : ℝ) := by gcongr
        _ ≤ 2 * (virasoroC1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ))) := by gcongr
        _ = C_st * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_st]; ring
    have h_abs_min_max : |∫ ut in (min (φR 0) 0)..(max (φR 0) 0),
        lowerWR R (-virasoroUhat c ut) * (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut| ≤
        C_st * c ^ (-(4 / 3 : ℝ)) := by
      have hC_st_nn : 0 ≤ C_st * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_st]; positivity
      have hi_l : IntervalIntegrable (fun ut => |lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut|) volume (min (φR 0) 0) (max (φR 0) 0) :=
        ((h_int_ut_full.mono (Icc_subset_Icc ((min_le_left _ _).trans (le_min hφR_neg_0 hφR_negR.le))
          le_rfl)).abs).intervalIntegrable_of_Icc min_le_max
      have hi_r : IntervalIntegrable (fun ut => (C_st * c ^ (-(4 / 3 : ℝ))) *
          ‖psiTilde virasoroProblem c g (ut : ℂ)‖) volume (min (φR 0) 0) (max (φR 0) 0) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le min_le_max]
        have hiA : IntegrableOn (fun ut : ℝ => ‖psiTilde virasoroProblem c g (ut : ℂ)‖)
            (Ioc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hA2_pos])).mp h_int_A2
        exact (hiA.mono_set (Ioc_subset_Ioc hlo.1 hhi.2)).const_mul _
      calc |∫ ut in (min (φR 0) 0)..(max (φR 0) 0),
            lowerWR R (-virasoroUhat c ut) * (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut|
          ≤ ∫ ut in (min (φR 0) 0)..(max (φR 0) 0),
              |lowerWR R (-virasoroUhat c ut) * (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut| :=
            intervalIntegral.abs_integral_le_integral_abs min_le_max
        _ ≤ ∫ ut in (min (φR 0) 0)..(max (φR 0) 0),
              (C_st * c ^ (-(4 / 3 : ℝ))) * ‖psiTilde virasoroProblem c g (ut : ℂ)‖ := by
            refine intervalIntegral.integral_mono_on min_le_max hi_l hi_r fun ut hut => ?_
            rw [abs_mul, abs_mul]
            calc |lowerWR R (-virasoroUhat c ut)| * |(psiTilde virasoroProblem c g (ut : ℂ)).re| * |K_ut ut|
                ≤ (C_st * c ^ (-(4 / 3 : ℝ))) * ‖psiTilde virasoroProblem c g (ut : ℂ)‖ * 1 := by
                  gcongr; exact hWR_st ut hut; exact Complex.abs_re_le_norm _; exact hK_bd1 ut
              _ = _ := mul_one _
        _ = (C_st * c ^ (-(4 / 3 : ℝ))) *
              ∫ ut in (min (φR 0) 0)..(max (φR 0) 0), ‖psiTilde virasoroProblem c g (ut : ℂ)‖ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C_st * c ^ (-(4 / 3 : ℝ))) * 1 := mul_le_mul_of_nonneg_left h_norm_sub hC_st_nn
        _ = C_st * c ^ (-(4 / 3 : ℝ)) := mul_one _
    rcases le_total (φR 0) 0 with h | h
    · simpa only [min_eq_left h, max_eq_right h] using h_abs_min_max
    · rw [intervalIntegral.integral_symm 0 (φR 0), abs_neg]
      simpa only [min_eq_right h, max_eq_left h] using h_abs_min_max
  -- Step 4: Pull back `[φR (-R), φR 0]` to `v ∈ [0, R]`
  let F_re : ℝ → ℝ := fun u => (lowerF virasoroProblem virasoroPhi c g (u : ℂ)).re
  have hF_re_eq : ∀ u ∈ Icc (-R) R,
      F_re u = (psiTilde virasoroProblem c g (φR u : ℂ)).re * φR' u := fun u hu => by
    have him0 : (virasoroPhi c (u : ℂ)).im = 0 := hφ_real_R u (abs_le.mpr hu)
    have hφ_c : virasoroPhi c (u : ℂ) = (φR u : ℂ) := Complex.ext rfl him0
    have hA2 := (h_band_phiR u hu).2
    have him_ψ : (psiTilde virasoroProblem c g (φR u : ℂ)).im = 0 :=
      psiTilde_im_ofReal virasoroProblem hc0 hwf.1 hA2
    have him_d : (deriv (virasoroPhi c) (u : ℂ)).im = 0 := (hφ_real_h u (abs_le.mpr hu)).2.2.2.2
    dsimp [F_re]; unfold lowerF
    rw [hφ_c, Complex.mul_re, him_ψ, him_d]; ring
  have hφR_deriv_cont : ContinuousOn φR' (Icc (-R) R) := by
    have hd_an : AnalyticOnNhd ℂ (deriv (virasoroPhi c)) (ball 0 ρ_ch) :=
      (hφ_diff.analyticOnNhd isOpen_ball).deriv
    exact Complex.continuous_re.comp_continuousOn (hd_an.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun u hu => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.mpr hu).trans_lt hR_lt_ρch)
  have h_ut_eq_ec :
      (∫ ut in (φR (-R))..(φR 0), lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) =
        ∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) *
          (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))).im := by
    have h_negR_0 :
        (∫ ut in (φR (-R))..(φR 0), lowerWR R (-virasoroUhat c ut) *
            (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) =
          ∫ u in (-R)..0, lowerWR R (-u) * F_re u *
            (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im := by
      have hfn : EqOn (fun u => lowerWR R (-u) * F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im)
          (fun u => (lowerWR R (-virasoroUhat c (φR u)) *
            (psiTilde virasoroProblem c g (φR u : ℂ)).re * K_ut (φR u)) * φR' u)
          (uIcc (-R) 0) := fun u hu => by
        rw [uIcc_of_le (by linarith only [hR0])] at hu
        have hu_in : u ∈ Icc (-R) R := ⟨hu.1, hu.2.trans hR0.le⟩
        have him0 : (virasoroPhi c (u : ℂ)).im = 0 := hφ_real_R u (abs_le.mpr hu_in)
        have hφ_c : virasoroPhi c (u : ℂ) = (φR u : ℂ) := Complex.ext rfl him0
        have hu_eq : virasoroUhat c (φR u) = u := hφ_uhat_ch u ((abs_le.mpr hu_in).trans hR_hi)
        have hK_eq : (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im = K_ut (φR u) := by
          unfold lowerEc K_ut; rw [hφ_c, hu_eq]
        dsimp only
        rw [hK_eq, hF_re_eq u hu_in, hu_eq]; ring
      rw [intervalIntegral.integral_congr hfn]
      have himg : φR '' uIcc (-R) 0 ⊆ Icc (φR (-R)) (φR 0) := by
        rintro ut ⟨u, hu, rfl⟩
        rw [uIcc_of_le (by linarith only [hR0])] at hu
        have hu_in : u ∈ Icc (-R) R := ⟨hu.1, hu.2.trans hR0.le⟩
        exact ⟨hφR_strictMono.monotoneOn ⟨le_rfl, by linarith only [hR0]⟩ hu_in hu.1,
          hφR_strictMono.monotoneOn hu_in ⟨by linarith only [hR0], hR0.le⟩ hu.2⟩
      have hcont_ut : ContinuousOn (fun ut : ℝ => lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) (φR '' uIcc (-R) 0) := by
        refine h_int_ut_full.mono (himg.trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
      exact (intervalIntegral.integral_comp_mul_deriv'
        (fun u hu => hφR_deriv u (by rw [uIcc_of_le (by linarith only [hR0])] at hu; exact ⟨hu.1, hu.2.trans hR0.le⟩))
        (hφR_deriv_cont.mono (by rw [uIcc_of_le (by linarith only [hR0])]; exact Icc_subset_Icc_right hR0.le))
        hcont_ut).symm
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun u => lowerWR R (-u) * F_re u * (Complex.exp (lowerEc virasoroPhi c (u : ℂ))).im)
    simp only [neg_zero, neg_neg] at hcomp
    exact h_negR_0.trans hcomp.symm
  -- Step 5: Combine `X_w` and `Y_win^w|_{W=1}` into `∫_0^R w_R(v) F_re(-v) (exp(lowerEc(-v)) - airyUpE(-v)).im dv`
  have hF_re_cont : ContinuousOn F_re (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hRR')
  have hK_cont_ec := (lowerEc_holo_cont hR0.le hR_lt_ρch hφ_diff hφ_real_R hφ_der_R).1
  have hdiff_cont : ContinuousOn (fun v : ℝ => lowerWR R v * F_re (-v) *
      (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im) (Icc 0 R) := by
    have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
    have hF_neg : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc 0 R) :=
      hF_re_cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hR0]⟩
    have hEc_neg : ContinuousOn (fun v : ℝ => Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))) (Icc 0 R) :=
      hK_cont_ec.cexp.comp (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
        fun v hv => ⟨by rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2, by simp⟩
    have hE_neg : ContinuousOn (fun v : ℝ => airyUpE ((-v : ℝ) : ℂ)) (Icc 0 R) :=
      continuousOn_airyUpE.comp (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
        fun _ _ => by simp
    exact (hWR_c.continuousOn.mul hF_neg).mul (Complex.continuous_im.comp_continuousOn (hEc_neg.sub hE_neg))
  have h_sum_eq_diff :
      (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) *
          (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))).im) =
      ∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im := by
    have hi1 : IntervalIntegrable (fun v => lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))
        volume 0 R := by
      have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
      have hF_neg : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc 0 R) :=
        hF_re_cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hR0]⟩
      have hS : Continuous (fun v : ℝ => Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) :=
        Real.continuous_sin.comp (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num)))
      exact ((hWR_c.continuousOn.mul hF_neg).mul hS.continuousOn).intervalIntegrable_of_Icc hR0.le
    have hi2 : IntervalIntegrable (fun v => lowerWR R v * F_re (-v) *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))).im) volume 0 R := by
      have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
      have hF_neg : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc 0 R) :=
        hF_re_cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hR0]⟩
      have hEc_neg : ContinuousOn (fun v : ℝ => (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))).im) (Icc 0 R) :=
        Complex.continuous_im.comp_continuousOn (hK_cont_ec.cexp.comp
          (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
          fun v hv => ⟨by rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2, by simp⟩)
      exact ((hWR_c.continuousOn.mul hF_neg).mul hEc_neg).intervalIntegrable_of_Icc hR0.le
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne0] with v hv0 hv_mem
    rw [uIoc_of_le hR0.le] at hv_mem
    have hneg_lt : -v < 0 := by linarith only [hv_mem.1, hv0]
    rw [Complex.sub_im, airyUpE_im_real]
    simp only [hneg_lt, ↓reduceIte, neg_neg]
    ring
  -- Step 6: Split `[0, R]` at `v₁`, bound `[0, v₁]` and `[v₁, R]`
  have h_diff_int : IntervalIntegrable (fun v : ℝ => lowerWR R v * F_re (-v) *
      (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im) volume 0 R :=
    hdiff_cont.intervalIntegrable_of_Icc hR0.le
  have hv1_mem : v₁ ∈ uIcc 0 R := by rw [uIcc_of_le hR0.le]; exact ⟨hv1_pos.le, hR_v1⟩
  have h_split_v1 := intervalIntegral.integral_add_adjacent_intervals
    (h_diff_int.mono_set (uIcc_subset_uIcc_left hv1_mem))
    (h_diff_int.mono_set (uIcc_subset_uIcc_right hv1_mem))
  have h_L1_neg : ∫ v in (0 : ℝ)..R, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ ≤ 1 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x => ‖lowerF virasoroProblem virasoroPhi c g (x : ℂ)‖)
    simp only [neg_zero] at hcomp
    have hi_norm : IntervalIntegrable (fun x => ‖lowerF virasoroProblem virasoroPhi c g (x : ℂ)‖) volume (-R) R :=
      (continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun x hx => mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hx).trans_lt hRR'))).intervalIntegrable_of_Icc
        (by linarith only [hR0])
    have h0_mem : (0 : ℝ) ∈ uIcc (-R) R := by rw [uIcc_of_le (by linarith only [hR0])]; exact ⟨by linarith only [hR0], hR0.le⟩
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hi_norm.mono_set (uIcc_subset_uIcc_left h0_mem)) (hi_norm.mono_set (uIcc_subset_uIcc_right h0_mem))
    have hnn0R : 0 ≤ ∫ x in (0 : ℝ)..R, ‖lowerF virasoroProblem virasoroPhi c g (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg hR0.le fun _ _ => norm_nonneg _
    rw [← hcomp] at hsp
    linarith only [hsp, hnn0R, hL1]
  have hrmin_pos : 0 < lowerRmin virasoroC1 c := by unfold lowerRmin; positivity
  have hR12_le : R ^ (-12 : ℝ) ≤ virasoroC1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hrmin_pos hR.1 (by norm_num : (-12 : ℝ) ≤ 0)
    have h2 : (lowerRmin virasoroC1 c) ^ (-12 : ℝ) = virasoroC1 ^ (-24 : ℝ) * c ^ (-8 : ℝ) := by
      unfold lowerRmin
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast virasoroC1 2, ← Real.rpow_mul hc1_pos.le, ← Real.rpow_mul hc0.le]
      norm_num
    calc R ^ (-12 : ℝ) ≤ virasoroC1 ^ (-24 : ℝ) * c ^ (-8 : ℝ) := h1.trans_eq h2
      _ ≤ virasoroC1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) (by positivity)
  have h_bd_0_v1 : |∫ v in (0 : ℝ)..v₁, lowerWR R v * F_re (-v) *
      (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
      C_v1 * c ^ (-(4 / 3 : ℝ)) := by
    have hC_v1_nn : 0 ≤ C_v1 * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_v1]; positivity
    have hi_abs := (h_diff_int.mono_set (uIcc_subset_uIcc_left hv1_mem)).abs
    have hi_norm_0v1 : IntervalIntegrable (fun v => (C_v1 * c ^ (-(4 / 3 : ℝ))) *
        ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖) volume 0 v₁ :=
      ((continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp
        (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
        fun v hv => mem_ball_zero_iff.mpr (by
          dsimp only [Function.comp_def]; rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]; exact (hv.2.trans hR_v1).trans_lt hRR'))).const_mul _).intervalIntegrable_of_Icc hv1_pos.le
    have h_L1_0v1 : ∫ v in (0 : ℝ)..v₁, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ ≤ 1 := by
      have hi_full : IntervalIntegrable (fun v => ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖) volume 0 R :=
        (continuous_norm.comp_continuousOn (hf_diff.continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _))
          fun v hv => mem_ball_zero_iff.mpr (by
            dsimp only [Function.comp_def]; rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2.trans_lt hRR'))).intervalIntegrable_of_Icc hR0.le
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hi_full.mono_set (uIcc_subset_uIcc_left hv1_mem)) (hi_full.mono_set (uIcc_subset_uIcc_right hv1_mem))
      have hnn : 0 ≤ ∫ v in v₁..R, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ :=
        intervalIntegral.integral_nonneg hR_v1 fun _ _ => norm_nonneg _
      linarith only [hsp, hnn, h_L1_neg]
    calc |∫ v in (0 : ℝ)..v₁, lowerWR R v * F_re (-v) *
          (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im|
        ≤ ∫ v in (0 : ℝ)..v₁, |lowerWR R v * F_re (-v) *
            (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| :=
          intervalIntegral.abs_integral_le_integral_abs hv1_pos.le
      _ ≤ ∫ v in (0 : ℝ)..v₁, (C_v1 * c ^ (-(4 / 3 : ℝ))) *
            ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ := by
          refine intervalIntegral.integral_mono_on hv1_pos.le hi_abs hi_norm_0v1 fun v hv => ?_
          have hvR : |v| ≤ R := by rw [abs_of_nonneg hv.1]; exact hv.2.trans hR_v1
          have hwb := lowerWR_bd_of_abs_le hR0 hvR
          have hpow12 : 2 * (v / R) ^ 12 ≤ (C_v1 / 2) * c ^ (-(4 / 3 : ℝ)) := by
            have hv12 : (v / R) ^ 12 ≤ (v₁ / R) ^ 12 :=
              pow_le_pow_left₀ (div_nonneg hv.1 hR0.le) (div_le_div_of_nonneg_right hv.2 hR0.le) 12
            have h12_eq : (v₁ / R) ^ 12 = v₁ ^ 12 * R ^ (-12 : ℝ) := by
              rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast R 12, ← Real.rpow_neg hR0.le]
              norm_num
            calc 2 * (v / R) ^ 12 ≤ 2 * (v₁ ^ 12 * R ^ (-12 : ℝ)) := by linarith only [hv12, h12_eq]
              _ ≤ 2 * (v₁ ^ 12 * (virasoroC1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)))) := by gcongr
              _ = (C_v1 / 2) * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_v1]; ring
          have him_ec2 : |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤ 2 := by
            have h_ec1 : |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))).im| ≤ 1 := by
              have h_im0 : (virasoroPhi c ((-v : ℝ) : ℂ)).im = 0 := hφ_real_R (-v) (by simpa using hvR)
              set w := (virasoroPhi c ((-v : ℝ) : ℂ)).re
              have hw_c : virasoroPhi c ((-v : ℝ) : ℂ) = (w : ℂ) := Complex.ext rfl h_im0
              rcases le_or_gt 0 w with hw_nn | hw_neg
              · have hs : airyUpSqrt (w : ℂ) = ((√w : ℝ) : ℂ) := airyUpSqrt_ofReal_nonneg hw_nn
                have him0 : (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)).im = 0 := by
                  unfold lowerEc; rw [hw_c, hs]; push_cast; simp
                rw [Complex.exp_im, him0, Real.sin_zero, mul_zero, abs_zero]; norm_num
              · have hs : airyUpSqrt (w : ℂ) = ((√(-w) : ℝ) : ℂ) * I := by
                  simpa only [neg_neg] using airyUpSqrt_ofReal_neg (by linarith only [hw_neg] : 0 < -w)
                have hre0 : (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)).re = 0 := by
                  unfold lowerEc; rw [hw_c, hs]; push_cast; simp
                have hn1 : ‖Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ))‖ = 1 := by
                  rw [Complex.norm_exp, hre0, Real.exp_zero]
                exact (Complex.abs_im_le_norm _).trans_eq hn1
            have h_e1 : |(airyUpE ((-v : ℝ) : ℂ)).im| ≤ 1 := by
              rw [airyUpE_im_real]
              rcases lt_or_ge (-v) 0 with hlt | hge
              · simp only [hlt, ↓reduceIte, abs_neg]; exact Real.abs_sin_le_one _
              · simp only [not_lt.mpr hge, ↓reduceIte, abs_zero]; norm_num
            rw [Complex.sub_im]
            exact (abs_sub _ _).trans (by linarith only [h_ec1, h_e1])
          rw [abs_mul, abs_mul, abs_of_nonneg hwb.1]
          calc lowerWR R v * |F_re (-v)| *
                |(Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im|
              ≤ ((C_v1 / 2) * c ^ (-(4 / 3 : ℝ))) * ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ * 2 := by
                gcongr; exact hwb.2.2.trans hpow12; exact Complex.abs_re_le_norm _
            _ = (C_v1 * c ^ (-(4 / 3 : ℝ))) * ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ := by ring
      _ = (C_v1 * c ^ (-(4 / 3 : ℝ))) * ∫ v in (0 : ℝ)..v₁, ‖lowerF virasoroProblem virasoroPhi c g ((-v : ℝ) : ℂ)‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (C_v1 * c ^ (-(4 / 3 : ℝ))) * 1 := mul_le_mul_of_nonneg_left h_L1_0v1 hC_v1_nn
      _ = C_v1 * c ^ (-(4 / 3 : ℝ)) := mul_one _
  -- Step 7: Bound `[v₁, R]` by `(C_small + C_main) * c^{-4/3}`
  have h_bd_v1_R : |∫ v in v₁..R, lowerWR R v * F_re (-v) *
      (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
      (C_small + C_main) * c ^ (-(4 / 3 : ℝ)) :=
    weighted_slit_v1_R_bd hc_10000 hR hR_v1 hR_AThr hR_AC hT_lo hT_R hT_hi hwf hmom_bd hM_pos hv1_4
      hRR' hR_lt_ρch hf_diff hφ_diff hφ_real_R hφ_close_R hφ_der_R hCch_c13 hsq_bd_v1
      h_L1_neg hψ_re_cont_A2 hφR_deriv hφR_deriv_pos hφR_deriv_cont hφR_strictMono
      h_phiR_diff h_band_phiR hF_re_eq h_diff_int
  -- Assemble all pieces
  have h_eq_all :
      (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
            tap t * gV t * (Wf t * sinF t)) =
      ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * gV t * (Wf t * sinF t)) -
        (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * gV t * sinF t)) +
      (∫ ut in (φR 0)..0, lowerWR R (-virasoroUhat c ut) *
          (psiTilde virasoroProblem c g (ut : ℂ)).re * K_ut ut) +
      (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im) := by
    rw [← h_sum_eq_diff, ← h_ut_eq_ec, h_t_to_ut, h_ut_split]
    ring
  change |(∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
      (virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))),
          tap t * gV t * (Wf t * sinF t))| ≤ C_tot * c ^ (-(4 / 3 : ℝ))
  rw [h_eq_all]
  have h_bd_0_R :
      |∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) *
        (Complex.exp (lowerEc virasoroPhi c ((-v : ℝ) : ℂ)) - airyUpE ((-v : ℝ) : ℂ)).im| ≤
      (C_v1 + (C_small + C_main)) * c ^ (-(4 / 3 : ℝ)) := by
    rw [← h_split_v1]
    exact ((abs_add_le _ _).trans (add_le_add h_bd_0_v1 h_bd_v1_R)).trans_eq (by ring)
  have h_tri1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hw_res h_strip_bd)) h_bd_0_R)
  refine h_tri1.trans_eq ?_
  dsimp [C_tot]; ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_slit_phase_weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoro_slit_phase_weighted_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
