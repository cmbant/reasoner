module

public import FormalResearch.ModularBootstrap.Duality.Primal.HbMassProfile

/-!
# Chart bounds for the near-optimal mass estimates (`dsl:hb-mass`)

Problem-independent helper module:
* Chart MVT bounds (`virasoroDeltaChart_mvt_bounds`) and Jacobian ratio (`jacRatio`) bounds;
* the Airy-window bounds `uAiry_window_t_bounds`.
The problem-dependent tail bound `∫_{[B_n, ∞)} (g_{*,n} / 2π) dν_n ≤ C η_n / c_n^{1/3}` for a common source is
`near_opt_extremal_le_src` (`Mixtures/HbSrcMassMoments`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.Hadamard
  FormalResearch.ArgPrinciple

private instance (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-! ### 1. Chart MVT bounds and Jacobian ratio bounds -/

lemma virasoroDeltaChart_mvt_bounds :
    ∃ C_d : ℝ, cStar / 2 ≤ C_d ∧
      ∀ {c u1 u2 : ℝ}, 0 < c → |u1| ≤ virasoroAC c ^ 2 → |u2| ≤ virasoroAC c ^ 2 → u1 ≤ u2 →
        (cStar / 2) * c ^ ((1 : ℝ) / 3) * (u2 - u1) ≤
          virasoroDeltaChart c u1 - virasoroDeltaChart c u2 ∧
        virasoroDeltaChart c u1 - virasoroDeltaChart c u2 ≤
          C_d * c ^ ((1 : ℝ) / 3) * (u2 - u1) := by
  obtain ⟨C_d, hCd, hder⟩ := virasoroDeltaChart_deriv_abs_bounds
  refine ⟨C_d, hCd, fun {c u1 u2} hc hu1 hu2 hle => ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hsub : ∀ u ∈ Icc u1 u2, |u| ≤ virasoroAC c ^ 2 := fun u hu => by
    have h1 := abs_le.mp hu1; have h2 := abs_le.mp hu2
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont : ContinuousOn (virasoroDeltaChart c) (Icc u1 u2) := fun u hu =>
    (virasoroDeltaChart_hasDerivAt hc (hsub u hu)).continuousAt.continuousWithinAt
  have hdiff : ∀ u ∈ Ioo u1 u2, HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) u) u := fun u hu => by
    have hd := virasoroDeltaChart_hasDerivAt hc (hsub u (Ioo_subset_Icc_self hu))
    rwa [hd.deriv]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (virasoroDeltaChart c) (fun u => deriv (virasoroDeltaChart c) u)
    hlt hcont hdiff
  have hbd := hder hc (hsub ξ (Ioo_subset_Icc_self hξ))
  have hne : u2 - u1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hpos : 0 < u2 - u1 := sub_pos.mpr hlt
  have heq : virasoroDeltaChart c u1 - virasoroDeltaChart c u2 =
      (-deriv (virasoroDeltaChart c) ξ) * (u2 - u1) := by
    rw [eq_div_iff hne] at hslope; linarith
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hbd.1 hpos.le, mul_le_mul_of_nonneg_right hbd.2 hpos.le⟩

/-- Ratio `jAiry c t / (- deriv (virasoroDeltaChart c) (chartUT c t))` converting
`spectralWeight prob c t * (psiTilde prob c gs (chartUT c t)).re` to `gs t / (2 * π)`. -/
noncomputable def jacRatio (c t : ℝ) : ℝ :=
  jAiry c t / (-deriv (virasoroDeltaChart c) (chartUT c t))

lemma gs_div_two_pi_eq_jacRatio (prob : FixedWeightProblem) {c t : ℝ} (hc : 0 < c)
    (hsh : prob.totalShift ≤ c / 12) (ht : 0 < t) {gs : ℝ → ℝ} (htc : TestClass prob (c / 12) gs)
    (hM : prob.cardyNorm (c / 12) gs = 1) (hu_vac : |chartUT c t| ≤ virasoroAC c ^ 2)
    (hΔ : virasoroDeltaChart c (chartUT c t) = t) :
    gs t / (2 * Real.pi) =
      jacRatio c t * spectralWeight prob c t * (psiTilde prob c gs (chartUT c t : ℂ)).re := by
  obtain ⟨_, _, hder⟩ := virasoroDeltaChart_deriv_abs_bounds
  have hder_pos : 0 < -deriv (virasoroDeltaChart c) (chartUT c t) :=
    lt_of_lt_of_le (mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc _)) (hder hc hu_vac).1
  have hV_pos : 0 < prob.cardyV (c / 12) t := prob.cardyV_pos hsh ht
  have hJ_pos : 0 < jAiry c t := jAiry_pos hc ht
  have hre := psiTilde_re_ofReal prob hc htc hu_vac
  rw [hre, hM, hΔ, inv_one, one_mul]
  unfold jacRatio spectralWeight
  field_simp [neg_ne_zero.mp hder_pos.ne', hV_pos.ne', hJ_pos.ne', Real.pi_ne_zero]

lemma jacRatio_bounds {M : ℝ} (hM : 0 ≤ M) :
    ∃ c0 jac_lo jac_hi : ℝ, max 1 M ≤ c0 ∧ 0 < jac_lo ∧ jac_lo ≤ jac_hi ∧
      ∀ {c t : ℝ}, c0 ≤ c → 0 < t → |uAiry c t| ≤ M →
        |chartUT c t| ≤ virasoroAC c ^ 2 →
        jac_lo ≤ jacRatio c t ∧ jacRatio c t ≤ jac_hi := by
  obtain ⟨C_d, hCd, hder⟩ := virasoroDeltaChart_deriv_abs_bounds
  obtain ⟨C_ut, c_ut, _, _, hC_ut⟩ := chartUT_sub_uAiry_err hM
  let c_x : ℝ := ((2 * M / (betaTip * xiStar)) ^ (3 / 2 : ℝ)) + 1
  let c0 : ℝ := max (max 1 M) (max c_ut c_x)
  let jac_lo : ℝ := xiStar / (3 * betaTip * C_d)
  let jac_hi : ℝ := 2 * xiStar / (betaTip * cStar)
  have hCd_pos : 0 < C_d := lt_of_lt_of_le (half_pos cStar_pos) hCd
  have hjac_lo_pos : 0 < jac_lo := div_pos xiStar_pos (mul_pos (mul_pos (by norm_num) betaTip_pos) hCd_pos)
  have hjac_le : jac_lo ≤ jac_hi := by
    dsimp [jac_lo, jac_hi]
    have hc2 : cStar ≤ 2 * C_d := by linarith
    have h1 : 1 / (3 * C_d) ≤ 2 / cStar := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hCd_pos) cStar_pos]; linarith
    calc xiStar / (3 * betaTip * C_d) = (xiStar / betaTip) * (1 / (3 * C_d)) := by ring
      _ ≤ (xiStar / betaTip) * (2 / cStar) := mul_le_mul_of_nonneg_left h1 (div_pos xiStar_pos betaTip_pos).le
      _ = 2 * xiStar / (betaTip * cStar) := by ring
  refine ⟨c0, jac_lo, jac_hi, le_max_left _ _, hjac_lo_pos, hjac_le, fun {c t} hc htp hu hu_vac => ?_⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left 1 M).trans ((le_max_left _ _).trans hc))
  have hc_x : c_x ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc23_ge : 2 * M / (betaTip * xiStar) ≤ c ^ ((2 : ℝ) / 3) := by
    have h0 : 0 ≤ 2 * M / (betaTip * xiStar) := div_nonneg (mul_nonneg (by norm_num) hM) (mul_pos betaTip_pos xiStar_pos).le
    have hc_ge' : (2 * M / (betaTip * xiStar)) ^ (3 / 2 : ℝ) ≤ c := by
      have : c_x = (2 * M / (betaTip * xiStar)) ^ (3 / 2 : ℝ) + 1 := rfl
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hc_ge' (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    rw [← Real.rpow_mul h0] at hr
    simpa [show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num] using hr
  have hu_div : M / (betaTip * c ^ ((2 : ℝ) / 3)) ≤ xiStar / 2 := by
    have hc23_pos : 0 < c ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
    rw [div_le_div_iff₀ (mul_pos betaTip_pos hc23_pos) two_pos]
    have h1 := mul_le_mul_of_nonneg_right hc23_ge (mul_pos betaTip_pos xiStar_pos).le
    rw [div_mul_cancel₀ _ (mul_pos betaTip_pos xiStar_pos).ne'] at h1
    linarith
  have hx_eq : Real.sqrt (3 * t / c) = xiStar - uAiry c t / (betaTip * c ^ ((2 : ℝ) / 3)) := by
    unfold uAiry
    have hp : c ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
    field_simp [betaTip_pos.ne', hp]; ring
  have hdiff_le : |uAiry c t / (betaTip * c ^ ((2 : ℝ) / 3))| ≤ xiStar / 2 := by
    have hc23_pos : 0 < c ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
    rw [abs_div, abs_of_pos (mul_pos betaTip_pos hc23_pos)]
    exact (div_le_div_of_nonneg_right hu (mul_pos betaTip_pos hc23_pos).le).trans hu_div
  have hx_bds : xiStar / 2 ≤ Real.sqrt (3 * t / c) ∧ Real.sqrt (3 * t / c) ≤ 3 * xiStar / 2 := by
    have := abs_le.mp hdiff_le
    rw [hx_eq]; constructor <;> linarith
  have hc13_pos : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
  have hJ_bds : (xiStar / (3 * betaTip)) * c ^ ((1 : ℝ) / 3) ≤ jAiry c t ∧
      jAiry c t ≤ (xiStar / betaTip) * c ^ ((1 : ℝ) / 3) := by
    have hj : jAiry c t = 2 * Real.sqrt (3 * t / c) * c ^ ((1 : ℝ) / 3) / (3 * betaTip) := rfl
    rw [hj]
    have h3b : (0 : ℝ) ≤ 3 * betaTip := by have := betaTip_pos; positivity
    constructor
    · calc (xiStar / (3 * betaTip)) * c ^ ((1 : ℝ) / 3)
          = 2 * (xiStar / 2) * c ^ ((1 : ℝ) / 3) / (3 * betaTip) := by ring
        _ ≤ 2 * Real.sqrt (3 * t / c) * c ^ ((1 : ℝ) / 3) / (3 * betaTip) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_bds.1 (by norm_num)) hc13_pos.le) h3b
    · calc 2 * Real.sqrt (3 * t / c) * c ^ ((1 : ℝ) / 3) / (3 * betaTip)
          ≤ 2 * (3 * xiStar / 2) * c ^ ((1 : ℝ) / 3) / (3 * betaTip) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_bds.2 (by norm_num)) hc13_pos.le) h3b
        _ = (xiStar / betaTip) * c ^ ((1 : ℝ) / 3) := by ring
  have hD_bds := hder hc_pos hu_vac
  have hD_lo_pos : 0 < (cStar / 2) * c ^ ((1 : ℝ) / 3) := mul_pos (half_pos cStar_pos) hc13_pos
  have hD_pos : 0 < -deriv (virasoroDeltaChart c) (chartUT c t) := lt_of_lt_of_le hD_lo_pos hD_bds.1
  have hJ_pos : 0 ≤ jAiry c t := (jAiry_pos hc_pos htp).le
  have hxi1b : 0 ≤ (xiStar / betaTip) * c ^ ((1 : ℝ) / 3) :=
    mul_nonneg (div_nonneg xiStar_pos.le betaTip_pos.le) hc13_pos.le
  unfold jacRatio
  constructor
  · calc jac_lo = ((xiStar / (3 * betaTip)) * c ^ ((1 : ℝ) / 3)) / (C_d * c ^ ((1 : ℝ) / 3)) := by
          dsimp [jac_lo]; field_simp [hc13_pos.ne', hCd_pos.ne', betaTip_pos.ne']
      _ ≤ jAiry c t / (-deriv (virasoroDeltaChart c) (chartUT c t)) :=
          div_le_div₀ hJ_pos hJ_bds.1 hD_pos hD_bds.2
  · calc jAiry c t / (-deriv (virasoroDeltaChart c) (chartUT c t))
        ≤ ((xiStar / betaTip) * c ^ ((1 : ℝ) / 3)) / ((cStar / 2) * c ^ ((1 : ℝ) / 3)) :=
          div_le_div₀ hxi1b hJ_bds.2 hD_lo_pos hD_bds.1
      _ = jac_hi := by
          dsimp [jac_hi]; field_simp [hc13_pos.ne', cStar_pos.ne', betaTip_pos.ne']

lemma uAiry_window_t_bounds {M : ℝ} (hM : 0 ≤ M) :
    ∃ c0 : ℝ, max 1 M ≤ c0 ∧ ∀ {c t : ℝ}, c0 ≤ c → 0 < t → |uAiry c t| ≤ M →
      c * (xiStar / 2) ^ 2 / 3 ≤ t ∧ t ≤ c * (3 * xiStar / 2) ^ 2 / 3 := by
  let c0 : ℝ := max (max 1 M) (((2 * M / (betaTip * xiStar)) ^ (3 / 2 : ℝ)) + 1)
  refine ⟨c0, le_max_left _ _, fun {c t} hc htp hu => ?_⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left 1 M).trans ((le_max_left _ _).trans hc))
  have hc_x : ((2 * M / (betaTip * xiStar)) ^ (3 / 2 : ℝ)) + 1 ≤ c := (le_max_right _ _).trans hc
  have hc23_ge : 2 * M / (betaTip * xiStar) ≤ c ^ ((2 : ℝ) / 3) := by
    have h0 : 0 ≤ 2 * M / (betaTip * xiStar) := div_nonneg (mul_nonneg (by norm_num) hM) (mul_pos betaTip_pos xiStar_pos).le
    have hr := Real.rpow_le_rpow (by positivity) (by linarith : (2 * M / (betaTip * xiStar)) ^ (3 / 2 : ℝ) ≤ c)
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    rw [← Real.rpow_mul h0] at hr
    simpa [show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num] using hr
  have hc23_pos : 0 < c ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
  have hu_div : M / (betaTip * c ^ ((2 : ℝ) / 3)) ≤ xiStar / 2 := by
    rw [div_le_div_iff₀ (mul_pos betaTip_pos hc23_pos) two_pos]
    have h1 := mul_le_mul_of_nonneg_right hc23_ge (mul_pos betaTip_pos xiStar_pos).le
    rw [div_mul_cancel₀ _ (mul_pos betaTip_pos xiStar_pos).ne'] at h1
    linarith
  have hx_eq : Real.sqrt (3 * t / c) = xiStar - uAiry c t / (betaTip * c ^ ((2 : ℝ) / 3)) := by
    unfold uAiry
    field_simp [betaTip_pos.ne', hc23_pos.ne']; ring
  have hdiff_le : |uAiry c t / (betaTip * c ^ ((2 : ℝ) / 3))| ≤ xiStar / 2 := by
    rw [abs_div, abs_of_pos (mul_pos betaTip_pos hc23_pos)]
    exact (div_le_div_of_nonneg_right hu (mul_pos betaTip_pos hc23_pos).le).trans hu_div
  have hx_bds : xiStar / 2 ≤ Real.sqrt (3 * t / c) ∧ Real.sqrt (3 * t / c) ≤ 3 * xiStar / 2 := by
    have := abs_le.mp hdiff_le; rw [hx_eq]; constructor <;> linarith
  have hsq : Real.sqrt (3 * t / c) ^ 2 = 3 * t / c := Real.sq_sqrt (div_nonneg (by linarith) hc_pos.le)
  have hsq_lo : (xiStar / 2) ^ 2 ≤ 3 * t / c := by rw [← hsq]; exact sq_le_sq' (by linarith [xiStar_pos]) hx_bds.1
  have hsq_hi : 3 * t / c ≤ (3 * xiStar / 2) ^ 2 := by rw [← hsq]; exact sq_le_sq' (by linarith [xiStar_pos]) hx_bds.2
  constructor
  · rw [le_div_iff₀ hc_pos] at hsq_lo; linarith
  · rw [div_le_iff₀ hc_pos] at hsq_hi; linarith

end FormalResearch.ModularBootstrap.FixedWeight
