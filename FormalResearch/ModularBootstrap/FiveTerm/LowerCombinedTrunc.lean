module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedWindowExtra
public import FormalResearch.ModularBootstrap.FiveTerm.LowerRoscOrth
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasGeneralWeight

/-!
# General-Weight and Virasoro Taper Truncation and Band Reduction (`LowerCombinedTrunc`)

Completes the `R`-dependent side of `cts:combined-residual` (`cts:rosc-uncond` (4), `ctu:five`
lower half) at general fixed weight `(prob, Q)`, re-derives every Virasoro declaration in place,
and instantiates unconditionally at the canonical general-weight outer phase chart
`(gwPhi, gwUhat, GoutWA)`:

* `fixedWeight_taper_truncation_bound` / `virasoro_taper_truncation_bound`: truncating
  `[Δ_c(0), Δ_c(-c^{4/7})]` in `lowerBand` costs `O(c^{-4/3})`;
* `fixedWeight_rosc_band_untrunc` / `fixedWeight_rosc_band_untrunc_of_lemmaQ` /
  `virasoro_rosc_band_untrunc`: reduces `P_R(H) + g_vac / (2π M) + lowerBand` to `2 * Y_all`
  up to `O(c⁻¹ lowerEta(R) + c^{-4/3})`;
* `gwChartPhaseMatch`, `gw_taper_truncation_bound_of_c1`, `gw_taper_truncation_bound`,
  `gw_slit_phase_window_bound_of_c1`, `gw_slit_phase_window_bound`,
  `gw_slit_phase_weighted_bound`, `gw_rosc_band_untrunc`: unconditional, sign-free
  instantiations at `(gwPhi, gwUhat, GoutWA)`;
* `fixedWeight_lowerPhase_of_dual_pairing`: reduces `LowerPhaseStatementSharp` at general
  `(prob, Q)` to the single `R`-independent dual-pairing bound `|2 * Y_all| ≤ C c^{-4/3}`.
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
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty

noncomputable section

/-! ### 1. General-weight and Virasoro taper truncation `[Δ_c(0), Δ_c(-c^{4/7})]` -/

/-- **`cts:combined-residual` (general-weight taper truncation)**:
truncating `lowerBand prob Gout phi uhat c R g` from `Δ_c(0)` to `Δ_c(-c^{4/7})` costs
`O(c^{-4/3})` uniformly over `LowerRadiusRange c1 c R` for every `prob : FixedWeightProblem`,
`Q : LemmaQData prob`, chart data `cd : BoasChartData c0 γ0 c1 phi uhat`, and outer-phase data
`pd : BoasPhaseData Gout`. -/
theorem fixedWeight_taper_truncation_bound (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (cd : BoasChartData c0 γ0 c1 phi uhat)
    {Gout : ℂ → ℂ} (pd : BoasPhaseData Gout) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange c1 c R →
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
              lowerTaper phi uhat c R t *
                (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                (1 + 2 * lowerSc Gout c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨cc_ch, C_ch, hCch_nn, hCh⟩ := cd.hchart
  obtain ⟨c_M, K_M, hcM_max, hKM_pos, hMom⟩ :=
    fixedWeight_moments_any_radius prob Q cd.hc1_pos cd.hc1_bv cd.hchart
  have hc1_pos := cd.hc1_pos
  let C_head := 6 * (virasoroAThr + 1) ^ 12 * c1 ^ (-24 : ℝ)
  let C_tail := 6 * 2 ^ 12 * (c1 ^ 2) ^ (-11 : ℤ) * K_M
  let C_tot := C_head + C_tail
  have hC_tot_nn : 0 ≤ C_tot := by
    have := virasoroAThr_pos; positivity
  let cc : ℝ := max (max cc_ch c_M)
    (max (max ((4 / c1 ^ 2) ^ (21 / 2 : ℝ) + 1) (virasoroAThr ^ (7 / 4 : ℝ) + 1))
      (max ((max (4 * C_ch) (2 * betaTip * cd.M_ψ + 2) + 2) ^ 3 + 1)
        (max ((max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) ^ (3 / 2 : ℝ) + 1) 10000)))
  have hcc_Q : Q.cQ ≤ cc :=
    (le_max_left _ _).trans (hcM_max.trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨cc, C_tot, hcc_Q, hC_tot_nn, ?_⟩
  intro c T R g hc hwf hviol hT_hi hR
  have hc_ch : cc_ch ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_M : c_M ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_Q : Q.cQ ≤ c := hcc_Q.trans hc
  have hc_47 : (4 / c1 ^ 2) ^ (21 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_thr47 : virasoroAThr ^ (7 / 4 : ℝ) + 1 ≤ c :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_c13 : (max (4 * C_ch) (2 * betaTip * cd.M_ψ + 2) + 2) ^ 3 + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc_rmin : (max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hc_10000 : 10000 ≤ c :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc1 : 1 ≤ c := by linarith only [hc_10000]
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc47_pos : 0 < c ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have ha_shift : prob.totalShift ≤ c / 12 := by
    have := Q.hcQ_shift; linarith only [this, hc_Q]
  obtain ⟨hT_lo, hR_thr, hR_AC, hT_R, hmom_bd, hB1_nn, hB2_nn, hM_pos, _⟩ :=
    hMom hc_M hwf hviol hT_hi hR
  have hRmin_ge : max 16 (2 * (virasoroAThr + 1)) ≤ lowerRmin c1 c := by
    have hbase : (max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) ^ (3 / 2 : ℝ) ≤ c := by linarith only [hc_rmin]
    have hp := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp
    unfold lowerRmin
    calc max 16 (2 * (virasoroAThr + 1))
        = (max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) * c1 ^ 2 := by field_simp [hc1_pos.ne']
      _ ≤ c ^ (2 / 3 : ℝ) * c1 ^ 2 := by gcongr
      _ = c1 ^ 2 * c ^ (2 / 3 : ℝ) := by ring
  have hmin16 : 16 ≤ lowerRmin c1 c := (le_max_left _ _).trans hRmin_ge
  have hR_ge16 : 16 ≤ R := hmin16.trans hR.1
  have hR0 : 0 < R := by linarith only [hR_ge16]
  have hR_hi : R ≤ lowerRmax c1 c := hR.2
  have hc13_ge : max (4 * C_ch) (2 * betaTip * cd.M_ψ + 2) + 2 ≤ c ^ (1 / 3 : ℝ) := by
    have h1 : (max (4 * C_ch) (2 * betaTip * cd.M_ψ + 2) + 2) ^ (3 : ℕ) ≤ c := by
      linarith only [hc_c13]
    have hp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hCch_c13 : C_ch * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le]
    have h4 : 4 * C_ch ≤ c ^ (1 / 3 : ℝ) := le_trans (le_trans (le_max_left _ _) (by linarith)) hc13_ge
    rw [← div_eq_mul_inv, div_le_iff₀ hc13_pos]; linarith only [h4]
  have hc_strip : (2 * betaTip * cd.M_ψ + 2) ^ 3 + 1 ≤ c := by
    have hbm : 0 ≤ 2 * betaTip * cd.M_ψ + 2 := by
      have := betaTip_pos; have := cd.hMψ_nn; positivity
    have hp : (2 * betaTip * cd.M_ψ + 2) ^ 3 ≤
        (max (4 * C_ch) (2 * betaTip * cd.M_ψ + 2) + 2) ^ 3 :=
      pow_le_pow_left₀ hbm ((le_max_right _ _).trans (by linarith)) 3
    linarith only [hp, hc_c13]
  have hthr_le_47 : virasoroAThr ≤ c ^ (4 / 7 : ℝ) := by
    have hx0 : 0 ≤ virasoroAThr ^ (7 / 4 : ℝ) := Real.rpow_nonneg virasoroAThr_pos.le _
    have hp := Real.rpow_le_rpow hx0 (by linarith only [hc_thr47] : virasoroAThr ^ (7 / 4 : ℝ) ≤ c)
      (by norm_num : (0 : ℝ) ≤ 4 / 7)
    rwa [← Real.rpow_mul virasoroAThr_pos.le, show (7 / 4 : ℝ) * (4 / 7 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hp
  have h47_le_R4 : c ^ (4 / 7 : ℝ) ≤ R / 4 := by
    have h21 : 4 / c1 ^ 2 ≤ c ^ (2 / 21 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) (by linarith only [hc_47] : (4 / c1 ^ 2) ^ (21 / 2 : ℝ) ≤ c)
        (by norm_num : (0 : ℝ) ≤ 2 / 21)
      rwa [← Real.rpow_mul (by positivity), show (21 / 2 : ℝ) * (2 / 21 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hp
    have h1 : 4 * c ^ (4 / 7 : ℝ) ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      have hpow : c ^ (2 / 3 : ℝ) = c ^ (2 / 21 : ℝ) * c ^ (4 / 7 : ℝ) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      rw [hpow, ← mul_assoc]
      have h4 : 4 ≤ c1 ^ 2 * c ^ (2 / 21 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hc1_pos)] at h21; linarith only [h21]
      exact mul_le_mul_of_nonneg_right h4 hc47_pos.le
    have h2 : c1 ^ 2 * c ^ (2 / 3 : ℝ) ≤ R := hR.1
    linarith only [h1, h2]
  obtain ⟨_, _, hφ_bd_ch, _, _⟩ := hCh c hc_ch
  have hφR_negR_le : (phi c ((-R : ℝ) : ℂ)).re ≤ -(c ^ (4 / 7 : ℝ)) := by
    have h1 := hφ_bd_ch ((-R : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0]; exact hR_hi)
    have hre : ((phi c ((-R : ℝ) : ℂ)).re - (-R)) ≤ 1 / 4 := by
      have h2 := (Complex.abs_re_le_norm _).trans h1.1
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      exact (le_abs_self _).trans (h2.trans hCch_c13)
    linarith only [hre, h47_le_R4, hR_ge16]
  have hφR_A2 : |(phi c ((-R : ℝ) : ℂ)).re| ≤ virasoroAC c ^ 2 := by
    have h1 := hφ_bd_ch ((-R : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0]; exact hR_hi)
    have hre : |(phi c ((-R : ℝ) : ℂ)).re - (-R)| ≤ 1 / 4 := by
      have h2 := (Complex.abs_re_le_norm _).trans h1.1
      simpa using h2.trans hCch_c13
    have hR_le_A2 : R ≤ virasoroAC c ^ 2 - 1 := by
      have hsq : (10 * c1) ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ (by positivity) cd.hc1_bv 2
      have hr : 16 ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) := hmin16
      rw [virasoroAC_sq c hc0.le]
      have hrm : R ≤ 4 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := hR_hi
      nlinarith only [hrm, hsq, hr, hc23_pos]
    rw [abs_le]
    exact ⟨by linarith only [(abs_le.mp hre).1, hR_le_A2],
      by linarith only [(abs_le.mp hre).2, hR_ge16, show (0 : ℝ) ≤ virasoroAC c ^ 2 by positivity]⟩
  have h47_A2 : |-(c ^ (4 / 7 : ℝ))| ≤ virasoroAC c ^ 2 := by
    rw [abs_neg, abs_of_pos hc47_pos]
    linarith only [h47_le_R4, hR_AC, hR_ge16]
  have hthr_A2 : |-virasoroAThr| ≤ virasoroAC c ^ 2 := by
    rw [abs_neg, abs_of_pos virasoroAThr_pos]
    linarith only [hthr_le_47, h47_le_R4, hR_AC, hR_ge16]
  have hsA := virasoroDeltaChart_strictAnti hc0
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; positivity)
  have hΔ_0_thr : virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (-virasoroAThr) :=
    hsA.antitoneOn (abs_le.mp hthr_A2) ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ (by linarith only [virasoroAThr_pos])
  have hΔ_thr_47 : virasoroDeltaChart c (-virasoroAThr) ≤ virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))) :=
    hsA.antitoneOn (abs_le.mp h47_A2) (abs_le.mp hthr_A2) (by linarith only [hthr_le_47])
  have hΔ_47_φR : virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))) ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re :=
    hsA.antitoneOn (abs_le.mp hφR_A2) (abs_le.mp h47_A2) hφR_negR_le
  have hΔ_0_47 : virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))) :=
    hΔ_0_thr.trans hΔ_thr_47
  have hA2_band : ∀ ut ∈ Icc (-(c ^ (4 / 7 : ℝ))) 0, |ut| ≤ virasoroAC c ^ 2 := fun ut hut =>
    abs_le.mpr ⟨(abs_le.mp h47_A2).1.trans hut.1, hut.2.trans (sq_nonneg _)⟩
  have himg_0_47 : virasoroDeltaChart c '' uIcc (-(c ^ (4 / 7 : ℝ))) 0 =
      Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) := by
    refine Subset.antisymm ?_ ?_
    · rintro t ⟨ut, hut, rfl⟩
      rw [uIcc_of_le (by linarith only [hc47_pos])] at hut
      exact ⟨hsA.antitoneOn (abs_le.mp (hA2_band ut hut)) ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ hut.2,
        hsA.antitoneOn (abs_le.mp h47_A2) (abs_le.mp (hA2_band ut hut)) hut.1⟩
    · intro t ht
      have hcont_Δ : ContinuousOn (virasoroDeltaChart c) (Icc (-(c ^ (4 / 7 : ℝ))) 0) := fun ut hut =>
        (virasoroDeltaChart_hasDerivAt hc0 (hA2_band ut hut)).continuousAt.continuousWithinAt
      obtain ⟨ut, hut, hut_eq⟩ := intermediate_value_Icc' (by linarith only [hc47_pos]) hcont_Δ ht
      exact ⟨ut, by rwa [uIcc_of_le (by linarith only [hc47_pos])], hut_eq⟩
  let dm : ℝ → ℝ := fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  let tap : ℝ → ℝ := fun t => lowerTaper phi uhat c R t
  let osc : ℝ → ℝ := fun t => 1 + 2 * lowerSc Gout c (√(3 * t / c))
  have h_uhat_cont : ContinuousOn (uhat c) (Icc (-(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) :=
    uhat_continuousOn_band_gen cd hc_10000 hmin16
  have h_uCh_47 : ContinuousOn (fun t => virasoroUChart c (t / c))
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) := by
    have h1 := uChart_continuousOn_deltaImg hc0 (by linarith only [hc47_pos]) hA2_band
    rwa [himg_0_47] at h1
  have h_band_47 : Icc (-(c ^ (4 / 7 : ℝ))) 0 ⊆ Icc (-(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2) := by
    intro ut hut
    have h47_5 : c ^ (4 / 7 : ℝ) ≤ 5 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      have : R ≤ 4 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := hR_hi
      linarith only [h47_le_R4, this, mul_nonneg (sq_nonneg c1) hc23_pos.le]
    exact ⟨by linarith only [hut.1, h47_5], hut.2.trans (by norm_num)⟩
  have h_uc_maps_47 : MapsTo (fun t => virasoroUChart c (t / c))
      (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))))
      (Icc (-(c ^ (4 / 7 : ℝ))) 0) := by
    intro t ht
    rw [← himg_0_47] at ht
    rcases ht with ⟨ut, hut, rfl⟩
    rw [uIcc_of_le (by linarith only [hc47_pos])] at hut
    dsimp only
    rwa [virasoroUChart_deltaChart hc0 (hA2_band ut hut)]
  have htap_cont : ContinuousOn tap (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) := by
    have heq_t : EqOn tap (fun t => lowerWR R (-uhat c (virasoroUChart c (t / c))))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) := fun t ht => by
      dsimp [tap]; unfold lowerTaper
      simp only [ht.1, ht.2.trans hΔ_47_φR, and_self, ↓reduceIte]
    refine ContinuousOn.congr ?_ heq_t
    have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
    exact hWR_c.continuousOn.comp (ContinuousOn.neg (h_uhat_cont.comp h_uCh_47 (h_uc_maps_47.mono_right h_band_47)))
      (mapsTo_univ _ _)
  have hosc_bd : ∀ t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
      |osc t| ≤ 3 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · have hΔ0_eq : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
        rw [virasoroDeltaChart_zero]; unfold xiBar; ring
      have hx0 : √(3 * virasoroDeltaChart c 0 / c) = xiStar := by
        rw [hΔ0_eq, show 3 * (c * xiStar ^ 2 / 3) / c = xiStar ^ 2 by field_simp [hc0.ne'],
          Real.sqrt_sq xiStar_pos.le]
      have hy0 : lowerY xiStar = 0 := by unfold lowerY; rw [cosh_pi_xiStar_eq]; simp
      dsimp [osc]; unfold lowerSc lowerWeps
      have hsin := Real.abs_sin_le_one (lowerThetaEps Gout (c ^ (-2 : ℝ)) 0 - 2 * π * c * cumulN xiStar)
      have hmt : ‖lowerMt (c ^ (-2 : ℝ)) (Complex.I * (0 : ℂ))‖ ^ 2 = 1 := by
        unfold lowerMt
        have h1e : (1 + ((c ^ (-2 : ℝ) : ℝ) : ℂ)) ≠ 0 := by
          have : (0 : ℝ) < 1 + c ^ (-2 : ℝ) := by positivity
          exact_mod_cast this.ne'
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, mul_one]
        rw [div_self h1e, norm_one, one_pow]
      rw [hx0, hy0]; simp only [Complex.ofReal_zero]
      rw [hmt, one_mul]
      exact (abs_add_le _ _).trans (by rw [abs_one, abs_mul, abs_two]; linarith only [hsin])
    · have hx_gt : xiStar < √(3 * t / c) := by
        have hΔ0_eq : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
          rw [virasoroDeltaChart_zero]; unfold xiBar; ring
        have h3eq : 3 * virasoroDeltaChart c 0 / c = xiStar ^ 2 := by
          rw [hΔ0_eq]; field_simp [hc0.ne']
        rw [← Real.sqrt_sq xiStar_pos.le, ← h3eq]
        exact Real.sqrt_lt_sqrt (div_nonneg (by linarith only [hΔ0_pos]) hc0.le)
          (div_lt_div_of_pos_right (by linarith only [ht_gt]) hc0)
      have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) hx_gt
      have hsin := Real.abs_sin_le_one (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
        2 * π * c * cumulN (√(3 * t / c)))
      dsimp [osc]; unfold lowerSc
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_mul, abs_two, abs_of_nonneg hW.1]
      have hmul : lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
          |Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
            2 * π * c * cumulN (√(3 * t / c)))| ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul hW.2 hsin (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith only [hmul]
  have h_integrable_0_47 :
      IntervalIntegrable (fun t => tap t * dm t * osc t) volume
        (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΔ_0_47]
    have h_dm_int : IntegrableOn (fun t => |dm t|) (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) := by
      have h1 : IntegrableOn (fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) (Ioi 0) :=
        hwf.1.int_cardy.div_const _
      refine (h1.mono_set (Ioc_subset_Ioc_left hΔ0_pos.le |>.trans Ioc_subset_Ioi_self)).congr_fun (fun t ht => ?_) measurableSet_Ioc
      have hV_nn := prob.cardyV_nonneg ha_shift (hΔ0_pos.le.trans ht.1.le)
      dsimp [dm]; rw [abs_div, abs_mul, abs_of_nonneg hV_nn, abs_of_pos hM_pos]
    have h_meas_tap : AEStronglyMeasurable tap (volume.restrict (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))))) :=
      (htap_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_meas_dm : AEStronglyMeasurable dm (volume.restrict (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))))) :=
      (((hwf.1.cont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
        fun t (ht : t ∈ Ioc _ _) => hΔ0_pos.le.trans ht.1.le).aestronglyMeasurable measurableSet_Ioc
    have h_meas_osc : AEStronglyMeasurable osc (volume.restrict (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))))) := by
      have hsc := continuousOn_lowerSc_Ioi_delta0_gen pd hc_10000
      have hosc_c : ContinuousOn osc (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) :=
        continuousOn_const.add (continuousOn_const.mul (hsc.mono fun _ ht => ht.1))
      exact hosc_c.aestronglyMeasurable measurableSet_Ioc
    refine (h_dm_int.const_mul 3).mono' ((h_meas_tap.mul h_meas_dm).mul h_meas_osc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_icc : t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) := Ioc_subset_Icc_self ht
    have ht_ut := h_uc_maps_47 ht_icc
    have ht_ut_lo : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ virasoroUChart c (t / c) := (h_band_47 ht_ut).1
    have hsub := uhat_sub_id_le_half_gen cd hc_10000 hmin16 hc_strip ht_ut_lo (ht_ut.2.trans (by norm_num))
    have huhat_le : |uhat c (virasoroUChart c (t / c))| ≤ R := by
      have htri : |uhat c (virasoroUChart c (t / c))| ≤
          |virasoroUChart c (t / c)| + |uhat c (virasoroUChart c (t / c)) - virasoroUChart c (t / c)| := by
        calc _ = |virasoroUChart c (t / c) + (uhat c (virasoroUChart c (t / c)) - virasoroUChart c (t / c))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hut_abs : |virasoroUChart c (t / c)| ≤ c ^ (4 / 7 : ℝ) := abs_le.mpr ⟨ht_ut.1, ht_ut.2.trans hc47_pos.le⟩
      linarith only [htri, hut_abs, hsub, h47_le_R4, hR_ge16]
    have htap_eq : tap t = lowerWR R (-uhat c (virasoroUChart c (t / c))) := by
      dsimp [tap]; unfold lowerTaper; simp only [ht_icc.1, ht_icc.2.trans hΔ_47_φR, and_self, ↓reduceIte]
    have hwb := lowerWR_bd_of_abs_le hR0 (by rw [abs_neg]; exact huhat_le)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, htap_eq, abs_of_nonneg hwb.1]
    calc lowerWR R (-uhat c (virasoroUChart c (t / c))) * |dm t| * |osc t|
        ≤ 1 * |dm t| * 3 := by gcongr; exact hwb.2.1; exact hosc_bd t ht_icc
      _ = 3 * |dm t| := by ring
  have hthr_mem : virasoroDeltaChart c (-virasoroAThr) ∈
      uIcc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) := by
    rw [uIcc_of_le hΔ_0_47]; exact ⟨hΔ_0_thr, hΔ_thr_47⟩
  have h_sp := intervalIntegral.integral_add_adjacent_intervals
    (h_integrable_0_47.mono_set (uIcc_subset_uIcc_left hthr_mem))
    (h_integrable_0_47.mono_set (uIcc_subset_uIcc_right hthr_mem))
  have hrmin_pos : 0 < lowerRmin c1 c := by unfold lowerRmin; positivity
  have hR12_le : R ^ (-12 : ℝ) ≤ c1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hrmin_pos hR.1 (by norm_num : (-12 : ℝ) ≤ 0)
    have h2 : (lowerRmin c1 c) ^ (-12 : ℝ) = c1 ^ (-24 : ℝ) * c ^ (-8 : ℝ) := by
      unfold lowerRmin
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast c1 2, ← Real.rpow_mul hc1_pos.le, ← Real.rpow_mul hc0.le]
      norm_num
    calc R ^ (-12 : ℝ) ≤ c1 ^ (-24 : ℝ) * c ^ (-8 : ℝ) := h1.trans_eq h2
      _ ≤ c1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) (by positivity)
  have h_head_bd :
      |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), tap t * dm t * osc t| ≤
        C_head * c ^ (-(4 / 3 : ℝ)) := by
    have hi_abs := (h_integrable_0_47.mono_set (uIcc_subset_uIcc_left hthr_mem)).abs
    have h_dm_int0 : IntegrableOn (fun t => |dm t|)
        (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-virasoroAThr))) := by
      have h1 : IntegrableOn (fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) (Ioi 0) :=
        hwf.1.int_cardy.div_const _
      refine (h1.mono_set (Ioc_subset_Ioc_left hΔ0_pos.le |>.trans Ioc_subset_Ioi_self)).congr_fun (fun t ht => ?_) measurableSet_Ioc
      have hV_nn := prob.cardyV_nonneg ha_shift (hΔ0_pos.le.trans ht.1.le)
      dsimp [dm]; rw [abs_div, abs_mul, abs_of_nonneg hV_nn, abs_of_pos hM_pos]
    have h_dm_le1 : ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), |dm t| ≤ 1 := by
      rw [intervalIntegral.integral_of_le hΔ_0_thr]
      have h1 : ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-virasoroAThr)), |dm t| ≤
          ∫ t in Ioi (0 : ℝ), |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g := by
        have h_eq_on : Set.EqOn (fun t => |dm t|)
            (fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g)
            (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-virasoroAThr))) := fun t ht => by
          have hV_nn := prob.cardyV_nonneg ha_shift (hΔ0_pos.le.trans ht.1.le)
          dsimp [dm]; rw [abs_div, abs_mul, abs_of_nonneg hV_nn, abs_of_pos hM_pos]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq_on]
        refine MeasureTheory.setIntegral_mono_set (hwf.1.int_cardy.div_const _) ?_
          (Ioc_subset_Ioc_left hΔ0_pos.le |>.trans Ioc_subset_Ioi_self).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact div_nonneg (mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_shift (mem_Ioi.mp ht).le)) hM_pos.le
      have h2 : ∫ t in Ioi (0 : ℝ), |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g = 1 := by
        rw [MeasureTheory.integral_div]
        change prob.cardyNorm (c / 12) g / prob.cardyNorm (c / 12) g = 1
        exact div_self hM_pos.ne'
      linarith only [h1, h2]
    have hi_rhs : IntervalIntegrable (fun t => (C_head * c ^ (-(4 / 3 : ℝ))) * |dm t|) volume
        (virasoroDeltaChart c 0) (virasoroDeltaChart c (-virasoroAThr)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΔ_0_thr]
      exact h_dm_int0.const_mul _
    have h_tap_head : ∀ t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-virasoroAThr)),
        |tap t| ≤ (C_head / 3) * c ^ (-(4 / 3 : ℝ)) := fun t ht => by
      have ht_icc : t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) :=
        ⟨ht.1, ht.2.trans hΔ_thr_47⟩
      have hut_mem : virasoroUChart c (t / c) ∈ Icc (-virasoroAThr) 0 := by
        have h1 : t ∈ virasoroDeltaChart c '' uIcc (-(c ^ (4 / 7 : ℝ))) 0 := himg_0_47.symm ▸ ht_icc
        rcases h1 with ⟨ut, hut, rfl⟩
        rw [uIcc_of_le (by linarith only [hc47_pos])] at hut
        rw [virasoroUChart_deltaChart hc0 (hA2_band ut hut)]
        have hle_ut : -virasoroAThr ≤ ut := by
          by_contra hlt; push Not at hlt
          have := hsA (abs_le.mp (hA2_band ut hut)) (abs_le.mp hthr_A2) hlt
          linarith only [ht.2, this]
        exact ⟨hle_ut, hut.2⟩
      have hut_lo : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ virasoroUChart c (t / c) :=
        (h_band_47 ⟨(by linarith only [hthr_le_47] : -(c ^ (4 / 7 : ℝ)) ≤ -virasoroAThr).trans hut_mem.1,
          hut_mem.2⟩).1
      have hsub := uhat_sub_id_le_half_gen cd hc_10000 hmin16 hc_strip hut_lo (hut_mem.2.trans (by norm_num))
      have huhat_le : |uhat c (virasoroUChart c (t / c))| ≤ virasoroAThr + 1 := by
        have hut_abs : |virasoroUChart c (t / c)| ≤ virasoroAThr :=
          abs_le.mpr ⟨hut_mem.1, hut_mem.2.trans virasoroAThr_pos.le⟩
        calc |uhat c (virasoroUChart c (t / c))|
            = |virasoroUChart c (t / c) + (uhat c (virasoroUChart c (t / c)) - virasoroUChart c (t / c))| := by ring_nf
          _ ≤ |virasoroUChart c (t / c)| + |uhat c (virasoroUChart c (t / c)) - virasoroUChart c (t / c)| := abs_add_le _ _
          _ ≤ virasoroAThr + 1 / 2 := add_le_add hut_abs hsub
          _ ≤ virasoroAThr + 1 := by norm_num
      have htap_eq : tap t = lowerWR R (-uhat c (virasoroUChart c (t / c))) := by
        dsimp [tap]; unfold lowerTaper; simp only [ht_icc.1, ht_icc.2.trans hΔ_47_φR, and_self, ↓reduceIte]
      have hR_AThr : virasoroAThr + 1 ≤ R := by linarith only [hthr_le_47, h47_le_R4, hR_ge16]
      have hwb := lowerWR_bd_of_abs_le hR0 (by rw [abs_neg]; exact huhat_le.trans (by linarith only [hR_AThr]))
      rw [htap_eq, abs_of_nonneg hwb.1]
      have hpow12 : (-uhat c (virasoroUChart c (t / c)) / R) ^ 12 ≤ (virasoroAThr + 1) ^ 12 * R ^ (-12 : ℝ) := by
        have h1 : |-uhat c (virasoroUChart c (t / c)) / R| ≤ (virasoroAThr + 1) / R := by
          rw [abs_div, abs_neg, abs_of_pos hR0]; exact div_le_div_of_nonneg_right huhat_le hR0.le
        rw [← (by decide : Even 12).pow_abs]
        calc |-uhat c (virasoroUChart c (t / c)) / R| ^ 12
            ≤ ((virasoroAThr + 1) / R) ^ 12 := pow_le_pow_left₀ (abs_nonneg _) h1 12
          _ = (virasoroAThr + 1) ^ 12 * R ^ (-12 : ℝ) := by
              rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast R 12, ← Real.rpow_neg hR0.le]; norm_num
      calc lowerWR R (-uhat c (virasoroUChart c (t / c)))
          ≤ 2 * (-uhat c (virasoroUChart c (t / c)) / R) ^ 12 := hwb.2.2
        _ ≤ 2 * ((virasoroAThr + 1) ^ 12 * R ^ (-12 : ℝ)) := by gcongr
        _ ≤ 2 * ((virasoroAThr + 1) ^ 12 * (c1 ^ (-24 : ℝ) * c ^ (-(4 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR12_le (by positivity)) zero_le_two
        _ = (C_head / 3) * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_head]; ring
    have hC_head_nn : 0 ≤ C_head * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_head]; positivity
    calc |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), tap t * dm t * osc t|
        ≤ ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), |tap t * dm t * osc t| :=
          intervalIntegral.abs_integral_le_integral_abs hΔ_0_thr
      _ ≤ ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), (C_head * c ^ (-(4 / 3 : ℝ))) * |dm t| := by
          refine intervalIntegral.integral_mono_on hΔ_0_thr hi_abs hi_rhs fun t ht => ?_
          rw [abs_mul, abs_mul]
          calc |tap t| * |dm t| * |osc t|
              ≤ ((C_head / 3) * c ^ (-(4 / 3 : ℝ))) * |dm t| * 3 := by
                gcongr; exact h_tap_head t ht; exact hosc_bd t ⟨ht.1, ht.2.trans hΔ_thr_47⟩
            _ = (C_head * c ^ (-(4 / 3 : ℝ))) * |dm t| := by ring
      _ = (C_head * c ^ (-(4 / 3 : ℝ))) * ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), |dm t| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (C_head * c ^ (-(4 / 3 : ℝ))) * 1 := mul_le_mul_of_nonneg_left h_dm_le1 hC_head_nn
      _ = C_head * c ^ (-(4 / 3 : ℝ)) := mul_one _
  have h_tail_bd :
      |∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
          tap t * dm t * osc t| ≤ C_tail * c ^ (-(4 / 3 : ℝ)) := by
    have hi_abs := (h_integrable_0_47.mono_set (uIcc_subset_uIcc_right hthr_mem)).abs
    have hT_le_thr : T ≤ virasoroDeltaChart c (-virasoroAThr) := hT_hi
    have h_47_le_R : virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))) ≤ virasoroDeltaChart c (-R) := by
      have hRm : -R ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
        ⟨by linarith only [hR_AC], by linarith only [hR0, sq_nonneg (virasoroAC c)]⟩
      exact hsA.antitoneOn hRm (abs_le.mp h47_A2) (by linarith only [h47_le_R4, hR_ge16])
    have h_dm_TR_int : IntervalIntegrable (fun t => (-virasoroUT c t) / R * dm t) volume
        (virasoroDeltaChart c (-virasoroAThr)) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΔ_thr_47]
      have h_uc_m : ContinuousOn (fun t => (-virasoroUT c t) / R * dm t)
          (Icc (virasoroDeltaChart c (-virasoroAThr)) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) := by
        have huc := h_uCh_47.mono (Icc_subset_Icc_left hΔ_0_thr)
        have hdm_c : ContinuousOn dm (Icc (virasoroDeltaChart c (-virasoroAThr)) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))))) :=
          ((hwf.1.cont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
            fun t ht => hΔ0_pos.le.trans (hΔ_0_thr.trans ht.1)
        exact ((huc.neg.div_const R).mul hdm_c)
      exact h_uc_m.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h_b1_sub : ∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
        (-virasoroUT c t) / R * dm t ≤ bandB1W prob c R T g := by
      rw [intervalIntegral.integral_of_le hΔ_thr_47]
      have h_eq_b1 : bandB1W prob c R T g = ∫ t in Ioc T (virasoroDeltaChart c (-R)), (-virasoroUT c t) / R * dm t := by
        rw [← intervalIntegral.integral_of_le hT_R]
        unfold bandB1W
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext t; dsimp [dm]; ring
      rw [h_eq_b1]
      have h_int_TR : IntegrableOn (fun t => (-virasoroUT c t) / R * dm t) (Ioc T (virasoroDeltaChart c (-R))) := by
        have huc_TR : ContinuousOn (fun t => (-virasoroUT c t) / R * dm t) (Icc T (virasoroDeltaChart c (-R))) := by
          have hRm : -R ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
            ⟨by linarith only [hR_AC], by linarith only [hR0, sq_nonneg (virasoroAC c)]⟩
          have huc : ContinuousOn (fun t => virasoroUT c t) (Icc T (virasoroDeltaChart c (-R))) := fun t ht => by
            have hu := (virasoroUT_between hc0 hRm.1 (sq_nonneg _) (by linarith only [hR0])
              (hT_lo.trans ht.1) ht.2).1
            have hu' : virasoroUT c t ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
              ⟨hRm.1.trans hu.1, hu.2.trans (sq_nonneg _)⟩
            have hdiv := virasoroDeltaChart_div_mem hc0 (abs_le.mpr hu')
            have h1_d : |virasoroDeltaChart c (virasoroUT c t) / c - xiBar| ≤ virasoroChartR0 :=
              abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
            have hut_eq := (virasoroUT_between hc0 hRm.1 (sq_nonneg _) (by linarith only [hR0])
              (hT_lo.trans ht.1) ht.2).2
            have hξ_open : ((t / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
              rw [← hut_eq, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact h1_d.trans_lt
                (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
            unfold virasoroUT virasoroUChart
            have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
              (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
            exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt
          have hdm_c : ContinuousOn dm (Icc T (virasoroDeltaChart c (-R))) :=
            ((hwf.1.cont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
              fun t ht => hΔ0_pos.le.trans (hT_lo.trans ht.1)
          exact ((huc.neg.div_const R).mul hdm_c)
        exact huc_TR.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine MeasureTheory.setIntegral_mono_set h_int_TR ?_
        (Ioc_subset_Ioc hT_le_thr h_47_le_R).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hRm : -R ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
        ⟨by linarith only [hR_AC], by linarith only [hR0, sq_nonneg (virasoroAC c)]⟩
      have hu := (virasoroUT_between hc0 hRm.1 (sq_nonneg _) (by linarith only [hR0])
        (hT_lo.trans ht.1.le) ht.2).1
      have hdm_nn : 0 ≤ dm t := div_nonneg (mul_nonneg (hwf.2.2.2 t ht.1.le)
        (prob.cardyV_nonneg ha_shift (hΔ0_pos.le.trans (hT_lo.trans ht.1.le)))) hM_pos.le
      exact mul_nonneg (div_nonneg (by linarith only [hu.2]) hR0.le) hdm_nn
    let M_tap : ℝ := 6 * 2 ^ 12 * (c ^ (4 / 7 : ℝ) / R) ^ 11
    have hM_tap_nn : 0 ≤ M_tap := by positivity
    have h_pt_tail : ∀ t ∈ Icc (virasoroDeltaChart c (-virasoroAThr)) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
        |tap t * dm t * osc t| ≤ M_tap * ((-virasoroUT c t) / R * dm t) := fun t ht => by
      have ht_icc : t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) :=
        ⟨hΔ_0_thr.trans ht.1, ht.2⟩
      have hut_mem : virasoroUChart c (t / c) ∈ Icc (-(c ^ (4 / 7 : ℝ))) (-virasoroAThr) := by
        have h1 : t ∈ virasoroDeltaChart c '' uIcc (-(c ^ (4 / 7 : ℝ))) 0 := himg_0_47.symm ▸ ht_icc
        rcases h1 with ⟨ut, hut, rfl⟩
        rw [uIcc_of_le (by linarith only [hc47_pos])] at hut
        rw [virasoroUChart_deltaChart hc0 (hA2_band ut hut)]
        have hle_ut : ut ≤ -virasoroAThr := by
          by_contra hlt; push Not at hlt
          have := hsA (abs_le.mp hthr_A2) (abs_le.mp (hA2_band ut hut)) hlt
          linarith only [ht.1, this]
        exact ⟨hut.1, hle_ut⟩
      have hut_lo : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ virasoroUChart c (t / c) :=
        (h_band_47 ⟨hut_mem.1, hut_mem.2.trans (by linarith only [virasoroAThr_pos])⟩).1
      have hsub := uhat_sub_id_le_half_gen cd hc_10000 hmin16 hc_strip hut_lo
        (hut_mem.2.trans (by linarith only [virasoroAThr_pos]))
      have huhat_le_2ut : |uhat c (virasoroUChart c (t / c))| ≤ 2 * (-virasoroUChart c (t / c)) := by
        have htri : |uhat c (virasoroUChart c (t / c))| ≤
            |virasoroUChart c (t / c)| + |uhat c (virasoroUChart c (t / c)) - virasoroUChart c (t / c)| := by
          calc _ = |virasoroUChart c (t / c) + (uhat c (virasoroUChart c (t / c)) - virasoroUChart c (t / c))| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have hgt3 : 3 < virasoroAThr := virasoroAThr_gt_two
        have hut_neg : virasoroUChart c (t / c) < 0 := by linarith only [hut_mem.2, hgt3]
        rw [abs_of_neg hut_neg] at htri
        linarith only [htri, hsub, hut_mem.2, hgt3]
      have huhat_le_47 : |uhat c (virasoroUChart c (t / c))| ≤ 2 * c ^ (4 / 7 : ℝ) := by
        have hneg_le : -virasoroUChart c (t / c) ≤ c ^ (4 / 7 : ℝ) := by linarith only [hut_mem.1]
        linarith only [huhat_le_2ut, hneg_le]
      have huhat_le_R : |uhat c (virasoroUChart c (t / c))| ≤ R := by
        linarith only [huhat_le_47, h47_le_R4, hR_ge16]
      have htap_eq : tap t = lowerWR R (-uhat c (virasoroUChart c (t / c))) := by
        dsimp [tap]; unfold lowerTaper; simp only [ht_icc.1, ht_icc.2.trans hΔ_47_φR, and_self, ↓reduceIte]
      have hwb := lowerWR_bd_of_abs_le hR0 (by rw [abs_neg]; exact huhat_le_R)
      have hpow12 : (-uhat c (virasoroUChart c (t / c)) / R) ^ 12 ≤
          2 ^ 12 * (c ^ (4 / 7 : ℝ) / R) ^ 11 * (-virasoroUT c t / R) := by
        have h1 : |-uhat c (virasoroUChart c (t / c)) / R| ^ 11 ≤ (2 * c ^ (4 / 7 : ℝ) / R) ^ 11 := by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 11
          rw [abs_div, abs_neg, abs_of_pos hR0]
          exact div_le_div_of_nonneg_right huhat_le_47 hR0.le
        have h2 : |-uhat c (virasoroUChart c (t / c)) / R| ≤ 2 * (-virasoroUT c t / R) := by
          rw [abs_div, abs_neg, abs_of_pos hR0]
          change |uhat c (virasoroUChart c (t / c))| / R ≤ 2 * (-virasoroUChart c (t / c) / R)
          rw [show 2 * (-virasoroUChart c (t / c) / R) = (2 * (-virasoroUChart c (t / c))) / R by ring]
          exact div_le_div_of_nonneg_right huhat_le_2ut hR0.le
        have hpow_abs : (-uhat c (virasoroUChart c (t / c)) / R) ^ 12 =
            |-uhat c (virasoroUChart c (t / c)) / R| ^ 11 *
              |-uhat c (virasoroUChart c (t / c)) / R| := by
          rw [← (by decide : Even 12).pow_abs, pow_succ]
        rw [hpow_abs]
        calc _ ≤ (2 * c ^ (4 / 7 : ℝ) / R) ^ 11 * (2 * (-virasoroUT c t / R)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 2 ^ 12 * (c ^ (4 / 7 : ℝ) / R) ^ 11 * (-virasoroUT c t / R) := by ring
      have hdm_nn : 0 ≤ dm t := div_nonneg (mul_nonneg (hwf.2.2.2 t (hT_hi.trans ht.1))
        (prob.cardyV_nonneg ha_shift (hΔ0_pos.le.trans ht_icc.1))) hM_pos.le
      rw [abs_mul, abs_mul, htap_eq, abs_of_nonneg hwb.1, abs_of_nonneg hdm_nn]
      calc lowerWR R (-uhat c (virasoroUChart c (t / c))) * dm t * |osc t|
          ≤ (2 * (-uhat c (virasoroUChart c (t / c)) / R) ^ 12) * dm t * 3 := by
            gcongr; exact hwb.2.2; exact hosc_bd t ht_icc
        _ ≤ (2 * (2 ^ 12 * (c ^ (4 / 7 : ℝ) / R) ^ 11 * (-virasoroUT c t / R))) * dm t * 3 := by
            gcongr
        _ = M_tap * ((-virasoroUT c t) / R * dm t) := by dsimp [M_tap]; ring
    have hM_tap_bd : M_tap * bandB1W prob c R T g ≤ C_tail * c ^ (-(4 / 3 : ℝ)) := by
      have hR11 : R ^ (-11 : ℤ) ≤ (c1 ^ 2) ^ (-11 : ℤ) * c ^ (-(22 / 3 : ℝ)) := by
        have hlo : c1 ^ 2 * c ^ (2 / 3 : ℝ) ≤ R := hR.1
        have hz11 : R ^ (-11 : ℤ) ≤ (c1 ^ 2 * c ^ (2 / 3 : ℝ)) ^ (-11 : ℤ) := by
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (pow_pos hrmin_pos 11) (pow_le_pow_left₀ hrmin_pos.le hlo 11)
        rw [mul_zpow] at hz11
        have hpc : (c ^ (2 / 3 : ℝ)) ^ (-11 : ℤ) = c ^ (-(22 / 3 : ℝ)) := by
          rw [← Real.rpow_intCast (c ^ (2 / 3 : ℝ)) (-11), ← Real.rpow_mul hc0.le]; congr 1; norm_num
        rwa [hpc] at hz11
      have hpow_c : (c ^ (4 / 7 : ℝ)) ^ 11 * c ^ (-(22 / 3 : ℝ)) = c ^ (-(22 / 21 : ℝ)) := by
        rw [← Real.rpow_natCast (c ^ (4 / 7 : ℝ)) 11, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]
        congr 1; norm_num
      have hM_le : M_tap ≤ 6 * 2 ^ 12 * (c1 ^ 2) ^ (-11 : ℤ) * c ^ (-(22 / 21 : ℝ)) := by
        have h_eq : M_tap = 6 * 2 ^ 12 * ((c ^ (4 / 7 : ℝ)) ^ 11 * R ^ (-11 : ℤ)) := by
          dsimp [M_tap]; rw [div_pow, div_eq_mul_inv, ← zpow_natCast R 11, ← zpow_neg]; ring
        rw [h_eq]
        calc 6 * 2 ^ 12 * ((c ^ (4 / 7 : ℝ)) ^ 11 * R ^ (-11 : ℤ))
            ≤ 6 * 2 ^ 12 * ((c ^ (4 / 7 : ℝ)) ^ 11 * ((c1 ^ 2) ^ (-11 : ℤ) * c ^ (-(22 / 3 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR11 (by positivity)) (by positivity)
          _ = 6 * 2 ^ 12 * (c1 ^ 2) ^ (-11 : ℤ) * ((c ^ (4 / 7 : ℝ)) ^ 11 * c ^ (-(22 / 3 : ℝ))) := by ring
          _ = 6 * 2 ^ 12 * (c1 ^ 2) ^ (-11 : ℤ) * c ^ (-(22 / 21 : ℝ)) := by rw [hpow_c]
      have hB1_le : bandB1W prob c R T g ≤ K_M * c ^ (-(1 / 3 : ℝ)) := by linarith only [hmom_bd, hB2_nn]
      have hcexp : c ^ (-(22 / 21 : ℝ)) * c ^ (-(1 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_add hc0]
        exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      calc M_tap * bandB1W prob c R T g
          ≤ (6 * 2 ^ 12 * (c1 ^ 2) ^ (-11 : ℤ) * c ^ (-(22 / 21 : ℝ))) * (K_M * c ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul hM_le hB1_le hB1_nn (by positivity)
        _ = (6 * 2 ^ 12 * (c1 ^ 2) ^ (-11 : ℤ) * K_M) * (c ^ (-(22 / 21 : ℝ)) * c ^ (-(1 / 3 : ℝ))) := by ring
        _ ≤ C_tail * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_tail]; gcongr
    calc |∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            tap t * dm t * osc t|
        ≤ ∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            |tap t * dm t * osc t| := intervalIntegral.abs_integral_le_integral_abs hΔ_thr_47
      _ ≤ ∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            M_tap * ((-virasoroUT c t) / R * dm t) :=
          intervalIntegral.integral_mono_on hΔ_thr_47 hi_abs (h_dm_TR_int.const_mul M_tap) h_pt_tail
      _ = M_tap * ∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            (-virasoroUT c t) / R * dm t := intervalIntegral.integral_const_mul _ _
      _ ≤ M_tap * bandB1W prob c R T g := mul_le_mul_of_nonneg_left h_b1_sub hM_tap_nn
      _ ≤ C_tail * c ^ (-(4 / 3 : ℝ)) := hM_tap_bd
  calc |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
          lowerTaper phi uhat c R t *
            (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
            (1 + 2 * lowerSc Gout c (√(3 * t / c)))|
      = |(∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), tap t * dm t * osc t) +
          (∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            tap t * dm t * osc t)| := by rw [← h_sp]
    _ ≤ |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-virasoroAThr)), tap t * dm t * osc t| +
          |∫ t in (virasoroDeltaChart c (-virasoroAThr))..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            tap t * dm t * osc t| := abs_add_le _ _
    _ ≤ C_head * c ^ (-(4 / 3 : ℝ)) + C_tail * c ^ (-(4 / 3 : ℝ)) := add_le_add h_head_bd h_tail_bd
    _ = C_tot * c ^ (-(4 / 3 : ℝ)) := by dsimp [C_tot]; ring

/-- Truncating `lowerBand` from `Δ_c(0)` to `Δ_c(-c^{4/7})` costs `O(c^{-4/3})`. -/
theorem virasoro_taper_truncation_bound :
    ∃ cc C : ℝ, virasoroCQEnv ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator virasoroPhi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange virasoroC1 c R →
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
              lowerTaper virasoroPhi virasoroUhat c R t *
                (g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) *
                (1 + 2 * lowerSc Gout c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨Q⟩ := LemmaQData.nonempty virasoroProblem
  obtain ⟨cc, C, _, hC, h⟩ := fixedWeight_taper_truncation_bound virasoroProblem Q
    virasoroBoasChartData virasoroBoasPhaseData
  exact ⟨max cc virasoroCQEnv, C, le_max_right _ _, hC,
    fun hc => h ((le_max_left _ _).trans hc)⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_taper_truncation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeight_taper_truncation_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_taper_truncation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoro_taper_truncation_bound

/-! ### 2. General-weight and Virasoro un-truncated `R`-dependent reduction -/

/-- **`cts:rosc-uncond` (4), general-weight `R`-dependent reduction**:
for any `prob : FixedWeightProblem`, `Q : LemmaQData prob`, Lemma `Q` disc data
`D : RoscDiscData prob`, chart data `cd : BoasChartData c0 γ0 c1 phi uhat` with
`10 * c1 ≤ D.b_disc`, outer-phase data `pd : BoasPhaseData Gout`, phase-transfer identity
`pm : ChartPhaseMatch c1 uhat Gout`, and any good circle `LowerGoodCircle N R` with
`LowerRadiusRange c1 c R` (`T ≤ Δ_c(-virasoroAThr)`, `LowerViolator phi c T`):
`|P_R(H) + g_vac / (2π M) + lowerBand - 2 Y_all| ≤ C (c⁻¹ lowerEta(R) + c^{-4/3})`,
where `Y_all := M⁻¹ * ∫_{Δ_c(0)}^∞ g(t) V(t) s_c(√(3t/c)) dt`. -/
theorem fixedWeight_rosc_band_untrunc (prob : FixedWeightProblem) (Q : LemmaQData prob)
    (D : RoscDiscData prob)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (cd : BoasChartData c0 γ0 c1 phi uhat) (hc1_disc : 10 * c1 ≤ D.b_disc)
    {Gout : ℂ → ℂ} (pd : BoasPhaseData Gout) (pm : ChartPhaseMatch c1 uhat Gout) :
    ∃ cc C : ℝ, max D.c_disc Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {N : ℕ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerGoodCircle N R →
        LowerRadiusRange c1 c R →
          |lowerPNodes N (lowerH prob phi c g R) +
              prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
              lowerBand prob Gout phi uhat c R g -
              2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
                ∫ t in Ioi (virasoroDeltaChart c 0),
                  g t * prob.cardyV (c / 12) t * lowerSc Gout c (√(3 * t / c)))| ≤
            C * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) := by
  have hc1_pos := cd.hc1_pos
  obtain ⟨cc_r, C_r, hcc_rD, hCr_nn, hRosc⟩ :=
    fixedWeight_rosc prob D hc1_pos hc1_disc cd.hchart
  obtain ⟨cc_m, C_m, hcc_mD, hCm_nn, hMass⟩ :=
    fixedWeight_rosc_mass_expansion prob D cd hc1_disc
  obtain ⟨cc_w, C_w, hcc_wD, hCw_nn, hWin⟩ :=
    fixedWeight_slit_phase_window_bound prob D cd hc1_disc pm (cl := c1 ^ 2) (sq_pos_of_pos hc1_pos)
  obtain ⟨cc_wt, C_wt, hcc_wtDQ, hCwt_nn, hWt⟩ :=
    fixedWeight_slit_phase_weighted_bound prob Q D cd hc1_disc pm
  obtain ⟨cc_tr, C_tr, hcc_trQ, hCtr_nn, hTr⟩ :=
    fixedWeight_taper_truncation_bound prob Q cd pd
  obtain ⟨cc_ch, C_ch, hCch_nn, hCh⟩ := cd.hchart
  obtain ⟨cc_h, _, hcc_hD, _, hHolo⟩ :=
    lowerF_fixedWeight_holo_real prob D hc1_pos hc1_disc cd.hchart
  obtain ⟨c_M, K_M, hcM_max, hKM_pos, hMom⟩ :=
    fixedWeight_moments_any_radius prob Q hc1_pos cd.hc1_bv cd.hchart
  let C_tot : ℝ := max (C_r + 2 * C_w) (3 * C_m + 2 * C_wt + 2 * C_w + C_tr)
  have hCtot_nn : 0 ≤ C_tot := le_max_of_le_left (add_nonneg hCr_nn (mul_nonneg zero_le_two hCw_nn))
  let cc : ℝ := max (max (max cc_r cc_m) (max cc_w cc_wt))
    (max (max cc_tr (max cc_ch cc_h))
      (max c_M (max ((4 / c1 ^ 2) ^ (21 / 2 : ℝ) + 1)
        (max (max ((4 * C_ch + 2) ^ 3 + 1) ((2 * betaTip * cd.M_ψ + 2) ^ 3 + 1))
          (max ((max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) ^ (3 / 2 : ℝ) + 1) 10000)))))
  have hcc_DQ : max D.c_disc Q.cQ ≤ cc := by
    refine max_le ?_ ?_
    · exact hcc_rD.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact hcc_trQ.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨cc, C_tot, hcc_DQ, hCtot_nn, ?_⟩
  intro c T R N g hc hwf hviol hT_hi hgood hR
  have hc_r : cc_r ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_m : cc_m ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_w : cc_w ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc_wt : cc_wt ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc_tr : cc_tr ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_ch : cc_ch ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hc
  have hc_h : cc_h ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hc
  have hc_M : c_M ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc
  have hc_D : D.c_disc ≤ c := hcc_rD.trans hc_r
  have hc_47 : (4 / c1 ^ 2) ^ (21 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hc
  have hc_c13 : (4 * C_ch + 2) ^ 3 + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  have hc_strip : (2 * betaTip * cd.M_ψ + 2) ^ 3 + 1 ≤ c :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  have hc_rmin : (max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) ^ (3 / 2 : ℝ) + 1 ≤ c :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  have hc_10000 : 10000 ≤ c :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hc
  have hc0 : 0 < c := by linarith only [hc_10000]
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc47_pos : 0 < c ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have ha_shift : prob.totalShift ≤ c / 12 := D.totalShift_le hc_D
  obtain ⟨hT_lo, _, hR_AC, hT_R, _, _, _, hM_pos, _⟩ := hMom hc_M hwf hviol hT_hi hR
  have hRmin_ge : max 16 (2 * (virasoroAThr + 1)) ≤ lowerRmin c1 c := by
    have hbase : (max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) ^ (3 / 2 : ℝ) ≤ c := by linarith only [hc_rmin]
    have hp := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp
    unfold lowerRmin
    calc max 16 (2 * (virasoroAThr + 1))
        = (max 16 (2 * (virasoroAThr + 1)) / c1 ^ 2) * c1 ^ 2 := by field_simp [hc1_pos.ne']
      _ ≤ c ^ (2 / 3 : ℝ) * c1 ^ 2 := by gcongr
      _ = c1 ^ 2 * c ^ (2 / 3 : ℝ) := by ring
  have hmin16 : 16 ≤ lowerRmin c1 c := (le_max_left _ _).trans hRmin_ge
  have hR_ge16 : 16 ≤ R := hmin16.trans hR.1
  have hR0 : 0 < R := by linarith only [hR_ge16]
  have hR_lo : c1 ^ 2 * c ^ (2 / 3 : ℝ) ≤ R := hR.1
  have hR_hi : R ≤ lowerRmax c1 c := hR.2
  have h47_le_R4 : c ^ (4 / 7 : ℝ) ≤ R / 4 := by
    have h21 : 4 / c1 ^ 2 ≤ c ^ (2 / 21 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) (by linarith only [hc_47] : (4 / c1 ^ 2) ^ (21 / 2 : ℝ) ≤ c)
        (by norm_num : (0 : ℝ) ≤ 2 / 21)
      rwa [← Real.rpow_mul (by positivity), show (21 / 2 : ℝ) * (2 / 21 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have h1 : 4 * c ^ (4 / 7 : ℝ) ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) := by
      have hpow : c ^ (2 / 3 : ℝ) = c ^ (2 / 21 : ℝ) * c ^ (4 / 7 : ℝ) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      rw [hpow, ← mul_assoc]
      have h4 : 4 ≤ c1 ^ 2 * c ^ (2 / 21 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hc1_pos)] at h21; linarith only [h21]
      exact mul_le_mul_of_nonneg_right h4 hc47_pos.le
    linarith only [h1, hR_lo]
  have hCch_c13 : C_ch * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    have h1 : (4 * C_ch + 2) ^ (3 : ℕ) ≤ c := by linarith only [hc_c13]
    have hp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ hc13_pos]
    linarith only [hp]
  obtain ⟨⟨R', hRR', hf_diff, _, _, _, _⟩, _⟩ := hHolo hc_h hwf hR
  obtain ⟨⟨ρ_ch, hrm_lt_ρ, hφ_diff⟩, _, hφ_bd_ch, hφ_uhat_ch, _⟩ := hCh c hc_ch
  let φR : ℝ → ℝ := fun u => (phi c (u : ℂ)).re
  have hφR_negR_le : φR (-R) ≤ -(c ^ (4 / 7 : ℝ)) := by
    have h1 := hφ_bd_ch ((-R : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0]; exact hR_hi)
    have hre : φR (-R) - (-R) ≤ 1 / 4 := by
      have h2 := (Complex.abs_re_le_norm _).trans h1.1
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      exact (le_abs_self _).trans (h2.trans hCch_c13)
    linarith only [hre, h47_le_R4, hR_ge16]
  have hφR_A2 : |φR (-R)| ≤ virasoroAC c ^ 2 := by
    have h1 := hφ_bd_ch ((-R : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0]; exact hR_hi)
    have hre : |φR (-R) - (-R)| ≤ 1 / 4 := by
      have h2 := (Complex.abs_re_le_norm _).trans h1.1
      simpa [φR] using h2.trans hCch_c13
    have hR_le_A2 : R ≤ virasoroAC c ^ 2 - 1 := by
      have hsq : (10 * c1) ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ (by positivity) cd.hc1_bv 2
      have hr : 16 ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) := hmin16
      have hrm : R ≤ 4 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := hR_hi
      rw [virasoroAC_sq c hc0.le]
      nlinarith only [hrm, hsq, hr, hc23_pos]
    rw [abs_le]
    exact ⟨by linarith only [(abs_le.mp hre).1, hR_le_A2],
      by linarith only [(abs_le.mp hre).2, hR_ge16, show (0 : ℝ) ≤ virasoroAC c ^ 2 by positivity]⟩
  have h47_A2 : |-(c ^ (4 / 7 : ℝ))| ≤ virasoroAC c ^ 2 := by
    rw [abs_neg, abs_of_pos hc47_pos]
    linarith only [h47_le_R4, hR_AC, hR_ge16]
  have hsA := virasoroDeltaChart_strictAnti hc0
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; positivity)
  have hΔ_0_47 : virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))) :=
    hsA.antitoneOn (abs_le.mp h47_A2) ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ (by linarith only [hc47_pos])
  have hΔ_47_φR : virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ))) ≤ virasoroDeltaChart c (φR (-R)) :=
    hsA.antitoneOn (abs_le.mp hφR_A2) (abs_le.mp h47_A2) hφR_negR_le
  have hΔ_0_φR : virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (φR (-R)) := hΔ_0_47.trans hΔ_47_φR
  have b_rosc := hRosc hc_r hwf hgood hR
  obtain ⟨b_pos, b_diag, b_neg⟩ := hMass hc_m hwf hR
  have b_win := hWin hc_w hwf hR_lo hR_hi
  have b_wt := hWt hc_wt hwf hviol hT_hi hR
  have b_tr := hTr hc_tr hwf hviol hT_hi hR
  let F_re : ℝ → ℝ := fun u => (lowerF prob phi c g (u : ℂ)).re
  let dm : ℝ → ℝ := fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  let tap : ℝ → ℝ := fun t => lowerTaper phi uhat c R t
  let sc : ℝ → ℝ := fun t => lowerSc Gout c (√(3 * t / c))
  have hF_re_cont : ContinuousOn F_re (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hu).trans_lt hRR')
  have hWR_c : Continuous (lowerWR R) := by unfold lowerWR lowerW6; fun_prop
  have hS_c : Continuous (fun v : ℝ => Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num)))
  have hIR_eq : (∫ x in (-R)..R, lowerH prob phi c g R x) =
      (∫ x in (-R)..R, F_re x) - (∫ v in (0 : ℝ)..R, lowerWR R v * F_re v) -
        (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v)) := by
    have hi_F : IntervalIntegrable F_re volume (-R) R := hF_re_cont.intervalIntegrable_of_Icc (by linarith only [hR0])
    have hi_wF : IntervalIntegrable (fun x : ℝ => lowerWR R (-x) * F_re x) volume (-R) R :=
      ((hWR_c.continuousOn.comp continuous_neg.continuousOn (mapsTo_univ _ _)).mul hF_re_cont).intervalIntegrable_of_Icc
        (by linarith only [hR0])
    have hH_sub : ∫ x in (-R)..R, lowerH prob phi c g R x =
        (∫ x in (-R)..R, F_re x) - ∫ x in (-R)..R, lowerWR R (-x) * F_re x := by
      have hfn : ∀ x : ℝ, lowerH prob phi c g R x = F_re x - lowerWR R (-x) * F_re x := fun x => by
        unfold lowerH lowerWR; dsimp [F_re]; rw [neg_neg]; ring
      rw [intervalIntegral.integral_congr fun x _ => hfn x, intervalIntegral.integral_sub hi_F hi_wF]
    have h0_mem : (0 : ℝ) ∈ uIcc (-R) R := by rw [uIcc_of_le (by linarith only [hR0])]; exact ⟨by linarith only [hR0], hR0.le⟩
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hi_wF.mono_set (uIcc_subset_uIcc_left h0_mem)) (hi_wF.mono_set (uIcc_subset_uIcc_right h0_mem))
    have h_pos_side : ∫ x in (0 : ℝ)..R, lowerWR R (-x) * F_re x = ∫ v in (0 : ℝ)..R, lowerWR R v * F_re v := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      unfold lowerWR lowerW6; rw [neg_neg, neg_div, (by decide : Even 12).neg_pow]
    have h_neg_side : ∫ x in (-R)..0, lowerWR R (-x) * F_re x = ∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (fun x => lowerWR R (-x) * F_re x)
      simp only [neg_zero, neg_neg] at hcomp
      exact hcomp.symm
    rw [hH_sub, ← hsp, h_pos_side, h_neg_side]; ring
  have hOsc_eq : (∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) =
      (∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) -
        (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
    have hF_neg : ContinuousOn (fun v : ℝ => F_re (-v)) (Icc 0 R) :=
      hF_re_cont.comp continuous_neg.continuousOn fun v hv => ⟨by linarith only [hv.2], by linarith only [hv.1, hR0]⟩
    have hi1 : IntervalIntegrable (fun v : ℝ => F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) volume 0 R :=
      (hF_neg.mul hS_c.continuousOn).intervalIntegrable_of_Icc hR0.le
    have hi2 : IntervalIntegrable (fun v : ℝ => lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))
        volume 0 R :=
      ((hWR_c.continuousOn.mul hF_neg).mul hS_c.continuousOn).intervalIntegrable_of_Icc hR0.le
    have hfn : ∀ v : ℝ, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) =
        F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) -
          lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)) := fun v => by
      unfold lowerH lowerWR; dsimp [F_re]; ring
    rw [intervalIntegral.integral_congr fun v _ => hfn v, intervalIntegral.integral_sub hi1 hi2]
  have h_dm_int0 : IntegrableOn (fun t => g t * prob.cardyV (c / 12) t) (Ioi (virasoroDeltaChart c 0)) := by
    refine Integrable.mono' (hwf.1.int_cardy.mono_set (Ioi_subset_Ioi hΔ0_pos.le)) ?_ ?_
    · exact (((hwf.1.cont.mono Ioi_subset_Ici_self).mul (continuous_cardyV prob (c / 12)).continuousOn).mono
        (Ioi_subset_Ioi hΔ0_pos.le)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := hΔ0_pos.le.trans (mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob.cardyV_nonneg ha_shift ht0)]
  have h_dm_int : IntegrableOn dm (Ioi (virasoroDeltaChart c 0)) := h_dm_int0.div_const _
  have h_sc_bd : ∀ t ∈ Ioi (virasoroDeltaChart c 0), |sc t| ≤ 1 := fun t ht => by
    have hΔ0_eq : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by rw [virasoroDeltaChart_zero]; unfold xiBar; ring
    have h3eq : 3 * virasoroDeltaChart c 0 / c = xiStar ^ 2 := by rw [hΔ0_eq]; field_simp [hc0.ne']
    have hx_gt : xiStar < √(3 * t / c) := by
      rw [← Real.sqrt_sq xiStar_pos.le, ← h3eq]
      exact Real.sqrt_lt_sqrt (div_nonneg (by linarith only [hΔ0_pos]) hc0.le)
        (div_lt_div_of_pos_right (by linarith only [mem_Ioi.mp ht]) hc0)
    have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) hx_gt
    have hsin := Real.abs_sin_le_one (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
      2 * π * c * cumulN (√(3 * t / c)))
    dsimp [sc]; unfold lowerSc
    rw [abs_mul, abs_of_nonneg hW.1]
    calc lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) * |Real.sin _| ≤ 1 * 1 :=
          mul_le_mul hW.2 hsin (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h_dm_sc_int : IntegrableOn (fun t => dm t * sc t) (Ioi (virasoroDeltaChart c 0)) := by
    have h_meas : AEStronglyMeasurable (fun t => dm t * sc t) (volume.restrict (Ioi (virasoroDeltaChart c 0))) := by
      have hdm_c : ContinuousOn dm (Ioi (virasoroDeltaChart c 0)) :=
        (((hwf.1.cont.mono Ioi_subset_Ici_self).mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
          (Ioi_subset_Ioi hΔ0_pos.le)
      exact (hdm_c.mul (continuousOn_lowerSc_Ioi_delta0_gen pd hc_10000)).aestronglyMeasurable measurableSet_Ioi
    refine h_dm_int.norm.mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |dm t| * |sc t| ≤ |dm t| * 1 := mul_le_mul_of_nonneg_left (h_sc_bd t ht) (abs_nonneg _)
      _ = |dm t| := mul_one _
  have h_tap_bd : ∀ t ∈ Ioi (virasoroDeltaChart c 0), |tap t| ≤ 1 := fun t _ => by
    dsimp [tap]; unfold lowerTaper
    split_ifs with hcnd
    · have hΔ_t_eq : t ∈ Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := hcnd
      have h_ut_neg : ∃ ut ∈ Icc (φR (-R)) 0, virasoroDeltaChart c ut = t := by
        have hcont_Δ : ContinuousOn (virasoroDeltaChart c) (Icc (φR (-R)) 0) := fun ut hut => by
          have hA2 : |ut| ≤ virasoroAC c ^ 2 := abs_le.mpr ⟨(abs_le.mp hφR_A2).1.trans hut.1, hut.2.trans (sq_nonneg _)⟩
          exact (virasoroDeltaChart_hasDerivAt hc0 hA2).continuousAt.continuousWithinAt
        have hφR_nonpos : φR (-R) ≤ 0 := by linarith only [hφR_negR_le, hc47_pos]
        exact intermediate_value_Icc' hφR_nonpos hcont_Δ hΔ_t_eq
      rcases h_ut_neg with ⟨ut, hut, rfl⟩
      have hA2 : |ut| ≤ virasoroAC c ^ 2 := abs_le.mpr ⟨(abs_le.mp hφR_A2).1.trans hut.1, hut.2.trans (sq_nonneg _)⟩
      rw [virasoroUChart_deltaChart hc0 hA2]
      have huhat_le_R : |uhat c ut| ≤ R := by
        have hφR0_abs : |φR 0| ≤ 1 / 4 := by
          have h1 := hφ_bd_ch (0 : ℂ) (by rw [norm_zero]; unfold lowerRmax; positivity)
          have h2 := (Complex.abs_re_le_norm _).trans h1.1
          simpa [φR] using h2.trans hCch_c13
        rcases le_total ut (φR 0) with hle | hge
        · have hcont_φR : ContinuousOn φR (Icc (-R) 0) :=
            Complex.continuous_re.comp_continuousOn (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
              fun u hu => mem_ball_zero_iff.mpr (by
                rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr ⟨hu.1, hu.2.trans hR0.le⟩).trans_lt (hR_hi.trans_lt hrm_lt_ρ)))
          obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc (by linarith only [hR0]) hcont_φR ⟨hut.1, hle⟩
          rw [← hu_eq, hφ_uhat_ch u ((abs_le.mpr ⟨hu.1, hu.2.trans hR0.le⟩).trans hR_hi)]
          exact abs_le.mpr ⟨hu.1, hu.2.trans hR0.le⟩
        · have hut_abs : |ut| ≤ 1 / 4 := abs_le.mpr ⟨(abs_le.mp hφR0_abs).1.trans hge, hut.2.trans (by norm_num)⟩
          have hut_lo : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ ut := by
            have h16 : 16 ≤ 5 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := by unfold lowerRmin at hmin16; linarith only [hmin16]
            linarith only [(abs_le.mp hut_abs).1, h16]
          have hsub := uhat_sub_id_le_half_gen cd hc_10000 hmin16 hc_strip hut_lo (hut.2.trans (by norm_num))
          calc |uhat c ut| = |ut + (uhat c ut - ut)| := by ring_nf
            _ ≤ |ut| + |uhat c ut - ut| := abs_add_le _ _
            _ ≤ 1 / 4 + 1 / 2 := add_le_add hut_abs hsub
            _ ≤ R := by linarith only [hR_ge16]
      have hwb := lowerWR_bd_of_abs_le hR0 (by rw [abs_neg]; exact huhat_le_R)
      rw [abs_of_nonneg hwb.1]; exact hwb.2.1
    · norm_num
  have h_tap_win_cont : ContinuousOn tap (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have h_uhat_cont : ContinuousOn (uhat c) (Icc (-(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) :=
      uhat_continuousOn_band_gen cd hc_10000 hmin16
    have hband_A2 : ∀ ut ∈ Icc (φR (-R)) 0, |ut| ≤ virasoroAC c ^ 2 := fun ut hut =>
      abs_le.mpr ⟨(abs_le.mp hφR_A2).1.trans hut.1, hut.2.trans (sq_nonneg _)⟩
    have hφR_nonpos : φR (-R) ≤ 0 := by linarith only [hφR_negR_le, hc47_pos]
    have himg : virasoroDeltaChart c '' uIcc (φR (-R)) 0 =
        Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) := by
      refine Subset.antisymm ?_ ?_
      · rintro t ⟨ut, hut, rfl⟩
        rw [uIcc_of_le hφR_nonpos] at hut
        exact ⟨hsA.antitoneOn (abs_le.mp (hband_A2 ut hut)) ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩ hut.2,
          hsA.antitoneOn (abs_le.mp hφR_A2) (abs_le.mp (hband_A2 ut hut)) hut.1⟩
      · intro t ht
        have hcont_Δ : ContinuousOn (virasoroDeltaChart c) (Icc (φR (-R)) 0) := fun ut hut =>
          (virasoroDeltaChart_hasDerivAt hc0 (hband_A2 ut hut)).continuousAt.continuousWithinAt
        obtain ⟨ut, hut, hut_eq⟩ := intermediate_value_Icc' hφR_nonpos hcont_Δ ht
        exact ⟨ut, by rwa [uIcc_of_le hφR_nonpos], hut_eq⟩
    have h_uCh : ContinuousOn (fun t => virasoroUChart c (t / c))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
      have h1 := uChart_continuousOn_deltaImg hc0 hφR_nonpos hband_A2
      rwa [himg] at h1
    have h_uc_maps : MapsTo (fun t => virasoroUChart c (t / c))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))))
        (Icc (-(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ))) (1 / 2)) := by
      intro t ht
      rw [← himg] at ht
      rcases ht with ⟨ut, hut, rfl⟩
      rw [uIcc_of_le hφR_nonpos] at hut
      dsimp only
      rw [virasoroUChart_deltaChart hc0 (hband_A2 ut hut)]
      have h5 : -(5 * c1 ^ 2 * c ^ (2 / 3 : ℝ)) ≤ φR (-R) := by
        have h1 := hφ_bd_ch ((-R : ℝ) : ℂ) (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0]; exact hR_hi)
        have hre : (-R) - φR (-R) ≤ 1 / 4 := by
          have h2 := (Complex.abs_re_le_norm _).trans h1.1
          rw [Complex.sub_re, Complex.ofReal_re] at h2
          exact (le_abs_self _).trans (by rw [abs_sub_comm] at h2; exact h2.trans hCch_c13)
        have hrm : R ≤ 4 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := hR_hi
        have hr16 : 16 ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) := by unfold lowerRmin at hmin16; exact hmin16
        linarith only [hre, hrm, hr16]
      exact ⟨h5.trans hut.1, hut.2.trans (by norm_num)⟩
    have h_win_c : ContinuousOn (fun t => lowerWR R (-uhat c (virasoroUChart c (t / c))))
        (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
      hWR_c.continuousOn.comp (ContinuousOn.neg (h_uhat_cont.comp h_uCh h_uc_maps)) (mapsTo_univ _ _)
    refine h_win_c.congr fun t ht => ?_
    have hcnd : virasoroDeltaChart c 0 ≤ t ∧ t ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re := ht
    dsimp [tap]; unfold lowerTaper; simp only [hcnd.1, hcnd.2, and_self, ↓reduceIte]
  have h_dm_win_int : IntegrableOn (fun t => tap t * dm t)
      (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have hdm_c : ContinuousOn dm (Icc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
      ((hwf.1.cont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
        fun t ht => hΔ0_pos.le.trans ht.1
    exact (h_tap_win_cont.mul hdm_c).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_tap_sc_win_int : IntegrableOn (fun t => tap t * dm t * sc t)
      (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have h_meas : AEStronglyMeasurable (fun t => tap t * dm t * sc t)
        (volume.restrict (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))))) := by
      have hdm_c : ContinuousOn dm (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
        ((hwf.1.cont.mul (continuous_cardyV prob (c / 12)).continuousOn).div_const _).mono
          fun t ht => hΔ0_pos.le.trans ht.1.le
      have hsc_c : ContinuousOn sc (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
        (continuousOn_lowerSc_Ioi_delta0_gen pd hc_10000).mono fun _ ht => ht.1
      exact (((h_tap_win_cont.mono Ioc_subset_Icc_self).mul hdm_c).mul hsc_c).aestronglyMeasurable measurableSet_Ioc
    refine ((h_dm_sc_int.mono_set Ioc_subset_Ioi_self).norm).mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
    calc |tap t| * |dm t * sc t| ≤ 1 * |dm t * sc t| :=
          mul_le_mul_of_nonneg_right (h_tap_bd t ht.1) (abs_nonneg _)
      _ = |dm t * sc t| := one_mul _
  have h_band_int_win : IntegrableOn (fun t => tap t * dm t * (1 + 2 * sc t))
      (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) := by
    have h1 : IntegrableOn (fun t => tap t * dm t + 2 * (tap t * dm t * sc t))
        (Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R)))) :=
      h_dm_win_int.add (h_tap_sc_win_int.const_mul 2)
    exact h1.congr_fun (fun t _ => by ring) measurableSet_Ioc
  have h_int_full_osc : IntegrableOn (fun t => dm t * (1 + 2 * sc t)) (Ioi (virasoroDeltaChart c 0)) := by
    have h1 : IntegrableOn (fun t => dm t + 2 * (dm t * sc t)) (Ioi (virasoroDeltaChart c 0)) :=
      h_dm_int.add (h_dm_sc_int.const_mul 2)
    exact h1.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have h_band_int_tail : IntegrableOn (fun t => tap t * dm t * (1 + 2 * sc t))
      (Ioi (virasoroDeltaChart c (φR (-R)))) := by
    refine (h_int_full_osc.mono_set (Ioi_subset_Ioi hΔ_0_φR)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have hnt : ¬ (virasoroDeltaChart c 0 ≤ t ∧ t ≤ virasoroDeltaChart c (φR (-R))) :=
      fun h => absurd h.2 (not_le.mpr (mem_Ioi.mp ht))
    dsimp [tap]; unfold lowerTaper; dsimp only [φR] at hnt; simp only [hnt, ↓reduceIte, one_mul]
  have h_band_int_Ioi0 : IntegrableOn (fun t => tap t * dm t * (1 + 2 * sc t))
      (Ioi (virasoroDeltaChart c 0)) := by
    have hU : Ioi (virasoroDeltaChart c 0) =
        Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) ∪
          Ioi (virasoroDeltaChart c (φR (-R))) := (Ioc_union_Ioi_eq_Ioi hΔ_0_φR).symm
    rw [hU]
    exact h_band_int_win.union h_band_int_tail
  have h_band_split_47 :
      lowerBand prob Gout phi uhat c R g =
        (∫ t in Ioi (virasoroDeltaChart c 0), tap t * dm t * (1 + 2 * sc t)) -
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            tap t * dm t * (1 + 2 * sc t) := by
    have hU : Ioi (virasoroDeltaChart c 0) =
        Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) ∪
          Ioi (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))) := (Ioc_union_Ioi_eq_Ioi hΔ_0_47).symm
    have h_add := MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_band_int_Ioi0.mono_set (Ioc_subset_Ioc_right hΔ_47_φR |>.trans Ioc_subset_Ioi_self))
      (h_band_int_Ioi0.mono_set (Ioi_subset_Ioi hΔ_0_47))
    rw [← hU] at h_add
    have h_band_def : lowerBand prob Gout phi uhat c R g =
        ∫ t in Ioi (virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))), tap t * dm t * (1 + 2 * sc t) := rfl
    rw [h_band_def, h_add, intervalIntegral.integral_of_le hΔ_0_47]
    ring
  have h_band_split_R :
      ∫ t in Ioi (virasoroDeltaChart c 0), tap t * dm t * (1 + 2 * sc t) =
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t) +
          2 * (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t * sc t) +
          (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t) +
          2 * (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t * sc t) := by
    have hU : Ioi (virasoroDeltaChart c 0) =
        Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) ∪
          Ioi (virasoroDeltaChart c (φR (-R))) := (Ioc_union_Ioi_eq_Ioi hΔ_0_φR).symm
    have h_add := MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      h_band_int_win h_band_int_tail
    rw [← hU] at h_add
    have h_win_eq : ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))),
          tap t * dm t * (1 + 2 * sc t) =
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t) +
          2 * (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t * sc t) := by
      have hcon : ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))),
            tap t * dm t * (1 + 2 * sc t) =
          ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))),
            (tap t * dm t + 2 * (tap t * dm t * sc t)) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
      rw [hcon, MeasureTheory.integral_add h_dm_win_int (h_tap_sc_win_int.const_mul 2),
        MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hΔ_0_φR,
        intervalIntegral.integral_of_le hΔ_0_φR]
    have h_tail_eq : ∫ t in Ioi (virasoroDeltaChart c (φR (-R))), tap t * dm t * (1 + 2 * sc t) =
        (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t) +
          2 * (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t * sc t) := by
      have hcon : ∫ t in Ioi (virasoroDeltaChart c (φR (-R))), tap t * dm t * (1 + 2 * sc t) =
          ∫ t in Ioi (virasoroDeltaChart c (φR (-R))), (dm t + 2 * (dm t * sc t)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have hnt : ¬ (virasoroDeltaChart c 0 ≤ t ∧ t ≤ virasoroDeltaChart c (φR (-R))) :=
          fun h => absurd h.2 (not_le.mpr (mem_Ioi.mp ht))
        dsimp [tap]; unfold lowerTaper; dsimp only [φR] at hnt; simp only [hnt, ↓reduceIte]; ring
      rw [hcon, MeasureTheory.integral_add (h_dm_int.mono_set (Ioi_subset_Ioi hΔ_0_φR))
        ((h_dm_sc_int.mono_set (Ioi_subset_Ioi hΔ_0_φR)).const_mul 2), MeasureTheory.integral_const_mul]
    rw [h_add, h_win_eq, h_tail_eq]; ring
  have h_Yall_split :
      2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in Ioi (virasoroDeltaChart c 0), g t * prob.cardyV (c / 12) t * sc t) =
        2 * (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), dm t * sc t) +
          2 * (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t * sc t) := by
    have hcon : (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in Ioi (virasoroDeltaChart c 0), g t * prob.cardyV (c / 12) t * sc t =
        ∫ t in Ioi (virasoroDeltaChart c 0), dm t * sc t := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [dm]; ring
    have hU : Ioi (virasoroDeltaChart c 0) =
        Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (φR (-R))) ∪
          Ioi (virasoroDeltaChart c (φR (-R))) := (Ioc_union_Ioi_eq_Ioi hΔ_0_φR).symm
    have h_add := MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_dm_sc_int.mono_set Ioc_subset_Ioi_self) (h_dm_sc_int.mono_set (Ioi_subset_Ioi hΔ_0_φR))
    rw [← hU] at h_add
    rw [hcon, h_add, intervalIntegral.integral_of_le hΔ_0_φR]; ring
  have hb_diag' :
      (∫ x in (-R)..R, F_re x) + prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
        (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t) =
      (∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re) +
        prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in Ioi (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re), g t * prob.cardyV (c / 12) t := by
    have h1 : (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t) =
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in Ioi (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re), g t * prob.cardyV (c / 12) t := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [dm]; ring
    rw [h1]
  have hb_neg' :
      (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v)) -
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t) =
      (∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re) -
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t) := by
    have h1 : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t) =
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [dm, tap]; ring
    rw [h1]
  have hb_wt' :
      (∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t * sc t) =
      (∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
          Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t) *
              lowerSc Gout c (√(3 * t / c)) := by
    have h1 : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t * sc t) =
        (prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t) *
              lowerSc Gout c (√(3 * t / c)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [dm, tap, sc]; ring
    rw [h1]
  have hb_win' :
      (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), dm t * sc t) +
        (∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) =
      ((prob.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            (g t * prob.cardyV (c / 12) t) *
              lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
              Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                2 * π * c * cumulN (√(3 * t / c))))) +
        (∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
          Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) := by
    have h1 : (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), dm t * sc t) =
        (prob.cardyNorm (c / 12) g)⁻¹ *
          (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            (g t * prob.cardyV (c / 12) t) *
              lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
              Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                2 * π * c * cumulN (√(3 * t / c)))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [dm, sc]; unfold lowerSc; ring
    rw [h1]
  have h_comb_id :
      lowerPNodes N (lowerH prob phi c g R) +
          prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
          lowerBand prob Gout phi uhat c R g -
          2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
            ∫ t in Ioi (virasoroDeltaChart c 0), g t * prob.cardyV (c / 12) t * sc t) =
        (lowerPNodes N (lowerH prob phi c g R) -
            (∫ x in (-R)..R, lowerH prob phi c g R x) +
            2 * ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
          ((∫ x in (-R)..R, F_re x) + prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            (∫ t in Ioi (virasoroDeltaChart c (φR (-R))), dm t)) -
          (∫ v in (0 : ℝ)..R, lowerWR R v * F_re v) -
          ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v)) -
            (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t)) +
          2 * ((∫ v in (0 : ℝ)..R, lowerWR R v * F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
            (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), tap t * dm t * sc t)) -
          2 * ((∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (φR (-R))), dm t * sc t) +
            (∫ v in (0 : ℝ)..R, F_re (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))) -
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))), tap t * dm t * (1 + 2 * sc t) := by
    rw [h_band_split_47, h_band_split_R, h_Yall_split, hIR_eq, hOsc_eq]
    ring
  change |lowerPNodes N (lowerH prob phi c g R) +
      prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
      lowerBand prob Gout phi uhat c R g -
      2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
        ∫ t in Ioi (virasoroDeltaChart c 0), g t * prob.cardyV (c / 12) t * sc t)| ≤ _
  rw [h_comb_id]
  rw [hb_diag'] at *; rw [hb_neg'] at *; rw [hb_wt'] at *; rw [hb_win'] at *
  have hc_eta_nn : 0 ≤ lowerEta prob phi c g R := by
    unfold lowerEta
    refine intervalIntegral.integral_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) fun θ _ => ?_
    exact div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
  have htri :
      |((lowerPNodes N (lowerH prob phi c g R) -
            (∫ x in (-R)..R, lowerH prob phi c g R x) +
            2 * ∫ v in (0 : ℝ)..R, lowerH prob phi c g R (-v) * Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
          ((∫ x in (-R)..R, (lowerF prob phi c g (x : ℂ)).re) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            (prob.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in Ioi (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
                g t * prob.cardyV (c / 12) t) -
          (∫ v in (0 : ℝ)..R, lowerWR R v * F_re v) -
          ((∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re) -
            (prob.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
                lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t)) +
          2 * ((∫ v in (0 : ℝ)..R, lowerWR R v * (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
            (prob.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
                lowerTaper phi uhat c R t * (g t * prob.cardyV (c / 12) t) *
                  lowerSc Gout c (√(3 * t / c))) -
          2 * (((prob.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
                (g t * prob.cardyV (c / 12) t) *
                  lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                  Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
                    2 * π * c * cumulN (√(3 * t / c))))) +
            (∫ v in (0 : ℝ)..R, (lowerF prob phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))) -
          ∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
            tap t * dm t * (1 + 2 * sc t))| ≤
        (C_r * c ^ (-1 : ℝ) * lowerEta prob phi c g R) +
          C_m * c ^ (-(4 / 3 : ℝ)) + C_m * c ^ (-(4 / 3 : ℝ)) + C_m * c ^ (-(4 / 3 : ℝ)) +
          2 * (C_wt * c ^ (-(4 / 3 : ℝ))) +
          2 * (C_w * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ)))) +
          C_tr * c ^ (-(4 / 3 : ℝ)) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add b_rosc b_diag)) b_pos)) b_neg))
        (by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left b_wt zero_le_two)))
      (by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left b_win zero_le_two))) b_tr)
  refine htri.trans ?_
  have hrhs_eq :
      (C_r * c ^ (-1 : ℝ) * lowerEta prob phi c g R) +
          C_m * c ^ (-(4 / 3 : ℝ)) + C_m * c ^ (-(4 / 3 : ℝ)) + C_m * c ^ (-(4 / 3 : ℝ)) +
          2 * (C_wt * c ^ (-(4 / 3 : ℝ))) +
          2 * (C_w * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ)))) +
          C_tr * c ^ (-(4 / 3 : ℝ)) =
        (C_r + 2 * C_w) * (c⁻¹ * lowerEta prob phi c g R) +
          (3 * C_m + 2 * C_wt + 2 * C_w + C_tr) * c ^ (-(4 / 3 : ℝ)) := by
    rw [Real.rpow_neg_one]; ring
  rw [hrhs_eq]
  have h1 : (C_r + 2 * C_w) * (c⁻¹ * lowerEta prob phi c g R) ≤
      C_tot * (c⁻¹ * lowerEta prob phi c g R) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (inv_nonneg.mpr hc0.le) hc_eta_nn)
  have h2 : (3 * C_m + 2 * C_wt + 2 * C_w + C_tr) * c ^ (-(4 / 3 : ℝ)) ≤ C_tot * c ^ (-(4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hc0.le _)
  linarith only [h1, h2]

/-- **`cts:rosc-uncond` (4), general-weight `R`-dependent reduction via `LemmaQData`**:
convenience specialization of `fixedWeight_rosc_band_untrunc` to `RoscDiscData.ofLemmaQ prob Q`. -/
theorem fixedWeight_rosc_band_untrunc_of_lemmaQ (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (cd : BoasChartData c0 γ0 c1 phi uhat) (hc1_bV : 10 * c1 ≤ Q.bV)
    {Gout : ℂ → ℂ} (pd : BoasPhaseData Gout) (pm : ChartPhaseMatch c1 uhat Gout) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {N : ℕ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerGoodCircle N R →
        LowerRadiusRange c1 c R →
          |lowerPNodes N (lowerH prob phi c g R) +
              prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
              lowerBand prob Gout phi uhat c R g -
              2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
                ∫ t in Ioi (virasoroDeltaChart c 0),
                  g t * prob.cardyV (c / 12) t * lowerSc Gout c (√(3 * t / c)))| ≤
            C * (c⁻¹ * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) := by
  obtain ⟨cc, C, hcc, hC, h⟩ := fixedWeight_rosc_band_untrunc prob Q
    (RoscDiscData.ofLemmaQ prob Q) cd hc1_bV pd pm
  exact ⟨cc, C, (le_max_right _ _).trans hcc, hC, h⟩

/-- **`cts:rosc-uncond` (4), `R`-dependent reduction**:
for any good circle `LowerGoodCircle N R` with `LowerRadiusRange virasoroC1 c R` (`T ≤ Δ_c(-virasoroAThr)`,
`LowerViolator virasoroPhi c T`),
`|P_R(H) + g_vac / (2π M) + lowerBand - 2 Y_all| ≤ C (c⁻¹ lowerEta(R) + c^{-4/3})`,
where `Y_all := M⁻¹ * ∫_{Δ_c(0)}^∞ g(t) V(t) s_c(√(3t/c)) dt`. -/
theorem virasoro_rosc_band_untrunc :
    ∃ cc C : ℝ, virasoroCQEnv ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {N : ℕ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator virasoroPhi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerGoodCircle N R →
        LowerRadiusRange virasoroC1 c R →
          |lowerPNodes N (lowerH virasoroProblem virasoroPhi c g R) +
              virasoroProblem.gVac (c / 12) g / (2 * π * virasoroProblem.cardyNorm (c / 12) g) +
              lowerBand virasoroProblem Gout virasoroPhi virasoroUhat c R g -
              2 * ((virasoroProblem.cardyNorm (c / 12) g)⁻¹ *
                ∫ t in Ioi (virasoroDeltaChart c 0),
                  g t * virasoroProblem.cardyV (c / 12) t * lowerSc Gout c (√(3 * t / c)))| ≤
            C * (c⁻¹ * lowerEta virasoroProblem virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))) := by
  obtain ⟨Q⟩ := LemmaQData.nonempty virasoroProblem
  obtain ⟨cc, C, hcc, hC, h⟩ := fixedWeight_rosc_band_untrunc virasoroProblem Q
    virasoroRoscDiscData virasoroBoasChartData virasoroBoasChartData.hc1_bv
    virasoroBoasPhaseData virasoroChartPhaseMatch
  exact ⟨cc, C, (le_max_left virasoroCQEnv 10000).trans ((le_max_left _ _).trans hcc), hC, h⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_rosc_band_untrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeight_rosc_band_untrunc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_rosc_band_untrunc_of_lemmaQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeight_rosc_band_untrunc_of_lemmaQ

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_rosc_band_untrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoro_rosc_band_untrunc

/-! ### 3. Unconditional general-weight instantiations at `(gwPhi, gwUhat, GoutWA)` -/

/-- Canonical general-weight instance of `ChartPhaseMatch` from `GeneralWeight.gwUhat_phase_match`. -/
lemma gwChartPhaseMatch (prob : FixedWeightProblem) :
    ChartPhaseMatch
      (gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob))
      (GoutWA prob.w (nullAmp prob)) where
  phase_match := fun {c u} hc2 hu_lo hu_neg => by
    have hpm := gwUhat_phase_match prob.w prob.hw (jetAmplitude_nullAmp prob) hc2 hu_lo hu_neg
    unfold lowerThetaEps lowerMt lowerY
    exact hpm.2.2

lemma gwJointC1_le_gwC1 (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    gwJointC1 prob Q ≤ gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) :=
  min_le_left _ _

lemma gwJointC1_le_bV (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    10 * gwJointC1 prob Q ≤ Q.bV := by
  have h1 : gwJointC1 prob Q ≤ Q.bvChoice / 10 := min_le_right _ _
  have h2 : Q.bvChoice ≤ Q.bV := Q.bvChoice_le
  linarith only [h1, h2]

/-- **Unconditional, sign-free taper truncation at general fixed weight `(w, Q)`** for any
shrunken chart scale `0 < c1 ≤ gwC1` (`cts:combined-residual`, `ctu:five`). -/
theorem gw_taper_truncation_bound_of_c1 (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c1 : ℝ} (hc1_pos : 0 < c1)
    (hc1_le : c1 ≤ gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob)) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange c1 c R →
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
              lowerTaper (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
                (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) c R t *
                (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                (1 + 2 * lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  fixedWeight_taper_truncation_bound prob Q
    ((gwBoasChartData prob).shrink hc1_pos hc1_le) (gwBoasPhaseData prob)

/-- **Unconditional, sign-free taper truncation at `(prob, Q)` at the joint scale `gwJointC1 prob Q`**
(`cts:combined-residual`, `ctu:five`). -/
theorem gw_taper_truncation_bound (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange (gwJointC1 prob Q) c R →
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
              lowerTaper (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
                (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) c R t *
                (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
                (1 + 2 * lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  gw_taper_truncation_bound_of_c1 prob Q (gwJointC1_pos prob Q) (gwJointC1_le_gwC1 prob Q)

/-- **Unconditional, sign-free slit-phase window bound at general fixed weight `(w, Q)`** for any
scale `0 < c1 ≤ gwJointC1 prob Q` and any lower radius constant `cl > 0`
(`cts:combined-residual`, `ctu:five`). -/
theorem gw_slit_phase_window_bound_of_c1 (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c1 : ℝ} (hc1_pos : 0 < c1) (hc1_le : c1 ≤ gwJointC1 prob Q)
    {cl : ℝ} (hcl : 0 < cl) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ lowerRmax c1 c →
          |((prob.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c
                  (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob) c ((-R : ℝ) : ℂ)).re),
                (g t * prob.cardyV (c / 12) t) *
                  lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                  Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ))
                    (lowerY (√(3 * t / c))) - 2 * π * c * cumulN (√(3 * t / c))))) +
            (∫ v in (0 : ℝ)..R,
              (lowerF prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g ((-v : ℝ) : ℂ)).re *
                Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R +
              c ^ (-(4 / 3 : ℝ))) := by
  have hc1_gw : c1 ≤ gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) :=
    hc1_le.trans (gwJointC1_le_gwC1 prob Q)
  have hc1_bV : 10 * c1 ≤ Q.bV := by
    have h1 := gwJointC1_le_bV prob Q
    linarith only [hc1_le, h1]
  exact fixedWeight_slit_phase_window_bound_of_lemmaQ prob Q
    ((gwBoasChartData prob).shrink hc1_pos hc1_gw) hc1_bV
    ((gwChartPhaseMatch prob).shrink hc1_pos hc1_gw) hcl

/-- **Unconditional, sign-free slit-phase window bound at `(prob, Q)` at `gwJointC1 prob Q`**
(`cts:combined-residual`, `ctu:five`). -/
theorem gw_slit_phase_window_bound (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {cl : ℝ} (hcl : 0 < cl) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ lowerRmax (gwJointC1 prob Q) c →
          |((prob.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c
                  (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob) c ((-R : ℝ) : ℂ)).re),
                (g t * prob.cardyV (c / 12) t) *
                  lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                  Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ))
                    (lowerY (√(3 * t / c))) - 2 * π * c * cumulN (√(3 * t / c))))) +
            (∫ v in (0 : ℝ)..R,
              (lowerF prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g ((-v : ℝ) : ℂ)).re *
                Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R +
              c ^ (-(4 / 3 : ℝ))) :=
  gw_slit_phase_window_bound_of_c1 prob Q (gwJointC1_pos prob Q) le_rfl hcl

/-- **Unconditional, sign-free weighted slit-phase bound at `(prob, Q)` at `gwJointC1 prob Q`**
(`cts:combined-residual`, `ctu:five`). -/
theorem gw_slit_phase_weighted_bound (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange (gwJointC1 prob Q) c R →
          |(∫ v in (0 : ℝ)..R, lowerWR R v *
              (lowerF prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
            (prob.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c
                  (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob) c ((-R : ℝ) : ℂ)).re),
                lowerTaper (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
                  (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) c R t *
                  (g t * prob.cardyV (c / 12) t) *
                  lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  fixedWeight_slit_phase_weighted_bound_of_lemmaQ prob Q
    ((gwBoasChartData prob).shrink (gwJointC1_pos prob Q) (gwJointC1_le_gwC1 prob Q))
    (gwJointC1_le_bV prob Q)
    ((gwChartPhaseMatch prob).shrink (gwJointC1_pos prob Q) (gwJointC1_le_gwC1 prob Q))

/-- **Unconditional, sign-free `cts:rosc-uncond` (4) band reduction at `(prob, Q)` at
`gwJointC1 prob Q`** (`ctu:five` lower half):
`|P_R(H) + g_vac / (2π M) + lowerBand - 2 Y_all| ≤ C (c⁻¹ lowerEta(R) + c^{-4/3})`. -/
theorem gw_rosc_band_untrunc (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {N : ℕ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerGoodCircle N R →
        LowerRadiusRange (gwJointC1 prob Q) c R →
          |lowerPNodes N (lowerH prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R) +
              prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
              lowerBand prob (GoutWA prob.w (nullAmp prob))
                (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
                (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) c R g -
              2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
                ∫ t in Ioi (virasoroDeltaChart c 0),
                  g t * prob.cardyV (c / 12) t *
                    lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
            C * (c⁻¹ * lowerEta prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R +
              c ^ (-(4 / 3 : ℝ))) :=
  fixedWeight_rosc_band_untrunc_of_lemmaQ prob Q
    ((gwBoasChartData prob).shrink (gwJointC1_pos prob Q) (gwJointC1_le_gwC1 prob Q))
    (gwJointC1_le_bV prob Q)
    (gwBoasPhaseData prob)
    ((gwChartPhaseMatch prob).shrink (gwJointC1_pos prob Q) (gwJointC1_le_gwC1 prob Q))

/-- **FIVE-W step 1c-A reduction (`ctu:five` lower half, `cts:rosc-uncond` (4))**:
at general fixed weight `(prob, Q)` with **no sign hypothesis on `c0StarOf`**, unconditionally
discharges the entire `R`-dependent half of `hcomb` (`gw_rosc_band_untrunc`), reducing
`LowerPhaseStatementSharp prob (c0StarOf ...) (gamma0WA ...) C` to the single `R`-independent
dual-pairing bound `|2 * Y_all| ≤ C_d * c^{-(4/3)}` (the target of FIVE-W steps 1c-B and 1c-C). -/
theorem fixedWeight_lowerPhase_of_dual_pairing (prob : FixedWeightProblem) (Q : LemmaQData prob)
    (hdual : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c T →
      T ≤ virasoroDeltaChart c (-virasoroAThr) →
        |2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in Ioi (virasoroDeltaChart c 0),
            g t * prob.cardyV (c / 12) t *
              lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
          C * c ^ (-(4 / 3 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp prob
        (Mixtures.c0StarOf prob.w prob.hw prob)
        (gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob)) C := by
  obtain ⟨cc₁, C₁, hcc₁_Q, hC₁_nn, huntr⟩ := gw_rosc_band_untrunc prob Q
  obtain ⟨cc₂, C₂, hdual_bd⟩ := hdual
  apply fixedWeight_lowerPhase_of_comb prob Q
  refine ⟨max cc₁ cc₂, C₁ + max C₂ 0, fun c hc T g hwf hviol hT_hi N R hgood hR => ?_⟩
  have hc₁ : cc₁ ≤ c := (le_max_left _ _).trans hc
  have hc₂ : cc₂ ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by
    have := Q.hcQ_10000; linarith only [this, hcc₁_Q, hc₁]
  have hR0 : 0 < R := lt_of_lt_of_le (by
    unfold lowerRmin; have := gwJointC1_pos prob Q; positivity) hR.1
  have hη_nn : 0 ≤ lowerEta prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R := by
    unfold lowerEta
    refine intervalIntegral.integral_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) fun θ _ =>
      div_nonneg (mul_nonneg hR0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le
  have h1 := huntr hc₁ hwf hviol hT_hi hgood hR
  have h2 := hdual_bd c hc₂ T g hwf hviol hT_hi
  set lhs := lowerPNodes N (lowerH prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R) +
    prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
    lowerBand prob (GoutWA prob.w (nullAmp prob))
      (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) c R g
  set Y2 := 2 * ((prob.cardyNorm (c / 12) g)⁻¹ *
    ∫ t in Ioi (virasoroDeltaChart c 0),
      g t * prob.cardyV (c / 12) t *
        lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))
  have htri : |lhs| ≤ |lhs - Y2| + |Y2| := by
    have heq : lhs = (lhs - Y2) + Y2 := by ring
    conv_lhs => rw [heq]
    exact abs_add_le (lhs - Y2) Y2
  have h2' : |Y2| ≤ max C₂ 0 * c ^ (-(4 / 3 : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hc0.le _))
  have hC2_eta : 0 ≤ max C₂ 0 * (c⁻¹ * lowerEta prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R) :=
    mul_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr hc0.le) hη_nn)
  rw [Real.rpow_neg_one]
  linarith only [htri, h1, h2', hC2_eta]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_taper_truncation_bound_of_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_taper_truncation_bound_of_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_taper_truncation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_taper_truncation_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_slit_phase_window_bound_of_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_slit_phase_window_bound_of_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_slit_phase_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_slit_phase_window_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_slit_phase_weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_slit_phase_weighted_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_rosc_band_untrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_rosc_band_untrunc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerPhase_of_dual_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeight_lowerPhase_of_dual_pairing

end

end FormalResearch.ModularBootstrap.FiveTerm
