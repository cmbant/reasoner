module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Lobe

/-!
# `E'` Slit-Weight Variation Bound (`LowerCombinedDualR2Eprime`)

Generalises the `E' = ∫ dm (ω - ω_*) s_c = O(c^{-1/3})` error estimate (`cts:rosc-uncond`,
`cts:dual-id`, `ctu:five` lower half) over any `(prob : FixedWeightProblem)` and
`pd : BoasPhaseData Gout`, instantiates at `GoutWA prob.w (nullAmp prob)` via `gwBoasPhaseData`,
and re-derives every Virasoro declaration verbatim:

* `sqrt_gt_xiStar`, `lowerSc_abs_le_one_gen`, `lowerSc_abs_le_one`;
* `fixedWeight_dual_Eprime_bound`, `gw_dual_Eprime_bound`, `dual_Eprime_bound`.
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

noncomputable section

/-- `x(t) = √(3t/c) > ξ_*` for `t > Δ_c(0)`. -/
lemma sqrt_gt_xiStar {c t : ℝ} (hc : 0 < c) (ht : virasoroDeltaChart c 0 < t) :
    xiStar < √(3 * t / c) := by
  have hxi := xiStar_pos
  rw [virasoroDelta0_eq] at ht
  rw [← Real.sqrt_sq hxi.le]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [lt_div_iff₀ hc]; linarith only [ht]

/-- `|lowerSc Gout c (√(3t/c))| ≤ 1` for `t > Δ_c(0)` and any outer function `Gout`. -/
lemma lowerSc_abs_le_one_gen (Gout : ℂ → ℂ) {c t : ℝ} (hc : 10000 ≤ c)
    (ht : virasoroDeltaChart c 0 < t) :
    |lowerSc Gout c (√(3 * t / c))| ≤ 1 := by
  have hc0 : 0 < c := by linarith only [hc]
  have hx_gt := sqrt_gt_xiStar hc0 ht
  have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) hx_gt
  have hsin := Real.abs_sin_le_one (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
    2 * π * c * cumulN (√(3 * t / c)))
  unfold lowerSc
  rw [abs_mul, abs_of_nonneg hW.1]
  calc lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) * |Real.sin _| ≤ 1 * 1 :=
        mul_le_mul hW.2 hsin (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `|s_c| ≤ 1` for `t > Δ_c(0)`. -/
lemma lowerSc_abs_le_one {c t : ℝ} (hc : 10000 ≤ c) (ht : virasoroDeltaChart c 0 < t) :
    |lowerSc Gout c (√(3 * t / c))| ≤ 1 :=
  lowerSc_abs_le_one_gen Gout hc ht

/-- General fixed-weight `E' = ∫ dm (ω^{(w,Q)} - ω^{(w,Q)}_*) s_c = O(c^{-1/3})` bound from the
far-mass and first-moment bounds (`cts:rosc-uncond`, `cts:dual-id`, `ctu:five` lower half). -/
lemma fixedWeight_dual_Eprime_bound (prob : FixedWeightProblem) {Gout : ℂ → ℂ}
    (pd : BoasPhaseData Gout) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ {c T : ℝ} {g : ℝ → ℝ} {ρ' K : ℝ},
      10000 ≤ c → prob.totalShift ≤ c / 12 →
      prob.IsWeaklyFeasible (c / 12) T g →
      -(virasoroAC c ^ 2) ≤ ρ' → ρ' ≤ 0 → 0 ≤ K →
      ∫ t in Ioi (virasoroDeltaChart c ρ'), |fixedWeightDm prob c g t| ≤ K * c ^ (-(1 / 3 : ℝ)) →
      ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c ρ'),
          |fixedWeightDm prob c g t| * |virasoroUT c t| ≤ K * c ^ (1 / 3 : ℝ) →
        IntegrableOn (fun t => fixedWeightDm prob c g t *
            ((gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) *
              lowerSc Gout c (√(3 * t / c))))
          (Ioi (virasoroDeltaChart c 0)) ∧
        |∫ t in Ioi (virasoroDeltaChart c 0), fixedWeightDm prob c g t *
            ((gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) *
              lowerSc Gout c (√(3 * t / c)))| ≤
          Ce * K * c ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨L, hL, hlip⟩ := fixedWeight_omega_lip prob
  obtain ⟨M, hM, hbdd⟩ := fixedWeight_omega_bdd prob
  obtain ⟨Cx, hCx, hxt⟩ := xt_sub_xi_le
  refine ⟨L * Cx + 2 * M, by positivity, fun {c T g ρ' K} hc hS hwf hρA hρ0 hK hfar hmom => ?_⟩
  have hc0 : 0 < c := by linarith only [hc]
  have hxi := xiStar_pos
  have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  have hsA := virasoroDeltaChart_strictAnti hc0
  set t0 : ℝ := virasoroDeltaChart c 0 with ht0_def
  set tm : ℝ := virasoroDeltaChart c ρ' with htm_def
  have ht0_pos : 0 < t0 := virasoroDeltaChart_pos hc0 (by rw [abs_zero]; exact hA2_nn)
  have ht0_tm : t0 ≤ tm :=
    hsA.antitoneOn ⟨hρA, hρ0.trans hA2_nn⟩ ⟨by linarith only [hA2_nn], hA2_nn⟩ hρ0
  set F : ℝ → ℝ := fun t => (gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) *
    lowerSc Gout c (√(3 * t / c)) with hF_def
  have hωc : ContinuousOn (fun t : ℝ => gwOmega prob (√(3 * t / c))) (Ioi t0) := by
    refine (continuousOn_gwOmega prob).comp (by fun_prop : Continuous fun t : ℝ => √(3 * t / c)).continuousOn
      (fun t ht => ?_)
    have : 0 < t := ht0_pos.trans ht
    exact Real.sqrt_pos.2 (by positivity)
  have hFc : ContinuousOn F (Ioi t0) :=
    (hωc.sub continuousOn_const).mul (continuousOn_lowerSc_Ioi_delta0_gen pd hc)
  have hFb : ∀ t ∈ Ioi t0, |F t| ≤ 2 * M := by
    intro t ht
    have hx := sqrt_gt_xiStar hc0 ht
    have hx2 : xiStar / 2 ≤ √(3 * t / c) := by linarith only [hx, hxi]
    have h1 := hbdd hx2
    have h2 := hbdd (by linarith only [hxi] : xiStar / 2 ≤ xiStar)
    have h3 := lowerSc_abs_le_one_gen Gout hc ht
    show |(gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) * lowerSc Gout c (√(3 * t / c))| ≤ 2 * M
    rw [abs_mul]
    have h4 : |gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar| ≤ 2 * M := by
      refine (abs_sub _ _).trans ?_; linarith only [h1, h2]
    calc _ ≤ (2 * M) * 1 := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
      _ = 2 * M := mul_one _
  have hint : IntegrableOn (fun t => fixedWeightDm prob c g t * F t) (Ioi t0) :=
    fixedWeightDm_int_mul prob hS hwf ht0_pos.le hFc hFb
  have hsplit : ∫ t in Ioi t0, fixedWeightDm prob c g t * F t =
      (∫ t in Ioc t0 tm, fixedWeightDm prob c g t * F t) + ∫ t in Ioi tm, fixedWeightDm prob c g t * F t := by
    rw [← Ioc_union_Ioi_eq_Ioi ht0_tm]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
      (hint.mono_set (Ioi_subset_Ioi ht0_tm))
  have hdm_cont : ContinuousOn (fixedWeightDm prob c g) (Ici 0) := fixedWeightDm_cont prob hwf
  -- outer piece
  have hout : |∫ t in Ioi tm, fixedWeightDm prob c g t * F t| ≤ (2 * M) * (K * c ^ (-(1 / 3 : ℝ))) := by
    have habs : IntegrableOn (fun t => |fixedWeightDm prob c g t|) (Ioi tm) :=
      (fixedWeightDm_abs_int prob hS hwf).mono_set (Ioi_subset_Ioi (ht0_pos.le.trans ht0_tm))
    have h1 : ‖∫ t in Ioi tm, fixedWeightDm prob c g t * F t‖ ≤
        ∫ t in Ioi tm, (2 * M) * |fixedWeightDm prob c g t| :=
      norm_integral_le_of_norm_le (habs.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * M)]
          exact mul_le_mul_of_nonneg_left (hFb t (lt_of_le_of_lt ht0_tm ht)) (abs_nonneg _))))
    rw [← Real.norm_eq_abs]
    refine h1.trans ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hfar (by positivity)
  -- window piece
  have hwin : |∫ t in Ioc t0 tm, fixedWeightDm prob c g t * F t| ≤ L * Cx * (K * c ^ (-(1 / 3 : ℝ))) := by
    have hũ_cont : ContinuousOn (virasoroUT c) (Icc t0 tm) :=
      virasoroUT_continuousOn_band hc0 (a := ρ') (b := 0) hρ0 hρA hA2_nn
    have hint_prod : IntegrableOn (fun t => |fixedWeightDm prob c g t| * |virasoroUT c t|) (Ioc t0 tm) := by
      have hcont : ContinuousOn (fun t => |fixedWeightDm prob c g t| * |virasoroUT c t|) (Icc t0 tm) :=
        ((hdm_cont.mono (fun t (ht : t ∈ Icc t0 tm) => (ht0_pos.le.trans ht.1 : 0 ≤ t))).abs).mul hũ_cont.abs
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hpt : ∀ t ∈ Ioc t0 tm, ‖fixedWeightDm prob c g t * F t‖ ≤
        (L * Cx * c ^ (-(2 / 3 : ℝ))) * (|fixedWeightDm prob c g t| * |virasoroUT c t|) := by
      intro t ht
      have hx := sqrt_gt_xiStar hc0 ht.1
      have h1 := hlip hx.le
      have h2 := hxt hc0 (Rb := -ρ') (by linarith only [hρ0]) (by linarith only [hρA]) ht.1.le
        (by rw [neg_neg]; exact ht.2)
      have h3 := lowerSc_abs_le_one_gen Gout hc ht.1
      rw [Real.norm_eq_abs, abs_mul]
      show |fixedWeightDm prob c g t| * |(gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) *
        lowerSc Gout c (√(3 * t / c))| ≤ _
      rw [abs_mul]
      have h4 : |gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar| ≤
          L * Cx * c ^ (-(2 / 3 : ℝ)) * |virasoroUT c t| :=
        h1.trans (by nlinarith only [h2, hL])
      calc |fixedWeightDm prob c g t| * (|gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar| *
            |lowerSc Gout c (√(3 * t / c))|)
          ≤ |fixedWeightDm prob c g t| * (L * Cx * c ^ (-(2 / 3 : ℝ)) * |virasoroUT c t| * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = _ := by ring
    have h1 : ‖∫ t in Ioc t0 tm, fixedWeightDm prob c g t * F t‖ ≤
        ∫ t in Ioc t0 tm, (L * Cx * c ^ (-(2 / 3 : ℝ))) * (|fixedWeightDm prob c g t| * |virasoroUT c t|) :=
      norm_integral_le_of_norm_le (hint_prod.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hpt))
    rw [← Real.norm_eq_abs]
    refine h1.trans ?_
    rw [MeasureTheory.integral_const_mul]
    have hpow : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc L * Cx * c ^ (-(2 / 3 : ℝ)) * ∫ t in Ioc t0 tm, |fixedWeightDm prob c g t| * |virasoroUT c t|
        ≤ L * Cx * c ^ (-(2 / 3 : ℝ)) * (K * c ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = L * Cx * (K * (c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ))) := by ring
      _ = L * Cx * (K * c ^ (-(1 / 3 : ℝ))) := by rw [hpow]
  refine ⟨hint, ?_⟩
  rw [hsplit]
  calc _ ≤ |∫ t in Ioc t0 tm, fixedWeightDm prob c g t * F t| +
          |∫ t in Ioi tm, fixedWeightDm prob c g t * F t| := abs_add_le _ _
    _ ≤ L * Cx * (K * c ^ (-(1 / 3 : ℝ))) + (2 * M) * (K * c ^ (-(1 / 3 : ℝ))) := add_le_add hwin hout
    _ = (L * Cx + 2 * M) * K * c ^ (-(1 / 3 : ℝ)) := by ring

/-- Instantiation of `fixedWeight_dual_Eprime_bound` at `GoutWA prob.w (nullAmp prob)` via
`gwBoasPhaseData prob` (`ctu:five` lower half). -/
lemma gw_dual_Eprime_bound (prob : FixedWeightProblem) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ {c T : ℝ} {g : ℝ → ℝ} {ρ' K : ℝ},
      10000 ≤ c → prob.totalShift ≤ c / 12 →
      prob.IsWeaklyFeasible (c / 12) T g →
      -(virasoroAC c ^ 2) ≤ ρ' → ρ' ≤ 0 → 0 ≤ K →
      ∫ t in Ioi (virasoroDeltaChart c ρ'), |fixedWeightDm prob c g t| ≤ K * c ^ (-(1 / 3 : ℝ)) →
      ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c ρ'),
          |fixedWeightDm prob c g t| * |virasoroUT c t| ≤ K * c ^ (1 / 3 : ℝ) →
        IntegrableOn (fun t => fixedWeightDm prob c g t *
            ((gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) *
              lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))))
          (Ioi (virasoroDeltaChart c 0)) ∧
        |∫ t in Ioi (virasoroDeltaChart c 0), fixedWeightDm prob c g t *
            ((gwOmega prob (√(3 * t / c)) - gwOmega prob xiStar) *
              lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
          Ce * K * c ^ (-(1 / 3 : ℝ)) :=
  fixedWeight_dual_Eprime_bound prob (gwBoasPhaseData prob)

/-- `E' = ∫ dm (ω - ω_*) s_c = O(c^{-1/3})` from the far-mass and first-moment bounds
(re-derived from `fixedWeight_dual_Eprime_bound virasoroProblem virasoroBoasPhaseData`). -/
lemma dual_Eprime_bound :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ {c T : ℝ} {g : ℝ → ℝ} {ρ' K : ℝ}, 10000 ≤ c →
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
      -(virasoroAC c ^ 2) ≤ ρ' → ρ' ≤ 0 → 0 ≤ K →
      ∫ t in Ioi (virasoroDeltaChart c ρ'), |virasoroDm c g t| ≤ K * c ^ (-(1 / 3 : ℝ)) →
      ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c ρ'),
          |virasoroDm c g t| * |virasoroUT c t| ≤ K * c ^ (1 / 3 : ℝ) →
        IntegrableOn (fun t => virasoroDm c g t *
            ((virasoroOmega (√(3 * t / c)) - virasoroOmega xiStar) * lowerSc Gout c (√(3 * t / c))))
          (Ioi (virasoroDeltaChart c 0)) ∧
        |∫ t in Ioi (virasoroDeltaChart c 0), virasoroDm c g t *
            ((virasoroOmega (√(3 * t / c)) - virasoroOmega xiStar) * lowerSc Gout c (√(3 * t / c)))| ≤
          Ce * K * c ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Ce, hCe, hspec⟩ := fixedWeight_dual_Eprime_bound virasoroProblem virasoroBoasPhaseData
  refine ⟨Ce, hCe, fun {c T g ρ' K} hc hwf hρA hρ0 hK hfar hmom => ?_⟩
  obtain ⟨hint, hbd⟩ := hspec hc (virasoroDm_shift hc) hwf hρA hρ0 hK hfar hmom
  have hfun : (fun t => virasoroDm c g t *
        ((virasoroOmega (√(3 * t / c)) - virasoroOmega xiStar) * lowerSc Gout c (√(3 * t / c)))) =
      (fun t => fixedWeightDm virasoroProblem c g t *
        ((gwOmega virasoroProblem (√(3 * t / c)) - gwOmega virasoroProblem xiStar) *
          lowerSc Gout c (√(3 * t / c)))) := by
    funext t
    rw [gwOmega_virasoroProblem, gwOmega_virasoroProblem]; rfl
  rw [hfun]
  exact ⟨hint, hbd⟩

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_Eprime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_Eprime_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_dual_Eprime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gw_dual_Eprime_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.dual_Eprime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.dual_Eprime_bound
