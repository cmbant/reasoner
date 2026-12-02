/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpAsympWinAux
public import FormalResearch.SignUncertainty.FctTotSplit
public import FormalResearch.SignUncertainty.FctTotSplitK
public import FormalResearch.SignUncertainty.FctBumpDecomp
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctSplittingLogLog

/-!
# Airy-window physical positivity (`fct:physical-positive` (i))

Proves `fct_physical_win_pos`: for any `K4 ≥ 1`, cutoff `χ` (`IsCutoff χ`), and floor constant
`Kfl ≥ 1` satisfying the floor lower bound of `normDensity_ctWfl_floor`, one can fix `K0_win > 0`
(depending only on `K4` and `cfl`, independent of `K1` and `Kd`) such that for all `K0 ≥ K0_win`,
`K1 ≥ 0`, `Kd > 0`, and sufficiently large `c`, the total witness density
`normDensity (ctWtot ...) c (Δ / c)` is nonnegative on the fixed Airy window
`Δ ≥ T₁ + (2 Kd / β₁) c^{-3/4}`, `L := log(π² Δ / c) ≤ 1000 c^{-2/3}`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Local Lipschitz bound for `ceG1 (airyZero 1)` on `[-M, M]` (`|airyZero 1| ≤ M`). -/
private lemma ceG1_lipschitzOn {M : ℝ} (hM : |airyZero 1| ≤ M) :
    ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ {u w : ℝ}, |u| ≤ M → |w| ≤ M →
      |ceG1 (airyZero 1) u - ceG1 (airyZero 1) w| ≤ L_g * |u - w| := by
  have h1 : ContinuousOn airyAi' (Icc (-M) M) := continuous_airyAi'.continuousOn
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  let B1' : ℝ := max B1 0
  have h2 : ContinuousOn (fun x : ℝ => x * airyAi x) (Icc (-M) M) :=
    (continuous_id.mul continuous_airyAi).continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  let B2' : ℝ := max B2 0
  refine ⟨2 * B1' * B2', by positivity, fun {u w} hu hw => ?_⟩
  let D : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, airyAi' (airyZero 1 + t * (x - airyZero 1))
  have hD_cont : ∀ x : ℝ, Continuous (fun t : ℝ => airyAi' (airyZero 1 + t * (x - airyZero 1))) := fun x =>
    continuous_airyAi'.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hD_eq : ∀ x : ℝ, D x = dslope airyAi (airyZero 1) x := fun x => by
    rcases eq_or_ne x (airyZero 1) with rfl | hne
    · simp only [D, sub_self, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, one_mul, dslope_same, (hasDerivAt_airyAi _).deriv]
    · have hφ : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => airyAi (airyZero 1 + s * (x - airyZero 1)))
            ((x - airyZero 1) * airyAi' (airyZero 1 + t * (x - airyZero 1))) t := fun t _ => by
        have ha : HasDerivAt (fun s : ℝ => airyZero 1 + s * (x - airyZero 1)) (x - airyZero 1) t :=
          (((hasDerivAt_id t).mul_const (x - airyZero 1)).const_add (airyZero 1)).congr_deriv (by ring)
        exact ((hasDerivAt_airyAi _).comp t ha).congr_deriv (by ring)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
        (((hD_cont x).const_mul (x - airyZero 1)).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_const_mul] at hint
      have h0 : airyAi (airyZero 1 + (0 : ℝ) * (x - airyZero 1)) = 0 := by
        simp [airyAi_airyZero]
      have h1' : airyAi (airyZero 1 + (1 : ℝ) * (x - airyZero 1)) = airyAi x := by simp
      rw [h1', h0, sub_zero] at hint
      have hne' : x - airyZero 1 ≠ 0 := sub_ne_zero.mpr hne
      have hD_val : D x = airyAi x / (x - airyZero 1) := by
        dsimp only [D]
        field_simp [hne']; linarith [hint]
      rw [hD_val, dslope_of_ne _ hne, slope_def_field, airyAi_airyZero, sub_zero]
  have hmem : ∀ {x : ℝ}, |x| ≤ M → ∀ t ∈ Icc (0 : ℝ) 1,
      airyZero 1 + t * (x - airyZero 1) ∈ Icc (-M) M := fun {x} hx t ht => by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have heq : airyZero 1 + t * (x - airyZero 1) = (1 - t) * airyZero 1 + t * x := by ring
    rw [heq]
    have ha := abs_le.mp hM
    have hx' := abs_le.mp hx
    constructor <;> nlinarith only [ht0, ht1, ha.1, ha.2, hx'.1, hx'.2]
  have hD_bd : ∀ {x : ℝ}, |x| ≤ M → |D x| ≤ B1' := fun {x} hx => by
    have hib := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B1') fun t ht => by
        rw [uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
        have hx' := hB1 _ (hmem hx t ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs] at hx' ⊢
        exact hx'.trans (le_max_left B1 0)
    simpa [D, Real.norm_eq_abs] using hib
  have hD_diff : |D u - D w| ≤ B2' * |u - w| := by
    have hsub : D u - D w = ∫ t in (0 : ℝ)..1,
        (airyAi' (airyZero 1 + t * (u - airyZero 1)) - airyAi' (airyZero 1 + t * (w - airyZero 1))) := by
      dsimp only [D]
      rw [intervalIntegral.integral_sub ((hD_cont u).intervalIntegrable 0 1)
        ((hD_cont w).intervalIntegrable 0 1)]
    rw [hsub]
    have hib := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B2' * |u - w|) fun t ht => by
        rw [uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
        set x1 := airyZero 1 + t * (w - airyZero 1)
        set x2 := airyZero 1 + t * (u - airyZero 1)
        have hx1M := hmem hw t ⟨ht.1.le, ht.2⟩
        have hx2M := hmem hu t ⟨ht.1.le, ht.2⟩
        have hsub_mem : uIcc x1 x2 ⊆ Icc (-M) M := fun z hz => by
          rw [Set.mem_uIcc] at hz
          rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
          · exact ⟨hx1M.1.trans hz1, hz2.trans hx2M.2⟩
          · exact ⟨hx2M.1.trans hz1, hz2.trans hx1M.2⟩
        have hmvt := (convex_uIcc x1 x2).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ => (hasDerivAt_airyAi' z).hasDerivWithinAt)
          (fun z hz => by
            have hz' := hB2 z (hsub_mem hz)
            rw [Real.norm_eq_abs] at hz' ⊢
            exact hz'.trans (le_max_left B2 0))
          right_mem_uIcc left_mem_uIcc
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x1 x2] at hmvt
        have hdx : x2 - x1 = t * (u - w) := by dsimp [x1, x2]; ring
        rw [hdx, abs_mul, abs_of_nonneg ht.1.le] at hmvt
        rw [Real.norm_eq_abs, abs_sub_comm (airyAi' x2) (airyAi' x1)]
        calc |airyAi' x1 - airyAi' x2| ≤ B2' * (t * |u - w|) := hmvt
          _ ≤ B2' * (1 * |u - w|) := by gcongr; exact ht.2
          _ = B2' * |u - w| := by ring
    simpa [Real.norm_eq_abs] using hib
  have hce : ceG1 (airyZero 1) u - ceG1 (airyZero 1) w = (D u + D w) * (D u - D w) := by
    unfold ceG1
    rw [← hD_eq u, ← hD_eq w]
    ring
  rw [hce, abs_mul]
  have hsum : |D u + D w| ≤ 2 * B1' := by
    calc |D u + D w| ≤ |D u| + |D w| := abs_add_le _ _
      _ ≤ B1' + B1' := add_le_add (hD_bd hu) (hD_bd hw)
      _ = 2 * B1' := by ring
  calc |D u + D w| * |D u - D w| ≤ (2 * B1') * (B2' * |u - w|) :=
        mul_le_mul hsum hD_diff (abs_nonneg _) (by positivity)
    _ = (2 * B1' * B2') * |u - w| := by ring

/-- Kind-indexed: positivity of `fctWarpL1K kind h ε c` for sufficiently large `c`. -/
lemma fctWarpL1_pos_eventuallyK (kind : StripKernelChoice) {K4 : ℝ} (_hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK kind K4) :
    ∃ c₀ : ℝ, 100 ≤ c₀ ∧ ∀ {ε c : ℝ}, kindEps kind ε → c₀ ≤ c → 0 < fctWarpL1K kind h ε c := by
  obtain ⟨Cz, cz, hzw⟩ := fctWarpZeroK_of_solve kind h
  let C_rem : ℝ := |Cz| + |ctKappa 1| + |ctKappa (-1)| + |ctC1Langer| + |ctD2star 1| + |ctD2star (-1)|
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (100 : ℝ) ≤ c ∧ cz ≤ c ∧ C_rem < airyOrderCoeff * c ^ (1 / 3 : ℝ) := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _) ?_)
    have hinf : Tendsto (fun c : ℝ => airyOrderCoeff * c ^ (1 / 3 : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop airyOrderCoeff_pos (tendsto_rpow_atTop (by norm_num))
    exact hinf.eventually_gt_atTop C_rem
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 100 c₀, le_max_left _ _, fun {ε c} hε hc => ?_⟩
  obtain ⟨hc100, hcz, hrem⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc100]
  have hc1 : 1 ≤ c := by linarith only [hc100]
  have hT1_err := (hzw ε c hε hcz).1
  have hT1_lo : ctDelta5 ε c - |Cz| * c⁻¹ ≤ fctWarpT1K kind h ε c := by
    have h1 := (abs_le.mp hT1_err).1
    have h2 : Cz * c⁻¹ ≤ |Cz| * c⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hc0.le)
    linarith only [h1, h2]
  have hinv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hc13_1 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hc23_1 : c ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hk : |ctKappa ε| ≤ |ctKappa 1| + |ctKappa (-1)| := by
    rcases kindEps_disj kind hε with rfl | rfl <;> linarith [abs_nonneg (ctKappa 1), abs_nonneg (ctKappa (-1))]
  have hd : |ctD2star ε| ≤ |ctD2star 1| + |ctD2star (-1)| := by
    rcases kindEps_disj kind hε with rfl | rfl <;> linarith [abs_nonneg (ctD2star 1), abs_nonneg (ctD2star (-1))]
  have hT1_gt : c / π ^ 2 < fctWarpT1K kind h ε c := by
    unfold ctDelta5 at hT1_lo
    have b1 : |Cz| * c⁻¹ ≤ |Cz| := mul_le_of_le_one_right (abs_nonneg _) hinv1
    have b2 : -ctKappa ε ≤ |ctKappa ε| := neg_le_abs _
    have b3 : -(ctC1Langer * c ^ (-(1 / 3 : ℝ))) ≤ |ctC1Langer| := by
      have := neg_le_abs (ctC1Langer * c ^ (-(1 / 3 : ℝ)))
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc0 _)] at this
      exact this.trans (mul_le_of_le_one_right (abs_nonneg _) hc13_1)
    have b4 : -(ctD2star ε * c ^ (-(2 / 3 : ℝ))) ≤ |ctD2star ε| := by
      have := neg_le_abs (ctD2star ε * c ^ (-(2 / 3 : ℝ)))
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc0 _)] at this
      exact this.trans (mul_le_of_le_one_right (abs_nonneg _) hc23_1)
    dsimp only [C_rem] at hrem
    linarith only [hT1_lo, hrem, b1, b2, b3, b4, hk, hd]
  have hL1_eq := physL1_fctWarpT1K kind h (ε := ε) hc0
  rw [← hL1_eq]
  exact Real.log_pos (by
    rw [one_lt_div (by positivity)]
    have hpi : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    calc c = (c / π ^ 2) * π ^ 2 := by field_simp [hpi.ne']
      _ < fctWarpT1K kind h ε c * π ^ 2 := by gcongr
      _ = π ^ 2 * fctWarpT1K kind h ε c := by ring)

/-- **Window core of `fct:physical-positive` (i), kind-indexed**: with the `g₁` window bound `hg1win` for
`ctWg1K kind` as input, on `Δ ≥ T₁ + (2 K_d / β₁) c^{-3/4}`, `L = log(π² Δ / c) ≤ S_w c^{-2/3}` the warp density
minus `d ≤ K_d c^{-13/12}` times the `g₁` density is at least `-(C_win + 1) c^{-4/3} + c^{-2}`; also `0 < L`,
`0 < hbS ≤ S_w/9`, `L = π² c^{-2/3} hbS`.  No admissibility is needed (densities only).  Proved; used by the star window headline
`fct_physical_win_pos` and the Cohn--Elkies `-h_c` window. -/
theorem win_warp_g1_lowerK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) {Sw : ℝ} (hSw1 : 1 ≤ Sw)
    (hg1win : ∃ c_g1 C_g1 : ℝ, 64 ≤ c_g1 ∧ 0 < C_g1 ∧ ∀ {ε c ξ : ℝ}, kindEps kind ε → c_g1 ≤ c → 0 < ξ →
      |hbS c ξ| ≤ Sw →
      |normDensity (ctWg1K kind ε c) c ξ -
          ceK / ceCs * ceG1 (Special.airyZero 1)
            (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / Real.pi ^ 2) * liftEps c)| ≤
        C_g1 * c ^ (-(2 / 3 : ℝ))) :
    ∃ C_win : ℝ, 0 ≤ C_win ∧ ∀ {Kd : ℝ}, 0 < Kd →
      ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c Δ d : ℝ}, kindEps kind ε → c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        fctWarpT1K kind h ε c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
        Real.log (π ^ 2 * Δ / c) ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
        0 < Δ ∧ fctWarpL1K kind h ε c < Real.log (π ^ 2 * Δ / c) ∧ 0 < Real.log (π ^ 2 * Δ / c) ∧
          0 < hbS c (Δ / c) ∧ hbS c (Δ / c) ≤ Sw / 9 ∧
          Real.log (π ^ 2 * Δ / c) = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c (Δ / c) ∧
          -((C_win + 1) * c ^ (-(4 / 3 : ℝ))) + c ^ (-2 : ℝ) ≤
            normDensity (ctWwarpK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h)) ε c) c (Δ / c) -
              d * normDensity (ctWg1K kind ε c) c (Δ / c) := by
  obtain ⟨C_win, c_win, hCwin0, _, hwin⟩ := fct_warp_win_boundK kind hK4 h Sw hSw1
  obtain ⟨M_u, c_wg, hMu4, _, hwg⟩ := win_window_geom_propsK kind hK4 h hSw1
  obtain ⟨C_arg, c_arg, hCarg0, _, harg⟩ := win_arg_g1_sub_uhatK kind hK4 h Sw hSw1
  obtain ⟨c_g1, C_g1, _, hCg1_pos, hg1⟩ := hg1win
  obtain ⟨c_L1, _, hL1_pos⟩ := fctWarpL1_pos_eventuallyK kind hK4 h
  have hM_a1 : |airyZero 1| ≤ M_u + 1 := by
    have := airyZero_one
    rw [abs_of_neg (by linarith only [this.2])]
    linarith only [this.1, hMu4]
  obtain ⟨L_g1, hLg1_nn, hLg1⟩ := ceG1_lipschitzOn hM_a1
  refine ⟨C_win, hCwin0, fun {Kd} hKd => ?_⟩
  obtain ⟨c_vh, _, hvh⟩ := win_vhat_sub_a1_of_delta_geK kind hK4 h Sw hSw1 hKd
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ c_win ≤ c ∧ c_wg ≤ c ∧ c_arg ≤ c ∧ c_g1 ≤ c ∧ c_L1 ≤ c ∧ c_vh ≤ c ∧
      C_arg * c ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
      Kd * ((ceK / ceCs) * L_g1 * C_arg) * c ^ (-(1 / 4 : ℝ)) +
        Kd * C_g1 * c ^ (-(5 / 12 : ℝ)) + c ^ (-(2 / 3 : ℝ)) ≤ 1 := by
    simp only [eventually_and]
    refine ⟨eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
      eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _, ?_, ?_⟩
    · have ht0 : Tendsto (fun c : ℝ => C_arg * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C_arg
      exact ht0.eventually (Iic_mem_nhds zero_lt_one)
    · have t1 : Tendsto (fun c : ℝ =>
          Kd * ((ceK / ceCs) * L_g1 * C_arg) * c ^ (-(1 / 4 : ℝ)) +
          Kd * C_g1 * c ^ (-(5 / 12 : ℝ)) + c ^ (-(2 / 3 : ℝ))) atTop (𝓝 (0 + 0 + 0)) := by
        refine Tendsto.add (Tendsto.add ?_ ?_) (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3))
        · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
        · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).const_mul _
      rw [add_zero, add_zero] at t1
      exact t1.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 15000 c₀, le_max_left _ _, fun {ε c Δ d} hε hc hd0 hd1 hΔ hL_Sw => ?_⟩
  obtain ⟨hc15, hcwin, hcwg, hcarg, hcg1, hcL1, hcvh, hCarg1, hrem_bd⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hT1_pos : 0 < fctWarpT1K kind h ε c := by unfold fctWarpT1K; positivity
  have hgap_pos : 0 < 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    unfold hankelBeta1; positivity
  have hΔ_pos : 0 < Δ := by linarith only [hT1_pos, hgap_pos, hΔ]
  set ξ : ℝ := Δ / c
  have hξ_pos : 0 < ξ := div_pos hΔ_pos hc0
  set L : ℝ := Real.log (π ^ 2 * ξ)
  have hL_eq_Δ : L = Real.log (π ^ 2 * Δ / c) := by
    dsimp only [L, ξ]; congr 1; ring
  have hL_Sw' : L ≤ Sw * c ^ (-(2 / 3 : ℝ)) := by rw [hL_eq_Δ]; exact hL_Sw
  have hξ_eq : ξ = fctXi1 L := by
    unfold fctXi1
    dsimp only [L]
    rw [Real.exp_log (by positivity), show π ^ 2 * ξ / π ^ 2 = ξ by field_simp [Real.pi_pos.ne']]
  obtain ⟨hL1_lt, hv_diff⟩ := hvh hε hcvh hΔ hL_Sw
  rw [← hL_eq_Δ] at hL1_lt hv_diff
  have hL1_pos' : 0 < fctWarpL1K kind h ε c := hL1_pos hε hcL1
  have hL_pos : 0 < L := lt_trans hL1_pos' hL1_lt
  have hL_pos : 0 < L := lt_trans hL1_pos' hL1_lt
  -- Bounds on `hbS c ξ`
  have hL_hbS : L = π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
    have he := hb_L_eq (ξ := ξ) hc0
    unfold liftEps at he
    have hsq : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hsq] at he
    exact he
  have hhbS_pos : 0 < hbS c ξ := by
    have h1 : 0 < π ^ 2 * c ^ (-(2 / 3 : ℝ)) := by positivity
    nlinarith only [hL_pos, hL_hbS, h1]
  have hhbS_le : hbS c ξ ≤ Sw / 9 := by
    have hpi : (9 : ℝ) ≤ π ^ 2 := by
      have := Real.pi_gt_three; nlinarith only [this]
    have hc23_pos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have h1 : 9 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ ≤ π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ := by
      gcongr
    have h2 : 9 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ ≤ Sw * c ^ (-(2 / 3 : ℝ)) := by
      linarith only [h1, hL_hbS, hL_Sw']
    have h3 : 9 * hbS c ξ ≤ Sw := by
      rw [show 9 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ = (9 * hbS c ξ) * c ^ (-(2 / 3 : ℝ)) by ring] at h2
      exact (mul_le_mul_iff_left₀ hc23_pos).mp h2
    linarith only [h3]
  have hhbS_Sw : |hbS c ξ| ≤ Sw := by
    rw [abs_of_pos hhbS_pos]; linarith only [hhbS_le, hSw1]
  have hhbS_m1 : -(1 : ℝ) ≤ hbS c ξ := by linarith only [hhbS_pos]
  have hc43_pos : 0 < c ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  -- 2. Warp lower bound
  have hwarp_term := hwin hε hcwin hL1_lt hL_Sw'
  rw [← hξ_eq] at hwarp_term
  -- 3. `ctWg1` comparison and cancellation against `winAiryQuot`
  set û_L := winUhatK kind K4 ε c (fctWarpAlphaK kind h ε c) L
  set arg_g1 := -(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c
  have hû_M : |û_L| ≤ M_u := (hwg hε hcwg hL1_lt.le hL_Sw').hûL_M
  have harg_bd := harg hε hcarg hL1_lt.le hL_Sw'
  dsimp only at harg_bd
  rw [← hξ_eq] at harg_bd
  have harg_M : |arg_g1| ≤ M_u + 1 := by
    have h1 : |arg_g1 - û_L| ≤ 1 := harg_bd.trans (by
      calc C_arg * c ^ (-(1 / 2 : ℝ)) ≤ 1 := hCarg1)
    calc |arg_g1| = |(arg_g1 - û_L) + û_L| := by ring_nf
      _ ≤ |arg_g1 - û_L| + |û_L| := abs_add_le _ _
      _ ≤ 1 + M_u := add_le_add h1 hû_M
      _ = M_u + 1 := by ring
  have hû_M' : |û_L| ≤ M_u + 1 := hû_M.trans (by linarith)
  have hg1_lip : |ceG1 (airyZero 1) arg_g1 - ceG1 (airyZero 1) û_L| ≤ L_g1 * C_arg * c ^ (-(1 / 2 : ℝ)) :=
    (hLg1 harg_M hû_M').trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left harg_bd hLg1_nn)
  have hg1_win := hg1 hε hcg1 hξ_pos hhbS_Sw
  have hce_nn : 0 ≤ ceK / ceCs := div_nonneg ceK_pos.le ceCs_pos.le
  have hg1_ub : normDensity (ctWg1K kind ε c) c ξ ≤
      ceK / ceCs * ceG1 (airyZero 1) û_L + (ceK / ceCs * L_g1 * C_arg * c ^ (-(1 / 2 : ℝ)) + C_g1 * c ^ (-(2 / 3 : ℝ))) := by
    have h1 := (abs_le.mp hg1_win).2
    have h2 := (abs_le.mp hg1_lip).2
    have h3 : ceK / ceCs * ceG1 (airyZero 1) arg_g1 - ceK / ceCs * ceG1 (airyZero 1) û_L ≤
        ceK / ceCs * (L_g1 * C_arg * c ^ (-(1 / 2 : ℝ))) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left h2 hce_nn
    linarith only [h1, h3]
  have hc1312_nn : 0 ≤ Kd * c ^ (-(13 / 12 : ℝ)) := by positivity
  have hg1_scaled : -(d * normDensity (ctWg1K kind ε c) c ξ) ≥
      -(Kd * c ^ (-(13 / 12 : ℝ)) * (ceK / ceCs * ceG1 (airyZero 1) û_L)) -
      (Kd * ((ceK / ceCs) * L_g1 * C_arg) * c ^ (-(19 / 12 : ℝ)) + Kd * C_g1 * c ^ (-(7 / 4 : ℝ))) := by
    have hub_nn : 0 ≤ ceK / ceCs * ceG1 (airyZero 1) û_L +
        (ceK / ceCs * L_g1 * C_arg * c ^ (-(1 / 2 : ℝ)) + C_g1 * c ^ (-(2 / 3 : ℝ))) := by
      have hG : 0 ≤ ceG1 (airyZero 1) û_L := by unfold ceG1; positivity
      have := hCg1_pos
      positivity
    have hmul : d * normDensity (ctWg1K kind ε c) c ξ ≤ Kd * c ^ (-(13 / 12 : ℝ)) *
        (ceK / ceCs * ceG1 (airyZero 1) û_L +
          (ceK / ceCs * L_g1 * C_arg * c ^ (-(1 / 2 : ℝ)) + C_g1 * c ^ (-(2 / 3 : ℝ)))) :=
      (mul_le_mul_of_nonneg_left hg1_ub hd0).trans (mul_le_mul_of_nonneg_right hd1 hub_nn)
    have hc1912 : c ^ (-(13 / 12 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(19 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hc74 : c ^ (-(13 / 12 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have heq : Kd * c ^ (-(13 / 12 : ℝ)) * (ceK / ceCs * ceG1 (airyZero 1) û_L +
        (ceK / ceCs * L_g1 * C_arg * c ^ (-(1 / 2 : ℝ)) + C_g1 * c ^ (-(2 / 3 : ℝ)))) =
        Kd * c ^ (-(13 / 12 : ℝ)) * (ceK / ceCs * ceG1 (airyZero 1) û_L) +
        (Kd * ((ceK / ceCs) * L_g1 * C_arg) * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(1 / 2 : ℝ))) +
          Kd * C_g1 * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(2 / 3 : ℝ)))) := by ring
    rw [heq, hc1912, hc74] at hmul
    linarith only [hmul]
  have hcancel : 0 ≤ (3 / 4 : ℝ) * (ceK / ceCs) * winAiryQuot û_L -
      Kd * c ^ (-(13 / 12 : ℝ)) * (ceK / ceCs * ceG1 (airyZero 1) û_L) := by
    rw [← winAiryQuot_eq_ceG1_mul û_L]
    have hfac : (3 / 4 : ℝ) * (ceK / ceCs) * (ceG1 (airyZero 1) û_L * (airyZero 1 - û_L)) -
        Kd * c ^ (-(13 / 12 : ℝ)) * (ceK / ceCs * ceG1 (airyZero 1) û_L) =
        (ceK / ceCs) * ceG1 (airyZero 1) û_L * ((3 / 4 : ℝ) * (airyZero 1 - û_L) - Kd * c ^ (-(13 / 12 : ℝ))) := by
      ring
    rw [hfac]
    have hceG1_nn : 0 ≤ ceG1 (airyZero 1) û_L := by unfold ceG1; positivity
    have hdiff_nn : 0 ≤ (3 / 4 : ℝ) * (airyZero 1 - û_L) - Kd * c ^ (-(13 / 12 : ℝ)) := by
      linarith only [hv_diff, hc1312_nn]
    exact mul_nonneg (mul_nonneg hce_nn hceG1_nn) hdiff_nn
  -- 5. Combine error terms with `c^{-4/3}`
  have hrem_43 : Kd * ((ceK / ceCs) * L_g1 * C_arg) * c ^ (-(19 / 12 : ℝ)) +
      Kd * C_g1 * c ^ (-(7 / 4 : ℝ)) + c ^ (-2 : ℝ) ≤ c ^ (-(4 / 3 : ℝ)) := by
    have e1 : c ^ (-(19 / 12 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have e2 : c ^ (-(7 / 4 : ℝ)) = c ^ (-(5 / 12 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have e3 : c ^ (-2 : ℝ) = c ^ (-(2 / 3 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [e1, e2, e3]
    calc Kd * ((ceK / ceCs) * L_g1 * C_arg) * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(4 / 3 : ℝ))) +
          Kd * C_g1 * (c ^ (-(5 / 12 : ℝ)) * c ^ (-(4 / 3 : ℝ))) + c ^ (-(2 / 3 : ℝ)) * c ^ (-(4 / 3 : ℝ))
        = (Kd * ((ceK / ceCs) * L_g1 * C_arg) * c ^ (-(1 / 4 : ℝ)) +
            Kd * C_g1 * c ^ (-(5 / 12 : ℝ)) + c ^ (-(2 / 3 : ℝ))) * c ^ (-(4 / 3 : ℝ)) := by ring
      _ ≤ 1 * c ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hrem_bd hc43_pos.le
      _ = c ^ (-(4 / 3 : ℝ)) := one_mul _
  exact ⟨hΔ_pos, hL_eq_Δ ▸ hL1_lt, hL_eq_Δ ▸ hL_pos, hhbS_pos, hhbS_le, hL_eq_Δ ▸ hL_hbS, by linarith only [hwarp_term, hg1_scaled, hcancel, hrem_43]⟩

/-- **`fct:physical-positive` (i), Airy window, kind-indexed**: as `fct_physical_win_pos` for the kernel `kind`,
with the `g₁` window bound `hg1win` and the strip admissibility `hadm` of the warped seed and of `ctWg1K kind` as
hypotheses (proved for `H_*` in `fct_physical_win_pos` and for `H_CE` by `ctWg1K_ce_win_bound`,
`ctWwarpK_ce_admissible`, `ctWg1K_ce_admissible`); the bump normalisation `nf` is any function with `1/2 ≤ nf ≤ 2` (`fctNinvK kind h` by `fctNinvK_half_two`). -/
theorem fct_physical_win_posK (kind : StripKernelChoice) [KernelBandFacts kind] {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK kind K4)
    (nf : ℝ → ℝ → ℝ) (hnf : ∃ c₁ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₁ ≤ c → 1 / 2 ≤ nf ε c ∧ nf ε c ≤ 2) {Sw : ℝ} (hSw : 1000 ≤ Sw) {Kfl : ℝ} (hKfl : 1 ≤ Kfl)
    (hfl_floor : ∃ cfl c_fl : ℝ, 0 < cfl ∧ 8 ≤ c_fl ∧ ∀ ε c : ℝ, kindEps kind ε → c_fl ≤ c →
      ∀ ξ : ℝ, 0 < ξ → -(1 : ℝ) ≤ hbS c ξ →
        1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWfl Kfl ε c) c ξ)
    (hg1win : ∃ c_g1 C_g1 : ℝ, 64 ≤ c_g1 ∧ 0 < C_g1 ∧ ∀ {ε c ξ : ℝ}, kindEps kind ε → c_g1 ≤ c → 0 < ξ →
      |hbS c ξ| ≤ Sw →
      |normDensity (ctWg1K kind ε c) c ξ -
          ceK / ceCs * ceG1 (Special.airyZero 1)
            (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / Real.pi ^ 2) * liftEps c)| ≤
        C_g1 * c ^ (-(2 / 3 : ℝ)))
    (hadm : ∃ c₁ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₁ ≤ c →
      StripAdmissFullData (1 / 2) (ctWwarpK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h)) ε c) ∧
      StripAdmissFullData (1 / 2) (ctWg1K kind ε c)) :
    ∃ K0_win : ℝ, 0 < K0_win ∧ ∀ {K0 K1 Kd : ℝ}, K0_win ≤ K0 → 0 ≤ K1 → 0 < Kd →
      ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c Δ : ℝ}, kindEps kind ε → c₀ ≤ c →
        fctWarpT1K kind h ε c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
        Real.log (π ^ 2 * Δ / c) ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
        0 ≤ normDensity (ctWtotK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h))
          (fun ε c K1 => physBump χ (nf ε c) c (physDelta c) (physShift ε c) K1 K4
            (physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c)
            (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
          ε c Kfl K0 K1 Kd) c (Δ / c) := by
  obtain ⟨cfl, c_fl, hcfl_pos, hcfl8, hfl_bd⟩ := hfl_floor
  have hSw1 : (1 : ℝ) ≤ Sw := by linarith only [hSw]
  have h1Sw9 : (0 : ℝ) < 1 + Sw / 9 := by positivity
  let p_win : ℝ := 1 / 2 * cfl * (1 + Sw / 9) ^ (-(3 / 2 : ℝ))
  have hpwin_pos : 0 < p_win := by positivity
  obtain ⟨C_win, hCwin0, hcore⟩ := win_warp_g1_lowerK kind hK4 h hSw1 hg1win
  have hwz := fctWarpZeroK_of_solve kind h
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, _, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ := physBump_decompK kind hχ hK4 nf hwz hnf
  obtain ⟨c_wa, hcwa⟩ := hadm
  let K0_win : ℝ := (C_win + 1) / p_win + 1
  have hK0win_pos : 0 < K0_win := by positivity
  refine ⟨K0_win, hK0win_pos, fun {K0 K1 Kd} hK0 hK1 hKd => ?_⟩
  obtain ⟨c_core, hc_core15, hcore'⟩ := hcore hKd
  obtain ⟨c_bp, _, hbp⟩ := physBump_pretrans_boundK kind hχ hK4 nf hwz hnf K1 hK1
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ c_fl ≤ c ∧ c_core ≤ c ∧ c_d ≤ c ∧ c_wa ≤ c ∧ c_bp ≤ c ∧
      Sw * c ^ (-(1 / 6 : ℝ)) ≤ 3 / 4 * a₀ := by
    simp only [eventually_and]
    refine ⟨eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
      eventually_ge_atTop _, eventually_ge_atTop _, ?_⟩
    have ht0 : Tendsto (fun c : ℝ => Sw * c ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul Sw
    exact ht0.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 15000 c₀, le_max_left _ _, fun {ε c Δ} hε hc hΔ hL_Sw => ?_⟩
  obtain ⟨hc15, hcfl', hccore, hcd, hcwa', hcbp, hSw_a0⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hT1_pos : 0 < fctWarpT1K kind h ε c := by unfold fctWarpT1K; positivity
  have hgap_pos : 0 < 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    unfold hankelBeta1; positivity
  have hΔ_pos : 0 < Δ := by linarith only [hT1_pos, hgap_pos, hΔ]
  set ξ : ℝ := Δ / c
  have hξ_pos : 0 < ξ := div_pos hΔ_pos hc0
  set L : ℝ := Real.log (π ^ 2 * ξ)
  have hL_eq_Δ : L = Real.log (π ^ 2 * Δ / c) := by
    dsimp only [L, ξ]; congr 1; ring
  have hL_Sw' : L ≤ Sw * c ^ (-(2 / 3 : ℝ)) := by rw [hL_eq_Δ]; exact hL_Sw
  obtain ⟨-, hL1_lt, hL_pos', hhbS_pos, hhbS_le, -, hcore_ineq⟩ := hcore' hε hccore (by positivity) le_rfl hΔ hL_Sw
  have hL_pos : 0 < L := by rw [hL_eq_Δ]; exact hL_pos'
  have hL_pre : L ≤ 3 / 4 * physDelta c := by
    have hdec_c := (hdec K1 ε c hK1 hε hcd).1.1
    have h23 : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc L ≤ Sw * c ^ (-(2 / 3 : ℝ)) := hL_Sw'
      _ = (Sw * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [h23]; ring
      _ ≤ (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = 3 / 4 * (a₀ * c ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 3 / 4 * physDelta c := by gcongr
  -- Admissibility for `normDensity_ctWtot`
  let B := physBump χ (nf ε c) c (physDelta c) (physShift ε c) K1 K4
    (physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c)
    (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L)
  obtain ⟨hwa_c, hg1_adm⟩ := hcwa ε c hε hcwa'
  have hfl_adm : StripAdmissFullData (1 / 2) (ctWfl Kfl ε c) :=
    ctWfl_stripAdmissFull (by linarith only [hKfl]) ε (by linarith only [hcfl8, hcfl'])
  obtain ⟨⟨_, _, _, hδ0, _, hδ1', _, _, _, _, _⟩, _, _, _, _, _, _, _, hprof⟩ := hdec K1 ε c hK1 hε hcd
  have hM_nn : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
  have hb_adm : StripAdmissFullData (1 / 2) (ctWbump B ε c) :=
    ctWbump_stripAdmissFull ε hc0 hδ0 hδ1' le_rfl hM_nn hprof
  have hsplit := normDensity_ctWtotK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h))
    (fun ε c K1 => physBump χ (nf ε c) c (physDelta c) (physShift ε c) K1 K4
      (physOscDatum kind K4 (fctWarpT1K kind h) (fctWarpAlphaK kind h) ε c)
      (physF (physShift ε c) (physL1 (fctWarpT1K kind h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
    (K0 := K0) (Kd := Kd) hc1 hξ_pos hwa_c hg1_adm hfl_adm hb_adm
  have hhbS_Sw : |hbS c ξ| ≤ Sw := by
    rw [abs_of_pos hhbS_pos]; linarith only [hhbS_le, hSw1]
  have hhbS_m1 : -(1 : ℝ) ≤ hbS c ξ := by linarith only [hhbS_pos]
  -- 1. Floor lower bound
  have hfl_c := hfl_bd ε c hε hcfl' ξ hξ_pos hhbS_m1
  have hmax_le : 1 + max (hbS c ξ) 0 ≤ 1 + Sw / 9 := by
    rw [max_eq_left hhbS_pos.le]; linarith only [hhbS_le]
  have hmax_pos : 0 < 1 + max (hbS c ξ) 0 := by
    have : 0 ≤ max (hbS c ξ) 0 := le_max_right _ _
    linarith only [this]
  have hrpow_fl : (1 + Sw / 9) ^ (-(3 / 2 : ℝ)) ≤ (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hmax_pos hmax_le (by norm_num)
  have hpwin_le : p_win ≤ normDensity (ctWfl Kfl ε c) c ξ := by
    have : p_win ≤ 1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [p_win]; gcongr
    exact this.trans hfl_c
  have hc43_pos : 0 < c ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hK0_pos : 0 < K0 := lt_of_lt_of_le hK0win_pos hK0
  have hfl_term : (C_win + 1) * c ^ (-(4 / 3 : ℝ)) ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ := by
    have hK0p : C_win + 1 ≤ K0 * p_win := by
      have h1 : (C_win + 1) / p_win ≤ K0 := by linarith only [hK0]
      calc C_win + 1 = (C_win + 1) / p_win * p_win := by field_simp [hpwin_pos.ne']
        _ ≤ K0 * p_win := by gcongr
    calc (C_win + 1) * c ^ (-(4 / 3 : ℝ)) ≤ (K0 * p_win) * c ^ (-(4 / 3 : ℝ)) := by gcongr
      _ = K0 * c ^ (-(4 / 3 : ℝ)) * p_win := by ring
      _ ≤ K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ := by gcongr
  -- 4. Bump pre-transition bound
  have hbp_c := (hbp ε c ξ hε hcbp hξ_pos hL_pre).2
  have hbump_term : -(c ^ (-2 : ℝ)) ≤ normDensity (ctWbump B ε c) c ξ := (abs_le.mp hbp_c).1
  rw [hsplit]
  have hci : -((C_win + 1) * c ^ (-(4 / 3 : ℝ))) + c ^ (-2 : ℝ) ≤
      normDensity (ctWwarpK kind (fctPhiHatK kind h) (fctDcompK kind K4 (fctWarpAlphaK kind h)) ε c) c ξ -
        (Kd * c ^ (-(13 / 12 : ℝ))) * normDensity (ctWg1K kind ε c) c ξ := hcore_ineq
  linarith only [hfl_term, hci, hbump_term]


/-- The strip admissibility of the star warped seed and `ctWg1` needed by `fct_physical_win_posK`. -/
private lemma fct_win_adm_star {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ c₁ : ℝ, ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₁ ≤ c →
      StripAdmissFullData (1 / 2) (ctWwarpK StripKernelChoice.star (fctPhiHatK StripKernelChoice.star h)
        (fctDcompK StripKernelChoice.star K4 (fctWarpAlphaK StripKernelChoice.star h)) ε c) ∧
      StripAdmissFullData (1 / 2) (ctWg1K StripKernelChoice.star ε c) := by
  obtain ⟨c_T, hcT⟩ := seedT_scale_ne
  obtain ⟨C1w, cw, hwarp⟩ := fctWarpZero_of_solve h
  let hα_bd : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      |fctWarpAlpha h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨C1w, cw, fun ε c hε hc => (hwarp ε c hε hc).2⟩
  let hS : FctSplittingStmt (fctPhiHat h) := fctSplitting_uncond hK4 h
  let hfar := fctWarp_far_of_rest hK4 (fctDescent_uncond hK4 h)
  obtain ⟨c_wa, hcwa⟩ := fctWarp_admissible hK4 hα_bd hS hfar
  exact ⟨max (max c_wa c_T) 1, fun ε c hε hc => ⟨
    (hcwa ε c hε (((le_max_left _ _).trans (le_max_left _ _)).trans hc)).1,
    ctWg1_stripAdmissFull hε (by linarith only [hc, le_max_right (max c_wa c_T) 1])
      (fun δ hδ0 hδ1 => hcT c (((le_max_right _ _).trans (le_max_left _ _)).trans hc) δ hδ0 hδ1)⟩⟩

set_option maxHeartbeats 400000 in
/-- **`fct:physical-positive` (i), Airy window**: on `Δ ≥ T₁ + (2 K_d / β₁) c^{-3/4}` with
`L = log(π² Δ / c) ≤ Sw c^{-2/3}` (`Sw ≥ 1000`), we can choose `K₀_win > 0` depending only on
`K₄`, `Sw`, and `cfl` (independent of `K₁` and `K_d`) so that `0 ≤ normDensity (ctWtot ...) c (Δ / c)`
for all `K₀ ≥ K₀_win`, `K₁ ≥ 0`, `K_d > 0`, and sufficiently large `c`. -/
theorem fct_physical_win_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmt K4) {Sw : ℝ} (hSw : 1000 ≤ Sw) {Kfl : ℝ} (hKfl : 1 ≤ Kfl)
    (hfl_floor : ∃ cfl c_fl : ℝ, 0 < cfl ∧ 8 ≤ c_fl ∧ ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c_fl ≤ c →
      ∀ ξ : ℝ, 0 < ξ → -(1 : ℝ) ≤ hbS c ξ →
        1 / 2 * cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWfl Kfl ε c) c ξ) :
    ∃ K0_win : ℝ, 0 < K0_win ∧ ∀ {K0 K1 Kd : ℝ}, K0_win ≤ K0 → 0 ≤ K1 → 0 < Kd →
      ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c Δ : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        fctWarpT1 h ε c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
        Real.log (π ^ 2 * Δ / c) ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
        0 ≤ normDensity (ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
          (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
            (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
            (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
          ε c Kfl K0 K1 Kd) c (Δ / c) := by
  obtain ⟨c₁, hadm⟩ := fct_win_adm_star hK4 h
  have hnf : ∃ c₁ : ℝ, ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₁ ≤ c → 1 / 2 ≤ 1 / fctNc h ε c ∧ 1 / fctNc h ε c ≤ 2 := by
    obtain ⟨c₂, h2⟩ := fctNinvK_half_two StripKernelChoice.star (fctDescent_uncondK StripKernelChoice.star hK4 h)
    exact ⟨c₂, fun ε c hε hc => by
      have h3 := h2 ε c hε hc
      rw [fctNinvK_star] at h3
      exact h3⟩
  obtain ⟨K0w, hK0w, hres⟩ := fct_physical_win_posK StripKernelChoice.star hχ hK4 h (fun ε c => 1 / fctNc h ε c) hnf hSw hKfl hfl_floor
    (by obtain ⟨c, C, h1, h2, h3⟩ := ctWg1_win_bound Sw; exact ⟨c, C, h1, h2, h3⟩)
    ⟨c₁, hadm⟩
  refine ⟨K0w, hK0w, fun {K0 K1 Kd} h0 h1 h2 => ?_⟩
  obtain ⟨c₀, hc₀, hh⟩ := hres h0 h1 h2
  refine ⟨c₀, hc₀, fun {ε c Δ} hε hc hΔ hL => ?_⟩
  have := hh hε hc hΔ hL
  exact this

/-- info: 'FormalResearch.SignUncertainty.fct_physical_win_posK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_physical_win_posK

/-- info: 'FormalResearch.SignUncertainty.fct_physical_win_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_physical_win_pos

end FormalResearch.SignUncertainty
