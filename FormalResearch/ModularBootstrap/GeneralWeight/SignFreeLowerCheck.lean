module

public import FormalResearch.ModularBootstrap.FixedWeightBand.NearThresholdBootstrap
public import FormalResearch.ModularBootstrap.GeneralWeight.Main
public import FormalResearch.ModularBootstrap.Mixtures.O1
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasGeneralWeight
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedTrunc
public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualId
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Eprime
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedAssembly

/-!
# Non-Vacuity Check of the Sign-Free Lower Bootstrap Core at `w = 2, Q = 1` (`c₀* > 0`)

Instantiates the sign-free lower bootstrap core (`TwoEdgeBootstrap/BandFeedback.lean`,
`GeneralWeight/NearThresholdDerivBound.lean`, `FixedWeightBand/NearThresholdBootstrap.lean`)
together with `GeneralWeight.generalWeight_nodes_lower` (`GeneralWeight/NearThresholdC1.lean`)
at the concrete fixed-weight problem `w = 2, Q(q) = 1` (`pureSpin2Problem`, `m = 0`), where

  `c₀*(2, 1) = α_tip * (1 - 2 / π) > 0`

(`CFT/modular_bootstrap/paper/constant_term_universality.tex`, `ctu:main`, `ctu:c0`).

Because `c₀*(2, 1) > 0`, the unconditional lower bound `generalWeight_T_weak_c0_lower` forces
every weakly feasible test `(T, g)` at large `c` to satisfy `T > Δ_c(a₁)` (equivalently
`u_T < a₁`, so `x̃ = u_T - a₁ < 0` and the legacy violator interface `BootstrapCore.hx_pos`
cannot apply). Nevertheless:

* `pureSpin2_c0Star_eq`, `pureSpin2_c0Star_pos`: `c₀*(2, 1) = α_tip (1 - 2 / π) > 0`.
* `pureSpin2_strict_nonviolator_eventually`: for all sufficiently large `c`, every weakly
  feasible test `(T, g)` has `Δ_c(a₁) < T` (and `u_T < a₁` whenever `T ≤ Δ_c(-A_thr)`).
* `pureSpin2_signFree_band_nonvacuous`: combining `theoremC15UpperInput_of_common` with
  `fixedWeight_nearThreshold_band_moments_of_upper`, for every sufficiently large `c` there
  **exists** a weakly feasible test `(T, g)` which is a strict non-violator (`u_T < a₁`) and
  satisfies both `B₁(R) + B₂(R) ≤ K_B c^{-1/3}` and `YVEnvBound (Ψ̃_c) c R L_♯` on a good
  Airy radius `R ∈ [b² c^{2/3}, b² c^{2/3} + 2]`.
* `pureSpin2_signFree_band_and_nodes`: simultaneously instantiates the sign-free band-moment
  feedback (`TE.2(6)`) and `generalWeight_nodes_lower` on the shifted Airy chart `gwPhi`
  (where `Re φ_c(a₁) < a₁` eventually) for every near-threshold test `(T, g)` with
  `T ≤ T_*(c) + M`, demonstrating that both halves of the lower-bound machinery operate
  simultaneously in the `c₀* > 0`, `u₁ < a₁` regime.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Contour

noncomputable section

/-! ### Section 1: The `w = 2, Q = 1` fixed-weight problem and `c₀*(2, 1) > 0` -/

/-- Pure weight `w = 2`, trivial null polynomial `Q(q) = 1` (`m = 0`), the simplest fixed-weight
problem with `c₀*(w, Q) > 0` (`ctu:main`, `ctu:c0`). -/
def pureSpin2Problem : FixedWeightProblem where
  w := 2
  hw := by norm_num
  m := 0
  μ := Fin.elim0
  hμ := fun l => l.elim0

@[simp] lemma pureSpin2Problem_w : pureSpin2Problem.w = 2 := rfl
@[simp] lemma pureSpin2Problem_m : pureSpin2Problem.m = 0 := rfl

lemma pureSpin2Problem_nullPoly (q : ℝ) : pureSpin2Problem.nullPoly q = 1 := by
  unfold FixedWeightProblem.nullPoly pureSpin2Problem
  exact Fintype.prod_empty _

lemma pureSpin2Problem_totalShift : pureSpin2Problem.totalShift = 0 := by
  unfold FixedWeightProblem.totalShift pureSpin2Problem
  exact Fintype.sum_empty _

/-- Exact constant term `c₀*(2, 1) = α_tip (1 - 2 / π)` (`ctu:c0`, `ctu:g13`). -/
theorem pureSpin2_c0Star_eq :
    Mixtures.c0StarOf 2 (by norm_num) pureSpin2Problem = alphaTip * (1 - 2 / π) := by
  unfold Mixtures.c0StarOf
  rw [jMinWA_eq, I1Amp_nullAmp]
  have hsum : ∑ l : Fin pureSpin2Problem.m,
      I1Amp (fun x => 1 - Real.exp (-4 * π * pureSpin2Problem.μ l * x)) = 0 := by
    change ∑ l : Fin 0, I1Amp (fun x => 1 - Real.exp (-4 * π * pureSpin2Problem.μ l * x)) = 0
    exact Fintype.sum_empty _
  rw [hsum]
  norm_num

/-- Strictly positive constant term `c₀*(2, 1) > 0`. -/
theorem pureSpin2_c0Star_pos : 0 < Mixtures.c0StarOf 2 (by norm_num) pureSpin2Problem := by
  rw [pureSpin2_c0Star_eq]
  have hpi : 3 < π := Real.pi_gt_three
  have hpi_pos : 0 < π := Real.pi_pos
  have hα : 0 < alphaTip := by unfold alphaTip; have := xiStar_pos; positivity
  have hfac : 0 < 1 - 2 / π := by
    rw [sub_pos, div_lt_one hpi_pos]
    linarith
  exact mul_pos hα hfac

/-! ### Section 2: Every weakly feasible test at `w = 2, Q = 1` is a strict non-violator -/

/-- For `w = 2, Q = 1`, `c₀*(2, 1) > 0` forces every weakly feasible test `(T, g)` at large `c`
to satisfy `Δ_c(a₁) < T`, and hence `u_T < a₁` whenever `T ≤ Δ_c(-A_thr)`. In particular,
`x̃ = u_T - a₁ < 0`, so the legacy violator interface `BootstrapCore.hx_pos` is vacuous here. -/
theorem pureSpin2_strict_nonviolator_eventually :
    ∀ᶠ c : ℝ in atTop,
      ∀ {T : ℝ} {g : ℝ → ℝ},
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        virasoroDeltaChart c (airyZero 1) < T ∧
        (T ≤ virasoroDeltaChart c (-virasoroAThr) → virasoroUT c T < airyZero 1) := by
  set c0 : ℝ := Mixtures.c0StarOf 2 (by norm_num) pureSpin2Problem
  have hc0_pos : 0 < c0 := pureSpin2_c0Star_pos
  have hlow := generalWeight_T_weak_c0_lower pureSpin2Problem (by norm_num) (c0 / 2) (half_pos hc0_pos)
  have hA_eq : -cStar * airyZero 1 = Aopt := by
    unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
  have h_err : Tendsto (fun c : ℝ => chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have h2 := (h1.const_mul chartParams.C_xi).mul_const (airyZero 1 ^ 2)
    simpa only [mul_zero, zero_mul] using h2
  have h_AC : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
  have h_TStar : Tendsto TStar atTop atTop := by
    have hξ : 0 < xiBar := by unfold xiBar; have := xiStar_pos; positivity
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hξ)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    unfold TStar
    simp only [id_eq]
    have hA : 0 ≤ Aopt * c ^ (1 / 3 : ℝ) := mul_nonneg Aopt_pos.le (Real.rpow_nonneg hc _)
    linarith
  filter_upwards [hlow, eventually_ge_atTop (1 : ℝ),
    h_err.eventually (Iic_mem_nhds (show (0 : ℝ) < c0 / 4 by positivity)),
    h_AC.eventually_ge_atTop (virasoroAThr + 1),
    h_TStar.eventually_gt_atTop 1] with c hTw hc1 herr hAC hTS
  have hc_pos : 0 < c := by linarith
  have hAC_sq : virasoroAThr + 1 ≤ virasoroAC c ^ 2 := by
    rwa [virasoroAC_sq c hc_pos.le]
  have ha1_abs : |airyZero 1| ≤ virasoroAC c ^ 2 := by
    have h1 := virasoroAThr_gt_two
    have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
    have hdef : virasoroAThr = -airyZero 1 + 1 := by
      unfold virasoroAThr; rw [abs_of_neg ha1_neg]
    rw [abs_of_neg ha1_neg]
    linarith
  have hΔ_a1_ub : virasoroDeltaChart c (airyZero 1) ≤ TStar c + c0 / 4 := by
    have hd := (abs_le.mp (virasoro_deltaChart_err hc_pos ha1_abs)).2
    have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * airyZero 1 = TStar c := by
      unfold TStar; rw [← hA_eq]; ring
    linarith
  intro T g hwf
  have hT_ge : TStar c + c0 / 2 ≤ T := by
    change TStar c + c0 - c0 / 2 ≤ pureSpin2Problem.T_weak c at hTw
    have hTw' : TStar c + c0 / 2 ≤ pureSpin2Problem.T_weak c := by linarith
    have hbdd : BddBelow {t : ℝ | 0 < t ∧ ∃ g', pureSpin2Problem.IsWeaklyFeasible (c / 12) t g'} :=
      ⟨0, fun _ ht => ht.1.le⟩
    by_cases hT0 : 0 < T
    · exact hTw'.trans (csInf_le hbdd ⟨hT0, g, hwf⟩)
    · have hwf1 : pureSpin2Problem.IsWeaklyFeasible (c / 12) 1 g :=
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun t ht => hwf.2.2.2 t (by linarith)⟩
      have hle1 : pureSpin2Problem.T_weak c ≤ 1 := csInf_le hbdd ⟨one_pos, g, hwf1⟩
      linarith
  have hΔ_lt_T : virasoroDeltaChart c (airyZero 1) < T := by linarith
  refine ⟨hΔ_lt_T, fun hT_hi => ?_⟩
  have ha1_mem : airyZero 1 ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := abs_le.mp ha1_abs
  have hlo_mem : -virasoroAThr ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
    ⟨by linarith, by linarith [virasoroAThr_pos, sq_nonneg (virasoroAC c)]⟩
  have hdef_at : -virasoroAThr = airyZero 1 - 1 := by
    unfold virasoroAThr; rw [abs_of_neg (airyZero_neg 1)]; ring
  have hu_spec := virasoroUT_between hc_pos hlo_mem.1 ha1_mem.2
    (by linarith [hdef_at] : -virasoroAThr ≤ airyZero 1) hΔ_lt_T.le hT_hi
  have hu_mem : virasoroUT c T ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
    ⟨hlo_mem.1.trans hu_spec.1.1, hu_spec.1.2.trans ha1_mem.2⟩
  rcases eq_or_lt_of_le hu_spec.1.2 with heq | hlt
  · rw [← heq, hu_spec.2] at hΔ_lt_T
    exact absurd hΔ_lt_T (lt_irrefl _)
  · exact hlt

/-! ### Section 3: Non-vacuity of the sign-free band-moment feedback at `w = 2, Q = 1` -/

/-- **Non-vacuity check at `w = 2, Q = 1` (`c₀* > 0`)**: for every `Q : LemmaQData pureSpin2Problem`,
there exist `K₁ ≥ 0`, `K_B ≥ 0`, `L_♯ ≥ 1`, and `c₀ ≥ Q.cQ` such that for **every** `c' ≥ c₀`
there **exists** a weakly feasible test `(T, g)` for `pureSpin2Problem` which:
1. is a strict non-violator (`Δ_{c'}(a₁) < T` and `u_T < a₁`, so `BootstrapCore.hx_pos` fails),
2. lies in the near-threshold window `Δ_{c'}(a₁ + K₁ c'^{-1/3}) ≤ T ≤ Δ_{c'}(a₁ - K₁ c'^{-1/3})`, and
3. satisfies the sign-free band-moment feedback `B₁(R) + B₂(R) ≤ K_B c'^{-1/3}` and
   `YVEnvBound (psiTilde pureSpin2Problem c' g) c' R L_♯` on a good Airy radius
   `R ∈ [Q.bvChoice² c'^{2/3}, Q.bvChoice² c'^{2/3} + 2]`. -/
theorem pureSpin2_signFree_band_nonvacuous (Q : LemmaQData pureSpin2Problem) :
    ∃ K₁ K_B L_sharp c₀ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K_B ∧ 1 ≤ L_sharp ∧ Q.cQ ≤ c₀ ∧
      ∀ {c' : ℝ}, c₀ ≤ c' →
        ∃ (T : ℝ) (g : ℝ → ℝ),
          pureSpin2Problem.IsWeaklyFeasible (c' / 12) T g ∧
          virasoroDeltaChart c' (airyZero 1) < T ∧
          virasoroUT c' T < airyZero 1 ∧
          virasoroDeltaChart c' (airyZero 1 + K₁ * c' ^ (-(1 / 3 : ℝ))) ≤ T ∧
          T ≤ virasoroDeltaChart c' (airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ))) ∧
          ∃ R : ℝ,
            Q.bvChoice ^ 2 * c' ^ (2 / 3 : ℝ) ≤ R ∧
            R ≤ Q.bvChoice ^ 2 * c' ^ (2 / 3 : ℝ) + 2 ∧
            R + 1 ≤ chartACAt Q.bvChoice c' ^ 2 ∧
            virasoroAThr ≤ R ∧
            bandB1W pureSpin2Problem c' R T g + bandB2W pureSpin2Problem c' R g ≤
              K_B * c' ^ (-(1 / 3 : ℝ)) ∧
            YVEnvBound (psiTilde pureSpin2Problem c' g) c' R L_sharp := by
  obtain ⟨c_up, D_up, -, hD_up, hTV_up⟩ := theoremC15UpperInput_of_common pureSpin2Problem
  obtain ⟨K₁, K_B, L_sharp, c_fb, hK₁, hKB, hL1, hc_fb_Q, hfb⟩ :=
    fixedWeight_nearThreshold_band_moments_of_upper pureSpin2Problem Q
      Q.bvChoice_pos Q.bvChoice_le Q.bvChoice_scaleCompat (D_up + 1)
  have hK₁_ev : ∀ᶠ c' : ℝ in atTop, K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    have h1 : Tendsto (fun c' : ℝ => K₁ * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K₁
    exact h1.eventually (Iic_mem_nhds zero_lt_one)
  have hAC_ev : ∀ᶠ c' : ℝ in atTop, virasoroAThr + 1 ≤ virasoroAC c' ^ 2 := by
    have h1 : Tendsto (fun c' : ℝ => 2 * virasoroBV ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    filter_upwards [h1.eventually_ge_atTop (virasoroAThr + 1), eventually_ge_atTop (1 : ℝ)] with c' hc' h1'
    rwa [virasoroAC_sq c' (by linarith)]
  obtain ⟨c_ev, hc_ev⟩ := Filter.eventually_atTop.mp
    (pureSpin2_strict_nonviolator_eventually.and (hK₁_ev.and hAC_ev))
  let c₀ : ℝ := max (max c_fb c_up) (max c_ev Q.cQ)
  refine ⟨K₁, K_B, L_sharp, c₀, hK₁, hKB, hL1,
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro c' hc'
  have hc'_fb : c_fb ≤ c' := ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
  have hc'_up : c_up ≤ c' := ((le_max_right _ _).trans (le_max_left _ _)).trans hc'
  have hc'_ev : c_ev ≤ c' := ((le_max_left _ _).trans (le_max_right _ _)).trans hc'
  have hc'_Q : Q.cQ ≤ c' := ((le_max_right _ _).trans (le_max_right _ _)).trans hc'
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'_Q
  obtain ⟨hnonviol, hK₁_le1, hAC_ge⟩ := hc_ev c' hc'_ev
  -- Extract a strictly feasible (hence weakly feasible) test with `T < TStar c' + D_up + 1`
  have hS : 12 * pureSpin2Problem.totalShift ≤ c' := by
    rw [pureSpin2Problem_totalShift]; linarith
  have hne : ({T : ℝ | 0 < T ∧ ∃ g, pureSpin2Problem.IsFeasible (c' / 12) T g}).Nonempty := by
    obtain ⟨-, T, hT0, hg, -⟩ := FixedWeight.T_V_lt_top pureSpin2Problem hc'_pos hS
    exact ⟨T, hT0, hg⟩
  have hTV_lt : pureSpin2Problem.T_V c' < TStar c' + D_up + 1 := by
    linarith [hTV_up hc'_up]
  obtain ⟨T, ⟨hT0, g, hfeas⟩, hT_lt⟩ := exists_lt_of_csInf_lt hne hTV_lt
  have hg_ne0 : ∃ t ≥ (0 : ℝ), g t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hv0 : pureSpin2Problem.gVac (c' / 12) g = 0 := by
      unfold FixedWeightProblem.gVac
      have : (fun t => g t * pureSpin2Problem.cardyV (c' / 12) t) =ᵐ[volume.restrict (Ioi 0)] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp [hcon t (mem_Ioi.mp ht).le]
      rw [integral_congr_ae this]; simp
    linarith [hfeas.2.1]
  have hwf : pureSpin2Problem.IsWeaklyFeasible (c' / 12) T g :=
    ⟨hfeas.1, hg_ne0, hfeas.2.1.le, hfeas.2.2⟩
  have hT_le : T ≤ xiBar * c' + Aopt * c' ^ (1 / 3 : ℝ) + (D_up + 1) := by
    unfold TStar at hT_lt; linarith
  obtain ⟨hT_lo, hT_hi, R, hR_lo, hR_ub2, hR_ub_b, hR_thr, hB_le, hYV⟩ := hfb hc'_fb hwf hT_le
  have hT_le_AThr : T ≤ virasoroDeltaChart c' (-virasoroAThr) := by
    have hdef : -virasoroAThr = airyZero 1 - 1 := by
      unfold virasoroAThr; rw [abs_of_neg (airyZero_neg 1)]; ring
    have ha1_lo : -(virasoroAC c' ^ 2) ≤ -virasoroAThr := by linarith
    have ha1_hi : airyZero 1 - K₁ * c' ^ (-(1 / 3 : ℝ)) ≤ virasoroAC c' ^ 2 := by
      have := airyZero_neg 1
      have : 0 ≤ K₁ * c' ^ (-(1 / 3 : ℝ)) := mul_nonneg hK₁ (Real.rpow_nonneg hc'_pos.le _)
      linarith [sq_nonneg (virasoroAC c')]
    exact hT_hi.trans ((virasoroDeltaChart_strictAnti hc'_pos).antitoneOn
      ⟨ha1_lo, by linarith [virasoroAThr_pos, sq_nonneg (virasoroAC c')]⟩
      ⟨by linarith [hdef], ha1_hi⟩ (by linarith [hdef]))
  obtain ⟨hΔ_lt, hu_lt⟩ := hnonviol hwf
  exact ⟨T, g, hwf, hΔ_lt, hu_lt hT_le_AThr, hT_lo, hT_hi,
    R, hR_lo, hR_ub2, hR_ub_b, hR_thr, hB_le, hYV⟩

/-! ### Section 4: Simultaneous sign-free band-moment feedback and `generalWeight_nodes_lower` at `w = 2, Q = 1` -/

/-- **Combined sign-free lower-bootstrap check at `w = 2, Q = 1` (`c₀* > 0`)**:
letting `phi = gwPhi 2 _ (jetAmplitude_nullAmp pureSpin2Problem)` and
`c1 = gwC1 2 _ (jetAmplitude_nullAmp pureSpin2Problem)` be the canonical shifted Airy chart for
`pureSpin2Problem`, for every `Q : LemmaQData pureSpin2Problem` and every upper offset `M : ℝ`,
there exist `K₁ ≥ 0`, `K_B ≥ 0`, `L_♯ ≥ 1`, and `c₀ ≥ Q.cQ` such that for all `c ≥ c₀`:
1. `(phi c (airyZero 1 : ℂ)).re < airyZero 1` (shifted Airy zero sits strictly below `a₁`, because
   `c₀*(2, 1) > 0`);
2. for every weakly feasible test `(T, g)` with `T ≤ TStar c + M`, setting `t₁ := leastThreshold g`
   and `u₁ := virasoroUT c t₁`:
   - `Δ_c(a₁) < t₁` and `u₁ < a₁` (strict non-violator of `a₁`);
   - there is a good Airy radius `R ∈ [Q.bvChoice² c^{2/3}, Q.bvChoice² c^{2/3} + 2]` satisfying
     the sign-free band-moment feedback `B₁(R; t₁) + B₂(R) ≤ K_B c^{-1/3}` and
     `YVEnvBound (psiTilde pureSpin2Problem c g) c R L_♯`;
   - whenever `(phi c (airyZero 1 : ℂ)).re ≤ u₁`, `generalWeight_nodes_lower` yields
     `(1 / 4) * gwSlopeKappa * (u₁ - (phi c (airyZero 1 : ℂ)).re) / airyAi' (airyZero 1) ^ 2 ≤
       lowerPNodes N (lowerH pureSpin2Problem phi c g R)`
     on every good circle `(N, R)` with `LowerGoodCircle N R`, `R ≤ lowerRmax c1 c`, and
     `2 * |airyZero 1| ≤ R`. -/
theorem pureSpin2_signFree_band_and_nodes (Q : LemmaQData pureSpin2Problem) (M : ℝ) :
    let hA := jetAmplitude_nullAmp pureSpin2Problem
    let phi := gwPhi 2 (by norm_num) hA
    let c1 := gwC1 2 (by norm_num) hA
    ∃ K₁ K_B L_sharp c₀ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K_B ∧ 1 ≤ L_sharp ∧ Q.cQ ≤ c₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c →
        (phi c (airyZero 1 : ℂ)).re < airyZero 1 ∧
        ∀ {T : ℝ} {g : ℝ → ℝ},
          pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
          T ≤ TStar c + M →
          let t₁ := leastThreshold g
          let u₁ := virasoroUT c t₁
          virasoroDeltaChart c (airyZero 1) < t₁ ∧
          u₁ < airyZero 1 ∧
          (∃ R : ℝ,
            Q.bvChoice ^ 2 * c ^ (2 / 3 : ℝ) ≤ R ∧
            R ≤ Q.bvChoice ^ 2 * c ^ (2 / 3 : ℝ) + 2 ∧
            R + 1 ≤ chartACAt Q.bvChoice c ^ 2 ∧
            virasoroAThr ≤ R ∧
            bandB1W pureSpin2Problem c R t₁ g + bandB2W pureSpin2Problem c R g ≤
              K_B * c ^ (-(1 / 3 : ℝ)) ∧
            YVEnvBound (psiTilde pureSpin2Problem c g) c R L_sharp) ∧
          ((phi c (airyZero 1 : ℂ)).re ≤ u₁ →
            ∀ {N : ℕ} {R : ℝ}, LowerGoodCircle N R →
              R ≤ lowerRmax c1 c → 2 * |airyZero 1| ≤ R →
              (1 / 4) * gwSlopeKappa * (u₁ - (phi c (airyZero 1 : ℂ)).re) /
                  airyAi' (airyZero 1) ^ 2 ≤
                lowerPNodes N (lowerH pureSpin2Problem phi c g R)) := by
  intro hA phi c1
  set c0 : ℝ := Mixtures.c0StarOf 2 (by norm_num) pureSpin2Problem
  have hc0_pos : 0 < c0 := pureSpin2_c0Star_pos
  have hchart : LowerChart c0 (gamma0WA 2 (by norm_num) hA) c1 phi (gwUhat 2 (by norm_num) hA) :=
    generalWeight_lowerChart_WA 2 (by norm_num) hA
  obtain ⟨cc_ch, Cφ, hCφ_nn, hch⟩ := hchart
  obtain ⟨K₁, K_B, L_sharp, c_fb, hK₁, hKB, hL1, hc_fb_Q, hfb⟩ :=
    fixedWeight_nearThreshold_band_moments_of_upper pureSpin2Problem Q
      Q.bvChoice_pos Q.bvChoice_le Q.bvChoice_scaleCompat M
  obtain ⟨c_der, _, hder_all⟩ := nearThreshold_deriv_uniform_bound pureSpin2Problem M
  -- Compare `lowerRmax c1 c + 1` with `virasoroAC c ^ 2`
  have hc1_pos : 0 < c1 := gwC1_pos 2 (by norm_num) hA
  have hc1_le : 10 * c1 ≤ virasoroBV := by
    have h1 : c1 ≤ virasoroBVChoice / 10 := min_le_left _ _
    have h2 : virasoroBVChoice ≤ virasoroBV := virasoroBVChoice_le
    linarith
  have h4c1_lt : 4 * c1 ^ 2 ≤ virasoroBV ^ 2 := by
    have hsq : (10 * c1) ^ 2 ≤ virasoroBV ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc1_le 2
    nlinarith [sq_nonneg c1, virasoroBV_pos]
  -- Eventual large-`c` conditions
  set γ0 : ℝ := gamma0WA 2 (by norm_num) hA
  have hev_all : ∀ᶠ c : ℝ in atTop,
      c_fb ≤ c ∧ c_der ≤ c ∧ cc_ch ≤ c ∧ Q.cQ ≤ c ∧ (1 : ℝ) ≤ c ∧
      K₁ * c ^ (-(1 / 3 : ℝ)) ≤ min 1 quantC1DeltaStar ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 ∧
      Cφ * c ^ (-1 : ℝ) ≤ 1 / 2 ∧
      (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ)) < c0 / cStar ∧
      (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar ∧
      lowerRmax c1 c + 1 ≤ virasoroAC c ^ 2 ∧
      |airyZero 1| + 2 ≤ Q.AC c ^ 2 ∧
      virasoroAThr + 1 ≤ virasoroAC c ^ 2 ∧
      0 < virasoroDeltaChart c (airyZero 1) := by
    have h13 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have h23 : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    have h1 : Tendsto (fun c : ℝ => c ^ (-1 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
    have hpos_m : 0 < min (1 : ℝ) quantC1DeltaStar := lt_min one_pos quantC1DeltaStar_pos
    have hK_ev : ∀ᶠ c : ℝ in atTop, K₁ * c ^ (-(1 / 3 : ℝ)) ≤ min 1 quantC1DeltaStar := by
      have ht : Tendsto (fun c : ℝ => K₁ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using h13.const_mul K₁
      exact ht.eventually (Iic_mem_nhds hpos_m)
    have hC13_ev : ∀ᶠ c : ℝ in atTop, Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      have ht : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using h13.const_mul Cφ
      exact ht.eventually (Iic_mem_nhds one_pos)
    have hC1_ev : ∀ᶠ c : ℝ in atTop, Cφ * c ^ (-1 : ℝ) ≤ 1 / 2 := by
      have ht : Tendsto (fun c : ℝ => Cφ * c ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using h1.const_mul Cφ
      exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hphi_lt_ev : ∀ᶠ c : ℝ in atTop, (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ)) < c0 / cStar := by
      have ht : Tendsto (fun c : ℝ => (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using h23.const_mul _
      exact ht.eventually (Iio_mem_nhds (div_pos hc0_pos cStar_pos))
    have hphi_lo_ev : ∀ᶠ c : ℝ in atTop,
        (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar := by
      have ht : Tendsto (fun c : ℝ => (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using h13.const_mul _
      exact ht.eventually (Iic_mem_nhds quantC1DeltaStar_pos)
    have hp23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    have hRm_ev : ∀ᶠ c : ℝ in atTop, lowerRmax c1 c + 1 ≤ virasoroAC c ^ 2 := by
      have hbv2 : 0 < virasoroBV ^ 2 := sq_pos_of_pos virasoroBV_pos
      filter_upwards [(hp23.const_mul_atTop hbv2).eventually_ge_atTop 1,
        eventually_ge_atTop (1 : ℝ)] with c hc_bv hc1
      rw [virasoroAC_sq c (by linarith)]
      unfold lowerRmax
      have hc23 : 0 ≤ c ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
      nlinarith [h4c1_lt]
    have hQAC_ev : ∀ᶠ c : ℝ in atTop, |airyZero 1| + 2 ≤ Q.AC c ^ 2 := by
      have hb2 : 0 < 2 * Q.bV ^ 2 := mul_pos two_pos (sq_pos_of_pos Q.bV_pos)
      filter_upwards [(hp23.const_mul_atTop hb2).eventually_ge_atTop (|airyZero 1| + 2),
        eventually_ge_atTop (1 : ℝ)] with c hc_q hc1
      rw [Q.AC_sq c (by linarith)]
      exact hc_q
    have hAC_ev : ∀ᶠ c : ℝ in atTop, virasoroAThr + 1 ≤ virasoroAC c ^ 2 := by
      have hb2 : 0 < 2 * virasoroBV ^ 2 := mul_pos two_pos (sq_pos_of_pos virasoroBV_pos)
      filter_upwards [(hp23.const_mul_atTop hb2).eventually_ge_atTop (virasoroAThr + 1),
        eventually_ge_atTop (1 : ℝ)] with c hc_v hc1
      rw [virasoroAC_sq c (by linarith)]
      exact hc_v
    have hΔ_pos_ev : ∀ᶠ c : ℝ in atTop, 0 < virasoroDeltaChart c (airyZero 1) := by
      have hξ : 0 < xiBar := by unfold xiBar; have := xiStar_pos; positivity
      have hA_eq : -cStar * airyZero 1 = Aopt := by
        unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
      have herr_ev : ∀ᶠ c : ℝ in atTop,
          chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2 ≤ 1 := by
        have ht : Tendsto (fun c : ℝ => chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * airyZero 1 ^ 2)
            atTop (𝓝 0) := by
          simpa only [mul_zero, zero_mul] using (h13.const_mul chartParams.C_xi).mul_const (airyZero 1 ^ 2)
        exact ht.eventually (Iic_mem_nhds one_pos)
      filter_upwards [hAC_ev, herr_ev,
        (tendsto_id.const_mul_atTop hξ).eventually_gt_atTop 1,
        eventually_ge_atTop (1 : ℝ)] with c hAC herr hξc hc1
      have hc_pos : 0 < c := by linarith
      have ha1_abs : |airyZero 1| ≤ virasoroAC c ^ 2 := by
        have ha1_neg := airyZero_neg 1
        have hdef : virasoroAThr = -airyZero 1 + 1 := by
          unfold virasoroAThr; rw [abs_of_neg ha1_neg]
        rw [abs_of_neg ha1_neg]; linarith
      have hd := (abs_le.mp (virasoro_deltaChart_err hc_pos ha1_abs)).1
      have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * airyZero 1 =
          xiBar * c + Aopt * c ^ (1 / 3 : ℝ) := by rw [← hA_eq]; ring
      have hA_nn : 0 ≤ Aopt * c ^ (1 / 3 : ℝ) := mul_nonneg Aopt_pos.le (Real.rpow_nonneg hc_pos.le _)
      simp only [id_eq] at hξc
      linarith
    filter_upwards [eventually_ge_atTop c_fb, eventually_ge_atTop c_der,
      eventually_ge_atTop cc_ch, eventually_ge_atTop Q.cQ, eventually_ge_atTop (1 : ℝ),
      hK_ev, hC13_ev, hC1_ev, hphi_lt_ev, hphi_lo_ev, hRm_ev, hQAC_ev, hAC_ev, hΔ_pos_ev]
      with c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  obtain ⟨c_ev, hc_ev⟩ := Filter.eventually_atTop.mp (hev_all.and pureSpin2_strict_nonviolator_eventually)
  refine ⟨K₁, K_B, L_sharp, max c_ev Q.cQ, hK₁, hKB, hL1, le_max_right _ _, ?_⟩
  intro c hc
  obtain ⟨⟨hc_fb, hc_der, hc_ch, hc_Q, hc1, hK_le, hC13, hC1, hphi_lt_c, hphi_lo_c,
    hRm_le_A, hQAC, hAC, hΔ_a1_pos⟩, hnonviol⟩ := hc_ev c ((le_max_left _ _).trans hc)
  have hc_pos : 0 < c := by linarith
  have hp13 : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
  obtain ⟨hρ_ch, him_ch, hcl_ch, -, hphi_a1⟩ := hch c hc_ch
  -- 1. Show `(phi c a₁).re < a₁` and `a₁ - δ_* ≤ (phi c a₁).re`
  have hphi_lt_a1 : (phi c (airyZero 1 : ℂ)).re < airyZero 1 := by
    have hab := (abs_le.mp hphi_a1).2
    have hp1_le : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc_pos]; norm_num
    have hp43_le : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc_pos]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hγ1 : -(γ0 * airyZero 1 * c ^ (-1 : ℝ)) ≤ |γ0 * airyZero 1| * c ^ (-1 : ℝ) := by
      have h1 := neg_abs_le (γ0 * airyZero 1 * c ^ (-1 : ℝ))
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _)] at h1
      linarith
    have h2 : |γ0 * airyZero 1| * c ^ (-1 : ℝ) + Cφ * c ^ (-(4 / 3 : ℝ)) ≤
        (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      calc |γ0 * airyZero 1| * c ^ (-1 : ℝ) + Cφ * c ^ (-(4 / 3 : ℝ))
          ≤ |γ0 * airyZero 1| * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) +
              Cφ * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by gcongr
        _ = (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by ring
    have hlt_mul : (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) <
        c0 / cStar * c ^ (-(1 / 3 : ℝ)) :=
      mul_lt_mul_of_pos_right hphi_lt_c hp13
    linarith
  have hphi_lo : airyZero 1 - quantC1DeltaStar ≤ (phi c (airyZero 1 : ℂ)).re := by
    have hab := (abs_le.mp hphi_a1).1
    have h1 : |-(c0 / cStar * c ^ (-(1 / 3 : ℝ)))| = |c0 / cStar| * c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_neg, abs_mul, abs_of_nonneg hp13.le]
    have h2 : |γ0 * airyZero 1 * c ^ (-1 : ℝ)| ≤ |γ0 * airyZero 1| * c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _)]
      have : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      gcongr
    have h3 : Cφ * c ^ (-(4 / 3 : ℝ)) ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by
      have : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      gcongr
    linarith [neg_abs_le (-(c0 / cStar * c ^ (-(1 / 3 : ℝ)))),
      le_abs_self (γ0 * airyZero 1 * c ^ (-1 : ℝ)), h1, h2, h3, hphi_lo_c]
  refine ⟨hphi_lt_a1, ?_⟩
  -- 2. Take any near-threshold weakly feasible test `(T, g)` and pass to `t₁ = leastThreshold g`
  intro T g hwf hT_le t₁ u₁
  have hwf_src : (ShiftSource.ofProblem pureSpin2Problem).IsWeaklyFeasible (c / 12) T g :=
    (ofProblem_isWeaklyFeasible_iff pureSpin2Problem).mpr hwf
  have hwf_t1 : pureSpin2Problem.IsWeaklyFeasible (c / 12) t₁ g :=
    (ofProblem_isWeaklyFeasible_iff pureSpin2Problem).mp
      (isWeaklyFeasible_leastThreshold (CommonSource.ofProblem pureSpin2Problem) hwf_src)
  have ht1_le_T : t₁ ≤ T := by
    have hT_pos : 0 < T := lt_trans hΔ_a1_pos (hnonviol hwf).1
    exact leastThreshold_le hT_pos.le hwf.2.2.2
  have ht1_up : t₁ ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M := by
    unfold TStar at hT_le; linarith
  -- Sign-free band-moment feedback at `(t₁, g)`
  obtain ⟨ht1_lo, ht1_hi, hband⟩ := hfb hc_fb hwf_t1 ht1_up
  -- Strict non-violator property for `t₁` and `u₁`
  have ht1_le_AThr : t₁ ≤ virasoroDeltaChart c (-virasoroAThr) := by
    have hdef : -virasoroAThr = airyZero 1 - 1 := by
      unfold virasoroAThr; rw [abs_of_neg (airyZero_neg 1)]; ring
    have hK1 : K₁ * c ^ (-(1 / 3 : ℝ)) ≤ 1 := hK_le.trans (min_le_left _ _)
    have hK_nn : 0 ≤ K₁ * c ^ (-(1 / 3 : ℝ)) := mul_nonneg hK₁ hp13.le
    exact ht1_hi.trans ((virasoroDeltaChart_strictAnti hc_pos).antitoneOn
      ⟨by linarith, by linarith [virasoroAThr_pos, sq_nonneg (virasoroAC c)]⟩
      ⟨by linarith [hdef], by linarith [airyZero_neg 1, sq_nonneg (virasoroAC c)]⟩
      (by linarith [hdef]))
  obtain ⟨hΔ_lt_t1, hu1_lt_a1⟩ := hnonviol hwf_t1
  refine ⟨hΔ_lt_t1, hu1_lt_a1 ht1_le_AThr, hband, ?_⟩
  -- 3. `generalWeight_nodes_lower` whenever `(phi c a₁).re ≤ u₁`
  intro hphi_hi N R hgood hR_le hRa
  have hK1 : K₁ * c ^ (-(1 / 3 : ℝ)) ≤ 1 := hK_le.trans (min_le_left _ _)
  have hKδ : K₁ * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar := hK_le.trans (min_le_right _ _)
  have hK_nn : 0 ≤ K₁ * c ^ (-(1 / 3 : ℝ)) := mul_nonneg hK₁ hp13.le
  have hlo_A : -(virasoroAC c ^ 2) ≤ airyZero 1 - K₁ * c ^ (-(1 / 3 : ℝ)) := by
    have hdef : -virasoroAThr = airyZero 1 - 1 := by
      unfold virasoroAThr; rw [abs_of_neg (airyZero_neg 1)]; ring
    linarith
  have hhi_A : airyZero 1 + K₁ * c ^ (-(1 / 3 : ℝ)) ≤ virasoroAC c ^ 2 := by
    linarith [airyZero_neg 1, sq_nonneg (virasoroAC c)]
  have hu1_spec := virasoroUT_between hc_pos hlo_A hhi_A
    (by linarith : airyZero 1 - K₁ * c ^ (-(1 / 3 : ℝ)) ≤ airyZero 1 + K₁ * c ^ (-(1 / 3 : ℝ)))
    ht1_lo ht1_hi
  have hu1_mem : u₁ ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) :=
    ⟨by linarith [hu1_spec.1.1], by linarith [hu1_spec.1.2]⟩
  have hu1_abs : |u₁| ≤ virasoroAC c ^ 2 := by
    rw [abs_le]; constructor <;> linarith [hu1_spec.1.1, hu1_spec.1.2]
  have hder_slope := (hder_all hc_der hwf_t1 ht1_up).2
  have hdiff_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      DifferentiableAt ℂ (psiTilde pureSpin2Problem c g) (x : ℂ) := by
    intro x hx
    have han := Q.analytic hc_Q hwf_t1.1
    have hx_mem : (x : ℂ) ∈ closedBall (0 : ℂ) (Q.AC c ^ 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hd_le := quantC1DeltaStar_le
      have h1 : |x| ≤ |airyZero 1| + quantC1DeltaStar := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
      linarith
    exact (han (x : ℂ) (Q.closedBall_subset_psiDom hc_pos hx_mem)).differentiableAt
  have ht1_pos : 0 < t₁ := lt_trans hΔ_a1_pos hΔ_lt_t1
  have hg_zero : g t₁ = 0 :=
    leastThreshold_apply_eq_zero hwf_t1.1.cont hwf_t1.2.2.2 ht1_pos
  have hpsi_u1 : (psiTilde pureSpin2Problem c g (u₁ : ℂ)).re = 0 := by
    rw [FixedWeightTip.psiTilde_re_ofReal pureSpin2Problem hc_pos hwf_t1.1 hu1_abs,
      hu1_spec.2, hg_zero, zero_mul, mul_zero]
  have hpsi_im : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 →
      (psiTilde pureSpin2Problem c g (x : ℂ)).im = 0 :=
    fun x hx => FixedWeightTip.psiTilde_im_ofReal pureSpin2Problem hc_pos hwf_t1.1 hx
  have hpsi_nn : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → x ≤ u₁ →
      0 ≤ (psiTilde pureSpin2Problem c g (x : ℂ)).re := by
    intro x hx hxu
    rw [FixedWeightTip.psiTilde_re_ofReal pureSpin2Problem hc_pos hwf_t1.1 hx]
    have hΔ_ge : t₁ ≤ virasoroDeltaChart c x := by
      rw [← hu1_spec.2]
      exact (virasoroDeltaChart_strictAnti hc_pos).antitoneOn (abs_le.mp hx) (abs_le.mp hu1_abs) hxu
    have hg_nn : 0 ≤ g (virasoroDeltaChart c x) := hwf_t1.2.2.2 _ hΔ_ge
    have hM_pos : 0 < pureSpin2Problem.cardyNorm (c / 12) g := Q.cardyNorm_pos hc_Q hwf_t1
    have hderiv_neg : deriv (virasoroDeltaChart c) x < 0 := by
      have h1 := virasoroDeltaChart_deriv_le hc_pos (abs_le.mp hx)
      have h2 : 0 < (cStar / 2) * c ^ (1 / 3 : ℝ) :=
        mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc_pos _)
      linarith
    have hV_nn : 0 ≤ pureSpin2Problem.cardyV (c / 12) (virasoroDeltaChart c x) := by
      have hΔ_pos : 0 < virasoroDeltaChart c x := lt_of_lt_of_le ht1_pos hΔ_ge
      have hshift : pureSpin2Problem.totalShift ≤ c / 12 := by
        rw [pureSpin2Problem_totalShift]; linarith
      exact pureSpin2Problem.cardyV_nonneg hshift hΔ_pos.le
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le) (by linarith)) (mul_nonneg hg_nn hV_nn)
  exact generalWeight_nodes_lower pureSpin2Problem phi (Rm := lowerRmax c1 c) (R := R) (u₁ := u₁)
    hρ_ch him_ch
    (fun u hu => ⟨(hcl_ch u hu).1.trans hC13, (hcl_ch u hu).2.trans hC1⟩)
    hRm_le_A hdiff_psi hder_slope hu1_mem hpsi_u1 hpsi_im hpsi_nn
    hphi_lo hphi_hi hgood.2 hR_le hRa

/-! ### Section 5: Unconditional `LowerBoas` (`cts:boas`) and `fixedWeight_lowerPhase_of_comb` at `w = 2, Q = 1` (`c₀* > 0`) -/

/-- **Sign-free `cts:boas` (`LowerBoas`) at `w = 2, Q = 1` (`c₀*(2, 1) > 0`, `ctu:five`, `ctu:c0`)**:
instantiates `FiveTerm.fixedWeight_lowerBoas` at `pureSpin2Problem` with `c₀*(2, 1) > 0`,
discharging the `hboas` input of `fixedWeight_lowerPhase_of_inputs` unconditionally. -/
theorem pureSpin2_lowerBoas :
    LowerBoas pureSpin2Problem
      (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem))
      (gwC1 pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem))
      (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem))
      (gwUhat pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) := by
  obtain ⟨Q⟩ := LemmaQData.nonempty pureSpin2Problem
  exact fixedWeight_lowerBoas pureSpin2Problem Q

/-- **FIVE-W step 1c check at `w = 2, Q = 1` (`c₀*(2, 1) > 0`, `ctu:five`)**:
instantiates `FiveTerm.fixedWeight_lowerPhase_of_comb` at `pureSpin2Problem`, showing that
`hchart`, `hpass`, `hboas`, and `hc1_bv` of `fixedWeight_lowerPhase_of_inputs` are all
unconditionally discharged at the joint scale `gwJointC1 pureSpin2Problem Q` even when
`c₀*(2, 1) > 0`. -/
theorem pureSpin2_lowerPhase_of_comb (Q : LemmaQData pureSpin2Problem)
    (hcomb : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
      pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
      LowerViolator (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c T →
      T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange (gwJointC1 pureSpin2Problem Q) c R →
        |lowerPNodes N (lowerH pureSpin2Problem
              (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c g R) +
            pureSpin2Problem.gVac (c / 12) g / (2 * π * pureSpin2Problem.cardyNorm (c / 12) g) +
            lowerBand pureSpin2Problem (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem))
              (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem))
              (gwUhat pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta pureSpin2Problem
              (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c g R +
            c ^ (-(4 / 3 : ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp pureSpin2Problem
        (Mixtures.c0StarOf pureSpin2Problem.w pureSpin2Problem.hw pureSpin2Problem)
        (gamma0WA pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) C :=
  fixedWeight_lowerPhase_of_comb pureSpin2Problem Q hcomb

/-! ### Section 6: FIVE-W step 1c-A instantiations at `w = 2, Q = 1` (`c₀* > 0`) -/

/-- **FIVE-W step 1c-A (`cts:combined-residual`) at `w = 2, Q = 1`**: taper truncation bound
at `pureSpin2Problem`. -/
theorem pureSpin2_taper_truncation_bound (Q : LemmaQData pureSpin2Problem) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange (gwJointC1 pureSpin2Problem Q) c R →
          |∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c (-(c ^ (4 / 7 : ℝ)))),
              lowerTaper (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem))
                (gwUhat pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c R t *
                (g t * pureSpin2Problem.cardyV (c / 12) t / pureSpin2Problem.cardyNorm (c / 12) g) *
                (1 + 2 * lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  gw_taper_truncation_bound pureSpin2Problem Q

/-- **FIVE-W step 1c-A (`cts:combined-residual`) at `w = 2, Q = 1`**: slit-phase window bound
at `pureSpin2Problem`. -/
theorem pureSpin2_slit_phase_window_bound (Q : LemmaQData pureSpin2Problem)
    {cl : ℝ} (hcl : 0 < cl) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ lowerRmax (gwJointC1 pureSpin2Problem Q) c →
          |((pureSpin2Problem.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c
                  (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)
                    c ((-R : ℝ) : ℂ)).re),
                (g t * pureSpin2Problem.cardyV (c / 12) t) *
                  lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
                  Real.sin (lowerThetaEps (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem))
                    (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) - 2 * π * c * Upper.Comb.cumulN (√(3 * t / c))))) +
            (∫ v in (0 : ℝ)..R,
              (lowerF pureSpin2Problem (gwPhi pureSpin2Problem.w pureSpin2Problem.hw
                (jetAmplitude_nullAmp pureSpin2Problem)) c g ((-v : ℝ) : ℂ)).re *
                Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta pureSpin2Problem (gwPhi pureSpin2Problem.w pureSpin2Problem.hw
              (jetAmplitude_nullAmp pureSpin2Problem)) c g R + c ^ (-(4 / 3 : ℝ))) :=
  gw_slit_phase_window_bound pureSpin2Problem Q hcl

/-- **FIVE-W step 1c-A (`cts:combined-residual`) at `w = 2, Q = 1`**: weighted slit-phase bound
at `pureSpin2Problem`. -/
theorem pureSpin2_slit_phase_weighted_bound (Q : LemmaQData pureSpin2Problem) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerRadiusRange (gwJointC1 pureSpin2Problem Q) c R →
          |(∫ v in (0 : ℝ)..R, lowerWR R v *
              (lowerF pureSpin2Problem (gwPhi pureSpin2Problem.w pureSpin2Problem.hw
                (jetAmplitude_nullAmp pureSpin2Problem)) c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ))) +
            (pureSpin2Problem.cardyNorm (c / 12) g)⁻¹ *
              (∫ t in (virasoroDeltaChart c 0)..(virasoroDeltaChart c
                  (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)
                    c ((-R : ℝ) : ℂ)).re),
                lowerTaper (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem))
                  (gwUhat pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c R t *
                  (g t * pureSpin2Problem.cardyV (c / 12) t) *
                  lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  gw_slit_phase_weighted_bound pureSpin2Problem Q

/-- **FIVE-W step 1c-A (`cts:rosc-uncond` (4), `ctu:five`) at `w = 2, Q = 1`**: untruncated `R_osc`
band reduction at `pureSpin2Problem`. -/
theorem pureSpin2_rosc_band_untrunc (Q : LemmaQData pureSpin2Problem) :
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {N : ℕ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        LowerGoodCircle N R →
        LowerRadiusRange (gwJointC1 pureSpin2Problem Q) c R →
          |lowerPNodes N (lowerH pureSpin2Problem
              (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c g R) +
              pureSpin2Problem.gVac (c / 12) g / (2 * π * pureSpin2Problem.cardyNorm (c / 12) g) +
              lowerBand pureSpin2Problem (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem))
                (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem))
                (gwUhat pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c R g -
              2 * ((pureSpin2Problem.cardyNorm (c / 12) g)⁻¹ *
                ∫ t in Ioi (virasoroDeltaChart c 0),
                  g t * pureSpin2Problem.cardyV (c / 12) t *
                    lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
            C * (c⁻¹ * lowerEta pureSpin2Problem (gwPhi pureSpin2Problem.w pureSpin2Problem.hw
              (jetAmplitude_nullAmp pureSpin2Problem)) c g R + c ^ (-(4 / 3 : ℝ))) :=
  gw_rosc_band_untrunc pureSpin2Problem Q

/-- **FIVE-W step 1c-A reduction (`ctu:five`) at `w = 2, Q = 1` (`c₀* > 0`)**: reduces
`LowerPhaseStatementSharp` for `pureSpin2Problem` to the `R`-independent dual pairing bound. -/
theorem pureSpin2_lowerPhase_of_dual_pairing (Q : LemmaQData pureSpin2Problem)
    (hdual : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
      pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
      LowerViolator (gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) c T →
      T ≤ virasoroDeltaChart c (-virasoroAThr) →
        |2 * ((pureSpin2Problem.cardyNorm (c / 12) g)⁻¹ *
          ∫ t in Ioi (virasoroDeltaChart c 0),
            g t * pureSpin2Problem.cardyV (c / 12) t *
              lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
          C * c ^ (-(4 / 3 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp pureSpin2Problem
        (Mixtures.c0StarOf pureSpin2Problem.w pureSpin2Problem.hw pureSpin2Problem)
        (gamma0WA pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) C :=
  fixedWeight_lowerPhase_of_dual_pairing pureSpin2Problem Q hdual

/-! ### Section 7: FIVE-W step 1c-B (`cts:dual-id`, `ctu:weight`, `ctu:strip` (2)) at `w = 2, Q = 1` -/

/-- Exact subleading Cardy numerator at `w = 2, Q = 1` (`p = 1`, `4p² - 1 = 3`):
`gwV1 pureSpin2Problem x = -9 / (16 π x)` (`ctu:weight`, `ctu:V-exp`). -/
theorem pureSpin2_gwV1_eq (x : ℝ) :
    gwV1 pureSpin2Problem x = -(9 / (16 * π * x)) := by
  dsimp only [gwV1, pureSpin2Problem]
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [huniv, Finset.sum_singleton]
  simp only [Finset.card_empty, pow_zero, FixedWeightProblem.shiftSum, Finset.sum_empty]
  norm_num

/-- Exact slit weight `ω^{(2,1)}(x) = -9 / (16 π x)` at `w = 2, Q = 1` (`ctu:weight`). -/
theorem pureSpin2_gwOmega_eq (x : ℝ) :
    gwOmega pureSpin2Problem x = -(9 / (16 * π * x)) := by
  unfold gwOmega nullAmp
  rw [pureSpin2_gwV1_eq, pureSpin2Problem_nullPoly, div_one]

/-- Exact complex `K_{edge,1}` weight `b₂C^{(2)}(z) = -9 / (16 π z)` at `w = 2, Q = 1`
(`ctu:strip` (2), `ctu:main` Step 0). -/
theorem pureSpin2_gwB2C_eq (z : ℂ) :
    gwB2C pureSpin2Problem z = -(9 / (16 * (π : ℂ) * z)) := by
  unfold gwB2C
  simp only [pureSpin2Problem_w]
  norm_num; ring

/-- **FIVE-W step 1c-B (`cts:dual-id`, `ctu:five` lower half) at `w = 2, Q = 1`**:
unconditional `ε = c⁻²` Cauchy dual identity at `pureSpin2Problem` with `GoutWA 2 (nullAmp pureSpin2Problem)`
and `gwOmega pureSpin2Problem x = -9 / (16 π x)`. -/
theorem pureSpin2_dual_id_eps :
    ∃ cc C : ℝ, max 10000 (24 * pureSpin2Problem.totalShift) ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
          |(∫ t in Ioi (virasoroDeltaChart c 0),
              (g t * pureSpin2Problem.cardyV (c / 12) t / pureSpin2Problem.cardyNorm (c / 12) g) *
                ((1 - gwOmega pureSpin2Problem (√(3 * t / c)) / c) *
                  lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))) +
            (∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3),
              (g t * pureSpin2Problem.cardyV (c / 12) t / pureSpin2Problem.cardyNorm (c / 12) g) *
                fixedWeightDualW pureSpin2Problem c t)| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  fixedWeight_dual_id_eps pureSpin2Problem

/-- **FIVE-W step 1c-B (`ctu:weight`, `ctu:strip` (2)) at `w = 2, Q = 1`**:
holomorphic `V₁` and `K_{edge,1}` weights on `gwPhi` at `pureSpin2Problem`. -/
theorem pureSpin2_v1Weights_xp :
    let phi := gwPhi pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)
    ∃ r_xp B1 B2 : ℝ, 0 < r_xp ∧ 0 ≤ B1 ∧ 0 ≤ B2 ∧
      (∀ z ∈ ball (0 : ℂ) r_xp,
        DifferentiableAt ℂ (fun a => gwB1C pureSpin2Problem (virXPrime a)) z ∧
        DifferentiableAt ℂ (fun a => gwB2C pureSpin2Problem (virXPrime a)) z ∧
        xiStar / 2 ≤ (virXPrime z).re ∧
        (virXPrime z ^ 2 / 3 = virasoroXiInf (((2 : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) * z))) ∧
      (∀ z ∈ closedBall (0 : ℂ) (r_xp / 2),
        ‖gwB1C pureSpin2Problem (virXPrime z)‖ ≤ B1 ∧ ‖gwB2C pureSpin2Problem (virXPrime z)‖ ≤ B2) ∧
      (∀ {c x : ℝ}, 2 ≤ c → ‖lowerPhiInv phi c (x : ℂ)‖ < r_xp →
        (lowerPhiInv phi c (x : ℂ)).im = 0 → (phi c (x : ℂ)).im = 0 →
        (virXPrime (lowerPhiInv phi c (x : ℂ))).im = 0 ∧
        (virXPrime (lowerPhiInv phi c (x : ℂ))).re =
          √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c) ∧
        (gwB1C pureSpin2Problem (virXPrime (lowerPhiInv phi c (x : ℂ)))).im = 0 ∧
        (gwB2C pureSpin2Problem (virXPrime (lowerPhiInv phi c (x : ℂ)))).im = 0 ∧
        (gwB1C pureSpin2Problem (virXPrime (lowerPhiInv phi c (x : ℂ)))).re =
          gwOmega pureSpin2Problem (√(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c)) ∧
        (gwB2C pureSpin2Problem (virXPrime (lowerPhiInv phi c (x : ℂ)))).re =
          -(3 * (4 * ((pureSpin2Problem.w - 1 : ℕ) : ℝ) ^ 2 - 1)) /
            (16 * π * √(3 * virasoroDeltaChart c ((phi c (x : ℂ)).re) / c))) :=
  gw_v1Weights_xp pureSpin2Problem

/-- **FIVE-W step 1c-B (`cts:rosc-uncond`, `ctu:five`) at `w = 2, Q = 1`**:
dual tail-mass and band first-moment bounds at `pureSpin2Problem` on `(gwPhi, gwUhat, gwJointC1)`. -/
theorem pureSpin2_dual_mass (Q : LemmaQData pureSpin2Problem)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ gwJointC1 pureSpin2Problem Q) :
    let hA := jetAmplitude_nullAmp pureSpin2Problem
    let phi := gwPhi pureSpin2Problem.w pureSpin2Problem.hw hA
    ∃ cc K : ℝ, max (12 * pureSpin2Problem.totalShift) 10000 ≤ cc ∧ 0 ≤ K ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
          (-(virasoroAC c ^ 2) ≤ (phi c ((-R : ℝ) : ℂ)).re ∧
            (phi c ((-R : ℝ) : ℂ)).re ≤ 0 ∧
            virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re) ∧
          (∫ t in Ioi (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re), |fixedWeightDm pureSpin2Problem c g t|) ≤
            K * c ^ (-(1 / 3 : ℝ)) ∧
          (∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
            |fixedWeightDm pureSpin2Problem c g t| * |virasoroUT c t|) ≤ K * c ^ (1 / 3 : ℝ) :=
  gw_dual_mass pureSpin2Problem Q hc₂ hc₂1

/-! ### Section 8: FIVE-W step 1c-C (first half) (`cts:Kedge-outer`, `cts:rosc-uncond`, `ctu:five`) at `w = 2, Q = 1` -/

/-- **FIVE-W step 1c-C (`cts:Kedge-outer`, `ctu:main` Step 0) at `w = 2, Q = 1`**:
uniform outer bound `|gwKedge1Eps 2 (nullAmp pureSpin2Problem) c ε x'| ≤ C` on `x' ≥ ξ_* + δ_hi`. -/
theorem pureSpin2_kedge1_outer_of_delta {δ_hi : ℝ} (hδ_hi : 0 < δ_hi) :
    ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c ε x' : ℝ}, c₀ ≤ c → ε ∈ Ioo (0 : ℝ) (1 / 2) → xiStar + δ_hi ≤ x' →
        |gwKedge1Eps pureSpin2Problem.w (nullAmp pureSpin2Problem) c ε x'| ≤ C :=
  generalWeight_kedge1_outer_of_delta pureSpin2Problem hδ_hi

/-- **FIVE-W step 1c-C (`cts:dual-id`, `ctu:five` lower half) at `w = 2, Q = 1`**:
polynomial bound `|fixedWeightDualW pureSpin2Problem c t| ≤ C_W c³` on `t ≥ c (ξ_*/2)² / 3`. -/
theorem pureSpin2_dualW_bdd :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ {c t : ℝ}, 10000 ≤ c → c * (xiStar / 2) ^ 2 / 3 ≤ t →
      |fixedWeightDualW pureSpin2Problem c t| ≤ C_W * c ^ 3 :=
  fixedWeightDualW_bdd pureSpin2Problem

/-- **FIVE-W step 1c-C (`cts:Kedge-outer`, `ctu:five` lower half) at `w = 2, Q = 1`**:
outer dual estimate for `fixedWeightDualW pureSpin2Problem - lowerSc (GoutWA 2 (nullAmp pureSpin2Problem))`. -/
theorem pureSpin2_dual_outer_est {δ : ℝ} (hδ : 0 < δ) :
    ∃ cc D : ℝ, 10000 ≤ cc ∧ 0 ≤ D ∧ ∀ {c t₁ : ℝ} {m : ℝ → ℝ}, cc ≤ c →
      xiStar + δ ≤ √(3 * t₁ / c) → IntegrableOn m (Ioi t₁) →
        |∫ t in Ioi t₁, m t *
          (fixedWeightDualW pureSpin2Problem c t -
            lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
          D * c⁻¹ * ∫ t in Ioi t₁, |m t| :=
  fixedWeight_dual_outer_est pureSpin2Problem hδ

/-- **FIVE-W step 1c-C (`cts:rosc-uncond`, `ctu:five` lower half) at `w = 2, Q = 1`**:
omitted positive-lobe error bound on `(gwPhi, gwUhat, gwJointC1)`. -/
theorem pureSpin2_dual_lobe_bound (Q : LemmaQData pureSpin2Problem)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ gwJointC1 pureSpin2Problem Q) :
    let hA := jetAmplitude_nullAmp pureSpin2Problem
    let phi := gwPhi pureSpin2Problem.w pureSpin2Problem.hw hA
    ∃ cc : ℝ, Q.cQ ≤ cc ∧ ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
      c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
        virasoroDeltaChart c (phi c (R : ℂ)).re ≤ virasoroDeltaChart c 0 ∧
        |∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (phi c (R : ℂ)).re),
            fixedWeightDm pureSpin2Problem c g t * fixedWeightDualW pureSpin2Problem c t| ≤
          c ^ (-(4 / 3 : ℝ)) :=
  gw_dual_lobe_bound pureSpin2Problem Q hc₂ hc₂1

/-- **FIVE-W step 1c-C (`cts:rosc-uncond`, `cts:dual-id`, `ctu:five` lower half) at `w = 2, Q = 1`**:
slit-weight variation `E'` bound with `GoutWA 2 (nullAmp pureSpin2Problem)`. -/
theorem pureSpin2_dual_Eprime_bound :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ {c T : ℝ} {g : ℝ → ℝ} {ρ' K : ℝ},
      10000 ≤ c → pureSpin2Problem.totalShift ≤ c / 12 →
      pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
      -(virasoroAC c ^ 2) ≤ ρ' → ρ' ≤ 0 → 0 ≤ K →
      ∫ t in Ioi (virasoroDeltaChart c ρ'), |fixedWeightDm pureSpin2Problem c g t| ≤
        K * c ^ (-(1 / 3 : ℝ)) →
      ∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c ρ'),
          |fixedWeightDm pureSpin2Problem c g t| * |virasoroUT c t| ≤ K * c ^ (1 / 3 : ℝ) →
        IntegrableOn (fun t => fixedWeightDm pureSpin2Problem c g t *
            ((gwOmega pureSpin2Problem (√(3 * t / c)) - gwOmega pureSpin2Problem xiStar) *
              lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c))))
          (Ioi (virasoroDeltaChart c 0)) ∧
        |∫ t in Ioi (virasoroDeltaChart c 0), fixedWeightDm pureSpin2Problem c g t *
            ((gwOmega pureSpin2Problem (√(3 * t / c)) - gwOmega pureSpin2Problem xiStar) *
              lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
          Ce * K * c ^ (-(1 / 3 : ℝ)) :=
  gw_dual_Eprime_bound pureSpin2Problem

/-! ### 9. Step 1c-C (second half) instantiation: `gw_dual_window_pairing`, `gw_dual_pairing_bound`,
unconditional `LowerPhaseStatementSharp`, and `ctu:five` lower bound at `w = 2, Q = 1` (`c₀* > 0`) -/

/-- **FIVE-W step 1c-C (`cts:Kedge-signed`, `cts:combined-residual`) at `w = 2, Q = 1`**:
general-weight dual window pairing at `pureSpin2Problem`. -/
theorem pureSpin2_dual_window_pairing (Q : LemmaQData pureSpin2Problem) :
    let hA := jetAmplitude_nullAmp pureSpin2Problem
    let phi := gwPhi pureSpin2Problem.w pureSpin2Problem.hw hA
    ∃ rbar : ℝ, 0 < rbar ∧ ∀ {cl : ℝ}, 0 < cl → ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        cl * c ^ (2 / 3 : ℝ) ≤ R → R ≤ rbar * c ^ (2 / 3 : ℝ) →
          c * (xiStar / 2) ^ 2 / 3 ≤ virasoroDeltaChart c (phi c (R : ℂ)).re ∧
          |(∫ t in (virasoroDeltaChart c (phi c (R : ℂ)).re)..
                (virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re),
              (g t * pureSpin2Problem.cardyV (c / 12) t / pureSpin2Problem.cardyNorm (c / 12) g) *
                fixedWeightDualW pureSpin2Problem c t) +
            (∫ v in (0 : ℝ)..R, (lowerF pureSpin2Problem phi c g ((-v : ℝ) : ℂ)).re *
              Real.sin (4 / 3 * v ^ (3 / 2 : ℝ)))| ≤
            C * (c⁻¹ * lowerEta pureSpin2Problem phi c g R + c ^ (-(4 / 3 : ℝ))) :=
  gw_dual_window_pairing pureSpin2Problem Q

/-- **FIVE-W step 1c-C (`cts:rosc-uncond` (4), `ctu:five` lower half) at `w = 2, Q = 1`**:
unconditional `R`-independent dual pairing bound at `pureSpin2Problem` (`c₀* > 0`). -/
theorem pureSpin2_dual_pairing_bound (Q : LemmaQData pureSpin2Problem) :
    let hA := jetAmplitude_nullAmp pureSpin2Problem
    let phi := gwPhi pureSpin2Problem.w pureSpin2Problem.hw hA
    ∃ cc C : ℝ, Q.cQ ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        pureSpin2Problem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
          |2 * ((pureSpin2Problem.cardyNorm (c / 12) g)⁻¹ *
              ∫ t in Ioi (virasoroDeltaChart c 0),
                g t * pureSpin2Problem.cardyV (c / 12) t *
                  lowerSc (GoutWA pureSpin2Problem.w (nullAmp pureSpin2Problem)) c (√(3 * t / c)))| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  gw_dual_pairing_bound pureSpin2Problem Q

/-- **FIVE-W step 1c-C (`ctu:five` lower half) at `w = 2, Q = 1` (`c₀* > 0`)**:
unconditional sharp log-free `LowerPhaseStatementSharp` for `pureSpin2Problem` given `Q`. -/
theorem pureSpin2_lowerPhaseSharp (Q : LemmaQData pureSpin2Problem) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp pureSpin2Problem
        (Mixtures.c0StarOf pureSpin2Problem.w pureSpin2Problem.hw pureSpin2Problem)
        (gamma0WA pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) C :=
  generalWeight_lowerPhaseSharp pureSpin2Problem Q

/-- **FIVE-W step 1c-C (`ctu:five` lower half) at `w = 2, Q = 1` (`c₀* > 0`)**:
unconditional `Q`-free sharp log-free `LowerPhaseStatementSharp` for `pureSpin2Problem`. -/
theorem pureSpin2_lowerPhaseSharp_uncond :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp pureSpin2Problem
        (Mixtures.c0StarOf pureSpin2Problem.w pureSpin2Problem.hw pureSpin2Problem)
        (gamma0WA pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)) C :=
  generalWeight_lowerPhaseSharp_uncond pureSpin2Problem

/-- **Unconditional lower half of `ctu:five` (`ctu:main`, Paper II) at `w = 2, Q = 1` (`c₀* = α_tip (1 - 2/π) > 0`)**:
sharp five-term lower bound on `pureSpin2Problem.Delta_best c` with `O(c⁻¹)` remainder. -/
theorem pureSpin2_ctu_five_lower :
    let c0 := Mixtures.c0StarOf pureSpin2Problem.w pureSpin2Problem.hw pureSpin2Problem
    let γ0 := gamma0WA pureSpin2Problem.w pureSpin2Problem.hw (jetAmplitude_nullAmp pureSpin2Problem)
    ∃ Cm c₁ : ℝ, ∀ c : ℝ, c₁ ≤ c →
      c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + c0 + c1Langer * c ^ (-(1 / 3) : ℝ) +
        d2Of c0 γ0 * c ^ (-(2 / 3) : ℝ) - Cm * c ^ (-1 : ℝ) ≤
      pureSpin2Problem.Delta_best c :=
  generalWeight_ctu_five_lower pureSpin2Problem

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_c0Star_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_c0Star_eq

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_c0Star_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_c0Star_pos

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_strict_nonviolator_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_strict_nonviolator_eventually

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_signFree_band_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_signFree_band_nonvacuous

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_signFree_band_and_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_signFree_band_and_nodes

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerBoas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerBoas

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhase_of_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhase_of_comb

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_taper_truncation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_taper_truncation_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_slit_phase_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_slit_phase_window_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_slit_phase_weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_slit_phase_weighted_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_rosc_band_untrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_rosc_band_untrunc

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhase_of_dual_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhase_of_dual_pairing

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_gwOmega_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_gwOmega_eq

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_id_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_id_eps

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_v1Weights_xp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_v1Weights_xp

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_mass

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_kedge1_outer_of_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_kedge1_outer_of_delta

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dualW_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dualW_bdd

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_outer_est' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_outer_est

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_lobe_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_Eprime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_Eprime_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_window_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_window_pairing

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_dual_pairing_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhaseSharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhaseSharp

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhaseSharp_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_lowerPhaseSharp_uncond

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_ctu_five_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pureSpin2_ctu_five_lower
