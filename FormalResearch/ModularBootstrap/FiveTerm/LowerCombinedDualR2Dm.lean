module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Mass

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

noncomputable section

/-- `c^N exp(-α c^a) ≤ c^{-4/3}` eventually, for `α, a > 0`. -/
lemma exp_decay_event {α a : ℝ} (N : ℝ) (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ c : ℝ in atTop, c ^ N * Real.exp (-α * c ^ a) ≤ c ^ (-(4 / 3 : ℝ)) := by
  have hca : Tendsto (fun c : ℝ => c ^ a) atTop atTop := tendsto_rpow_atTop ha
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N + 4 / 3) / a) α hα).comp hca
  filter_upwards [h0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), eventually_gt_atTop (0 : ℝ)]
    with c hc hc0
  have hc' : (c ^ a) ^ ((N + 4 / 3) / a) * Real.exp (-α * c ^ a) ≤ 1 := hc
  rw [← Real.rpow_mul hc0.le, mul_div_cancel₀ _ ha.ne'] at hc'
  have hpos : 0 < c ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have h2 : c ^ (-(4 / 3 : ℝ)) = (c ^ (4 / 3 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
  rw [h2, ← one_div, le_div_iff₀ hpos]
  have h3 : c ^ (N + 4 / 3) = c ^ N * c ^ (4 / 3 : ℝ) := Real.rpow_add hc0 _ _
  rw [h3, mul_assoc, mul_comm (c ^ (4 / 3 : ℝ)), ← mul_assoc] at hc'
  exact hc'

/-- The normalised measure density `dm(t) = g(t) V(t) / M[g]`. -/
def virasoroDm (c : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g

section dm

variable {c T : ℝ} {g : ℝ → ℝ}

lemma virasoroDm_shift (hc : 10000 ≤ c) : virasoroProblem.totalShift ≤ c / 12 := by
  rw [virasoroProblem_totalShift]; linarith only [hc]

lemma virasoroDm_M_pos (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g) :
    0 < virasoroProblem.cardyNorm (c / 12) g :=
  cardyNorm_pos_of_nonzero (virasoroDm_shift hc) hwf.1 hwf.2.1

lemma virasoroDm_cont (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g) :
    ContinuousOn (virasoroDm c g) (Ici 0) :=
  ((hwf.1.cont.mul (continuous_cardyV virasoroProblem (c / 12)).continuousOn).div_const _)

lemma virasoroDm_abs_eq (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    {t : ℝ} (ht : 0 ≤ t) :
    |virasoroDm c g t| = |g t| * virasoroProblem.cardyV (c / 12) t /
      virasoroProblem.cardyNorm (c / 12) g := by
  unfold virasoroDm
  rw [abs_div, abs_mul, abs_of_nonneg (virasoroProblem.cardyV_nonneg (virasoroDm_shift hc) ht),
    abs_of_pos (virasoroDm_M_pos hc hwf)]

lemma virasoroDm_abs_int (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g) :
    IntegrableOn (fun t => |virasoroDm c g t|) (Ioi 0) := by
  have h := hwf.1.int_cardy.div_const (virasoroProblem.cardyNorm (c / 12) g)
  exact IntegrableOn.congr_fun h (fun t ht => (virasoroDm_abs_eq hc hwf (le_of_lt ht)).symm) measurableSet_Ioi

lemma virasoroDm_int (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g) :
    IntegrableOn (virasoroDm c g) (Ioi 0) := by
  refine (virasoroDm_abs_int hc hwf).mono' ?_ ?_
  · exact ((virasoroDm_cont hwf).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards with t; exact (Real.norm_eq_abs _).le

lemma virasoroDm_abs_total (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g) :
    ∫ t in Ioi 0, |virasoroDm c g t| = 1 := by
  have hM := virasoroDm_M_pos hc hwf
  have h : ∫ t in Ioi 0, |virasoroDm c g t| =
      ∫ t in Ioi 0, |g t| * virasoroProblem.cardyV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => virasoroDm_abs_eq hc hwf (le_of_lt ht))
  rw [h, MeasureTheory.integral_div]
  exact div_self hM.ne'

lemma virasoroDm_nonneg (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : T ≤ t) : 0 ≤ virasoroDm c g t := by
  unfold virasoroDm
  have := hwf.2.2.2 t htT
  have hV := virasoroProblem.cardyV_nonneg (virasoroDm_shift hc) ht0
  have hM := virasoroDm_M_pos hc hwf
  positivity

lemma virasoroDm_abs_eq_of_ge (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : T ≤ t) : |virasoroDm c g t| = virasoroDm c g t :=
  abs_of_nonneg (virasoroDm_nonneg hc hwf ht0 htT)

lemma virasoroDm_int_mul (hc : 10000 ≤ c) (hwf : virasoroProblem.IsWeaklyFeasible (c / 12) T g)
    {a K : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (hf : ContinuousOn f (Ioi a))
    (hb : ∀ t ∈ Ioi a, |f t| ≤ K) :
    IntegrableOn (fun t => virasoroDm c g t * f t) (Ioi a) := by
  have hint := ((virasoroDm_abs_int hc hwf).mono_set (Ioi_subset_Ioi ha)).mul_const K
  refine hint.mono' ?_ ?_
  · exact (((virasoroDm_cont hwf).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ha))).mul hf).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _)

end dm

/-- Mass and first-moment bounds for the weight `dm` beyond the window edge `t₋ = Δ_c(φ_c(-R))`,
for `R ∈ [c₂² c^{2/3}, 4 c₂² c^{2/3}]` with `4 c₂ ≤ virasoroC1`. -/
lemma virasoro_dual_mass {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ virasoroC1) :
    ∃ cc K : ℝ, 10000 ≤ cc ∧ 0 ≤ K ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        LowerViolator virasoroPhi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
          (-(virasoroAC c ^ 2) ≤ (virasoroPhi c ((-R : ℝ) : ℂ)).re ∧
            (virasoroPhi c ((-R : ℝ) : ℂ)).re ≤ 0 ∧
            virasoroDeltaChart c 0 ≤ virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re) ∧
          (∫ t in Ioi (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re), |virasoroDm c g t|) ≤
            K * c ^ (-(1 / 3 : ℝ)) ∧
          (∫ t in Ioc (virasoroDeltaChart c 0) (virasoroDeltaChart c (virasoroPhi c ((-R : ℝ) : ℂ)).re),
            |virasoroDm c g t| * |virasoroUT c t|) ≤ K * c ^ (1 / 3 : ℝ) := by
  obtain ⟨c_M, K_M, hcM_max, hKM_pos, hMom⟩ := virasoro_moments_any_radius
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := virasoroChart_holds
  have hc1 := virasoroC1_pos
  have hev : ∀ᶠ c : ℝ in atTop, 2 * Cφ ≤ c ^ (1 / 3 : ℝ) ∧ (virasoroAThr + 1) / c₂ ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧
      2 / virasoroC1 ^ 2 ≤ c ^ (2 / 3 : ℝ) := by
    have h13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h13.eventually_ge_atTop (2 * Cφ), h23.eventually_ge_atTop ((virasoroAThr + 1) / c₂ ^ 2),
      h23.eventually_ge_atTop (2 / virasoroC1 ^ 2)] with c h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨c0, hc0⟩ := eventually_atTop.1 hev
  let K₂ : ℝ := (1 + 2 * virasoroC1 ^ 2 / c₂ ^ 2) * K_M
  let K₃ : ℝ := (|airyZero 1| + 1) + virasoroC1 ^ 2 * K_M
  let K : ℝ := K₂ + K₃
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  refine ⟨max (max c_M cc_ch) (max c0 10000), K, (le_max_right _ _).trans (le_max_right _ _),
    add_nonneg hK₂ hK₃, fun {c T R g} hc hwf hviol hT_hi hR_lo hR_hi => ?_⟩
  have hc_M : c_M ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_ch : cc_ch ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc10000 : 10000 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0pos : 0 < c := by linarith only [hc10000]
  obtain ⟨h1, h2, h3⟩ := hc0 c hc_0
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0pos _
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0pos _
  have hc13_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hc10000]) (by norm_num)
  set Rb : ℝ := lowerRmin virasoroC1 c with hRb_def
  have hRb_eq : Rb = virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := rfl
  have hRb_range : LowerRadiusRange virasoroC1 c Rb := by
    refine ⟨le_rfl, ?_⟩
    unfold lowerRmax; rw [hRb_eq]
    have := mul_pos (pow_pos hc1 2) hc23
    linarith only [this]
  obtain ⟨hT_lo, hT_a1, hAThr_Rb, hRb_A2, hT_Rb, hB12, hB1nn, hB2nn, hM_pos, _⟩ :=
    hMom hc_M hwf hviol hT_hi hRb_range
  obtain ⟨_, hφ_im, hφ_bd, _, _⟩ := hch c hc_ch
  have hCφ_le : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hc0pos.le, ← div_eq_mul_inv, div_le_iff₀ hc13]; linarith only [h1]
  have h4c2 : 4 * c₂ ^ 2 ≤ virasoroC1 ^ 2 / 4 := by nlinarith only [hc₂, hc₂1]
  have hc2_23 : c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≥ virasoroAThr + 1 := by
    have := (div_le_iff₀ (by positivity : 0 < c₂ ^ 2)).1 h2
    linarith only [this]
  have hc1_23 : virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) ≥ 2 := by
    have := (div_le_iff₀ (by positivity : 0 < virasoroC1 ^ 2)).1 h3
    linarith only [this]
  have hAThr_pos := virasoroAThr_pos
  have hR_ge : virasoroAThr + 1 ≤ R := hc2_23.trans hR_lo
  have hR0 : 0 < R := by linarith only [hR_ge, hAThr_pos]
  have hR_le_Rb : R + 1 / 2 ≤ Rb := by
    have h4 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ virasoroC1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h4c2 hc23.le
    rw [hRb_eq]; nlinarith only [h4, hR_hi, hc1_23]
  have hR_rmax : R ≤ lowerRmax virasoroC1 c := by
    unfold lowerRmax
    have := mul_pos (pow_pos hc1 2) hc23
    have h4 : R ≤ Rb := by linarith only [hR_le_Rb]
    rw [hRb_eq] at h4
    linarith only [h4, this]
  have hφR : ‖virasoroPhi c ((-R : ℝ) : ℂ) - ((-R : ℝ) : ℂ)‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) :=
    (hφ_bd _ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0]; exact hR_rmax)).1
  set ρ' : ℝ := (virasoroPhi c ((-R : ℝ) : ℂ)).re with hρ'_def
  have hre : |ρ' + R| ≤ 1 / 2 := by
    have h := Complex.abs_re_le_norm (virasoroPhi c ((-R : ℝ) : ℂ) - ((-R : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have h' : |ρ' - (-R)| ≤ 1 / 2 := h.trans (hφR.trans hCφ_le)
    rwa [sub_neg_eq_add] at h'
  have hρ_hi : ρ' ≤ -virasoroAThr - 1 / 2 := by
    have := (abs_le.1 hre).2; linarith only [this, hR_ge]
  have hρ_lo : -Rb ≤ ρ' := by
    have := (abs_le.1 hre).1; linarith only [this, hR_le_Rb]
  have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  have hsA := virasoroDeltaChart_strictAnti hc0pos
  have hmemA : ∀ u : ℝ, -(virasoroAC c ^ 2) ≤ u → u ≤ virasoroAC c ^ 2 →
      u ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) := fun u h1 h2 => ⟨h1, h2⟩
  have hρ_A2 : -(virasoroAC c ^ 2) ≤ ρ' := by linarith only [hρ_lo, hRb_A2]
  have hρ_nonpos : ρ' ≤ 0 := by linarith only [hρ_hi, hAThr_pos]
  have hthr_A2 : -(virasoroAC c ^ 2) ≤ -virasoroAThr := by linarith only [hAThr_Rb, hRb_A2]
  have hRb_pos : 0 < Rb := by rw [hRb_eq]; exact mul_pos (pow_pos hc1 2) hc23
  set tm : ℝ := virasoroDeltaChart c ρ' with htm_def
  set tb : ℝ := virasoroDeltaChart c (-Rb) with htb_def
  set t0 : ℝ := virasoroDeltaChart c 0 with ht0_def
  have ht0_pos : 0 < t0 := virasoroDeltaChart_pos hc0pos (by rw [abs_zero]; exact hA2_nn)
  have hthr_le_tm : virasoroDeltaChart c (-virasoroAThr) ≤ tm :=
    hsA.antitoneOn (hmemA _ hρ_A2 (hρ_nonpos.trans hA2_nn)) (hmemA _ hthr_A2 (by linarith only [hAThr_pos, hA2_nn]))
      (by linarith only [hρ_hi])
  have hT_tm : T ≤ tm := hT_hi.trans hthr_le_tm
  have ht0_tm : t0 ≤ tm :=
    hsA.antitoneOn (hmemA _ hρ_A2 (hρ_nonpos.trans hA2_nn)) (hmemA _ (by linarith only [hA2_nn]) hA2_nn) hρ_nonpos
  have htm_tb : tm ≤ tb :=
    hsA.antitoneOn (hmemA _ (by linarith only [hRb_A2, hRb_pos]) (by linarith only [hRb_pos, hA2_nn]))
      (hmemA _ hρ_A2 (hρ_nonpos.trans hA2_nn)) hρ_lo
  have hT_tb : T ≤ tb := hT_tm.trans htm_tb
  have ht0_T : t0 ≤ T := hT_lo
  have hT_pos : 0 < T := ht0_pos.trans_le ht0_T
  have hbt : ∀ t, t0 ≤ t → t ≤ tb → virasoroUT c t ∈ Icc (-Rb) 0 ∧ virasoroDeltaChart c (virasoroUT c t) = t :=
    fun t h1 h2 => virasoroUT_between hc0pos (a := -Rb) (b := 0) (by linarith only [hRb_A2]) hA2_nn
      (by linarith only [hRb_pos]) h1 h2
  refine ⟨⟨hρ_A2, hρ_nonpos, ht0_tm⟩, ?_⟩
  set M := virasoroProblem.cardyNorm (c / 12) g with hM_def
  have hdm_ut : ∀ t, (-virasoroUT c t) * virasoroDm c g t =
      M⁻¹ * ((-virasoroUT c t) * (g t * virasoroProblem.cardyV (c / 12) t)) := fun t => by
    unfold virasoroDm; rw [← hM_def, div_eq_inv_mul]; ring
  have hB1_eq : ∫ t in Ioc T tb, (-virasoroUT c t) * virasoroDm c g t = Rb * virasoroBandB1 c Rb T g := by
    have e1 : ∫ t in Ioc T tb, (-virasoroUT c t) * virasoroDm c g t =
        M⁻¹ * ∫ t in T..tb, (-virasoroUT c t) * (g t * virasoroProblem.cardyV (c / 12) t) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t _ => hdm_ut t), MeasureTheory.integral_const_mul,
        intervalIntegral.integral_of_le hT_tb]
    rw [e1]; unfold virasoroBandB1; rw [← htb_def, ← hM_def]
    field_simp
  have hB2_eq : ∫ t in Ioi tb, virasoroDm c g t = virasoroBandB2 c Rb g := by
    unfold virasoroBandB2
    rw [integral_Ici_eq_integral_Ioi, ← htb_def, ← hM_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold virasoroDm; rw [← hM_def, div_eq_inv_mul]
  have hdm_nn : ∀ t, T ≤ t → 0 ≤ virasoroDm c g t := fun t ht =>
    virasoroDm_nonneg hc10000 hwf (hT_pos.le.trans ht) ht
  have hũ_cont : ContinuousOn (virasoroUT c) (Icc t0 tb) :=
    virasoroUT_continuousOn_band hc0pos (a := -Rb) (b := 0) (by linarith only [hRb_pos])
      (by linarith only [hRb_A2]) hA2_nn
  have hdm_cont : ContinuousOn (virasoroDm c g) (Ici 0) := virasoroDm_cont hwf
  have hint_udm : IntegrableOn (fun t => (-virasoroUT c t) * virasoroDm c g t) (Ioc T tb) := by
    have hcont : ContinuousOn (fun t => (-virasoroUT c t) * virasoroDm c g t) (Icc T tb) :=
      ((hũ_cont.mono (Icc_subset_Icc_left ht0_T)).neg).mul
        (hdm_cont.mono (fun t ht => hT_pos.le.trans ht.1))
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdm_int_gt : ∀ {a : ℝ}, 0 ≤ a → IntegrableOn (virasoroDm c g) (Ioi a) := fun {a} ha =>
    (virasoroDm_int hc10000 hwf).mono_set (Ioi_subset_Ioi ha)
  have habs_int_gt : ∀ {a : ℝ}, 0 ≤ a → IntegrableOn (fun t => |virasoroDm c g t|) (Ioi a) := fun {a} ha =>
    (virasoroDm_abs_int hc10000 hwf).mono_set (Ioi_subset_Ioi ha)
  have hnn_ut : ∀ t, t0 ≤ t → t ≤ tb → 0 ≤ -virasoroUT c t := fun t h1 h2 => by
    have := (hbt t h1 h2).1.2; linarith only [this]
  -- the key moment: `∫_{Ioc T tb} (-ũ) dm = Rb * B1`
  have hmom : ∫ t in Ioc T tb, (-virasoroUT c t) * virasoroDm c g t ≤ Rb * (K_M * c ^ (-(1 / 3 : ℝ))) := by
    rw [hB1_eq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hB12, hB2nn]) hRb_pos.le
  have hnn_mom : ∀ t ∈ Ioc T tb, 0 ≤ (-virasoroUT c t) * virasoroDm c g t := fun t ht =>
    mul_nonneg (hnn_ut t (ht0_T.trans ht.1.le) ht.2) (hdm_nn t ht.1.le)
  have hmono_Tb : ∀ {a : ℝ}, T ≤ a → a ≤ tb →
      ∫ t in Ioc a tb, (-virasoroUT c t) * virasoroDm c g t ≤
        ∫ t in Ioc T tb, (-virasoroUT c t) * virasoroDm c g t := fun {a} ha _ =>
    setIntegral_mono_set hint_udm
      (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) hnn_mom)
      (Filter.Eventually.of_forall (fun x hx => Ioc_subset_Ioc_left ha hx))
  -- (ii) far mass
  have hR'_ge : R / 2 ≤ -ρ' := by
    have := (abs_le.1 hre).2; linarith only [this, hR_ge, hAThr_pos]
  have hR'_pos : 0 < -ρ' := by linarith only [hR'_ge, hR0]
  have hut_le : ∀ t, tm < t → t ≤ tb → -ρ' ≤ -virasoroUT c t := fun t h1 h2 => by
    by_contra hlt
    push Not at hlt
    have hu_mem := (hbt t (ht0_tm.trans h1.le) h2).1
    have hlt' : ρ' < virasoroUT c t := by linarith only [hlt]
    have := hsA (hmemA _ hρ_A2 (hρ_nonpos.trans hA2_nn))
      (hmemA _ (by linarith only [hu_mem.1, hRb_A2]) (by linarith only [hu_mem.2, hA2_nn])) hlt'
    rw [(hbt t (ht0_tm.trans h1.le) h2).2] at this
    linarith only [this, h1]
  have hmass_mid : ∫ t in Ioc tm tb, virasoroDm c g t ≤ (-ρ')⁻¹ * (Rb * (K_M * c ^ (-(1 / 3 : ℝ)))) := by
    have hpt : ∀ t ∈ Ioc tm tb, virasoroDm c g t ≤ (-ρ')⁻¹ * ((-virasoroUT c t) * virasoroDm c g t) := by
      intro t ht
      have hd := hdm_nn t (hT_tm.trans ht.1.le)
      calc virasoroDm c g t = (-ρ')⁻¹ * ((-ρ') * virasoroDm c g t) := by
            rw [← mul_assoc, inv_mul_cancel₀ hR'_pos.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hut_le t ht.1 ht.2) hd)
              (inv_nonneg.2 hR'_pos.le)
    have hint_mid : IntegrableOn (virasoroDm c g) (Ioc tm tb) :=
      (hdm_int_gt (ht0_pos.trans_le ht0_tm).le).mono_set Ioc_subset_Ioi_self
    have hint_g : IntegrableOn (fun t => (-ρ')⁻¹ * ((-virasoroUT c t) * virasoroDm c g t)) (Ioc tm tb) :=
      (hint_udm.mono_set (Ioc_subset_Ioc_left hT_tm)).const_mul _
    calc ∫ t in Ioc tm tb, virasoroDm c g t
        ≤ ∫ t in Ioc tm tb, (-ρ')⁻¹ * ((-virasoroUT c t) * virasoroDm c g t) :=
          setIntegral_mono_on hint_mid hint_g measurableSet_Ioc hpt
      _ = (-ρ')⁻¹ * ∫ t in Ioc tm tb, (-virasoroUT c t) * virasoroDm c g t :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (-ρ')⁻¹ * (Rb * (K_M * c ^ (-(1 / 3 : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((hmono_Tb hT_tm htm_tb).trans hmom) (inv_nonneg.2 hR'_pos.le)
  have hratio : (-ρ')⁻¹ * Rb ≤ 2 * virasoroC1 ^ 2 / c₂ ^ 2 := by
    have hlo : c₂ ^ 2 * c ^ (2 / 3 : ℝ) / 2 ≤ -ρ' := by linarith only [hR'_ge, hR_lo]
    have hpos : 0 < c₂ ^ 2 * c ^ (2 / 3 : ℝ) / 2 := by positivity
    calc (-ρ')⁻¹ * Rb = Rb / (-ρ') := by rw [inv_mul_eq_div]
      _ ≤ Rb / (c₂ ^ 2 * c ^ (2 / 3 : ℝ) / 2) := div_le_div_of_nonneg_left hRb_pos.le hpos hlo
      _ = 2 * virasoroC1 ^ 2 / c₂ ^ 2 := by rw [hRb_eq]; field_simp
  have hfar : ∫ t in Ioi tm, |virasoroDm c g t| ≤ K₂ * c ^ (-(1 / 3 : ℝ)) := by
    have hpos_tm : 0 ≤ tm := (ht0_pos.trans_le ht0_tm).le
    have habs_eq : ∀ a : ℝ, tm ≤ a → ∀ t ∈ Ioi a, |virasoroDm c g t| = virasoroDm c g t := fun a ha t ht =>
      virasoroDm_abs_eq_of_ge hc10000 hwf (hpos_tm.trans (ha.trans (le_of_lt ht)))
        (hT_tm.trans (ha.trans (le_of_lt ht)))
    have hsplit : ∫ t in Ioi tm, |virasoroDm c g t| =
        (∫ t in Ioc tm tb, |virasoroDm c g t|) + ∫ t in Ioi tb, |virasoroDm c g t| := by
      rw [← Ioc_union_Ioi_eq_Ioi htm_tb]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((habs_int_gt hpos_tm).mono_set Ioc_subset_Ioi_self)
        ((habs_int_gt hpos_tm).mono_set (Ioi_subset_Ioi htm_tb))
    have e1 : ∫ t in Ioc tm tb, |virasoroDm c g t| = ∫ t in Ioc tm tb, virasoroDm c g t :=
      setIntegral_congr_fun measurableSet_Ioc (fun t ht => habs_eq tm le_rfl t ht.1)
    have e2 : ∫ t in Ioi tb, |virasoroDm c g t| = ∫ t in Ioi tb, virasoroDm c g t :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => habs_eq tb htm_tb t ht)
    rw [hsplit, e1, e2, hB2_eq]
    have hB1' : (-ρ')⁻¹ * (Rb * (K_M * c ^ (-(1 / 3 : ℝ)))) ≤ 2 * virasoroC1 ^ 2 / c₂ ^ 2 * (K_M * c ^ (-(1 / 3 : ℝ))) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hratio (by positivity)
    have hB2' : virasoroBandB2 c Rb g ≤ K_M * c ^ (-(1 / 3 : ℝ)) := by linarith only [hB12, hB1nn]
    dsimp only [K₂]
    nlinarith only [hmass_mid, hB1', hB2']
  have hK₂c : K₂ * c ^ (-(1 / 3 : ℝ)) ≤ K * c ^ (-(1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hK₃]) (Real.rpow_nonneg hc0pos.le _)
  refine ⟨hfar.trans hK₂c, ?_⟩
  -- (iii) first moment
  have hpos_t0 : 0 ≤ t0 := ht0_pos.le
  have hint_prod : IntegrableOn (fun t => |virasoroDm c g t| * |virasoroUT c t|) (Ioc t0 tm) := by
    have hcont : ContinuousOn (fun t => |virasoroDm c g t| * |virasoroUT c t|) (Icc t0 tm) :=
      ((hdm_cont.mono (fun t (ht : t ∈ Icc t0 tm) => (hpos_t0.trans ht.1 : 0 ≤ t))).abs).mul
        ((hũ_cont.mono (Icc_subset_Icc_right htm_tb)).abs)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : ∫ t in Ioc t0 tm, |virasoroDm c g t| * |virasoroUT c t| =
      (∫ t in Ioc t0 T, |virasoroDm c g t| * |virasoroUT c t|) +
        ∫ t in Ioc T tm, |virasoroDm c g t| * |virasoroUT c t| := by
    rw [← Ioc_union_Ioc_eq_Ioc ht0_T hT_tm]
    exact setIntegral_union (Set.disjoint_left.2 (fun x hx1 hx2 => by linarith only [hx1.2, hx2.1]))
      measurableSet_Ioc (hint_prod.mono_set (Ioc_subset_Ioc_right hT_tm))
      (hint_prod.mono_set (Ioc_subset_Ioc_left ht0_T))
  have hpiece1 : ∫ t in Ioc t0 T, |virasoroDm c g t| * |virasoroUT c t| ≤ virasoroAThr := by
    have hpt : ∀ t ∈ Ioc t0 T, |virasoroDm c g t| * |virasoroUT c t| ≤ virasoroAThr * |virasoroDm c g t| := by
      intro t ht
      have hu := (virasoroUT_between hc0pos (a := -virasoroAThr) (b := 0) hthr_A2 hA2_nn
        (by linarith only [hAThr_pos]) ht.1.le (ht.2.trans hT_hi)).1
      have : |virasoroUT c t| ≤ virasoroAThr := abs_le.2 ⟨hu.1, by linarith only [hu.2, hAThr_pos]⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have habs_Ioc : IntegrableOn (fun t => |virasoroDm c g t|) (Ioc t0 T) :=
      (habs_int_gt hpos_t0).mono_set Ioc_subset_Ioi_self
    calc ∫ t in Ioc t0 T, |virasoroDm c g t| * |virasoroUT c t|
        ≤ ∫ t in Ioc t0 T, virasoroAThr * |virasoroDm c g t| :=
          setIntegral_mono_on (hint_prod.mono_set (Ioc_subset_Ioc_right hT_tm)) (habs_Ioc.const_mul _)
            measurableSet_Ioc hpt
      _ = virasoroAThr * ∫ t in Ioc t0 T, |virasoroDm c g t| := MeasureTheory.integral_const_mul _ _
      _ ≤ virasoroAThr * ∫ t in Ioi 0, |virasoroDm c g t| := by
          refine mul_le_mul_of_nonneg_left ?_ hAThr_pos.le
          exact setIntegral_mono_set (virasoroDm_abs_int hc10000 hwf)
            (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
              (fun t _ => abs_nonneg _))
            (Filter.Eventually.of_forall (fun x hx => lt_of_lt_of_le ht0_pos hx.1.le))
      _ = virasoroAThr := by rw [virasoroDm_abs_total hc10000 hwf, mul_one]
  have hpiece2 : ∫ t in Ioc T tm, |virasoroDm c g t| * |virasoroUT c t| ≤
      Rb * (K_M * c ^ (-(1 / 3 : ℝ))) := by
    have e : ∫ t in Ioc T tm, |virasoroDm c g t| * |virasoroUT c t| =
        ∫ t in Ioc T tm, (-virasoroUT c t) * virasoroDm c g t := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      have h1 : |virasoroDm c g t| = virasoroDm c g t :=
        virasoroDm_abs_eq_of_ge hc10000 hwf (hT_pos.le.trans ht.1.le) ht.1.le
      have h2 : |virasoroUT c t| = -virasoroUT c t :=
        abs_of_nonpos (by have := hnn_ut t (ht0_T.trans ht.1.le) (ht.2.trans htm_tb); linarith only [this])
      simp only [h1, h2]; ring
    rw [e]
    refine le_trans ?_ hmom
    exact setIntegral_mono_set hint_udm
      (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) hnn_mom)
      (Filter.Eventually.of_forall (fun x hx => Ioc_subset_Ioc_right htm_tb hx))
  rw [hsplit]
  have hAeq : virasoroAThr = |airyZero 1| + 1 := rfl
  have hpow : Rb * (K_M * c ^ (-(1 / 3 : ℝ))) = virasoroC1 ^ 2 * K_M * c ^ (1 / 3 : ℝ) := by
    rw [hRb_eq]
    have : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hc0pos]; norm_num
    calc virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) * (K_M * c ^ (-(1 / 3 : ℝ)))
        = virasoroC1 ^ 2 * K_M * (c ^ (2 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by ring
      _ = _ := by rw [this]
  calc _ ≤ virasoroAThr + Rb * (K_M * c ^ (-(1 / 3 : ℝ))) := add_le_add hpiece1 hpiece2
    _ = virasoroAThr + virasoroC1 ^ 2 * K_M * c ^ (1 / 3 : ℝ) := by rw [hpow]
    _ ≤ K₃ * c ^ (1 / 3 : ℝ) := by
        dsimp only [K₃]
        rw [← hAeq]
        nlinarith only [hc13_ge1, hAThr_pos]
    _ ≤ K * c ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hK₂]) hc13.le

end
end FormalResearch.ModularBootstrap.FiveTerm
