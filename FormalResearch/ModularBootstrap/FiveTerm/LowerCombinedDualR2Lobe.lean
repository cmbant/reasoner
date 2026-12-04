module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Dm

/-!
# Omitted Positive-Lobe Error and Dual Identity Wrapper (`LowerCombinedDualR2Lobe`)

Generalises the `ε = c⁻²` dual identity in `dm` notation, chart closeness `|(φ_c x).re - x| ≤ 1/2`,
and the omitted positive-lobe estimate (`cts:rosc-uncond`, `cts:dual-id`, `ctu:five` lower half)
over any `(prob : FixedWeightProblem)`, `D : RoscDiscData prob`, and `LowerChart`, instantiates
at `(gwPhi, gwUhat, gwJointC1 prob Q)`, and re-derives every Virasoro declaration verbatim:

* `fixedWeight_dual_id_eps_dm`, `virasoro_dual_id_eps`: `ε = c⁻²` Cauchy dual identity in `dm`
  notation with `O(c^{-4/3})` remainder;
* `lowerChart_phi_re_close`, `gw_phi_re_close`, `virasoro_phi_re_close`: `|(φ_c x).re - x| ≤ 1/2`
  on `|x| ≤ lowerRmax c1 c`;
* `fixedWeight_dual_lobe_bound`, `gw_dual_lobe_bound`, `dual_lobe_bound`: `O(c^{-4/3})` bound on
  the omitted positive lobe `[c (ξ_*/2)² / 3, Δ_c(φ_c(R).re)]`.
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

noncomputable section

lemma virasoroDelta0_eq {c : ℝ} : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
  rw [virasoroDeltaChart_zero]; unfold xiBar; ring

/-- General fixed-weight dual identity at `ε = c⁻²`, in the notation `fixedWeightDm`, `gwOmega`,
`lowerSc (GoutWA prob.w (nullAmp prob))`, and `fixedWeightDualW prob`
(`cts:dual-id`, `ctu:five` lower half). -/
lemma fixedWeight_dual_id_eps_dm (prob : FixedWeightProblem) :
    ∃ cc C : ℝ, max 10000 (24 * prob.totalShift) ≤ cc ∧ 0 ≤ C ∧
      ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
          |(∫ t in Ioi (virasoroDeltaChart c 0), fixedWeightDm prob c g t *
                ((1 - gwOmega prob (√(3 * t / c)) / c) *
                  lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))) +
            ∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3),
              fixedWeightDm prob c g t * fixedWeightDualW prob c t| ≤
            C * c ^ (-(4 / 3 : ℝ)) :=
  fixedWeight_dual_id_eps prob

/-- The dual identity at `ε = c⁻²`, in the notation `dm`, `ω`, `s_c`, `virasoroDualW`
(re-derived from `fixedWeight_dual_id_eps_dm virasoroProblem`). -/
lemma virasoro_dual_id_eps :
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧ ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        |(∫ t in Ioi (virasoroDeltaChart c 0), virasoroDm c g t *
              ((1 - virasoroOmega (√(3 * t / c)) / c) * lowerSc Gout c (√(3 * t / c)))) +
          ∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3), virasoroDm c g t * virasoroDualW c t| ≤
          C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨cc, C, hcc, hC, hD⟩ := fixedWeight_dual_id_eps_dm virasoroProblem
  refine ⟨cc, C, (le_max_left _ _).trans hcc, hC, fun {c T g} hc hwf => ?_⟩
  have h := hD hc hwf
  have h1 : (∫ t in Ioi (virasoroDeltaChart c 0), virasoroDm c g t *
        ((1 - virasoroOmega (√(3 * t / c)) / c) * lowerSc Gout c (√(3 * t / c)))) =
      ∫ t in Ioi (virasoroDeltaChart c 0), fixedWeightDm virasoroProblem c g t *
        ((1 - gwOmega virasoroProblem (√(3 * t / c)) / c) *
          lowerSc (GoutWA virasoroProblem.w (nullAmp virasoroProblem)) c (√(3 * t / c))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [virasoroProblem_w, goutWA_virasoroProblem_eq, gwOmega_virasoroProblem]; rfl
  have h2 : (∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3), virasoroDm c g t * virasoroDualW c t) =
      ∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3),
        fixedWeightDm virasoroProblem c g t * fixedWeightDualW virasoroProblem c t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [fixedWeightDualW_virasoroProblem]; rfl
  rw [h1, h2]
  exact h

lemma log_mul_rpow_neg_le' {c' α : ℝ} (hc' : 1 ≤ c') (hα : 0 < α) :
    c' ^ (-α) * Real.log c' ≤ (2 / α) * c' ^ (-(α / 2)) := by
  have hc'_pos : 0 < c' := by linarith
  have hlog : (α / 2) * Real.log c' ≤ c' ^ (α / 2) := by
    have := Real.log_le_rpow_div hc'_pos.le (by positivity : 0 < α / 2)
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have hlog' : Real.log c' ≤ (2 / α) * c' ^ (α / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; nlinarith only [hlog]
  calc c' ^ (-α) * Real.log c' ≤ c' ^ (-α) * ((2 / α) * c' ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hc'_pos.le _)
    _ = (2 / α) * (c' ^ (-α) * c' ^ (α / 2)) := by ring
    _ = (2 / α) * c' ^ (-(α / 2)) := by
        rw [← Real.rpow_add hc'_pos]; congr 2; ring

/-- `exp_decay_event` with a constant prefactor. -/
lemma exp_decay_event_const {α a : ℝ} (K N : ℝ) (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ c : ℝ in atTop, K * (c ^ N * Real.exp (-α * c ^ a)) ≤ c ^ (-(4 / 3 : ℝ)) := by
  have hca : Tendsto (fun c : ℝ => c ^ a) atTop atTop := tendsto_rpow_atTop ha
  have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N + 4 / 3) / a) α hα).comp hca).const_mul K
  rw [mul_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), eventually_gt_atTop (0 : ℝ)]
    with c hc hc0
  have hc' : K * ((c ^ a) ^ ((N + 4 / 3) / a) * Real.exp (-α * c ^ a)) ≤ 1 := hc
  rw [← Real.rpow_mul hc0.le, mul_div_cancel₀ _ ha.ne'] at hc'
  have hpos : 0 < c ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have h2 : c ^ (-(4 / 3 : ℝ)) = (c ^ (4 / 3 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
  rw [h2, ← one_div, le_div_iff₀ hpos]
  have h3 : c ^ (N + 4 / 3) = c ^ N * c ^ (4 / 3 : ℝ) := Real.rpow_add hc0 _ _
  rw [h3] at hc'
  nlinarith only [hc']

/-- Any `LowerChart` moves real points by at most `1/2` on `|x| ≤ lowerRmax c1 c`. -/
lemma lowerChart_phi_re_close {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hchart : LowerChart c0 γ0 c1 phi uhat) :
    ∃ cc : ℝ, 10000 ≤ cc ∧ ∀ {c x : ℝ}, cc ≤ c → |x| ≤ lowerRmax c1 c →
      |(phi c (x : ℂ)).re - x| ≤ 1 / 2 := by
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := hchart
  refine ⟨max (max cc_ch (8 * Cφ ^ 3 + 1)) 10000, le_max_right _ _, fun {c x} hc hx => ?_⟩
  have hc_ch : cc_ch ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_C : 8 * Cφ ^ 3 + 1 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc10000 : 10000 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc10000]
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hcube : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have h2C : 2 * Cφ ≤ c ^ (1 / 3 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hc13.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [hcube] at this
    nlinarith only [this, hc_C, hCφ, pow_nonneg hCφ 3]
  have hCφ_le : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ hc13]; linarith only [h2C]
  obtain ⟨_, _, hφ_bd, _, _⟩ := hch c hc_ch
  have hb := (hφ_bd (x : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)).1
  have h := Complex.abs_re_le_norm (phi c (x : ℂ) - (x : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  exact h.trans (hb.trans hCφ_le)

/-- Instantiation of `lowerChart_phi_re_close` at `gwPhi` and `gwC1`. -/
lemma gw_phi_re_close (prob : FixedWeightProblem) :
    let hA := jetAmplitude_nullAmp prob
    ∃ cc : ℝ, 10000 ≤ cc ∧ ∀ {c x : ℝ}, cc ≤ c →
      |x| ≤ lowerRmax (gwC1 prob.w prob.hw hA) c →
      |(gwPhi prob.w prob.hw hA c (x : ℂ)).re - x| ≤ 1 / 2 :=
  lowerChart_phi_re_close (generalWeight_lowerChart_WA prob.w prob.hw (jetAmplitude_nullAmp prob))

/-- `φ_c` moves real points by at most `1/2` on `|x| ≤ lowerRmax virasoroC1 c`
(re-derived from `lowerChart_phi_re_close virasoroChart_holds`). -/
lemma virasoro_phi_re_close :
    ∃ cc : ℝ, 10000 ≤ cc ∧ ∀ {c x : ℝ}, cc ≤ c → |x| ≤ lowerRmax virasoroC1 c →
      |(virasoroPhi c (x : ℂ)).re - x| ≤ 1 / 2 :=
  lowerChart_phi_re_close virasoroChart_holds

/-- General fixed-weight omitted positive-lobe bound (`cts:rosc-uncond`, `ctu:five` lower half):
the omitted positive lobe `[c (ξ_*/2)² / 3, Δ_c(φ_c(R).re)]` contributes at most `c^{-4/3}`
to the dual pairing over any `(prob, D : RoscDiscData prob, LowerChart)`. -/
lemma fixedWeight_dual_lobe_bound (prob : FixedWeightProblem) (D : RoscDiscData prob)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hc1_pos : 0 < c1) (hc1_b : 10 * c1 ≤ D.b_disc)
    (hchart : LowerChart c0 γ0 c1 phi uhat)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ c1) :
    ∃ cc : ℝ, D.c_disc ≤ cc ∧ ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      prob.IsWeaklyFeasible (c / 12) T g →
      c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
        virasoroDeltaChart c (phi c (R : ℂ)).re ≤ virasoroDeltaChart c 0 ∧
        |∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (phi c (R : ℂ)).re),
            fixedWeightDm prob c g t * fixedWeightDualW prob c t| ≤ c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨c_om, C_gap, κ_gap, hcom_disc, hCgap, hκgap, hom⟩ :=
    fixedWeight_omitted_lobe_mass prob D (phi := phi)
  obtain ⟨cc_pc, _, hpc⟩ := lowerChart_phi_re_close hchart
  obtain ⟨C_W, hCW_pos, hWbd⟩ := fixedWeightDualW_bdd prob
  have h4 : 4 * c1 ^ 2 ≤ 2 * D.b_disc ^ 2 := by
    have hsq : (10 * c1) ^ 2 ≤ D.b_disc ^ 2 := pow_le_pow_left₀ (by positivity) hc1_b 2
    nlinarith only [hsq]
  have hev : ∀ᶠ c : ℝ in atTop, 2 / c₂ ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧ 2 / c1 ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧
      (2 * (C_W * C_gap)) * (c ^ (3 : ℝ) * Real.exp (-κ_gap * c ^ (1 : ℝ))) ≤ c ^ (-(4 / 3 : ℝ)) ∧
      (2 * (C_W * ((6 / 5 : ℝ) * D.C0))) * (c ^ (3 : ℝ) *
        Real.exp (-((5 / 12 : ℝ) * c₂ ^ 2) * c ^ (2 / 3 : ℝ))) ≤ c ^ (-(4 / 3 : ℝ)) := by
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h23.eventually_ge_atTop (2 / c₂ ^ 2), h23.eventually_ge_atTop (2 / c1 ^ 2),
      exp_decay_event_const (2 * (C_W * C_gap)) (3 : ℝ) hκgap (one_pos : (0 : ℝ) < 1),
      exp_decay_event_const (2 * (C_W * ((6 / 5 : ℝ) * D.C0))) (3 : ℝ)
        (by positivity : 0 < (5 / 12 : ℝ) * c₂ ^ 2) (by norm_num : (0 : ℝ) < 2 / 3)]
      with c h1 h2 h3 h4'
    exact ⟨h1, h2, h3, h4'⟩
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.1 hev
  refine ⟨max c_om (max c_ev cc_pc), hcom_disc.trans (le_max_left _ _),
    fun {c T R g} hc hwf hR_lo hR_hi => ?_⟩
  have hc_om : c_om ≤ c := (le_max_left _ _).trans hc
  have hc_disc : D.c_disc ≤ c := hcom_disc.trans hc_om
  have hc_0 : c_ev ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc_pc : cc_pc ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc10000 : 10000 ≤ c := D.hc_10000.trans hc_disc
  have hS : prob.totalShift ≤ c / 12 := D.totalShift_le hc_disc
  have hc0pos : 0 < c := by linarith only [hc10000]
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0pos _
  obtain ⟨e1, e2, e3, e4⟩ := hc_ev c hc_0
  have hR2 : 2 ≤ R := by
    have := (div_le_iff₀ (by positivity : 0 < c₂ ^ 2)).1 e1
    linarith only [this, hR_lo]
  have hc2sq : 4 * c₂ ^ 2 ≤ c1 ^ 2 / 4 := by nlinarith only [hc₂, hc₂1]
  have hRrm : R ≤ lowerRmax c1 c := by
    unfold lowerRmax
    have := mul_pos (pow_pos hc1_pos 2) hc23
    have h5 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ c1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hc2sq hc23.le
    nlinarith only [hR_hi, h5, this]
  have hclose := hpc hc_pc (by rw [abs_of_pos (by linarith only [hR2])]; exact hRrm)
  set φR : ℝ := (phi c (R : ℂ)).re with hφR_def
  have hφR_lo : R - 1 / 2 ≤ φR := by have := (abs_le.1 hclose).1; linarith only [this]
  have hφR_hi : φR ≤ R + 1 / 2 := by have := (abs_le.1 hclose).2; linarith only [this]
  have hφR_ge1 : 1 ≤ φR := by linarith only [hφR_lo, hR2]
  have hA2_disc : chartACAt D.b_disc c ^ 2 = 2 * D.b_disc ^ 2 * c ^ (2 / 3 : ℝ) :=
    D.AC_sq c hc0pos.le
  have hφR_A2_disc : φR ≤ chartACAt D.b_disc c ^ 2 := by
    have h2' := (div_le_iff₀ (by positivity : 0 < c1 ^ 2)).1 e2
    have h5 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ c1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hc2sq hc23.le
    rw [hA2_disc]
    nlinarith only [hφR_hi, hR_hi, h5, h2', h4, hc23]
  have hφR_A2 : φR ≤ virasoroAC c ^ 2 :=
    hφR_A2_disc.trans (D.AC_sq_le_virasoro c hc0pos.le)
  have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · exact (virasoroDeltaChart_strictAnti hc0pos).antitoneOn ⟨by linarith only [hA2_nn], hA2_nn⟩
      ⟨by linarith only [hφR_ge1, hA2_nn], hφR_A2⟩ (by linarith only [hφR_ge1])
  have hlobe := hom hc_om hwf hφR_ge1 hφR_A2_disc
  set th : ℝ := c * (xiStar / 2) ^ 2 / 3 with hth_def
  set tp : ℝ := virasoroDeltaChart c φR with htp_def
  have hth_pos : 0 < th := by have := xiStar_pos; positivity
  have hc3 : c ^ (3 : ℝ) = c ^ 3 := by exact_mod_cast Real.rpow_natCast c 3
  rw [Real.rpow_one, hc3] at e3
  rw [hc3] at e4
  have hbd : ∀ t ∈ Ioc th tp,
      ‖fixedWeightDm prob c g t * fixedWeightDualW prob c t‖ ≤
        C_W * c ^ 3 * |fixedWeightDm prob c g t| := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, mul_comm (C_W * c ^ 3)]
    exact mul_le_mul_of_nonneg_left (hWbd hc10000 ht.1.le) (abs_nonneg _)
  have habs : IntegrableOn (fun t => |fixedWeightDm prob c g t|) (Ioc th tp) :=
    ((fixedWeightDm_abs_int prob hS hwf).mono_set (Ioi_subset_Ioi hth_pos.le)).mono_set Ioc_subset_Ioi_self
  have h1 : ‖∫ t in Ioc th tp, fixedWeightDm prob c g t * fixedWeightDualW prob c t‖ ≤
      ∫ t in Ioc th tp, C_W * c ^ 3 * |fixedWeightDm prob c g t| :=
    norm_integral_le_of_norm_le (habs.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hbd))
  have h2 : ∫ t in Ioc th tp, C_W * c ^ 3 * |fixedWeightDm prob c g t| =
      C_W * c ^ 3 * ∫ t in Ioc th tp, |g t| * prob.cardyV (c / 12) t /
        prob.cardyNorm (c / 12) g := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    exact fixedWeightDm_abs_eq prob hS hwf (hth_pos.le.trans ht.1.le)
  have hexp : Real.exp (-(5 / 6 : ℝ) * φR) ≤ Real.exp (-((5 / 12 : ℝ) * c₂ ^ 2) * c ^ (2 / 3 : ℝ)) := by
    apply Real.exp_le_exp.2
    nlinarith only [hφR_lo, hR_lo, hR2, hc23, sq_nonneg c₂]
  have hfin : C_W * c ^ 3 * (C_gap * Real.exp (-κ_gap * c) +
      (6 / 5 : ℝ) * D.C0 * Real.exp (-(5 / 6 : ℝ) * φR)) ≤ c ^ (-(4 / 3 : ℝ)) := by
    have hC0 := D.hC0
    have ha : C_W * c ^ 3 * (C_gap * Real.exp (-κ_gap * c)) ≤ c ^ (-(4 / 3 : ℝ)) / 2 := by
      nlinarith only [e3]
    have hb : C_W * c ^ 3 * ((6 / 5 : ℝ) * D.C0 * Real.exp (-(5 / 6 : ℝ) * φR)) ≤
        c ^ (-(4 / 3 : ℝ)) / 2 := by
      have h3 : C_W * c ^ 3 * ((6 / 5 : ℝ) * D.C0 * Real.exp (-(5 / 6 : ℝ) * φR)) ≤
          C_W * c ^ 3 * ((6 / 5 : ℝ) * D.C0 *
            Real.exp (-((5 / 12 : ℝ) * c₂ ^ 2) * c ^ (2 / 3 : ℝ))) := by gcongr
      nlinarith only [h3, e4]
    nlinarith only [ha, hb]
  rw [← Real.norm_eq_abs]
  exact h1.trans ((h2.trans_le (mul_le_mul_of_nonneg_left hlobe (by positivity))).trans hfin)

/-- Instantiation of `fixedWeight_dual_lobe_bound` at `(gwPhi, gwUhat, gwJointC1 prob Q)` and
`RoscDiscData.ofLemmaQ prob Q` (`ctu:five` lower half). -/
lemma gw_dual_lobe_bound (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ gwJointC1 prob Q) :
    let hA := jetAmplitude_nullAmp prob
    let phi := gwPhi prob.w prob.hw hA
    ∃ cc : ℝ, Q.cQ ≤ cc ∧ ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      prob.IsWeaklyFeasible (c / 12) T g →
      c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
        virasoroDeltaChart c (phi c (R : ℂ)).re ≤ virasoroDeltaChart c 0 ∧
        |∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (phi c (R : ℂ)).re),
            fixedWeightDm prob c g t * fixedWeightDualW prob c t| ≤ c ^ (-(4 / 3 : ℝ)) := by
  have hc1_b : 10 * gwJointC1 prob Q ≤ (RoscDiscData.ofLemmaQ prob Q).b_disc := by
    have h1 : gwJointC1 prob Q ≤ Q.bvChoice / 10 := min_le_right _ _
    have h2 : Q.bvChoice ≤ Q.bV := Q.bvChoice_le
    change 10 * gwJointC1 prob Q ≤ Q.bV
    linarith only [h1, h2]
  exact fixedWeight_dual_lobe_bound prob (RoscDiscData.ofLemmaQ prob Q)
    (gwJointC1_pos prob Q) hc1_b
    (lowerChart_mono_c1 (gwJointC1_pos prob Q) (min_le_left _ _)
      (generalWeight_lowerChart_WA prob.w prob.hw (jetAmplitude_nullAmp prob)))
    hc₂ hc₂1

/-- The omitted positive lobe `[t_{1/2}, t₊]` contributes `O(c^{-4/3})` to the dual pairing
(re-derived from `fixedWeight_dual_lobe_bound virasoroProblem virasoroRoscDiscData`). -/
lemma dual_lobe_bound {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ virasoroC1) :
    ∃ cc : ℝ, 10000 ≤ cc ∧ ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
      c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
        virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re ≤ virasoroDeltaChart c 0 ∧
        |∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re),
            virasoroDm c g t * virasoroDualW c t| ≤ c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨cc, hcc_disc, hspec⟩ := fixedWeight_dual_lobe_bound virasoroProblem virasoroRoscDiscData
    virasoroC1_pos (virasoroC1_small.trans virasoroBVChoice_le) virasoroChart_holds hc₂ hc₂1
  refine ⟨cc, virasoroRoscDiscData.hc_10000.trans hcc_disc, fun {c T R g} hc hwf hR_lo hR_hi => ?_⟩
  obtain ⟨hle, hint⟩ := hspec hc hwf hR_lo hR_hi
  refine ⟨hle, ?_⟩
  have hcongr : (∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re),
        virasoroDm c g t * virasoroDualW c t) =
      ∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re),
        fixedWeightDm virasoroProblem c g t * fixedWeightDualW virasoroProblem c t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [fixedWeightDualW_virasoroProblem]; rfl
  rw [hcongr]
  exact hint

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_id_eps_dm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_id_eps_dm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lowerChart_phi_re_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.lowerChart_phi_re_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_lobe_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gw_dual_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.gw_dual_lobe_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.dual_lobe_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.dual_lobe_bound
