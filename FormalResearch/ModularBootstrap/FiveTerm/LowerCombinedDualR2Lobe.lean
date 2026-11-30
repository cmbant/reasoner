module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Dm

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

lemma virasoroDelta0_eq {c : ℝ} : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
  rw [virasoroDeltaChart_zero]; unfold xiBar; ring

/-- The dual identity at `ε = c⁻²`, in the notation `dm`, `ω`, `s_c`, `virasoroDualW`. -/
lemma virasoro_dual_id_eps :
    ∃ cc C : ℝ, 10000 ≤ cc ∧ 0 ≤ C ∧ ∀ {c T : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
        |(∫ t in Ioi (virasoroDeltaChart c 0), virasoroDm c g t *
              ((1 - virasoroOmega (√(3 * t / c)) / c) * lowerSc Gout c (√(3 * t / c)))) +
          ∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3), virasoroDm c g t * virasoroDualW c t| ≤
          C * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨c₀, C, hc₀, hC, hD⟩ := virasoro_dual_id
  refine ⟨max c₀ 10000, 14 * C, le_max_right _ _, by positivity, fun {c T g} hc hwf => ?_⟩
  have hc_0 : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc10000 : 10000 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc10000]
  have hxi := xiStar_pos
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hD' := hD hc_0 hwf.1 hwf.2.1 hε
  have ha2 : 2 ≤ c / 12 := by linarith only [hc10000]
  have h1 : (∫ t in Ioi (virasoroDeltaChart c 0), virasoroDm c g t *
              ((1 - virasoroOmega (√(3 * t / c)) / c) * lowerSc Gout c (√(3 * t / c)))) =
      ∫ t in Ioi (c * xiStar ^ 2 / 3),
          (g t * Bessel.besselV (c / 12) t / virasoroProblem.cardyNorm (c / 12) g) *
            (1 - virasoroV1 (√(3 * t / c)) /
              (c * (1 - Real.exp (-4 * π * √(3 * t / c))) ^ 2)) *
            lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
            Real.sin (lowerThetaEps Gout (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
              2 * π * c * cumulN (√(3 * t / c))) := by
    rw [virasoroDelta0_eq]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 ≤ t := by
      have : 0 < c * xiStar ^ 2 / 3 := by positivity
      exact (this.trans ht).le
    unfold virasoroDm lowerSc virasoroOmega
    rw [Integration.virasoro_cardyV_eq_besselV ha2 ht0]
    generalize (1 - Real.exp (-4 * π * √(3 * t / c))) ^ 2 = b
    ring
  have h2 : (∫ t in Ioi (c * (xiStar / 2) ^ 2 / 3), virasoroDm c g t * virasoroDualW c t) =
      ∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
          (g t' * Bessel.besselV (c / 12) t' / virasoroProblem.cardyNorm (c / 12) g) *
            ((1 - virasoroV1 (√(3 * t' / c)) /
                (c * (1 - Real.exp (-4 * π * √(3 * t' / c))) ^ 2)) *
              virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t' / c)) +
              (3 / (16 * π * √(3 * t' / c) * c)) *
                virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t' / c))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 ≤ t := by
      have : 0 < c * (xiStar / 2) ^ 2 / 3 := by positivity
      exact (this.trans ht).le
    unfold virasoroDm virasoroDualW virasoroOmega
    rw [Integration.virasoro_cardyV_eq_besselV ha2 ht0]
    generalize (1 - Real.exp (-4 * π * √(3 * t / c))) ^ 2 = b
    ring
  rw [h1, h2]
  refine hD'.trans ?_
  -- `c^{-2} + c^{-3/2} log(2/ε) ≤ 14 c^{-4/3}`
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have hc16 : 1 ≤ c ^ (1 / 6 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
  have hlog : Real.log (2 / c ^ (-2 : ℝ)) ≤ 13 * c ^ (1 / 6 : ℝ) := by
    have e : 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2l : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
    have hlc : Real.log c ≤ c ^ (1 / 6 : ℝ) / (1 / 6) := Real.log_le_rpow_div hc0.le (by norm_num)
    have hlc' : Real.log c ≤ 6 * c ^ (1 / 6 : ℝ) := by
      have : c ^ (1 / 6 : ℝ) / (1 / 6) = 6 * c ^ (1 / 6 : ℝ) := by ring
      linarith only [hlc, this]
    push_cast
    nlinarith only [h2l, hlc', hc16]
  have hm : c ^ (-(3 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hc2 : c ^ (-2 : ℝ) ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hnn : 0 ≤ c ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
  calc C * (c ^ (-2 : ℝ) + c ^ (-(3 / 2 : ℝ)) * Real.log (2 / c ^ (-2 : ℝ)))
      ≤ C * (c ^ (-(4 / 3 : ℝ)) + c ^ (-(3 / 2 : ℝ)) * (13 * c ^ (1 / 6 : ℝ))) := by
        gcongr
    _ = 14 * C * c ^ (-(4 / 3 : ℝ)) := by
        have : c ^ (-(3 / 2 : ℝ)) * (13 * c ^ (1 / 6 : ℝ)) = 13 * c ^ (-(4 / 3 : ℝ)) := by
          rw [← hm]; ring
        rw [this]; ring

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

/-- `φ_c` moves real points by at most `1/2` on `|x| ≤ lowerRmax virasoroC1 c`. -/
lemma virasoro_phi_re_close :
    ∃ cc : ℝ, 10000 ≤ cc ∧ ∀ {c x : ℝ}, cc ≤ c → |x| ≤ lowerRmax virasoroC1 c →
      |(virasoroPhi c (x : ℂ)).re - x| ≤ 1 / 2 := by
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := virasoroChart_holds
  refine ⟨max (max cc_ch (8 * Cφ ^ 3 + 1)) 10000, (le_max_right _ _), fun {c x} hc hx => ?_⟩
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
  have h := Complex.abs_re_le_norm (virasoroPhi c (x : ℂ) - (x : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  exact h.trans (hb.trans hCφ_le)

/-- The omitted positive lobe `[t_{1/2}, t₊]` contributes `O(c^{-4/3})` to the dual pairing. -/
lemma dual_lobe_bound {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : 4 * c₂ ≤ virasoroC1) :
    ∃ cc : ℝ, 10000 ≤ cc ∧ ∀ {c T R : ℝ} {g : ℝ → ℝ}, cc ≤ c →
      virasoroProblem.IsWeaklyFeasible (c / 12) T g →
      c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ R → R ≤ 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) →
        virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re ≤ virasoroDeltaChart c 0 ∧
        |∫ t in Ioc (c * (xiStar / 2) ^ 2 / 3) (virasoroDeltaChart c (virasoroPhi c (R : ℂ)).re),
            virasoroDm c g t * virasoroDualW c t| ≤ c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨c_Q1, C_gap, κ_gap, hcQ1, hCgap, hκgap, hQ1⟩ := lemmaQ_part1
  obtain ⟨cc_pc, hcc_pc10000, hpc⟩ := virasoro_phi_re_close
  have hc1 := virasoroC1_pos
  have hbv := virasoroC1_small.trans virasoroBVChoice_le
  have h4 : 4 * virasoroC1 ^ 2 ≤ 2 * virasoroBV ^ 2 := by
    have hsq : (10 * virasoroC1) ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ (by positivity) hbv 2
    nlinarith only [hsq]
  have hev : ∀ᶠ c : ℝ in atTop, 2 / c₂ ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧ 2 / virasoroC1 ^ 2 ≤ c ^ (2 / 3 : ℝ) ∧
      (2 * (200 * C_gap)) * (c ^ (3 : ℝ) * Real.exp (-κ_gap * c ^ (1 : ℝ))) ≤ c ^ (-(4 / 3 : ℝ)) ∧
      (2 * (240 * virasoroEnvC0)) * (c ^ (3 : ℝ) *
        Real.exp (-((5 / 12 : ℝ) * c₂ ^ 2) * c ^ (2 / 3 : ℝ))) ≤ c ^ (-(4 / 3 : ℝ)) := by
    have h23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [h23.eventually_ge_atTop (2 / c₂ ^ 2), h23.eventually_ge_atTop (2 / virasoroC1 ^ 2),
      exp_decay_event_const (2 * (200 * C_gap)) (3 : ℝ) hκgap (one_pos : (0 : ℝ) < 1),
      exp_decay_event_const (2 * (240 * virasoroEnvC0)) (3 : ℝ)
        (by have := virasoroEnvC0_pos; positivity : 0 < (5 / 12 : ℝ) * c₂ ^ 2) (by norm_num : (0 : ℝ) < 2 / 3)]
      with c h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨c0, hc0⟩ := eventually_atTop.1 hev
  let cc_sig : ℝ := (12 * virasoroEnvC1 + 1) ^ 6
  refine ⟨max (max c_Q1 cc_sig) (max (max c0 cc_pc) 10000), (le_max_right _ _).trans (le_max_right _ _),
    fun {c T R g} hc hwf hR_lo hR_hi => ?_⟩
  have hcQ : c_Q1 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_sig : cc_sig ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_0 : c0 ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc_pc : cc_pc ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  have hc10000 : 10000 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0pos : 0 < c := by linarith only [hc10000]
  have hc1' : 1 ≤ c := by linarith only [hc10000]
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0pos _
  obtain ⟨e1, e2, e3, e4⟩ := hc0 c hc_0
  have hR2 : 2 ≤ R := by
    have := (div_le_iff₀ (by positivity : 0 < c₂ ^ 2)).1 e1
    linarith only [this, hR_lo]
  have hc2sq : 4 * c₂ ^ 2 ≤ virasoroC1 ^ 2 / 4 := by nlinarith only [hc₂, hc₂1]
  have hRrm : R ≤ lowerRmax virasoroC1 c := by
    unfold lowerRmax
    have := mul_pos (pow_pos hc1 2) hc23
    have h5 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ virasoroC1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hc2sq hc23.le
    nlinarith only [hR_hi, h5, this]
  have hclose := hpc hc_pc (by rw [abs_of_pos (by linarith only [hR2])]; exact hRrm)
  set φR : ℝ := (virasoroPhi c (R : ℂ)).re with hφR_def
  have hφR_lo : R - 1 / 2 ≤ φR := by have := (abs_le.1 hclose).1; linarith only [this]
  have hφR_hi : φR ≤ R + 1 / 2 := by have := (abs_le.1 hclose).2; linarith only [this]
  have hφR_ge1 : 1 ≤ φR := by linarith only [hφR_lo, hR2]
  have hA2 : virasoroAC c ^ 2 = 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ) := virasoroAC_sq c hc0pos.le
  have hφR_A2 : φR ≤ virasoroAC c ^ 2 := by
    have h2' := (div_le_iff₀ (by positivity : 0 < virasoroC1 ^ 2)).1 e2
    have h5 : 4 * c₂ ^ 2 * c ^ (2 / 3 : ℝ) ≤ virasoroC1 ^ 2 / 4 * c ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hc2sq hc23.le
    rw [hA2]
    nlinarith only [hφR_hi, hR_hi, h5, h2', h4, hc23]
  have hA2_nn : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · exact (virasoroDeltaChart_strictAnti hc0pos).antitoneOn ⟨by linarith only [hA2_nn], hA2_nn⟩
      ⟨by linarith only [hφR_ge1, hA2_nn], hφR_A2⟩ (by linarith only [hφR_ge1])
  -- lobe mass
  obtain ⟨hM_pos, hdl_bd, _, _⟩ := hQ1 hcQ hwf
  have hsig_nn : 0 ≤ virasoroSigma c := virasoroSigma_nonneg hc1'
  have hsig_le : virasoroSigma c ≤ 1 / 2 := by
    have hc16_pos : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0pos _
    have h1 := log_mul_rpow_neg_le' hc1' (by norm_num : (0 : ℝ) < 1 / 3)
    have h2 : virasoroSigma c ≤ (6 * virasoroEnvC1) * c ^ (-(1 / 6 : ℝ)) := by
      unfold virasoroSigma
      have h1' : c ^ (-(1 / 3 : ℝ)) * Real.log c ≤ 6 * c ^ (-(1 / 6 : ℝ)) := by norm_num at h1; exact h1
      calc virasoroEnvC1 * c ^ (-(1 / 3 : ℝ)) * Real.log c
          = virasoroEnvC1 * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by ring
        _ ≤ virasoroEnvC1 * (6 * c ^ (-(1 / 6 : ℝ))) := by gcongr; exact virasoroEnvC1_pos.le
        _ = (6 * virasoroEnvC1) * c ^ (-(1 / 6 : ℝ)) := by ring
    have hc16_ge : 12 * virasoroEnvC1 + 1 ≤ c ^ (1 / 6 : ℝ) := by
      have he1 := virasoroEnvC1_pos
      have hbase : ((12 * virasoroEnvC1 + 1 : ℝ) ^ (6 : ℕ)) ≤ c := by
        dsimp [cc_sig] at hc_sig; exact hc_sig
      have hpw := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (12 * virasoroEnvC1 + 1) 6, ← Real.rpow_mul (by positivity)] at hpw
      norm_num at hpw; exact hpw
    have hdiv : (6 * virasoroEnvC1) * c ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hc0pos.le, ← div_eq_mul_inv, div_le_iff₀ hc16_pos]
      linarith only [hc16_ge]
    exact h2.trans hdiv
  have hlobe := virasoro_omitted_lobe_mass (g := g) (hcQ1.trans hcQ) (by linarith only [hc10000]) (by linarith only [hR2])
    hCgap.le hwf.1 (virasoroDm_shift hc10000) hM_pos hdl_bd hsig_nn hsig_le hφR_ge1 hφR_A2
  set th : ℝ := c * (xiStar / 2) ^ 2 / 3 with hth_def
  set tp : ℝ := virasoroDeltaChart c φR with htp_def
  have hth_pos : 0 < th := by have := xiStar_pos; positivity
  have hc3 : c ^ (3 : ℝ) = c ^ 3 := by exact_mod_cast Real.rpow_natCast c 3
  rw [Real.rpow_one, hc3] at e3
  rw [hc3] at e4
  have hbd : ∀ t ∈ Ioc th tp, ‖virasoroDm c g t * virasoroDualW c t‖ ≤ 200 * c ^ 3 * |virasoroDm c g t| := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, mul_comm (200 * c ^ 3)]
    exact mul_le_mul_of_nonneg_left (virasoroDualW_bdd hc10000 ht.1.le) (abs_nonneg _)
  have habs : IntegrableOn (fun t => |virasoroDm c g t|) (Ioc th tp) :=
    ((virasoroDm_abs_int hc10000 hwf).mono_set (Ioi_subset_Ioi hth_pos.le)).mono_set Ioc_subset_Ioi_self
  have h1 : ‖∫ t in Ioc th tp, virasoroDm c g t * virasoroDualW c t‖ ≤
      ∫ t in Ioc th tp, 200 * c ^ 3 * |virasoroDm c g t| :=
    norm_integral_le_of_norm_le (habs.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hbd))
  have h2 : ∫ t in Ioc th tp, 200 * c ^ 3 * |virasoroDm c g t| =
      200 * c ^ 3 * ∫ t in Ioc th tp, |g t| * virasoroProblem.cardyV (c / 12) t /
        virasoroProblem.cardyNorm (c / 12) g := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    exact virasoroDm_abs_eq hc10000 hwf (hth_pos.le.trans ht.1.le)
  have hexp : Real.exp (-(5 / 6 : ℝ) * φR) ≤ Real.exp (-((5 / 12 : ℝ) * c₂ ^ 2) * c ^ (2 / 3 : ℝ)) := by
    apply Real.exp_le_exp.2
    nlinarith only [hφR_lo, hR_lo, hR2, hc23, sq_nonneg c₂]
  have hc3pos : 0 < c ^ 3 := by positivity
  have hfin : 200 * c ^ 3 * (C_gap * Real.exp (-κ_gap * c) +
      (6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * φR)) ≤ c ^ (-(4 / 3 : ℝ)) := by
    have hC0 := virasoroEnvC0_pos
    have ha : 200 * c ^ 3 * (C_gap * Real.exp (-κ_gap * c)) ≤ c ^ (-(4 / 3 : ℝ)) / 2 := by
      nlinarith only [e3]
    have hb : 200 * c ^ 3 * ((6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * φR)) ≤
        c ^ (-(4 / 3 : ℝ)) / 2 := by
      have h3 : 200 * c ^ 3 * ((6 / 5 : ℝ) * virasoroEnvC0 * Real.exp (-(5 / 6 : ℝ) * φR)) ≤
          200 * c ^ 3 * ((6 / 5 : ℝ) * virasoroEnvC0 *
            Real.exp (-((5 / 12 : ℝ) * c₂ ^ 2) * c ^ (2 / 3 : ℝ))) := by gcongr
      nlinarith only [h3, e4]
    nlinarith only [ha, hb]
  rw [← Real.norm_eq_abs]
  exact h1.trans ((h2.trans_le ((mul_le_mul_of_nonneg_left hlobe (by positivity)))).trans hfin)

end
end FormalResearch.ModularBootstrap.FiveTerm
