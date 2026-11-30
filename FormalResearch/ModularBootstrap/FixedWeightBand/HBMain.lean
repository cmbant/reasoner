module

public import FormalResearch.ModularBootstrap.FixedWeightBand.HBInstance
public import FormalResearch.ModularBootstrap.FixedWeightBand.HBQuantC1
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapClarkMain
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWInterface

/-!
# Theorem `FT-L.FW` (`wone:ftlfw`) at a general strict Hermite--Biehler level, fixed weight

Source: `CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `FT-L.FW` (`wone:ftlfw`), Steps 0-5, for
`N = D.P Ai + D.Q Ai'` (`D : ShellHBData`, `m₀ = D.S.card`, `t_j = D.S`, `t_{m₀} = D.tm`), `r_∞ = 0`, and
Theorem FT-2E with fixed Hermite--Biehler data (`fold_tip_two_edge.tex`).

* `HBFeasible prob D R_off c' T`: `T` is the threshold of a weakly feasible test `g` at `(c'/12, T)` that is
  nonnegative at points `t s` with `|t s - (ξ̄ c' - c_* c'^{1/3} s)| ≤ R_off` for every prescribed
  site `s ∈ D.S.erase D.tm` (`t s` and the offsets may depend on `g`);
* `YVInputHB prob D b`: the band-feedback input at the cutoff radius `A_thr = |t_{m₀}| + 1`;
* `twoEdgeInstance_of_YVForHB`: `ChartCoverage` and `TwoEdgeViolatorsHB` (`u_* = t_{m₀}`);
* `ftlfw_hb`: the lower bound `T ≥ ξ̄ c' + c_* |t_{m₀}| c'^{1/3} - D_-` for every `T` in `HBFeasible`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing PoissonJensen TipFront
  ConcreteBootstrap FixedWeightTip FormalResearch.SignUncertainty FixedWeightBand

variable {prob : FixedWeightProblem}

/-- The feasible set of `wone:ftlfw` at the HB level `D` and offset bound `R_off`: `T` is the threshold of a
weakly feasible `g` at `(c'/12, T)` (`g ≥ 0` on `[T, ∞)`) with `g(t s) ≥ 0` at points `t s`,
`|t s - (ξ̄ c' - c_* c'^{1/3} s)| ≤ R_off`, for the prescribed sites `s = t_j`, `1 ≤ j < m₀`. -/
def HBFeasible (prob : FixedWeightProblem) (D : ShellHBData) (R_off c' T : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (t : ℝ → ℝ), (∀ s ∈ D.S.erase D.tm,
      |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) ∧
    prob.IsWeaklyFeasible (c' / 12) T g

/-- The band-feedback input at the cutoff radius `A_thr = |t_{m₀}| + 1` (the only place where the level
enters the band bound), with common constants. -/
def YVInputHB (prob : FixedWeightProblem) (D : ShellHBData) (b : ℝ) : Prop :=
  ∃ C_fb c_YV : ℝ, 1 ≤ C_fb ∧ 10000 ≤ c_YV ∧
    YVInputAtForWThr prob (|D.tm| + 1) b (psiTilde prob) C_fb c_YV

theorem yvInputHB_of_scaleCompat (Q : LemmaQData prob) (D : ShellHBData) {b : ℝ}
    (hb_pos : 0 < b) (hb_le : b ≤ Q.bV) (hScale : 2 * b ^ 2 ≤ Q.scaleThresh) :
    YVInputHB prob D b := by
  have hA : 0 < |D.tm| + 1 := by positivity
  obtain ⟨C_fb, c_YV, h1, h2, h⟩ := Q.yvInputForW_uniform hA hb_pos hb_le hScale
  exact ⟨C_fb, c_YV, h1, h2, h hA le_rfl⟩

/-- **Violator family and chart coverage of the HB problem** (Steps 0-4 of `wone:ftlfw` at a strict level `D` with
`D.Q ≠ 0`; the input of Theorem FT-2E).  At scale `0 < b ≤ b_V` with the band-feedback input at `A_thr = |t_{m₀}| + 1`,
for `R_off ≥ 0` there are bootstrap parameters `P` and `C₁ ≥ c_Q` with `max C₀ (tebC2 P) ≤ C₁` such that
`|t_{m₀}| ≤ U_C` for `C ≥ C₁`, and `ChartCoverage` and `TwoEdgeViolatorsHB` (`u_* = t_{m₀}`,
`W_top = hbTopWeights D`) hold for `HBFeasible prob D R_off` and the chart `foldChartOfLemmaQ Q`: the violator at
`T` is `u = u_T` (Lemma Q parts 1 and 3, chart inversion at the prescribed sites, `teb_quant_c1_hb_typeII`,
`bootstrapHB_of_YVForHB`). -/
theorem twoEdgeInstance_of_YVForHB (Q : LemmaQData prob) (D : ShellHBData) (hQ : D.Q ≠ 0) {b : ℝ}
    (hb_pos : 0 < b) (hb_le : b ≤ Q.bV) (hYV : YVInputHB prob D b) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ (P : BootstrapParams) (C₁ : ℝ), Q.cQ ≤ C₁ ∧
      max (foldChartOfLemmaQ Q).C0 (tebC2 P) ≤ C₁ ∧
      (∀ C : ℝ, C₁ ≤ C → |D.tm| ≤ (foldChartOfLemmaQ Q).U C) ∧
      (foldChartOfLemmaQ Q).ChartCoverage (HBFeasible prob D R_off) D.tm C₁ ∧
      TwoEdgeViolatorsHB (foldChartOfLemmaQ Q) P (hbTopWeights D) (HBFeasible prob D R_off) D.tm C₁ := by
  obtain ⟨C_fb, c_YV, hC_fb, hc_YV, hYVat⟩ := hYV
  obtain ⟨c_Q1, C_gap, κ_gap, hc_Q1, hC_gap, hκ_gap, hQ1⟩ := lemmaQ_general_part1At Q.D hb_pos hb_le
  obtain ⟨c_Q3, hc_Q3, hQ3⟩ := lemmaQ_general_part3At Q.D hb_pos hb_le
  have hcS := cStar_pos
  set D₁ : ℝ := (R_off + 1) / cStar with hD₁_def
  have hD₁ : 0 < D₁ := by rw [hD₁_def]; positivity
  have hR_lim : Tendsto (fun c' : ℝ => chartACAt b c' ^ 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos two_pos (pow_pos hb_pos 2))).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with c' hc'; rw [chartACAt_sq b c' hc'])
  have hδ_lim : Tendsto (fun c' : ℝ => C_gap * Real.exp (-κ_gap * c')) atTop (𝓝 0) := by
    have ht : Tendsto (fun c' : ℝ => -κ_gap * c') atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa only [mul_zero, Function.comp] using (Real.tendsto_exp_atBot.comp ht).const_mul C_gap
  have hς_nn : ∀ᶠ c' : ℝ in atTop, 0 ≤ Q.sigma c' := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c' hc'; exact Q.sigma_nonneg hc'
  have hδ_nn : ∀ᶠ c' : ℝ in atTop, 0 ≤ C_gap * Real.exp (-κ_gap * c') :=
    Eventually.of_forall fun c' => mul_nonneg hC_gap.le (Real.exp_pos _).le
  obtain ⟨c_1, hc_1, hQuant⟩ :=
    teb_quant_c1_hb_typeII D Q.hC0 hD₁.le (hbZeroGapBelow_pos D) (fun c' => chartACAt b c' ^ 2)
      Q.sigma (fun c' => C_gap * Real.exp (-κ_gap * c')) hR_lim hς_nn Q.sigma_tendsto_zero hδ_nn hδ_lim
  obtain ⟨T₀, hT₀_100, hcirc⟩ := airyPQ_good_circle_real D.P D.Q hQ
  set M_S : ℝ := D.S.sup' D.S_nonempty (fun s => |s|) with hM_S_def
  have hM_S_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun s => |s|) D.tm_mem)
  have htm_M : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  let P := bootstrapParamsForHB Q D b hb_pos C_fb hC_fb C_gap κ_gap hκ_gap (lineCaW (|D.tm| + 1)) D₁ hD₁
  have h_asymp := Q.sigma_arc_eventuallyFor hb_pos
  set L₀ : ℝ := T₀ + M_S + D₁ + 14 * |D.tm| + 20 with hL₀_def
  have h_rp : ∀ᶠ c' : ℝ in atTop, L₀ ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := by
    have ht : Tendsto (fun c' : ℝ => b ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (pow_pos hb_pos 2)
    exact ht.eventually_ge_atTop _
  have h_xi : ∀ᶠ c' : ℝ in atTop, chartParams.C_xi * (M_S + D₁) ^ 2 ≤ c' ^ (1 / 3 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop _
  have h_d1 : ∀ᶠ c' : ℝ in atTop, D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul D₁
    rw [mul_zero] at h
    exact h (Iic_mem_nhds (by norm_num))
  have h_all := h_asymp.and (h_rp.and (h_xi.and (h_d1.and (eventually_ge_atTop
    (max Q.cQ (max c_YV (max c_Q1 (max c_Q3 (max c_1 (max 1 (tebC2 P)))))))))))
  obtain ⟨C₀', hC₀'⟩ := eventually_atTop.mp h_all
  set Mx : ℝ := max Q.cQ (max c_YV (max c_Q1 (max c_Q3 (max c_1 (max 1 (tebC2 P)))))) with hMx_def
  set C₁ : ℝ := max C₀' Mx with hC₁_def
  have hMx : Mx ≤ C₁ := le_max_right _ _
  have hC1_Q : Q.cQ ≤ C₁ := (le_max_left _ _).trans hMx
  have hC1_teb : tebC2 P ≤ C₁ := by
    refine le_trans ?_ hMx
    simp only [hMx_def, le_max_iff, le_refl, or_true]
  have hbig : ∀ {c' : ℝ}, C₁ ≤ c' →
      ((3 * π) ^ (12 : ℕ) ≤ c' ∧ 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) ∧ Q.sigma c' ≤ 1 / 2 ∧
        Q.sigma c' * (3 * π * √2 * b * c' ^ (1 / 4 : ℝ) + 1) ≤ 1) ∧
      (L₀ ≤ b ^ 2 * c' ^ (2 / 3 : ℝ)) ∧
      (chartParams.C_xi * (M_S + D₁) ^ 2 ≤ c' ^ (1 / 3 : ℝ)) ∧
      (D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ 1 / 4) ∧
      (Mx ≤ c') := by
    intro c' hc'
    exact hC₀' c' ((le_max_left _ _).trans hc')
  have hMx_parts : ∀ {c' : ℝ}, Mx ≤ c' → Q.cQ ≤ c' ∧ c_YV ≤ c' ∧ c_Q1 ≤ c' ∧ c_Q3 ≤ c' ∧
      c_1 ≤ c' ∧ 1 ≤ c' ∧ tebC2 P ≤ c' := by
    intro c' h
    simpa only [hMx_def, max_le_iff, and_assoc] using h
  have hAC_big : ∀ {c' : ℝ}, C₁ ≤ c' → 48 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) →
      chartACAt b c' ^ 2 ≤ Q.AC c' ^ 2 ∧ 96 ≤ chartACAt b c' ^ 2 := by
    intro c' hc' h48
    have hc'_pos : 0 < c' := by
      have := Q.hcQ_10000
      linarith [hC1_Q.trans hc']
    refine ⟨Q.ACAt_sq_le hb_pos.le hb_le hc'_pos.le, ?_⟩
    rw [chartACAt_sq b c' hc'_pos.le]; linarith
  -- the data at scale `c' ≥ C₁`
  have core : ∀ {c' T : ℝ}, C₁ ≤ c' → ∀ {g : ℝ → ℝ} {t : ℝ → ℝ},
      (∀ s ∈ D.S.erase D.tm, |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧
        0 ≤ g (t s)) →
      prob.IsWeaklyFeasible (c' / 12) T g →
      T < virasoroDeltaChart c' D.tm →
      D.tm < virasoroUT c' T ∧ |virasoroUT c' T| ≤ Q.AC c' ^ 2 ∧
      virasoroDeltaChart c' (virasoroUT c' T) = T ∧
      ∃ I : BootstrapHBInstance P (hbTopWeights D),
        I.L ≤ P.C_fb * (I.c ^ (1 / 3 : ℝ) * (I.B_1 + I.B_2) + 1) ∧
        I.c = c' ∧ I.x_tilde = virasoroUT c' T - D.tm := by
    intro c' T hc' g t ht hg hT_lt
    obtain ⟨⟨h_c12, h_b48, hς_half, hς_arc⟩, h_L0, h_xi', h_d1', hMx'⟩ := hbig hc'
    obtain ⟨hc'_Qenv, hc'_YV, hc'_Q1, hc'_Q3, hc'_1, hc'_one, hc'_teb⟩ := hMx_parts hMx'
    have hc'_10000 : 10000 ≤ c' := Q.hcQ_10000.trans hc'_Qenv
    have hc'_pos : 0 < c' := by linarith
    obtain ⟨hA2_le, hA2_96⟩ := hAC_big hc' h_b48
    have hX_ge : L₀ ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := h_L0
    have hX_parts : T₀ + M_S + D₁ + 14 * |D.tm| + 20 ≤ b ^ 2 * c' ^ (2 / 3 : ℝ) := h_L0
    -- scale `b` facts
    obtain ⟨hM_pos, hdl_bd, hdl_half, hT_A2⟩ := hQ1 hc'_Q1 hg
    have hQ3_b := hQ3 hc'_Q3 hg
    set A2b : ℝ := chartACAt b c' ^ 2 with hA2b
    have hA2b_eq : A2b = 2 * (b ^ 2 * c' ^ (2 / 3 : ℝ)) := by
      rw [hA2b, chartACAt_sq b c' hc'_pos.le]; ring
    have hz2_a2 : -(A2b) < D.tm := by
      have := neg_abs_le D.tm
      linarith
    have hT_lt' : T < virasoroDeltaChart c' (-A2b) :=
      hT_lt.trans ((Q.deltaChart_strictAnti hc'_pos)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hz2_a2)
    have huT_Ioo : virasoroUT c' T ∈ Ioo (-A2b) A2b := hQ3_b.2.2.1 hT_lt' hT_A2
    have hu_mem := Q.UT_between hc'_pos (a := -A2b) (b := A2b) (by linarith) hA2_le
      (by linarith) hT_A2.le
      (hT_lt.le.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hz2_a2.le))
    set u_T := virasoroUT c' T with hu_T
    have htm_lt_uT : D.tm < u_T := by
      by_contra hle
      have := (Q.deltaChart_strictAnti hc'_pos).antitoneOn
        ⟨by linarith [huT_Ioo.1], huT_Ioo.2.le.trans hA2_le⟩
        ⟨by linarith, by linarith⟩ (not_lt.mp hle)
      linarith [hu_mem.2]
    have hQ2 := Q.part2 hc'_Qenv hg.1 hM_pos
    -- the prescribed points
    have hd_nn : 0 ≤ D₁ * c' ^ (-(1 / 3 : ℝ)) := by positivity
    have hc13 : 1 ≤ c' ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hcm_le : c' ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hc'_pos.le]; exact inv_le_one_of_one_le₀ hc13
    have hs_le : D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ D₁ := by
      calc D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ D₁ * 1 := by gcongr
        _ = D₁ := mul_one _
    have hex : ∀ s ∈ D.S.erase D.tm, ∃ ũ : ℝ, |ũ - s| ≤ D₁ * c' ^ (-(1 / 3 : ℝ)) ∧
        |ũ| ≤ A2b ∧ 0 ≤ (psiTilde prob c' g (ũ : ℂ)).re := by
      intro s hs
      have hsS : s ∈ D.S := (Finset.mem_erase.mp hs).2
      have hs_M : |s| ≤ M_S := Finset.le_sup' (fun s => |s|) hsS
      have hwin : |s| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ M_S + D₁ := by linarith
      have hwin_AC : |s| + D₁ * c' ^ (-(1 / 3 : ℝ)) ≤ Q.AC c' ^ 2 := by
        have := abs_nonneg D.tm
        linarith
      have hwin_err : chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) *
          (|s| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1 := by
        have hCξ := chartParams.hCxi_nn
        have hp : 0 < c' ^ (1 / 3 : ℝ) := by linarith
        have h1 : (|s| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2 ≤ (M_S + D₁) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hwin 2
        have h2 : c' ^ (-(1 / 3 : ℝ)) * (c' ^ (1 / 3 : ℝ)) = 1 := by
          rw [mul_comm]; exact rpow_third_mul_rpow_neg_third hc'_pos
        calc chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (|s| + D₁ * c' ^ (-(1 / 3 : ℝ))) ^ 2
            ≤ chartParams.C_xi * c' ^ (-(1 / 3 : ℝ)) * (M_S + D₁) ^ 2 := by gcongr
          _ = c' ^ (-(1 / 3 : ℝ)) * (chartParams.C_xi * (M_S + D₁) ^ 2) := by ring
          _ ≤ c' ^ (-(1 / 3 : ℝ)) * c' ^ (1 / 3 : ℝ) := by gcongr
          _ = 1 := h2
      obtain ⟨ũ, hũ_near, hũ_Δ⟩ := Q.exists_chartPoint_near hc'_pos hR_off hD₁_def hwin_AC hwin_err
        (ht s hs).1
      have hũ_abs' : |ũ| ≤ |s| + D₁ * c' ^ (-(1 / 3 : ℝ)) := by
        calc |ũ| = |(ũ - s) + s| := by ring_nf
          _ ≤ |ũ - s| + |s| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hũ_abs : |ũ| ≤ Q.AC c' ^ 2 := hũ_abs'.trans hwin_AC
      refine ⟨ũ, hũ_near, hũ_abs'.trans (by linarith [abs_nonneg D.tm]), ?_⟩
      have := (hQ2.2.1 ũ hũ_abs).2
      exact this.mp (by rw [hũ_Δ]; exact (ht s hs).2)
    choose! u_site hu_site using hex
    have hsites : ∀ s ∈ D.S.erase D.tm, |u_site s - s| ≤ D₁ * c' ^ (-(1 / 3 : ℝ)) ∧
        |u_site s| ≤ A2b ∧ 0 ≤ (psiTilde prob c' g (u_site s : ℂ)).re := hu_site
    have hh_half := hQ3_b.2.2.2.1 hT_lt' hT_A2.le
    rw [chartUT_eq_virasoroUT] at hh_half
    have h0 : 0 ≤ C_gap * Real.exp (-κ_gap * c') := mul_nonneg hC_gap.le (Real.exp_pos _).le
    have hsign : ∀ x ∈ Icc (-A2b) u_T, 0 ≤ (psiTilde prob c' g (x : ℂ)).re := by
      intro x hx
      have hT_le : T ≤ virasoroDeltaChart c' x := by
        rw [← hu_mem.2]
        exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
          ⟨by linarith [hx.1, hA2_le], (hx.2.trans huT_Ioo.2.le).trans hA2_le⟩
          ⟨by linarith [huT_Ioo.1, hA2_le], huT_Ioo.2.le.trans hA2_le⟩ hx.2
      exact hQ3_b.1 x (abs_le.mpr ⟨hx.1, hx.2.trans huT_Ioo.2.le⟩) hT_le
    have hB2 : QuantC1MultilevelB2Holds D (shellHBQuantData D).1.1 (shellHBQuantData D).1.2.1
        (shellHBQuantData D).1.2.2 (hbZeroGapBelow D) (psiTilde prob c' g) u_T := by
      refine hQuant c' hc'_1 (psiTilde prob c' g) u_T u_site ?_ ?_ ?_ htm_lt_uT huT_Ioo.2.le ?_ ?_
        ?_ ?_ ?_
      · exact hQ2.1.mono fun z hz => Q.closedBall_subset_psiDom hc'_pos
          (Metric.closedBall_subset_closedBall hA2_le hz)
      · intro x hx
        exact (hQ2.2.1 x ((abs_le.mpr hx).trans hA2_le)).1
      · intro u hu hcut
        exact hQ2.2.2 u (Metric.closedBall_subset_closedBall hA2_le hu) hcut
      · intro s hs
        obtain ⟨h1, h2, h3⟩ := hsites s hs
        exact ⟨h1, h2, by linarith⟩
      · intro x hx
        linarith [hsign x hx]
      · linarith [hQ3_b.2.1]
      · linarith [hh_half.2.2, hdl_bd]
      · intro R' hR'_mem hR'_uT
        have hT_le_R' : T ≤ virasoroDeltaChart c' (-R') := by
          rw [← hu_mem.2]
          exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn
            ⟨by linarith [hR'_mem.2, hA2_le], by linarith [hR'_mem.1, hR'_mem.2, hA2_le]⟩
            ⟨by linarith [huT_Ioo.1, hA2_le], huT_Ioo.2.le.trans hA2_le⟩ hR'_uT
        exact (hQ3_b.2.2.2.2 R' hR'_mem.1 hR'_mem.2 hT_le_R').2.trans hdl_bd
    -- good circle of `N`
    obtain ⟨R, hR1, hR2, hR_low⟩ := hcirc (b ^ 2 * c' ^ (2 / 3 : ℝ)) (by linarith [abs_nonneg D.tm])
    have hR_good : HBGoodCircle D R := hR_low
    have hA_le : lineCaW (|D.tm| + 1) ≤ lineCaW (|D.tm| + 1) := le_rfl
    obtain ⟨I, hIL, hIc, hIx⟩ := bootstrapHB_of_YVForHB (prob := prob) (Q := Q) D hQ (b := b)
      (C_fb := C_fb) (c_YV := c_YV) (C_gap := C_gap) (κ_gap := κ_gap)
      (C_line := lineCaW (|D.tm| + 1)) (D_1 := D₁) hA_le hb_pos hb_le hC_fb hC_gap hκ_gap hD₁ hYVat
      (R := R) (g := g) (u_site := u_site)
      hc'_Qenv hc'_YV h_c12 h_b48 hς_half hς_arc hR1 hR2
      (max_le (by linarith [abs_nonneg D.tm]) (by linarith [abs_nonneg D.tm]))
      (by linarith [abs_nonneg D.tm]) (by linarith [abs_nonneg D.tm, abs_of_neg htm_neg]) hR_good hg
      hdl_bd hdl_half hT_A2 hT_lt hB2 hsign hsites h_d1'
    exact ⟨htm_lt_uT, abs_le.mpr ⟨by linarith [huT_Ioo.1, hA2_le], huT_Ioo.2.le.trans hA2_le⟩,
      hu_mem.2, I, hIL, hIc, hIx⟩
  have hU : ∀ C : ℝ, C₁ ≤ C → |D.tm| ≤ Q.AC C ^ 2 := by
    intro C hC
    obtain ⟨⟨-, h_b48, -, -⟩, h_L0, -, -, -⟩ := hbig hC
    obtain ⟨hA2_le, hA2_96⟩ := hAC_big hC h_b48
    have hA2b_eq : chartACAt b C ^ 2 = 2 * (b ^ 2 * C ^ (2 / 3 : ℝ)) := by
      have hC_pos : 0 < C := by
        have := Q.hcQ_10000
        linarith [hC1_Q.trans hC]
      rw [chartACAt_sq b C hC_pos.le]; ring
    have := abs_nonneg D.tm
    linarith
  have hone : (1 : ℝ) ≤ C₁ := (hMx_parts (le_refl Mx)).2.2.2.2.2.1.trans hMx
  refine ⟨P, C₁, hC1_Q, max_le hone hC1_teb, hU, ?_, ?_⟩
  · intro C hC T hfeas hT
    obtain ⟨g, t, ht, hg⟩ := hfeas
    obtain ⟨h1, h2, h3, -⟩ := core hC ht hg hT
    exact ⟨virasoroUT C T, ⟨g, t, ht, hg⟩, h2, h1, h3⟩
  · intro C hC T u hv
    obtain ⟨⟨g, t, ht, hg⟩, huU, hlt, hΔ⟩ := hv
    have hc_pos : 0 < C := by
      have := Q.hcQ_10000
      linarith [hC1_Q.trans hC]
    have hIcc : ∀ x : ℝ, |x| ≤ Q.AC C ^ 2 → x ∈ Icc (-(Q.AC C ^ 2)) (Q.AC C ^ 2) :=
      fun x h => abs_le.mp h
    have hT_lt : T < virasoroDeltaChart C D.tm := by
      rw [← hΔ]
      exact (Q.deltaChart_strictAnti hc_pos) (hIcc _ (hU C hC)) (hIcc _ huU) hlt
    obtain ⟨h1, h2, h3, I, hIL, hIc, hIx⟩ := core hC ht hg hT_lt
    have hu_eq : u = virasoroUT C T :=
      (Q.deltaChart_strictAnti hc_pos).injOn (hIcc _ huU) (hIcc _ h2) (hΔ.trans h3.symm)
    exact ⟨I, hIc, by rw [hIx, hu_eq], hIL⟩

/-- **Theorem `FT-L.FW` (`wone:ftlfw`) at a strict HB level `D` with `D.Q ≠ 0`, fixed weight, zero vacuum slack**:
from `twoEdgeInstance_of_YVForHB` and Theorem FT-2E with fixed Hermite--Biehler data
(`ft_twoEdge_lower_hb_explicit`). -/
theorem ftlfw_hb_of_Q_ne_zero (prob : FixedWeightProblem) (D : ShellHBData) (hQ : D.Q ≠ 0)
    {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      prob.IsWeaklyFeasible (c' / 12) T g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T := by
  obtain ⟨Q⟩ := LemmaQData.nonempty prob
  have hYV := yvInputHB_of_scaleCompat Q D Q.bvChoice_pos Q.bvChoice_le Q.bvChoice_scaleCompat
  obtain ⟨P, C₁, hC1_Q, hC1, hU, hcov, hviol⟩ :=
    twoEdgeInstance_of_YVForHB Q D hQ Q.bvChoice_pos Q.bvChoice_le hYV hR_off
  have htm_neg : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
  have h := ft_twoEdge_lower_hb_explicit (foldChartOfLemmaQ Q) P htm_neg hC1
    (fun C hC => hU C hC) hcov hviol
  refine ⟨C₁, twoEdgeKminus (foldChartOfLemmaQ Q) D.tm (tebK0HB P (hbTopWeights D))
    (min P.δ_star (min P.η_0 1)), fun c' hc' T g t ht hg => ?_⟩
  have h1 := h c' hc' T ⟨g, t, ht, hg⟩
  have hβ : (foldChartOfLemmaQ Q).β = 1 / cStar := rfl
  have hξ : (foldChartOfLemmaQ Q).ξs = xiBar := rfl
  have hslope : |D.tm| / (foldChartOfLemmaQ Q).β = cStar * |D.tm| := by
    rw [hβ]; field_simp
  rw [hξ, hslope] at h1
  linarith

/-- **Theorem `FT-L.FW` (`wone:ftlfw`) at every strict Hermite--Biehler level `D : ShellHBData`, every fixed-weight
problem, bounded offsets, zero vacuum slack** (Lean statement of the paper's Theorem FT-L.FW with
`(P, Q) ↔ D`, `t_1 > ⋯ > t_{m₀} = D.tm`, `t_j ∈ D.S`, `c_FT = c_*`, `C_vac = 0`): for `R_off ≥ 0` there are `C_*`, `D_-`
such that for `c' ≥ C_*`, every weakly feasible test `g` at `(c'/12, T)` (`g ≢ 0`, `g_vac ≥ 0`, `g ≥ 0` on `[T, ∞)`)
that is nonnegative at points `t s`, `|t s - (ξ̄ c' - c_* c'^{1/3} s)| ≤ R_off`, of every prescribed site
`s ∈ D.S.erase D.tm` (`t s` and the offsets may depend on `g`) satisfies
`T ≥ ξ̄ c' + c_* |t_{m₀}| c'^{1/3} - D_-`.  For `D.Q = 0` (`m₀ = 1`, `t_{m₀} = a₁`) this is Theorem `W1'(1)`
(`theoremFTLFW_W_of_YVFor`); for `D.Q ≠ 0` it is `ftlfw_hb_of_Q_ne_zero`.  Limitation: the vacuum slack
`C_vac > 0` of the paper is not covered (weak feasibility is `C_vac = 0`). -/
theorem ftlfw_hb (prob : FixedWeightProblem) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      prob.IsWeaklyFeasible (c' / 12) T g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T := by
  by_cases hQ : D.Q = 0
  · obtain ⟨Q⟩ := LemmaQData.nonempty prob
    obtain ⟨c₂, C, -, -, hft⟩ := theoremFTLFW_W_of_YVFor Q Q.bvChoice_pos Q.bvChoice_le
      Q.yvInputForW_bvChoice
    have htm : D.tm = airyZero 1 := shellHBData_tm_eq_a1_of_Q_eq_zero D hQ
    refine ⟨c₂, C, fun c' hc' T g t _ hg => ?_⟩
    have := hft hc' hg
    have hA : Aopt = cStar * |D.tm| := by rw [htm]; rfl
    rw [hA] at this
    exact this
  · exact ftlfw_hb_of_Q_ne_zero prob D hQ hR_off

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.twoEdgeInstance_of_YVForHB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoEdgeInstance_of_YVForHB

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ftlfw_hb_of_Q_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ftlfw_hb_of_Q_ne_zero

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ftlfw_hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ftlfw_hb

end FormalResearch.ModularBootstrap.FoldTip
