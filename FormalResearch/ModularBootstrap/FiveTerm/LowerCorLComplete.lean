module

public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuantC1AiryLimit
public import FormalResearch.ModularBootstrap.FiveTerm.LowerCorL

/-!
# Complete `rem:corL`: effective slope, `C¹` convergence and violation size at spinless Virasoro

Source: `CFT/modular_bootstrap/paper/remainder.tex`, Corollary L$^*$.1 (`rem:corL`, lines 239–250),
recalled from `ft:PP` (Proposition P (1)–(3)) and `teb:quant_c1` (Proposition TE.0 at `α = 0`).

This module completes `FiveTerm/LowerCorL.lean` (`corL_virasoro`) without editing `LowerCorL.lean`
or `ConcreteBootstrap/QuantC1Airy.lean`.  Using the uniform `C¹` convergence
`teb_quant_c1_typeII_c1` (`ConcreteBootstrap/QuantC1AiryLimit.lean`), it proves the full statement
`corL_virasoro_complete` matching the TeX across all four clauses:

* **(a) envelope**: on `closedBall (0 : ℂ) (virasoroAC c' ^ 2) \ {u | u.im = 0 ∧ u.re ≤ 0}`,
  `‖Ψ̃(u)‖ ≤ C₀ e(u) exp(ς_{c'} Re √u) ‖u‖^{-1/2} (Re √u)^{-1}` with
  `ς_{c'} = C₁ c'^{-1/3} log c'`, together with holomorphy on the disc and reality on
  `[-A_c², A_c²]` (from `rem:thmL` / `lemmaQ_part2`);
* **(b) slope**: for violating `g` (`T < Δ(a₁)`, equivalently `x̃ := ũ_T - a₁ > 0`),
  `x̃ ≤ 1/2` and `Re Ψ̃(a₁ + x̃/2) ≥ Ai'(a₁)² x̃ / (8 L_*)` (the exact TeX constant, improving
  `corL_virasoro`'s `quantC1KappaStar = Ai'(a₁)² / (32 L_*)`);
* **(c) `C¹` bound and convergence**: for violating `g`,
  `‖Ψ̃'‖ ≤ C₁` on the full interval `[a₁ - 1, a₁ + 1]` (improving `corL_virasoro`'s
  `[a₁ - δ_*, a₁ + δ_*]`), and `Ψ̃ → f_*/(2 L_*)` in `C¹([a₁ - 1, a₁ + 1])` uniformly over
  violating `g` as `c' → ∞`;
* **(d) violation size**: for violating `g`, `x̃ ≤ C_minus c'^{-1/3} log c'` (in fact `x̃ ≤ C_minus c'^{-1/3}`
  from `corL_virasoro`).

Convention note: as throughout `ModularBootstrap`, Lean's `c'` is the paper's `c' = c - 1`
(`a = c' / 12`), and the threshold constants are proved via normal-families compactness (classical
existence `∃ c₁, ...`) rather than the compactness-free `O(c'^{-1/18} (log c')^{1/6})` rate of
Paper I's Proposition TE.0.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Contour
  FormalResearch.ModularBootstrap.TipFront

/-- Uniform `C¹(closedBall 0 R₁)` convergence of `virasoroPsiTilde c' g` to `f_*/(2 L_*)`
over all violating spinless Virasoro tests `g` as `c' → ∞`. -/
lemma virasoroPsiTilde_c1_tendsto (R₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_ε : ℝ, virasoroCQEnv ≤ c_ε ∧ ∀ {c' T : ℝ}, c_ε ≤ c' → ∀ {g : ℝ → ℝ},
      virasoroProblem.IsWeaklyFeasible (c' / 12) T g →
      T < virasoroDeltaChart c' (airyZero 1) →
      ∀ z ∈ closedBall (0 : ℂ) R₁,
        ‖virasoroPsiTilde c' g z - airyExtremal z / (2 * (LStar : ℂ))‖ ≤ ε ∧
        ‖deriv (virasoroPsiTilde c' g) z -
          deriv (fun u => airyExtremal u / (2 * (LStar : ℂ))) z‖ ≤ ε := by
  obtain ⟨c_Q1, C_gap, κ_gap, _, hC_gap, hκ_gap, hQ1⟩ := lemmaQ_part1
  have hQ_c1 := teb_quant_c1_typeII_c1 virasoroEnvC0_pos
    (fun c' => virasoroAC c' ^ 2) virasoroSigma (fun c' => C_gap * Real.exp (-κ_gap * c'))
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (mul_pos two_pos (pow_pos virasoroBV_pos 2)) |>.congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with c' hc'
            rw [virasoroAC_sq c' hc']))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with c' hc'; exact virasoroSigma_nonneg hc')
    virasoroSigma_tendsto_zero
    (by
      have ht : Tendsto (fun c' : ℝ => -κ_gap * c') atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith only [hκ_gap])
      simpa only [mul_zero, Function.comp] using (Real.tendsto_exp_atBot.comp ht).const_mul C_gap)
    R₁ hε
  obtain ⟨c_lim, _, hLim⟩ := hQ_c1
  have hevA : ∀ᶠ c' : ℝ in atTop, |airyZero 1| + 1 ≤ virasoroAC c' ^ 2 := by
    have ht : Tendsto (fun c' : ℝ => 2 * virasoroBV ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (pow_pos virasoroBV_pos 2))
    filter_upwards [ht.eventually_ge_atTop (|airyZero 1| + 1), eventually_ge_atTop (0 : ℝ)]
      with c' hc' hc'0
    rwa [virasoroAC_sq c' hc'0]
  obtain ⟨c_A, hc_A⟩ := eventually_atTop.mp hevA
  set c_ε : ℝ := max virasoroCQEnv (max c_Q1 (max c_lim c_A))
  refine ⟨c_ε, le_max_left _ _, fun {c' T} hc' {g} hg hT_lt => ?_⟩
  have hc'_Qenv : virasoroCQEnv ≤ c' := (le_max_left _ _).trans hc'
  have hc'_Q1 : c_Q1 ≤ c' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc')
  have hc'_lim : c_lim ≤ c' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc'))
  have hc'_A : c_A ≤ c' :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc'))
  have hc'_10000 : 10000 ≤ c' :=
    (by unfold c_PJ_complex; norm_num : (10000 : ℝ) ≤ c_PJ_complex).trans
      (c_PJ_complex_le_virasoroCQEnv.trans hc'_Qenv)
  have hc'_pos : 0 < c' := by linarith only [hc'_10000]
  obtain ⟨hM_pos, hdl_bd, _, hT_A2⟩ := hQ1 hc'_Q1 hg
  have hQ2 := lemmaQ_part2 hc'_Qenv hg.1 hM_pos
  have hQ3 := lemmaQ_part3 hc'_Qenv hg
  have hA2_ge : |airyZero 1| + 1 ≤ virasoroAC c' ^ 2 := hc_A c' hc'_A
  have hsA : StrictAntiOn (virasoroDeltaChart c')
      (Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2)) := virasoroDeltaChart_strictAnti hc'_pos
  have ha1_abs := abs_le.mp (le_refl |airyZero 1|)
  have ha1_mem : airyZero 1 ∈ Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2) :=
    ⟨by linarith only [ha1_abs.1, hA2_ge], by linarith only [ha1_abs.2, hA2_ge]⟩
  have hnegA2_mem : -(virasoroAC c' ^ 2) ∈ Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2) :=
    ⟨le_rfl, by linarith only [sq_nonneg (virasoroAC c')]⟩
  have hT_lt_neg : T < virasoroDeltaChart c' (-(virasoroAC c' ^ 2)) :=
    hT_lt.trans (hsA hnegA2_mem ha1_mem (by linarith only [ha1_abs.1, hA2_ge]))
  have huT_Ioo := hQ3.2.2.1 hT_lt_neg hT_A2
  have hu_mem := virasoroUT_between hc'_pos (a := -(virasoroAC c' ^ 2)) (b := virasoroAC c' ^ 2)
    le_rfl le_rfl (by linarith only [sq_nonneg (virasoroAC c')]) hT_A2.le hT_lt_neg.le
  set u_T := virasoroUT c' T
  have huT_Icc : u_T ∈ Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2) := hu_mem.1
  have ha1_lt_uT : airyZero 1 < u_T := by
    by_contra hle
    have h1 := hsA.antitoneOn huT_Icc ha1_mem (not_lt.mp hle)
    linarith only [hu_mem.2, hT_lt, h1]
  refine hLim c' hc'_lim (virasoroPsiTilde c' g) u_T ?_ ?_ ?_ ha1_lt_uT huT_Ioo.2.le ?_ hQ3.2.1 ?_ ?_
  · exact hQ2.1.mono fun z hz => virasoro_closedBall_subset_psiDom hc'_pos hz
  · intro x hx
    exact (hQ2.2.1 x (abs_le.mpr hx)).1
  · intro u hu hcut
    exact hQ2.2.2 u hu hcut
  · intro x hx
    have hT_le : T ≤ virasoroDeltaChart c' x := by
      rw [← hu_mem.2]
      exact hsA.antitoneOn ⟨hx.1, hx.2.trans huT_Ioo.2.le⟩ huT_Icc hx.2
    exact hQ3.1 x (abs_le.mpr ⟨hx.1, hx.2.trans huT_Ioo.2.le⟩) hT_le
  · have h_half := hQ3.2.2.2.1 hT_lt_neg hT_A2.le
    linarith only [h_half.2.2, hdl_bd]
  · intro R' hR'_mem hR'_uT
    have hT_le_R' : T ≤ virasoroDeltaChart c' (-R') := by
      rw [← hu_mem.2]
      exact hsA.antitoneOn
        ⟨by linarith only [hR'_mem.2], by linarith only [hR'_mem.1, hR'_mem.2]⟩ huT_Icc hR'_uT
    exact (hQ3.2.2.2.2 R' hR'_mem.1 hR'_mem.2 hT_le_R').2.trans hdl_bd

/-- **`rem:corL` (Corollary L$^*$.1) at spinless Virasoro, complete statement**
(`CFT/modular_bootstrap/paper/remainder.tex`, lines 239–250): all four clauses (a) envelope
(with holomorphy and reality on the Langer disc), (b) exact slope `Ai'(a₁)² x̃ / (8 L_*)`
and `x̃ ≤ 1/2`, (c) uniform `C¹` derivative bound on `[a₁ - 1, a₁ + 1]` and uniform
`C¹([a₁ - 1, a₁ + 1])` convergence to `f_*/(2 L_*)`, and (d) violation size
`x̃ ≤ C_minus c'^{-1/3} log c'`. -/
theorem corL_virasoro_complete :
    ∃ c₁ C₀ C₁ C_minus : ℝ, virasoroCQEnv ≤ c₁ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 ≤ C_minus ∧
      (∀ {c' T : ℝ}, c₁ ≤ c' → ∀ {g : ℝ → ℝ},
        virasoroProblem.IsWeaklyFeasible (c' / 12) T g →
        AnalyticOnNhd ℂ (virasoroPsiTilde c' g) (closedBall (0 : ℂ) (virasoroAC c' ^ 2)) ∧
        (∀ x ∈ Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2),
          (virasoroPsiTilde c' g (x : ℂ)).im = 0) ∧
        (∀ u : ℂ, u ∈ closedBall (0 : ℂ) (virasoroAC c' ^ 2) → ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖virasoroPsiTilde c' g u‖ ≤
            C₀ * airyEnv u *
              Real.exp (C₁ * c' ^ (-(1 / 3 : ℝ)) * Real.log c' * (u ^ (1 / 2 : ℂ)).re) *
              ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) ∧
        (T < virasoroDeltaChart c' (airyZero 1) →
          0 < virasoroUT c' T - airyZero 1 ∧
          virasoroUT c' T - airyZero 1 ≤ 1 / 2 ∧
          airyAi' (airyZero 1) ^ 2 * (virasoroUT c' T - airyZero 1) / (8 * LStar) ≤
            (virasoroPsiTilde c' g ((airyZero 1 + (virasoroUT c' T - airyZero 1) / 2 : ℝ) : ℂ)).re ∧
          (∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
            ‖deriv (virasoroPsiTilde c' g) (x : ℂ)‖ ≤ C₁) ∧
          virasoroUT c' T - airyZero 1 ≤ C_minus * c' ^ (-(1 / 3 : ℝ)) * Real.log c')) ∧
      (∀ ε : ℝ, 0 < ε → ∃ c_ε : ℝ, ∀ {c' T : ℝ}, c_ε ≤ c' → ∀ {g : ℝ → ℝ},
        virasoroProblem.IsWeaklyFeasible (c' / 12) T g →
        T < virasoroDeltaChart c' (airyZero 1) →
        ∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
          ‖virasoroPsiTilde c' g (x : ℂ) - airyExtremal (x : ℂ) / (2 * (LStar : ℂ))‖ ≤ ε ∧
          ‖deriv (virasoroPsiTilde c' g) (x : ℂ) -
            deriv (fun u => airyExtremal u / (2 * (LStar : ℂ))) (x : ℂ)‖ ≤ ε) := by
  let a₁ : ℝ := airyZero 1
  let f₀ : ℂ → ℂ := fun u => airyExtremal u / (2 * (LStar : ℂ))
  let κ : ℝ := airyAi' a₁ ^ 2 / (8 * LStar)
  have hAi'_sq_pos : 0 < airyAi' a₁ ^ 2 := quantC1WStar_pos
  have hL_pos : 0 < LStar := LStar_pos
  have hκ_pos : 0 < κ := div_pos hAi'_sq_pos (by linarith only [hL_pos])
  -- Regularity and exact derivative of `f₀ = f_*/(2 L_*)` at `a₁`
  have hf0_diff : Differentiable ℂ f₀ := differentiable_airyExtremal.div_const _
  have hf0_an : AnalyticOnNhd ℂ f₀ univ :=
    (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hf0_diff.differentiableOn
  have hf0_deriv_cont : Continuous (fun x : ℝ => deriv f₀ (x : ℂ)) :=
    (continuousOn_univ.mp (hf0_an.deriv).continuousOn).comp continuous_ofReal
  have hf0_deriv_a1 : deriv f₀ (a₁ : ℂ) = ((-(4 * κ) : ℝ) : ℂ) := by
    have h1 : HasDerivAt f₀ (deriv airyExtremal (a₁ : ℂ) / (2 * (LStar : ℂ))) (a₁ : ℂ) :=
      (differentiable_airyExtremal (a₁ : ℂ)).hasDerivAt.div_const (2 * (LStar : ℂ))
    rw [h1.deriv, airyExtremal_deriv_a1]
    dsimp [κ]
    have hLne : (LStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
    push_cast
    field_simp [hLne]
    ring
  -- Neighborhood `[a₁ - δ, a₁ + δ]` where `Re f₀' ≤ -3 κ`
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ x ∈ Icc (a₁ - δ) (a₁ + δ), (deriv f₀ (x : ℂ)).re ≤ -3 * κ := by
    have hcont_re : ContinuousAt (fun x : ℝ => (deriv f₀ (x : ℂ)).re) a₁ :=
      (Complex.continuous_re.comp hf0_deriv_cont).continuousAt
    have hval : (deriv f₀ (a₁ : ℂ)).re = -4 * κ := by
      rw [hf0_deriv_a1, Complex.ofReal_re]; ring
    have hev : ∀ᶠ x : ℝ in 𝓝 a₁, (deriv f₀ (x : ℂ)).re ≤ -3 * κ := by
      rw [ContinuousAt, hval] at hcont_re
      exact hcont_re (Iic_mem_nhds (by linarith only [hκ_pos]))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
    refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr_pos) (by norm_num), min_le_right _ _,
      fun x hx => hr x ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : |x - a₁| ≤ min (r / 2) (1 / 2) :=
      abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    exact hsub.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  obtain ⟨δ, hδ_pos, hδ_half, hδ_slope⟩ := hδ_ex
  -- Uniform bound on `‖deriv f₀‖` on `[a₁ - 1, a₁ + 1]`
  obtain ⟨M_d, hM_d⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf0_deriv_cont.norm.continuousOn (s := Icc (a₁ - 1) (a₁ + 1)))
  have hM_d_nn : 0 ≤ M_d := by
    have h1 := hM_d a₁ ⟨by linarith only, by linarith only⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact (norm_nonneg _).trans h1
  -- Gather `corL_virasoro`, `lemmaQ_part1`, and `virasoroPsiTilde_c1_tendsto`
  obtain ⟨c_corL, K, hc_corL, hK0, hcorL⟩ := corL_virasoro
  obtain ⟨c_Q1, _, _, _, _, _, hQ1⟩ := lemmaQ_part1
  let R₁ : ℝ := |a₁| + 1
  obtain ⟨c_sl, _, hsl⟩ := virasoroPsiTilde_c1_tendsto R₁ (lt_min one_pos hκ_pos)
  have hev_x : ∀ᶠ c' : ℝ in atTop, K * c' ^ (-(1 / 3 : ℝ)) ≤ δ := by
    have ht : Tendsto (fun c' : ℝ => K * c' ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K
    exact ht.eventually (Iic_mem_nhds hδ_pos)
  have hev_A : ∀ᶠ c' : ℝ in atTop, |a₁| + 1 < virasoroAC c' ^ 2 := by
    have ht : Tendsto (fun c' : ℝ => 2 * virasoroBV ^ 2 * c' ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (pow_pos virasoroBV_pos 2))
    filter_upwards [ht.eventually_gt_atTop (|a₁| + 1), eventually_ge_atTop (0 : ℝ)]
      with c' hc' hc'0
    rwa [virasoroAC_sq c' hc'0]
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp (hev_x.and hev_A)
  set C₀ : ℝ := virasoroEnvC0
  set C₁ : ℝ := max virasoroEnvC1 (M_d + 1)
  set C_minus : ℝ := K
  set c₁ : ℝ := max c_corL (max c_Q1 (max c_sl c_ev))
  have hC0_pos : 0 < C₀ := virasoroEnvC0_pos
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le virasoroEnvC1_pos (le_max_left _ _)
  refine ⟨c₁, C₀, C₁, C_minus, hc_corL.trans (le_max_left _ _), hC0_pos, hC1_pos, hK0, ?_, ?_⟩
  · intro c' T hc' g hg
    have hc'_corL : c_corL ≤ c' := (le_max_left _ _).trans hc'
    have hc'_Qenv : virasoroCQEnv ≤ c' := hc_corL.trans hc'_corL
    have hc'_Q1 : c_Q1 ≤ c' :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hc')
    have hc'_sl : c_sl ≤ c' :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc'))
    have hc'_ev : c_ev ≤ c' :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc'))
    obtain ⟨hK_le_δ, hA2_gt⟩ := hc_ev c' hc'_ev
    have hc'_10000 : 10000 ≤ c' :=
      (by unfold c_PJ_complex; norm_num : (10000 : ℝ) ≤ c_PJ_complex).trans
        (c_PJ_complex_le_virasoroCQEnv.trans hc'_Qenv)
    have hc'_pos : 0 < c' := by linarith only [hc'_10000]
    have hlog_ge1 : 1 ≤ Real.log c' := by
      have hexp1 : Real.exp 1 ≤ c' := by
        have := Real.exp_one_lt_d9
        linarith only [this, hc'_10000]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp1
    obtain ⟨hM_pos, _, _, hT_A2⟩ := hQ1 hc'_Q1 hg
    have hQ2 := lemmaQ_part2 hc'_Qenv hg.1 hM_pos
    have hQ3 := lemmaQ_part3 hc'_Qenv hg
    have hcorL_g := hcorL hc'_corL hg
    have hPsi_an : AnalyticOnNhd ℂ (virasoroPsiTilde c' g) (closedBall (0 : ℂ) (virasoroAC c' ^ 2)) :=
      hQ2.1.mono fun z hz => virasoro_closedBall_subset_psiDom hc'_pos hz
    refine ⟨hPsi_an, fun x hx => (hQ2.2.1 x (abs_le.mpr hx)).1, ?_, ?_⟩
    · -- (a) envelope with `C₁ = max virasoroEnvC1 (M_d + 1)`
      intro u hu hcut
      have h1 := hcorL_g.1 u hu hcut
      have hre_nn : 0 ≤ (u ^ (1 / 2 : ℂ)).re := cpow_half_re_nonneg u
      have hfac_nn : 0 ≤ c' ^ (-(1 / 3 : ℝ)) * Real.log c' * (u ^ (1 / 2 : ℂ)).re :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'_pos.le _) (by linarith only [hlog_ge1])) hre_nn
      have hsig_le : virasoroSigma c' * (u ^ (1 / 2 : ℂ)).re ≤
          C₁ * c' ^ (-(1 / 3 : ℝ)) * Real.log c' * (u ^ (1 / 2 : ℂ)).re := by
        unfold virasoroSigma
        have hle : virasoroEnvC1 ≤ C₁ := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hle hfac_nn
        linarith only [hmul]
      have hexp_le : Real.exp (virasoroSigma c' * (u ^ (1 / 2 : ℂ)).re) ≤
          Real.exp (C₁ * c' ^ (-(1 / 3 : ℝ)) * Real.log c' * (u ^ (1 / 2 : ℂ)).re) :=
        Real.exp_le_exp.mpr hsig_le
      have hae_nn : 0 ≤ airyEnv u := (airyEnv_pos u).le
      have hnorm_nn : 0 ≤ ‖u‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg u) _
      have hinv_nn : 0 ≤ ((u ^ (1 / 2 : ℂ)).re)⁻¹ := inv_nonneg.mpr hre_nn
      exact h1.trans (by gcongr)
    · -- (b), (c-bound), (d) for violating `g`
      intro hT_lt
      obtain ⟨ha1_lt_uT, hx_K, hx_half, _, _⟩ := hcorL_g.2 hT_lt
      set u_T := virasoroUT c' T
      set x_v := u_T - a₁
      have hx_pos : 0 < x_v := sub_pos.mpr ha1_lt_uT
      have hx_le_δ : x_v ≤ δ := hx_K.trans hK_le_δ
      have hc1_near := hsl hc'_sl hg hT_lt
      have hx_in_R1 : ∀ x ∈ Icc (a₁ - 1) (a₁ + 1), (x : ℂ) ∈ closedBall (0 : ℂ) R₁ := by
        intro x hx
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        have hsub : |x - a₁| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
        calc |x| = |(x - a₁) + a₁| := by ring_nf
          _ ≤ |x - a₁| + |a₁| := abs_add_le _ _
          _ ≤ R₁ := by dsimp [R₁]; linarith only [hsub]
      -- (c-bound) on `[a₁ - 1, a₁ + 1]`
      have hC1_bd : ∀ x ∈ Icc (a₁ - 1) (a₁ + 1),
          ‖deriv (virasoroPsiTilde c' g) (x : ℂ)‖ ≤ C₁ := by
        intro x hx
        have hd := (hc1_near (x : ℂ) (hx_in_R1 x hx)).2
        have hd1 : ‖deriv (virasoroPsiTilde c' g) (x : ℂ) - deriv f₀ (x : ℂ)‖ ≤ 1 :=
          hd.trans (min_le_left _ _)
        have hfd : ‖deriv f₀ (x : ℂ)‖ ≤ M_d := by
          have := hM_d x hx
          rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        have htri : ‖deriv (virasoroPsiTilde c' g) (x : ℂ)‖ ≤ ‖deriv f₀ (x : ℂ)‖ + 1 := by
          calc ‖deriv (virasoroPsiTilde c' g) (x : ℂ)‖
              = ‖(deriv (virasoroPsiTilde c' g) (x : ℂ) - deriv f₀ (x : ℂ)) + deriv f₀ (x : ℂ)‖ := by
                ring_nf
            _ ≤ ‖deriv (virasoroPsiTilde c' g) (x : ℂ) - deriv f₀ (x : ℂ)‖ + ‖deriv f₀ (x : ℂ)‖ :=
                norm_add_le _ _
            _ ≤ 1 + ‖deriv f₀ (x : ℂ)‖ := add_le_add hd1 le_rfl
            _ = ‖deriv f₀ (x : ℂ)‖ + 1 := add_comm _ _
        have hleC1 : M_d + 1 ≤ C₁ := le_max_right _ _
        linarith only [htri, hfd, hleC1]
      -- (b) exact slope bound via FTC on `[a₁ + x_v / 2, u_T]`
      have hslope_exact : airyAi' a₁ ^ 2 * x_v / (8 * LStar) ≤
          (virasoroPsiTilde c' g ((a₁ + x_v / 2 : ℝ) : ℂ)).re := by
        set x_mid : ℝ := a₁ + x_v / 2
        have hmid_le_uT : x_mid ≤ u_T := by dsimp [x_mid, x_v]; linarith only [hx_pos]
        have hsub_δ : Icc x_mid u_T ⊆ Icc (a₁ - δ) (a₁ + δ) := fun x hx =>
          ⟨by dsimp [x_mid] at hx; linarith only [hx.1, hx_pos, hδ_pos],
           by linarith only [hx.2, hx_le_δ]⟩
        have hsub_1 : Icc (a₁ - δ) (a₁ + δ) ⊆ Icc (a₁ - 1) (a₁ + 1) :=
          Icc_subset_Icc (by linarith only [hδ_half]) (by linarith only [hδ_half])
        have hin_ball : ∀ x ∈ Icc x_mid u_T, (x : ℂ) ∈ ball (0 : ℂ) (virasoroAC c' ^ 2) := by
          intro x hx
          have h1 := hx_in_R1 x (hsub_1 (hsub_δ hx))
          rw [mem_closedBall_zero_iff] at h1
          rw [mem_ball_zero_iff]
          exact h1.trans_lt hA2_gt
        have hderiv : ∀ x ∈ Set.uIcc x_mid u_T,
            HasDerivAt (fun t : ℝ => (virasoroPsiTilde c' g (t : ℂ)).re)
              ((deriv (virasoroPsiTilde c' g) (x : ℂ)).re) x := by
          intro x hx
          rw [Set.uIcc_of_le hmid_le_uT] at hx
          have hx_ball := hin_ball x hx
          have hd_C := ((hPsi_an (x : ℂ) (ball_subset_closedBall hx_ball)).differentiableAt.hasDerivAt).comp_ofReal
          exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_C
        have hcont_deriv : ContinuousOn (fun x : ℝ => (deriv (virasoroPsiTilde c' g) (x : ℂ)).re)
            (Icc x_mid u_T) := by
          have h_an_d : AnalyticOnNhd ℂ (deriv (virasoroPsiTilde c' g))
              (ball (0 : ℂ) (virasoroAC c' ^ 2)) :=
            (hPsi_an.mono ball_subset_closedBall).deriv
          refine Complex.continuous_re.comp_continuousOn ?_
          exact h_an_d.continuousOn.comp continuous_ofReal.continuousOn fun x hx => hin_ball x hx
        have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont_deriv.intervalIntegrable_of_Icc hmid_le_uT)
        have hderiv_le : ∀ x ∈ Icc x_mid u_T,
            (deriv (virasoroPsiTilde c' g) (x : ℂ)).re ≤ -2 * κ := by
          intro x hx
          have hxδ := hsub_δ hx
          have hd := (hc1_near (x : ℂ) (hx_in_R1 x (hsub_1 hxδ))).2.trans (min_le_right _ _)
          have hre_diff : (deriv (virasoroPsiTilde c' g) (x : ℂ) - deriv f₀ (x : ℂ)).re ≤ κ :=
            (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).2
          simp only [Complex.sub_re] at hre_diff
          have hf0_le := hδ_slope x hxδ
          linarith only [hre_diff, hf0_le]
        have hint_le : ∫ x in x_mid..u_T, (deriv (virasoroPsiTilde c' g) (x : ℂ)).re ≤
            ∫ _ in x_mid..u_T, (-2 * κ) :=
          intervalIntegral.integral_mono_on hmid_le_uT
            (hcont_deriv.intervalIntegrable_of_Icc hmid_le_uT) intervalIntegrable_const hderiv_le
        rw [hev, intervalIntegral.integral_const, smul_eq_mul] at hint_le
        -- Nonnegativity at `u_T`
        have hsA : StrictAntiOn (virasoroDeltaChart c')
            (Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2)) :=
          virasoroDeltaChart_strictAnti hc'_pos
        have ha1_abs := abs_le.mp (le_refl |a₁|)
        have ha1_mem : a₁ ∈ Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2) :=
          ⟨by linarith only [ha1_abs.1, hA2_gt], by linarith only [ha1_abs.2, hA2_gt]⟩
        have hnegA2_mem : -(virasoroAC c' ^ 2) ∈ Icc (-(virasoroAC c' ^ 2)) (virasoroAC c' ^ 2) :=
          ⟨le_rfl, by linarith only [sq_nonneg (virasoroAC c')]⟩
        have hT_lt_neg : T < virasoroDeltaChart c' (-(virasoroAC c' ^ 2)) :=
          hT_lt.trans (hsA hnegA2_mem ha1_mem (by linarith only [ha1_abs.1, hA2_gt]))
        have hu_mem := virasoroUT_between hc'_pos (a := -(virasoroAC c' ^ 2))
          (b := virasoroAC c' ^ 2) le_rfl le_rfl (by linarith only [sq_nonneg (virasoroAC c')])
          hT_A2.le hT_lt_neg.le
        have huT_pos : 0 ≤ (virasoroPsiTilde c' g (u_T : ℂ)).re :=
          hQ3.1 u_T (abs_le.mpr hu_mem.1) (by rw [hu_mem.2])
        have hdiff : (u_T - x_mid) * (-2 * κ) = -(κ * x_v) := by
          dsimp [x_mid, x_v]; ring
        have hκx : airyAi' a₁ ^ 2 * x_v / (8 * LStar) = κ * x_v := by
          dsimp [κ]; ring
        rw [hdiff] at hint_le
        rw [hκx]
        linarith only [hint_le, huT_pos]
      -- (d) violation size `x_v ≤ C_minus c'^{-1/3} log c'`
      have hx_log : x_v ≤ C_minus * c' ^ (-(1 / 3 : ℝ)) * Real.log c' := by
        have hnn : 0 ≤ C_minus * c' ^ (-(1 / 3 : ℝ)) :=
          mul_nonneg hK0 (Real.rpow_nonneg hc'_pos.le _)
        calc x_v ≤ C_minus * c' ^ (-(1 / 3 : ℝ)) := hx_K
          _ = C_minus * c' ^ (-(1 / 3 : ℝ)) * 1 := (mul_one _).symm
          _ ≤ C_minus * c' ^ (-(1 / 3 : ℝ)) * Real.log c' :=
              mul_le_mul_of_nonneg_left hlog_ge1 hnn
      exact ⟨hx_pos, hx_half, hslope_exact, hC1_bd, hx_log⟩
  · -- (c) uniform `C¹([a₁ - 1, a₁ + 1])` convergence to `f_*/(2 L_*)`
    intro ε hε
    obtain ⟨c_ε, _, hc_ε⟩ := virasoroPsiTilde_c1_tendsto R₁ hε
    refine ⟨c_ε, fun {c' T} hc' {g} hg hT_lt x hx => ?_⟩
    have hx_R1 : (x : ℂ) ∈ closedBall (0 : ℂ) R₁ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hsub : |x - a₁| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      calc |x| = |(x - a₁) + a₁| := by ring_nf
        _ ≤ |x - a₁| + |a₁| := abs_add_le _ _
        _ ≤ R₁ := by dsimp [R₁]; linarith only [hsub]
    exact hc_ε hc' hg hT_lt (x : ℂ) hx_R1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.corL_virasoro_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.corL_virasoro_complete

end FormalResearch.ModularBootstrap.FiveTerm
