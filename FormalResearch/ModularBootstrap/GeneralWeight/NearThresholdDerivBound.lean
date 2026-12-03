module

public import FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdC1

/-!
# Uniform `C¹` Derivative Bound on `[a₁ - 1, a₁ + 1]` for Near-Threshold Tests (`teb:quant_c1_near`)

Source: `CFT/common/two_edge_bootstrap.tex`, Remark `TE.0♭` (`teb:quant_c1_near`) and Proposition `TE.0'`
(`teb:quant_c1_hb`), and `CFT/modular_bootstrap/paper/constant_term_universality.tex` (`ctu:main`, Step 1).

Extracts the compact `C¹` convergence from the proof of `GeneralWeight.nearThreshold_psiTilde_c1` as
reusable theorems, and upgrades it by contradiction to the uniform (non-sequential) absolute derivative
bound on `[a₁ - 1, a₁ + 1]` required by the sign-free near-threshold bootstrap `TE.2(6)`:

* `nearThresholdC1`: universal constant `1 + sup_{[a₁ - 1, a₁ + 1]} ‖G₀'‖` matching Remark `TE.0♭`.
* `nearThreshold_psiTilde_c1_compact`: sequential compact `C¹` convergence of `psiTilde prob` and
  `deriv (psiTilde prob)` to `normProfile airyExtremal` on every closed disc `closedBall 0 R`.
* `nearThreshold_deriv_uniform_bound`: uniform (non-sequential) bound `‖deriv Ψ̃‖ ≤ nearThresholdC1`
  on `[a₁ - 1, a₁ + 1]` and `Re Ψ̃' ≤ -gwSlopeKappa` on `[a₁ - δ_*, a₁ + δ_*]` for every weakly
  feasible test with `T ≤ ξ̄ c + A_opt c^{1/3} + M` (either sign of `u_T - a₁`).
* `nearThreshold_deriv_bound_of_deltaChart`: the same in the `TE.2(6)` form
  `T ≤ Δ(a₁ - K₁ c^{-1/3})`.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-! ### 1. Universal `C¹` Derivative Constant `nearThresholdC1` -/

/-- Universal `C¹` derivative upper bound on `[a₁ - 1, a₁ + 1]` matching Remark `TE.0♭`
(`two_edge_bootstrap.tex`, `teb:quant_c1_near`): `C₁ := 1 + sup_{[a₁ - 1, a₁ + 1]} ‖G₀'‖`. -/
def nearThresholdC1 : ℝ :=
  1 + sSup ((fun x : ℝ => ‖deriv (normProfile airyExtremal) (x : ℂ)‖) ''
    Icc (airyZero 1 - 1) (airyZero 1 + 1))

private lemma continuous_deriv_normProfile_airyExtremal :
    Continuous (fun x : ℝ => ‖deriv (normProfile airyExtremal) (x : ℂ)‖) := by
  have hdiff : Differentiable ℂ (normProfile airyExtremal) := by
    intro u
    unfold normProfile
    exact (differentiable_airyExtremal u).const_mul _
  have han : AnalyticOnNhd ℂ (normProfile airyExtremal) univ :=
    (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hdiff.differentiableOn
  have hcont_c : Continuous (deriv (normProfile airyExtremal)) :=
    continuous_iff_continuousAt.mpr fun z => (han.deriv z (mem_univ _)).continuousAt
  exact (hcont_c.comp continuous_ofReal).norm

lemma norm_deriv_normProfile_airyExtremal_le {x : ℝ}
    (hx : x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1)) :
    ‖deriv (normProfile airyExtremal) (x : ℂ)‖ ≤ nearThresholdC1 - 1 := by
  have hbdd : BddAbove ((fun y : ℝ => ‖deriv (normProfile airyExtremal) (y : ℂ)‖) ''
      Icc (airyZero 1 - 1) (airyZero 1 + 1)) :=
    (isCompact_Icc.image continuous_deriv_normProfile_airyExtremal).bddAbove
  have hle := le_csSup hbdd ⟨x, hx, rfl⟩
  unfold nearThresholdC1
  linarith

lemma one_le_nearThresholdC1 : 1 ≤ nearThresholdC1 := by
  have hmem : airyZero 1 ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1) := ⟨by linarith, by linarith⟩
  have hle := norm_deriv_normProfile_airyExtremal_le hmem
  have hnn : 0 ≤ ‖deriv (normProfile airyExtremal) (airyZero 1 : ℂ)‖ := norm_nonneg _
  linarith

lemma nearThresholdC1_pos : 0 < nearThresholdC1 :=
  lt_of_lt_of_le zero_lt_one one_le_nearThresholdC1

/-! ### 2. Compact `C¹` Convergence Extracted from `nearThreshold_psiTilde_c1` -/

private lemma deriv_psiS_eq' (f : ℂ → ℂ) (s : ℂ)
    (hf : DifferentiableAt ℂ f (-((betaTip : ℝ) : ℂ) * s)) :
    deriv (fun z => ((betaTip : ℝ) : ℂ) * f (-((betaTip : ℝ) : ℂ) * z)) s =
      -((betaTip : ℝ) : ℂ) ^ 2 * deriv f (-((betaTip : ℝ) : ℂ) * s) := by
  have hlin : HasDerivAt (fun z : ℂ => -((betaTip : ℝ) : ℂ) * z) (-((betaTip : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_mul (-((betaTip : ℝ) : ℂ))
  have hcomp : HasDerivAt (fun z => ((betaTip : ℝ) : ℂ) * f (-((betaTip : ℝ) : ℂ) * z))
      (((betaTip : ℝ) : ℂ) * (deriv f (-((betaTip : ℝ) : ℂ) * s) * -((betaTip : ℝ) : ℂ))) s :=
    (hf.hasDerivAt.comp s hlin).const_mul ((betaTip : ℝ) : ℂ)
  rw [hcomp.deriv]
  ring

private lemma tendstoUniformlyOn_of_psiS {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {R : ℝ}
    (hS : TendstoUniformlyOn
      (fun n s => ((betaTip : ℝ) : ℂ) * f n (-((betaTip : ℝ) : ℂ) * s))
      (fun s => ((betaTip : ℝ) : ℂ) * F (-((betaTip : ℝ) : ℂ) * s))
      atTop (closedBall (0 : ℂ) (R / betaTip))) :
    TendstoUniformlyOn f F atTop (closedBall (0 : ℂ) R) := by
  have hβ : 0 < betaTip := betaTip_pos
  rw [Metric.tendstoUniformlyOn_iff] at hS ⊢
  intro ε hε
  filter_upwards [hS (ε * betaTip) (mul_pos hε hβ)] with n hn u hu
  let s : ℂ := -(((betaTip⁻¹ : ℝ) : ℂ) * u)
  have hs_mem : s ∈ closedBall (0 : ℂ) (R / betaTip) := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    dsimp [s]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hβ.le)
  have hsu : -((betaTip : ℝ) : ℂ) * s = u := by
    dsimp [s]
    have hβc : ((betaTip : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast
    field_simp [hβc]
  have h1 := hn s hs_mem
  rw [hsu, dist_eq_norm] at h1
  rw [dist_eq_norm]
  have hfac : ((betaTip : ℝ) : ℂ) * F u - ((betaTip : ℝ) : ℂ) * f n u =
      ((betaTip : ℝ) : ℂ) * (F u - f n u) := by ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le] at h1
  have hmul : betaTip * ‖F u - f n u‖ < betaTip * ε := by linarith
  exact lt_of_mul_lt_mul_left hmul hβ.le

private lemma tendstoUniformlyOn_deriv_of_psiS' {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {R : ℝ}
    (hdiff_f : ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (f n) u)
    (hdiff_F : ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ F u)
    (hS : TendstoUniformlyOn
      (fun n s => deriv (fun z => ((betaTip : ℝ) : ℂ) * f n (-((betaTip : ℝ) : ℂ) * z)) s)
      (deriv (fun z => ((betaTip : ℝ) : ℂ) * F (-((betaTip : ℝ) : ℂ) * z)))
      atTop (closedBall (0 : ℂ) (R / betaTip))) :
    TendstoUniformlyOn (fun n => deriv (f n)) (deriv F) atTop (closedBall (0 : ℂ) R) := by
  have hβ : 0 < betaTip := betaTip_pos
  have hβ2 : 0 < betaTip ^ 2 := sq_pos_of_pos hβ
  rw [Metric.tendstoUniformlyOn_iff] at hS ⊢
  intro ε hε
  filter_upwards [hS (ε * betaTip ^ 2) (mul_pos hε hβ2), hdiff_f] with n hn hdn u hu
  let s : ℂ := -(((betaTip⁻¹ : ℝ) : ℂ) * u)
  have hs_mem : s ∈ closedBall (0 : ℂ) (R / betaTip) := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    dsimp [s]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hβ.le)
  have hsu : -((betaTip : ℝ) : ℂ) * s = u := by
    dsimp [s]
    have hβc : ((betaTip : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast
    field_simp [hβc]
  have h1 := hn s hs_mem
  rw [deriv_psiS_eq' (f n) s (hsu.symm ▸ hdn u hu),
    deriv_psiS_eq' F s (hsu.symm ▸ hdiff_F u hu), hsu] at h1
  rw [dist_eq_norm] at h1 ⊢
  have hfac : -((betaTip : ℝ) : ℂ) ^ 2 * deriv F u - (-((betaTip : ℝ) : ℂ) ^ 2 * deriv (f n) u) =
      -((betaTip : ℝ) : ℂ) ^ 2 * (deriv F u - deriv (f n) u) := by ring
  rw [hfac, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le] at h1
  have hmul : betaTip ^ 2 * ‖deriv F u - deriv (f n) u‖ < betaTip ^ 2 * ε := by linarith
  exact lt_of_mul_lt_mul_left hmul hβ2.le

/-- **Compact `C¹` convergence for near-threshold sequences (`teb:quant_c1_near`, `ctu:main` Step 1)**:
for any `prob : FixedWeightProblem`, any radius `R : ℝ`, and any sequence `(c n, g n)` with
`c n → ∞` and weakly feasible thresholds `0 ≤ T ≤ T_up n` obeying `(T_up n - ξ̄ c_n) / c_n^{1/3} → A_opt`,
both `psiTilde prob (c n) (g n)` and `deriv (psiTilde prob (c n) (g n))` converge uniformly on
`closedBall 0 R` to `normProfile airyExtremal` and its derivative. -/
theorem nearThreshold_psiTilde_c1_compact (prob : FixedWeightProblem)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {T_up : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hT_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt))
    (hg_up : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧ prob.IsWeaklyFeasible (c n / 12) T (g n))
    (R : ℝ) :
    TendstoUniformlyOn (fun n => psiTilde prob (c n) (g n))
      (normProfile airyExtremal) atTop (closedBall (0 : ℂ) R) ∧
    TendstoUniformlyOn (fun n => deriv (psiTilde prob (c n) (g n)))
      (deriv (normProfile airyExtremal)) atTop (closedBall (0 : ℂ) R) := by
  let t₁ : ℕ → ℝ := fun n => leastThreshold (g n)
  let C : CommonSource := CommonSource.ofProblem prob
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hwf_src : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧
      C.src.IsWeaklyFeasible (c n / 12) T (g n) := by
    filter_upwards [hg_up] with n ⟨T, h0, hle, hwf⟩
    exact ⟨T, h0, hle, (ofProblem_isWeaklyFeasible_iff prob).mpr hwf⟩
  have hAtt := att_of_upper_threshold_src C hc hT_lim hwf_src
  have hc12 : ∀ᶠ n in atTop, 12 * C.a₀ ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hcQ : ∀ᶠ n in atTop, Q.cQ ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (t₁ n) 0 (g n) := by
    filter_upwards [hwf_src, hc12] with n ⟨_, _, _, hT⟩ hcn
    exact isSlackFeasible_zero_of_isWeaklyFeasible C hcn (isWeaklyFeasible_leastThreshold C hT)
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop,
      (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨Aopt + 1, (hAtt.eventually (gt_mem_nhds (lt_add_one Aopt))).mono fun _ h => h.le⟩
  have hbl := airy_blnorm_s_src C Q (c' := c) (T := t₁) (η := fun _ => 0) (g := g)
    hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hsf hS
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (t₁ n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ -cStar * airyZero 1 + ε := by
    intro ε hε
    have hA : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    filter_upwards [Metric.tendsto_nhds.mp hAtt ε hε] with n hn
    rw [Real.dist_eq] at hn; rw [hA]; linarith [(abs_lt.mp hn).2]
  obtain ⟨-, -, hvalS_lim, hderivS_lim, -, -, -⟩ := hbl.2 hup
  let R₀ : ℝ := max R 0
  have hR_le : R ≤ R₀ := le_max_left _ _
  have hR₀_nn : 0 ≤ R₀ := le_max_right _ _
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (R₀ / betaTip)
  have hQA2_gt : ∀ᶠ n in atTop, R₀ + 1 < Q.AC (c n) ^ 2 := by
    have hc23 : Tendsto (fun n => 2 * Q.bV ^ 2 * (c n) ^ (2 / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos Q.bV_pos))
    filter_upwards [hc23.eventually_gt_atTop (R₀ + 1), hc.eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2
    rwa [Q.AC_sq _ h2.le]
  have hsub_s : closedBall (0 : ℂ) (R₀ / betaTip) ⊆ closedBall (0 : ℂ) ((m₀ : ℝ) + 1) :=
    closedBall_subset_closedBall (by linarith)
  have hps_eq : ∀ n, psiS (psiTildeSrc C.src) (c n) (g n) =
      fun z => ((betaTip : ℝ) : ℂ) * psiTilde prob (c n) (g n) (-((betaTip : ℝ) : ℂ) * z) := by
    intro n; funext z; unfold psiS; dsimp [C]; rw [psiTildeSrc_ofProblem]
  have hval_R₀ : TendstoUniformlyOn (fun n => psiTilde prob (c n) (g n))
      (normProfile airyExtremal) atTop (closedBall (0 : ℂ) R₀) := by
    refine tendstoUniformlyOn_of_psiS ?_
    have h1 := (hvalS_lim m₀).mono hsub_s
    have heq_fn : (fun n s => ((betaTip : ℝ) : ℂ) * psiTilde prob (c n) (g n) (-((betaTip : ℝ) : ℂ) * s)) =
        (fun n => psiS (psiTildeSrc C.src) (c n) (g n)) := by
      funext n s; exact (congrFun (hps_eq n) s).symm
    have heq_lim : (fun s => ((betaTip : ℝ) : ℂ) * normProfile airyExtremal (-((betaTip : ℝ) : ℂ) * s)) =
        normProfileS airyExtremal := rfl
    rw [heq_fn, heq_lim]
    exact h1
  have hder_R₀ : TendstoUniformlyOn (fun n => deriv (psiTilde prob (c n) (g n)))
      (deriv (normProfile airyExtremal)) atTop (closedBall (0 : ℂ) R₀) := by
    refine tendstoUniformlyOn_deriv_of_psiS' ?_ ?_ ?_
    · filter_upwards [hcQ, hwf_src, hQA2_gt, hc.eventually (eventually_gt_atTop (0 : ℝ))] with n hcQn ⟨_, _, _, hT⟩ hQA hc0 u hu
      have han := Q.analytic hcQn hT.1
      have hmem : u ∈ psiDom (c n) :=
        Q.closedBall_subset_psiDom hc0 (closedBall_subset_closedBall (by linarith) hu)
      have hd := (han u hmem).differentiableAt
      dsimp [C] at hd
      rwa [psiTildeSrc_ofProblem] at hd
    · intro u _
      unfold normProfile
      exact (differentiable_airyExtremal u).const_mul _
    · have h1 := (hderivS_lim m₀).mono hsub_s
      have heq_fn : (fun n s => deriv (fun z => ((betaTip : ℝ) : ℂ) * psiTilde prob (c n) (g n) (-((betaTip : ℝ) : ℂ) * z)) s) =
          (fun n => deriv (psiS (psiTildeSrc C.src) (c n) (g n))) := by
        funext n s; rw [hps_eq n]
      have heq_lim : deriv (fun z => ((betaTip : ℝ) : ℂ) * normProfile airyExtremal (-((betaTip : ℝ) : ℂ) * z)) =
          deriv (normProfileS airyExtremal) := rfl
      rw [heq_fn, heq_lim]
      exact h1
  exact ⟨hval_R₀.mono (closedBall_subset_closedBall hR_le),
    hder_R₀.mono (closedBall_subset_closedBall hR_le)⟩

/-! ### 3. Uniform (Non-Sequential) Derivative Bound on `[a₁ - 1, a₁ + 1]` -/

/-- **Uniform `C¹` derivative bound on `[a₁ - 1, a₁ + 1]` (`teb:quant_c1_near`, Remark `TE.0♭`)**:
for any `prob : FixedWeightProblem` and any fixed upper offset `M : ℝ`, there exists `c₀ > 0` such
that for every `c ≥ c₀` and every weakly feasible test `(T, g)` with `T ≤ ξ̄ c + A_opt c^{1/3} + M`
(either sign of `u_T - a₁`):
1. `‖deriv (psiTilde prob c g) x‖ ≤ nearThresholdC1` for all `x ∈ [a₁ - 1, a₁ + 1]`;
2. `(deriv (psiTilde prob c g) x).re ≤ -gwSlopeKappa` for all `x ∈ [a₁ - δ_*, a₁ + δ_*]`. -/
theorem nearThreshold_deriv_uniform_bound (prob : FixedWeightProblem) (M : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ xiBar * c + Aopt * c ^ ((1 : ℝ) / 3) + M →
      (∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
        ‖deriv (psiTilde prob c g) (x : ℂ)‖ ≤ nearThresholdC1) ∧
      (∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob c g) (x : ℂ)).re ≤ -gwSlopeKappa) := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ c : ℝ, max ((n : ℝ) + 1) 1 ≤ c ∧ ∃ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g ∧
      T ≤ xiBar * c + Aopt * c ^ ((1 : ℝ) / 3) + M ∧
      ¬ ((∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
            ‖deriv (psiTilde prob c g) (x : ℂ)‖ ≤ nearThresholdC1) ∧
          (∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
            (deriv (psiTilde prob c g) (x : ℂ)).re ≤ -gwSlopeKappa)) := by
    intro n
    obtain ⟨c, T, hc_ge, g, hwf, hTle, hfail⟩ := hnot (max ((n : ℝ) + 1) 1) (by positivity)
    exact ⟨c, hc_ge, T, g, hwf, hTle, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, hlt⟩ := hfail h1
      exact not_le_of_gt hlt (h2 x hx)⟩
  choose c hc_ge T g hwf hTle hfail using hex
  have hc_tendsto : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left ((n : ℝ) + 1) 1).trans (hc_ge n))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let T_up : ℕ → ℝ := fun n => xiBar * c n + Aopt * (c n) ^ ((1 : ℝ) / 3) + M
  have hT_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt) := by
    have h1 : Tendsto (fun n => M * (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc_tendsto).const_mul M
    have h2 : Tendsto (fun n => Aopt + M * (c n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 Aopt) := by
      simpa only [add_zero] using tendsto_const_nhds.add h1
    refine h2.congr' ((hc_tendsto.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hc0 => ?_)
    dsimp [T_up]
    have hcp : (c n) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
    rw [Real.rpow_neg hc0.le]
    field_simp [hcp]
    ring
  have hT_up_nn : ∀ᶠ n in atTop, 0 ≤ T_up n := by
    have hξ : 0 < xiBar := by unfold xiBar; have := xiStar_pos; positivity
    have ht : Tendsto (fun n => xiBar * c n) atTop atTop := hc_tendsto.const_mul_atTop hξ
    filter_upwards [ht.eventually_ge_atTop (-M), hc_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with n h1 h2
    dsimp [T_up]
    have hA : 0 ≤ Aopt * (c n) ^ ((1 : ℝ) / 3) := mul_nonneg Aopt_pos.le (Real.rpow_nonneg h2 _)
    linarith
  have hg_up : ∀ᶠ n in atTop, ∃ T' : ℝ, 0 ≤ T' ∧ T' ≤ T_up n ∧
      prob.IsWeaklyFeasible (c n / 12) T' (g n) := by
    filter_upwards [hT_up_nn] with n hnn
    refine ⟨max (T n) 0, le_max_right _ _, max_le (hTle n) hnn, ?_⟩
    exact ⟨(hwf n).1, (hwf n).2.1, (hwf n).2.2.1,
      fun t ht => (hwf n).2.2.2 t ((le_max_left _ _).trans ht)⟩
  let R₀ : ℝ := |airyZero 1| + 2
  have hder_unif := (nearThreshold_psiTilde_c1_compact prob hc_tendsto hT_lim hg_up R₀).2
  rw [Metric.tendstoUniformlyOn_iff] at hder_unif
  let ε : ℝ := min 1 gwSlopeKappa
  have hε_pos : 0 < ε := lt_min zero_lt_one gwSlopeKappa_pos
  obtain ⟨n, hn⟩ := (hder_unif ε hε_pos).exists
  have hok :
      (∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
        ‖deriv (psiTilde prob (c n) (g n)) (x : ℂ)‖ ≤ nearThresholdC1) ∧
      (∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob (c n) (g n)) (x : ℂ)).re ≤ -gwSlopeKappa) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hx_mem : (x : ℂ) ∈ closedBall (0 : ℂ) R₀ := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |x| ≤ |airyZero 1| + 1 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
        dsimp [R₀]; linarith
      have hdist := hn (x : ℂ) hx_mem
      rw [dist_eq_norm] at hdist
      have htri : ‖deriv (psiTilde prob (c n) (g n)) (x : ℂ)‖ ≤
          ‖deriv (normProfile airyExtremal) (x : ℂ)‖ +
            ‖deriv (normProfile airyExtremal) (x : ℂ) - deriv (psiTilde prob (c n) (g n)) (x : ℂ)‖ := by
        have hsub : deriv (psiTilde prob (c n) (g n)) (x : ℂ) =
            deriv (normProfile airyExtremal) (x : ℂ) -
              (deriv (normProfile airyExtremal) (x : ℂ) - deriv (psiTilde prob (c n) (g n)) (x : ℂ)) := by ring
        calc ‖deriv (psiTilde prob (c n) (g n)) (x : ℂ)‖
            = ‖deriv (normProfile airyExtremal) (x : ℂ) -
                (deriv (normProfile airyExtremal) (x : ℂ) - deriv (psiTilde prob (c n) (g n)) (x : ℂ))‖ := by
                  rw [← hsub]
          _ ≤ ‖deriv (normProfile airyExtremal) (x : ℂ)‖ +
                ‖deriv (normProfile airyExtremal) (x : ℂ) - deriv (psiTilde prob (c n) (g n)) (x : ℂ)‖ :=
              norm_sub_le _ _
      have hlim := norm_deriv_normProfile_airyExtremal_le hx
      have hε1 : ε ≤ 1 := min_le_left _ _
      linarith
    · have hx_mem : (x : ℂ) ∈ closedBall (0 : ℂ) R₀ := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        have hd_le := quantC1DeltaStar_le
        have h1 : |x| ≤ |airyZero 1| + quantC1DeltaStar := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
        dsimp [R₀]; linarith
      have hdist := hn (x : ℂ) hx_mem
      rw [dist_eq_norm] at hdist
      have hre : |(deriv (normProfile airyExtremal) (x : ℂ)).re -
          (deriv (psiTilde prob (c n) (g n)) (x : ℂ)).re| < gwSlopeKappa := by
        have h1 := Complex.abs_re_le_norm (deriv (normProfile airyExtremal) (x : ℂ) -
          deriv (psiTilde prob (c n) (g n)) (x : ℂ))
        rw [Complex.sub_re] at h1
        exact lt_of_le_of_lt h1 (hdist.trans_le (min_le_right _ _))
      have hlim_le := normProfile_airyExtremal_deriv_le hx
      have h2 : -(airyAi' (airyZero 1) ^ 2) / (4 * LStar) = -2 * gwSlopeKappa := by
        unfold gwSlopeKappa; ring
      rw [h2] at hlim_le
      linarith [(abs_lt.mp hre).1]
  exact hfail n hok

/-- **Uniform `C¹` derivative bound in the `TE.2(6)` / `teb:quant_c1_near` form**:
for any `prob : FixedWeightProblem` and `K₁ ≥ 0`, there exists `c₀ > 0` such that for all `c ≥ c₀`
and every weakly feasible test `(T, g)` with `T ≤ Δ(a₁ - K₁ c^{-1/3})`:
1. `‖deriv (psiTilde prob c g) x‖ ≤ nearThresholdC1` on `[a₁ - 1, a₁ + 1]`;
2. `(deriv (psiTilde prob c g) x).re ≤ -gwSlopeKappa` on `[a₁ - δ_*, a₁ + δ_*]`. -/
theorem nearThreshold_deriv_bound_of_deltaChart (prob : FixedWeightProblem)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ},
      prob.IsWeaklyFeasible (c / 12) T g →
      T ≤ virasoroDeltaChart c (airyZero 1 - K₁ * c ^ (-(1 / 3 : ℝ))) →
      (∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
        ‖deriv (psiTilde prob c g) (x : ℂ)‖ ≤ nearThresholdC1) ∧
      (∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob c g) (x : ℂ)).re ≤ -gwSlopeKappa) := by
  let R₁ : ℝ := |airyZero 1| + 1
  let M : ℝ := cStar * K₁ + chartParams.C_xi * R₁ ^ 2
  obtain ⟨c₁, hc₁_pos, hbd⟩ := nearThreshold_deriv_uniform_bound prob M
  have hev : ∀ᶠ c : ℝ in atTop,
      max c₁ 1 ≤ c ∧
      K₁ * c ^ (-(1 / 3 : ℝ)) ≤ 1 ∧
      R₁ ≤ virasoroAC c ^ 2 := by
    have hK_lim : Tendsto (fun c : ℝ => K₁ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K₁
    have hc23 : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (sq_pos_of_pos virasoroBV_pos))
    filter_upwards [eventually_ge_atTop (max c₁ 1),
      hK_lim.eventually (Iic_mem_nhds zero_lt_one),
      hc23.eventually_ge_atTop R₁] with c h1 h2 h3
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans h1)
    exact ⟨h1, h2, by rwa [virasoroAC_sq c hc0.le]⟩
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hev
  refine ⟨max c₀ 1, by positivity, fun {c T} hc {g} hg hT_le => ?_⟩
  obtain ⟨hc1max, hK_le1, hR₁_le⟩ := hc₀ c ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc1max
  have hc_pos : 0 < c := by linarith
  have hc_c1 : c₁ ≤ c := (le_max_left _ _).trans hc1max
  set u₀ : ℝ := airyZero 1 - K₁ * c ^ (-(1 / 3 : ℝ))
  have hu₀_abs : |u₀| ≤ R₁ := by
    have hK_nn : 0 ≤ K₁ * c ^ (-(1 / 3 : ℝ)) := mul_nonneg hK₁ (Real.rpow_nonneg hc_pos.le _)
    calc |u₀| = |airyZero 1 - K₁ * c ^ (-(1 / 3 : ℝ))| := rfl
      _ ≤ |airyZero 1| + |K₁ * c ^ (-(1 / 3 : ℝ))| := abs_sub _ _
      _ = |airyZero 1| + K₁ * c ^ (-(1 / 3 : ℝ)) := by rw [abs_of_nonneg hK_nn]
      _ ≤ R₁ := by dsimp [R₁]; linarith
  have hΔ_err := virasoro_deltaChart_err hc_pos (hu₀_abs.trans hR₁_le)
  have hΔ_hi := (abs_le.mp hΔ_err).2
  have hA_eq : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
  have hc_cancel : c ^ ((1 : ℝ) / 3) * c ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
  have hlin : -cStar * c ^ ((1 : ℝ) / 3) * u₀ = Aopt * c ^ ((1 : ℝ) / 3) + cStar * K₁ := by
    dsimp [u₀]
    calc -cStar * c ^ ((1 : ℝ) / 3) * (airyZero 1 - K₁ * c ^ (-(1 / 3 : ℝ)))
        = (-cStar * airyZero 1) * c ^ ((1 : ℝ) / 3) +
            cStar * K₁ * (c ^ ((1 : ℝ) / 3) * c ^ (-(1 / 3 : ℝ))) := by ring
      _ = Aopt * c ^ ((1 : ℝ) / 3) + cStar * K₁ := by rw [hA_eq, hc_cancel, mul_one]
  have herr_le : chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u₀ ^ 2 ≤ chartParams.C_xi * R₁ ^ 2 := by
    have hu_sq : u₀ ^ 2 ≤ R₁ ^ 2 := by
      rw [← sq_abs u₀]; exact pow_le_pow_left₀ (abs_nonneg _) hu₀_abs 2
    have hcm_le1 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hCxi_nn := chartParams.hCxi_nn
    calc chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u₀ ^ 2
        ≤ chartParams.C_xi * 1 * R₁ ^ 2 := by gcongr
      _ = chartParams.C_xi * R₁ ^ 2 := by ring
  have hT_ub : T ≤ xiBar * c + Aopt * c ^ ((1 : ℝ) / 3) + M := by
    dsimp [M]; linarith
  exact hbd hc_c1 hg hT_ub

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_psiTilde_c1_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_psiTilde_c1_compact

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_deriv_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_deriv_uniform_bound

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_deriv_bound_of_deltaChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.nearThreshold_deriv_bound_of_deltaChart
