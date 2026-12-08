module

public import FormalResearch.ModularBootstrap.FoldTip.FiniteDiscBound
public import FormalResearch.ModularBootstrap.FoldTip.ZeroRigidity

/-!
# Quantitative Fold-Tip Bounds (`ft:param-remainder`, `ft:C5d`, `ft:C3`)

Combines Lemma FT-R (`ft_riesz` in `FiniteDiscBound.lean`), Lemma 1 (`ft_L1` in `TailsAndSlope.lean`),
Lemma 2 (`ft_L2` in `BlowupCompactness.lean`), qualitative rigidity (`QualitativeRigidity.lean`),
and negative terminal slope (`shellHBData_deriv_tm_neg` in `ZeroRigidity.lean`) to prove the
quantitative conclusions of Theorem FT (`ft:FT`, `CFT/sign_uncertainty/paper/fold_tip_universality.tex`,
with effective large parameter `c̃ = c → ∞`):

* `ft_phys_to_chart_offset`: converts physical site offsets
  `|x - (ξ_* c - (t / β) c^{1/3})| ≤ D_off c = o(c^{1/3})` to chart offsets
  `|(ch.uc c (x / c)).re - t| ≤ d c` with `d(c) = O(c^{-1/3} D_off c + c^{-2/3}) → 0`
  (`fold_tip_universality.tex:298`), uniformly over `t ∈ D.S` and all such `x`.
* `ft_C5d_remainder_chart` and `ft_C5d_remainder`: **Parameter-form `(C5d)` (`ft:param-remainder`)**
  for every `D : ShellHBData`, with `∃ C_rem > 0, ∀ᶠ c in atTop` quantified **before** the site
  choices `xSite : D.S → ℝ` (uniform over all offsets `|r_{j,c}| ≤ D_off c`), stated in both chart
  and physical coordinates.
* `ft_C5d_log`: **Logarithmic `(C5d)`** under `FTH2plus` and `D_off =O[atTop] Real.log`:
  `T ≥ ξ_* c - (D.tm / β) c^{1/3} - C' log c` uniformly over all physical sites within `D_off`.
* `ft_C3_param`, `ft_C3_log`, `ft_C3_threshold`: **Conclusion `(C3)` (`ft:C3`)** at
  `D = ShellHBData.airy` (`D_off = 0`), in both parameter and logarithmic (`FTH2plus`) forms.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Asymptotics
open scoped Real

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty

/-! ### Helper 1: Uniform compactness derivative bounds on violators -/

/-- For every `D : ShellHBData`, given `δ_s ∈ (0, 1/2]` and `s > 0`, `M > 0` strictly bounding the
normalized limit derivative `deriv (D.G / ‖D.G‖₁)` on `Icc D.tm (D.tm + δ_s)` and
`closedBall 0 (M_S + 2)`, eventually in `c` **every** violator `(T, g, Ψh, xSite)` with
`T < ξ_* c - (D.tm / β) c^{1/3}` and chart offsets `≤ d c` (`d → 0`) obeys the uniform bounds:
1. `|T / c - ξ_*| < r0` and `D.tm - 1 ≤ u_T ≤ D.tm + δ_s`;
2. `‖deriv Ψh u‖ ≤ M` for all `t ∈ D.S` and `u ∈ [t - 1, t + 1]`;
3. `(deriv Ψh u).re ≤ -2 s` for all `u ∈ [D.tm, D.tm + δ_s]`. -/
private lemma ft_violator_uniform_deriv (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {C0 κ s M δ_s : ℝ} (hC0 : 0 < C0) (hκ : 0 < κ) (hs : 0 < s) (hδs_pos : 0 < δ_s) (hδs_le : δ_s ≤ 1 / 2)
    (hEnv : ∀ c : ℝ, c0 ≤ c → ∀ g : S.Comp, S.Below c (-D.tm / S.scale.beta + 1) g →
      ch.EnvAt S a0 N0 q ς C0 (C0 * Real.exp (-κ * c)) c g)
    (hlim_slope : ∀ u ∈ Icc D.tm (D.tm + δ_s),
      (deriv (fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) (u : ℂ)).re ≤ -3 * s)
    (hlim_lip : ∀ z ∈ closedBall (0 : ℂ) (D.S.sup' D.S_nonempty (fun t => |t|) + 2),
      ‖deriv (fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) z‖ ≤ M - 1)
    {d : ℝ → ℝ} (hd_lim : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ c in atTop,
      ∀ (T : ℝ) (g : S.Comp) (Ψh : ℂ → ℂ) (xSite : D.S → ℝ),
        S.feasible c T g →
        T < S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) →
        (∀ t : D.S, (t : ℝ) ≠ D.tm →
          0 < xSite t ∧ |xSite t / c - S.scale.slope| < ch.r0 ∧
          |(ch.uc c ((xSite t / c : ℝ) : ℂ)).re - (t : ℝ)| ≤ d c ∧
          0 ≤ S.ev g (xSite t)) →
        AnalyticOnNhd ℂ Ψh (closedBall (0 : ℂ) (discRadius a0 c)) →
        (∀ u : ℝ, |u| ≤ discRadius a0 c →
          (Ψh (u : ℂ)).im = 0 ∧ |ch.PsiT S c g u - (Ψh (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) →
        (∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c), ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖Ψh u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
            (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) →
        |T / c - S.scale.slope| < ch.r0 ∧
        D.tm - 1 ≤ (ch.uc c ((T / c : ℝ) : ℂ)).re ∧
        (ch.uc c ((T / c : ℝ) : ℂ)).re - D.tm ≤ δ_s ∧
        (∀ t ∈ D.S, ∀ u ∈ Icc (t - 1) (t + 1), ‖deriv Ψh (u : ℂ)‖ ≤ M) ∧
        (∀ u ∈ Icc D.tm (D.tm + δ_s), (deriv Ψh (u : ℂ)).re ≤ -2 * s) := by
  classical
  let M_S : ℝ := D.S.sup' D.S_nonempty (fun t => |t|)
  let f_D : ℂ → ℂ := fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)
  let K0 : ℝ := -D.tm / S.scale.beta + 1
  have htm_neg : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  have hK0_pos : 0 < K0 := by
    have h1 : 0 < -D.tm := neg_pos.mpr htm_neg; have h2 := S.scale.beta_pos; dsimp only [K0]; positivity
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hseq : ∀ n : ℕ, ∃ c ≥ (n : ℝ), ∃ (T : ℝ) (g : S.Comp) (Ψh : ℂ → ℂ) (xSite : D.S → ℝ),
      S.feasible c T g ∧
      T < S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) ∧
      (∀ t : D.S, (t : ℝ) ≠ D.tm →
        0 < xSite t ∧ |xSite t / c - S.scale.slope| < ch.r0 ∧
        |(ch.uc c ((xSite t / c : ℝ) : ℂ)).re - (t : ℝ)| ≤ d c ∧
        0 ≤ S.ev g (xSite t)) ∧
      AnalyticOnNhd ℂ Ψh (closedBall (0 : ℂ) (discRadius a0 c)) ∧
      (∀ u : ℝ, |u| ≤ discRadius a0 c →
        (Ψh (u : ℂ)).im = 0 ∧ |ch.PsiT S c g u - (Ψh (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) ∧
      (∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c), ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψh u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
          (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) ∧
      ¬ (|T / c - S.scale.slope| < ch.r0 ∧
         D.tm - 1 ≤ (ch.uc c ((T / c : ℝ) : ℂ)).re ∧
         (ch.uc c ((T / c : ℝ) : ℂ)).re - D.tm ≤ δ_s ∧
         (∀ t ∈ D.S, ∀ u ∈ Icc (t - 1) (t + 1), ‖deriv Ψh (u : ℂ)‖ ≤ M) ∧
         (∀ u ∈ Icc D.tm (D.tm + δ_s), (deriv Ψh (u : ℂ)).re ≤ -2 * s)) := by
    intro n
    obtain ⟨c, hcn, hbad⟩ := (frequently_atTop.mp hnot) n
    rw [not_forall] at hbad; obtain ⟨T, hbad⟩ := hbad
    rw [not_forall] at hbad; obtain ⟨g, hbad⟩ := hbad
    rw [not_forall] at hbad; obtain ⟨Ψh, hbad⟩ := hbad
    rw [not_forall] at hbad; obtain ⟨xSite, hbad⟩ := hbad
    simp only [not_imp] at hbad
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hbad
    exact ⟨c, hcn, T, g, Ψh, xSite, h1, h2, h3, h4, h5, h6, h7⟩
  choose cs hcs_ge Ts gs Ψhs xSites hfeas hT_lt hsite hΨ_hol hΨ_real hΨ_bd hbad using hseq
  have hcs_top : Tendsto cs atTop atTop := tendsto_atTop_mono hcs_ge tendsto_natCast_atTop_atTop
  have hT_below : ∀ᶠ k in atTop, Ts k ≤ S.scale.slope * cs k + K0 * (cs k) ^ (1 / 3 : ℝ) := by
    filter_upwards [hcs_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hc_pos
    have hc13 : 0 < (cs k) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hlt := hT_lt k
    have heq : K0 * (cs k) ^ (1 / 3 : ℝ) = -(D.tm / S.scale.beta) * (cs k) ^ (1 / 3 : ℝ) + (cs k) ^ (1 / 3 : ℝ) := by
      dsimp only [K0]; ring
    linarith only [hlt, heq, hc13]
  obtain ⟨N0_k, hN0_k⟩ := eventually_atTop.mp (hT_below.and (hcs_top.eventually_ge_atTop (max c0 1)))
  let cs' : ℕ → ℝ := fun j => cs (j + N0_k)
  have hcs' : Tendsto cs' atTop atTop := hcs_top.comp (tendsto_add_atTop_nat N0_k)
  obtain ⟨φ₀, u₁, f, hφ₀_mono, hu₁_lim, hφ₀_lim, hf_class, hnonneg, hint_le, _, hneg_half, hEq⟩ :=
    ft_L2 hM hH1 hH2 hK0_pos hC0 hκ hEnv hcs'
      (fun j => hfeas (j + N0_k))
      (fun j => (hN0_k (j + N0_k) (Nat.le_add_left N0_k j)).1)
      (Eventually.of_forall fun j => hΨ_hol (j + N0_k))
      (Eventually.of_forall fun j => hΨ_real (j + N0_k))
      (Eventually.of_forall fun j => hΨ_bd (j + N0_k))
  let φ : ℕ → ℕ := fun j => φ₀ j + N0_k
  have hφ_mono : StrictMono φ := fun _ _ hab => Nat.add_lt_add_right (hφ₀_mono hab) N0_k
  have hcs_φ : Tendsto (fun j => cs (φ j)) atTop atTop := hcs_top.comp hφ_mono.tendsto_atTop
  have hu₁_ge : D.tm ≤ u₁ := by
    refine ge_of_tendsto hu₁_lim ?_
    filter_upwards [hcs_φ.eventually (eventually_gt_atTop (0 : ℝ))] with j hc_pos
    have hc13_pos : 0 < (cs (φ j)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hlt := hT_lt (φ j)
    have hβ := S.scale.beta_pos
    change D.tm ≤ -S.scale.beta * (Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)
    rw [le_div_iff₀ hc13_pos]
    have hmul : S.scale.beta * (Ts (φ j) - S.scale.slope * cs (φ j)) <
        S.scale.beta * (-(D.tm / S.scale.beta) * (cs (φ j)) ^ (1 / 3 : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith only [hlt]) hβ
    have heq : S.scale.beta * (-(D.tm / S.scale.beta) * (cs (φ j)) ^ (1 / 3 : ℝ)) =
        -D.tm * (cs (φ j)) ^ (1 / 3 : ℝ) := by field_simp [hβ.ne']
    linarith only [hmul, heq]
  have hsites_f : ∀ t ∈ D.S, t ≠ D.tm → 0 ≤ (f (t : ℂ)).re := by
    intro t ht hne
    let ts : D.S := ⟨t, ht⟩
    have hu_lim : Tendsto (fun j =>
        (ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re) atTop (𝓝 t) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hd_lim.comp hcs_φ) ε hε] with j hdj
      rw [Real.dist_eq, sub_zero] at hdj
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hsite (φ j) ts hne).2.2.1 (lt_of_le_of_lt (le_abs_self _) hdj)
    have hge_neg : ∀ ε' : ℝ, 0 < ε' → -ε' ≤ (f (t : ℂ)).re := by
      intro ε' hε'
      have hdisc_top : Tendsto (fun j => discRadius a0 (cs (φ j))) atTop atTop := by
        unfold discRadius
        exact ((tendsto_pow_atTop two_ne_zero).comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hH2.a0_pos)).comp hcs_φ
      have hcont_f := (Complex.continuous_re.comp (hf_class.1.continuous.comp Complex.continuous_ofReal)).continuousAt (x := t)
      obtain ⟨δ_f, hδ_f, hδ_f_bd⟩ := Metric.continuousAt_iff.mp hcont_f (ε' / 3) (by positivity)
      have hK_unif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hφ₀_lim)
        (closedBall (t : ℂ) δ_f) (subset_univ _) (isCompact_closedBall _ _)
      have hrem_lim : Tendsto (fun j => C0 * Real.exp (-κ * cs (φ j))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun c : ℝ => -κ * c) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp (h1.comp hcs_φ)).const_mul C0
      have hev_all : ∀ᶠ j in atTop,
          |((ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re) - t| < δ_f ∧
          |((ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re)| ≤ discRadius a0 (cs (φ j)) ∧
          (∀ z ∈ closedBall (t : ℂ) δ_f, dist (f z) (Ψhs (φ j) z) < ε' / 3) ∧
          C0 * Real.exp (-κ * cs (φ j)) < ε' / 3 ∧
          max c0 (max S.cMin 1) ≤ cs (φ j) := by
        filter_upwards [Metric.tendsto_nhds.mp hu_lim δ_f hδ_f,
          hdisc_top.eventually (eventually_ge_atTop (|t| + δ_f)),
          Metric.tendstoUniformlyOn_iff.mp hK_unif (ε' / 3) (by positivity),
          hrem_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε' / 3)),
          hcs_φ.eventually_ge_atTop (max c0 (max S.cMin 1))] with j h1 h2 h3 h4 h6
        have h1' : |((ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re) - t| < δ_f := by
          simpa [Real.dist_eq] using h1
        have h1_abs : |((ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re)| ≤ |t| + δ_f := by
          have := abs_add_le ((ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re - t) t
          simpa [sub_add_cancel] using this.trans (by linarith only [h1'])
        exact ⟨h1', h1_abs.trans h2, h3, h4, h6⟩
      obtain ⟨j, hj1, hj2, hj3, hj4, hj6⟩ := hev_all.exists
      have hj5 := hsite (φ j) ts hne
      set uk := (ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).re
      have hcMin_j : S.cMin ≤ cs (φ j) := ((le_max_left _ _).trans (le_max_right _ _)).trans hj6
      have hc_pos : 0 < cs (φ j) := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hj6)
      have huk_ball : (uk : ℂ) ∈ closedBall (t : ℂ) δ_f := by
        rw [mem_closedBall, dist_eq_norm, show (uk : ℂ) - (t : ℂ) = ((uk - t : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs]; exact hj1.le
      have hf_close : |(f (uk : ℂ)).re - (f (t : ℂ)).re| < ε' / 3 := by
        simpa [Real.dist_eq] using hδ_f_bd (by simpa [Real.dist_eq] using hj1)
      have hΨ_close : |(f (uk : ℂ)).re - (Ψhs (φ j) (uk : ℂ)).re| < ε' / 3 := by
        have h1 := hj3 (uk : ℂ) huk_ball; rw [dist_eq_norm] at h1
        rw [← Complex.sub_re]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
      have huk_eq : ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ) = (uk : ℂ) := by
        have him : (ch.uc (cs (φ j)) ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ)).im = 0 := by
          unfold FTChart.uc; rw [Complex.im_ofReal_mul, ch.real_on_real _ (ch.ofReal_mem_ball hj5.2.1), mul_zero]
        exact Complex.ext rfl him
      have hxic_eq : cs (φ j) * (ch.xic (cs (φ j)) (uk : ℂ)).re = xSites (φ j) ts := by
        have hc23 : (((cs (φ j)) ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne'
        have hinj : InjOn (ch.uc (cs (φ j))) (ball (S.scale.slope : ℂ) ch.r0) := fun a ha b hb hab =>
          ch.injOn ha hb (mul_left_cancel₀ hc23 hab)
        have h1 : ch.xic (cs (φ j)) (uk : ℂ) = ((xSites (φ j) ts / cs (φ j) : ℝ) : ℂ) := by
          rw [← huk_eq]; exact hinj.leftInvOn_invFunOn (ch.ofReal_mem_ball hj5.2.1)
        rw [h1, Complex.ofReal_re]; field_simp [hc_pos.ne']
      have hPsiT_nn : 0 ≤ ch.PsiT S (cs (φ j)) (gs (φ j)) uk := by
        unfold FTChart.PsiT FoldTipSetting.Psi; rw [hxic_eq]
        have hM_pos : 0 < S.M (cs (φ j)) (gs (φ j)) := S.normPos _ hcMin_j _ _ (hfeas (φ j))
        have hrho_pos : 0 < S.rho (cs (φ j)) (xSites (φ j) ts) := S.rho_pos _ hcMin_j _ hj5.1
        have hev_nn : 0 ≤ S.ev (gs (φ j)) (xSites (φ j) ts) := hj5.2.2.2
        positivity
      have hdiff := (hΨ_real (φ j) uk hj2).2
      linarith only [(abs_lt.mp hf_close).1, (abs_lt.mp hf_close).2, (abs_lt.mp hΨ_close).1,
        (abs_lt.mp hΨ_close).2, (abs_le.mp hdiff).1, (abs_le.mp hdiff).2, hPsiT_nn, hj4]
    exact le_of_forall_pos_le_add fun ε' hε' => by linarith only [hge_neg ε' hε']
  have hrig := hb_blowup_rigidity D hf_class hnonneg hint_le hneg_half hsites_f
  have hu₁_eq : u₁ = D.tm := le_antisymm hrig.1 hu₁_ge
  have hT_sub_lim : Tendsto (fun j => (Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ))
      atTop (𝓝 (-D.tm / S.scale.beta)) := by
    have h1 := (hu₁_eq ▸ hu₁_lim).const_mul (-1 / S.scale.beta)
    have hEq' : (-1 / S.scale.beta) * D.tm = -D.tm / S.scale.beta := by ring
    rw [hEq'] at h1
    refine h1.congr fun j => ?_
    dsimp only [Function.comp_apply, cs', φ]
    field_simp [S.scale.beta_pos.ne']
  obtain ⟨hG0, huniq⟩ := hrig.2 hu₁_eq
  obtain ⟨hl1, _, _⟩ := hEq hG0
  obtain ⟨hf_eq, _⟩ := huniq hl1
  have hf_eq_fun : f = f_D := funext hf_eq
  let R_der : ℝ := M_S + 3
  have hdisc_top : Tendsto (fun j => discRadius a0 (cs (φ j))) atTop atTop := by
    unfold discRadius
    exact ((tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hH2.a0_pos)).comp hcs_φ
  have hdiff_ball : ∀ᶠ j in atTop, DifferentiableOn ℂ (Ψhs (φ j)) (ball (0 : ℂ) R_der) := by
    filter_upwards [hdisc_top.eventually (eventually_ge_atTop R_der)] with j hj
    exact (hΨ_hol (φ j)).differentiableOn.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hj))
  have hderiv_lim : TendstoLocallyUniformlyOn (fun j => deriv (Ψhs (φ j))) (deriv f_D) atTop (ball (0 : ℂ) R_der) :=
    (hf_eq_fun ▸ hφ₀_lim.mono (subset_univ _)).deriv hdiff_ball isOpen_ball
  have hK_sub : closedBall (0 : ℂ) (M_S + 2) ⊆ ball (0 : ℂ) R_der :=
    closedBall_subset_ball (by dsimp only [R_der]; linarith only [])
  have hunif_der := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hderiv_lim)
    (closedBall (0 : ℂ) (M_S + 2)) hK_sub (isCompact_closedBall _ _)
  have hT_slope : Tendsto (fun j => Ts (φ j) / cs (φ j)) atTop (𝓝 S.scale.slope) := by
    have h1 := hT_sub_lim.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hcs_φ)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun j => S.scale.slope + ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)) *
        (cs (φ j)) ^ (-(2 / 3 : ℝ))) atTop (𝓝 S.scale.slope) := by
      simpa using (tendsto_const_nhds (x := S.scale.slope)).add h1
    refine h2.congr' ?_
    filter_upwards [hcs_φ.eventually (eventually_gt_atTop (0 : ℝ))] with j hc_pos
    have hc13 : (cs (φ j)) ^ (1 / 3 : ℝ) * (cs (φ j)) ^ (2 / 3 : ℝ) = cs (φ j) := by
      rw [← Real.rpow_add hc_pos]; norm_num
    rw [Real.rpow_neg hc_pos.le, ← div_eq_mul_inv, div_div, hc13]
    field_simp [hc_pos.ne']; ring
  have huT_lim : Tendsto (fun j => (ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re) atTop (𝓝 D.tm) := by
    obtain ⟨C_tip, hC_tip⟩ := ch.tip.bound
    obtain ⟨δ_t, hδ_t, hδ_tip⟩ := Metric.eventually_nhds_iff.mp hC_tip
    have hrem0 : Tendsto (fun j => C_tip * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2 *
        (cs (φ j)) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      have hsq := (hT_sub_lim.pow 2).const_mul C_tip
      simpa [mul_zero] using hsq.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hcs_φ)
    have hmain : Tendsto (fun j => -S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)))
        atTop (𝓝 D.tm) := by
      have h1 := hT_sub_lim.const_mul (-S.scale.beta)
      have hEq' : -S.scale.beta * (-D.tm / S.scale.beta) = D.tm := by field_simp [S.scale.beta_pos.ne']
      rwa [hEq'] at h1
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hmain (ε / 2) (by positivity),
      Metric.tendsto_nhds.mp hT_slope δ_t hδ_t,
      Metric.tendsto_nhds.mp hrem0 (ε / 2) (by positivity),
      hcs_φ.eventually (eventually_gt_atTop (0 : ℝ))] with j h1 h2 h3 hc_pos
    have hξ_near : dist ((Ts (φ j) / cs (φ j) : ℝ) : ℂ) (S.scale.slope : ℂ) < δ_t := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa [Real.dist_eq] using h2
    have htip_j := hδ_tip hξ_near
    simp only [norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htip_j
    have hdiff_c : |(ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re -
        (-S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)))| ≤
        C_tip * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2 * (cs (φ j)) ^ (-(2 / 3 : ℝ)) := by
      have hlin : (cs (φ j)) ^ (2 / 3 : ℝ) * (S.scale.beta * (S.scale.slope - Ts (φ j) / cs (φ j))) =
          -S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)) := by
        have hsub : S.scale.slope - Ts (φ j) / cs (φ j) = -(Ts (φ j) - S.scale.slope * cs (φ j)) / cs (φ j) := by
          field_simp [hc_pos.ne']; ring
        rw [hsub]
        have hc_sp : (cs (φ j)) ^ (1 / 3 : ℝ) * (cs (φ j)) ^ (2 / 3 : ℝ) = cs (φ j) := by
          rw [← Real.rpow_add hc_pos]; norm_num
        have hc13_ne : (cs (φ j)) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
        have hdiv_eq : (cs (φ j)) ^ (2 / 3 : ℝ) / cs (φ j) = 1 / (cs (φ j)) ^ (1 / 3 : ℝ) := by
          rw [div_eq_div_iff hc_pos.ne' hc13_ne, one_mul, mul_comm, hc_sp]
        calc (cs (φ j)) ^ (2 / 3 : ℝ) * (S.scale.beta * (-(Ts (φ j) - S.scale.slope * cs (φ j)) / cs (φ j)))
            = -S.scale.beta * (Ts (φ j) - S.scale.slope * cs (φ j)) * ((cs (φ j)) ^ (2 / 3 : ℝ) / cs (φ j)) := by ring
          _ = -S.scale.beta * (Ts (φ j) - S.scale.slope * cs (φ j)) * (1 / (cs (φ j)) ^ (1 / 3 : ℝ)) := by rw [hdiv_eq]
          _ = -S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)) := by ring
      have hquad : (cs (φ j)) ^ (2 / 3 : ℝ) * (C_tip * |Ts (φ j) / cs (φ j) - S.scale.slope| ^ 2) =
          C_tip * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2 *
            (cs (φ j)) ^ (-(2 / 3 : ℝ)) := by
        rw [sq_abs]
        have hsub : Ts (φ j) / cs (φ j) - S.scale.slope = (Ts (φ j) - S.scale.slope * cs (φ j)) / cs (φ j) := by
          field_simp [hc_pos.ne']
        rw [hsub, div_pow, div_pow, Real.rpow_neg hc_pos.le]
        have hc_sp : (cs (φ j)) ^ (1 / 3 : ℝ) * (cs (φ j)) ^ (2 / 3 : ℝ) = cs (φ j) := by
          rw [← Real.rpow_add hc_pos]; norm_num
        have hc13_ne : (cs (φ j)) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
        have hc23_ne : (cs (φ j)) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
        have hrat : (cs (φ j)) ^ (2 / 3 : ℝ) / (cs (φ j)) ^ 2 =
            1 / (((cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2 * (cs (φ j)) ^ (2 / 3 : ℝ)) := by
          rw [div_eq_div_iff (pow_ne_zero 2 hc_pos.ne') (mul_ne_zero (pow_ne_zero 2 hc13_ne) hc23_ne), one_mul]
          calc (cs (φ j)) ^ (2 / 3 : ℝ) * (((cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2 * (cs (φ j)) ^ (2 / 3 : ℝ))
              = ((cs (φ j)) ^ (1 / 3 : ℝ) * (cs (φ j)) ^ (2 / 3 : ℝ)) ^ 2 := by ring
            _ = (cs (φ j)) ^ 2 := by rw [hc_sp]
        calc (cs (φ j)) ^ (2 / 3 : ℝ) * (C_tip * ((Ts (φ j) - S.scale.slope * cs (φ j)) ^ 2 / (cs (φ j)) ^ 2))
            = C_tip * (Ts (φ j) - S.scale.slope * cs (φ j)) ^ 2 * ((cs (φ j)) ^ (2 / 3 : ℝ) / (cs (φ j)) ^ 2) := by ring
          _ = C_tip * (Ts (φ j) - S.scale.slope * cs (φ j)) ^ 2 *
              (1 / (((cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2 * (cs (φ j)) ^ (2 / 3 : ℝ))) := by rw [hrat]
          _ = C_tip * ((Ts (φ j) - S.scale.slope * cs (φ j)) ^ 2 / ((cs (φ j)) ^ (1 / 3 : ℝ)) ^ 2) *
              ((cs (φ j)) ^ (2 / 3 : ℝ))⁻¹ := by ring
      have hu_re : (ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re =
          (cs (φ j)) ^ (2 / 3 : ℝ) * (ch.uInf ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re := by
        unfold FTChart.uc; rw [Complex.re_ofReal_mul]
      have hre_le : |(ch.uInf ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re -
          S.scale.beta * (S.scale.slope - Ts (φ j) / cs (φ j))| ≤
          C_tip * |Ts (φ j) / cs (φ j) - S.scale.slope| ^ 2 := by
        have h1' := (Complex.abs_re_le_norm _).trans htip_j
        simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h1'
      rw [hu_re, ← hlin, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc_pos _), ← hquad]
      exact mul_le_mul_of_nonneg_left hre_le (Real.rpow_pos_of_pos hc_pos _).le
    rw [Real.dist_eq] at h1 h3 ⊢; rw [sub_zero] at h3
    have htr := abs_add_le
      ((ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re -
        (-S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ))))
      ((-S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ))) - D.tm)
    have h3' := lt_of_le_of_lt (le_abs_self _) h3
    rw [show ((ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re -
        (-S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ)))) +
      ((-S.scale.beta * ((Ts (φ j) - S.scale.slope * cs (φ j)) / (cs (φ j)) ^ (1 / 3 : ℝ))) - D.tm) =
      (ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re - D.tm by ring] at htr
    linarith only [htr, hdiff_c, h1, h3']
  have hev_good : ∀ᶠ j in atTop,
      |Ts (φ j) / cs (φ j) - S.scale.slope| < ch.r0 ∧
      D.tm - 1 ≤ (ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re ∧
      (ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re - D.tm ≤ δ_s ∧
      ∀ z ∈ closedBall (0 : ℂ) (M_S + 2), dist (deriv f_D z) (deriv (Ψhs (φ j)) z) < min 1 s := by
    filter_upwards [Metric.tendsto_nhds.mp hT_slope ch.r0 ch.r0_pos,
      Metric.tendsto_nhds.mp huT_lim (min δ_s 1) (lt_min hδs_pos one_pos),
      Metric.tendstoUniformlyOn_iff.mp hunif_der (min 1 s) (lt_min one_pos hs)] with j h1 h2 h3
    have h2' : |(ch.uc (cs (φ j)) ((Ts (φ j) / cs (φ j) : ℝ) : ℂ)).re - D.tm| < min δ_s 1 := by
      simpa [Real.dist_eq] using h2
    exact ⟨by simpa [Real.dist_eq] using h1,
      by linarith only [(abs_lt.mp h2').1, min_le_right δ_s 1],
      by linarith only [(abs_lt.mp h2').2, min_le_left δ_s 1], h3⟩
  obtain ⟨j, hj1, hj2a, hj2b, hj3⟩ := hev_good.exists
  apply hbad (φ j)
  refine ⟨hj1, hj2a, hj2b, ?_, ?_⟩
  · intro t htS u hu
    have hu_mem : (u : ℂ) ∈ closedBall (0 : ℂ) (M_S + 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have htM : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
      exact abs_le.mpr ⟨by linarith only [hu.1, (abs_le.mp htM).1], by linarith only [hu.2, (abs_le.mp htM).2]⟩
    have h1 := lt_of_lt_of_le (hj3 (u : ℂ) hu_mem) (min_le_left 1 s)
    rw [dist_eq_norm, norm_sub_rev] at h1
    have htr : ‖deriv (Ψhs (φ j)) (u : ℂ)‖ ≤ ‖deriv (Ψhs (φ j)) (u : ℂ) - deriv f_D (u : ℂ)‖ + ‖deriv f_D (u : ℂ)‖ := by
      have := norm_add_le (deriv (Ψhs (φ j)) (u : ℂ) - deriv f_D (u : ℂ)) (deriv f_D (u : ℂ))
      simpa [sub_add_cancel] using this
    linarith only [htr, h1, hlim_lip (u : ℂ) hu_mem]
  · intro u hu
    have hu_mem : (u : ℂ) ∈ closedBall (0 : ℂ) (M_S + 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have htmM : |D.tm| ≤ M_S := Finset.le_sup' (fun s => |s|) D.tm_mem
      exact abs_le.mpr ⟨by linarith only [hu.1, (abs_le.mp htmM).1], by linarith only [hu.2, (abs_le.mp htmM).2, hδs_le]⟩
    have h1 := lt_of_lt_of_le (hj3 (u : ℂ) hu_mem) (min_le_right 1 s)
    rw [dist_eq_norm, norm_sub_rev] at h1
    have hre := (Complex.abs_re_le_norm _).trans h1.le
    rw [Complex.sub_re] at hre
    linarith only [(abs_le.mp hre).2, hlim_slope u hu]

/-! ### Helper 2: Line-integral bound on `[-R + ℓ, R + ℓ]` from `H1` + `ft_L1` -/

private lemma ft_line_integral_bound {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q K C0 κ : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (hK : 0 < K) (hC0 : 0 < C0) (_hκ : 0 < κ)
    (hEnv : ∀ c, c0 ≤ c → ∀ g : S.Comp, S.Below c K g →
      ch.EnvAt S a0 N0 q ς C0 (C0 * Real.exp (-κ * c)) c g)
    {c T R ℓ η_val : ℝ} {g : S.Comp} {Ψh : ℂ → ℂ}
    (hc0 : c0 ≤ c) (hcMin : S.cMin ≤ c) (hς1 : ς c ≤ 1)
    (hfeas : S.feasible c T g) (hbelow : S.Below c K g) (hmass : S.mass c g ≤ η_val)
    (hR_pos : 0 < R) (hℓ_pos : 0 < ℓ) (hRℓ_lt : R + ℓ ≤ discRadius a0 c)
    (hT_le : T ≤ c * (ch.xic c ((-R + ℓ : ℝ) : ℂ)).re)
    (hxi_R_pos : 0 < (ch.xic c ((R + ℓ : ℝ) : ℂ)).re)
    (hΨ_hol : AnalyticOnNhd ℂ Ψh (closedBall (0 : ℂ) (discRadius a0 c)))
    (hΨ_real : ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (Ψh (u : ℂ)).im = 0 ∧ |ch.PsiT S c g u - (Ψh (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) :
    (∫ v in (-R + ℓ)..(R + ℓ), (Ψh (v : ℂ)).re) ≤
      η_val + ftEta C0 1 N0 q (R + ℓ) + 4 * discRadius a0 c * C0 * Real.exp (-κ * c) + δ K c := by
  have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
  have hdisc := hH2.disc c hc0
  have hle_ab : -R + ℓ ≤ R + ℓ := by linarith only [hR_pos]
  have ha_ge : -discRadius a0 c ≤ -R + ℓ := by linarith only [hRℓ_lt, hℓ_pos]
  have hΨ_cont : ContinuousOn (fun v : ℝ => (Ψh (v : ℂ)).re) (Icc (-R + ℓ) (R + ℓ)) :=
    Complex.continuous_re.comp_continuousOn <|
      hΨ_hol.continuousOn.comp Complex.continuous_ofReal.continuousOn fun v hv => by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [hv.1, ha_ge], by linarith only [hv.2, hRℓ_lt]⟩
  have hPsi_int : IntegrableOn (S.Psi c g) (Ioi (0 : ℝ)) := hM c hcMin T g hfeas
  have hIcc_eq : ∫ v in (-R + ℓ)..(R + ℓ), (Ψh (v : ℂ)).re = ∫ v in Icc (-R + ℓ) (R + ℓ), (Ψh (v : ℂ)).re := by
    rw [intervalIntegral.integral_of_le hle_ab, integral_Icc_eq_integral_Ioc]
  set xR : ℝ := c * (ch.xic c ((R + ℓ : ℝ) : ℂ)).re
  set xL : ℝ := c * (ch.xic c ((-R + ℓ : ℝ) : ℂ)).re
  have hxR_pos : 0 < xR := mul_pos hc_pos hxi_R_pos
  have hxR_le_xL : xR ≤ xL := by
    have hanti := (ch.xic_real_properties hc_pos hdisc).2
    have h1' : (ch.xic c ((R + ℓ : ℝ) : ℂ)).re ≤ (ch.xic c ((-R + ℓ : ℝ) : ℂ)).re :=
      hanti.antitoneOn ⟨ha_ge, by linarith only [hle_ab, hRℓ_lt]⟩ ⟨by linarith only [ha_ge, hle_ab], hRℓ_lt⟩ hle_ab
    exact mul_le_mul_of_nonneg_left h1' hc_pos.le
  -- `IntegrableOn (ch.PsiT S c g) (Icc (-R + ℓ) (R + ℓ))` via `integrableOn_image_iff_integrableOn_abs_deriv_smul`
  have hPsiT_int : IntegrableOn (ch.PsiT S c g) (Icc (-R + ℓ) (R + ℓ)) := by
    obtain ⟨hprops, hanti⟩ := ch.xic_real_properties hc_pos hdisc
    let f : ℝ → ℝ := fun u => c * (ch.xic c (u : ℂ)).re
    let f' : ℝ → ℝ := fun u => c * (deriv (ch.xic c) (u : ℂ)).re
    have hsub : Icc (-R + ℓ) (R + ℓ) ⊆ Icc (-discRadius a0 c) (discRadius a0 c) := Icc_subset_Icc ha_ge hRℓ_lt
    have hderiv : ∀ u ∈ Icc (-R + ℓ) (R + ℓ), HasDerivWithinAt f (f' u) (Icc (-R + ℓ) (R + ℓ)) u := fun u hu =>
      ((hprops u (abs_le.mpr (hsub hu))).2.2.1.const_mul c).hasDerivWithinAt
    have hanti_f : StrictAntiOn f (Icc (-R + ℓ) (R + ℓ)) := fun x hx y hy hxy =>
      mul_lt_mul_of_pos_left (hanti (hsub hx) (hsub hy) hxy) hc_pos
    have himg : f '' Icc (-R + ℓ) (R + ℓ) = Icc xR xL := by
      have hcont : ContinuousOn f (Icc (-R + ℓ) (R + ℓ)) := fun u hu => (hderiv u hu).continuousWithinAt
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨if h : u = R + ℓ then h ▸ le_rfl else (hanti_f hu ⟨hle_ab, le_rfl⟩ (lt_of_le_of_ne hu.2 h)).le,
          if h : -R + ℓ = u then h ▸ le_rfl else (hanti_f ⟨le_rfl, hle_ab⟩ hu (lt_of_le_of_ne hu.1 h)).le⟩
      · intro x hx; obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hle_ab hcont hx; exact ⟨u, hu, hfu⟩
    have hInt_img : IntegrableOn (S.Psi c g) (f '' Icc (-R + ℓ) (R + ℓ)) := by
      rw [himg]; exact hPsi_int.mono_set fun x hx => lt_of_lt_of_le hxR_pos hx.1
    have hInt_smul := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Icc hderiv hanti_f.injOn _).mp hInt_img
    refine hInt_smul.congr_fun (fun u hu => ?_) measurableSet_Icc
    have habs : |u| ≤ discRadius a0 c := abs_le.mpr (hsub hu)
    have hneg := (hprops u habs).2.2.2.2.1
    have hnorm := (hprops u habs).2.2.2.2.2
    dsimp only [FTChart.PsiT, f, f', smul_eq_mul]
    rw [abs_mul, abs_of_pos hc_pos, abs_of_neg hneg, ← hnorm, mul_comm]
  have h1 : ∫ v in Icc (-R + ℓ) (R + ℓ), (Ψh (v : ℂ)).re ≤
      (∫ v in Icc (-R + ℓ) (R + ℓ), ch.PsiT S c g v) + 2 * R * (C0 * Real.exp (-κ * c)) := by
    have hdiff_le : ∀ v ∈ Icc (-R + ℓ) (R + ℓ),
        (Ψh (v : ℂ)).re ≤ ch.PsiT S c g v + C0 * Real.exp (-κ * c) := fun v hv => by
      have hv_abs : |v| ≤ discRadius a0 c := abs_le.mpr ⟨by linarith only [hv.1, ha_ge], by linarith only [hv.2, hRℓ_lt]⟩
      linarith only [(abs_le.mp (hΨ_real v hv_abs).2).1]
    have hmono := setIntegral_mono_on hΨ_cont.integrableOn_Icc
      (hPsiT_int.add (integrableOn_const (by simp))) measurableSet_Icc hdiff_le
    simp only [Pi.add_apply] at hmono
    rw [integral_add hPsiT_int (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hle_ab] at hmono
    linarith only [hmono, show (R + ℓ) - (-R + ℓ) = 2 * R by ring]
  have hcov := ch.integral_PsiT_Icc S hc_pos hdisc hle_ab ha_ge hRℓ_lt g
  have hsub1 : Ioc (0 : ℝ) xR ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hsub2 : Ioc xR xL ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hxR_pos hx.1
  have hsub3 : Ioi xL ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le (lt_of_lt_of_le hxR_pos hxR_le_xL) hx.le
  have hunion1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) xL ∪ Ioi xL := (Ioc_union_Ioi_eq_Ioi (lt_of_lt_of_le hxR_pos hxR_le_xL).le).symm
  have hunion2 : Ioc (0 : ℝ) xL = Ioc (0 : ℝ) xR ∪ Ioc xR xL := (Ioc_union_Ioc_eq_Ioc hxR_pos.le hxR_le_xL).symm
  have hmass_split : S.mass c g =
      (∫ x in Ioc (0 : ℝ) xR, S.Psi c g x) + (∫ x in Ioc xR xL, S.Psi c g x) + ∫ x in Ioi xL, S.Psi c g x := by
    unfold FoldTipSetting.mass
    rw [hunion1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hPsi_int.mono_set Ioc_subset_Ioi_self) (hPsi_int.mono_set hsub3),
      hunion2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hPsi_int.mono_set hsub1) (hPsi_int.mono_set hsub2)]
  have htail_nn : 0 ≤ ∫ x in Ioi xL, S.Psi c g x := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    unfold FoldTipSetting.Psi
    have hM_pos : 0 < S.M c g := S.normPos c hcMin T g hfeas
    have hrho_pos : 0 < S.rho c x := S.rho_pos c hcMin x (hsub3 hx)
    have hev_nn : 0 ≤ S.ev g x := S.feasible_nonneg c T g hfeas x (hT_le.trans hx.le)
    positivity
  have hIoo_sub : Ioo (0 : ℝ) xR ⊆ ch.tailRegion c (R + ℓ) := by
    intro x ⟨hx0, hxxR⟩
    refine ⟨hx0, ?_⟩
    by_cases hball : |x / c - S.scale.slope| < ch.r0
    · right
      refine ⟨hball, ?_⟩
      have hx_lt_xi : x / c < (ch.xic c ((R + ℓ : ℝ) : ℂ)).re := (div_lt_iff₀ hc_pos).mpr (by linarith only [hxxR])
      have hreal_xi := (ch.xic_real_properties hc_pos hdisc).1 (R + ℓ) (by rw [abs_of_pos (by linarith only [hR_pos, hℓ_pos])]; exact hRℓ_lt)
      have h1' : ch.uInfR ((ch.xic c ((R + ℓ : ℝ) : ℂ)).re) < ch.uInfR (x / c) :=
        ch.uInfR_strictAnti
          ⟨by linarith only [(abs_lt.mp hball).1], by linarith only [(abs_lt.mp hball).2]⟩
          ⟨by linarith only [(abs_lt.mp hreal_xi.2.1).1], by linarith only [(abs_lt.mp hreal_xi.2.1).2]⟩ hx_lt_xi
      have h2' : (ch.uc c (((ch.xic c ((R + ℓ : ℝ) : ℂ)).re : ℝ) : ℂ)).re < (ch.uc c ((x / c : ℝ) : ℂ)).re := by
        have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
        have heq1 : (ch.uc c ((x / c : ℝ) : ℂ)).re = c ^ (2 / 3 : ℝ) * ch.uInfR (x / c) := by
          unfold FTChart.uc FTChart.uInfR; rw [Complex.re_ofReal_mul]
        have heq2 : (ch.uc c (((ch.xic c ((R + ℓ : ℝ) : ℂ)).re : ℝ) : ℂ)).re =
            c ^ (2 / 3 : ℝ) * ch.uInfR ((ch.xic c ((R + ℓ : ℝ) : ℂ)).re) := by
          unfold FTChart.uc FTChart.uInfR; rw [Complex.re_ofReal_mul]
        rw [heq1, heq2]; exact mul_lt_mul_of_pos_left h1' hc23
      have h3' : ch.uc c (((ch.xic c ((R + ℓ : ℝ) : ℂ)).re : ℝ) : ℂ) = ((R + ℓ : ℝ) : ℂ) := by
        have hceq : ch.xic c ((R + ℓ : ℝ) : ℂ) = (((ch.xic c ((R + ℓ : ℝ) : ℂ)).re : ℝ) : ℂ) :=
          Complex.ext rfl hreal_xi.1
        rw [← hceq]
        exact Function.invFunOn_eq (hdisc (by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hR_pos, hℓ_pos])]
          exact hRℓ_lt))
      rw [h3', Complex.ofReal_re] at h2'; exact h2'
    · left
      by_contra hgt; push Not at hgt
      have hge : S.scale.slope + ch.r0 ≤ x / c := by
        rcases le_or_gt (x / c - S.scale.slope) (-ch.r0) with h | h
        · linarith only [h, hgt]
        · have : ch.r0 ≤ x / c - S.scale.slope := by
            by_contra hlt; push Not at hlt; exact hball (abs_lt.mpr ⟨h, hlt⟩)
          linarith only [this]
      have hreal_xi := (ch.xic_real_properties hc_pos hdisc).1 (R + ℓ)
        (by rw [abs_of_pos (by linarith only [hR_pos, hℓ_pos])]; exact hRℓ_lt)
      have hx_lt_xi : x / c < (ch.xic c ((R + ℓ : ℝ) : ℂ)).re := (div_lt_iff₀ hc_pos).mpr (by linarith only [hxxR])
      linarith only [(abs_lt.mp hreal_xi.2.1).2, hge, hx_lt_xi]
  have hneg_tail : -(∫ x in Ioc (0 : ℝ) xR, S.Psi c g x) ≤
      ftEta C0 1 N0 q (R + ℓ) + 2 * discRadius a0 c * C0 * Real.exp (-κ * c) + δ K c := by
    have h_abs : -(∫ x in Ioc (0 : ℝ) xR, S.Psi c g x) ≤ ∫ x in Ioo (0 : ℝ) xR, |S.Psi c g x| := by
      rw [← integral_Ioc_eq_integral_Ioo]
      exact (neg_le_abs _).trans abs_integral_le_integral_abs
    have h_mono : ∫ x in Ioo (0 : ℝ) xR, |S.Psi c g x| ≤ ∫ x in ch.tailRegion c (R + ℓ), |S.Psi c g x| :=
      setIntegral_mono_set (IntegrableOn.mono_set hPsi_int.abs fun _ hx => hx.1)
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hIoo_sub)
    exact h_abs.trans (h_mono.trans (ft_L1 hH2 hK hC0 zero_le_one hEnv hc0 hcMin hς1 hbelow (by linarith only [hR_pos, hℓ_pos])))
  have h2R_le : 2 * R * (C0 * Real.exp (-κ * c)) ≤ 2 * discRadius a0 c * C0 * Real.exp (-κ * c) := by
    have hnn : 0 ≤ C0 * Real.exp (-κ * c) := by positivity
    nlinarith only [hRℓ_lt, hℓ_pos, hnn]
  have hcov' : ∫ t in Icc (-R + ℓ) (R + ℓ), ch.PsiT S c g t = ∫ x in Ioc xR xL, S.Psi c g x := by
    simpa only [integral_Icc_eq_integral_Ioc] using hcov
  rw [hIcc_eq]
  linarith only [h1, hcov', hmass_split, hmass, htail_nn, hneg_tail, h2R_le]

/-! ### Quantitative `(C5d)` in chart coordinates (uniform over `xSite : D.S → ℝ`) -/

/-- **Quantitative `(C5d)` in chart-offset form** for every `D : ShellHBData`:
under `FoldTipMeasurable`, `FTH1With S η` (`η ≥ 0`, `η → 0`), and `FTH2`, for any chart-offset
bound `d : ℝ → ℝ` (`d ≥ 0`, `d → 0`) there exists `C_rem > 0` (uniform over all site choices)
such that eventually in `c`, for **every** `(T, g, xSite)` with `g` feasible at `T` and
nonnegative at `xSite t` (`t ∈ D.S \ {D.tm}`) obeying `|u_c(xSite t / c) - t| ≤ d c`:
`T ≥ ξ_* c - (D.tm / β) c^{1/3} - C_rem c^{1/3} (d c + ς c + c^{-1/3} log c + η c + δ K0 c)`. -/
theorem ft_C5d_remainder_chart (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {η d : ℝ → ℝ}
    (hη_nn : ∀ᶠ c in atTop, 0 ≤ η c) (hη_lim : Tendsto η atTop (𝓝 0)) (hH1 : FTH1With S η)
    (hd_nn : ∀ᶠ c in atTop, 0 ≤ d c) (hd_lim : Tendsto d atTop (𝓝 0)) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ᶠ c in atTop,
      ∀ (T : ℝ) (g : S.Comp) (xSite : D.S → ℝ),
        S.feasible c T g →
        (∀ t : D.S, (t : ℝ) ≠ D.tm →
          0 < xSite t ∧ |xSite t / c - S.scale.slope| < ch.r0 ∧
          |(ch.uc c ((xSite t / c : ℝ) : ℂ)).re - (t : ℝ)| ≤ d c ∧
          0 ≤ S.ev g (xSite t)) →
        S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) -
          C_rem * c ^ (1 / 3 : ℝ) *
            (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ (-D.tm / S.scale.beta + 1) c) ≤ T := by
  classical
  have hH1_struct : FTH1 S := ⟨⟨η, hη_lim, hH1⟩⟩
  have htm_neg : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  let K0 : ℝ := -D.tm / S.scale.beta + 1
  have hK0_pos : 0 < K0 := by
    have h1 : 0 < -D.tm := neg_pos.mpr htm_neg; have h2 := S.scale.beta_pos; dsimp only [K0]; positivity
  obtain ⟨C0, hC0, κ, hκ, hEnv⟩ := hH2.envelope K0 hK0_pos
  let normG : ℝ := ∫ x : ℝ, ‖D.G (x : ℂ)‖
  have hnormG_pos : 0 < normG := shellHBData_norm_integral_pos D
  let f_D : ℂ → ℂ := fun z => D.G z / (normG : ℂ)
  have hf_D_diff : Differentiable ℂ f_D := D.G_diff.div_const _
  have hder_tm : (deriv f_D (D.tm : ℂ)).re < 0 := by
    have hd : deriv f_D (D.tm : ℂ) = deriv D.G (D.tm : ℂ) / (normG : ℂ) :=
      ((D.G_diff (D.tm : ℂ)).hasDerivAt.div_const (normG : ℂ)).deriv
    rw [hd, Complex.div_ofReal_re]
    exact div_neg_of_neg_of_pos (shellHBData_deriv_tm_neg D) hnormG_pos
  let s : ℝ := -(deriv f_D (D.tm : ℂ)).re / 4
  have hs_pos : 0 < s := by dsimp only [s]; linarith only [hder_tm]
  have hder_cont : Continuous (deriv f_D) :=
    continuousOn_univ.mp (hf_D_diff.differentiableOn.deriv isOpen_univ).continuousOn
  have hcont_re : ContinuousAt (fun u : ℝ => (deriv f_D (u : ℂ)).re) D.tm :=
    (Complex.continuous_re.comp (hder_cont.comp Complex.continuous_ofReal)).continuousAt
  obtain ⟨δ_raw, hδ_raw, hδ_bd⟩ := Metric.continuousAt_iff.mp hcont_re s hs_pos
  let δ_s : ℝ := min (δ_raw / 2) (1 / 2)
  have hδs_pos : 0 < δ_s := lt_min (by positivity) (by norm_num)
  have hδs_le : δ_s ≤ 1 / 2 := min_le_right _ _
  have hlim_slope : ∀ u ∈ Icc D.tm (D.tm + δ_s), (deriv f_D (u : ℂ)).re ≤ -3 * s := by
    intro u hu
    have hdist : dist u D.tm < δ_raw := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith only [hu.1])]
      have := min_le_left (δ_raw / 2) (1 / 2)
      linarith only [hu.2, this, hδ_raw]
    have h1 := hδ_bd hdist; rw [Real.dist_eq] at h1
    have htm_eq : (deriv f_D (D.tm : ℂ)).re = -4 * s := by dsimp only [s]; ring
    linarith only [(abs_lt.mp h1).2, htm_eq]
  let M_S : ℝ := D.S.sup' D.S_nonempty (fun t => |t|)
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_closedBall (0 : ℂ) (M_S + 2)).exists_bound_of_continuousOn hder_cont.continuousOn
  let M : ℝ := max M_raw 0 + 1
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hlim_lip : ∀ z ∈ closedBall (0 : ℂ) (M_S + 2), ‖deriv f_D z‖ ≤ M - 1 := fun z hz => by
    dsimp only [M]; linarith only [hM_raw z hz, le_max_left M_raw 0]
  have hωm_pos : 0 < hbWeight D (D.tm : ℂ) := (hbWeight_eq_real D (D.S_zero D.tm_mem)).2
  have htop_nn : 0 ≤ hbTopWeights D := hbTopWeights_nonneg D
  let θ : ℝ := min (1 / 2) (s * hbWeight D (D.tm : ℂ) / (8 * M * (hbTopWeights D + 1)))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_bal : 2 * M * θ * hbTopWeights D ≤ s * hbWeight D (D.tm : ℂ) / 4 := by
    have h1 : θ ≤ s * hbWeight D (D.tm : ℂ) / (8 * M * (hbTopWeights D + 1)) := min_le_right _ _
    have h2 : 2 * M * θ * hbTopWeights D ≤
        2 * M * (s * hbWeight D (D.tm : ℂ) / (8 * M * (hbTopWeights D + 1))) * hbTopWeights D := by gcongr
    refine h2.trans ?_
    have hden_pos : 0 < hbTopWeights D + 1 := by linarith only [htop_nn]
    have heq : 2 * M * (s * hbWeight D (D.tm : ℂ) / (8 * M * (hbTopWeights D + 1))) * hbTopWeights D =
        (s * hbWeight D (D.tm : ℂ) / 4) * (hbTopWeights D / (hbTopWeights D + 1)) := by
      field_simp [hM_pos.ne', hden_pos.ne']; ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hden_pos).mpr (by linarith only []))
  obtain ⟨W₀, C_R, hW₀4, hC_R_pos, hRiesz⟩ := ft_riesz D hC0 hH2.q_nonneg hM_nn hs_pos hθ_pos hθ_le hθ_bal
  obtain ⟨T_gc, hT_gc, hgc_win⟩ := hb_good_circle_window D
  obtain ⟨a0', C_asym, ha0'_pos, ha0'_le, hC_asym_nn, hsub', hinv'⟩ := ch.exists_shrunk_a0 hH2.a0_pos
  obtain ⟨M_eta, hM_eta_pos, hM_eta⟩ := ftEta_exp_decay hC0.le zero_le_one hH2.N0_nonneg hH2.q_nonneg
  have hunif_viol := ft_violator_uniform_deriv D hM hH1_struct hH2 hC0 hκ hs_pos hδs_pos hδs_le hEnv
    hlim_slope hlim_lip hd_lim
  let C_log : ℝ := 2 / a0' + 1
  let C_x : ℝ := C_R * (C_log + 2)
  let C_chart : ℝ := C_asym * (|D.tm| + 1) ^ 2
  let C_rem : ℝ := C_x / S.scale.beta + C_chart + 1
  refine ⟨C_rem, by have := S.scale.beta_pos; positivity, ?_⟩
  have hlogW_bd : ∀ᶠ c : ℝ in atTop,
      Real.log (a0' * c ^ (1 / 3 : ℝ)) / (a0' * c ^ (1 / 3 : ℝ)) ≤ C_log * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by
    filter_upwards [eventually_ge_atTop (max (Real.exp 2) (Real.exp |Real.log a0'|))] with c hc
    have hc_e2 : Real.exp 2 ≤ c := (le_max_left _ _).trans hc
    have hc_ea : Real.exp |Real.log a0'| ≤ c := (le_max_right _ _).trans hc
    have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos 2) hc_e2
    have hlogc : 2 ≤ Real.log c := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 2) hc_e2
    have hloga : Real.log a0' ≤ Real.log c := by
      calc Real.log a0' ≤ |Real.log a0'| := le_abs_self _
        _ = Real.log (Real.exp |Real.log a0'|) := (Real.log_exp _).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) hc_ea
    have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hlog_eq : Real.log (a0' * c ^ (1 / 3 : ℝ)) = Real.log a0' + (1 / 3 : ℝ) * Real.log c := by
      rw [Real.log_mul ha0'_pos.ne' hc13_pos.ne', Real.log_rpow hc_pos]
    have hnum_le : Real.log (a0' * c ^ (1 / 3 : ℝ)) ≤ 2 * Real.log c := by linarith only [hlog_eq, hloga, hlogc]
    rw [Real.rpow_neg hc_pos.le]
    have h1 : Real.log (a0' * c ^ (1 / 3 : ℝ)) / (a0' * c ^ (1 / 3 : ℝ)) ≤ (2 * Real.log c) / (a0' * c ^ (1 / 3 : ℝ)) :=
      div_le_div_of_nonneg_right hnum_le (mul_pos ha0'_pos hc13_pos).le
    have h2 : (2 * Real.log c) / (a0' * c ^ (1 / 3 : ℝ)) = (2 / a0') * ((c ^ (1 / 3 : ℝ))⁻¹ * Real.log c) := by ring
    have h3 : (2 / a0') ≤ C_log := by dsimp only [C_log]; linarith only []
    have hnn : 0 ≤ (c ^ (1 / 3 : ℝ))⁻¹ * Real.log c := by
      have : 0 ≤ Real.log c := by linarith only [hlogc]
      positivity
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 hnn))
  have hexp_rem : ∀ᶠ c : ℝ in atTop,
      5 * discRadius a0 c * C0 * Real.exp (-κ * c) ≤ c ^ (-(1 / 3 : ℝ)) * Real.log c ∧
      M_eta * Real.exp (-(discRadius a0' c / 4)) ≤ c ^ (-(1 / 3 : ℝ)) * Real.log c := by
    have h1 : Tendsto (fun c : ℝ => (5 * a0 ^ 2 * C0) * c * Real.exp (-κ * c)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun c : ℝ => (κ * c) ^ 1 * Real.exp (-(κ * c))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hκ)
      have heq : (fun c : ℝ => (5 * a0 ^ 2 * C0) * c * Real.exp (-κ * c)) =
          fun c => ((5 * a0 ^ 2 * C0) / κ) * ((κ * c) ^ 1 * Real.exp (-(κ * c))) := by
        ext c; rw [pow_one]; field_simp [hκ.ne']
      rw [heq]; simpa [mul_zero] using hbase.const_mul _
    have h2 : Tendsto (fun c : ℝ => M_eta * c ^ (1 / 3 : ℝ) * Real.exp (-(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ)))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun t : ℝ => t ^ 1 * Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp : Tendsto (fun c : ℝ => (a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ)) ^ 1 *
          Real.exp (-(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ)))) atTop (𝓝 0) :=
        hbase.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (by positivity))
      refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc; positivity) ?_
        (by simpa [mul_zero] using hcomp.const_mul (M_eta / (a0' ^ 2 / 4)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
      have hc13_le : c ^ (1 / 3 : ℝ) ≤ c ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
      have ha04 : 0 < a0' ^ 2 / 4 := by positivity
      have heq : M_eta / (a0' ^ 2 / 4) * (a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ) * Real.exp (-(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ)))) =
          M_eta * c ^ (2 / 3 : ℝ) * Real.exp (-(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ))) := by field_simp [ha04.ne']
      rw [heq]; gcongr
    filter_upwards [eventually_ge_atTop (Real.exp 1), h1.eventually (Iic_mem_nhds one_pos),
      h2.eventually (Iic_mem_nhds one_pos)] with c hc h1c h2c
    have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
    have hlog1 : 1 ≤ Real.log c := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) hc
    have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hdisc_eq : discRadius a0 c = a0 ^ 2 * c ^ (2 / 3 : ℝ) := by
      unfold discRadius; rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]; norm_num
    have hdisc'_eq : discRadius a0' c = a0' ^ 2 * c ^ (2 / 3 : ℝ) := by
      unfold discRadius; rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]; norm_num
    have hmul_c : c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) = c := by rw [← Real.rpow_add hc_pos]; norm_num
    constructor
    · rw [Real.rpow_neg hc_pos.le, ← div_eq_inv_mul, le_div_iff₀ hc13_pos, hdisc_eq]
      have heq : 5 * (a0 ^ 2 * c ^ (2 / 3 : ℝ)) * C0 * Real.exp (-κ * c) * c ^ (1 / 3 : ℝ) =
          5 * a0 ^ 2 * C0 * c * Real.exp (-κ * c) := by
        calc 5 * (a0 ^ 2 * c ^ (2 / 3 : ℝ)) * C0 * Real.exp (-κ * c) * c ^ (1 / 3 : ℝ)
            = 5 * a0 ^ 2 * C0 * (c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) * Real.exp (-κ * c) := by ring
          _ = 5 * a0 ^ 2 * C0 * c * Real.exp (-κ * c) := by rw [hmul_c]
      rw [heq]; linarith only [h1c, hlog1]
    · rw [Real.rpow_neg hc_pos.le, ← div_eq_inv_mul, le_div_iff₀ hc13_pos, hdisc'_eq]
      have heq : -(a0' ^ 2 * c ^ (2 / 3 : ℝ) / 4) = -(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ)) := by ring
      rw [heq]; linarith only [h2c, hlog1, show M_eta * Real.exp (-(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ))) * c ^ (1 / 3 : ℝ) =
        M_eta * c ^ (1 / 3 : ℝ) * Real.exp (-(a0' ^ 2 / 4 * c ^ (2 / 3 : ℝ))) by ring]
  have hW_top : Tendsto (fun c : ℝ => a0' * c ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop ha0'_pos
  have hdisc'_top : Tendsto (fun c => discRadius a0' c) atTop atTop := by
    unfold discRadius
    exact (tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop ha0'_pos)
  have hsmall_rem : Tendsto (fun c : ℝ => C_rem * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c))
      atTop (𝓝 0) := by
    have hlog_0 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * Real.log c) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := (h1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))).const_mul 3
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      dsimp only [Function.comp_apply]
      rw [Real.log_rpow hc, Real.rpow_neg hc.le]; ring
    simpa [add_zero, mul_zero] using ((((hd_lim.add hH2.varsigma_tendsto).add hlog_0).add hη_lim).add
      (hH2.lobe K0 hK0_pos).1).const_mul C_rem
  filter_upwards [eventually_ge_atTop (max c0 (max S.cMin (Real.exp 2))),
    hW_top.eventually (eventually_ge_atTop (max W₀ (max (√(2 * T_gc)) (√(2 * (M_S + 4)))))),
    hdisc'_top.eventually (eventually_ge_atTop (|D.tm| + 2)),
    hH2.varsigma_tendsto.eventually (Iic_mem_nhds zero_lt_one),
    hη_nn, hH1, hd_nn, hd_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hunif_viol, hlogW_bd, hexp_rem,
    hsmall_rem.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with c
      hck hWk hdk' hς1 hη0 hH1_c hd0 hd1 hviol hlogW ⟨hexp1, hexp2⟩ hrem_lt1
  have hc0 : c0 ≤ c := (le_max_left _ _).trans hck
  have hcMin : S.cMin ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hck
  have hc_e2 : Real.exp 2 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hck
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos 2) hc_e2
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
  have hlogc_ge2 : 2 ≤ Real.log c := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 2) hc_e2
  have hCrem_pos : 0 < C_rem := by have := S.scale.beta_pos; dsimp only [C_rem, C_x, C_log, C_chart]; positivity
  intro T g xSite hfeas hsite_g
  -- If `T ≥ ξ_* c - (D.tm / β) c^{1/3}`: either `T > ξ_* c + K0 c^{1/3}` (beats `-C_rem * c^{1/3} * ...` since `|C_rem * ...| < 1`),
  -- or `T ≤ ξ_* c + K0 c^{1/3}` so `S.Below c K0 g` gives `0 ≤ δ K0 c`!
  by_cases hT_ok : S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) ≤ T
  · by_cases hT_K0 : T ≤ S.scale.slope * c + K0 * c ^ (1 / 3 : ℝ)
    · have hδK_nn : 0 ≤ δ K0 c :=
        (integral_nonneg fun _ => abs_nonneg _).trans ((hH2.lobe K0 hK0_pos).2 c hc0 g ⟨T, hT_K0, hfeas⟩)
      have hς0 := hH2.varsigma_nonneg c hc0
      have hlog_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) * Real.log c := by
        have : 0 ≤ Real.log c := by linarith only [hlogc_ge2]
        positivity
      have hnn : 0 ≤ C_rem * c ^ (1 / 3 : ℝ) *
          (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by positivity
      linarith only [hT_ok, hnn]
    · push Not at hT_K0
      have heq : K0 * c ^ (1 / 3 : ℝ) = -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ) := by
        dsimp only [K0]; ring
      have h1 : -(C_rem * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c)) < 1 := by
        linarith only [hrem_lt1.1]
      have h2 := mul_lt_mul_of_pos_right h1 hc13_pos
      linarith only [hT_K0, heq, h2, show C_rem * c ^ (1 / 3 : ℝ) *
        (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) =
        C_rem * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) * c ^ (1 / 3 : ℝ) by ring]
  push Not at hT_ok
  have hbelow : S.Below c K0 g := by
    refine ⟨T, ?_, hfeas⟩
    have heq : K0 * c ^ (1 / 3 : ℝ) = -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ) := by
      dsimp only [K0]; ring
    linarith only [hT_ok, heq, hc13_pos]
  have hδK_nn : 0 ≤ δ K0 c :=
    (integral_nonneg fun _ => abs_nonneg _).trans ((hH2.lobe K0 hK0_pos).2 c hc0 g hbelow)
  obtain ⟨Ψh, hΨ_hol, hΨ_real, hΨ_bd⟩ := hEnv c hc0 g hbelow
  obtain ⟨hT_ball, huT_lb, huT_le, hder_lip, hder_tm_bd⟩ :=
    hviol T g Ψh xSite hfeas hT_ok hsite_g hΨ_hol hΨ_real hΨ_bd
  let uT : ℝ := (ch.uc c ((T / c : ℝ) : ℂ)).re
  have hxic_uT : c * (ch.xic c (uT : ℂ)).re = T := by
    have huT_im : (ch.uc c ((T / c : ℝ) : ℂ)).im = 0 := by
      unfold FTChart.uc; rw [Complex.im_ofReal_mul, ch.real_on_real _ (ch.ofReal_mem_ball hT_ball), mul_zero]
    have huT_eq : ch.uc c ((T / c : ℝ) : ℂ) = (uT : ℂ) := Complex.ext rfl huT_im
    have hc23_ne : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne'
    have hinj : InjOn (ch.uc c) (ball (S.scale.slope : ℂ) ch.r0) := fun a ha b hb hab =>
      ch.injOn ha hb (mul_left_cancel₀ hc23_ne hab)
    have h1 : ch.xic c (uT : ℂ) = ((T / c : ℝ) : ℂ) := by
      rw [← huT_eq]; exact hinj.leftInvOn_invFunOn (ch.ofReal_mem_ball hT_ball)
    rw [h1, Complex.ofReal_re]; field_simp [hc_pos.ne']
  have hdisc_mono : discRadius a0' c ≤ discRadius a0 c := by unfold discRadius; gcongr
  have huT_abs : |uT| ≤ |D.tm| + 1 := abs_le.mpr ⟨by linarith only [huT_lb, neg_abs_le D.tm],
    by linarith only [huT_le, hδs_le, le_abs_self D.tm]⟩
  have hchart_inv : S.scale.slope * c - (uT / S.scale.beta) * c ^ (1 / 3 : ℝ) - C_chart * c ^ (-(1 / 3 : ℝ)) ≤ T := by
    have hbd := (ch.xic_asymp_bound hc_pos hC_asym_nn hsub' hinv' uT (by linarith only [huT_abs, hdk'])).2
    rw [hxic_uT] at hbd
    have hsq : uT ^ 2 ≤ (|D.tm| + 1) ^ 2 := by nlinarith only [abs_le.mp huT_abs, abs_nonneg D.tm]
    have hrem : C_asym * c ^ (-(1 / 3 : ℝ)) * uT ^ 2 ≤ C_chart * c ^ (-(1 / 3 : ℝ)) := by
      dsimp only [C_chart]
      have h1 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC_asym_nn (by positivity : 0 ≤ c ^ (-(1 / 3 : ℝ))))
      linarith only [h1, show C_asym * c ^ (-(1 / 3 : ℝ)) * (|D.tm| + 1) ^ 2 =
        C_asym * (|D.tm| + 1) ^ 2 * c ^ (-(1 / 3 : ℝ)) by ring]
    linarith only [(abs_le.mp hbd).1, hrem]
  have hc_neg_le : c ^ (-(1 / 3 : ℝ)) ≤ c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by
    have h1' : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2), hc_e2]) (by norm_num)
    have hnn : 0 ≤ c ^ (-(1 / 3 : ℝ)) := by positivity
    have hmul : 1 ≤ c ^ (1 / 3 : ℝ) * Real.log c := by nlinarith only [h1', hlogc_ge2]
    have hle := mul_le_mul_of_nonneg_left hmul hnn
    linarith only [hle, show c ^ (-(1 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ) * Real.log c) =
      c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c) by ring]
  have hother_nn : 0 ≤ d c + ς c + η c + δ K0 c := by
    have := hH2.varsigma_nonneg c hc0; linarith only [hd0, this, hη0, hδK_nn]
  have hlog_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) * Real.log c := by
    have : 0 ≤ Real.log c := by linarith only [hlogc_ge2]
    positivity
  by_cases hx_pos : 0 < uT - D.tm
  · let x : ℝ := uT - D.tm
    have hx1 : x ≤ 1 / 2 := huT_le.trans hδs_le
    let W : ℝ := a0' * c ^ (1 / 3 : ℝ)
    have hW_ge : W₀ ≤ W := (le_max_left _ _).trans hWk
    have hW4 : 4 ≤ W := hW₀4.trans hW_ge
    have hW2_eq : W ^ 2 = discRadius a0' c := rfl
    have hW2_le_disc : W ^ 2 ≤ discRadius a0 c := hW2_eq ▸ hdisc_mono
    have hTgc_le : T_gc ≤ W ^ 2 / 2 := by
      have h1 : √(2 * T_gc) ≤ W := ((le_max_left _ _).trans (le_max_right _ _)).trans hWk
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by linarith only [hT_gc])] at h2; linarith only [h2]
    have hMS_le_half : M_S + 4 ≤ W ^ 2 / 2 := by
      have h1 : √(2 * (M_S + 4)) ≤ W := ((le_max_right _ _).trans (le_max_right _ _)).trans hWk
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hMS_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun t => |t|) D.tm_mem)
      rw [Real.sq_sqrt (by positivity)] at h2; linarith only [h2]
    obtain ⟨R, hR_lo, hR_hi, hgc⟩ := hgc_win (W ^ 2 / 2) hTgc_le
    have hR_pos : 0 < R := by nlinarith only [hW4, hR_lo]
    let r : ℝ := C0 * Real.exp (-κ * c)
    have hr0 : 0 ≤ r := by dsimp only [r]; positivity
    have hp_band : ∀ u ∈ Icc (-W ^ 2) (D.tm + x), -r ≤ (Ψh (u : ℂ)).re := by
      intro u hu
      have hu_disc : |u| ≤ discRadius a0 c := abs_le.mpr ⟨by linarith only [hu.1, hW2_le_disc],
        by have htm_lt2 : D.tm < -2 := D.tm_le_airyZero_one.trans_lt (airyZero_one.2.trans (by norm_num))
           have h1 : D.tm + x ≤ 0 := by linarith only [htm_lt2, hx1]
           have h2 : 0 ≤ discRadius a0 c := sq_nonneg _; linarith only [hu.2, h1, h2]⟩
      have hu_le_uT : u ≤ uT := by dsimp only [x] at hu; linarith only [hu.2]
      have hanti := (ch.xic_real_properties hc_pos (hH2.disc c hc0)).2
      have huT_in : uT ∈ Icc (-discRadius a0 c) (discRadius a0 c) :=
        ⟨by linarith only [(abs_le.mp huT_abs).1, hdk', hdisc_mono],
         by linarith only [(abs_le.mp huT_abs).2, hdk', hdisc_mono]⟩
      have hxi_ge : (ch.xic c (uT : ℂ)).re ≤ (ch.xic c (u : ℂ)).re :=
        hanti.antitoneOn (abs_le.mp hu_disc) huT_in hu_le_uT
      have hcx_ge_T : T ≤ c * (ch.xic c (u : ℂ)).re := by
        rw [← hxic_uT]; exact mul_le_mul_of_nonneg_left hxi_ge hc_pos.le
      have hcx_pos : 0 < c * (ch.xic c (u : ℂ)).re := by
        have h1 := (ch.xic_asymp_bound hc_pos hC_asym_nn hsub' hinv' uT (by linarith only [huT_abs, hdk'])).1
        have h2 := mul_le_mul_of_nonneg_left hxi_ge hc_pos.le
        have h3 : 0 < S.scale.slope / 2 * c := mul_pos (half_pos S.scale.slope_pos) hc_pos
        linarith only [h1, h2, h3]
      have hPsiT_nn : 0 ≤ ch.PsiT S c g u := by
        unfold FTChart.PsiT FoldTipSetting.Psi
        have hM_pos : 0 < S.M c g := S.normPos c hcMin T g hfeas
        have hrho_pos : 0 < S.rho c _ := S.rho_pos c hcMin _ hcx_pos
        have hev_nn : 0 ≤ S.ev g _ := S.feasible_nonneg c T g hfeas _ hcx_ge_T
        positivity
      linarith only [(abs_le.mp (hΨ_real u hu_disc).2).2, hPsiT_nn]
    let vSite : ℝ → ℝ := fun t =>
      if h : t ∈ D.S then (ch.uc c ((xSite ⟨t, h⟩ / c : ℝ) : ℂ)).re else t
    have hp_sites : ∀ t ∈ D.S.erase D.tm, |vSite t - t| ≤ d c ∧ -r ≤ (Ψh (vSite t : ℂ)).re ∧
        ∀ u ∈ Icc (t - 1) (t + 1), ‖deriv Ψh (u : ℂ)‖ ≤ M := by
      intro t ht_er
      have htS : t ∈ D.S := Finset.mem_of_mem_erase ht_er
      have hne : t ≠ D.tm := (Finset.mem_erase.mp ht_er).1
      have hs_t := hsite_g ⟨t, htS⟩ hne
      have hv_eq : vSite t = (ch.uc c ((xSite ⟨t, htS⟩ / c : ℝ) : ℂ)).re := by simp [vSite, htS]
      refine ⟨hv_eq ▸ hs_t.2.2.1, ?_, hder_lip t htS⟩
      have hv_disc : |vSite t| ≤ discRadius a0 c := by
        have htM : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
        have hv_diff : |vSite t - t| ≤ 1 / 2 := (hv_eq ▸ hs_t.2.2.1).trans hd1
        have h1 : |vSite t| ≤ M_S + 1 / 2 := by
          have := abs_add_le (vSite t - t) t; simpa [sub_add_cancel] using this.trans (by linarith only [hv_diff, htM])
        have hW2_nn : 0 ≤ W ^ 2 := sq_nonneg _
        linarith only [h1, hMS_le_half, hW2_nn, hW2_le_disc]
      have hPsiT_nn : 0 ≤ ch.PsiT S c g (vSite t) := by
        have hv_im : (ch.uc c ((xSite ⟨t, htS⟩ / c : ℝ) : ℂ)).im = 0 := by
          unfold FTChart.uc; rw [Complex.im_ofReal_mul, ch.real_on_real _ (ch.ofReal_mem_ball hs_t.2.1), mul_zero]
        have hv_ceq : ch.uc c ((xSite ⟨t, htS⟩ / c : ℝ) : ℂ) = (vSite t : ℂ) := Complex.ext hv_eq.symm hv_im
        have hc23_ne : ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne'
        have hinj : InjOn (ch.uc c) (ball (S.scale.slope : ℂ) ch.r0) := fun a ha b hb hab =>
          ch.injOn ha hb (mul_left_cancel₀ hc23_ne hab)
        have hxic_v : c * (ch.xic c (vSite t : ℂ)).re = xSite ⟨t, htS⟩ := by
          have h1 : ch.xic c (vSite t : ℂ) = ((xSite ⟨t, htS⟩ / c : ℝ) : ℂ) := by
            rw [← hv_ceq]; exact hinj.leftInvOn_invFunOn (ch.ofReal_mem_ball hs_t.2.1)
          rw [h1, Complex.ofReal_re]; field_simp [hc_pos.ne']
        unfold FTChart.PsiT FoldTipSetting.Psi; rw [hxic_v]
        have hM_pos : 0 < S.M c g := S.normPos c hcMin T g hfeas
        have hrho_pos : 0 < S.rho c (xSite ⟨t, htS⟩) := S.rho_pos c hcMin _ hs_t.1
        have hev_nn : 0 ≤ S.ev g (xSite ⟨t, htS⟩) := hs_t.2.2.2
        positivity
      linarith only [(abs_le.mp (hΨ_real (vSite t) hv_disc).2).2, hPsiT_nn]
    have hp_term : s * x - r ≤ (Ψh (((D.tm + θ * x : ℝ) : ℂ))).re := by
      have hsub_Icc : Icc (D.tm + θ * x) uT ⊆ Icc D.tm (D.tm + δ_s) := fun u hu =>
        ⟨by linarith only [hu.1, mul_pos hθ_pos hx_pos], by linarith only [hu.2, huT_le]⟩
      have ha_le_b : D.tm + θ * x ≤ uT := by dsimp only [x]; nlinarith only [hθ_le, hx_pos]
      have hder_int : ∀ u ∈ uIcc (D.tm + θ * x) uT,
          HasDerivAt (fun t : ℝ => (Ψh (t : ℂ)).re) (deriv Ψh (u : ℂ)).re u := by
        intro u hu
        rw [uIcc_of_le ha_le_b] at hu
        have hu_mem : (u : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0 c) := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hsub_Icc hu
          have h2 : |u| ≤ |D.tm| + 1 := abs_le.mpr ⟨by linarith only [h1.1, neg_abs_le D.tm], by linarith only [h1.2, le_abs_self D.tm, hδs_le]⟩
          linarith only [h2, hdk', hdisc_mono]
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hΨ_hol (u : ℂ) hu_mem).differentiableAt.hasDerivAt.comp_ofReal
      have hcont_d : ContinuousOn (fun u : ℝ => (deriv Ψh (u : ℂ)).re) (Icc (D.tm + θ * x) uT) := by
        have h1 : AnalyticOnNhd ℂ (deriv Ψh) (closedBall (0 : ℂ) (discRadius a0 c)) := hΨ_hol.deriv
        refine Complex.continuous_re.comp_continuousOn <|
          h1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun u hu => ?_
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        have h2 := hsub_Icc hu
        have h3 : |u| ≤ |D.tm| + 1 := abs_le.mpr ⟨by linarith only [h2.1, neg_abs_le D.tm], by linarith only [h2.2, le_abs_self D.tm, hδs_le]⟩
        linarith only [h3, hdk', hdisc_mono]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_int (hcont_d.intervalIntegrable_of_Icc ha_le_b)
      have hint_le : ∫ u in (D.tm + θ * x)..uT, (deriv Ψh (u : ℂ)).re ≤ ∫ _u in (D.tm + θ * x)..uT, (-2 * s) :=
        intervalIntegral.integral_mono_on ha_le_b (hcont_d.intervalIntegrable_of_Icc ha_le_b) intervalIntegrable_const
          fun u hu => hder_tm_bd u (hsub_Icc hu)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      have huT_lb_p : -r ≤ (Ψh (uT : ℂ)).re := hp_band uT ⟨by
        linarith only [(abs_le.mp huT_abs).1, hdk', hW2_eq], by dsimp only [x]; linarith only []⟩
      have hdiff_eq : uT - (D.tm + θ * x) = (1 - θ) * x := by dsimp only [x]; ring
      rw [hftc, hdiff_eq] at hint_le
      have h1 : s * x ≤ (1 - θ) * (2 * s) * x :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hs_pos, hθ_le]) (show 0 ≤ x from hx_pos.le)
      linarith only [hint_le, huT_lb_p, h1, show (1 - θ) * x * (-2 * s) = -((1 - θ) * (2 * s) * x) by ring]
    -- Line-integral bound `hp_int`
    have hℓ_pos : 0 < θ * x := mul_pos hθ_pos hx_pos
    have hℓ_le : θ * x ≤ 1 / 4 := by nlinarith only [hθ_le, hx1, hθ_pos, hx_pos]
    have hRℓ_le' : R + θ * x ≤ discRadius a0' c := by rw [← hW2_eq]; nlinarith only [hR_hi, hW4, hℓ_le]
    have hRℓ_le : R + θ * x ≤ discRadius a0 c := hRℓ_le'.trans hdisc_mono
    have hT_le_L : T ≤ c * (ch.xic c ((-R + θ * x : ℝ) : ℂ)).re := by
      have hanti := (ch.xic_real_properties hc_pos (hH2.disc c hc0)).2
      have hL_le_uT : -R + θ * x ≤ uT := by
        have htmM : |D.tm| ≤ M_S := Finset.le_sup' (fun t => |t|) D.tm_mem
        have hR_ge : M_S + 2 ≤ R := by linarith only [hMS_le_half, hR_lo]
        linarith only [huT_lb, (abs_le.mp htmM).1, hR_ge, hℓ_le]
      have hxi_ge := hanti.antitoneOn
        ⟨by linarith only [hRℓ_le, hℓ_pos], by linarith only [hR_pos, hRℓ_le]⟩
        ⟨by linarith only [(abs_le.mp huT_abs).1, hdk', hdisc_mono],
         by linarith only [(abs_le.mp huT_abs).2, hdk', hdisc_mono]⟩ hL_le_uT
      rw [← hxic_uT]; exact mul_le_mul_of_nonneg_left hxi_ge hc_pos.le
    have hxi_R_pos : 0 < (ch.xic c ((R + θ * x : ℝ) : ℂ)).re := by
      have hbd := (ch.xic_asymp_bound hc_pos hC_asym_nn hsub' hinv' (R + θ * x)
        (by rw [abs_of_pos (by linarith only [hR_pos, hℓ_pos])]; exact hRℓ_le')).1
      have hpos : 0 < S.scale.slope / 2 * c := mul_pos (half_pos S.scale.slope_pos) hc_pos
      nlinarith only [hbd, hpos, hc_pos]
    let η_eff : ℝ := η c + ftEta C0 1 N0 q (R + θ * x) + 4 * discRadius a0 c * C0 * Real.exp (-κ * c) + δ K0 c
    have hη_eff_nn : 0 ≤ η_eff := by
      have h1 : 0 ≤ ftEta C0 1 N0 q (R + θ * x) := by
        unfold ftEta
        exact mul_nonneg hC0.le (setIntegral_nonneg measurableSet_Ioi fun v hv =>
          ftEtaIntegrand_nonneg (lt_trans (by linarith only [hR_pos, hℓ_pos]) hv))
      have h2 : 0 ≤ 4 * discRadius a0 c * C0 * Real.exp (-κ * c) := by unfold discRadius; positivity
      dsimp only [η_eff]; linarith only [hη0, h1, h2, hδK_nn]
    have hp_int : (∫ v in (-R + θ * x)..(R + θ * x), (Ψh (v : ℂ)).re) ≤ η_eff :=
      ft_line_integral_bound hM hH2 hK0_pos hC0 hκ hEnv hc0 hcMin hς1 hfeas hbelow (hH1_c T g hfeas)
        hR_pos hℓ_pos hRℓ_le hT_le_L hxi_R_pos hΨ_hol hΨ_real
    have hriesz_x := hRiesz W R (ς c) x (d c) r η_eff Ψh vSite hW_ge hR_lo hR_hi hgc
      (hH2.varsigma_nonneg c hc0) hς1 hx_pos hx1 hd0 hd1 hr0 hη_eff_nn
      (hΨ_hol.mono (closedBall_subset_closedBall hW2_le_disc))
      (fun u hu => (hΨ_real u (hu.trans hW2_le_disc)).1)
      (fun z hz => hΨ_bd z (closedBall_subset_closedBall hW2_le_disc hz))
      hp_band hp_sites hp_term hp_int
    have hftEta_le : ftEta C0 1 N0 q (R + θ * x) ≤ c ^ (-(1 / 3 : ℝ)) * Real.log c := by
      have hR_ge1 : 1 ≤ R + θ * x := by nlinarith only [hW4, hR_lo, hℓ_pos]
      have h1 := hM_eta (R + θ * x) hR_ge1
      have hpow_ge : R + θ * x ≤ (R + θ * x) ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (R + θ * x)]
        exact Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)
      have h2 : Real.exp (-(1 / 2 : ℝ) * (R + θ * x) ^ (3 / 2 : ℝ)) ≤ Real.exp (-(discRadius a0' c / 4)) :=
        Real.exp_le_exp.mpr (by rw [← hW2_eq]; linarith only [hpow_ge, hR_lo, hℓ_pos])
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 hM_eta_pos)).trans hexp2
    have hsum_riesz : d c + ς c + Real.log W / W + η_eff + W ^ 2 * r ≤
        (C_log + 2) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by
      have h1 : η_eff + W ^ 2 * r ≤ η c + δ K0 c + 2 * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by
        dsimp only [η_eff, r]
        have hWr : W ^ 2 * (C0 * Real.exp (-κ * c)) ≤ discRadius a0 c * C0 * Real.exp (-κ * c) := by
          have hnn : 0 ≤ C0 * Real.exp (-κ * c) := by positivity
          nlinarith only [hW2_le_disc, hnn]
        linarith only [hftEta_le, hexp1, hWr]
      have hClog_nn : 0 ≤ C_log := by dsimp only [C_log]; positivity
      have hClog_ge1 : 1 ≤ C_log := by dsimp only [C_log]; linarith only [div_pos (by norm_num : (0 : ℝ) < 2) ha0'_pos]
      have h2 : d c + ς c + Real.log W / W + η_eff + W ^ 2 * r ≤
          d c + ς c + (C_log + 2) * (c ^ (-(1 / 3 : ℝ)) * Real.log c) + η c + δ K0 c := by
        linarith only [hlogW, h1]
      nlinarith only [h2, hother_nn, hClog_ge1]
    have hx_bound : x ≤ C_x * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by
      dsimp only [C_x]
      calc x ≤ C_R * (d c + ς c + Real.log W / W + η_eff + W ^ 2 * r) := hriesz_x
        _ ≤ C_R * ((C_log + 2) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c)) :=
            mul_le_mul_of_nonneg_left hsum_riesz hC_R_pos.le
        _ = C_R * (C_log + 2) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by ring
    have huT_split : -(uT / S.scale.beta) * c ^ (1 / 3 : ℝ) =
        -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) - (x / S.scale.beta) * c ^ (1 / 3 : ℝ) := by
      dsimp only [x]; ring
    have hx_term : (x / S.scale.beta) * c ^ (1 / 3 : ℝ) ≤
        (C_x / S.scale.beta) * c ^ (1 / 3 : ℝ) *
          (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx_bound S.scale.beta_pos.le) hc13_pos.le
      linarith only [h1, show C_x * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) / S.scale.beta * c ^ (1 / 3 : ℝ) =
        C_x / S.scale.beta * c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) by ring]
    have hchart_term : C_chart * c ^ (-(1 / 3 : ℝ)) ≤
        C_chart * c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by
      have hCchart_nn : 0 ≤ C_chart := by dsimp only [C_chart]; positivity
      calc C_chart * c ^ (-(1 / 3 : ℝ))
          ≤ C_chart * (c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c)) :=
            mul_le_mul_of_nonneg_left hc_neg_le hCchart_nn
        _ = C_chart * c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by ring
        _ ≤ C_chart * c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) :=
            mul_le_mul_of_nonneg_left (by linarith only [hother_nn]) (by positivity)
    have hall_nn : 0 ≤ c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) := by
      have : 0 ≤ d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c := by linarith only [hother_nn, hlog_nn]
      positivity
    dsimp only [C_rem]
    linarith only [hchart_inv, huT_split, hx_term, hchart_term, hall_nn]
  · push Not at hx_pos
    have h_uT_ge : -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) ≤ -(uT / S.scale.beta) * c ^ (1 / 3 : ℝ) := by
      have hdiv : uT / S.scale.beta ≤ D.tm / S.scale.beta :=
        div_le_div_of_nonneg_right (by linarith only [hx_pos]) S.scale.beta_pos.le
      nlinarith only [hdiv, hc13_pos]
    have hC_chart_le : C_chart ≤ C_rem := by
      have : 0 ≤ C_x / S.scale.beta := by have := S.scale.beta_pos; dsimp only [C_x, C_log]; positivity
      dsimp only [C_rem]; linarith only [this]
    have hCchart_nn : 0 ≤ C_chart := by dsimp only [C_chart]; positivity
    have hrem_le : C_chart * c ^ (-(1 / 3 : ℝ)) ≤
        C_rem * c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) :=
      calc C_chart * c ^ (-(1 / 3 : ℝ))
          ≤ C_chart * (c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c)) :=
            mul_le_mul_of_nonneg_left hc_neg_le hCchart_nn
        _ ≤ C_rem * (c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c)) :=
            mul_le_mul_of_nonneg_right hC_chart_le (by positivity)
        _ = C_rem * c ^ (1 / 3 : ℝ) * (c ^ (-(1 / 3 : ℝ)) * Real.log c) := by ring
        _ ≤ C_rem * c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) :=
            mul_le_mul_of_nonneg_left (by linarith only [hother_nn]) (by positivity)
    linarith only [hchart_inv, h_uT_ge, hrem_le]

/-! ### Physical-offset conversion and physical-offset `(C5d)` / `(C3)` (`ft:param-remainder`) -/

/-- **Physical-to-chart site-offset conversion** (`fold_tip_universality.tex`, line 298):
for every `D : ShellHBData`, chart `ch : FTChart sc`, and non-negative physical offset bound
`D_off = o(c^{1/3})`, there exists a chart offset bound `d : ℝ → ℝ` with `0 ≤ d c` eventually,
`d(c) = O(c^{-1/3} D_off(c) + c^{-2/3})`, and `d(c) → 0`, such that eventually in `c`, every
`t ∈ D.S` and every physical site `x : ℝ` with
`|x - (ξ_* c - (t / β) c^{1/3})| ≤ D_off c` satisfies `0 < x`, `|x / c - ξ_*| < ch.r0`, and
`|(ch.uc c (x / c)).re - t| ≤ d c`. -/
theorem ft_phys_to_chart_offset (D : ShellHBData) {sc : FoldTipScale} (ch : FTChart sc)
    {D_off : ℝ → ℝ} (hD_nn : ∀ᶠ c in atTop, 0 ≤ D_off c)
    (hD_o : D_off =o[atTop] fun c : ℝ => c ^ (1 / 3 : ℝ)) :
    ∃ d : ℝ → ℝ,
      (∀ᶠ c in atTop, 0 ≤ d c) ∧
      (d =O[atTop] fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * D_off c + c ^ (-(2 / 3 : ℝ))) ∧
      Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ c in atTop, ∀ t ∈ D.S, ∀ x : ℝ,
        |x - (sc.slope * c - (t / sc.beta) * c ^ (1 / 3 : ℝ))| ≤ D_off c →
        0 < x ∧ |x / c - sc.slope| < ch.r0 ∧
          |(ch.uc c ((x / c : ℝ) : ℂ)).re - t| ≤ d c := by
  obtain ⟨C_tip_raw, hC_tip_raw⟩ := ch.tip.bound
  obtain ⟨δ_tip, hδ_tip, htip_bd⟩ := Metric.eventually_nhds_iff.mp hC_tip_raw
  let C_tip : ℝ := max C_tip_raw 0
  have hC_tip_nn : 0 ≤ C_tip := le_max_right _ _
  let M_S : ℝ := D.S.sup' D.S_nonempty (fun t => |t|)
  have hMS_nn : 0 ≤ M_S := le_trans (abs_nonneg D.tm) (Finset.le_sup' (fun t => |t|) D.tm_mem)
  let B : ℝ := M_S / sc.beta + 1
  have hB_pos : 0 < B := by have := sc.beta_pos; dsimp only [B]; positivity
  let C_d : ℝ := max sc.beta (C_tip * B ^ 2)
  have hCd_pos : 0 < C_d := lt_max_of_lt_left sc.beta_pos
  let d : ℝ → ℝ := fun c => C_d * (c ^ (-(1 / 3 : ℝ)) * D_off c + c ^ (-(2 / 3 : ℝ)))
  have hd_nn : ∀ᶠ c in atTop, 0 ≤ d c := by
    filter_upwards [hD_nn, eventually_ge_atTop (1 : ℝ)] with c hD0 hc1
    have hc_pos : 0 < c := by linarith only [hc1]
    dsimp only [d]; positivity
  have hd_O : d =O[atTop] fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * D_off c + c ^ (-(2 / 3 : ℝ)) :=
    (isBigO_refl _ _).const_mul_left C_d
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * D_off c) atTop (𝓝 0) := by
      refine hD_o.tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [Real.rpow_neg hc.le, div_eq_inv_mul]
    have h2 : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    simpa [d, add_zero, mul_zero] using (h1.add h2).const_mul C_d
  refine ⟨d, hd_nn, hd_O, hd_lim, ?_⟩
  let r_max : ℝ := min ch.r0 (min δ_tip (sc.slope / 2))
  have hrmax_pos : 0 < r_max := lt_min ch.r0_pos (lt_min hδ_tip (half_pos sc.slope_pos))
  have hB_zero : Tendsto (fun c : ℝ => B * c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul B
  filter_upwards [eventually_ge_atTop (1 : ℝ), hD_nn, hD_o.bound zero_lt_one,
    hB_zero.eventually (Iio_mem_nhds hrmax_pos)] with c hc1 hD0 hD_le1 hB_lt t htS x hx
  have hc_pos : 0 < c := by linarith only [hc1]
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
  have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD0, abs_of_pos hc13_pos] at hD_le1
  set r : ℝ := x - (sc.slope * c - (t / sc.beta) * c ^ (1 / 3 : ℝ))
  have hr_le : |r| ≤ D_off c := hx
  have hr_c13 : |r| ≤ c ^ (1 / 3 : ℝ) := hr_le.trans hD_le1
  have ht_abs : |t| ≤ M_S := Finset.le_sup' (fun s => |s|) htS
  have hc_div13 : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
    rw [div_eq_iff hc_pos.ne']
    calc c ^ (1 / 3 : ℝ) = c ^ (-(2 / 3 : ℝ) + 1) := by norm_num
      _ = c ^ (-(2 / 3 : ℝ)) * c ^ (1 : ℝ) := Real.rpow_add hc_pos _ _
      _ = c ^ (-(2 / 3 : ℝ)) * c := by rw [Real.rpow_one]
  have hc_div23 : c ^ (2 / 3 : ℝ) / c = c ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_iff hc_pos.ne']
    calc c ^ (2 / 3 : ℝ) = c ^ (-(1 / 3 : ℝ) + 1) := by norm_num
      _ = c ^ (-(1 / 3 : ℝ)) * c ^ (1 : ℝ) := Real.rpow_add hc_pos _ _
      _ = c ^ (-(1 / 3 : ℝ)) * c := by rw [Real.rpow_one]
  have hdiff_xi : x / c - sc.slope = (-(t / sc.beta) * c ^ (1 / 3 : ℝ) + r) / c := by
    have hx_eq : x = sc.slope * c - (t / sc.beta) * c ^ (1 / 3 : ℝ) + r := by dsimp only [r]; ring
    rw [hx_eq]; field_simp [hc_pos.ne']; ring
  have hxi_bd : |x / c - sc.slope| ≤ B * c ^ (-(2 / 3 : ℝ)) := by
    rw [hdiff_xi, abs_div, abs_of_pos hc_pos]
    have htr := abs_add_le (-(t / sc.beta) * c ^ (1 / 3 : ℝ)) r
    rw [abs_mul, abs_neg, abs_div, abs_of_pos sc.beta_pos, abs_of_pos hc13_pos] at htr
    have h1 : |t| / sc.beta * c ^ (1 / 3 : ℝ) + |r| ≤ B * c ^ (1 / 3 : ℝ) := by
      have ht_div : |t| / sc.beta ≤ M_S / sc.beta := div_le_div_of_nonneg_right ht_abs sc.beta_pos.le
      have ht_mul := mul_le_mul_of_nonneg_right ht_div hc13_pos.le
      dsimp only [B]; linarith only [ht_mul, hr_c13]
    calc |-(t / sc.beta) * c ^ (1 / 3 : ℝ) + r| / c
        ≤ (B * c ^ (1 / 3 : ℝ)) / c := div_le_div_of_nonneg_right (htr.trans h1) hc_pos.le
      _ = B * (c ^ (1 / 3 : ℝ) / c) := by ring
      _ = B * c ^ (-(2 / 3 : ℝ)) := by rw [hc_div13]
  have hxi_lt_rmax : |x / c - sc.slope| < r_max := lt_of_le_of_lt hxi_bd hB_lt
  have hxi_r0 : |x / c - sc.slope| < ch.r0 := lt_of_lt_of_le hxi_lt_rmax (min_le_left _ _)
  have hxi_δ : |x / c - sc.slope| < δ_tip :=
    lt_of_lt_of_le hxi_lt_rmax ((min_le_right _ _).trans (min_le_left _ _))
  have hx_pos : 0 < x := by
    have h1 : |x / c - sc.slope| < sc.slope / 2 :=
      lt_of_lt_of_le hxi_lt_rmax ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : sc.slope / 2 < x / c := by linarith only [(abs_lt.mp h1).1]
    have h3 : 0 < sc.slope / 2 := half_pos sc.slope_pos
    exact (div_pos_iff_of_pos_right hc_pos).mp (lt_trans h3 h2)
  refine ⟨hx_pos, hxi_r0, ?_⟩
  have hdist_δ : dist ((x / c : ℝ) : ℂ) (sc.slope : ℂ) < δ_tip := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hxi_δ
  have htip_x := htip_bd hdist_δ
  simp only [norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htip_x
  have huInf_re : |(ch.uInf ((x / c : ℝ) : ℂ)).re - sc.beta * (sc.slope - x / c)| ≤
      C_tip * |x / c - sc.slope| ^ 2 := by
    have h1 := (Complex.abs_re_le_norm _).trans htip_x
    have h2 : C_tip_raw * |x / c - sc.slope| ^ 2 ≤ C_tip * |x / c - sc.slope| ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h3 := h1.trans h2
    simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h3
  have hlin_eq : c ^ (2 / 3 : ℝ) * (sc.beta * (sc.slope - x / c)) =
      t - sc.beta * (c ^ (-(1 / 3 : ℝ)) * r) := by
    have hsub : sc.slope - x / c = ((t / sc.beta) * c ^ (1 / 3 : ℝ) - r) / c := by
      linarith only [hdiff_xi, show ((t / sc.beta) * c ^ (1 / 3 : ℝ) - r) / c =
        -((-(t / sc.beta) * c ^ (1 / 3 : ℝ) + r) / c) by ring]
    rw [hsub]
    have hβ_ne : sc.beta ≠ 0 := sc.beta_pos.ne'
    have h1 : sc.beta * (((t / sc.beta) * c ^ (1 / 3 : ℝ) - r) / c) =
        (t * c ^ (1 / 3 : ℝ) - sc.beta * r) / c := by field_simp [hβ_ne, hc_pos.ne']
    rw [h1]
    have hc_prod : c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = c := by rw [← Real.rpow_add hc_pos]; norm_num
    calc c ^ (2 / 3 : ℝ) * ((t * c ^ (1 / 3 : ℝ) - sc.beta * r) / c)
        = (t * (c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) - sc.beta * c ^ (2 / 3 : ℝ) * r) / c := by ring
      _ = (t * c - sc.beta * c ^ (2 / 3 : ℝ) * r) / c := by rw [hc_prod]
      _ = t * (c / c) - sc.beta * ((c ^ (2 / 3 : ℝ) / c) * r) := by ring
      _ = t - sc.beta * (c ^ (-(1 / 3 : ℝ)) * r) := by rw [div_self hc_pos.ne', hc_div23, mul_one]
  have hquad_le : c ^ (2 / 3 : ℝ) * (C_tip * |x / c - sc.slope| ^ 2) ≤
      C_tip * B ^ 2 * c ^ (-(2 / 3 : ℝ)) := by
    have hsq : |x / c - sc.slope| ^ 2 ≤ (B * c ^ (-(2 / 3 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hxi_bd 2
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hC_tip_nn) hc23_pos.le
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (c ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hc_pos.le]
    have hpow : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ) * (2 : ℕ)) = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc_pos]; norm_num
    calc c ^ (2 / 3 : ℝ) * (C_tip * (B ^ 2 * c ^ (-(2 / 3 : ℝ) * (2 : ℕ))))
        = C_tip * B ^ 2 * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ) * (2 : ℕ))) := by ring
      _ = C_tip * B ^ 2 * c ^ (-(2 / 3 : ℝ)) := by rw [hpow]
  have huc_re : (ch.uc c ((x / c : ℝ) : ℂ)).re = c ^ (2 / 3 : ℝ) * (ch.uInf ((x / c : ℝ) : ℂ)).re := by
    unfold FTChart.uc; rw [Complex.re_ofReal_mul]
  have hpart1 : |(ch.uc c ((x / c : ℝ) : ℂ)).re - (t - sc.beta * (c ^ (-(1 / 3 : ℝ)) * r))| ≤
      C_d * c ^ (-(2 / 3 : ℝ)) := by
    rw [huc_re, ← hlin_eq, ← mul_sub, abs_mul, abs_of_pos hc23_pos]
    exact (mul_le_mul_of_nonneg_left huInf_re hc23_pos.le).trans
      (hquad_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hpart2 : |sc.beta * (c ^ (-(1 / 3 : ℝ)) * r)| ≤ C_d * (c ^ (-(1 / 3 : ℝ)) * D_off c) := by
    rw [abs_mul, abs_mul, abs_of_pos sc.beta_pos, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _)]
    calc sc.beta * (c ^ (-(1 / 3 : ℝ)) * |r|)
        ≤ sc.beta * (c ^ (-(1 / 3 : ℝ)) * D_off c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le (by positivity)) sc.beta_pos.le
      _ ≤ C_d * (c ^ (-(1 / 3 : ℝ)) * D_off c) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have htr := abs_add_le
    ((ch.uc c ((x / c : ℝ) : ℂ)).re - (t - sc.beta * (c ^ (-(1 / 3 : ℝ)) * r)))
    (-(sc.beta * (c ^ (-(1 / 3 : ℝ)) * r)))
  rw [abs_neg, show ((ch.uc c ((x / c : ℝ) : ℂ)).re - (t - sc.beta * (c ^ (-(1 / 3 : ℝ)) * r))) +
      -(sc.beta * (c ^ (-(1 / 3 : ℝ)) * r)) =
      (ch.uc c ((x / c : ℝ) : ℂ)).re - t by ring] at htr
  dsimp only [d]; linarith only [htr, hpart1, hpart2]

/-- Physical sites `xSite t c = ξ_* c - (t / β) c^{1/3} + o(c^{1/3})` automatically lie in
`(0, ∞)` and inside `ball ξ_* ch.r0` with chart coordinate converging to `t`. -/
lemma ft_phys_sites_tendsto (D : ShellHBData) {sc : FoldTipScale} (ch : FTChart sc)
    (xSite : D.S → ℝ → ℝ)
    (hx_o : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      (fun c => xSite t c - (sc.slope * c - ((t : ℝ) / sc.beta) * c ^ (1 / 3 : ℝ))) =o[atTop]
        fun c : ℝ => c ^ (1 / 3 : ℝ)) :
    (∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop,
      0 < xSite t c ∧ |xSite t c / c - sc.slope| < ch.r0) ∧
    (∀ t : D.S, (t : ℝ) ≠ D.tm →
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ))) := by
  have hper : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      (∀ᶠ c in atTop, 0 < xSite t c ∧ |xSite t c / c - sc.slope| < ch.r0) ∧
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ)) := by
    intro t ht
    let D_t : ℝ → ℝ := fun c => |xSite t c - (sc.slope * c - ((t : ℝ) / sc.beta) * c ^ (1 / 3 : ℝ))|
    have hDt_o : D_t =o[atTop] fun c : ℝ => c ^ (1 / 3 : ℝ) := by
      simpa only [D_t, Real.norm_eq_abs] using (hx_o t ht).norm_left
    obtain ⟨d, _, _, hd_lim, hev⟩ :=
      ft_phys_to_chart_offset D ch (Eventually.of_forall fun _ => abs_nonneg _) hDt_o
    have h1 : ∀ᶠ c in atTop, 0 < xSite t c ∧ |xSite t c / c - sc.slope| < ch.r0 ∧
        |(ch.uc c ((xSite t c / c : ℝ) : ℂ)).re - (t : ℝ)| ≤ d c :=
      hev.mono fun c hc => hc (t : ℝ) t.2 (xSite t c) le_rfl
    refine ⟨h1.mono fun _ h => ⟨h.1, h.2.1⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [h1, Metric.tendsto_nhds.mp hd_lim ε hε] with c hc hdc
    rw [Real.dist_eq, sub_zero] at hdc
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hc.2.2 (lt_of_le_of_lt (le_abs_self _) hdc)
  exact ⟨fun t ht => (hper t ht).1, fun t ht => (hper t ht).2⟩

/-- **Quantitative `(C5d)` in parameter form (`ft:param-remainder`, `fold_tip_universality.tex:123-129`)**
for every `D : ShellHBData`: under `FoldTipMeasurable`, `FTH1With S η` (`η ≥ 0`, `η → 0`), `FTH2`,
and any physical offset bound `D_off = o(c^{1/3})` (`D_off ≥ 0`), there exists `C_rem > 0`
(independent of `g` and of the site choices `xSite` beyond `D_off`) such that eventually in `c`,
every feasible `(T, g)` nonnegative at physical sites
`|xSite t - (ξ_* c - (t / β) c^{1/3})| ≤ D_off c` (`t ∈ D.S \ {D.tm}`) obeys:
`T ≥ ξ_* c - (D.tm / β) c^{1/3} - C_rem (D_off c + log c + c^{1/3} (ς c + η c + δ K0 c) + c^{-1/3})`. -/
theorem ft_C5d_remainder (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {η D_off : ℝ → ℝ}
    (hη_nn : ∀ᶠ c in atTop, 0 ≤ η c) (hη_lim : Tendsto η atTop (𝓝 0)) (hH1 : FTH1With S η)
    (hD_nn : ∀ᶠ c in atTop, 0 ≤ D_off c)
    (hD_o : D_off =o[atTop] fun c : ℝ => c ^ (1 / 3 : ℝ)) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ᶠ c in atTop,
      ∀ (T : ℝ) (g : S.Comp) (xSite : D.S → ℝ),
        S.feasible c T g →
        (∀ t : D.S, (t : ℝ) ≠ D.tm →
          |xSite t - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))| ≤ D_off c ∧
          0 ≤ S.ev g (xSite t)) →
        S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) -
          C_rem * (D_off c + Real.log c +
            c ^ (1 / 3 : ℝ) * (ς c + η c + δ (-D.tm / S.scale.beta + 1) c) +
            c ^ (-(1 / 3 : ℝ))) ≤ T := by
  obtain ⟨d, hd_nn, hd_O, hd_lim, hphys⟩ := ft_phys_to_chart_offset D ch hD_nn hD_o
  obtain ⟨C₀, hC₀_pos, hchart⟩ := ft_C5d_remainder_chart D hM hH2 hη_nn hη_lim hH1 hd_nn hd_lim
  obtain ⟨C_d_raw, hCd_raw⟩ := hd_O.bound
  let C_d : ℝ := max C_d_raw 1
  have hCd_ge1 : 1 ≤ C_d := le_max_right _ _
  let K0 : ℝ := -D.tm / S.scale.beta + 1
  have htm_neg : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  have hK0_pos : 0 < K0 := by
    have h1 : 0 < -D.tm := neg_pos.mpr htm_neg; have h2 := S.scale.beta_pos; dsimp only [K0]; positivity
  let C_rem : ℝ := C₀ * C_d
  have hCrem_pos : 0 < C_rem := mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one hCd_ge1)
  have hsmall : Tendsto (fun c : ℝ =>
      C_rem * (D_off c / c ^ (1 / 3 : ℝ) + c ^ (-(1 / 3 : ℝ)) * Real.log c +
        (ς c + η c + δ K0 c) + c ^ (-(2 / 3 : ℝ)))) atTop (𝓝 0) := by
    have hlog_0 : Tendsto (fun c : ℝ => c ^ (-(1 / 3 : ℝ)) * Real.log c) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := (h1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))).const_mul 3
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      dsimp only [Function.comp_apply]; rw [Real.log_rpow hc, Real.rpow_neg hc.le]; ring
    simpa [add_zero, mul_zero] using
      (((hD_o.tendsto_div_nhds_zero.add hlog_0).add
        ((hH2.varsigma_tendsto.add hη_lim).add (hH2.lobe K0 hK0_pos).1)).add
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3))).const_mul C_rem
  refine ⟨C_rem, hCrem_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max c0 (Real.exp 1)), hD_nn, hd_nn, hη_nn,
    hCd_raw, hphys, hchart,
    hsmall.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
      with c hck hD0 hd0 hη0 hCd_c hphys_c hchart_c hsm_c T g xSite hfeas hsite_g
  have hc0 : c0 ≤ c := (le_max_left _ _).trans hck
  have hce : Real.exp 1 ≤ c := (le_max_right _ _).trans hck
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hce
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
  have hlog_nn : 0 ≤ Real.log c := by
    calc (0 : ℝ) ≤ 1 := zero_le_one
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) hce
  by_cases hT_K0 : T ≤ S.scale.slope * c + K0 * c ^ (1 / 3 : ℝ)
  · have hδK_nn : 0 ≤ δ K0 c :=
      (integral_nonneg fun _ => abs_nonneg _).trans ((hH2.lobe K0 hK0_pos).2 c hc0 g ⟨T, hT_K0, hfeas⟩)
    have hς0 : 0 ≤ ς c := hH2.varsigma_nonneg c hc0
    have hbase := hchart_c T g xSite hfeas fun t ht =>
      let ⟨h1, h2, h3⟩ := hphys_c (t : ℝ) t.2 (xSite t) (hsite_g t ht).1
      ⟨h1, h2, h3, (hsite_g t ht).2⟩
    have hrhs_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) * D_off c + c ^ (-(2 / 3 : ℝ)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd0, abs_of_nonneg hrhs_nn] at hCd_c
    have hd_le : d c ≤ C_d * (c ^ (-(1 / 3 : ℝ)) * D_off c + c ^ (-(2 / 3 : ℝ))) :=
      hCd_c.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
    have hc13_d : c ^ (1 / 3 : ℝ) * d c ≤ C_d * (D_off c + c ^ (-(1 / 3 : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hd_le hc13_pos.le
      refine h1.trans_eq ?_
      have hp1 : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc_pos]; norm_num
      have hp2 : c ^ (1 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hc_pos]; norm_num
      calc c ^ (1 / 3 : ℝ) * (C_d * (c ^ (-(1 / 3 : ℝ)) * D_off c + c ^ (-(2 / 3 : ℝ))))
          = C_d * ((c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) * D_off c +
              c ^ (1 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
        _ = C_d * (D_off c + c ^ (-(1 / 3 : ℝ))) := by rw [hp1, one_mul, hp2]
    have hp1 : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc_pos]; norm_num
    have hexpand : c ^ (1 / 3 : ℝ) *
        (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) =
        c ^ (1 / 3 : ℝ) * d c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) := by
      calc c ^ (1 / 3 : ℝ) * (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c)
          = c ^ (1 / 3 : ℝ) * d c + (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) * Real.log c +
              c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) := by ring
        _ = _ := by rw [hp1, one_mul]
    have hrest_nn : 0 ≤ Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) := by positivity
    have htot_le : C₀ * c ^ (1 / 3 : ℝ) *
        (d c + ς c + c ^ (-(1 / 3 : ℝ)) * Real.log c + η c + δ K0 c) ≤
        C_rem * (D_off c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) + c ^ (-(1 / 3 : ℝ))) := by
      have hinner : c ^ (1 / 3 : ℝ) * d c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) ≤
          C_d * (D_off c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) + c ^ (-(1 / 3 : ℝ))) := by
        nlinarith only [hc13_d, hCd_ge1, hrest_nn]
      rw [mul_assoc, hexpand]
      refine (mul_le_mul_of_nonneg_left hinner hC₀_pos.le).trans_eq ?_
      dsimp only [C_rem]; ring
    linarith only [hbase, htot_le]
  · push Not at hT_K0
    have heq_K0 : K0 * c ^ (1 / 3 : ℝ) = -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + c ^ (1 / 3 : ℝ) := by
      dsimp only [K0]; ring
    have hmul := mul_lt_mul_of_pos_right (show -(C_rem * (D_off c / c ^ (1 / 3 : ℝ) +
      c ^ (-(1 / 3 : ℝ)) * Real.log c + (ς c + η c + δ K0 c) + c ^ (-(2 / 3 : ℝ)))) < 1 by
        linarith only [hsm_c.1]) hc13_pos
    have hp1 : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc_pos]; norm_num
    have hp2 : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc_pos]; norm_num
    have hrew : C_rem * (D_off c / c ^ (1 / 3 : ℝ) + c ^ (-(1 / 3 : ℝ)) * Real.log c +
        (ς c + η c + δ K0 c) + c ^ (-(2 / 3 : ℝ))) * c ^ (1 / 3 : ℝ) =
        C_rem * (D_off c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) + c ^ (-(1 / 3 : ℝ))) := by
      have hd_div : D_off c / c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = D_off c := div_mul_cancel₀ _ hc13_pos.ne'
      calc C_rem * (D_off c / c ^ (1 / 3 : ℝ) + c ^ (-(1 / 3 : ℝ)) * Real.log c +
            (ς c + η c + δ K0 c) + c ^ (-(2 / 3 : ℝ))) * c ^ (1 / 3 : ℝ)
          = C_rem * (D_off c / c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) +
              (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * Real.log c +
              c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) +
              c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) := by ring
        _ = _ := by rw [hd_div, hp1, one_mul, hp2]
    linarith only [hT_K0, heq_K0, hmul, hrew]

/-! ### Logarithmic `(C5d)` and `(C3)` corollaries -/

/-- **Logarithmic `(C5d)` (`ft:C5d` quantitative clause, `fold_tip_universality.tex:130-131`)**:
under `FoldTipMeasurable`, `FTH2`, `FTH2plus`, and physical site offsets `D_off = O(log c)`
(`D_off ≥ 0`), there exists `C' > 0` (uniform over all site choices within `D_off`) such that
eventually every feasible `(T, g)` nonnegative at physical sites
`|xSite t - (ξ_* c - (t / β) c^{1/3})| ≤ D_off c` (`t ∈ D.S \ {D.tm}`) obeys
`T ≥ ξ_* c - (D.tm / β) c^{1/3} - C' log c`. -/
theorem ft_C5d_log (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (hH2p : FTH2plus S ς δ)
    {D_off : ℝ → ℝ} (hD_nn : ∀ᶠ c in atTop, 0 ≤ D_off c)
    (hD_rate : D_off =O[atTop] Real.log) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ c in atTop,
      ∀ (T : ℝ) (g : S.Comp) (xSite : D.S → ℝ),
        S.feasible c T g →
        (∀ t : D.S, (t : ℝ) ≠ D.tm →
          |xSite t - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))| ≤ D_off c ∧
          0 ≤ S.ev g (xSite t)) →
        S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) - C' * Real.log c ≤ T := by
  obtain ⟨η, hη_nn, hη_lim, hH1, hηδ_rate⟩ := hH2p.vac_lobe_rate
  have htm_neg : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  let K0 : ℝ := -D.tm / S.scale.beta + 1
  have hK0_pos : 0 < K0 := by
    have h1 : 0 < -D.tm := neg_pos.mpr htm_neg; have h2 := S.scale.beta_pos; dsimp only [K0]; positivity
  have hlog_o : Real.log =o[atTop] fun c : ℝ => c ^ (1 / 3 : ℝ) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc h0
      exact absurd h0 (Real.rpow_pos_of_pos hc _).ne')]
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))).const_mul 3
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    dsimp only [Function.comp_apply]; rw [Real.log_rpow hc]; ring
  have hD_o : D_off =o[atTop] fun c : ℝ => c ^ (1 / 3 : ℝ) := hD_rate.trans_isLittleO hlog_o
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ := ft_C5d_remainder D hM hH2 hη_nn hη_lim hH1 hD_nn hD_o
  obtain ⟨C_D, hCD⟩ := hD_rate.bound
  obtain ⟨C_ς, hCς⟩ := hH2p.varsigma_rate.bound
  obtain ⟨C_ηδ, hCηδ⟩ := (hηδ_rate K0 hK0_pos).bound
  let C_tot : ℝ := max C_D 0 + 1 + max C_ς 0 + max C_ηδ 0 + 1
  refine ⟨C_rem * C_tot, by dsimp only [C_tot]; positivity, ?_⟩
  filter_upwards [hrem, hD_nn, hCD, hCς, hCηδ, eventually_ge_atTop (Real.exp 1)]
      with c hc hD0 h1 h2 h3 hc_e T g xSite hfeas hsite_g
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc_e
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
  have hlog_ge1 : 1 ≤ Real.log c := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log c := Real.log_le_log (Real.exp_pos 1) hc_e
  have hlog_nn : 0 ≤ Real.log c := by linarith only [hlog_ge1]
  have hbase_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) * Real.log c := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD0, abs_of_nonneg hlog_nn] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbase_nn] at h2 h3
  have hD_le : D_off c ≤ max C_D 0 * Real.log c :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
  have hς_le : ς c ≤ max C_ς 0 * (c ^ (-(1 / 3 : ℝ)) * Real.log c) :=
    (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hbase_nn))
  have hηδ_le : η c + δ K0 c ≤ max C_ηδ 0 * (c ^ (-(1 / 3 : ℝ)) * Real.log c) :=
    (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hbase_nn))
  have hp1 : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc_pos]; norm_num
  have hmid_le : c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) ≤ (max C_ς 0 + max C_ηδ 0) * Real.log c := by
    have h4 := mul_le_mul_of_nonneg_left (show ς c + η c + δ K0 c ≤
      (max C_ς 0 + max C_ηδ 0) * (c ^ (-(1 / 3 : ℝ)) * Real.log c) by linarith only [hς_le, hηδ_le]) hc13_pos.le
    refine h4.trans_eq ?_
    calc c ^ (1 / 3 : ℝ) * ((max C_ς 0 + max C_ηδ 0) * (c ^ (-(1 / 3 : ℝ)) * Real.log c))
        = (max C_ς 0 + max C_ηδ 0) * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) * Real.log c := by ring
      _ = (max C_ς 0 + max C_ηδ 0) * Real.log c := by rw [hp1, mul_one]
  have hcneg_le : c ^ (-(1 / 3 : ℝ)) ≤ Real.log c := by
    have hce1 : 1 ≤ c := le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1) hc_e
    have hle1 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hc_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hce1 (by norm_num))
    linarith only [hle1, hlog_ge1]
  have hsum_le : D_off c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) + c ^ (-(1 / 3 : ℝ)) ≤
      C_tot * Real.log c := by
    dsimp only [C_tot]; linarith only [hD_le, hmid_le, hcneg_le]
  have hmul : C_rem * (D_off c + Real.log c + c ^ (1 / 3 : ℝ) * (ς c + η c + δ K0 c) + c ^ (-(1 / 3 : ℝ))) ≤
      C_rem * C_tot * Real.log c := by
    have hle := mul_le_mul_of_nonneg_left hsum_le hC_rem_pos.le
    linarith only [hle, show C_rem * (C_tot * Real.log c) = C_rem * C_tot * Real.log c by ring]
  linarith only [hc T g xSite hfeas hsite_g, hmul]

/-- **Conclusion `(C3)` in parameter form** (`fold_tip_universality.tex:104`, `D = ShellHBData.airy`,
`D_off = 0`): under `FoldTipMeasurable`, `FTH1With S η` (`η ≥ 0`, `η → 0`), and `FTH2`, every
feasible `g` obeys
`T ≥ ξ_* c + A c^{1/3} - C_rem (log c + c^{1/3} (ς c + η c + δ (A + 1) c) + c^{-1/3})`. -/
theorem ft_C3_param {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {η : ℝ → ℝ} (hη_nn : ∀ᶠ c in atTop, 0 ≤ η c) (hη_lim : Tendsto η atTop (𝓝 0))
    (hH1 : FTH1With S η) :
    ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ᶠ c in atTop,
      ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
        S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) -
          C_rem * (Real.log c +
            c ^ (1 / 3 : ℝ) * (ς c + η c + δ (S.scale.A + 1) c) +
            c ^ (-(1 / 3 : ℝ))) ≤ T := by
  have hA_eq : -ShellHBData.airy.tm / S.scale.beta = S.scale.A := by
    unfold FoldTipScale.A
    change -(airyZero 1) / S.scale.beta = |airyZero 1| / S.scale.beta
    rw [abs_of_neg (airyZero_neg 1)]
  obtain ⟨C_rem, hC_rem, hrem⟩ := ft_C5d_remainder ShellHBData.airy hM hH2 hη_nn hη_lim hH1
    (Eventually.of_forall fun _ => le_rfl) (isLittleO_zero _ _)
  refine ⟨C_rem, hC_rem, ?_⟩
  filter_upwards [hrem] with c hc T g hfeas
  have h1 := hc T g (fun _ => 0) hfeas (fun ⟨t, ht⟩ hne => absurd (by simpa [ShellHBData.airy] using ht) hne)
  rw [hA_eq, zero_add] at h1
  have htm_eq : -(ShellHBData.airy.tm / S.scale.beta) = S.scale.A := by rw [← hA_eq]; ring
  linarith only [h1, show S.scale.slope * c - ShellHBData.airy.tm / S.scale.beta * c ^ (1 / 3 : ℝ) =
    S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) by rw [← htm_eq]; ring]

/-- **Conclusion `(C3)` (`ft:C3`)**: under `FoldTipMeasurable`, `FTH2`, and `FTH2plus`,
there exists `C' > 0` such that eventually every feasible `g` obeys
`T ≥ ξ_* c + A c^{1/3} - C' log c` (and under `FTH3`, the same holds for `S.threshold c`). -/
theorem ft_C3_log {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (hH2p : FTH2plus S ς δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ c in atTop,
      ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
        S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) - C' * Real.log c ≤ T := by
  have hA_eq : -ShellHBData.airy.tm / S.scale.beta = S.scale.A := by
    unfold FoldTipScale.A
    change -(airyZero 1) / S.scale.beta = |airyZero 1| / S.scale.beta
    rw [abs_of_neg (airyZero_neg 1)]
  obtain ⟨C', hC', hlog⟩ := ft_C5d_log ShellHBData.airy hM hH2 hH2p
    (Eventually.of_forall fun _ => le_rfl) (IsBigO.of_bound 0 (Eventually.of_forall fun _ => by simp))
  refine ⟨C', hC', ?_⟩
  filter_upwards [hlog] with c hc T g hfeas
  have h1 := hc T g (fun _ => 0) hfeas (fun ⟨t, ht⟩ hne => absurd (by simpa [ShellHBData.airy] using ht) hne)
  have htm_eq : -(ShellHBData.airy.tm / S.scale.beta) = S.scale.A := by rw [← hA_eq]; ring
  linarith only [h1, show S.scale.slope * c - ShellHBData.airy.tm / S.scale.beta * c ^ (1 / 3 : ℝ) =
    S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) by rw [← htm_eq]; ring]

/-- Threshold form of **`(C3)` (`ft:C3`)** under `FTH3`: `S.threshold c ≥ ξ_* c + A c^{1/3} - C' log c`. -/
theorem ft_C3_threshold {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (hH2p : FTH2plus S ς δ) (hH3 : FTH3 S) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ c in atTop,
      S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) - C' * Real.log c ≤ S.threshold c := by
  obtain ⟨C', hC', hlow⟩ := ft_C3_log hM hH2 hH2p
  obtain ⟨R, _, hR_att⟩ := hH3.attain
  refine ⟨C', hC', ?_⟩
  filter_upwards [hlow, hR_att] with c hc ⟨g, hg⟩
  exact le_csInf ⟨_, g, hg⟩ fun T ⟨g', hg'⟩ => hc T g' hg'

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_phys_to_chart_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_phys_to_chart_offset

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_remainder_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_remainder_chart

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_remainder

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_log

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C3_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C3_param

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C3_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C3_log

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C3_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C3_threshold

end FormalResearch.ModularBootstrap.FoldTip
