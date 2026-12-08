module

public import FormalResearch.ModularBootstrap.FoldTip.BlowupCompactness

/-!
# Qualitative Fold-Tip Rigidity (`ft:C2`, `ft:C4`, `ft:C5a`, `ft:C5d`)

Proves the qualitative conclusions of Theorem FT (`ft:FT`) of Paper I
(`CFT/sign_uncertainty/paper/fold_tip_universality.tex`) from Lemma 2 (`ft_L2`) and
Hermite–Biehler uniqueness (`ShellHBData.uniqueness`):

* `hb_blowup_rigidity`: real-axis uniqueness and threshold bound `u₁ ≤ D.tm` for any blowup limit
  `f ∈ InAiryClass` at Hermite–Biehler level `D : ShellHBData`.
* `ft_C5d_liminf`, `ft_C5d_qual`: qualitative all-level `(C5d)` for every `D : ShellHBData`
  (sharp lower bound `-D.tm / β`, locally uniform convergence on `ℂ` to `D.G / ‖D.G‖₁`,
  `L¹` convergence of `ch.PsiT`, and `S.mass → 0`).
* `ft_C2_liminf`, `ft_C2_sharp`, `ft_C4_C5a`: conclusions `(C2)`, `(C4)`, and `(C5a)` by
  instantiating `D = ShellHBData.airy`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Asymptotics

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.Analysis

/-! ### Qualitative all-level Hermite–Biehler rigidity (`ft:C5d`) -/

/-- Helper: real-axis uniqueness and threshold bound for `D : ShellHBData` applied to a blowup limit
`f ∈ InAiryClass`. -/
lemma hb_blowup_rigidity (D : ShellHBData) {u₁ : ℝ} {f : ℂ → ℂ}
    (hf : InAiryClass f)
    (hnonneg : ∀ u : ℝ, u ≤ u₁ → 0 ≤ (f (u : ℂ)).re)
    (hint_le : (∫ u : ℝ, (f (u : ℂ)).re) ≤ 0)
    (hneg_half : (1 / 2 : ℝ) ≤ ∫ u in Ioi u₁, max (-(f (u : ℂ)).re) 0)
    (hsites : ∀ t ∈ D.S, t ≠ D.tm → 0 ≤ (f (t : ℂ)).re) :
    u₁ ≤ D.tm ∧
    (u₁ = D.tm →
      (∫ u : ℝ, (f (u : ℂ)).re) = 0 ∧
      ((∫ u : ℝ, |(f (u : ℂ)).re|) = 1 →
        (∀ z : ℂ, f z = D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) ∧
        (∀ u : ℝ, (f (u : ℂ)).re = D.normG u))) := by
  have hf_ne : ∃ z : ℂ, f z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∫ u in Ioi u₁, max (-(f (u : ℂ)).re) 0 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u _ => by simp [hall (u : ℂ)]
    linarith only [hneg_half, hz]
  have happly_uniq : D.tm ≤ u₁ → ∃ b : ℝ, 0 < b ∧ (∀ z : ℂ, f z = ((b : ℝ) : ℂ) * D.G z) ∧
      b = (∫ x : ℝ, ‖f (x : ℂ)‖) / (∫ x : ℝ, ‖D.G (x : ℂ)‖) ∧
      ∀ t ∈ D.S, deriv f (t : ℂ) ≠ 0 := by
    intro hle
    obtain ⟨C, ν, hC, hbd⟩ := hf.2.2.1
    have hH_int : Integrable (fun x : ℝ => (-f) (x : ℂ)) := hf.2.1.neg
    have hH_re : 0 ≤ (∫ x : ℝ, (-f) (x : ℂ)).re := by
      have h1 : (∫ x : ℝ, (-f) (x : ℂ)).re = ∫ x : ℝ, ((-f) (x : ℂ)).re := (integral_re hH_int).symm
      rw [h1]
      have heq : (fun x : ℝ => ((-f) (x : ℂ)).re) = fun x : ℝ => -((f (x : ℂ)).re) := by ext x; simp
      rw [heq, integral_neg]
      linarith only [hint_le]
    obtain ⟨b, -, hEq, hpos⟩ := D.uniqueness (H := -f) hf.1.neg hH_int hC
      (fun u => by simpa using hbd u) (fun x => by simp [hf.2.2.2 x]) hH_re
      (fun t ht hne => by simp only [Pi.neg_apply, Complex.neg_re]; linarith only [hsites t ht hne])
      (fun x hx => by simp only [Pi.neg_apply, Complex.neg_re]; linarith only [hnonneg x (hx.trans hle)])
    have hH_ne : ∃ z : ℂ, (-f) z ≠ 0 := by
      obtain ⟨z, hz⟩ := hf_ne; exact ⟨z, neg_ne_zero.mpr hz⟩
    obtain ⟨hb_pos, hb_eq, hderiv⟩ := hpos hH_ne
    refine ⟨b, hb_pos, fun z => by
      have h1 := hEq z
      simp only [Pi.neg_apply] at h1
      exact neg_inj.mp (by rw [h1]), ?_, ?_⟩
    · simpa using hb_eq
    · intro t ht
      have hd_neg : deriv (fun z => -f z) (t : ℂ) = -deriv f (t : ℂ) := deriv.fun_neg
      have h1 := hderiv t ht
      change deriv (fun z => -f z) (t : ℂ) ≠ 0 at h1
      rw [hd_neg] at h1
      exact neg_ne_zero.mp h1
  have hu₁_le : u₁ ≤ D.tm := by
    by_contra hgt
    push Not at hgt
    obtain ⟨b, -, hEq, -, hderiv⟩ := happly_uniq hgt.le
    have h0 : (f (D.tm : ℂ)).re = 0 := by rw [hEq, D.G_eq_zero_on_S D.tm D.tm_mem, mul_zero, Complex.zero_re]
    have hhd : HasDerivAt (fun x : ℝ => (f (x : ℂ)).re) (deriv f (D.tm : ℂ)).re D.tm := by
      have hc : HasDerivAt f (deriv f (D.tm : ℂ)) (D.tm : ℂ) := (hf.1 (D.tm : ℂ)).hasDerivAt
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt D.tm hc.comp_ofReal
    have hder_im : (deriv f (D.tm : ℂ)).im = 0 := by
      have hc : HasDerivAt f (deriv f (D.tm : ℂ)) (D.tm : ℂ) := (hf.1 (D.tm : ℂ)).hasDerivAt
      have him : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) (deriv f (D.tm : ℂ)).im D.tm :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt D.tm hc.comp_ofReal
      have hzero : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) 0 D.tm := by
        simpa [hf.2.2.2] using hasDerivAt_const D.tm (0 : ℝ)
      exact him.unique hzero
    have hder_re_ne : (deriv f (D.tm : ℂ)).re ≠ 0 := fun hre =>
      hderiv D.tm D.tm_mem (Complex.ext hre hder_im)
    have hmin : IsLocalMin (fun x : ℝ => (f (x : ℂ)).re) D.tm := by
      filter_upwards [Iio_mem_nhds hgt] with x hx
      rw [h0]
      exact hnonneg x hx.le
    exact hder_re_ne (hmin.hasDerivAt_eq_zero hhd)
  refine ⟨hu₁_le, fun heq => ?_⟩
  obtain ⟨b, -, hEq, hb_eq, -⟩ := happly_uniq heq.ge
  have hint_zero : ∫ u : ℝ, (f (u : ℂ)).re = 0 := by
    have h1 : (∫ u : ℝ, (f (u : ℂ)).re) = (∫ u : ℝ, f (u : ℂ)).re := integral_re hf.2.1
    rw [h1]
    have h2 : (∫ u : ℝ, f (u : ℂ)) = ((b : ℝ) : ℂ) * ∫ u : ℝ, D.G (u : ℂ) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun u => hEq (u : ℂ))
    rw [h2, D.G_integral_zero, mul_zero, Complex.zero_re]
  refine ⟨hint_zero, fun hl1 => ?_⟩
  have hb_val : b = (∫ x : ℝ, ‖D.G (x : ℂ)‖)⁻¹ := by
    have hnorm_eq : (fun x : ℝ => ‖f (x : ℂ)‖) = fun x : ℝ => |(f (x : ℂ)).re| := by
      ext x
      have hc : f (x : ℂ) = ((f (x : ℂ)).re : ℂ) := Complex.ext rfl (hf.2.2.2 x)
      conv_lhs => rw [hc, Complex.norm_real, Real.norm_eq_abs]
    rw [hb_eq, hnorm_eq, hl1, one_div]
  refine ⟨fun z => by rw [hEq z, hb_val, div_eq_inv_mul, Complex.ofReal_inv, mul_comm], fun u => ?_⟩
  rw [hEq (u : ℂ), hb_val, Complex.re_ofReal_mul, inv_mul_eq_div]
  rfl

/-- Helper: composition of `TendstoLocallyUniformlyOn ... univ` with a convergent point sequence
`z_k → z` when the limit `f` is continuous at `z`. -/
private lemma tlu_univ_tendsto_comp {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {zs : ℕ → ℂ} {z : ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ) (hz : Tendsto zs atTop (𝓝 z))
    (hf : ContinuousAt f z) :
    Tendsto (fun k => F k (zs k)) atTop (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hunif : TendstoUniformlyOn F f atTop (closedBall z 1) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hF) _ (subset_univ _)
      (isCompact_closedBall z 1)
  have hf_ev := Metric.tendsto_nhds.mp (hf.tendsto.comp hz) (ε / 2) (half_pos hε)
  have hz_ball : ∀ᶠ k in atTop, zs k ∈ closedBall z 1 :=
    (Metric.tendsto_nhds.mp hz 1 zero_lt_one).mono fun _ h => le_of_lt h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε), hf_ev, hz_ball] with
    k huk hfk hzb
  have h1 : dist (F k (zs k)) (f (zs k)) < ε / 2 := by rw [dist_comm]; exact huk (zs k) hzb
  calc dist (F k (zs k)) (f z) ≤ dist (F k (zs k)) (f (zs k)) + dist (f (zs k)) (f z) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hfk
    _ = ε := add_halves ε

/-- **Qualitative `(C5d)` threshold lower bound** for every `D : ShellHBData`:
if competitors are nonnegative at `m - 1` energy sites `xSite t c` (`t ∈ D.S \ {D.tm}`) whose chart
images tend to `t`, then `liminf (T - ξ_* c) / c^{1/3} ≥ -D.tm / β`. -/
theorem ft_C5d_liminf (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (xSite : D.S → ℝ → ℝ)
    (hxSite_ball : ∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop,
      0 < xSite t c ∧ |xSite t c / c - S.scale.slope| < ch.r0)
    (hxSite_lim : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
      (∀ t : D.S, (t : ℝ) ≠ D.tm → 0 ≤ S.ev g (xSite t c)) →
      S.scale.slope * c + (-D.tm / S.scale.beta - ε) * c ^ (1 / 3 : ℝ) ≤ T := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hseq : ∀ n : ℕ, ∃ c ≥ (n : ℝ), ∃ T g,
      S.feasible c T g ∧
      (∀ t : D.S, (t : ℝ) ≠ D.tm → 0 ≤ S.ev g (xSite t c)) ∧
      T < S.scale.slope * c + (-D.tm / S.scale.beta - ε) * c ^ (1 / 3 : ℝ) := by
    intro n
    obtain ⟨c, hcn, hbad⟩ := (frequently_atTop.mp hnot) n
    push Not at hbad
    exact ⟨c, hcn, hbad⟩
  choose cs hcs_ge Ts gs hfeas hsite hTlt using hseq
  have hcs_top : Tendsto cs atTop atTop :=
    tendsto_atTop_mono hcs_ge tendsto_natCast_atTop_atTop
  let K : ℝ := max (-D.tm / S.scale.beta + 1) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C0, hC0, κ, hκ, hEnv⟩ := hH2.envelope K hK
  have hTub : ∀ j, Ts j ≤ S.scale.slope * cs j + K * (cs j) ^ (1 / 3 : ℝ) := by
    intro j
    have hc13_nn : 0 ≤ (cs j) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (le_trans (Nat.cast_nonneg j) (hcs_ge j)) _
    have hK_ge : -D.tm / S.scale.beta - ε ≤ K := by
      have h1 : -D.tm / S.scale.beta + 1 ≤ K := le_max_left _ _
      linarith only [h1, hε]
    nlinarith only [hTlt j, hc13_nn, hK_ge]
  have hΨ_ex : ∀ j, ∃ Ψ : ℂ → ℂ, c0 ≤ cs j →
      AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) (discRadius a0 (cs j))) ∧
      (∀ u : ℝ, |u| ≤ discRadius a0 (cs j) →
        (Ψ (u : ℂ)).im = 0 ∧
        |ch.PsiT S (cs j) (gs j) u - (Ψ (u : ℂ)).re| ≤ C0 * Real.exp (-κ * cs j)) ∧
      (∀ u ∈ closedBall (0 : ℂ) (discRadius a0 (cs j)), ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψ u‖ ≤ C0 * airyEnv u * Real.exp (ς (cs j) * (u ^ (1 / 2 : ℂ)).re) *
          (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) := by
    intro j
    by_cases hc : c0 ≤ cs j
    · obtain ⟨Ψ, h1, h2, h3⟩ := hEnv (cs j) hc (gs j) ⟨Ts j, hTub j, hfeas j⟩
      exact ⟨Ψ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hc⟩
  choose Ψh hΨh using hΨ_ex
  have hev_c0 : ∀ᶠ j in atTop, c0 ≤ cs j := hcs_top.eventually_ge_atTop c0
  obtain ⟨φ, u₁, f, hφ_mono, hu₁_lim, hφ_lim, hf_class, hnonneg, hint_le, _, hneg_half, _⟩ :=
    ft_L2 hM hH1 hH2 hK hC0 hκ hEnv hcs_top hfeas hTub
      (hev_c0.mono fun j hj => (hΨh j hj).1)
      (hev_c0.mono fun j hj => (hΨh j hj).2.1)
      (hev_c0.mono fun j hj => (hΨh j hj).2.2)
  have hsites_f : ∀ t ∈ D.S, t ≠ D.tm → 0 ≤ (f (t : ℂ)).re := by
    intro t ht hne
    let ts : D.S := ⟨t, ht⟩
    have hcs_φ : Tendsto (fun k => cs (φ k)) atTop atTop := hcs_top.comp hφ_mono.tendsto_atTop
    have hu_lim : Tendsto (fun k => (ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ)).re)
        atTop (𝓝 t) := (hxSite_lim ts hne).comp hcs_φ
    have hrad_φ : Tendsto (fun k => discRadius a0 (cs (φ k))) atTop atTop := by
      have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (sq_pos_of_pos hH2.a0_pos)
      refine (h1.comp hcs_φ).congr' ?_
      filter_upwards [hcs_φ.eventually_ge_atTop 1] with k hk
      unfold discRadius
      rw [mul_pow, ← Real.rpow_natCast ((cs (φ k)) ^ (1 / 3 : ℝ)) 2,
        ← Real.rpow_mul (by linarith only [hk])]; norm_num
    have hrem_zero : Tendsto (fun k => C0 * Real.exp (-κ * cs (φ k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => -κ * cs (φ k)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) hcs_φ
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C0
    have hval_lim : Tendsto (fun k =>
        (Ψh (φ k) (((ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ)).re : ℝ) : ℂ)).re)
        atTop (𝓝 (f (t : ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (tlu_univ_tendsto_comp hφ_lim (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim)
          (hf_class.1.continuous.continuousAt))
    have hge_neg : ∀ ε' > 0, -ε' ≤ (f (t : ℂ)).re := by
      intro ε' hε'
      refine ge_of_tendsto hval_lim ?_
      filter_upwards [hcs_φ.eventually_ge_atTop (max c0 (max S.cMin 1)),
        hcs_φ.eventually (hxSite_ball ts hne),
        hu_lim.eventually (Icc_mem_nhds (by linarith only [] : t - 1 < t) (by linarith only [] : t < t + 1)),
        hrad_φ.eventually_ge_atTop (|t| + 1),
        hrem_zero.eventually (Iio_mem_nhds hε')] with k hck hball hu_box hrad_ge hrem_lt
      have hc0_k : c0 ≤ cs (φ k) := (le_max_left _ _).trans hck
      have hcMin_k : S.cMin ≤ cs (φ k) := ((le_max_left _ _).trans (le_max_right _ _)).trans hck
      have hc_pos : 0 < cs (φ k) := by
        have h1 : 1 ≤ cs (φ k) := ((le_max_right _ _).trans (le_max_right _ _)).trans hck
        linarith only [h1]
      set uk := (ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ)).re
      have hu_box' : t - 1 ≤ uk ∧ uk ≤ t + 1 := hu_box
      have huk_abs : |uk| ≤ discRadius a0 (cs (φ k)) :=
        (abs_le.mpr ⟨by linarith only [hu_box'.1, neg_abs_le t],
          by linarith only [hu_box'.2, le_abs_self t]⟩).trans hrad_ge
      have huk_eq : ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ) = (uk : ℂ) := by
        refine Complex.ext rfl ?_
        unfold FTChart.uc; rw [ch.uInf_ofReal_eq hball.2]; simp
      have hxic_eq : cs (φ k) * (ch.xic (cs (φ k)) (uk : ℂ)).re = xSite ts (cs (φ k)) := by
        have hc23 : (((cs (φ k)) ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne'
        have hinj : InjOn (ch.uc (cs (φ k))) (ball (S.scale.slope : ℂ) ch.r0) := fun a ha b hb hab =>
          ch.injOn ha hb (mul_left_cancel₀ hc23 hab)
        have h1 : ch.xic (cs (φ k)) (uk : ℂ) = ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ) := by
          rw [← huk_eq]; exact hinj.leftInvOn_invFunOn (ch.ofReal_mem_ball hball.2)
        rw [h1, Complex.ofReal_re]; field_simp [hc_pos.ne']
      have hPsiT_nn : 0 ≤ ch.PsiT S (cs (φ k)) (gs (φ k)) uk := by
        unfold FTChart.PsiT FoldTipSetting.Psi
        rw [hxic_eq]
        have hM_pos : 0 < S.M (cs (φ k)) (gs (φ k)) := S.normPos _ hcMin_k _ _ (hfeas (φ k))
        have hrho_pos : 0 < S.rho (cs (φ k)) (xSite ts (cs (φ k))) := S.rho_pos _ hcMin_k _ hball.1
        have hev_nn : 0 ≤ S.ev (gs (φ k)) (xSite ts (cs (φ k))) := hsite (φ k) ts hne
        positivity
      have hdiff := ((hΨh (φ k) hc0_k).2.1 uk huk_abs).2
      linarith only [hPsiT_nn, (abs_le.mp hdiff).2, hrem_lt]
    exact le_of_forall_pos_le_add fun ε' hε' => by linarith only [hge_neg ε' hε']
  have hu₁_le : u₁ ≤ D.tm := (hb_blowup_rigidity D hf_class hnonneg hint_le hneg_half hsites_f).1
  have hu₁_ge : D.tm + S.scale.beta * ε ≤ u₁ := by
    refine ge_of_tendsto hu₁_lim ?_
    filter_upwards [(hcs_top.comp hφ_mono.tendsto_atTop).eventually_ge_atTop 1] with k hk
    have hc_pos : 0 < cs (φ k) := by dsimp only [Function.comp_apply] at hk; linarith only [hk]
    have hc13_pos : 0 < (cs (φ k)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hlt := hTlt (φ k)
    have hβ := S.scale.beta_pos
    rw [le_div_iff₀ hc13_pos]
    have heq : S.scale.beta * ((-D.tm / S.scale.beta - ε) * (cs (φ k)) ^ (1 / 3 : ℝ)) =
        -(D.tm + S.scale.beta * ε) * (cs (φ k)) ^ (1 / 3 : ℝ) := by field_simp [hβ.ne']; ring
    have hmul : S.scale.beta * (Ts (φ k) - S.scale.slope * cs (φ k)) <
        S.scale.beta * ((-D.tm / S.scale.beta - ε) * (cs (φ k)) ^ (1 / 3 : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith only [hlt]) hβ
    linarith only [hmul, heq]
  have hβ := S.scale.beta_pos
  nlinarith only [hu₁_le, hu₁_ge, hβ, hε]

/-- **Qualitative `(C5d)` profile rigidity** for every `D : ShellHBData`: along any family `g c`
feasible at `T c = ξ_* c - (D.tm / β) c^{1/3} + o(c^{1/3})` and nonnegative at sites `xSite t c`
(`t ∈ D.S \ {D.tm}`) with `u_c(xSite t c / c) → t`, any holomorphic witnesses `Ψh c` converge:
1. `Ψh c → D.G / ‖D.G‖₁` locally uniformly on `ℂ`;
2. `(Icc (-A_c²) (A_c²)).indicator (ch.PsiT S c (g c)) → D.normG` in `L¹(ℝ)`;
3. `S.mass c (g c) → 0`. -/
theorem ft_C5d_qual (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {K C0 κ : ℝ} (hK : 0 < K) (hC0 : 0 < C0) (hκ : 0 < κ)
    (hK_ge : -D.tm / S.scale.beta + 1 ≤ K)
    (hEnv : ∀ c : ℝ, c0 ≤ c → ∀ g : S.Comp, S.Below c K g →
      ch.EnvAt S a0 N0 q ς C0 (C0 * Real.exp (-κ * c)) c g)
    {T : ℝ → ℝ} {g : ℝ → S.Comp} {Ψh : ℝ → ℂ → ℂ} (xSite : D.S → ℝ → ℝ)
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_lim : Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop
      (𝓝 (-D.tm / S.scale.beta)))
    (hxSite : ∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop,
      0 < xSite t c ∧ |xSite t c / c - S.scale.slope| < ch.r0 ∧ 0 ≤ S.ev (g c) (xSite t c))
    (hxSite_lim : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ)))
    (hΨ_hol : ∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c)))
    (hΨ_real : ∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (Ψh c (u : ℂ)).im = 0 ∧
      |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c))
    (hΨ_bd : ∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
      ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) :
    TendstoLocallyUniformlyOn Ψh (fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) atTop univ ∧
    Tendsto (fun c => ∫ u : ℝ,
      |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u - D.normG u|)
      atTop (𝓝 0) ∧
    Tendsto (fun c => S.mass c (g c)) atTop (𝓝 0) := by
  let Gnorm : ℂ → ℂ := fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)
  have hsub_all : ∀ cs : ℕ → ℝ, Tendsto cs atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformlyOn (fun k => Ψh (cs (φ k))) Gnorm atTop univ ∧
        Tendsto (fun k => ∫ u : ℝ,
          |(Icc (-discRadius a0 (cs (φ k))) (discRadius a0 (cs (φ k)))).indicator
            (ch.PsiT S (cs (φ k)) (g (cs (φ k)))) u - D.normG u|) atTop (𝓝 0) ∧
        Tendsto (fun k => S.mass (cs (φ k)) (g (cs (φ k)))) atTop (𝓝 0) := by
    intro cs hcs
    have hev_k : ∀ᶠ j in atTop,
        1 ≤ cs j ∧ S.feasible (cs j) (T (cs j)) (g (cs j)) ∧
        T (cs j) ≤ S.scale.slope * cs j + K * (cs j) ^ (1 / 3 : ℝ) := by
      filter_upwards [hcs.eventually_ge_atTop 1, hcs.eventually hfeas,
        (hT_lim.comp hcs).eventually (Iio_mem_nhds (by linarith only [] : -D.tm / S.scale.beta < -D.tm / S.scale.beta + 1))] with j hj1 hfj hTj
      refine ⟨hj1, hfj, ?_⟩
      have hc13_pos : 0 < (cs j) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hj1]) _
      have h1 := (div_lt_iff₀ hc13_pos).mp hTj
      nlinarith only [h1, hK_ge, hc13_pos]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_k
    let cs' : ℕ → ℝ := fun j => cs (j + N)
    have hcs' : Tendsto cs' atTop atTop := hcs.comp (tendsto_add_atTop_nat N)
    obtain ⟨φ₀, u₁, f, hφ₀_mono, hu₁_lim, hφ₀_lim, hf_class, hnonneg, hint_le, _, hneg_half, hEq⟩ :=
      ft_L2 hM hH1 hH2 hK hC0 hκ hEnv hcs'
        (fun j => (hN (j + N) (Nat.le_add_left N j)).2.1)
        (fun j => (hN (j + N) (Nat.le_add_left N j)).2.2)
        (hcs'.eventually hΨ_hol) (hcs'.eventually hΨ_real) (hcs'.eventually hΨ_bd)
    let φ : ℕ → ℕ := fun k => φ₀ k + N
    have hφ_mono : StrictMono φ := fun _ _ hab => Nat.add_lt_add_right (hφ₀_mono hab) N
    have hcs_φ : Tendsto (fun k => cs (φ k)) atTop atTop := hcs.comp hφ_mono.tendsto_atTop
    have hu₁_eq : u₁ = D.tm := by
      have hlim2 : Tendsto (fun k => -S.scale.beta * (T (cs (φ k)) - S.scale.slope * cs (φ k)) /
          (cs (φ k)) ^ (1 / 3 : ℝ)) atTop (𝓝 D.tm) := by
        have h1 := (hT_lim.comp hcs_φ).const_mul (-S.scale.beta)
        have hEq_val : -S.scale.beta * (-D.tm / S.scale.beta) = D.tm := by
          field_simp [S.scale.beta_pos.ne']
        rw [hEq_val] at h1
        exact h1.congr fun k => by dsimp only [Function.comp_apply]; ring
      exact tendsto_nhds_unique hu₁_lim hlim2
    have hsites_f : ∀ t ∈ D.S, t ≠ D.tm → 0 ≤ (f (t : ℂ)).re := by
      intro t ht hne
      let ts : D.S := ⟨t, ht⟩
      have hu_lim : Tendsto (fun k => (ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ)).re)
          atTop (𝓝 t) := (hxSite_lim ts hne).comp hcs_φ
      have hrad_φ : Tendsto (fun k => discRadius a0 (cs (φ k))) atTop atTop := by
        have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (sq_pos_of_pos hH2.a0_pos)
        refine (h1.comp hcs_φ).congr' ?_
        filter_upwards [hcs_φ.eventually_ge_atTop 1] with k hk
        unfold discRadius
        rw [mul_pow, ← Real.rpow_natCast ((cs (φ k)) ^ (1 / 3 : ℝ)) 2,
          ← Real.rpow_mul (by linarith only [hk])]; norm_num
      have hrem_zero : Tendsto (fun k => C0 * Real.exp (-κ * cs (φ k))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => -κ * cs (φ k)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) hcs_φ
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C0
      have hval_lim : Tendsto (fun k =>
          (Ψh (cs (φ k)) (((ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ)).re : ℝ) : ℂ)).re)
          atTop (𝓝 (f (t : ℂ)).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp
          (tlu_univ_tendsto_comp hφ₀_lim (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim)
            (hf_class.1.continuous.continuousAt))
      have hge_neg : ∀ ε' > 0, -ε' ≤ (f (t : ℂ)).re := by
        intro ε' hε'
        refine ge_of_tendsto hval_lim ?_
        filter_upwards [hcs_φ.eventually_ge_atTop (max c0 (max S.cMin 1)),
          hcs_φ.eventually (hxSite ts hne), hcs_φ.eventually hΨ_real,
          hu_lim.eventually (Icc_mem_nhds (by linarith only [] : t - 1 < t) (by linarith only [] : t < t + 1)),
          hrad_φ.eventually_ge_atTop (|t| + 1),
          hrem_zero.eventually (Iio_mem_nhds hε')] with k hck hxs hreal_k hu_box hrad_ge hrem_lt
        have hcMin_k : S.cMin ≤ cs (φ k) := ((le_max_left _ _).trans (le_max_right _ _)).trans hck
        have hc_pos : 0 < cs (φ k) := by
          have h1 : 1 ≤ cs (φ k) := ((le_max_right _ _).trans (le_max_right _ _)).trans hck
          linarith only [h1]
        set uk := (ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ)).re
        have hu_box' : t - 1 ≤ uk ∧ uk ≤ t + 1 := hu_box
        have huk_abs : |uk| ≤ discRadius a0 (cs (φ k)) :=
          (abs_le.mpr ⟨by linarith only [hu_box'.1, neg_abs_le t],
            by linarith only [hu_box'.2, le_abs_self t]⟩).trans hrad_ge
        have huk_eq : ch.uc (cs (φ k)) ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ) = (uk : ℂ) := by
          refine Complex.ext rfl ?_
          unfold FTChart.uc; rw [ch.uInf_ofReal_eq hxs.2.1]; simp
        have hxic_eq : cs (φ k) * (ch.xic (cs (φ k)) (uk : ℂ)).re = xSite ts (cs (φ k)) := by
          have hc23 : (((cs (φ k)) ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos _).ne'
          have hinj : InjOn (ch.uc (cs (φ k))) (ball (S.scale.slope : ℂ) ch.r0) := fun a ha b hb hab =>
            ch.injOn ha hb (mul_left_cancel₀ hc23 hab)
          have h1 : ch.xic (cs (φ k)) (uk : ℂ) = ((xSite ts (cs (φ k)) / cs (φ k) : ℝ) : ℂ) := by
            rw [← huk_eq]; exact hinj.leftInvOn_invFunOn (ch.ofReal_mem_ball hxs.2.1)
          rw [h1, Complex.ofReal_re]; field_simp [hc_pos.ne']
        have hPsiT_nn : 0 ≤ ch.PsiT S (cs (φ k)) (g (cs (φ k))) uk := by
          unfold FTChart.PsiT FoldTipSetting.Psi
          rw [hxic_eq]
          have hM_pos : 0 < S.M (cs (φ k)) (g (cs (φ k))) :=
            S.normPos _ hcMin_k _ _ (hN (φ k) (Nat.le_add_left N _)).2.1
          have hrho_pos : 0 < S.rho (cs (φ k)) (xSite ts (cs (φ k))) := S.rho_pos _ hcMin_k _ hxs.1
          have hev_nn : 0 ≤ S.ev (g (cs (φ k))) (xSite ts (cs (φ k))) := hxs.2.2
          positivity
        have hdiff := (hreal_k uk huk_abs).2
        linarith only [hPsiT_nn, (abs_le.mp hdiff).2, hrem_lt]
      exact le_of_forall_pos_le_add fun ε' hε' => by linarith only [hge_neg ε' hε']
    obtain ⟨hG0, huniq⟩ := (hb_blowup_rigidity D hf_class hnonneg hint_le hneg_half hsites_f).2 hu₁_eq
    obtain ⟨hl1, hmass_lim, hL1_lim⟩ := hEq hG0
    obtain ⟨hf_eq, hf_re_eq⟩ := huniq hl1
    refine ⟨φ, hφ_mono, ?_, ?_, hmass_lim⟩
    · exact hφ₀_lim.congr_right fun z _ => hf_eq z
    · exact hL1_lim.congr fun k => by congr 1; ext u; rw [hf_re_eq u]
  refine ⟨?_, ?_, ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K_set _ hKc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hseq : ∀ n : ℕ, ∃ c ≥ (n : ℝ), ∃ z ∈ K_set, ε ≤ dist (Gnorm z) (Ψh c z) := by
      intro n
      obtain ⟨c, hcn, hbad⟩ := (frequently_atTop.mp hnot) n
      push Not at hbad
      exact ⟨c, hcn, hbad⟩
    choose cs hcs_ge zs hzs hbad using hseq
    obtain ⟨φ, _, hlim_φ, _, _⟩ := hsub_all cs (tendsto_atTop_mono hcs_ge tendsto_natCast_atTop_atTop)
    have hunif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hlim_φ) K_set
      (subset_univ _) hKc
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
    linarith only [hbad (φ N), hN N le_rfl (zs (φ N)) (hzs (φ N))]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hseq : ∀ n : ℕ, ∃ c ≥ (n : ℝ), ε ≤ dist (∫ u : ℝ,
        |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u - D.normG u|) 0 := by
      intro n
      obtain ⟨c, hcn, hbad⟩ := (frequently_atTop.mp hnot) n
      exact ⟨c, hcn, le_of_not_gt hbad⟩
    choose cs hcs_ge hbad using hseq
    obtain ⟨φ, _, _, hL1_φ, _⟩ := hsub_all cs (tendsto_atTop_mono hcs_ge tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hL1_φ ε hε)
    linarith only [hbad (φ N), hN N le_rfl]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hseq : ∀ n : ℕ, ∃ c ≥ (n : ℝ), ε ≤ dist (S.mass c (g c)) 0 := by
      intro n
      obtain ⟨c, hcn, hbad⟩ := (frequently_atTop.mp hnot) n
      exact ⟨c, hcn, le_of_not_gt hbad⟩
    choose cs hcs_ge hbad using hseq
    obtain ⟨φ, _, _, _, hmass_φ⟩ := hsub_all cs (tendsto_atTop_mono hcs_ge tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hmass_φ ε hε)
    linarith only [hbad (φ N), hN N le_rfl]

/-- **Qualitative `(C5d)` profile rigidity (witness-quantified form)** for every `D : ShellHBData`:
along any family `g c` feasible at `T c = ξ_* c - (D.tm / β) c^{1/3} + o(c^{1/3})` and nonnegative
at sites `xSite t c` (`t ∈ D.S \ {D.tm}`) with `u_c(xSite t c / c) → t`:
1. Every `H2` holomorphic envelope witness family `Ψh` (for any constants `C0 > 0`, `κ > 0`)
   converges locally uniformly on `ℂ` to `D.G / ‖D.G‖₁`;
2. `(Icc (-A_c²) (A_c²)).indicator (ch.PsiT S c (g c)) → D.normG` in `L¹(ℝ)`;
3. `S.mass c (g c) → 0`. -/
theorem ft_C5d_qual_any_witness (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {T : ℝ → ℝ} {g : ℝ → S.Comp} (xSite : D.S → ℝ → ℝ)
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_lim : Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop
      (𝓝 (-D.tm / S.scale.beta)))
    (hxSite : ∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop,
      0 < xSite t c ∧ |xSite t c / c - S.scale.slope| < ch.r0 ∧ 0 ≤ S.ev (g c) (xSite t c))
    (hxSite_lim : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ))) :
    (∀ {C0 κ : ℝ} {Ψh : ℝ → ℂ → ℂ}, 0 < C0 → 0 < κ →
      (∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c))) →
      (∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
        (Ψh c (u : ℂ)).im = 0 ∧
        |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) →
      (∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
        ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
          (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) →
      TendstoLocallyUniformlyOn Ψh
        (fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) atTop univ) ∧
    Tendsto (fun c => ∫ u : ℝ,
      |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u - D.normG u|)
      atTop (𝓝 0) ∧
    Tendsto (fun c => S.mass c (g c)) atTop (𝓝 0) := by
  classical
  have htm_neg : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  let K0 : ℝ := -D.tm / S.scale.beta + 1
  have hK0_pos : 0 < K0 := by
    have h1 : 0 < -D.tm := neg_pos.mpr htm_neg; have h2 := S.scale.beta_pos; dsimp only [K0]; positivity
  obtain ⟨C0₁, hC0₁, κ₁, hκ₁, hEnv₁⟩ := hH2.envelope K0 hK0_pos
  have hbelow : ∀ᶠ c in atTop, S.Below c K0 (g c) := by
    filter_upwards [hfeas,
      hT_lim.eventually (Iio_mem_nhds (by dsimp only [K0]; linarith only [] : -D.tm / S.scale.beta < K0)),
      eventually_gt_atTop (0 : ℝ)] with c hc hTlt hc0
    refine ⟨T c, ?_, hc⟩
    have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
    have h1 := (div_lt_iff₀ hc13).mp hTlt
    linarith only [h1]
  -- Extract one default witness from `hEnv₁` to obtain the `L¹` and mass limits
  let Ψh₀ : ℝ → ℂ → ℂ := fun c =>
    if h : c0 ≤ c ∧ S.Below c K0 (g c) then (hEnv₁ c h.1 (g c) h.2).choose else 0
  have hΨh₀ : ∀ c, c0 ≤ c → S.Below c K0 (g c) →
      AnalyticOnNhd ℂ (Ψh₀ c) (closedBall (0 : ℂ) (discRadius a0 c)) ∧
      (∀ u : ℝ, |u| ≤ discRadius a0 c → (Ψh₀ c (u : ℂ)).im = 0 ∧
        |ch.PsiT S c (g c) u - (Ψh₀ c (u : ℂ)).re| ≤ C0₁ * Real.exp (-κ₁ * c)) ∧
      (∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c), ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψh₀ c u‖ ≤ C0₁ * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
          (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) := by
    intro c hc0 hb
    have heq : Ψh₀ c = (hEnv₁ c hc0 (g c) hb).choose := by simp [Ψh₀, hc0, hb]
    rw [heq]; exact (hEnv₁ c hc0 (g c) hb).choose_spec
  have hev_all : ∀ᶠ c in atTop, c0 ≤ c ∧ S.Below c K0 (g c) := (eventually_ge_atTop c0).and hbelow
  obtain ⟨_, hL1, hmass⟩ := ft_C5d_qual D hM hH1 hH2 hK0_pos hC0₁ hκ₁ le_rfl hEnv₁ xSite
    hfeas hT_lim hxSite hxSite_lim
    (hev_all.mono fun c h => (hΨh₀ c h.1 h.2).1)
    (hev_all.mono fun c h => (hΨh₀ c h.1 h.2).2.1)
    (hev_all.mono fun c h => (hΨh₀ c h.1 h.2).2.2)
  refine ⟨?_, hL1, hmass⟩
  intro C0 κ Ψh hC0 hκ hΨ_hol hΨ_real hΨ_bd
  let C0' : ℝ := max C0₁ C0
  let κ' : ℝ := min κ₁ κ
  have hC0' : 0 < C0' := lt_max_of_lt_left hC0₁
  have hκ' : 0 < κ' := lt_min hκ₁ hκ
  have hEnv' : ∀ c : ℝ, c0 ≤ c → ∀ g' : S.Comp, S.Below c K0 g' →
      ch.EnvAt S a0 N0 q ς C0' (C0' * Real.exp (-κ' * c)) c g' := by
    intro c hc0 g' hg'
    have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
    obtain ⟨Ψ, h1, h2, h3⟩ := hEnv₁ c hc0 g' hg'
    have hexp_le : C0₁ * Real.exp (-κ₁ * c) ≤ C0' * Real.exp (-κ' * c) :=
      mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (by nlinarith only [min_le_left κ₁ κ, hc_pos]))
        (Real.exp_nonneg _) hC0'.le
    refine ⟨Ψ, h1, fun u hu => ⟨(h2 u hu).1, (h2 u hu).2.trans hexp_le⟩, fun u hu hcut => ?_⟩
    refine (h3 u hu hcut).trans ?_
    have hnn : 0 ≤ airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q) := by
      have hsq_nn : 0 ≤ (u ^ (1 / 2 : ℂ)).re := airySqrtRe_nonneg u
      have := airyEnv_pos u
      positivity
    have hle : C0₁ ≤ C0' := le_max_left _ _
    nlinarith only [hle, hnn]
  have hΨ_real' : ∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (Ψh c (u : ℂ)).im = 0 ∧
      |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0' * Real.exp (-κ' * c) := by
    filter_upwards [hΨ_real, eventually_ge_atTop (0 : ℝ)] with c hc hc0 u hu
    have hexp_le : C0 * Real.exp (-κ * c) ≤ C0' * Real.exp (-κ' * c) :=
      mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (by nlinarith only [min_le_right κ₁ κ, hc0]))
        (Real.exp_nonneg _) hC0'.le
    exact ⟨(hc u hu).1, (hc u hu).2.trans hexp_le⟩
  have hΨ_bd' : ∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
      ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖Ψh c u‖ ≤ C0' * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q) := by
    filter_upwards [hΨ_bd] with c hc u hu hcut
    refine (hc u hu hcut).trans ?_
    have hnn : 0 ≤ airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q) := by
      have hsq_nn : 0 ≤ (u ^ (1 / 2 : ℂ)).re := airySqrtRe_nonneg u
      have := airyEnv_pos u
      positivity
    have hle : C0 ≤ C0' := le_max_right _ _
    nlinarith only [hle, hnn]
  exact (ft_C5d_qual D hM hH1 hH2 hK0_pos hC0' hκ' le_rfl hEnv' xSite
    hfeas hT_lim hxSite hxSite_lim hΨ_hol hΨ_real' hΨ_bd').1

/-- Combining the `(C5d)` liminf lower bound (`ft_C5d_liminf`) with an upper bound
`T c ≤ ξ_* c - (D.tm / β) c^{1/3} + o(c^{1/3})` yields `(T c - ξ_* c) / c^{1/3} → -D.tm / β`. -/
theorem ft_C5d_T_tendsto_of_upper (D : ShellHBData) {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {T : ℝ → ℝ} {g : ℝ → S.Comp} (xSite : D.S → ℝ → ℝ)
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_upper : ∃ R : ℝ → ℝ, R =o[atTop] (fun c => c ^ (1 / 3 : ℝ)) ∧
      ∀ᶠ c in atTop, T c ≤ S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + R c)
    (hxSite : ∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop,
      0 < xSite t c ∧ |xSite t c / c - S.scale.slope| < ch.r0 ∧ 0 ≤ S.ev (g c) (xSite t c))
    (hxSite_lim : ∀ t : D.S, (t : ℝ) ≠ D.tm →
      Tendsto (fun c => (ch.uc c ((xSite t c / c : ℝ) : ℂ)).re) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop
      (𝓝 (-D.tm / S.scale.beta)) := by
  obtain ⟨R, hR_o, hT_le⟩ := hT_upper
  have hxSite_all : ∀ᶠ c in atTop, ∀ t : D.S, (t : ℝ) ≠ D.tm → 0 ≤ S.ev (g c) (xSite t c) := by
    rw [Filter.eventually_all]
    intro t
    by_cases hne : (t : ℝ) ≠ D.tm
    · filter_upwards [hxSite t hne] with c hc _; exact hc.2.2
    · exact Eventually.of_forall fun _ h => absurd h hne
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow := ft_C5d_liminf D hM hH1 hH2 xSite
    (fun t ht => (hxSite t ht).mono fun _ h => ⟨h.1, h.2.1⟩) hxSite_lim (half_pos hε)
  filter_upwards [hfeas, hlow, hxSite_all, hT_le, hR_o.bound (half_pos hε),
    eventually_ge_atTop (1 : ℝ)] with c hfc hlow_c hsite_c hTle_c hR_c hc1
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hc1]) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc13_pos] at hR_c
  have hge := hlow_c (T c) (g c) hfc hsite_c
  have hlo : -D.tm / S.scale.beta - ε / 2 ≤ (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ) :=
    (le_div_iff₀ hc13_pos).mpr (by linarith only [hge])
  have hhi : (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ) ≤ -D.tm / S.scale.beta + ε / 2 :=
    (div_le_iff₀ hc13_pos).mpr (by
      have heq : (-D.tm / S.scale.beta + ε / 2) * c ^ (1 / 3 : ℝ) =
          -(D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) + (ε / 2) * c ^ (1 / 3 : ℝ) := by ring
      linarith only [hTle_c, (abs_le.mp hR_c).2, heq])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlo, hε], by linarith only [hhi, hε]⟩

/-! ### Corollaries `(C2)`, `(C5a)` (`D = ShellHBData.airy`) -/

private lemma neg_airy_tm_div_beta (sc : FoldTipScale) :
    -ShellHBData.airy.tm / sc.beta = sc.A := by
  unfold FoldTipScale.A
  change -(airyZero 1) / sc.beta = |airyZero 1| / sc.beta
  rw [abs_of_neg (airyZero_neg 1)]

/-- **Conclusion `(C2)` lower bound (`ft:C2`)**: under `FoldTipMeasurable`, `FTH1`, `FTH2`,
for every `ε > 0` and all large `c`, every feasible `(T, g)` obeys `T ≥ ξ_* c + (A - ε) c^{1/3}`. -/
theorem ft_C2_liminf {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in atTop, ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
      S.scale.slope * c + (S.scale.A - ε) * c ^ (1 / 3 : ℝ) ≤ T := by
  have h := ft_C5d_liminf ShellHBData.airy hM hH1 hH2 (fun _ _ => 0)
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne) hε
  rw [neg_airy_tm_div_beta] at h
  exact h.mono fun c hc T g hf => hc T g hf fun t hne => absurd (Finset.mem_singleton.mp t.2) hne

/-- Combining the `(C2)` liminf lower bound (`ft_C2_liminf`) with Paper I's `(C5)` upper-bound
hypothesis `T c ≤ ξ_* c + A c^{1/3} + o(c^{1/3})` yields `(T c - ξ_* c) / c^{1/3} → A`. -/
theorem ft_T_tendsto_of_upper {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {T : ℝ → ℝ} {g : ℝ → S.Comp}
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_upper : ∃ R : ℝ → ℝ, R =o[atTop] (fun c => c ^ (1 / 3 : ℝ)) ∧
      ∀ᶠ c in atTop, T c ≤ S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) + R c) :
    Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop (𝓝 S.scale.A) := by
  have hA := neg_airy_tm_div_beta S.scale
  rw [← hA]
  refine ft_C5d_T_tendsto_of_upper ShellHBData.airy hM hH1 hH2 (fun _ _ => 0) hfeas ?_
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)
  obtain ⟨R, hR_o, hT_le⟩ := hT_upper
  refine ⟨R, hR_o, hT_le.mono fun c hc => ?_⟩
  have heq : -(ShellHBData.airy.tm / S.scale.beta) = S.scale.A := by rw [← hA]; ring
  linarith only [hc, show S.scale.slope * c - (ShellHBData.airy.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) =
    S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) by rw [← heq]; ring]

/-- **Conclusion `(C2)` sharp threshold (`ft:C2`)**: adding `FTH3`,
`(T_c - ξ_* c) / c^{1/3} → A = |a₁| / β` as `c → ∞`. -/
theorem ft_C2_sharp {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (hH3 : FTH3 S) :
    Tendsto (fun c => (S.threshold c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop (𝓝 S.scale.A) := by
  obtain ⟨R, hR_o, hR_ex⟩ := hH3.attain
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR_small : ∀ᶠ c in atTop, |R c| ≤ (ε / 2) * c ^ (1 / 3 : ℝ) := by
    have h1 := hR_o.bound (by linarith only [hε] : 0 < ε / 2)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with c hc hc1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hc1]) _)] at hc
    exact hc
  filter_upwards [ft_C2_liminf hM hH1 hH2 (by linarith only [hε] : 0 < ε / 2),
    hR_ex, hR_small, eventually_ge_atTop (1 : ℝ)] with c hlow ⟨g0, hg0⟩ hR_le hc1
  have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hc1]) _
  have hne : ({T : ℝ | ∃ g : S.Comp, S.feasible c T g}).Nonempty := ⟨_, g0, hg0⟩
  have hbdd : BddBelow {T : ℝ | ∃ g : S.Comp, S.feasible c T g} :=
    ⟨S.scale.slope * c + (S.scale.A - ε / 2) * c ^ (1 / 3 : ℝ), fun T ⟨g, hf⟩ => hlow T g hf⟩
  have hT_ge : S.scale.slope * c + (S.scale.A - ε / 2) * c ^ (1 / 3 : ℝ) ≤ S.threshold c :=
    le_csInf hne fun T ⟨g, hf⟩ => hlow T g hf
  have hT_le : S.threshold c ≤ S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) + R c :=
    csInf_le hbdd ⟨g0, hg0⟩
  rw [Real.dist_eq, abs_lt]
  have hlo : S.scale.A - ε / 2 ≤ (S.threshold c - S.scale.slope * c) / c ^ (1 / 3 : ℝ) :=
    (le_div_iff₀ hc13_pos).mpr (by linarith only [hT_ge])
  have hhi : (S.threshold c - S.scale.slope * c) / c ^ (1 / 3 : ℝ) ≤ S.scale.A + ε / 2 :=
    (div_le_iff₀ hc13_pos).mpr (by linarith only [hT_le, (abs_le.mp hR_le).2])
  exact ⟨by linarith only [hlo, hε], by linarith only [hhi, hε]⟩

/-- **Conclusion `(C5a)` (`ft:C5a`)**: along any attaining family
`S.feasible c (T c) (g c)` with `(T c - ξ_* c) / c^{1/3} → A`, the holomorphic witnesses `Ψh c`
converge locally uniformly on `ℂ` to `G_Ai / ‖G_Ai‖₁`, `(Icc (-A_c²) (A_c²)).indicator (ch.PsiT ...)`
converges in `L¹(ℝ)` to `ShellHBData.airy.normG`, and `S.mass c (g c) → 0`. -/
theorem ft_C4_C5a {S : FoldTipSetting} {ch : FTChart S.scale} {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ}
    {δ : ℝ → ℝ → ℝ} (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {K C0 κ : ℝ} (hK : 0 < K) (hC0 : 0 < C0) (hκ : 0 < κ) (hK_ge : S.scale.A + 1 ≤ K)
    (hEnv : ∀ c : ℝ, c0 ≤ c → ∀ g : S.Comp, S.Below c K g →
      ch.EnvAt S a0 N0 q ς C0 (C0 * Real.exp (-κ * c)) c g)
    {T : ℝ → ℝ} {g : ℝ → S.Comp} {Ψh : ℝ → ℂ → ℂ}
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_lim : Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop (𝓝 S.scale.A))
    (hΨ_hol : ∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c)))
    (hΨ_real : ∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
      (Ψh c (u : ℂ)).im = 0 ∧
      |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c))
    (hΨ_bd : ∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
      ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
        (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) :
    TendstoLocallyUniformlyOn Ψh
        (fun z => airyExtremal z / ((∫ x : ℝ, ‖airyExtremal (x : ℂ)‖ : ℝ) : ℂ)) atTop univ ∧
    Tendsto (fun c => ∫ u : ℝ,
      |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u -
        ShellHBData.airy.normG u|) atTop (𝓝 0) ∧
    Tendsto (fun c => S.mass c (g c)) atTop (𝓝 0) :=
  ft_C5d_qual ShellHBData.airy hM hH1 hH2 hK hC0 hκ (by rwa [neg_airy_tm_div_beta]) hEnv
    (fun _ _ => 0) hfeas (by rwa [neg_airy_tm_div_beta])
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)
    hΨ_hol hΨ_real hΨ_bd

/-- **Conclusion `(C5a)` (`ft:C5a`) under Paper I's upper-bound hypothesis
`T c ≤ ξ_* c + A c^{1/3} + o(c^{1/3})`** (via the `(C2)` liminf `ft_C2_liminf`):
along any family `S.feasible c (T c) (g c)` with `T c ≤ ξ_* c + A c^{1/3} + R c` and
`R =o[atTop] (c^{1/3})`, every `H2` holomorphic envelope witness family `Ψh` converges locally
uniformly on `ℂ` to `G_Ai / ‖G_Ai‖₁`, `(Icc (-A_c²) (A_c²)).indicator (ch.PsiT S c (g c))`
converges in `L¹(ℝ)` to `ShellHBData.airy.normG`, and `S.mass c (g c) → 0`. -/
theorem ft_C5a_of_upper {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {T : ℝ → ℝ} {g : ℝ → S.Comp}
    (hfeas : ∀ᶠ c in atTop, S.feasible c (T c) (g c))
    (hT_upper : ∃ R : ℝ → ℝ, R =o[atTop] (fun c => c ^ (1 / 3 : ℝ)) ∧
      ∀ᶠ c in atTop, T c ≤ S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) + R c) :
    (∀ {C0 κ : ℝ} {Ψh : ℝ → ℂ → ℂ}, 0 < C0 → 0 < κ →
      (∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c))) →
      (∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
        (Ψh c (u : ℂ)).im = 0 ∧
        |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) →
      (∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
        ¬ (u.im = 0 ∧ u.re ≤ 0) →
        ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
          (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) →
      TendstoLocallyUniformlyOn Ψh
        (fun z => airyExtremal z / ((∫ x : ℝ, ‖airyExtremal (x : ℂ)‖ : ℝ) : ℂ)) atTop univ) ∧
    Tendsto (fun c => ∫ u : ℝ,
      |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u -
        ShellHBData.airy.normG u|) atTop (𝓝 0) ∧
    Tendsto (fun c => S.mass c (g c)) atTop (𝓝 0) := by
  have hT_lim := ft_T_tendsto_of_upper hM hH1 hH2 hfeas hT_upper
  exact ft_C5d_qual_any_witness ShellHBData.airy hM hH1 hH2 (fun _ _ => 0) hfeas
    (by rwa [neg_airy_tm_div_beta])
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)
    (fun t hne => absurd (Finset.mem_singleton.mp t.2) hne)

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_liminf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_liminf

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_qual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_qual

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5d_qual_any_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5d_qual_any_witness

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C2_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C2_sharp

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C4_C5a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C4_C5a

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5a_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5a_of_upper

end FormalResearch.ModularBootstrap.FoldTip
