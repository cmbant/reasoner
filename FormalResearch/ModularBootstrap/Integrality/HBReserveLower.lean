module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveLowerAt
public import FormalResearch.ModularBootstrap.Integrality.HBTerminalMass

/-!
# `int:hb-reserve`(a): the lower reserve bound, sequence form

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`)(a), at a general strict Hermite-Biehler datum `D : ShellHBData`
and `CommonSource` `C`, with prescribed sites `F : HBSiteFamily D` and `B(c) = F.B C c`: along `c_n → ∞`, `0 < η_n ≤ o(c_n^{1/3})`,
slack-feasible tests `g_n` (slack `s_n → 0`, `g_n ≥ 0` on `[B_n - η_n, ∞)` and at the prescribed sites),

  `M[g_n]⁻¹ ∫_0^∞ g_n V ≥ (1 - ε) κ_N^res c_n^{-1/3} η_n`  for large `n`.

* `HBGood`, `hbGood_eventually`, `attainSeq`: the attaining crossing measures at `B(c_n)` as a `SrcHBSequence`.
* `hb_core_lower`: the terminal-atom argument (window slope of `bl:norm`(b) at `t_m`, vague terminal mass of
  `src_hb_vagueLimit`, `hb_lower_at`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Mixtures ConcreteBootstrap FixedWeightTip FixedWeightBand
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity

/-- Large-charge good data at `c`: positivity, the floor, positive sites, `B(c) > 0` and an attaining measure. -/
def HBGood (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) (c : ℝ) : Prop :=
  0 < c ∧ 12 * C.a₀ ≤ c ∧ (∀ z ∈ D.S, z ≠ D.tm → 0 < F.s c z) ∧ 0 < F.B C c ∧
    ∃ meas : SourceCrossingMeasure C.src (c / 12),
      meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0

lemma hbGood_eventually (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, HBGood C D F c := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀), F.eventually_pos,
    src_hb_attained C D F] with c h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4.1, h4.2.1⟩

/-- The attaining crossing measures at `B(c_n)`, as a `SrcHBSequence`. -/
noncomputable def attainSeq (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hgood : ∀ n, HBGood C D F (c n)) : SrcHBSequence C D where
  c := c
  meas := fun n => (hgood n).2.2.2.2.choose
  s := fun n z => F.s (c n) z
  τ := fun n => F.B C (c n)
  tendsto_c := hc
  c_pos := fun n => (hgood n).1
  shift_le := fun n => (hgood n).2.1
  s_pos := fun n => (hgood n).2.2.1
  τ_pos := fun n => (hgood n).2.2.2.1
  supp := fun n => (hgood n).2.2.2.2.choose_spec
  s_asymp := fun z hz hzt ε' hε' => hc.eventually (F.s_asymp z hz hzt ε' hε')
  τ_lower := fun _ hε' => hc.eventually (src_hb_lower_threshold C D F hε')

/-- The prescribed sites tend to the nodes in the Airy coordinate. -/
lemma hb_nodes_tendsto (D : ShellHBData) (F : HBSiteFamily D) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hcpos : ∀ n, 0 < c n) {z : ℝ} (hz : z ∈ D.S) (hzt : z ≠ D.tm) :
    Tendsto (fun n => uAiry (c n) (F.s (c n) z)) atTop (𝓝 z) := by
  have h := tendsto_uAiry_of_asymp (t := fun n => F.s (c n) z) hc hcpos
    (fun ε' hε' => hc.eventually (F.s_asymp z hz hzt ε' hε'))
  have e : -(-cStar * z) / cStar = z := by have := cStar_pos; field_simp
  rwa [e] at h

/-- `u_c(B(c)) → t_m`. -/
lemma hb_uAiry_B_tendsto (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hcpos : ∀ n, 0 < c n) :
    Tendsto (fun n => uAiry (c n) (F.B C (c n))) atTop (𝓝 D.tm) := by
  have h := tendsto_uAiry_of_asymp (A := -cStar * D.tm) (t := fun n => F.B C (c n)) hc hcpos (fun ε hε => by
    filter_upwards [hc.eventually (src_hb_threshold C D F hε)] with n hn
    obtain ⟨h1, h2⟩ := hn
    unfold levelTime at h1 h2 ⊢
    rw [abs_le]
    constructor <;> nlinarith [h1, h2])
  have e : -(-cStar * D.tm) / cStar = D.tm := by have := cStar_pos; field_simp
  rwa [e] at h

/-- The `s`-threshold bound for thresholds below `B(c_n)`. -/
lemma hb_hup (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {T : ℕ → ℝ} (hT : ∀ n, T n ≤ F.B C (c n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (T n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ -cStar * D.tm + ε := by
  intro ε hε
  filter_upwards [hc.eventually (src_hb_threshold C D F hε), hc.eventually_gt_atTop 0] with n hn hc0
  have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  rw [div_le_iff₀ hp]
  have := hn.2
  unfold levelTime at this
  linarith [hT n]

/-- The final real-number step of `hb_core_lower`. -/
lemma hb_final_alg {ε δ ω a η X ε₁ cS p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : δ = ε / 8)
    (hε₁ : ε₁ = ω * ε / 4) (hω : 0 < ω) (ha : 0 < a) (hη : 0 < η) (hcS : 0 < cS) (hp : 0 < p)
    (hlow : (1 - δ) ^ 2 * a * (ω - ε₁) * η ≤ (1 + δ) * (cS * p) * X) :
    (1 - ε) * (ω * a / cS) * p⁻¹ * η ≤ X := by
  have hcoef : (1 - ε) * (1 + δ) ≤ (1 - δ) ^ 2 * (1 - ε / 4) := by
    rw [hδ]
    nlinarith [mul_pos hε0 hε0, mul_pos (mul_pos hε0 hε0) (sub_pos.2 hε1)]
  have hδp : 0 < 1 + δ := by rw [hδ]; linarith
  have h1 : (1 - ε) * ω * a * η * (1 + δ) ≤ (1 - δ) ^ 2 * a * (ω - ε₁) * η := by
    have : ω - ε₁ = ω * (1 - ε / 4) := by rw [hε₁]; ring
    rw [this]
    have h2 := mul_le_mul_of_nonneg_left hcoef (mul_nonneg (mul_nonneg hω.le ha.le) hη.le)
    calc (1 - ε) * ω * a * η * (1 + δ) = (ω * a * η) * ((1 - ε) * (1 + δ)) := by ring
      _ ≤ (ω * a * η) * ((1 - δ) ^ 2 * (1 - ε / 4)) := h2
      _ = (1 - δ) ^ 2 * a * (ω * (1 - ε / 4)) * η := by ring
  have h3 : (1 - ε) * ω * a * η * (1 + δ) ≤ (cS * p * X) * (1 + δ) := by
    calc (1 - ε) * ω * a * η * (1 + δ) ≤ (1 + δ) * (cS * p) * X := h1.trans hlow
      _ = (cS * p * X) * (1 + δ) := by ring
  have h4 : (1 - ε) * ω * a * η ≤ cS * p * X := (mul_le_mul_iff_left₀ hδp).1 h3
  have hcp : 0 < cS * p := mul_pos hcS hp
  rw [show (1 - ε) * (ω * a / cS) * p⁻¹ * η = ((1 - ε) * ω * a * η) / (cS * p) by field_simp,
    div_le_iff₀ hcp]
  linarith

/-- **Lower reserve, sequence form** (`int:hb-reserve`(a)). -/
theorem hb_core_lower (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    {c η s : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc : Tendsto c atTop atTop) (hgood : ∀ n, HBGood C D F (c n))
    (hη0 : ∀ n, 0 < η n) (_hηo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, η n ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, 0 ≤ s n)
    (hsf : ∀ n, C.src.IsSlackFeasible (c n / 12) (F.B C (c n) - η n) (s n) (g n))
    (hsites : ∀ n, ∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g n (F.s (c n) z))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n in atTop, (1 - ε) * hbKappa D * (c n) ^ (-(1 / 3 : ℝ)) * η n ≤
      (C.src.cardyNorm (c n / 12) (g n))⁻¹ * ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c n / 12) t := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  set H := shellHBToHermiteBiehlerData D with hH
  have hcpos : ∀ n, 0 < c n := fun n => (hgood n).1
  set T : ℕ → ℝ := fun n => F.B C (c n) - η n with hT
  have hTB : ∀ n, T n ≤ F.B C (c n) := fun n => by simp only [hT]; linarith [hη0 n]
  have hup := hb_hup C D F hc hTB
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨-cStar * D.tm + 1, hup 1 one_pos⟩
  have hnodes : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (F.s (c n) i.1)) atTop (𝓝 i.1) :=
    fun i => hb_nodes_tendsto D F hc hcpos i.2.1 i.2.2
  have hgn : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 ≤ g n (F.s (c n) i.1) :=
    fun i => Eventually.of_forall fun n => hsites n i.1 i.2.1 i.2.2
  have hsf' : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (T n) (s n) (g n) :=
    Eventually.of_forall hsf
  obtain ⟨huT, hwin⟩ := hb_window_slope C Q D (T := T) (g := g) hc hs (Eventually.of_forall hs0)
    hsf' hS (s := fun i n => F.s (c n) i.1) hnodes hgn hup
  have huB := hb_uAiry_B_tendsto C D F hc hcpos
  -- constants
  set ω : ℝ := hbQuadWeight D D.tm with hω
  have hω_pos : 0 < ω := hbQuadWeight_pos_of_mem D D.tm_mem
  set a : ℝ := hbSlope D with ha
  have ha_pos : 0 < a := hbSlope_pos D
  set δ : ℝ := ε / 8 with hδ
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by rw [hδ]; linarith
  set ε₁ : ℝ := ω * ε / 4 with hε₁
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le : ε₁ ≤ ω := by rw [hε₁]; nlinarith
  obtain ⟨ρ, hρ, hev_win⟩ := hwin δ hδ_pos
  -- vague limit and terminal mass
  let S := attainSeq C D F hc hgood
  have hv := src_hb_vagueLimit C D S
  obtain ⟨r, hr, hiso, hmass⟩ := hb_terminal_mass hv
  set δ₀ : ℝ := min (r / 2) (min (ρ / 2) 1) with hδ₀
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hδ₀_r : δ₀ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ₀_ρ : 2 * δ₀ ≤ ρ := by
    have := (min_le_right (r / 2) (min (ρ / 2) 1)).trans (min_le_left (ρ / 2) 1)
    linarith [this]
  have hδ₀_1 : δ₀ ≤ 1 := (min_le_right (r / 2) (min (ρ / 2) 1)).trans (min_le_right _ _)
  have hδ₀_r2 : 2 * δ₀ ≤ r := by
    have := min_le_left (r / 2) (min (ρ / 2) 1)
    linarith
  -- chart facts, uniform in `c`
  set M0 : ℝ := |D.tm| + 1 with hM0
  have hM0_nn : 0 ≤ M0 := by positivity
  obtain ⟨C_ut, c_ut, hCut_nn, -, hC_ut⟩ := chartUT_sub_uAiry_err hM0_nn
  have hac : ∀ᶠ c' : ℝ in atTop, M0 + 1 ≤ virasoroAC c' ^ 2 := by
    have h1 : Tendsto (fun c : ℝ => virasoroAC c ^ 2) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (mul_pos two_pos (pow_pos virasoroBV_pos 2))).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc; rw [virasoroAC_sq c hc])
    exact h1.eventually_ge_atTop _
  have hsmall : ∀ᶠ c' : ℝ in atTop, C_ut * c' ^ (-(2 / 3 : ℝ)) ≤ δ₀ := by
    have ht : Tendsto (fun c' : ℝ => C_ut * c' ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul C_ut
    exact ht.eventually (ge_mem_nhds hδ₀_pos)
  have hjac := jacRatio_tendsto_one M0 hM0_nn δ hδ_pos
  have heta := chart_eta_bounds hM0_nn hδ_pos
  have hpos_T : ∀ᶠ n in atTop, 0 < T n := eventually_pos_of_uAiry_tendsto hc huT
  have huTc : Tendsto (fun n => chartUT (c n) (T n)) atTop (𝓝 D.tm) :=
    chartUT_tendsto_of_uAiry hc hpos_T huT
  have huBc : Tendsto (fun n => chartUT (c n) (F.B C (c n))) atTop (𝓝 D.tm) :=
    chartUT_tendsto_of_uAiry hc (Eventually.of_forall fun n => (hgood n).2.2.2.1) huB
  have hsite_ev : ∀ᶠ n in atTop, ∀ z ∈ D.S, z ≠ D.tm →
      |uAiry (c n) (F.s (c n) z) - z| < r / 2 := by
    rw [Filter.eventually_all_finset]
    intro z hz
    by_cases hzt : z = D.tm
    · exact Eventually.of_forall fun n h => absurd hzt h
    · filter_upwards [(Metric.tendsto_nhds.1 (hb_nodes_tendsto D F hc hcpos hz hzt)) (r / 2)
        (by positivity)] with n hn _
      simpa [Real.dist_eq] using hn
  have hmass_ev := hmass δ₀ hδ₀_pos hδ₀_r ε₁ hε₁_pos
  have huT_ball : ∀ᶠ n in atTop, chartUT (c n) (T n) ∈ Icc (D.tm - ρ) (D.tm + ρ) :=
    huTc.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have huB_ball : ∀ᶠ n in atTop, chartUT (c n) (F.B C (c n)) ∈ Icc (D.tm - ρ) (D.tm + ρ) :=
    huBc.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have huT_bd : ∀ᶠ n in atTop, |uAiry (c n) (T n)| ≤ M0 := by
    filter_upwards [huT.eventually (Metric.ball_mem_nhds D.tm one_pos)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    rw [abs_le]; constructor <;> linarith [neg_abs_le D.tm, le_abs_self D.tm]
  have huB_bd : ∀ᶠ n in atTop, |uAiry (c n) (F.B C (c n))| ≤ M0 := by
    filter_upwards [huB.eventually (Metric.ball_mem_nhds D.tm one_pos)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    rw [abs_le]; constructor <;> linarith [neg_abs_le D.tm, le_abs_self D.tm]
  filter_upwards [hc.eventually_ge_atTop c_ut, hc.eventually hac, hc.eventually hsmall,
    hc.eventually hjac, hc.eventually heta, hpos_T, hev_win, hsite_ev, hmass_ev, huT_ball, huB_ball,
    huT_bd, huB_bd] with n hcut hacn hsmn hjn hetan hTpos hwin_n hsite hmass_n huTb huBb huTbd huBbd
  obtain ⟨hslope_n, hsign_n⟩ := hwin_n
  have hc0 := hcpos n
  have hc12 := (hgood n).2.1
  have hBpos := (hgood n).2.2.2.1
  have hTB_n : T n ≤ F.B C (c n) := hTB n
  obtain ⟨huB_mem, hBΔ, -⟩ := hC_ut hcut hBpos huBbd
  have hBvir : |chartUT (c n) (F.B C (c n))| ≤ virasoroAC (c n) ^ 2 := huB_mem.trans (by linarith)
  obtain ⟨hord, -, hηle⟩ := hetan (T n) (F.B C (c n)) hTpos hTB_n huTbd huBbd
  have hηeq : F.B C (c n) - T n = η n := by simp only [hT]; ring
  have hfinS : S.μ n (Ioo (D.tm - δ₀) (D.tm + δ₀)) < ⊤ :=
    lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top
  have hlow := hb_lower_at C hc0 hc12 (S.meas n) (F := hbSiteSet D (F.s (c n)))
    (B := F.B C (c n)) (T := T n) (S.supp n) (hsf n).1 (hsf n).2.1
    (fun t ht => by
      obtain ⟨z, ⟨hz, hzt⟩, rfl⟩ := ht
      exact hsites n z hz hzt)
    (fun t ht => (hsf n).2.2.2 t ht) hTB_n hδ_pos hδ_lt ha_pos
    (fun x hx y hy hxy => (hslope_n x hx y hy hxy).2) hsign_n huTb huBb hBvir hBΔ
    hηle hord
    (fun t htB ht0 htA => by
      have htA' := htA
      rw [mem_Ioo] at htA'
      have hut : |uAiry (c n) t| ≤ M0 := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le D.tm, le_abs_self D.tm, htA'.1, htA'.2]
      obtain ⟨hmem, hΔt, herr⟩ := hC_ut hcut ht0 hut
      have hjt := hjn t ht0 hut
      refine ⟨⟨?_, ?_⟩, hmem.trans (by linarith), hΔt, ?_⟩
      · linarith [htA'.1, abs_le.1 (herr.trans hsmn)]
      · linarith [htA'.2, abs_le.1 (herr.trans hsmn)]
      · linarith [(abs_le.1 hjt).1])
    (fun z hz => by
      obtain ⟨z', ⟨hz', hzt'⟩, rfl⟩ := hz
      intro hmem
      have hn' := hsite z' hz' hzt'
      have hiso' := not_mem_isolating_of_mem_S D hiso hz' hzt'
      rw [mem_Ioo] at hmem hiso'
      rw [abs_lt] at hn'
      apply hiso'
      constructor <;> linarith [hmem.1, hmem.2, hn'.1, hn'.2])
    hmass_n.1 hfinS hε₁_le
  rw [hηeq] at hlow
  -- the final algebra
  have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hnegpow : (c n) ^ (-(1 / 3 : ℝ)) = ((c n) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [Real.rpow_neg hc0.le, one_div]
  rw [show hbKappa D = ω * a / cStar from rfl, hnegpow]
  exact hb_final_alg hε0 hε1 hδ hε₁ hω_pos ha_pos (hη0 n) cStar_pos hp hlow

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_core_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_core_lower

end FormalResearch.ModularBootstrap.Integrality
