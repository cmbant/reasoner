module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveUpper

/-!
# `int:hb-reserve`: the matching upper bound on the maximal reserve (general `m₀`)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), "Matching upper bounds", direct proof: pair the exact
extremal `g_*` with an arbitrary reserve crossing measure.

* `hb_upper_delta`: choice of the small parameter `δ` of the final inequality.
* `int_hb_reserve_upper`: uniformly for `0 < η ≤ H(c)`, every crossing measure on `F ∪ [B - η, ∞)` of ray
  reserve `R` has `R ≤ (κ_N^res / p_N + ε) c^{-1/3} η`.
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

/-- Choice of `δ`: `(1+δ)²/(1-δ) · (κ + e) < κ + ε p` for `e = ε p / 4`. -/
lemma hb_upper_delta {κ p ε : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (1 + δ) ^ 2 / (1 - δ) * (κ + ε * p / 4) < κ + ε * p := by
  set e : ℝ := ε * p / 4 with he
  have he0 : 0 < e := by positivity
  set δ : ℝ := min (1 / 4) (3 * ε * p / (64 * (κ + e))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ 3 * ε * p / (64 * (κ + e)) := min_le_right _ _
  refine ⟨δ, hδ0, by linarith, ?_⟩
  have hκe : 0 < κ + e := by positivity
  have hδ3 : δ * (64 * (κ + e)) ≤ 3 * ε * p := (le_div_iff₀ (by positivity)).1 hδ2
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  have : (1 + δ) ^ 2 ≤ (1 + 8 * δ) * (1 - δ) := by nlinarith
  calc (1 + δ) ^ 2 * (κ + e) ≤ (1 + 8 * δ) * (1 - δ) * (κ + e) :=
        mul_le_mul_of_nonneg_right this hκe.le
    _ < (κ + ε * p) * (1 - δ) := by
        have h1 : (1 + 8 * δ) * (κ + e) < κ + ε * p := by
          nlinarith [hδ3]
        nlinarith

/-- Real-number step of the upper bound. -/
lemma hb_upper_alg {Z P R x η cp cS a ω ε₁ δ μ κ e : ℝ} (hcp : 0 < cp) (hcS : 0 < cS) (ha : 0 < a)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hx : x = cp⁻¹ * η) (hP : 0 < P) (hbig : Z * x < R)
    (hmain : R * P ≤ ((1 + δ) ^ 2 * a * (η / ((1 - δ) * (cS * cp)))) * μ) (hμ : μ ≤ ω + ε₁)
    (hκ : κ = ω * a / cS) (he : ε₁ = e * cS / a) :
    Z * P ≤ (1 + δ) ^ 2 / (1 - δ) * (κ + e) := by
  have hδ' : 0 < 1 - δ := by linarith
  have hY : 0 ≤ (1 + δ) ^ 2 * a * (η / ((1 - δ) * (cS * cp))) := by positivity
  have h1 : Z * x * P ≤ R * P := mul_le_mul_of_nonneg_right hbig.le hP.le
  have h2 : R * P ≤ ((1 + δ) ^ 2 * a * (η / ((1 - δ) * (cS * cp)))) * (ω + ε₁) :=
    hmain.trans (mul_le_mul_of_nonneg_left hμ hY)
  have hRHS : ((1 + δ) ^ 2 * a * (η / ((1 - δ) * (cS * cp)))) * (ω + ε₁) =
      (1 + δ) ^ 2 / (1 - δ) * (κ + e) * (cp⁻¹ * η) := by
    rw [hκ, he]
    field_simp
  have h3 : Z * P * (cp⁻¹ * η) ≤ (1 + δ) ^ 2 / (1 - δ) * (κ + e) * (cp⁻¹ * η) := by
    rw [← hRHS]
    calc Z * P * (cp⁻¹ * η) = Z * x * P := by rw [hx]; ring
      _ ≤ _ := h1.trans h2
  have hpos : 0 < cp⁻¹ * η := by positivity
  exact le_of_mul_le_mul_right h3 hpos

/-- **Matching upper bound on the maximal reserve** (`integrality.tex`, Theorem INT-2HB
(`int:hb-reserve`), second line of `int:hb-res-sharp`, upper half; source `CommonSource` `C`, strict HB datum `D`):
for `ε > 0` and `H = o(c^{1/3})`, for all large `c` and `0 < η ≤ H c`, every crossing measure on
`{prescribed sites} ∪ [B(c) - η, ∞)` with ray reserve `R` (`R ρ dt ≤ ν` on `[B(c)-η, ∞)`) satisfies
`R ≤ (κ_N^res / p_N + ε) c^{-1/3} η`. -/
theorem int_hb_reserve_upper (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) {H : ℝ → ℝ} (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ R : ℝ, 0 ≤ R →
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 →
        ENNReal.ofReal R • sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν →
        R ≤ (hbKappa D / hbPN D + ε) * (c ^ (-(1 / 3 : ℝ)) * η) := by
  by_contra hne
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hex : ∀ k : ℕ, ∃ c : ℝ, (k : ℝ) ≤ c ∧ HBGood C D F c ∧ (∀ η : ℝ, η ≤ H c → 0 < F.B C c - η) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ H c ∧ ∃ R : ℝ, 0 ≤ R ∧
        ∃ meas : SourceCrossingMeasure C.src (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 ∧
          ENNReal.ofReal R • sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν ∧
          (hbKappa D / hbPN D + ε) * (c ^ (-(1 / 3 : ℝ)) * η) < R := by
    intro k
    have h1 : ∃ᶠ c : ℝ in atTop, ¬ (∀ η : ℝ, 0 < η → η ≤ H c → ∀ R : ℝ, 0 ≤ R →
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 →
        ENNReal.ofReal R • sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν →
        R ≤ (hbKappa D / hbPN D + ε) * (c ^ (-(1 / 3 : ℝ)) * η)) :=
      fun h => hne (h.mono fun c hc => not_not.1 hc)
    obtain ⟨c, hc1, hc2, hc3⟩ := (h1.and_eventually (((hbGood_eventually C D F).and
      (eventually_ge_atTop (k : ℝ))).and (eventually_B_sub_pos C D F hHo))).exists
    refine ⟨c, hc2.2, hc2.1, hc3, ?_⟩
    simp only [not_forall, not_le] at hc1
    obtain ⟨η, h0, h1, R, h2, meas, h3, h4, h5⟩ := hc1
    exact ⟨η, h0, h1, R, h2, meas, h3, h4, h5⟩
  choose c hck hgood hBpos hviol using hex
  choose η hη0 hηH R hR0 ν hsupp hray hbig using hviol
  have hc : Tendsto c atTop atTop := tendsto_atTop_mono hck tendsto_natCast_atTop_atTop
  have hcpos : ∀ n, 0 < c n := fun n => (hgood n).1
  have hηo : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, η n ≤ ε' * (c n) ^ ((1 : ℝ) / 3) := fun ε' hε' => by
    filter_upwards [hc.eventually (eventually_H_le hHo hε')] with n hn
    exact (hηH n).trans hn
  have hgs := fun n => hb_gstar C D F (hgood n)
  choose g hg hM hvac hgnn hgB using hgs
  set T : ℕ → ℝ := fun n => F.B C (c n) - η n with hT
  have hTpos : ∀ n, 0 < T n := fun n => hBpos n (η n) (hηH n)
  have hTB : ∀ n, T n ≤ F.B C (c n) := fun n => by simp only [hT]; linarith [hη0 n]
  have hup := hb_hup C D F hc (T := fun n => F.B C (c n)) (fun n => le_rfl)
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop,
      (F.B C (c n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨-cStar * D.tm + 1, hup 1 one_pos⟩
  have hnodes : ∀ i : HbNodes (shellHBToHermiteBiehlerData D),
      Tendsto (fun n => uAiry (c n) (F.s (c n) i.1)) atTop (𝓝 i.1) :=
    fun i => hb_nodes_tendsto D F hc hcpos i.2.1 i.2.2
  have hgn : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ᶠ n in atTop, 0 ≤ g n (F.s (c n) i.1) :=
    fun i => Eventually.of_forall fun n => hgnn n _ (Or.inl ⟨i.1, ⟨i.2.1, i.2.2⟩, rfl⟩)
  have hI0 : ∀ n, ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c n / 12) t = 0 := fun n => by
    have := hvac n
    unfold ShiftSource.gVac at this
    nlinarith [Real.pi_pos]
  have hsf : ∀ n, C.src.IsSlackFeasible (c n / 12) (F.B C (c n)) 0 (g n) := fun n =>
    ⟨hg n, by rw [hM n]; exact one_pos, by rw [hI0 n]; simp, fun t ht => hgnn n t (Or.inr ht)⟩
  obtain ⟨huB, hwin⟩ := hb_window_slope C Q D (T := fun n => F.B C (c n)) (g := g) (η := fun _ => 0)
    hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall hsf) hS
    (s := fun i n => F.s (c n) i.1) hnodes hgn hup
  have hPlim := hb_P_limit C Q D (T := fun n => F.B C (c n)) (η := fun _ => 0) (g := g)
    hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall hsf) hS
    (s := fun i n => F.s (c n) i.1) hnodes hgn hup
  have hPlim' : Tendsto (fun n => ∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t) atTop
      (𝓝 (hbPN D)) := by
    simpa only [hM, inv_one, one_mul] using hPlim
  have huT := hb_uAiry_T_tendsto C D F hc hcpos (fun n => (hη0 n).le) hηo
  -- constants
  set ω : ℝ := hbQuadWeight D D.tm with hω
  have hω_pos : 0 < ω := hbQuadWeight_pos_of_mem D D.tm_mem
  set a : ℝ := hbSlope D with ha
  have ha_pos : 0 < a := hbSlope_pos D
  set pN : ℝ := hbPN D with hpNdef
  have hpN : 0 < pN := hbPN_pos D
  set κ : ℝ := hbKappa D with hκdef
  have hκpos : 0 < κ := hbKappa_pos D
  have hκeq : κ = ω * a / cStar := rfl
  obtain ⟨δ, hδ0, hδhalf, hδq⟩ := hb_upper_delta hκpos hpN hε0
  have hδ_lt : δ < 1 := by linarith
  set e : ℝ := ε * pN / 4 with he
  have he0 : 0 < e := by positivity
  set ε₁ : ℝ := e * cStar / a with hε₁
  have hε₁_pos : 0 < ε₁ := by have := cStar_pos; positivity
  obtain ⟨ρ, hρ, hev_win⟩ := hwin δ hδ0
  -- the crossing measures as a Hermite-Biehler sequence
  let S : SrcHBSequence C D :=
    { c := c
      meas := ν
      s := fun n z => F.s (c n) z
      τ := T
      tendsto_c := hc
      c_pos := hcpos
      shift_le := fun n => (hgood n).2.1
      s_pos := fun n => (hgood n).2.2.1
      τ_pos := hTpos
      supp := hsupp
      s_asymp := fun z hz hzt ε' hε' => hc.eventually (F.s_asymp z hz hzt ε' hε')
      τ_lower := fun ε' hε' => by
        filter_upwards [hc.eventually (src_hb_threshold C D F (half_pos hε')), hηo (ε' / 2) (half_pos hε')]
          with n hn hηn
        have h1 := hn.1
        unfold levelTime at h1 ⊢
        simp only [hT]
        nlinarith [h1, hηn] }
  have hv := src_hb_vagueLimit C D S
  obtain ⟨r, hr, hiso, hmass⟩ := hb_terminal_mass hv
  set δ₀ : ℝ := min (r / 2) (min (ρ / 2) 1) with hδ₀
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hδ₀_r : δ₀ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ₀_ρ : 2 * δ₀ ≤ ρ := by
    have := (min_le_right (r / 2) (min (ρ / 2) 1)).trans (min_le_left (ρ / 2) 1)
    linarith [this]
  have hδ₀_1 : δ₀ ≤ 1 := (min_le_right (r / 2) (min (ρ / 2) 1)).trans (min_le_right _ _)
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
  have hjac := jacRatio_tendsto_one M0 hM0_nn δ hδ0
  have heta := chart_eta_bounds hM0_nn hδ0
  have huTc : Tendsto (fun n => chartUT (c n) (T n)) atTop (𝓝 D.tm) :=
    chartUT_tendsto_of_uAiry hc (Eventually.of_forall hTpos) huT
  have huBc : Tendsto (fun n => chartUT (c n) (F.B C (c n))) atTop (𝓝 D.tm) :=
    chartUT_tendsto_of_uAiry hc (Eventually.of_forall fun n => (hgood n).2.2.2.1) huB
  have hmass_ev := hmass δ₀ hδ₀_pos hδ₀_r ε₁ hε₁_pos
  have huT_in : ∀ᶠ n in atTop, uAiry (c n) (T n) ∈ Ioo (D.tm - δ₀) (D.tm + δ₀) :=
    huT.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have huB_in : ∀ᶠ n in atTop, uAiry (c n) (F.B C (c n)) ∈ Ioo (D.tm - δ₀) (D.tm + δ₀) :=
    huB.eventually (Ioo_mem_nhds (by linarith) (by linarith))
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
  have hPpos : ∀ᶠ n in atTop, 0 < ∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t :=
    hPlim'.eventually (lt_mem_nhds hpN)
  have hkey : ∀ᶠ n in atTop, (hbKappa D / hbPN D + ε) *
      (∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t) ≤
        (1 + δ) ^ 2 / (1 - δ) * (κ + e) := by
    filter_upwards [hc.eventually_ge_atTop c_ut, hc.eventually hac, hc.eventually hsmall,
      hc.eventually hjac, hc.eventually heta, hev_win, hmass_ev, huT_in, huB_in, huB_ball,
      huT_bd, huB_bd, hPpos] with n hcut hacn hsmn hjn hetan hwin_n hmass_n huTi huBi huBb huTbd huBbd hPn
    obtain ⟨hslope_n, -⟩ := hwin_n
    have hc0 := hcpos n
    have hc12 := (hgood n).2.1
    have hBpos_n := (hgood n).2.2.2.1
    have hTB_n : T n ≤ F.B C (c n) := hTB n
    have hTpos_n := hTpos n
    obtain ⟨huB_mem, hBΔ, -⟩ := hC_ut hcut hBpos_n huBbd
    have hBvir : |chartUT (c n) (F.B C (c n))| ≤ virasoroAC (c n) ^ 2 := huB_mem.trans (by linarith)
    obtain ⟨hord, hηge, -⟩ := hetan (T n) (F.B C (c n)) hTpos_n hTB_n huTbd huBbd
    have hηeq : F.B C (c n) - T n = η n := by simp only [hT]; ring
    have hchart : ∀ t, T n ≤ t → t ≤ F.B C (c n) → chartUT (c n) t ∈ Icc (D.tm - ρ) (D.tm + ρ) ∧
        |chartUT (c n) t| ≤ virasoroAC (c n) ^ 2 ∧
        virasoroDeltaChart (c n) (chartUT (c n) t) = t ∧ 1 - δ ≤ jacRatio (c n) t ∧
        jacRatio (c n) t ≤ 1 + δ := by
      intro t ht1 ht2
      have ht0 : 0 < t := lt_of_lt_of_le hTpos_n ht1
      have htA1 : D.tm - δ₀ < uAiry (c n) t := lt_of_lt_of_le huBi.1 (uAiry_antitone hc0 ht2)
      have htA2 : uAiry (c n) t < D.tm + δ₀ := lt_of_le_of_lt (uAiry_antitone hc0 ht1) huTi.2
      have hut : |uAiry (c n) t| ≤ M0 := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le D.tm, le_abs_self D.tm]
      obtain ⟨hmem, hΔt, herr⟩ := hC_ut hcut ht0 hut
      have hjt := hjn t ht0 hut
      refine ⟨⟨?_, ?_⟩, hmem.trans (by linarith), hΔt, ?_, ?_⟩
      · linarith [abs_le.1 (herr.trans hsmn)]
      · linarith [abs_le.1 (herr.trans hsmn)]
      · linarith [(abs_le.1 hjt).1]
      · linarith [(abs_le.1 hjt).2]
    have hMn : 0 < C.src.cardyNorm (c n / 12) (g n) := by rw [hM n]; exact one_pos
    have hshell := hb_shell_lower C hc0 hc12 (hg n) hMn hTpos_n hTB_n hδ0 hδ_lt ha_pos
      (fun x hx y hy hxy => (hslope_n x hx y hy hxy).1) huBb (hgB n) hηge hord hBvir hBΔ hchart
    have hfinA : S.μ n (Icc (D.tm - δ₀) (D.tm + δ₀)) < ⊤ := isCompact_Icc.measure_lt_top
    have hKnn : 0 ≤ 2 * Real.pi * C.src.cardyNorm (c n / 12) (g n) *
        ((1 + δ) ^ 2 * a * ((F.B C (c n) - T n) / ((1 - δ) * (cStar * c n ^ ((1 : ℝ) / 3))))) := by
      have : 0 ≤ F.B C (c n) - T n := sub_nonneg.2 hTB_n
      have := cStar_pos
      have hp : 0 < c n ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
      have hδ' : 0 < 1 - δ := by linarith
      positivity
    have hmain := hb_upper_at C hc0 hc12 (ν n) (F := hbSiteSet D (F.s (c n))) (B := F.B C (c n))
      (T := T n) (R := R n)
      (K := 2 * Real.pi * C.src.cardyNorm (c n / 12) (g n) *
        ((1 + δ) ^ 2 * a * ((F.B C (c n) - T n) / ((1 - δ) * (cStar * c n ^ ((1 : ℝ) / 3))))))
      (hR0 n) hKnn (hsupp n) (hray n) hTpos_n hTB_n (hg n) (hvac n)
      (fun t ht => hgnn n t (Or.inl ht)) (fun t ht => hgnn n t (Or.inr ht)) measurableSet_Icc
      (fun t h1 h2 => hshell t h1 h2.le)
      (fun t h1 h2 => ⟨(lt_of_lt_of_le huBi.1 (uAiry_antitone hc0 h2.le)).le,
        (lt_of_le_of_lt (uAiry_antitone hc0 h1) huTi.2).le⟩) hfinA
    rw [hM n, hηeq] at hmain
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmain' : R n * ∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t ≤
        ((1 + δ) ^ 2 * a * (η n / ((1 - δ) * (cStar * c n ^ ((1 : ℝ) / 3))))) *
          (spectralMeasureSrc C.src (c n) (ν n).ν (Icc (D.tm - δ₀) (D.tm + δ₀))).toReal := by
      refine le_of_mul_le_mul_left ?_ hpi
      calc 2 * Real.pi * (R n * ∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t)
          = 2 * Real.pi * R n * ∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t := by ring
        _ ≤ _ := hmain
        _ = _ := by ring
    have hcp : 0 < c n ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have hx : c n ^ (-(1 / 3 : ℝ)) * η n = (c n ^ ((1 : ℝ) / 3))⁻¹ * η n := by
      rw [Real.rpow_neg hc0.le, one_div]
    exact hb_upper_alg hcp cStar_pos ha_pos hδ0 hδ_lt (hη0 n) hx.symm.symm hPn (hbig n) hmain'
      hmass_n.2 hκeq (by rw [hε₁])
  -- the limit
  have hlim : Tendsto (fun n => (hbKappa D / hbPN D + ε) *
      (∫ t in Ioi (F.B C (c n)), g n t * C.src.cardyV (c n / 12) t)) atTop
      (𝓝 ((hbKappa D / hbPN D + ε) * hbPN D)) := hPlim'.const_mul _
  have hle := le_of_tendsto hlim hkey
  have heq : (hbKappa D / hbPN D + ε) * hbPN D = κ + ε * pN := by
    rw [add_mul, div_mul_cancel₀ _ hpN.ne']
  rw [heq] at hle
  exact absurd hle (not_le.2 hδq)

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_upper

end FormalResearch.ModularBootstrap.Integrality
