module

public import FormalResearch.ModularBootstrap.Integrality.HBReserveBounds

/-!
# `int:hb-reserve`(b): the lower ray reserve for general `m₀`

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`)(b), at a general strict Hermite-Biehler datum `D` and
`CommonSource` `C`: for all large `c` and `0 < η ≤ H(c)` there is a crossing measure on
`{prescribed sites} ∪ [B(c) - η, ∞)` with ray reserve `(1-ε) (κ_N^res / p_N) c^{-1/3} η`.

* `src_ray_lintegral`: `∫⁻ ofReal g dσ_T = ofReal (2π ∫_T^∞ g V)` for the source ray measure.
* `int_hb_reserve_ratio`: the claim `I / P ≥ (1-ε)(κ/p_N) c^{-1/3} η`, uniformly over tests nonnegative on `X_T`.
* `int_hb_reserve_R_ge`: the maximal reserve `R` exists and is at least that.
* `int_hb_reserve_measure`: (b).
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

/-- `g V` is integrable on the half line `(0, ∞)` for a test `g`. -/
lemma integrableOn_gV (C : CommonSource) {c : ℝ} (hAt : C.F.At (c / 12)) {g : ℝ → ℝ}
    (hg : TestClass C.src (c / 12) g) :
    IntegrableOn (fun t => g t * C.src.cardyV (c / 12) t) (Ioi 0) := by
  refine hg.int_cardy.mono' ?_ ?_
  · exact ((hg.cont.mul (C.src.continuous_cardyV (c / 12)).continuousOn).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hAt.pos_V ht)]

/-- The ray integral of a test nonnegative on `[T, ∞)`, `T > 0`, against `σ_T = ρ 1_{[T,∞)} dt`. -/
lemma src_ray_lintegral (C : CommonSource) {c T : ℝ} (hAt : C.F.At (c / 12)) (hT : 0 < T) {g : ℝ → ℝ}
    (hg : TestClass C.src (c / 12) g) (hnn : ∀ t, T ≤ t → 0 ≤ g t) :
    ∫⁻ t, ENNReal.ofReal (g t) ∂(sourceRayMeasure C.src (c / 12) T) =
      ENNReal.ofReal (2 * Real.pi * ∫ t in Ioi T, g t * C.src.cardyV (c / 12) t) := by
  have hcont : Continuous fun t => C.src.cardyDensity (c / 12) t := by
    unfold ShiftSource.cardyDensity
    exact continuous_const.mul (C.src.continuous_cardyV _)
  unfold sourceRayMeasure
  have hρnn : ∀ t ∈ Ici T, 0 ≤ C.src.cardyDensity (c / 12) t := fun t ht => by
    unfold ShiftSource.cardyDensity
    have := hAt.pos_V (lt_of_lt_of_le hT ht)
    positivity
  have hgc : ContinuousOn g (Ici T) := fun x hx =>
    (hg.cont x (hT.le.trans hx)).mono (Ici_subset_Ici.2 hT.le)
  have hVc : ContinuousOn (fun t => g t * C.src.cardyV (c / 12) t) (Ici T) :=
    hgc.mul (C.src.continuous_cardyV _).continuousOn
  have hint : IntegrableOn (fun t => g t * C.src.cardyV (c / 12) t) (Ici T) :=
    (integrableOn_gV C hAt hg).mono_set fun t ht => lt_of_lt_of_le hT ht
  have hint' : IntegrableOn (fun t => C.src.cardyDensity (c / 12) t * g t) (Ici T) := by
    have h2 : IntegrableOn (fun t => 2 * Real.pi * (g t * C.src.cardyV (c / 12) t)) (Ici T) :=
      hint.const_mul (2 * Real.pi)
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ici
    simp only [ShiftSource.cardyDensity]; ring
  rw [restrict_withDensity measurableSet_Ici]
  refine (lintegral_withDensity_eq_lintegral_mul₀
      (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable
      ((ENNReal.measurable_ofReal.comp_aemeasurable (hgc.aemeasurable measurableSet_Ici)))).trans ?_
  calc ∫⁻ a in Ici T, ((fun t => ENNReal.ofReal (C.src.cardyDensity (c / 12) t)) * fun t => ENNReal.ofReal (g t)) a
      = ∫⁻ a in Ici T, ENNReal.ofReal (C.src.cardyDensity (c / 12) a * g a) :=
        setLIntegral_congr_fun measurableSet_Ici (fun t ht => by
          simp only [Pi.mul_apply]
          exact (ENNReal.ofReal_mul (hρnn t ht)).symm)
    _ = ENNReal.ofReal (∫ a in Ici T, C.src.cardyDensity (c / 12) a * g a) :=
        (ofReal_integral_eq_lintegral_ofReal hint' (ae_restrict_of_forall_mem measurableSet_Ici
          fun t ht => mul_nonneg (hρnn t ht) (hnn t ht))).symm
    _ = ENNReal.ofReal (2 * Real.pi * ∫ t in Ioi T, g t * C.src.cardyV (c / 12) t) := by
        rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [ShiftSource.cardyDensity]; ring

/-- info: 'FormalResearch.ModularBootstrap.Integrality.src_ray_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_ray_lintegral

/-- The ray integral `∫_T^∞ g V` of a test nonnegative on `[T, ∞)` (`T > 0`) is at most `M[g]`. -/
lemma ray_integral_le_cardyNorm (C : CommonSource) {c T : ℝ} (hAt : C.F.At (c / 12)) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : TestClass C.src (c / 12) g) (hnn : ∀ t, T ≤ t → 0 ≤ g t) :
    (∫ t in Ioi T, g t * C.src.cardyV (c / 12) t) ≤ C.src.cardyNorm (c / 12) g := by
  have h1 : (∫ t in Ioi T, g t * C.src.cardyV (c / 12) t) =
      ∫ t in Ioi T, |g t| * C.src.cardyV (c / 12) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [abs_of_nonneg (hnn t (le_of_lt ht))]
  rw [h1]
  unfold ShiftSource.cardyNorm
  refine setIntegral_mono_set hg.int_cardy ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (abs_nonneg _) (hAt.pos_V ht).le
  · exact Filter.Eventually.of_forall fun t ht => lt_trans hT ht

/-- `B(c) - η > 0` for large `c` uniformly in `0 < η ≤ H(c)`. -/
lemma eventually_B_sub_pos (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, η ≤ H c → 0 < F.B C c - η := by
  filter_upwards [src_hb_threshold C D F one_pos, eventually_H_le hHo one_pos,
    eventually_le_levelTime (-cStar * D.tm - 2) 1] with c h1 h2 h3 η hη
  have e := levelTime_sub (-cStar * D.tm - 1) (-cStar * D.tm - 2) c
  have e' : (-cStar * D.tm - 1 - (-cStar * D.tm - 2)) * c ^ ((1 : ℝ) / 3) = c ^ ((1 : ℝ) / 3) := by ring
  rw [e'] at e
  linarith [h1.1, one_mul (c ^ ((1 : ℝ) / 3))]

/-- **The claim of the proof of (b)** (`int:hb-reserve`(b)): uniformly over tests nonnegative on
`X_T = F_c ∪ [T, ∞)`, `T = B(c) - η`, with `P = ∫_T^∞ g V > 0`, `I = ∫_0^∞ g V ≥ (1-ε)(κ/p_N) c^{-1/3} η P`. -/
theorem int_hb_reserve_ratio (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass C.src (c / 12) g →
      (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici (F.B C c - η), 0 ≤ g t) →
      0 < (∫ t in Ioi (F.B C c - η), g t * C.src.cardyV (c / 12) t) →
      (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) *
          (∫ t in Ioi (F.B C c - η), g t * C.src.cardyV (c / 12) t) ≤
        ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
  have hκ := hbKappa_pos D
  have hpN := hbPN_pos D
  set εU : ℝ := ε * hbPN D / (2 * (1 + hbPN D)) with hεU
  have hεU0 : 0 < εU := by positivity
  have hεU1 : εU < 1 := by
    rw [hεU, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨s₀, hs₀, hev⟩ := hb_uniform_core C D F hHo hεU0 hεU1
  filter_upwards [hev, eventually_ge_atTop (12 * C.a₀), eventually_gt_atTop (0 : ℝ),
    eventually_B_sub_pos C D F hHo,
    (tendsto_neg_third_mul_H hHo).eventually
      (ge_mem_nhds (show 0 < s₀ * hbPN D / hbKappa D by positivity))]
    with c hcore hc12 hc0 hBpos hsmall η hη hηH g hg hnn hP
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  have hTpos := hBpos η hηH
  set T := F.B C c - η with hT
  set M := C.src.cardyNorm (c / 12) g with hMdef
  set I := ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t with hI
  set P := ∫ t in Ioi T, g t * C.src.cardyV (c / 12) t with hPdef
  have hPM : P ≤ M := ray_integral_le_cardyNorm C hAt hTpos hg (fun t ht => hnn t (Or.inr ht))
  have hM : 0 < M := hP.trans_le hPM
  have hsites : ∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z) := fun z hz hzt =>
    hnn _ (Or.inl ⟨z, ⟨hz, hzt⟩, rfl⟩)
  have hge : ∀ t, T ≤ t → 0 ≤ g t := fun t ht => hnn t (Or.inr ht)
  have hx0 : 0 ≤ c ^ (-(1 / 3 : ℝ)) * η := mul_nonneg (Real.rpow_nonneg hc0.le _) hη.le
  by_cases hIs : I ≤ s₀ * M
  · obtain ⟨hA, hB⟩ := hcore η hη hηH g hg hM hsites hge hIs
    exact hb_b_alg hε0 hε1 hpN rfl hκ hx0 hM (by linarith [hA]) hB
  · push Not at hIs
    refine le_trans ?_ hIs.le
    have hx : c ^ (-(1 / 3 : ℝ)) * η ≤ c ^ (-(1 / 3 : ℝ)) * H c :=
      mul_le_mul_of_nonneg_left hηH (Real.rpow_nonneg hc0.le _)
    have h1 : hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η) ≤ s₀ := by
      have := (le_div_iff₀ hκ).1 (hx.trans hsmall)
      rw [div_mul_eq_mul_div, div_le_iff₀ hpN]
      nlinarith
    have h2 : (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) ≤ s₀ := by
      have : (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) =
          (1 - ε) * (hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η)) := by ring
      rw [this]
      nlinarith [h1]
    have h3 : 0 ≤ (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) := by
      have : 0 ≤ hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η) := by positivity
      nlinarith
    calc (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) * P
        ≤ s₀ * M := mul_le_mul h2 hPM hP.le (hs₀.le)
      _ = _ := rfl

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_ratio

/-- **Maximal reserve, lower bound** (`int:hb-reserve`(b), via `int:reserve-var`): for large `c` and
`0 < η ≤ H c` the maximal ray reserve `R` of the crossing measures on `X_T = F_c ∪ [T, ∞)`, `T = B(c) - η`,
exists, `ofReal R` is the variational infimum, and `R ≥ (1-ε)(κ_N^res / p_N) c^{-1/3} η`. -/
theorem int_hb_reserve_R_ge (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → 0 < F.B C c - η ∧ ∃ R : ℝ,
      IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure C.src (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 ∧
            ENNReal.ofReal r • sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν} R ∧
      ENNReal.ofReal R =
        ⨅ (g : ℝ → ℝ) (_ : TestClass C.src (c / 12) g)
          (_ : ∀ t ∈ hbSiteSet D (F.s c) ∪ Ici (F.B C c - η), 0 ≤ g t)
          (_ : 0 < ∫⁻ t, ENNReal.ofReal (g t) ∂sourceRayMeasure C.src (c / 12) (F.B C c - η)),
          ENNReal.ofReal (-C.src.gVac (c / 12) g) /
            ∫⁻ t, ENNReal.ofReal (g t) ∂sourceRayMeasure C.src (c / 12) (F.B C c - η) ∧
      (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) ≤ R := by
  filter_upwards [int_hb_reserve_ratio C D F hε0 hε1 hHo, hbGood_eventually C D F,
    eventually_B_sub_pos C D F hHo] with c hratio hgood hBpos η hη hηH
  have hTpos := hBpos η hηH
  refine ⟨hTpos, ?_⟩
  obtain ⟨hc0, hc12, hspos, hBp, meas, hsupp⟩ := hgood
  have hAt : C.F.At (c / 12) := C.at_ (by linarith)
  have hFc : IsCompact (hbSiteSet D (F.s c)) := (hbSiteSet_finite D (F.s c)).isCompact
  have hFpos : hbSiteSet D (F.s c) ⊆ Ioi 0 := by
    rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩
    exact hspos z hz hzt
  have hcross : ∃ meas : SourceCrossingMeasure C.src (c / 12),
      meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 := by
    refine ⟨meas, measure_mono_null ?_ hsupp⟩
    refine compl_subset_compl.2 (union_subset_union_right _ (Ici_subset_Ici.2 ?_))
    linarith
  obtain ⟨R, hRg, hRinf⟩ := int_reserve_var_src hAt hFc hFpos hTpos hcross
  refine ⟨R, hRg, hRinf, ?_⟩
  have hR0 : 0 ≤ R := hRg.1.1
  set r : ℝ := (1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η) with hr
  have hle : ENNReal.ofReal r ≤ ENNReal.ofReal R := by
    rw [hRinf]
    refine le_iInf fun g => le_iInf fun hg => le_iInf fun hnn => le_iInf fun hpos => ?_
    rw [src_ray_lintegral C hAt hTpos hg (fun t ht => hnn t (Or.inr ht))] at hpos ⊢
    have h2π : 0 < 2 * Real.pi := by positivity
    have hP : 0 < ∫ t in Ioi (F.B C c - η), g t * C.src.cardyV (c / 12) t :=
      (mul_pos_iff_of_pos_left h2π).1 (ENNReal.ofReal_pos.1 hpos)
    have hvac : -C.src.gVac (c / 12) g =
        2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t := by
      unfold ShiftSource.gVac; ring
    rw [hvac, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    have := hratio η hη hηH g hg hnn hP
    nlinarith
  exact (ENNReal.ofReal_le_ofReal_iff hR0).1 hle

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_R_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_R_ge

/-- **Lower ray reserve, part (b)** (`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`)(b); source
`CommonSource`, strict HB datum `D`, `κ_N^res = hbKappa D`, `p_N = hbPN D`): for `ε ∈ (0,1)`, `H = o(c^{1/3})`,
all large `c` and `0 < η ≤ H c`, there is a crossing measure on `{prescribed sites} ∪ [B(c) - η, ∞)` whose
restriction to `[B(c) - η, ∞)` dominates `(1-ε)(κ_N^res/p_N) c^{-1/3} η · ρ 1_{[B(c)-η,∞)} dt`. -/
theorem int_hb_reserve_measure (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c →
      ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 ∧
          ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
            sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν := by
  filter_upwards [int_hb_reserve_R_ge C D F hε0 hε1 hHo] with c h η hη hηH
  obtain ⟨-, R, hRg, -, hrR⟩ := h η hη hηH
  obtain ⟨-, meas, hsupp, hray⟩ := hRg.1
  refine ⟨meas, hsupp, le_trans ?_ hray⟩
  rw [Measure.le_iff']
  intro s
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hrR) _

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_measure

end FormalResearch.ModularBootstrap.Integrality
