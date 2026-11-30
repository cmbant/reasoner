module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBRigidity

/-!
# `pmix:rigidity`(c): attainment, upper threshold and exclusion at prescribed Hermite-Biehler sites

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c), proof, "Lower bound and attainment" (the
`ds:E`(b) half) and Step 5 ("upper bound and first support point"), for a `CommonSource` (`n' = n`).

For prescribed sites `s_{c,z} = ξ̄ c - c_* z c^{1/3} + o(c^{1/3})` (`HBSiteFamily`) put
`B(c) := constrainedThresholdS C.src c {s_{c,z}}` (the maximal terminal threshold `T_mix(n; s_1,…,s_{m_0-1})`).

* `src_hb_attained`: for large `c`, `B(c) > 0` is attained by a crossing measure on `{s_{c,z}} ∪ [B(c), ∞)`,
  every `τ > B(c)` carries no crossing measure and there is a feasible test on `{s_{c,z}} ∪ [τ, ∞)`
  (the exclusion test), and the first support point of an attaining measure in `[B, ∞)` is `B`.
* `src_hb_upper_threshold`: **assuming the lower bound** `B(c) ≥ ξ̄ c - c_* t_m c^{1/3} - o(c^{1/3})`
  (`bl:norm`(a), an explicit hypothesis here), `B(c) ≤ ξ̄ c - c_* t_m c^{1/3} + o(c^{1/3})`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip

/-- Prescribed sites `s_{c,z} = ξ̄ c - c_* z c^{1/3} + o(c^{1/3})` (`z ∈ D.S`, `z ≠ t_m`), for real `c`. -/
structure HBSiteFamily (D : ShellHBData) where
  s : ℝ → ℝ → ℝ
  s_asymp : ∀ z ∈ D.S, z ≠ D.tm → ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
    |s c z - levelTime (-cStar * z) c| ≤ ε * c ^ ((1 : ℝ) / 3)

namespace HBSiteFamily

variable {D : ShellHBData} (F : HBSiteFamily D)

/-- The maximal terminal threshold `B(c)` with the sites prescribed. -/
noncomputable def B (C : CommonSource) (c : ℝ) : ℝ :=
  constrainedThresholdS C.src c (hbSiteSet D (F.s c))

/-- The prescribed sites are positive for large `c`. -/
lemma eventually_pos : ∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → 0 < F.s c z := by
  rw [Filter.eventually_all_finset]
  intro z hz
  by_cases hzt : z = D.tm
  · exact Eventually.of_forall fun c h => absurd hzt h
  · filter_upwards [F.s_asymp z hz hzt 1 one_pos,
      eventually_le_levelTime (-cStar * z - 1) 1] with c h1 h2 _
    have e : levelTime (-cStar * z) c - levelTime (-cStar * z - 1) c = c ^ ((1 : ℝ) / 3) := by
      rw [levelTime_sub]; ring
    have := (abs_le.1 h1).1
    linarith

end HBSiteFamily

/-- **Attainment, exclusion and first support point** (`pmix:rigidity`(c), `ds:E`(b); `CommonSource`). -/
theorem src_hb_attained (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, 0 < F.B C c ∧
      (∃ meas : SourceCrossingMeasure C.src (c / 12), meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0) ∧
      (∀ τ : ℝ, F.B C c < τ →
        (∀ meas : SourceCrossingMeasure C.src (c / 12), ¬ meas.ν (hbSiteSet D (F.s c) ∪ Ici τ)ᶜ = 0) ∧
        ∃ g : ℝ → ℝ, C.src.IsFeasibleOn (c / 12) (hbSiteSet D (F.s c) ∪ Ici τ) g) ∧
      (∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0 →
        ∀ η : ℝ, 0 < η → meas.ν (Ico (F.B C c) (F.B C c + η)) ≠ 0) := by
  filter_upwards [F.eventually_pos, eventually_ge_atTop (12 * C.a₀)] with c hpos hc
  have h := (pmix_duality_common C hc).some.duality_E_b (hbSiteSet_finite D (F.s c)).isCompact
    (fun t ⟨z, hz, ht⟩ => ht ▸ hpos z hz.1 hz.2)
  obtain ⟨⟨_, hne⟩, ⟨hBpos, hatt⟩, hgr, -⟩ := h
  set B : ℝ := constrainedThresholdS C.src c (hbSiteSet D (F.s c)) with hBd
  have hB : F.B C c = B := rfl
  rw [hB]
  refine ⟨hBpos, hatt, fun τ hτ => ⟨fun meas hν => ?_, ?_⟩, fun meas hν η hη h0 => ?_⟩
  · have hτ0 : 0 < τ := hBpos.trans hτ
    exact absurd (hgr.2 ⟨hτ0, meas, hν⟩) (not_le.2 hτ)
  · obtain ⟨τ', ⟨hτ'0, g, hg⟩, hlt⟩ := exists_lt_of_csInf_lt hne hτ
    refine ⟨g, hg.1, hg.2.1, fun t ht => hg.2.2 t ?_⟩
    rcases ht with ht | ht
    · exact Or.inl ht
    · exact Or.inr (le_trans hlt.le ht)
  · have hBη : 0 < B + η := by linarith
    refine absurd (hgr.2 ⟨hBη, meas, ?_⟩) (not_le.2 (by linarith))
    refine measure_mono_null (fun t ht => ?_) (measure_union_null hν h0)
    by_cases h1 : t ∈ Ico B (B + η)
    · exact Or.inr h1
    · left
      intro hmem
      rcases hmem with hmem | hmem
      · exact ht (Or.inl hmem)
      · rcases lt_or_ge t (B + η) with hlt | hge
        · exact h1 ⟨mem_Ici.1 hmem, hlt⟩
        · exact ht (Or.inr hge)

/-- **Upper threshold** (`pmix:rigidity`(c), Step 5), `CommonSource`, **given the lower bound**
`B(c) ≥ ξ̄ c - c_* t_m c^{1/3} - o(c^{1/3})` (`hlow`, the conclusion of `bl:norm`(a); an explicit hypothesis):
`B(c) ≤ ξ̄ c - c_* t_m c^{1/3} + o(c^{1/3})`.  Proof: otherwise a sequence of attaining measures (`ds:E`(b))
satisfies the hypotheses of `src_hb_vagueLimit`, `μ_j → hbQuadMeasure D`, but `μ_j` misses a neighbourhood of
`t_m`, contradicting `ω_{t_m} > 0`. -/
theorem src_hb_upper_threshold (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ F.B C c)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ c : ℝ in atTop, F.B C c ≤ levelTime (-cStar * D.tm + ε) c := by
  by_contra hcon
  have hfreq : ∃ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm + ε) c < F.B C c :=
    (Filter.not_eventually.1 hcon).mono fun c h => not_le.1 h
  have hev : ∀ᶠ c : ℝ in atTop, (0 < c ∧ 12 * C.a₀ ≤ c) ∧ (∀ z ∈ D.S, z ≠ D.tm → 0 < F.s c z) ∧
      0 < F.B C c ∧ ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (12 * C.a₀), F.eventually_pos,
      src_hb_attained C D F] with c h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, h3, h4.1, h4.2.1⟩
  obtain ⟨c, hc, hcp⟩ := Filter.exists_seq_forall_of_frequently (hfreq.and_eventually hev)
  choose meas hmeas using fun j => (hcp j).2.2.2.2
  let S : SrcHBSequence C D :=
    { c := c
      meas := meas
      s := fun j z => F.s (c j) z
      τ := fun j => F.B C (c j)
      tendsto_c := hc
      c_pos := fun j => (hcp j).2.1.1
      shift_le := fun j => (hcp j).2.1.2
      s_pos := fun j => (hcp j).2.2.1
      τ_pos := fun j => (hcp j).2.2.2.1
      supp := hmeas
      s_asymp := fun z hz hzt ε' hε' => hc.eventually (F.s_asymp z hz hzt ε' hε')
      τ_lower := fun ε' hε' => hc.eventually (hlow ε' hε') }
  have hvl := src_hb_vagueLimit C D S
  obtain ⟨g, hg, hgt, hgap⟩ := exists_gap D
  have hcs := cStar_pos
  set η : ℝ := min (ε / (4 * cStar)) g with hη
  have hη0 : 0 < η := lt_min (by positivity) hg
  have hnull : ∀ᶠ j in atTop, S.μ j (Ioo (D.tm - η) (D.tm + η)) = 0 := by
    have hlim := (tendsto_uAiry_levelTime (-cStar * D.tm + ε)).comp hc
    have e : -(-cStar * D.tm + ε) / cStar = D.tm - ε / cStar := by field_simp; ring
    rw [e] at hlim
    have hε' : D.tm - ε / cStar < D.tm - ε / (2 * cStar) := by
      have : ε / (2 * cStar) < ε / cStar := div_lt_div_of_pos_left hε hcs (by linarith)
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hε'), S.prescribed.eventually_close hη0] with j h1 h2
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [S.prescribed.carried j] with u hu hmem
    obtain ⟨hu1, hu2⟩ := hmem
    have hτj : levelTime (-cStar * D.tm + ε) (c j) < S.τ j := (hcp j).1
    have hσ : uAiry (c j) (S.τ j) ≤ uAiry (c j) (levelTime (-cStar * D.tm + ε) (c j)) :=
      uAiry_antitone (S.c_pos j) hτj.le
    have hηle : η ≤ ε / (4 * cStar) := min_le_left _ _
    have hηg : η ≤ g := min_le_right _ _
    have h4 : ε / (4 * cStar) < ε / (2 * cStar) - ε / (4 * cStar) + ε / (4 * cStar) := by
      have : ε / (2 * cStar) = 2 * (ε / (4 * cStar)) := by field_simp; ring
      have h5 : 0 < ε / (4 * cStar) := by positivity
      linarith
    rcases hu with hu | ⟨z, hz, hzt, rfl⟩
    · have e2 : ε / (2 * cStar) = 2 * (ε / (4 * cStar)) := by field_simp; ring
      have : u ≤ D.tm - ε / (2 * cStar) := le_trans hu (hσ.trans h1.le)
      linarith
    · have := h2 z hz hzt
      have := hgap z hz hzt
      rw [abs_lt] at *
      linarith [‹-η < _ ∧ _›]
  exact hb_not_eventually_null hvl D.tm_mem isOpen_Ioo (show D.tm ∈ Ioo (D.tm - η) (D.tm + η) from
    ⟨by linarith, by linarith⟩) hnull

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_attained

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_hb_upper_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_hb_upper_threshold

end FormalResearch.ModularBootstrap.Mixtures
