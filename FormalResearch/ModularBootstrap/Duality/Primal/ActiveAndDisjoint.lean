module

public import FormalResearch.ModularBootstrap.Mixtures.Primal

/-!
# Active set reduction and `T_F ∉ F` (`ds:primal` (b)–(c), `dual_spectrum.tex`)

Closes Gap 1 (`T_F ∉ F` in `ds:primal`(c)) and the missing finite active-set reduction in
`ds:primal`(b) (`F_act := F ∩ {g_* = 0} ∩ (0, T_F)` is finite, `T_{F_act} = T_F`, with the exact
same attaining crossing measures), for:

* `FixedWeightProblem` at every `0 < c̃`, `12 S ≤ c̃` (`constrainedThreshold_notMem`,
  `activeSet_primal_reduction`);
* `FloorData.At` and `CommonSource` (`constrainedThresholdS_notMem_floor`,
  `constrainedThresholdS_notMem_src`, `activeSetS_primal_reduction_floor`,
  `activeSetS_primal_reduction_src`).

Both follow the paper's proof in `dual_spectrum_limit.tex` (§`dsl:primal-sec`): if `T_F ∈ F`,
pick `ε > 0` so `(T_F, T_F + ε)` contains no zero of the weak extremal `g_*`; then an attaining
crossing measure on `X_{T_F}` is carried by `X_{T_F} ∩ {g_* = 0} ⊆ X_{T_F + ε}`, contradicting
maximality of `T_F` (`ds:E`(b)).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

/-! ### Fixed-weight setting `(H_w)` -/

namespace FormalResearch.ModularBootstrap.FixedWeight

open Crossing Duality

variable {prob : FixedWeightProblem} {cTilde : ℝ}

/-- The active subset `F_act := F ∩ {t | gs t = 0} ∩ (0, T_F)` of `ds:primal`(b). -/
def activeSet (F : Set ℝ) (gs : ℝ → ℝ) (TF : ℝ) : Set ℝ :=
  F ∩ {t : ℝ | gs t = 0} ∩ Ioo 0 TF

/-- **Disjointness of the optimal threshold from `F`** (`ds:primal`(c)): for any compact
`F ⊂ (0, ∞)` and any fixed charge `c̃ > 0` with `12 S ≤ c̃`, `T_F ∉ F`. -/
theorem constrainedThreshold_notMem (hc_pos : 0 < cTilde) (hc : 12 * prob.totalShift ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    constrainedThreshold prob cTilde F ∉ F := by
  classical
  set TF : ℝ := constrainedThreshold prob cTilde F with hTF
  have hTV := T_V_pos hc_pos hc
  obtain ⟨⟨hle, hne⟩, ⟨⟨hTFpos, meas, hν⟩, -⟩, -, -⟩ :=
    theorem_E_b_compact prob hc_pos hc hFc hF hTV
  obtain ⟨-, gs, ⟨-, -, -, -, hzero, -, -⟩, hsupp, -, -⟩ :=
    theorem_primal (prob := prob) hc_pos hc hFc hF
  intro hmem
  have hae := hsupp meas hν
  set Zf : Set ℝ := {t | 0 ≤ t ∧ gs t = 0} ∩ Icc 0 (TF + 1) ∩ Ioi TF with hZf
  have hZfin : Zf.Finite := (hzero (TF + 1)).subset fun t ht => ⟨ht.1.2, ht.1.1.2⟩
  have hTFn : TF ∉ Zf := fun h => lt_irrefl _ (mem_Ioi.1 h.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZfin.isClosed.isOpen_compl TF hTFn
  set ε' : ℝ := min ε 1 with hε'
  have hε'pos : 0 < ε' := lt_min hε one_pos
  have hbad : meas.ν {t | ¬ (t ∈ F ∪ Ici TF ∧ gs t = 0)} = 0 := ae_iff.1 hae
  have hIoo : meas.ν (Ioo TF (TF + ε')) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hbad
    rintro ⟨-, hz⟩
    have hmemZ : t ∈ Zf := ⟨⟨⟨by linarith only [hTFpos, ht.1], hz⟩,
      by linarith only [hTFpos, ht.1],
      by have := min_le_right ε 1; linarith only [this, ht.2]⟩, ht.1⟩
    have hball_mem : t ∈ Metric.ball TF ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left ε 1
      constructor <;> linarith only [this, ht.1, ht.2]
    exact hball hball_mem hmemZ
  have hν2 : meas.ν (F ∪ Ici (TF + ε'))ᶜ = 0 := by
    refine measure_mono_null (fun t ht => ?_) (measure_union_null hν hIoo)
    have hnF : t ∉ F := fun h => ht (Or.inl h)
    have hlt : t < TF + ε' := lt_of_not_ge fun h => ht (Or.inr h)
    rcases lt_trichotomy t TF with h | rfl | h
    · refine Or.inl fun hh => ?_
      rcases hh with hh | hh
      · exact hnF hh
      · exact absurd (mem_Ici.1 hh) (not_le.2 h)
    · exact absurd hmem hnF
    · exact Or.inr ⟨h, hlt⟩
  have hle' := le_constrainedThreshold_of_crossingMeasure prob hc_pos hc hne meas hν2
  linarith only [hle', hε'pos]

/-- **Active-set reduction** (`ds:primal`(b)): given a weak extremal `gs` on `X_{T_F}` with
locally finite zeros, the active subset `F_act = F ∩ {gs = 0} ∩ (0, T_F)` is finite,
`T_{F_act} = T_F`, and a crossing measure is supported on `X_{T_F}(F_act)` iff it is supported
on `X_{T_F}(F)`. -/
theorem activeSet_primal_reduction (hc_pos : 0 < cTilde) (hc : 12 * prob.totalShift ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) {gs : ℝ → ℝ}
    (hzero : ∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite)
    (hsupp : ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThreshold prob cTilde F))ᶜ = 0 →
        ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici (constrainedThreshold prob cTilde F) ∧ gs t = 0) :
    let TF := constrainedThreshold prob cTilde F
    let Fact := activeSet F gs TF
    Fact.Finite ∧
    constrainedThreshold prob cTilde Fact = TF ∧
    ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (Fact ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0 := by
  set TF : ℝ := constrainedThreshold prob cTilde F with hTF
  set Fact : Set ℝ := activeSet F gs TF with hFact
  have hTV := T_V_pos hc_pos hc
  obtain ⟨⟨hle, hne⟩, ⟨⟨hTFpos, meas₀, hν₀⟩, -⟩, -, -⟩ :=
    theorem_E_b_compact prob hc_pos hc hFc hF hTV
  have hFact_sub : Fact ⊆ F := fun t ht => ht.1.1
  have hFact_fin : Fact.Finite := by
    obtain ⟨R, hR⟩ := hFc.bddAbove
    refine (hzero (max R 0)).subset fun t ht => ?_
    refine ⟨⟨(hF ht.1.1).le, (hR ht.1.1).trans (le_max_left _ _)⟩, ht.1.2⟩
  have hFact_pos : Fact ⊆ Ioi 0 := hFact_sub.trans hF
  have hFact_cpt : IsCompact Fact := hFact_fin.isCompact
  have hmeas_iff : ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (Fact ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0 := by
    intro meas
    constructor
    · intro h
      refine measure_mono_null ?_ h
      exact compl_subset_compl.mpr (union_subset_union_left _ hFact_sub)
    · intro h
      have hae := hsupp meas h
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hae] with t ⟨htX, htz⟩
      rw [mem_compl_iff, not_not]
      rcases lt_or_ge t TF with hlt | hge
      · refine Or.inl ⟨⟨?_, htz⟩, ?_, hlt⟩
        · rcases htX with htF | htIci
          · exact htF
          · exact absurd (mem_Ici.1 htIci) (not_le.2 hlt)
        · rcases htX with htF | htIci
          · exact hF htF
          · exact absurd (mem_Ici.1 htIci) (not_le.2 hlt)
      · exact Or.inr hge
  have hgap_sub : constrainedGaps prob cTilde F ⊆ constrainedGaps prob cTilde Fact := by
    intro τ ⟨hτ, g, hg1, hg2, hg3⟩
    exact ⟨hτ, g, hg1, hg2, fun t ht => hg3 t (by
      rcases ht with ht | ht
      · exact Or.inl (hFact_sub ht)
      · exact Or.inr ht)⟩
  have hne_act : (constrainedGaps prob cTilde Fact).Nonempty := hne.mono hgap_sub
  have hle1 : constrainedThreshold prob cTilde Fact ≤ TF :=
    csInf_le_csInf ⟨0, fun t ht => ht.1.le⟩ hne hgap_sub
  have hle2 : TF ≤ constrainedThreshold prob cTilde Fact :=
    le_constrainedThreshold_of_crossingMeasure prob hc_pos hc hne_act meas₀
      ((hmeas_iff meas₀).2 hν₀)
  exact ⟨hFact_fin, le_antisymm hle1 hle2, hmeas_iff⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.constrainedThreshold_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.constrainedThreshold_notMem

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.activeSet_primal_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.activeSet_primal_reduction

end FormalResearch.ModularBootstrap.FixedWeight

/-! ### Atomic shift sources (`FloorData.At` and `CommonSource`) -/

namespace FormalResearch.ModularBootstrap.Mixtures

open Crossing Duality FixedWeight

/-- **Disjointness of the optimal threshold from `F`** (`ds:primal`(c)) under any floor
`Fl.At (c̃ / 12)`: for any compact `F ⊂ (0, ∞)`, `T_F ∉ F`. -/
theorem constrainedThresholdS_notMem_floor {src : ShiftSource} {Fl : FloorData src} {cTilde : ℝ}
    (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    constrainedThresholdS src cTilde F ∉ F := by
  classical
  obtain ⟨β₀, S₀⟩ := SourceDualSetupCore.exists_of_floor hAt one_pos
  set TF : ℝ := constrainedThresholdS src cTilde F with hTF
  have hTV := T_V_pos_of_floor hAt
  obtain ⟨⟨hle, hne⟩, ⟨hTFpos, meas, hν⟩, -, -⟩ := theorem_E_b_compact_src hAt hFc hF hTV
  obtain ⟨-, gs, ⟨-, -, -, -, hzero, -, -⟩, hsupp, -, -⟩ := theorem_primal_floor hAt hFc hF
  intro hmem
  have hae := hsupp meas hν
  set Zf : Set ℝ := {t | 0 ≤ t ∧ gs t = 0} ∩ Icc 0 (TF + 1) ∩ Ioi TF with hZf
  have hZfin : Zf.Finite := (hzero (TF + 1)).subset fun t ht => ⟨ht.1.2, ht.1.1.2⟩
  have hTFn : TF ∉ Zf := fun h => lt_irrefl _ (mem_Ioi.1 h.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZfin.isClosed.isOpen_compl TF hTFn
  set ε' : ℝ := min ε 1 with hε'
  have hε'pos : 0 < ε' := lt_min hε one_pos
  have hbad : meas.ν {t | ¬ (t ∈ F ∪ Ici TF ∧ gs t = 0)} = 0 := ae_iff.1 hae
  have hIoo : meas.ν (Ioo TF (TF + ε')) = 0 := by
    refine measure_mono_null (fun t ht => ?_) hbad
    rintro ⟨-, hz⟩
    have hmemZ : t ∈ Zf := ⟨⟨⟨by linarith only [hTFpos, ht.1], hz⟩,
      by linarith only [hTFpos, ht.1],
      by have := min_le_right ε 1; linarith only [this, ht.2]⟩, ht.1⟩
    have hball_mem : t ∈ Metric.ball TF ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left ε 1
      constructor <;> linarith only [this, ht.1, ht.2]
    exact hball hball_mem hmemZ
  have hν2 : meas.ν (F ∪ Ici (TF + ε'))ᶜ = 0 := by
    refine measure_mono_null (fun t ht => ?_) (measure_union_null hν hIoo)
    have hnF : t ∉ F := fun h => ht (Or.inl h)
    have hlt : t < TF + ε' := lt_of_not_ge fun h => ht (Or.inr h)
    rcases lt_trichotomy t TF with h | rfl | h
    · refine Or.inl fun hh => ?_
      rcases hh with hh | hh
      · exact hnF hh
      · exact absurd (mem_Ici.1 hh) (not_le.2 h)
    · exact absurd hmem hnF
    · exact Or.inr ⟨h, hlt⟩
  have hle' := le_constrainedThresholdS_of_crossingMeasure src S₀ hAt.crossingBounds hne meas hν2
  linarith only [hle', hε'pos]

/-- **Disjointness of the optimal threshold from `F`** (`ds:primal`(c)) for `CommonSource`. -/
theorem constrainedThresholdS_notMem_src (C : CommonSource) {cTilde : ℝ}
    (hc : 12 * C.a₀ ≤ cTilde) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    constrainedThresholdS C.src cTilde F ∉ F :=
  constrainedThresholdS_notMem_floor (C.at_ (by linarith only [hc])) hFc hF

/-- **Active-set reduction** (`ds:primal`(b)) under any floor `Fl.At (c̃ / 12)`:
`F_act = F ∩ {gs = 0} ∩ (0, T_F)` is finite, `T_{F_act} = T_F`, and the attaining crossing
measures on `F_act ∪ [T_F, ∞)` are identical to those on `F ∪ [T_F, ∞)`. -/
theorem activeSetS_primal_reduction_floor {src : ShiftSource} {Fl : FloorData src} {cTilde : ℝ}
    (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) {gs : ℝ → ℝ}
    (hzero : ∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite)
    (hsupp : ∀ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
        ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici (constrainedThresholdS src cTilde F) ∧ gs t = 0) :
    let TF := constrainedThresholdS src cTilde F
    let Fact := activeSet F gs TF
    Fact.Finite ∧
    constrainedThresholdS src cTilde Fact = TF ∧
    ∀ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (Fact ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0 := by
  obtain ⟨β₀, S₀⟩ := SourceDualSetupCore.exists_of_floor hAt one_pos
  set TF : ℝ := constrainedThresholdS src cTilde F with hTF
  set Fact : Set ℝ := activeSet F gs TF with hFact
  have hTV := T_V_pos_of_floor hAt
  obtain ⟨⟨hle, hne⟩, ⟨hTFpos, meas₀, hν₀⟩, -, -⟩ := theorem_E_b_compact_src hAt hFc hF hTV
  have hFact_sub : Fact ⊆ F := fun t ht => ht.1.1
  have hFact_fin : Fact.Finite := by
    obtain ⟨R, hR⟩ := hFc.bddAbove
    refine (hzero (max R 0)).subset fun t ht => ?_
    refine ⟨⟨(hF ht.1.1).le, (hR ht.1.1).trans (le_max_left _ _)⟩, ht.1.2⟩
  have hmeas_iff : ∀ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (Fact ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0 := by
    intro meas
    constructor
    · intro h
      refine measure_mono_null ?_ h
      exact compl_subset_compl.mpr (union_subset_union_left _ hFact_sub)
    · intro h
      have hae := hsupp meas h
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hae] with t ⟨htX, htz⟩
      rw [mem_compl_iff, not_not]
      rcases lt_or_ge t TF with hlt | hge
      · refine Or.inl ⟨⟨?_, htz⟩, ?_, hlt⟩
        · rcases htX with htF | htIci
          · exact htF
          · exact absurd (mem_Ici.1 htIci) (not_le.2 hlt)
        · rcases htX with htF | htIci
          · exact hF htF
          · exact absurd (mem_Ici.1 htIci) (not_le.2 hlt)
      · exact Or.inr hge
  have hgap_sub : constrainedGapsS src cTilde F ⊆ constrainedGapsS src cTilde Fact := by
    intro τ ⟨hτ, g, hg1, hg2, hg3⟩
    exact ⟨hτ, g, hg1, hg2, fun t ht => hg3 t (by
      rcases ht with ht | ht
      · exact Or.inl (hFact_sub ht)
      · exact Or.inr ht)⟩
  have hne_act : (constrainedGapsS src cTilde Fact).Nonempty := hne.mono hgap_sub
  have hle1 : constrainedThresholdS src cTilde Fact ≤ TF :=
    csInf_le_csInf ⟨0, fun t ht => ht.1.le⟩ hne hgap_sub
  have hle2 : TF ≤ constrainedThresholdS src cTilde Fact :=
    le_constrainedThresholdS_of_crossingMeasure src S₀ hAt.crossingBounds hne_act meas₀
      ((hmeas_iff meas₀).2 hν₀)
  exact ⟨hFact_fin, le_antisymm hle1 hle2, hmeas_iff⟩

/-- **Active-set reduction** (`ds:primal`(b)) for `CommonSource`. -/
theorem activeSetS_primal_reduction_src (C : CommonSource) {cTilde : ℝ}
    (hc : 12 * C.a₀ ≤ cTilde) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) {gs : ℝ → ℝ}
    (hzero : ∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite)
    (hsupp : ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThresholdS C.src cTilde F))ᶜ = 0 →
        ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici (constrainedThresholdS C.src cTilde F) ∧ gs t = 0) :
    let TF := constrainedThresholdS C.src cTilde F
    let Fact := activeSet F gs TF
    Fact.Finite ∧
    constrainedThresholdS C.src cTilde Fact = TF ∧
    ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
      meas.ν (Fact ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0 :=
  activeSetS_primal_reduction_floor (C.at_ (by linarith only [hc])) hFc hF hzero hsupp

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.constrainedThresholdS_notMem_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.constrainedThresholdS_notMem_floor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.constrainedThresholdS_notMem_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.constrainedThresholdS_notMem_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.activeSetS_primal_reduction_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.activeSetS_primal_reduction_floor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.activeSetS_primal_reduction_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.activeSetS_primal_reduction_src

end FormalResearch.ModularBootstrap.Mixtures
