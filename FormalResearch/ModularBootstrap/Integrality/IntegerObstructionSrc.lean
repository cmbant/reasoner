module

public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction
public import FormalResearch.ModularBootstrap.Mixtures.Duality

/-!
# Attainment of Integer Optima for Sources and Mixtures (`int:obstr`(a), `integrality.tex`)

`CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-4 (`int:obstr`(a)), beyond the
fixed-weight setting `(H_w)` of `Integrality/IntegerObstruction.lean`:

* `int_obstr_a_floor`, `int_obstr_a_primal_floor`: any `src : ShiftSource` with a comparison floor
  `Fl : FloorData src` at the charge (`Fl.At (c̃/12)`), the finitely-atomic dominated source class of
  `ds:source-floor`.
* `int_obstr_a_src`, `int_obstr_a_primal_src`: the fixed-charge class `(H_{w,λ})`,
  `C : CommonSource`, `12 C.a₀ ≤ c̃`.
* `int_obstr_a_mixture`, `int_obstr_a_primal_mixture`: positive finite mixtures `M : MixtureData`
  in setting `(H_{w,mix})`, with rebased charge `a' = c̃/12 - r_min > 0`, `a' ≥ S'_max`
  (`M.rebase.Smax`), stated for the un-rebased `M.toSource` at charge `c̃`; the integer-weight
  property transfers through `crossingMeasure_of_rebase`/`rebase_crossingMeasure`, which keep the
  underlying measure `ν`.

Definitions: `constrainedIntGapsS`, `constrainedIntThresholdS` (`T_ℤ`), `constrainedDeltaBestS`
(`Δ_best^ℝ = c̃/12 + T_F`), `constrainedDeltaBestIntS` (`Δ_best^ℤ = c̃/12 + T_ℤ`).

Scope and limitations: general (non-atomic) source measures `λ` are not formalised
(`FloorData`/`ShiftSource` are finitely atomic with a floor `d_λ V_{w,Q_0}`); no new hypotheses
beyond those of `ds:E`, `ds:primal`; the fixed-weight `int_obstr_a` is not rederived from this
file (its measure structure `AdmissibleCrossingMeasure` is a different structure from
`SourceCrossingMeasure (ofProblem prob)`). Statements are in the paper's class **proved**.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Mixtures

section Defs

variable (src : ShiftSource) (cTilde : ℝ) (F : Set ℝ)

/-- Gaps `τ > 0` at which a locally finite positive integer-weighted crossing measure of `src` at
charge `c̃/12`, carried by `F ∪ [τ, ∞)`, exists. -/
def constrainedIntGapsS : Set ℝ :=
  {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure src (cTilde / 12),
    meas.ν (F ∪ Ici τ)ᶜ = 0 ∧ IsIntegerCounting meas.ν}

/-- The supremal integer terminal threshold `T_ℤ` on `F ∪ [τ, ∞)`. -/
noncomputable def constrainedIntThresholdS : ℝ :=
  sSup (constrainedIntGapsS src cTilde F)

/-- The constrained real optimal dimension `Δ_best^ℝ = c̃/12 + T_F`. -/
noncomputable def constrainedDeltaBestS : ℝ :=
  cTilde / 12 + constrainedThresholdS src cTilde F

/-- The constrained integer optimal dimension `Δ_best^ℤ = c̃/12 + T_ℤ`. -/
noncomputable def constrainedDeltaBestIntS : ℝ :=
  cTilde / 12 + constrainedIntThresholdS src cTilde F

end Defs

/-- The two criteria of `int:obstr`(a), from attainment of `T_ℤ` and `T_ℤ ≤ T_F`. -/
lemma int_iff_clauses (src : ShiftSource) (cTilde : ℝ) (F : Set ℝ)
    (hG : IsGreatest (constrainedIntGapsS src cTilde F) (constrainedIntThresholdS src cTilde F))
    (hle : constrainedIntThresholdS src cTilde F ≤ constrainedThresholdS src cTilde F) :
    ((constrainedDeltaBestIntS src cTilde F = constrainedDeltaBestS src cTilde F) ↔
      ∃ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((constrainedDeltaBestIntS src cTilde F < constrainedDeltaBestS src cTilde F) ↔
      ∀ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) := by
  obtain ⟨⟨hTZ_pos, meas', hsupp', hint'⟩, hub⟩ := hG
  have hiff_eq : (constrainedDeltaBestIntS src cTilde F = constrainedDeltaBestS src cTilde F) ↔
      ∃ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν := by
    unfold constrainedDeltaBestIntS constrainedDeltaBestS
    rw [add_right_inj]
    constructor
    · intro heq
      rw [heq] at hsupp'
      exact ⟨meas', hsupp', hint'⟩
    · rintro ⟨meas, hν, hint⟩
      have hTF_pos : 0 < constrainedThresholdS src cTilde F := lt_of_lt_of_le hTZ_pos hle
      exact le_antisymm hle (hub ⟨hTF_pos, meas, hν, hint⟩)
  refine ⟨hiff_eq, ?_⟩
  have hle' : constrainedDeltaBestIntS src cTilde F ≤ constrainedDeltaBestS src cTilde F := by
    unfold constrainedDeltaBestIntS constrainedDeltaBestS
    linarith
  rw [lt_iff_le_and_ne, and_iff_right hle', ne_eq, hiff_eq]
  push Not
  rfl

section Floor

/-- **Theorem INT-4(a)** (`integrality.tex`, `int:obstr`(a)) for a source `src` with a comparison
floor at the charge: if some integer-degeneracy crossing spectrum with positive terminal threshold
on `F ∪ [τ, ∞)` exists (`F ⊂ (0, ∞)` compact, possibly empty), then `T_ℤ` is attained
(`IsGreatest`), `0 < T_ℤ ≤ T_F`, `0 < T_V`, and `Δ_best^ℤ = Δ_best^ℝ` iff some attaining real
crossing measure is integer-weighted (equivalently `Δ_best^ℤ < Δ_best^ℝ` iff none is). -/
theorem int_obstr_a_floor {src : ShiftSource} {Fl : FloorData src} {cTilde : ℝ}
    (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS src cTilde F).Nonempty) :
    (0 < constrainedIntThresholdS src cTilde F ∧
      constrainedIntThresholdS src cTilde F ≤ constrainedThresholdS src cTilde F ∧
      0 < src.T_V cTilde) ∧
    IsGreatest (constrainedIntGapsS src cTilde F) (constrainedIntThresholdS src cTilde F) ∧
    ((constrainedDeltaBestIntS src cTilde F = constrainedDeltaBestS src cTilde F) ↔
      ∃ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((constrainedDeltaBestIntS src cTilde F < constrainedDeltaBestS src cTilde F) ↔
      ∀ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) := by
  classical
  set TZ : ℝ := constrainedIntThresholdS src cTilde F with hTZ
  set TF : ℝ := constrainedThresholdS src cTilde F with hTF
  have hcb : CrossingBounds src (cTilde / 12) := hAt.crossingBounds
  have hTV_pos : 0 < src.T_V cTilde := T_V_pos_of_floor hAt
  obtain ⟨-, -, hTFmax, -⟩ := theorem_E_b_compact_src hAt hFc hF hTV_pos
  have hbdd : BddAbove (constrainedIntGapsS src cTilde F) := by
    refine ⟨TF, ?_⟩
    rintro τ ⟨hτ, meas, hν, -⟩
    exact hTFmax.2 ⟨hτ, meas, hν⟩
  obtain ⟨τ₀, hτ₀_mem⟩ := id hneZ
  have hTZ_pos : 0 < TZ := lt_of_lt_of_le hτ₀_mem.1 (le_csSup hbdd hτ₀_mem)
  have hTZ_le_TF : TZ ≤ TF := by
    refine csSup_le hneZ ?_
    rintro τ ⟨hτ, meas, hν, -⟩
    exact hTFmax.2 ⟨hτ, meas, hν⟩
  obtain ⟨m, hm, hFm⟩ := exists_pos_lower_bound hFc hF
  set T₀ : ℝ := min m (TZ / 2) with hT₀def
  have hT₀pos : 0 < T₀ := lt_min hm (half_pos hTZ_pos)
  have hT₀TZ : T₀ < TZ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hTZ_pos)
  have hF0 : F ⊆ Ici T₀ := fun t ht => (min_le_left _ _).trans (hFm ht)
  obtain ⟨β₀, S⟩ := SourceDualSetupCore.exists_of_floor hAt hT₀pos
  let σ : ℕ → ℝ := fun k => TZ - (TZ - T₀) / (k + 2)
  have hσ0 : ∀ k, T₀ ≤ σ k := fun k => by
    have : (TZ - T₀) / (k + 2) ≤ TZ - T₀ :=
      div_le_self (by linarith) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    show T₀ ≤ TZ - (TZ - T₀) / (k + 2); linarith
  have hσlt : ∀ k, σ k < TZ := fun k => by
    have : 0 < (TZ - T₀) / (k + 2) :=
      div_pos (by linarith) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    show TZ - (TZ - T₀) / (k + 2) < TZ; linarith
  have hσmono : Monotone σ := by
    refine monotone_nat_of_le_succ fun k => ?_
    show TZ - (TZ - T₀) / (k + 2) ≤ TZ - (TZ - T₀) / ((k + 1 : ℕ) + 2)
    have h1 : (TZ - T₀) / (((k + 1 : ℕ) : ℝ) + 2) ≤ (TZ - T₀) / (k + 2) := by
      refine div_le_div_of_nonneg_left (by linarith)
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) ?_
      push_cast; linarith
    linarith
  have hpick : ∀ k : ℕ, ∃ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (F ∪ Ici (σ k))ᶜ = 0 ∧ IsIntegerCounting meas.ν := fun k => by
    obtain ⟨τ, hτ_mem, hστ⟩ := (lt_csSup_iff hbdd hneZ).1 (hσlt k)
    obtain ⟨-, meas, hν, hint⟩ := hτ_mem
    refine ⟨meas, measure_mono_null (compl_subset_compl.2
      (union_subset_union_right F (Ici_subset_Ici.2 hστ.le))) hν, hint⟩
  choose meas hmsupp hmint using hpick
  let X : ℕ → Set ℝ := fun k => F ∪ Ici (σ k)
  have hXc : ∀ k, IsClosed (X k) := fun k => hFc.isClosed.union isClosed_Ici
  have hXa : Antitone X := fun j k hjk => union_subset_union_right F (Ici_subset_Ici.2 (hσmono hjk))
  have hX0 : X 0 ⊆ Ici T₀ := union_subset hF0 (Ici_subset_Ici.2 (hσ0 0))
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨meas', hlim, hsupp', -, -⟩ :=
    theorem_E_a_compactness_src src S hcb hXc hXa hX0 meas hmsupp 𝒰 h𝒰
  have hInter : (⋂ k, X k) = F ∪ Ici TZ := by
    refine Subset.antisymm (fun y hy => ?_) (fun y hy => mem_iInter.2 fun k => ?_)
    · by_cases hyF : y ∈ F
      · exact Or.inl hyF
      · refine Or.inr ?_
        have hall : ∀ k, σ k ≤ y := fun k => by
          rcases mem_iInter.1 hy k with h | h
          · exact absurd h hyF
          · exact h
        by_contra hlt0
        have hlt : y < TZ := by simpa using hlt0
        obtain ⟨k, hk⟩ := exists_nat_gt ((TZ - T₀) / (TZ - y))
        have hpos : 0 < TZ - y := by linarith
        have : (TZ - T₀) / (k + 2) < TZ - y := by
          rw [div_lt_iff₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)]
          have := (div_lt_iff₀ hpos).mp hk
          nlinarith
        have h2 := hall k
        have : y < σ k := by show y < TZ - (TZ - T₀) / (k + 2); linarith
        linarith
    · rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (le_trans (hσlt k).le hy)
  rw [hInter] at hsupp'
  have := isFiniteMeasureOnCompacts_src src meas'
  have hmeas'_int : IsIntegerCounting meas'.ν := isIntegerCounting_of_vagueLimit hmint hlim
  have hmemZ : TZ ∈ constrainedIntGapsS src cTilde F := ⟨hTZ_pos, meas', hsupp', hmeas'_int⟩
  have hGreatest : IsGreatest (constrainedIntGapsS src cTilde F) TZ :=
    ⟨hmemZ, fun τ hτ => le_csSup hbdd hτ⟩
  obtain ⟨hiff_eq, hiff_lt⟩ := int_iff_clauses src cTilde F hGreatest hTZ_le_TF
  exact ⟨⟨hTZ_pos, hTZ_le_TF, hTV_pos⟩, hGreatest, hiff_eq, hiff_lt⟩

/-- **Theorem INT-4(a), primal-atomicity form** for a source with a comparison floor: every
attaining real crossing measure on `F ∪ [T_F, ∞)` is locally finite atomic, and
`Δ_best^ℤ < Δ_best^ℝ` iff every attaining real crossing measure has an atom of non-integer
weight. -/
theorem int_obstr_a_primal_floor {src : ShiftSource} {Fl : FloorData src} {cTilde : ℝ}
    (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS src cTilde F).Nonempty) :
    (∀ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
      ∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
    ((constrainedDeltaBestIntS src cTilde F < constrainedDeltaBestS src cTilde F) ↔
      ∀ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
        ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) := by
  obtain ⟨-, -, -, hiff_lt⟩ := int_obstr_a_floor hAt hFc hF hneZ
  obtain ⟨-, gs, -, -, hprim_loc, -⟩ := theorem_primal_floor hAt hFc hF
  refine ⟨fun meas hν => (hprim_loc meas hν).1, ?_⟩
  rw [hiff_lt]
  refine forall₂_congr fun meas hν => ?_
  obtain ⟨Z, hZfin, hνZ⟩ := (hprim_loc meas hν).1
  constructor
  · intro hnot
    by_contra hcon
    push Not at hcon
    exact hnot (isIntegerCounting_of_locallyFinite_singletons meas.supp_nonneg hZfin hνZ hcon)
  · rintro ⟨x, -, hxne⟩ hint
    obtain ⟨n, hn⟩ := isIntegerCounting_singletons_of_isIntegerCounting hint x
    exact hxne n hn

end Floor

/-- **Theorem INT-4(a)** for the fixed-charge class `(H_{w,λ})`
(`C : CommonSource`, `12 C.a₀ ≤ c̃`). See `int_obstr_a_floor`. -/
theorem int_obstr_a_src (C : CommonSource) {cTilde : ℝ} (hc : 12 * C.a₀ ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS C.src cTilde F).Nonempty) :
    (0 < constrainedIntThresholdS C.src cTilde F ∧
      constrainedIntThresholdS C.src cTilde F ≤ constrainedThresholdS C.src cTilde F ∧
      0 < C.src.T_V cTilde) ∧
    IsGreatest (constrainedIntGapsS C.src cTilde F) (constrainedIntThresholdS C.src cTilde F) ∧
    ((constrainedDeltaBestIntS C.src cTilde F = constrainedDeltaBestS C.src cTilde F) ↔
      ∃ meas : SourceCrossingMeasure C.src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS C.src cTilde F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((constrainedDeltaBestIntS C.src cTilde F < constrainedDeltaBestS C.src cTilde F) ↔
      ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS C.src cTilde F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) :=
  int_obstr_a_floor (C.at_ (by linarith)) hFc hF hneZ

/-- **Theorem INT-4(a), primal-atomicity form** for `C : CommonSource`, `12 C.a₀ ≤ c̃`. -/
theorem int_obstr_a_primal_src (C : CommonSource) {cTilde : ℝ} (hc : 12 * C.a₀ ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS C.src cTilde F).Nonempty) :
    (∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThresholdS C.src cTilde F))ᶜ = 0 →
      ∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
    ((constrainedDeltaBestIntS C.src cTilde F < constrainedDeltaBestS C.src cTilde F) ↔
      ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS C.src cTilde F))ᶜ = 0 →
        ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) :=
  int_obstr_a_primal_floor (C.at_ (by linarith)) hFc hF hneZ

section Mixture

private lemma rebase_isFeasibleOn_iff (M : MixtureData) {a : ℝ} {X : Set ℝ} {g : ℝ → ℝ} :
    M.rebase.toSource.IsFeasibleOn (a - M.rmin) X g ↔ M.toSource.IsFeasibleOn a X g := by
  unfold ShiftSource.IsFeasibleOn
  rw [M.rebase_testClass_iff, M.rebase_gVac]

private lemma rebase_constrainedGapsS (M : MixtureData) (cTilde : ℝ) (F : Set ℝ) :
    constrainedGapsS M.rebase.toSource (cTilde - 12 * M.rmin) F =
      constrainedGapsS M.toSource cTilde F := by
  ext τ
  simp only [constrainedGapsS, mem_ofPred_eq, M.rebase_charge, rebase_isFeasibleOn_iff]

private lemma rebase_constrainedThresholdS (M : MixtureData) (cTilde : ℝ) (F : Set ℝ) :
    constrainedThresholdS M.rebase.toSource (cTilde - 12 * M.rmin) F =
      constrainedThresholdS M.toSource cTilde F := by
  unfold constrainedThresholdS
  rw [rebase_constrainedGapsS]

private lemma rebase_constrainedIntGapsS (M : MixtureData) (cTilde : ℝ) (F : Set ℝ) :
    constrainedIntGapsS M.rebase.toSource (cTilde - 12 * M.rmin) F =
      constrainedIntGapsS M.toSource cTilde F := by
  ext τ
  simp only [constrainedIntGapsS, mem_ofPred_eq]
  rw [M.rebase_charge cTilde]
  exact and_congr_right fun _ =>
    ⟨fun ⟨m, hm⟩ => ⟨crossingMeasure_of_rebase M m, hm⟩,
      fun ⟨m, hm⟩ => ⟨rebase_crossingMeasure M m, hm⟩⟩

private lemma rebase_constrainedIntThresholdS (M : MixtureData) (cTilde : ℝ) (F : Set ℝ) :
    constrainedIntThresholdS M.rebase.toSource (cTilde - 12 * M.rmin) F =
      constrainedIntThresholdS M.toSource cTilde F := by
  unfold constrainedIntThresholdS
  rw [rebase_constrainedIntGapsS]

/-- **Theorem INT-4(a)** (`integrality.tex`, `int:obstr`(a)) for a positive finite mixture
`M : MixtureData` in setting `(H_{w,mix})`, with rebased charge `a' = c̃/12 - r_min > 0` and
`a' ≥ S'_max`, stated for the un-rebased `M.toSource` at charge `c̃` (same dimension shift `c̃/12`
in both optima). See `int_obstr_a_floor`. -/
theorem int_obstr_a_mixture (M : MixtureData) {cTilde : ℝ}
    (hc_pos : 0 < cTilde - 12 * M.rmin) (hc : 12 * M.rebase.Smax ≤ cTilde - 12 * M.rmin)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS M.toSource cTilde F).Nonempty) :
    (0 < constrainedIntThresholdS M.toSource cTilde F ∧
      constrainedIntThresholdS M.toSource cTilde F ≤ constrainedThresholdS M.toSource cTilde F ∧
      0 < M.toSource.T_V cTilde) ∧
    IsGreatest (constrainedIntGapsS M.toSource cTilde F)
      (constrainedIntThresholdS M.toSource cTilde F) ∧
    ((constrainedDeltaBestIntS M.toSource cTilde F = constrainedDeltaBestS M.toSource cTilde F) ↔
      ∃ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource cTilde F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((constrainedDeltaBestIntS M.toSource cTilde F < constrainedDeltaBestS M.toSource cTilde F) ↔
      ∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource cTilde F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hAt : (M.rebase.floorData i₀).At ((cTilde - 12 * M.rmin) / 12) :=
    M.rebase.floorAt hi₀ (by linarith) (by linarith)
  have hgap := rebase_constrainedIntGapsS M cTilde F
  have h := int_obstr_a_floor hAt hFc hF (hgap ▸ hneZ)
  have hTF := rebase_constrainedThresholdS M cTilde F
  have hTZ := rebase_constrainedIntThresholdS M cTilde F
  have hTV := M.rebase_T_V cTilde
  obtain ⟨⟨h1, h2, h3⟩, h4, -, -⟩ := h
  rw [hTZ] at h1 h2 h4
  rw [hTF] at h2
  rw [hTV] at h3
  rw [hgap] at h4
  exact ⟨⟨h1, h2, h3⟩, h4, int_iff_clauses M.toSource cTilde F h4 h2⟩

/-- **Theorem INT-4(a), primal-atomicity form** for a positive finite mixture `M : MixtureData`
(rebased charge hypotheses as in `int_obstr_a_mixture`), for `M.toSource` at charge `c̃`. -/
theorem int_obstr_a_primal_mixture (M : MixtureData) {cTilde : ℝ}
    (hc_pos : 0 < cTilde - 12 * M.rmin) (hc : 12 * M.rebase.Smax ≤ cTilde - 12 * M.rmin)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS M.toSource cTilde F).Nonempty) :
    (∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThresholdS M.toSource cTilde F))ᶜ = 0 →
      ∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
    ((constrainedDeltaBestIntS M.toSource cTilde F < constrainedDeltaBestS M.toSource cTilde F) ↔
      ∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource cTilde F))ᶜ = 0 →
        ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hAt : (M.rebase.floorData i₀).At ((cTilde - 12 * M.rmin) / 12) :=
    M.rebase.floorAt hi₀ (by linarith) (by linarith)
  have hgap := rebase_constrainedIntGapsS M cTilde F
  have h := int_obstr_a_primal_floor hAt hFc hF (hgap ▸ hneZ)
  have hTF := rebase_constrainedThresholdS M cTilde F
  have hTZ := rebase_constrainedIntThresholdS M cTilde F
  have hlt : constrainedDeltaBestIntS M.toSource cTilde F < constrainedDeltaBestS M.toSource cTilde F ↔
      constrainedDeltaBestIntS M.rebase.toSource (cTilde - 12 * M.rmin) F <
        constrainedDeltaBestS M.rebase.toSource (cTilde - 12 * M.rmin) F := by
    simp only [constrainedDeltaBestIntS, constrainedDeltaBestS, hTZ, hTF, add_lt_add_iff_left]
  rw [M.rebase_charge cTilde, hTF] at h
  rw [hlt]
  refine ⟨fun meas hν => h.1 (rebase_crossingMeasure M meas) hν, ?_⟩
  constructor
  · intro hh meas hν
    exact h.2.mp hh (rebase_crossingMeasure M meas) hν
  · intro hh
    refine h.2.mpr fun meas hν => ?_
    exact hh (crossingMeasure_of_rebase M meas) hν

end Mixture

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_obstr_a_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_obstr_a_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_obstr_a_primal_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_obstr_a_primal_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_obstr_a_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_obstr_a_src

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_obstr_a_primal_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_obstr_a_primal_src

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_obstr_a_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_obstr_a_mixture

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_obstr_a_primal_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_obstr_a_primal_mixture

end FormalResearch.ModularBootstrap.Integrality
