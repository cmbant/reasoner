module

public import FormalResearch.ModularBootstrap.Integrality.IntegerObstructionSrc
public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedPrimal
public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedBridge

/-!
# Attainment of Integer Optima for General Dominated Sources (`int:obstr`(a), `integrality.tex`)

Formalizes Theorem INT-4(a) (`CFT/modular_bootstrap/paper/integrality.tex`, `int:obstr`(a),
lines 589–605) in the full standing class `(H_{w, λ})` (`D : DominatedSource`, arbitrary finite
real signed Borel measure `λ` on `[0, S_λ]`), removing the finitely-atomic `ShiftSource`
restriction of `Integrality/IntegerObstructionSrc.lean`:

* `DominatedSource.constrainedIntGaps`, `constrainedIntThreshold` (`T_ℤ`),
  `constrainedDeltaBest` (`Δ_best^ℝ = a + T_F`),
  `constrainedDeltaBestInt` (`Δ_best^ℤ = a + T_ℤ`).
* `DominatedSource.crossingMeasure_isFiniteMeasureOnCompacts`: every `D.CrossingMeasure` is
  finite on compact sets.
* `DominatedSource.exists_vagueLimit_crossingMeasure`: decreasing-support vague compactness
  (`ds:E`(a)) for sequences of `D.CrossingMeasure`.
* `DominatedSource.int_obstr_a_dom`: **Theorem INT-4(a)** (`int:obstr`(a)) for arbitrary
  `D : DominatedSource` and compact `F ⊂ (0, ∞)` (possibly empty): whenever at least one
  integer-degeneracy crossing spectrum on `F ∪ [τ, ∞)` with `τ > 0` exists, `T_ℤ` is attained
  (`IsGreatest`), `0 < T_ℤ ≤ T_F`, `0 < T_V`, and `Δ_best^ℤ = Δ_best^ℝ` iff some attaining real
  crossing measure is integer-weighted (equivalently `Δ_best^ℤ < Δ_best^ℝ` iff none is).
* `DominatedSource.int_obstr_a_primal_dom`: **Theorem INT-4(a), primal-atomicity form** via
  `D.theorem_primal_dom` (`ds:primal`): every attaining real crossing measure on `F ∪ [T_F, ∞)`
  is locally finite atomic, and `Δ_best^ℤ < Δ_best^ℝ` iff every attaining real crossing measure
  has an atom of non-integer weight.
* `int_obstr_a_floor_of_dom`, `int_obstr_a_primal_floor_of_dom`: the finitely-atomic
  `ShiftSource` theorems `int_obstr_a_floor` and `int_obstr_a_primal_floor` re-derived as
  corollaries through `DominatedSource.ofFloorAt`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Mixtures

namespace DominatedSource

section Defs

variable (D : DominatedSource) (F : Set ℝ)

/-- Gaps `τ > 0` at which a locally finite positive integer-weighted crossing measure of `D`,
carried by `F ∪ [τ, ∞)`, exists. -/
def constrainedIntGaps : Set ℝ :=
  {τ : ℝ | 0 < τ ∧ ∃ meas : D.CrossingMeasure,
    meas.ν (F ∪ Ici τ)ᶜ = 0 ∧ IsIntegerCounting meas.ν}

/-- The supremal integer terminal threshold `T_ℤ` on `F ∪ [τ, ∞)` for `D : DominatedSource`. -/
noncomputable def constrainedIntThreshold : ℝ :=
  sSup (D.constrainedIntGaps F)

/-- The constrained real optimal dimension `Δ_best^ℝ = a + T_F = c̃/12 + T_F` for `D`. -/
noncomputable def constrainedDeltaBest : ℝ :=
  D.a + D.constrainedThreshold F

/-- The constrained integer optimal dimension `Δ_best^ℤ = a + T_ℤ = c̃/12 + T_ℤ` for `D`. -/
noncomputable def constrainedDeltaBestInt : ℝ :=
  D.a + D.constrainedIntThreshold F

end Defs

/-- Every crossing measure of `D : DominatedSource` is finite on compact sets. -/
lemma crossingMeasure_isFiniteMeasureOnCompacts (D : DominatedSource) (meas : D.CrossingMeasure) :
    IsFiniteMeasureOnCompacts meas.ν := by
  refine ⟨fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨R, -, hR⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  have hsplit : K ⊆ Iio 0 ∪ Icc 0 (max R 0) := fun x hx => by
    rcases lt_or_ge x 0 with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨hge, (isMaxOn_iff.1 hR x hx).trans (le_max_left R 0)⟩
  calc meas.ν K ≤ meas.ν (Iio 0 ∪ Icc 0 (max R 0)) := measure_mono hsplit
    _ ≤ meas.ν (Iio 0) + meas.ν (Icc 0 (max R 0)) := measure_union_le _ _
    _ = meas.ν (Icc 0 (max R 0)) := by rw [meas.supp_nonneg, zero_add]
    _ < ⊤ := D.crossingMeasure_Ici_sub_lt_top meas Subset.rfl

/-- The two criteria of `int:obstr`(a) for `D : DominatedSource`, from attainment of `T_ℤ` and
`T_ℤ ≤ T_F`. -/
lemma int_iff_clauses_dom (D : DominatedSource) (F : Set ℝ)
    (hG : IsGreatest (D.constrainedIntGaps F) (D.constrainedIntThreshold F))
    (hle : D.constrainedIntThreshold F ≤ D.constrainedThreshold F) :
    ((D.constrainedDeltaBestInt F = D.constrainedDeltaBest F) ↔
      ∃ meas : D.CrossingMeasure,
        meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((D.constrainedDeltaBestInt F < D.constrainedDeltaBest F) ↔
      ∀ meas : D.CrossingMeasure,
        meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) := by
  obtain ⟨⟨hTZ_pos, meas', hsupp', hint'⟩, hub⟩ := hG
  have hiff_eq : (D.constrainedDeltaBestInt F = D.constrainedDeltaBest F) ↔
      ∃ meas : D.CrossingMeasure,
        meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν := by
    unfold constrainedDeltaBestInt constrainedDeltaBest
    rw [add_right_inj]
    constructor
    · intro heq
      rw [heq] at hsupp'
      exact ⟨meas', hsupp', hint'⟩
    · rintro ⟨meas, hν, hint⟩
      have hTF_pos : 0 < D.constrainedThreshold F := lt_of_lt_of_le hTZ_pos hle
      exact le_antisymm hle (hub ⟨hTF_pos, meas, hν, hint⟩)
  refine ⟨hiff_eq, ?_⟩
  have hle' : D.constrainedDeltaBestInt F ≤ D.constrainedDeltaBest F := by
    unfold constrainedDeltaBestInt constrainedDeltaBest
    linarith only [hle]
  rw [lt_iff_le_and_ne, and_iff_right hle', ne_eq, hiff_eq]
  push Not
  rfl

/-- Decreasing-support vague compactness (`ds:E`(a)) for sequences of `D.CrossingMeasure` bounded
away from `0` by `T₀ > 0`. -/
theorem exists_vagueLimit_crossingMeasure (D : DominatedSource) {T₀ : ℝ} (hT₀pos : 0 < T₀)
    {X : ℕ → Set ℝ} (hXc : ∀ j, IsClosed (X j)) (hXa : Antitone X) (hX0 : X 0 ⊆ Ici T₀)
    (meas : ℕ → D.CrossingMeasure) (hsupp : ∀ j, (meas j).ν (X j)ᶜ = 0)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ meas' : D.CrossingMeasure,
      IsVagueLimitAlong (𝒰 : Filter ℕ) (fun j => (meas j).ν) meas'.ν ∧
      meas'.ν (⋂ j, X j)ᶜ = 0 := by
  obtain ⟨β₁, hβ₁_pos, hβ₁_half, hvac_neg₁⟩ := D.exists_small_beta_gVac_neg
  obtain ⟨β₂, hβ₂_pos, hβ₂_half, hβ₂_t0⟩ := FixedWeight.exists_beta0 D.w hT₀pos
  set β₀ : ℝ := min β₁ β₂
  have hβ₀ : 0 < β₀ := lt_min hβ₁_pos hβ₂_pos
  have hβ₀2 : β₀ ≤ 1 / 2 := (min_le_left _ _).trans hβ₁_half
  have hβ₀1 : β₀ < 1 := by linarith only [hβ₀2]
  have ht0_le : t0Star D.w β₀ ≤ T₀ := by
    rw [t0Star_eq_t0 hβ₀ hβ₀1]
    calc FixedWeight.t0 D.w β₀ ≤ FixedWeight.t0 D.w β₂ :=
          FixedWeight.t0_mono D.w hβ₀ (min_le_right _ _) (by linarith only [hβ₂_half])
      _ = t0Star D.w β₂ := (t0Star_eq_t0 hβ₂_pos (by linarith only [hβ₂_half])).symm
      _ ≤ T₀ := hβ₂_t0
  have hvac_neg : ∀ {β : ℝ}, 0 < β → β ≤ β₀ → D.gVac (thermalDiff D.w β) < 0 := fun hβ hle =>
    hvac_neg₁ hβ (hle.trans (min_le_left _ _))
  have hC₀ : 0 < D.dualC0D β₀ := D.dualC0D_pos hβ₀ hvac_neg
  have hm_ge_all : ∀ t : ℝ, T₀ ≤ t → wStar D.a β₀ t ≤ FixedWeight.hMaj D.w D.a β₀ t := fun t ht =>
    FixedWeight.wStar_le_hMaj D.hw D.ha_pos hβ₀ hβ₀1 ht0_le ht
  have hwpos : ∀ y : ℝ, 0 < wTilde D.a β₀ T₀ y := fun y => wTilde_pos D.ha_pos hβ₀ hT₀pos y
  have : ∀ j, IsFiniteMeasureOnCompacts (meas j).ν := fun j =>
    D.crossingMeasure_isFiniteMeasureOnCompacts (meas j)
  have hbud : ∀ j, ∫⁻ y, ENNReal.ofReal (wTilde D.a β₀ T₀ y) ∂(meas j).ν ≤
      ENNReal.ofReal (D.dualC0D β₀) := fun j => by
    obtain ⟨hmem, hle⟩ := D.lemma_fwX_one_sided_dom (meas j) (D.hMaj_mem_TestClass β₀)
      (T := T₀) fun t ht => (wStar_pos D.ha_pos.le hβ₀ (hT₀pos.le.trans ht)).le.trans
        (hm_ge_all t ht)
    rw [IntegrableOn] at hmem
    rw [D.restrict_Ici_eq_self (meas j)] at hmem hle
    have haeT : ∀ᵐ t ∂(meas j).ν, T₀ ≤ t := by
      have := measure_eq_zero_iff_ae_notMem.1 (hsupp j)
      exact this.mono fun t ht => ((hXa (Nat.zero_le j)).trans hX0) (Set.notMem_compl_iff.1 ht)
    have hint_w : Integrable (wTilde D.a β₀ T₀) (meas j).ν := by
      refine hmem.mono' (continuous_wTilde (β₀ := β₀) D.ha_pos hT₀pos).aestronglyMeasurable ?_
      filter_upwards [haeT] with t ht
      rw [Real.norm_of_nonneg (hwpos t).le, wTilde_of_le ht]
      exact hm_ge_all t ht
    have hof : ENNReal.ofReal (∫ t, wTilde D.a β₀ T₀ t ∂(meas j).ν) =
        ∫⁻ t, ENNReal.ofReal (wTilde D.a β₀ T₀ t) ∂(meas j).ν :=
      ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun t => (hwpos t).le)
    rw [← hof]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_w : ∫ t, wTilde D.a β₀ T₀ t ∂(meas j).ν ≤
        ∫ t, FixedWeight.hMaj D.w D.a β₀ t ∂(meas j).ν :=
      integral_mono_ae hint_w hmem (haeT.mono fun t ht => by
        rw [wTilde_of_le ht]; exact hm_ge_all t ht)
    unfold dualC0D
    linarith only [hle_w, hle]
  have hmom : ∀ j (β : Ioi (0 : ℝ)), ∫ y, fTilde D.w T₀ β.1 y ∂(meas j).ν =
      -D.gVac (thermalDiff D.w β.1) := fun j β => by
    have haeT : ∀ᵐ t ∂(meas j).ν, T₀ ≤ t := by
      have := measure_eq_zero_iff_ae_notMem.1 (hsupp j)
      exact this.mono fun t ht => ((hXa (Nat.zero_le j)).trans hX0) (Set.notMem_compl_iff.1 ht)
    have heq : ∫ y, fTilde D.w T₀ β.1 y ∂(meas j).ν =
        ∫ y in Ici 0, thermalDiff D.w β.1 y ∂(meas j).ν := by
      rw [D.restrict_Ici_eq_self (meas j)]
      exact integral_congr_ae (haeT.mono fun t ht => fTilde_of_le ht)
    rw [heq, (meas j).crossing β.2]
    unfold gVac cardyDensity
    have heq2 : (fun t => thermalDiff D.w β.1 t * (2 * π * D.cardyV t)) =
        fun t => (2 * π) * (thermalDiff D.w β.1 t * D.cardyV t) := by ext t; ring
    rw [heq2, integral_const_mul]
    ring
  obtain ⟨ν', _, hlim, hsupp', hbud', hmom'⟩ := farkas_compactness (Y := ℝ)
    (continuous_wTilde (β₀ := β₀) D.ha_pos hT₀pos) hwpos hC₀ hXc hXa
    (fun β : Ioi (0 : ℝ) => continuous_fTilde D.w T₀ β.1)
    (fun β ε hε => fTilde_decay (w := D.w) D.ha_pos hβ₀ hT₀pos β.2 hX0 ε hε)
    (a := fun β : Ioi (0 : ℝ) => -D.gVac (thermalDiff D.w β.1))
    (fun j => (meas j).ν) hsupp hbud hmom 𝒰 h𝒰
  have hsubT : (⋂ j, X j) ⊆ Ici T₀ := fun t ht => hX0 (Set.mem_iInter.1 ht 0)
  have hIci_compl : ν' (Ici T₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsubT) hsupp'
  have haeT : ∀ᵐ t ∂ν', T₀ ≤ t := by
    have := measure_eq_zero_iff_ae_notMem.1 hIci_compl
    exact this.mono fun t ht => Set.notMem_compl_iff.1 ht
  have hIio : ν' (Iio 0) = 0 :=
    measure_mono_null (fun t ht => by
      change ¬ T₀ ≤ t; linarith only [hT₀pos, mem_Iio.1 ht]) hIci_compl
  have hw_int : Integrable (wTilde D.a β₀ T₀) ν' := by
    refine ⟨(continuous_wTilde (β₀ := β₀) D.ha_pos hT₀pos).aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ t, ‖wTilde D.a β₀ T₀ t‖ₑ ∂ν') =
        ∫⁻ t, ENNReal.ofReal (wTilde D.a β₀ T₀ t) ∂ν' :=
      lintegral_congr_ae (Eventually.of_forall fun t => Real.eNorm_of_nonneg (hwpos t).le)
    unfold HasFiniteIntegral
    rw [heq]
    exact hbud'.trans_lt ENNReal.ofReal_lt_top
  have hlap : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) ν' := by
    intro β hβ
    obtain ⟨C, _, hC⟩ := exp_le_const_wStar (a := D.a) (β₀ := β₀) D.ha_pos.le hβ₀ hβ
    refine (hw_int.const_mul C).integrableOn.mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * π * β * t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae haeT] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, wTilde_of_le ht]
    exact hC t (hT₀pos.le.trans ht)
  have hcross : ∀ {β : ℝ}, 0 < β →
      ∫ t in Ici (0 : ℝ), thermalDiff D.w β t ∂ν' =
        ∫ t in Ioi (0 : ℝ), thermalDiff D.w β t * D.cardyDensity t := by
    intro β hβ
    have hIci_ae : ∀ᵐ t ∂ν', t ∈ Ici (0 : ℝ) := haeT.mono fun t ht => hT₀pos.le.trans ht
    rw [Measure.restrict_eq_self_of_ae_mem hIci_ae]
    have heq1 : ∫ t, thermalDiff D.w β t ∂ν' = ∫ t, fTilde D.w T₀ β t ∂ν' :=
      integral_congr_ae (haeT.mono fun t ht => (fTilde_of_le ht).symm)
    rw [heq1, (hmom' ⟨β, hβ⟩).2]
    unfold gVac cardyDensity
    have heq2 : (fun t => thermalDiff D.w β t * (2 * π * D.cardyV t)) =
        fun t => (2 * π) * (thermalDiff D.w β t * D.cardyV t) := by ext t; ring
    rw [heq2, integral_const_mul]
    ring
  exact ⟨⟨ν', hIio, hlap, hcross⟩, hlim, hsupp'⟩

/-- **Theorem INT-4(a)** (`integrality.tex`, `int:obstr`(a)) in the full standing class `(H_{w, λ})`
(`D : DominatedSource`, arbitrary finite signed Borel measure `λ` on `[0, S_λ]`): if some
integer-degeneracy crossing spectrum with positive terminal threshold on `F ∪ [τ, ∞)` exists
(`F ⊂ (0, ∞)` compact, possibly empty), then `T_ℤ` is attained (`IsGreatest`), `0 < T_ℤ ≤ T_F`,
`0 < T_V`, and `Δ_best^ℤ = Δ_best^ℝ` iff some attaining real crossing measure is integer-weighted
(equivalently `Δ_best^ℤ < Δ_best^ℝ` iff none is). -/
theorem int_obstr_a_dom (D : DominatedSource) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (D.constrainedIntGaps F).Nonempty) :
    (0 < D.constrainedIntThreshold F ∧
      D.constrainedIntThreshold F ≤ D.constrainedThreshold F ∧
      0 < D.T_V) ∧
    IsGreatest (D.constrainedIntGaps F) (D.constrainedIntThreshold F) ∧
    ((D.constrainedDeltaBestInt F = D.constrainedDeltaBest F) ↔
      ∃ meas : D.CrossingMeasure,
        meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((D.constrainedDeltaBestInt F < D.constrainedDeltaBest F) ↔
      ∀ meas : D.CrossingMeasure,
        meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 →
        ¬ IsIntegerCounting meas.ν) := by
  classical
  set TZ : ℝ := D.constrainedIntThreshold F
  set TF : ℝ := D.constrainedThreshold F
  have hTV_pos : 0 < D.T_V := D.T_V_pos_dom
  have hne : (D.constrainedGaps F).Nonempty := D.exists_feasible_of_compact hFc hF
  have hbdd : BddAbove (D.constrainedIntGaps F) := by
    refine ⟨TF, ?_⟩
    rintro τ ⟨-, meas, hν, -⟩
    exact D.le_constrainedThreshold_of_crossingMeasure_dom hne meas hν
  obtain ⟨τ₀, hτ₀_mem⟩ := id hneZ
  have hTZ_pos : 0 < TZ := lt_of_lt_of_le hτ₀_mem.1 (le_csSup hbdd hτ₀_mem)
  have hTZ_le_TF : TZ ≤ TF := by
    refine csSup_le hneZ ?_
    rintro τ ⟨-, meas, hν, -⟩
    exact D.le_constrainedThreshold_of_crossingMeasure_dom hne meas hν
  obtain ⟨m, hm, hFm⟩ : ∃ m : ℝ, 0 < m ∧ F ⊆ Ici m := by
    rcases F.eq_empty_or_nonempty with rfl | hneF
    · exact ⟨1, one_pos, empty_subset _⟩
    · obtain ⟨m, hmF, hmin⟩ := hFc.exists_isMinOn hneF continuous_id.continuousOn
      exact ⟨m, hF hmF, fun t ht => isMinOn_iff.1 hmin t ht⟩
  set T₀ : ℝ := min m (TZ / 2)
  have hT₀pos : 0 < T₀ := lt_min hm (half_pos hTZ_pos)
  have hT₀TZ : T₀ < TZ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hTZ_pos)
  have hF0 : F ⊆ Ici T₀ := hFm.trans (Ici_subset_Ici.2 (min_le_left _ _))
  let σ : ℕ → ℝ := fun k => TZ - (TZ - T₀) / (k + 2)
  have hσ0 : ∀ k, T₀ ≤ σ k := fun k => by
    have h1 : (TZ - T₀) / (k + 2) ≤ TZ - T₀ :=
      div_le_self (by linarith only [hT₀TZ])
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith only [this])
    show T₀ ≤ TZ - (TZ - T₀) / (k + 2)
    linarith only [h1]
  have hσlt : ∀ k, σ k < TZ := fun k => by
    have h1 : 0 < (TZ - T₀) / (k + 2) :=
      div_pos (by linarith only [hT₀TZ])
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith only [this])
    show TZ - (TZ - T₀) / (k + 2) < TZ
    linarith only [h1]
  have hσmono : Monotone σ := by
    refine monotone_nat_of_le_succ fun k => ?_
    show TZ - (TZ - T₀) / (k + 2) ≤ TZ - (TZ - T₀) / ((k + 1 : ℕ) + 2)
    have h1 : (TZ - T₀) / (((k + 1 : ℕ) : ℝ) + 2) ≤ (TZ - T₀) / (k + 2) := by
      refine div_le_div_of_nonneg_left (by linarith only [hT₀TZ])
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith only [this]) ?_
      push_cast
      linarith only
    linarith only [h1]
  have hpick : ∀ k : ℕ, ∃ meas : D.CrossingMeasure,
      meas.ν (F ∪ Ici (σ k))ᶜ = 0 ∧ IsIntegerCounting meas.ν := fun k => by
    obtain ⟨τ, hτ_mem, hστ⟩ := (lt_csSup_iff hbdd hneZ).1 (hσlt k)
    obtain ⟨-, meas, hν, hint⟩ := hτ_mem
    refine ⟨meas, measure_mono_null (compl_subset_compl.2
      (union_subset_union_right F (Ici_subset_Ici.2 hστ.le))) hν, hint⟩
  choose meas hmsupp hmint using hpick
  let X : ℕ → Set ℝ := fun k => F ∪ Ici (σ k)
  have hXc : ∀ k, IsClosed (X k) := fun k => hFc.isClosed.union isClosed_Ici
  have hXa : Antitone X := fun j k hjk =>
    union_subset_union_right F (Ici_subset_Ici.2 (hσmono hjk))
  have hX0 : X 0 ⊆ Ici T₀ := union_subset hF0 (Ici_subset_Ici.2 (hσ0 0))
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨meas', hlim, hsupp'⟩ :=
    D.exists_vagueLimit_crossingMeasure hT₀pos hXc hXa hX0 meas hmsupp 𝒰 h𝒰
  have hInter : (⋂ k, X k) = F ∪ Ici TZ := by
    ext y
    simp only [mem_iInter, mem_union, mem_Ici, X]
    constructor
    · intro h
      by_cases hyF : y ∈ F
      · exact Or.inl hyF
      · refine Or.inr ?_
        have hσy : ∀ k, σ k ≤ y := fun k => (h k).resolve_left hyF
        have htend : Tendsto σ atTop (𝓝 TZ) := by
          have h0 : Tendsto (fun k : ℕ => (TZ - T₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [σ] using tendsto_const_nhds.sub h0
        exact le_of_tendsto htend (Eventually.of_forall hσy)
    · rintro (hyF | hyT) k
      · exact Or.inl hyF
      · exact Or.inr ((hσlt k).le.trans hyT)
  rw [hInter] at hsupp'
  have : IsFiniteMeasureOnCompacts meas'.ν := D.crossingMeasure_isFiniteMeasureOnCompacts meas'
  have hmeas'_int : IsIntegerCounting meas'.ν := isIntegerCounting_of_vagueLimit hmint hlim
  have hmemZ : TZ ∈ D.constrainedIntGaps F := ⟨hTZ_pos, meas', hsupp', hmeas'_int⟩
  have hGreatest : IsGreatest (D.constrainedIntGaps F) TZ :=
    ⟨hmemZ, fun τ hτ => le_csSup hbdd hτ⟩
  obtain ⟨hiff_eq, hiff_lt⟩ := D.int_iff_clauses_dom F hGreatest hTZ_le_TF
  exact ⟨⟨hTZ_pos, hTZ_le_TF, hTV_pos⟩, hGreatest, hiff_eq, hiff_lt⟩

/-- **Theorem INT-4(a), primal-atomicity form** (`integrality.tex`, `int:obstr`(a)) in the full
standing class `(H_{w, λ})` (`D : DominatedSource`): every attaining real crossing measure on
`F ∪ [T_F, ∞)` is locally finite atomic, and `Δ_best^ℤ < Δ_best^ℝ` iff every attaining real
crossing measure has an atom of non-integer weight. -/
theorem int_obstr_a_primal_dom (D : DominatedSource) {F : Set ℝ} (hFc : IsCompact F)
    (hF : F ⊆ Ioi 0) (hneZ : (D.constrainedIntGaps F).Nonempty) :
    (∀ meas : D.CrossingMeasure,
      meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 →
      ∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
    ((D.constrainedDeltaBestInt F < D.constrainedDeltaBest F) ↔
      ∀ meas : D.CrossingMeasure,
        meas.ν (F ∪ Ici (D.constrainedThreshold F))ᶜ = 0 →
        ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) := by
  obtain ⟨-, -, -, hiff_lt⟩ := D.int_obstr_a_dom hFc hF hneZ
  obtain ⟨-, ⟨gs, -, -, ⟨-, hprim_loc⟩, -⟩, -⟩ := D.theorem_primal_dom hFc hF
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

/-! ### Bridge to the finitely-atomic `ShiftSource` formulations (`ofFloorAt`) -/

section AtomicBridge

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ} {h : Fl.At a}

@[simp] lemma ofFloorAt_w : (ofFloorAt Fl h).w = src.w := rfl

lemma ofFloorAt_cardyDensity (t : ℝ) :
    (ofFloorAt Fl h).cardyDensity t = src.cardyDensity a t := by
  unfold DominatedSource.cardyDensity ShiftSource.cardyDensity
  rw [ofFloorAt_cardyV]

/-- Equivalence of crossing measures between `ofFloorAt Fl h` and `src` at charge `a`,
preserving the underlying Borel measure `ν`. -/
def ofFloorAtCrossingEquiv (h : Fl.At a) :
    (ofFloorAt Fl h).CrossingMeasure ≃ SourceCrossingMeasure src a where
  toFun m :=
    { ν := m.ν
      supp_nonneg := m.supp_nonneg
      finite_laplace := m.finite_laplace
      crossing := fun hβ => by
        simpa only [ofFloorAt_w, ofFloorAt_cardyDensity (h := h)] using m.crossing hβ }
  invFun m :=
    { ν := m.ν
      supp_nonneg := m.supp_nonneg
      finite_laplace := m.finite_laplace
      crossing := fun hβ => by
        simpa only [ofFloorAt_w, ofFloorAt_cardyDensity (h := h)] using m.crossing hβ }
  left_inv m := by cases m; rfl
  right_inv m := by cases m; rfl

@[simp] lemma ofFloorAtCrossingEquiv_nu (h : Fl.At a) (m : (ofFloorAt Fl h).CrossingMeasure) :
    (ofFloorAtCrossingEquiv h m).ν = m.ν := rfl

@[simp] lemma ofFloorAtCrossingEquiv_symm_nu (h : Fl.At a) (m : SourceCrossingMeasure src a) :
    ((ofFloorAtCrossingEquiv h).symm m).ν = m.ν := rfl

lemma ofFloorAt_constrainedIntGaps {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) (F : Set ℝ) :
    (ofFloorAt Fl hAt).constrainedIntGaps F = constrainedIntGapsS src cTilde F := by
  ext τ
  simp only [constrainedIntGaps, constrainedIntGapsS, mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m, hsupp, hint⟩
    exact ⟨ofFloorAtCrossingEquiv hAt m, hsupp, hint⟩
  · rintro ⟨m, hsupp, hint⟩
    exact ⟨(ofFloorAtCrossingEquiv hAt).symm m, hsupp, hint⟩

lemma ofFloorAt_constrainedIntThreshold {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) (F : Set ℝ) :
    (ofFloorAt Fl hAt).constrainedIntThreshold F = constrainedIntThresholdS src cTilde F := by
  unfold constrainedIntThreshold constrainedIntThresholdS
  rw [ofFloorAt_constrainedIntGaps hAt F]

lemma ofFloorAt_constrainedThreshold' {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) (F : Set ℝ) :
    (ofFloorAt Fl hAt).constrainedThreshold F = constrainedThresholdS src cTilde F := by
  have hc : 12 * (cTilde / 12) = cTilde := by ring
  simpa only [hc] using ofFloorAt_constrainedThreshold (h := hAt) F

lemma ofFloorAt_T_V' {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) :
    (ofFloorAt Fl hAt).T_V = src.T_V cTilde := by
  have hc : 12 * (cTilde / 12) = cTilde := by ring
  simpa only [hc] using ofFloorAt_T_V (h := hAt)

lemma ofFloorAt_constrainedDeltaBest {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) (F : Set ℝ) :
    (ofFloorAt Fl hAt).constrainedDeltaBest F = constrainedDeltaBestS src cTilde F := by
  unfold constrainedDeltaBest constrainedDeltaBestS
  rw [ofFloorAt_constrainedThreshold' hAt F]
  rfl

lemma ofFloorAt_constrainedDeltaBestInt {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) (F : Set ℝ) :
    (ofFloorAt Fl hAt).constrainedDeltaBestInt F = constrainedDeltaBestIntS src cTilde F := by
  unfold constrainedDeltaBestInt constrainedDeltaBestIntS
  rw [ofFloorAt_constrainedIntThreshold hAt F]
  rfl

/-- **Atomic corollary of `int_obstr_a_dom`**: recovers `Integrality.int_obstr_a_floor` for any
finitely-atomic `ShiftSource` with `Fl.At (c̃ / 12)` via `DominatedSource.ofFloorAt`. -/
theorem int_obstr_a_floor_of_dom {cTilde : ℝ} (hAt : Fl.At (cTilde / 12))
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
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
  let D := ofFloorAt Fl hAt
  have hneZ' : (D.constrainedIntGaps F).Nonempty := by
    rwa [ofFloorAt_constrainedIntGaps hAt F]
  obtain ⟨h1, h2, h3, h4⟩ := D.int_obstr_a_dom hFc hF hneZ'
  rw [ofFloorAt_constrainedIntThreshold hAt F, ofFloorAt_constrainedThreshold' hAt F,
    ofFloorAt_T_V' hAt] at h1
  rw [ofFloorAt_constrainedIntGaps hAt F, ofFloorAt_constrainedIntThreshold hAt F] at h2
  rw [ofFloorAt_constrainedDeltaBestInt hAt F, ofFloorAt_constrainedDeltaBest hAt F,
    ofFloorAt_constrainedThreshold' hAt F] at h3 h4
  refine ⟨h1, h2, h3.trans ?_, h4.trans ?_⟩
  · constructor
    · rintro ⟨m, hs, hi⟩; exact ⟨ofFloorAtCrossingEquiv hAt m, hs, hi⟩
    · rintro ⟨m, hs, hi⟩; exact ⟨(ofFloorAtCrossingEquiv hAt).symm m, hs, hi⟩
  · constructor
    · intro hall m hs; exact hall ((ofFloorAtCrossingEquiv hAt).symm m) hs
    · intro hall m hs; exact hall (ofFloorAtCrossingEquiv hAt m) hs

/-- **Atomic corollary of `int_obstr_a_primal_dom`**: recovers
`Integrality.int_obstr_a_primal_floor` via `DominatedSource.ofFloorAt`. -/
theorem int_obstr_a_primal_floor_of_dom {cTilde : ℝ} (hAt : Fl.At (cTilde / 12))
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS src cTilde F).Nonempty) :
    (∀ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
      ∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
    ((constrainedDeltaBestIntS src cTilde F < constrainedDeltaBestS src cTilde F) ↔
      ∀ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS src cTilde F))ᶜ = 0 →
        ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) := by
  let D := ofFloorAt Fl hAt
  have hneZ' : (D.constrainedIntGaps F).Nonempty := by
    rwa [ofFloorAt_constrainedIntGaps hAt F]
  obtain ⟨h1, h2⟩ := D.int_obstr_a_primal_dom hFc hF hneZ'
  rw [ofFloorAt_constrainedThreshold' hAt F] at h1
  rw [ofFloorAt_constrainedDeltaBestInt hAt F, ofFloorAt_constrainedDeltaBest hAt F,
    ofFloorAt_constrainedThreshold' hAt F] at h2
  refine ⟨fun m hs => h1 ((ofFloorAtCrossingEquiv hAt).symm m) hs, h2.trans ?_⟩
  constructor
  · intro hall m hs; exact hall ((ofFloorAtCrossingEquiv hAt).symm m) hs
  · intro hall m hs; exact hall (ofFloorAtCrossingEquiv hAt m) hs

end AtomicBridge

end DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_primal_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_primal_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_floor_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_floor_of_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_primal_floor_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.int_obstr_a_primal_floor_of_dom

end FormalResearch.ModularBootstrap.Duality
