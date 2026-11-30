module

public import FormalResearch.ModularBootstrap.Mixtures.ThermalSeparation
public import FormalResearch.ModularBootstrap.Mixtures.CommonSource

/-!
# Reserve variational identity for a source with prescribed sites (`int:reserve-var`, source form)

Source: `CFT/modular_bootstrap/paper/integrality.tex`, `int:reserve-var` (Theorem INT-2 input). At a
fixed charge, on `X_T = F ∪ [T, ∞)` with `F` compact in `(0, ∞)` and a crossing measure carried by
`X_T`, the maximal ray reserve `R(T; F)` is attained and equals

  `inf { ∫_0^∞ g V / ∫_T^∞ g V : 0 ≠ g ∈ Ā, g ≥ 0 on X_T }`.

This is `ds:E`(c) with `σ = ρ 1_{[T,∞)} dt`, `ρ = 2π V`. Here `ρ` is `ShiftSource.cardyDensity`.
The Lean numerator and denominator are `-g_vac(g) = ∫_0^∞ g ρ dt = 2π ∫_0^∞ g V dt`
(`integral_cardyDensity_eq_neg_gVac`) and `∫ g dσ = 2π ∫_T^∞ g V dt`, so the ratio is the paper's
ratio. The infimum is over tests with positive ray integral, as in the canonical `(H_w)` statement
`int_reserve_sharp`; that restriction is the convention that a zero denominator is excluded.

Setting: the fixed-charge class `Fl.At (c̃/12)` of `FloorData`, which covers `CommonSource`
(products and rebased positive mixtures). The standing dual data `SourceDualSetupCore` is produced
internally by `SourceDualSetupCore.exists_of_floor`, at any `T₀ > 0` with `T₀ ≤ min F` and
`T₀ ≤ T`; the statement does not depend on `T₀`.

* `sourceRayMeasure`: the source analogue of `cardyRayMeasure`, `ρ 1_{[T,∞)} dt`.
* `isFiniteMeasureOnCompacts_sourceRayMeasure`: local finiteness.
* `int_reserve_var_src`: the maximal reserve is attained and equals the variational infimum.

Hypothesis `hcross` is the paper's "positive-gap crossing measure" on `X_T`.
Positivity of the ray integral of `hMaj` uses the strict positivity of `V` on `(0, ∞)` from `FloorData.At`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures

/-- Source ray reference measure `ρ 1_{[T, ∞)}(t) dt`, with `ρ = cardyDensity = 2π V`. -/
noncomputable def sourceRayMeasure (src : ShiftSource) (a T : ℝ) : Measure ℝ :=
  (volume.withDensity fun t => ENNReal.ofReal (src.cardyDensity a t)).restrict (Ici T)

lemma isFiniteMeasureOnCompacts_sourceRayMeasure (src : ShiftSource) (a T : ℝ) :
    IsFiniteMeasureOnCompacts (sourceRayMeasure src a T) := by
  refine ⟨fun K hK => ?_⟩
  unfold sourceRayMeasure
  have hcont : Continuous fun t => src.cardyDensity a t := by
    unfold ShiftSource.cardyDensity
    exact continuous_const.mul (src.continuous_cardyV a)
  rw [Measure.restrict_apply hK.measurableSet,
    withDensity_apply _ (hK.measurableSet.inter measurableSet_Ici)]
  rcases eq_empty_or_nonempty K with rfl | hKne
  · simp
  · obtain ⟨B, hB⟩ := (hK.image hcont).bddAbove
    have hle : ∫⁻ t in K ∩ Ici T, ENNReal.ofReal (src.cardyDensity a t) ∂volume ≤
        ENNReal.ofReal B * volume K := by
      calc ∫⁻ t in K ∩ Ici T, ENNReal.ofReal (src.cardyDensity a t) ∂volume
          = ∫⁻ t, (K ∩ Ici T).indicator (fun s => ENNReal.ofReal (src.cardyDensity a s)) t ∂volume :=
            (lintegral_indicator (hK.measurableSet.inter measurableSet_Ici) _).symm
        _ ≤ ∫⁻ t : ℝ, K.indicator (fun _ => ENNReal.ofReal B) t := by
              refine lintegral_mono fun t => ?_
              by_cases ht : t ∈ K ∩ Ici T
              · simp [ht, ht.1, ENNReal.ofReal_le_ofReal (hB ⟨t, ht.1, rfl⟩)]
              · simp [ht]
        _ = ENNReal.ofReal B * volume K := by
              rw [lintegral_indicator hK.measurableSet, setLIntegral_const]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- A compact subset of `(0, ∞)` lies in some `[δ, ∞)` with `δ > 0`. -/
lemma exists_pos_lower_of_compact {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    ∃ δ : ℝ, 0 < δ ∧ F ⊆ Ici δ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, empty_subset _⟩
  · obtain ⟨x, hx, hmin⟩ := hFc.exists_isMinOn hne continuous_id.continuousOn
    exact ⟨x, hF hx, fun y hy => isMinOn_iff.mp hmin y hy⟩

/-- **Reserve variational identity (`int:reserve-var`, source form, `ds:E`(c)).** Let `Fl.At (c̃/12)`
(a common source or rebased positive mixture at charge `c̃`), `F` a compact subset of `(0, ∞)` of
prescribed sites, `T > 0`, and suppose a crossing measure is carried by `X_T = F ∪ [T, ∞)`. Then
there is a number `R = R(T; F)` such that:
1. `R` is the greatest reserve multiplier: `R` is the maximum of the set of `r ≥ 0` such that
   `r σ ≤ ν` for an admissible crossing measure `ν` on `X_T` (`σ = ρ 1_{[T,∞)} dt`), and the maximum is
   attained;
2. `R` equals the variational infimum: `ofReal R = ⨅ g, ofReal(-g_vac g) / ∫⁻ g dσ`, over all
   `g ∈ Ā` with `g ≥ 0` on `X_T` and positive ray integral (the paper's `∫_0^∞ gV / ∫_T^∞ gV`).
Scope: fixed charge, one source, no lower restriction on `T` beyond `T > 0`; `F` may be empty. -/
theorem int_reserve_var_src {src : ShiftSource} {Fl : FloorData src} {cTilde : ℝ}
    (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    {T : ℝ} (hT : 0 < T)
    (hcross : ∃ meas : SourceCrossingMeasure src (cTilde / 12), meas.ν (F ∪ Ici T)ᶜ = 0) :
    ∃ R : ℝ,
      IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure src (cTilde / 12),
          meas.ν (F ∪ Ici T)ᶜ = 0 ∧
            ENNReal.ofReal r • sourceRayMeasure src (cTilde / 12) T ≤ meas.ν} R ∧
      ENNReal.ofReal R =
        ⨅ (g : ℝ → ℝ) (_ : TestClass src (cTilde / 12) g)
          (_ : ∀ t ∈ F ∪ Ici T, 0 ≤ g t)
          (_ : 0 < ∫⁻ t, ENNReal.ofReal (g t) ∂sourceRayMeasure src (cTilde / 12) T),
          ENNReal.ofReal (-src.gVac (cTilde / 12) g) /
            ∫⁻ t, ENNReal.ofReal (g t) ∂sourceRayMeasure src (cTilde / 12) T := by
  obtain ⟨δ, hδ, hFδ⟩ := exists_pos_lower_of_compact hFc hF
  have hT₀pos : 0 < min δ T := lt_min hδ hT
  obtain ⟨β₀, S⟩ := SourceDualSetupCore.exists_of_floor hAt hT₀pos
  have hcb : CrossingBounds src (cTilde / 12) := hAt.crossingBounds
  have hTT₀ : min δ T ≤ T := min_le_right _ _
  have hX : F ∪ Ici T ⊆ Ici (min δ T) :=
    union_subset (fun t ht => (min_le_left _ _).trans (Set.mem_Ici.1 (hFδ ht)))
      (Ici_subset_Ici.2 hTT₀)
  have hXc : IsClosed (F ∪ Ici T) := hFc.isClosed.union isClosed_Ici
  have hray : ∃ τ : ℝ, Ici τ ⊆ F ∪ Ici T := ⟨T, subset_union_right⟩
  have hσ : sourceRayMeasure src (cTilde / 12) T (F ∪ Ici T)ᶜ = 0 := by
    unfold sourceRayMeasure
    rw [Measure.restrict_apply hXc.measurableSet.compl]
    have hempty : (F ∪ Ici T)ᶜ ∩ Ici T = ∅ := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact absurd (Or.inr h2 : t ∈ F ∪ Ici T) h1
      · intro h
        exact absurd h (notMem_empty t)
    rw [hempty, measure_empty]
  have : IsFiniteMeasureOnCompacts (sourceRayMeasure src (cTilde / 12) T) :=
    isFiniteMeasureOnCompacts_sourceRayMeasure src (cTilde / 12) T
  -- Positivity and integrability of the majorant on the terminal ray.
  have hTpos : ∀ t ∈ Ici T, 0 < t := fun t ht => lt_of_lt_of_le hT (Set.mem_Ici.1 ht)
  have hdens_meas : Measurable fun t => ENNReal.ofReal (src.cardyDensity (cTilde / 12) t) := by
    have hcont : Continuous fun t => src.cardyDensity (cTilde / 12) t := by
      unfold ShiftSource.cardyDensity
      exact continuous_const.mul (src.continuous_cardyV _)
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hdens_nn : ∀ t ∈ Ici T, 0 ≤ src.cardyDensity (cTilde / 12) t := fun t ht => by
    unfold ShiftSource.cardyDensity
    exact mul_nonneg (by positivity) (S.hnonneg (hTpos t ht).le)
  have hh_nn : ∀ t ∈ Ici T, 0 ≤ FixedWeight.hMaj src.w (cTilde / 12) β₀ t := fun t ht => by
    have h1 := (lemma_M_src S).2.2.2.1 t (hTT₀.trans (Set.mem_Ici.1 ht))
    have h2 := Duality.wStar_pos S.ha_pos.le S.hβ₀ (hTpos t ht).le
    linarith
  have hMaj_tc : TestClass src (cTilde / 12) (FixedWeight.hMaj src.w (cTilde / 12) β₀) :=
    hMaj_mem_TestClass_src (β₀ := β₀) S.ha_pos S.hnonneg S.hupper
  have hh_abs : IntegrableOn (fun t => 2 * π *
      (|FixedWeight.hMaj src.w (cTilde / 12) β₀ t| * src.cardyV (cTilde / 12) t)) (Ioi 0) :=
    hMaj_tc.int_cardy.const_mul (2 * π)
  have hh_mono : IntegrableOn (fun t => 2 * π *
      (|FixedWeight.hMaj src.w (cTilde / 12) β₀ t| * src.cardyV (cTilde / 12) t)) (Ici T) :=
    hh_abs.mono_set (fun t ht => hTpos t ht)
  have hh_eq : ∀ t ∈ Ici T, 2 * π *
      (|FixedWeight.hMaj src.w (cTilde / 12) β₀ t| * src.cardyV (cTilde / 12) t) =
      src.cardyDensity (cTilde / 12) t * FixedWeight.hMaj src.w (cTilde / 12) β₀ t := fun t ht => by
    rw [abs_of_nonneg (hh_nn t ht)]
    unfold ShiftSource.cardyDensity
    ring
  have hσ_eq : sourceRayMeasure src (cTilde / 12) T =
      (volume.restrict (Ici T)).withDensity fun t => ENNReal.ofReal (src.cardyDensity (cTilde / 12) t) := by
    unfold sourceRayMeasure
    rw [restrict_withDensity measurableSet_Ici]
  have hh : Integrable (FixedWeight.hMaj src.w (cTilde / 12) β₀)
      (sourceRayMeasure src (cTilde / 12) T) := by
    rw [hσ_eq, integrable_withDensity_iff_integrable_smul' hdens_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hh_mono.congr_fun (fun t ht => ?_) measurableSet_Ici
    dsimp only
    rw [ENNReal.toReal_ofReal (hdens_nn t ht), smul_eq_mul]
    exact hh_eq t ht
  have hHpos : 0 < ∫ t, FixedWeight.hMaj src.w (cTilde / 12) β₀ t ∂sourceRayMeasure src (cTilde / 12) T := by
    have heq : ∫ t, FixedWeight.hMaj src.w (cTilde / 12) β₀ t ∂sourceRayMeasure src (cTilde / 12) T =
        ∫ t in Ici T, src.cardyDensity (cTilde / 12) t * FixedWeight.hMaj src.w (cTilde / 12) β₀ t := by
      rw [hσ_eq, integral_withDensity_eq_integral_toReal_smul hdens_meas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [ENNReal.toReal_ofReal (hdens_nn t ht), smul_eq_mul]
    rw [heq]
    have h_int : IntegrableOn (fun t => src.cardyDensity (cTilde / 12) t *
        FixedWeight.hMaj src.w (cTilde / 12) β₀ t) (Ici T) :=
      hh_mono.congr_fun (fun t ht => (hh_eq t ht)) measurableSet_Ici
    have hpos_on : ∀ t ∈ Ici T, 0 < src.cardyDensity (cTilde / 12) t *
        FixedWeight.hMaj src.w (cTilde / 12) β₀ t := fun t ht => by
      have hd_pos : 0 < src.cardyDensity (cTilde / 12) t := by
        unfold ShiftSource.cardyDensity
        exact mul_pos (by positivity) (hAt.pos_V (hTpos t ht))
      have h1 := (lemma_M_src S).2.2.2.1 t (hTT₀.trans (Set.mem_Ici.1 ht))
      have h2 := Duality.wStar_pos S.ha_pos.le S.hβ₀ (hTpos t ht).le
      exact mul_pos hd_pos (h2.trans_le h1)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => (hpos_on t ht).le) h_int]
    have hsup : Ici T ⊆ Function.support (fun t => src.cardyDensity (cTilde / 12) t *
        FixedWeight.hMaj src.w (cTilde / 12) β₀ t) ∩ Ici T :=
      fun t ht => ⟨(hpos_on t ht).ne', ht⟩
    calc (0 : ℝ≥0∞) < volume (Ici T) := by rw [Real.volume_Ici]; simp
      _ ≤ volume (Function.support (fun t => src.cardyDensity (cTilde / 12) t *
            FixedWeight.hMaj src.w (cTilde / 12) β₀ t) ∩ Ici T) := measure_mono hsup
  obtain ⟨hgreat, -⟩ := theorem_E_c_reserve_src src S hcb hXc hX hσ hh hHpos hcross
  exact ⟨reserveMaxS src cTilde β₀ (F ∪ Ici T) (sourceRayMeasure src (cTilde / 12) T), hgreat,
    theorem_E_c_reserve_testClass_src src S hcb hXc hX hray hσ hh hHpos hcross⟩

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_reserve_var_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.int_reserve_var_src

end FormalResearch.ModularBootstrap.Integrality
