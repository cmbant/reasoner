module

public import FormalResearch.ModularBootstrap.Integrality.HBRoundMeasure
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction

/-!
# Gluing the integer ray to the integer sites (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof, "Completion of the ray": the shell limit
`ν_ℤ` (an integer counting measure on `[T, ∞)` with the same thermal moments as `λ`) is added to the
integer site measure `σ`.

* `IsIntegerCounting.add_of_nonneg`: the sum of two integer counting measures carried by `[0, ∞)`;
* `exists_crossing_replace`: replacing `λ` by `ν_ℤ` in a crossing measure `σ + λ` gives a crossing
  measure `σ + ν_ℤ`.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures

/-- An integer counting measure on `ℝ` has a locally finite carrier of full measure. -/
lemma IsIntegerCounting.exists_carrier {ν : Measure ℝ} (h : IsIntegerCounting ν) :
    ∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ ν Zᶜ = 0 := by
  obtain ⟨S, d, hS, hd, hrep⟩ := h
  refine ⟨S, fun R => hS _ isCompact_Icc, ?_⟩
  have hcount : S.Countable := by
    have : S = ⋃ n : ℕ, S ∩ Icc (-(n : ℝ)) n := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Icc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact ⟨n, hx, by linarith [abs_le.1 (show |x| ≤ n from hn)], by linarith [abs_le.1 (show |x| ≤ n from hn)]⟩
      · rintro ⟨n, hx, -⟩; exact hx
    rw [this]
    exact Set.countable_iUnion fun n => (hS _ isCompact_Icc).countable
  have hmeas : MeasurableSet S := hcount.measurableSet
  rw [hrep, Measure.sum_apply _ hmeas.compl]
  refine tsum_eq_zero_iff.2 fun x => ?_
  rw [smul_apply, Measure.dirac_apply' _ hmeas.compl]
  have : (x : ℝ) ∉ Sᶜ := fun h => h x.2
  simp [this]

/-- The sum of two integer counting measures carried by `[0, ∞)` is an integer counting measure. -/
lemma IsIntegerCounting.add_of_nonneg {ν₁ ν₂ : Measure ℝ} (h₁ : IsIntegerCounting ν₁)
    (h₂ : IsIntegerCounting ν₂) (hn₁ : ν₁ (Iio 0) = 0) (hn₂ : ν₂ (Iio 0) = 0) :
    IsIntegerCounting (ν₁ + ν₂) := by
  obtain ⟨Z₁, hZ₁, hν₁⟩ := h₁.exists_carrier
  obtain ⟨Z₂, hZ₂, hν₂⟩ := h₂.exists_carrier
  refine isIntegerCounting_of_locallyFinite_singletons (Z := Z₁ ∪ Z₂) ?_ ?_ ?_ ?_
  · simp [hn₁, hn₂]
  · intro R
    rw [union_inter_distrib_right]
    exact (hZ₁ R).union (hZ₂ R)
  · refine le_antisymm ?_ bot_le
    calc (ν₁ + ν₂) (Z₁ ∪ Z₂)ᶜ = ν₁ (Z₁ ∪ Z₂)ᶜ + ν₂ (Z₁ ∪ Z₂)ᶜ := rfl
      _ ≤ ν₁ Z₁ᶜ + ν₂ Z₂ᶜ := add_le_add (measure_mono (compl_subset_compl.2 subset_union_left))
          (measure_mono (compl_subset_compl.2 subset_union_right))
      _ = 0 := by rw [hν₁, hν₂]; simp
  · intro x _
    obtain ⟨m, hm⟩ := isIntegerCounting_singletons_of_isIntegerCounting h₁ x
    obtain ⟨n, hn⟩ := isIntegerCounting_singletons_of_isIntegerCounting h₂ x
    exact ⟨m + n, by simp [hm, hn]⟩

/-- **Replacing the ray in a crossing measure**: if `ν₁ = σ + λ` is a crossing measure and `ν_ℤ` has the
same thermal moments as `λ` (and finite Laplace transforms, carried by `[0, ∞)`), then `σ + ν_ℤ` is a
crossing measure. -/
theorem exists_crossing_replace {src : ShiftSource} {a : ℝ} (meas₁ : SourceCrossingMeasure src a)
    {σ lam νZ : Measure ℝ} (h₁ : meas₁.ν = σ + lam) (hσ0 : σ (Iio 0) = 0) (hνZ0 : νZ (Iio 0) = 0)
    (hZlap : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) νZ)
    (hZeq : ∀ {β : ℝ}, 0 < β → ∫ t, thermalDiff src.w β t ∂νZ = ∫ t, thermalDiff src.w β t ∂lam) :
    ∃ measZ : SourceCrossingMeasure src a, measZ.ν = σ + νZ := by
  have hσle : σ ≤ meas₁.ν := by rw [h₁]; exact Measure.le_add_right le_rfl
  have hlamle : lam ≤ meas₁.ν := by rw [h₁]; exact Measure.le_add_left le_rfl
  have hσlap : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) σ :=
    fun {β} hβ => (meas₁.finite_laplace hβ).mono_measure hσle
  have hlamlap : ∀ {β : ℝ}, 0 < β → IntegrableOn (fun t => Real.exp (-2 * π * β * t)) (Ici 0) lam :=
    fun {β} hβ => (meas₁.finite_laplace hβ).mono_measure hlamle
  have hlam0 : lam (Iio 0) = 0 := le_antisymm ((hlamle _).trans (by
    have := meas₁.supp_nonneg; exact this.le)) bot_le
  have hsum0 : (σ + νZ) (Iio 0) = 0 := by simp [hσ0, hνZ0]
  refine ⟨⟨σ + νZ, hsum0, fun {β} hβ => (hσlap hβ).add_measure (hZlap hβ), fun {β} hβ => ?_⟩, rfl⟩
  have hΞσ : Integrable (thermalDiff src.w β) σ :=
    integrable_thermalDiff_of_laplace hβ hσ0 (hσlap hβ) (hσlap (inv_pos.2 hβ))
  have hΞZ : Integrable (thermalDiff src.w β) νZ :=
    integrable_thermalDiff_of_laplace hβ hνZ0 (hZlap hβ) (hZlap (inv_pos.2 hβ))
  have hΞlam : Integrable (thermalDiff src.w β) lam :=
    integrable_thermalDiff_of_laplace hβ hlam0 (hlamlap hβ) (hlamlap (inv_pos.2 hβ))
  have hcr := meas₁.crossing hβ
  rw [restrict_Ici_zero_eq_self meas₁.supp_nonneg, h₁, integral_add_measure hΞσ hΞlam, ← hZeq hβ,
    ← integral_add_measure hΞσ hΞZ, ← restrict_Ici_zero_eq_self hsum0] at hcr
  exact hcr

end FormalResearch.ModularBootstrap.Integrality
