module

public import FormalResearch.ModularBootstrap.Duality.PositiveExtension
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# `ds:farkas`: symmetry clause, zero budget and Carathéodory clause

Completes `PositiveExtension` towards the whole of Lemma `F_sep` (`ds:farkas`, assembled in
`FarkasSubseq.ds_farkas`):

* `IsVagueLimitAlong.unique`, `IsVagueLimitAlong.map_homeomorph`,
  `IsVagueLimitAlong.map_eq_of_invariant` (**symmetry clause**): a vague limit of measures invariant
  under a homeomorphism `σ` is `σ`-invariant (uniqueness of the vague limit, by Riesz–Markov
  regularity of locally finite measures on a second countable locally compact Hausdorff space);
* `secondCountable_of_metrizable_onePoint`: a metrizable one-point compactification gives second
  countability (the paper's topological hypothesis implies that of `PositiveExtension`);
* `farkas_separation_nonneg`, `moments_zero_of_budget_zero`: the case `C₀ = 0`;
* `farkas_finite_of_measure`: Carathéodory clause on `X = ⋂ X_j` from the existence clause;
* `farkas_compactness_symm`: the compactness clause with `C₀ ≥ 0` and the symmetry clause.
-/

@[expose] public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Duality

section Uniq

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {𝒥 : Type*}
  {l : Filter 𝒥} {μ : 𝒥 → Measure Y} {ν : Measure Y}

/-- A vague limit is unique among locally finite measures. -/
theorem IsVagueLimitAlong.unique [l.NeBot] {ν' : Measure Y} [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts ν'] (h : IsVagueLimitAlong l μ ν)
    (h' : IsVagueLimitAlong l μ ν') : ν = ν' := by
  have : ν.Regular := inferInstance
  have : ν'.Regular := inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  exact tendsto_nhds_unique (h g g.continuous g.hasCompactSupport)
    (h' g g.continuous g.hasCompactSupport)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
/-- Transport of a vague limit by a homeomorphism. -/
theorem IsVagueLimitAlong.map_homeomorph (h : IsVagueLimitAlong l μ ν) (σ : Y ≃ₜ Y) :
    IsVagueLimitAlong l (fun j => (μ j).map σ) (ν.map σ) := by
  intro g hg hcs
  have key : ∀ m : Measure Y, ∫ u, g u ∂(m.map σ) = ∫ u, g (σ u) ∂m := fun m =>
    integral_map_equiv σ.toMeasurableEquiv g
  simp only [key]
  exact h (g ∘ σ) (hg.comp σ.continuous) (hcs.comp_homeomorph σ)

/-- **Symmetry clause**: a vague limit of `σ`-invariant measures is `σ`-invariant. -/
theorem IsVagueLimitAlong.map_eq_of_invariant [l.NeBot] [IsFiniteMeasureOnCompacts ν]
    (h : IsVagueLimitAlong l μ ν) (σ : Y ≃ₜ Y) (hσ : ∀ j, (μ j).map σ = μ j) :
    ν.map σ = ν := by
  have h' := h.map_homeomorph σ
  simp only [hσ] at h'
  have := Measure.IsFiniteMeasureOnCompacts.map ν σ
  exact h'.unique h

end Uniq

section OnePt

variable {Y : Type*} [TopologicalSpace Y]

/-- The paper's topological hypothesis (metrizable one-point compactification) gives second
countability. -/
theorem secondCountable_of_metrizable_onePoint [MetrizableSpace (OnePoint Y)] :
    SecondCountableTopology Y := by
  have : SecondCountableTopology (OnePoint Y) := inferInstance
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.secondCountableTopology

end OnePt
section Full

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- The ratio `f / w` is bounded on a set `Z` outside a compact set where it is small. -/
lemma ratio_bounded {w f : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y) (hf : Continuous f)
    {Z : Set Y} (hdecay : ∀ ε > 0, ∃ K : Set Y, IsCompact K ∧ ∀ y ∈ Z, y ∉ K → |f y| ≤ ε * w y) :
    ∃ B : ℝ, ∀ y ∈ Z, |f y / w y| ≤ B := by
  obtain ⟨K, hK, hKd⟩ := hdecay 1 one_pos
  have hc : Continuous fun y => f y / w y := hf.div hw fun y => (hwpos y).ne'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, fun y hy => ?_⟩
  by_cases hyK : y ∈ K
  · have := hB y hyK
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [abs_div, abs_of_pos (hwpos y), div_le_iff₀ (hwpos y)]
    have h1 : |f y| ≤ 1 * w y := hKd y hy hyK
    nlinarith only [h1, le_max_right B 1, hwpos y]

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- Zero budget: the separation hypothesis forces all prescribed moments to vanish. -/
lemma moments_zero_of_budget_zero {I : Type} {w : Y → ℝ} (hw : Continuous w)
    (hwpos : ∀ y, 0 < w y) {X : ℕ → Set Y} {f : I → Y → ℝ} (hf : ∀ i, Continuous (f i))
    (hdecay : ∀ i, ∀ ε > 0, ∃ K : Set Y, IsCompact K ∧ ∀ y ∈ X 0, y ∉ K → |f i y| ≤ ε * w y)
    {a : I → ℝ}
    (H : ∀ (j : ℕ) (u : Finset I) (lam : I → ℝ) (b : ℝ), 0 ≤ b →
      (∀ y ∈ X j, 0 ≤ b + ∑ i ∈ u, lam i * (f i y / w y)) → 0 ≤ b * 0 + ∑ i ∈ u, lam i * a i)
    (i : I) : a i = 0 := by
  obtain ⟨B, hB⟩ := ratio_bounded hw hwpos (hf i) (hdecay i)
  have hB0 : ∀ y ∈ X 0, |f i y / w y| ≤ max B 0 := fun y hy => (hB y hy).trans (le_max_left _ _)
  have hb0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  have h1 := H 0 {i} (fun _ => 1) (max B 0) hb0 fun y hy => by
    have := (abs_le.1 (hB0 y hy)).1
    simp; linarith
  have h2 := H 0 {i} (fun _ => -1) (max B 0) hb0 fun y hy => by
    have := (abs_le.1 (hB0 y hy)).2
    simp only [Finset.sum_singleton]; linarith
  simp at h1 h2
  linarith

/-- **Existence clause of `ds:farkas` for `C₀ ≥ 0`** (the zero budget is the paper's first case
of the proof: all moments vanish and `ν = 0`). -/
theorem farkas_separation_nonneg {I : Type} {w : Y → ℝ} (hw : Continuous w)
    (hwpos : ∀ y, 0 < w y) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {X : ℕ → Set Y} (hXc : ∀ j, IsClosed (X j))
    (hXa : Antitone X) {f : I → Y → ℝ} (hf : ∀ i, Continuous (f i))
    (hdecay : ∀ i, ∀ ε > 0, ∃ K : Set Y, IsCompact K ∧ ∀ y ∈ X 0, y ∉ K → |f i y| ≤ ε * w y)
    {a : I → ℝ}
    (H : ∀ (j : ℕ) (u : Finset I) (lam : I → ℝ) (b : ℝ), 0 ≤ b →
      (∀ y ∈ X j, 0 ≤ b + ∑ i ∈ u, lam i * (f i y / w y)) → 0 ≤ b * C₀ + ∑ i ∈ u, lam i * a i) :
    ∃ ν : Measure Y, IsFiniteMeasureOnCompacts ν ∧ ν (⋂ j, X j)ᶜ = 0 ∧
      ∫⁻ y, ENNReal.ofReal (w y) ∂ν ≤ ENNReal.ofReal C₀ ∧
      ∀ i, Integrable (f i) ν ∧ ∫ y, f i y ∂ν = a i := by
  by_cases h0 : C₀ = 0
  · subst h0
    refine ⟨0, inferInstance, by simp, by simp, fun i => ⟨integrable_zero_measure, ?_⟩⟩
    rw [integral_zero_measure]
    exact (moments_zero_of_budget_zero hw hwpos hf hdecay H i).symm
  · exact farkas_separation hw hwpos (lt_of_le_of_ne hC₀ (Ne.symm h0)) hXc hXa hf hdecay H

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
/-- **Carathéodory clause of `ds:farkas`**: if a measure `ν` carried by the closed set `X` has the
budget `∫ w dν ≤ C₀` and the moments `∫ f_i dν = a_i`, then for every finite subfamily `u` there is
a finitely atomic measure with at most `|u| + 1` atoms in `X`, the same budget bound and the moments
of `u`. -/
theorem farkas_finite_of_measure {I : Type} {X : Set Y} (hXc : IsClosed X) {w : Y → ℝ}
    (hw : Continuous w) (hwpos : ∀ y, 0 < w y) {C₀ : ℝ} (hC₀ : 0 < C₀) {f : I → Y → ℝ}
    (hf : ∀ i, Continuous (f i))
    (hdecay : ∀ i, ∀ ε > 0, ∃ K : Set Y, IsCompact K ∧ ∀ y ∈ X, y ∉ K → |f i y| ≤ ε * w y)
    {a : I → ℝ} (ν : Measure Y) (hν : ν Xᶜ = 0)
    (hb : ∫⁻ y, ENNReal.ofReal (w y) ∂ν ≤ ENNReal.ofReal C₀)
    (hm : ∀ i, Integrable (f i) ν ∧ ∫ y, f i y ∂ν = a i) (u : Finset I) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → Y) (r : ι → ℝ), Fintype.card ι ≤ u.card + 1 ∧
      (∀ k, y k ∈ X) ∧ (∀ k, 0 ≤ r k) ∧ ∑ k, r k * w (y k) ≤ C₀ ∧
      ∀ i ∈ u, ∑ k, r k * f i (y k) = a i := by
  refine farkas_finite hXc hw hwpos hC₀ hf hdecay u fun lam b hb0 hpos => ?_
  have hwae : ∀ᵐ y ∂ν, 0 ≤ w y := Eventually.of_forall fun y => (hwpos y).le
  have hwint : Integrable w ν := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hwae]
    exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have hwle : ∫ y, w y ∂ν ≤ C₀ := by
    have := (ofReal_integral_eq_lintegral_ofReal hwint hwae).trans_le hb
    exact (ENNReal.ofReal_le_ofReal_iff hC₀.le).1 this
  have hint : Integrable (fun y => b * w y + ∑ i ∈ u, lam i * f i y) ν :=
    (hwint.const_mul b).add (integrable_finsetSum _ fun i _ => (hm i).1.const_mul _)
  have hval : ∫ y, (b * w y + ∑ i ∈ u, lam i * f i y) ∂ν = b * ∫ y, w y ∂ν + ∑ i ∈ u, lam i * a i := by
    rw [integral_add (hwint.const_mul b) (integrable_finsetSum _ fun i _ => (hm i).1.const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ => (hm i).1.const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (hm i).2]
  have hnn : 0 ≤ ∫ y, (b * w y + ∑ i ∈ u, lam i * f i y) ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with y hy
    have hyX : y ∈ X := by simpa using hy
    have h1 := hpos y hyX
    have e : b * w y + ∑ i ∈ u, lam i * f i y =
        w y * (b + ∑ i ∈ u, lam i * (f i y / w y)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        have := (hwpos y).ne'
        field_simp
    rw [e]
    exact mul_nonneg (hwpos y).le h1
  rw [hval] at hnn
  nlinarith only [hnn, hwle, hb0]

/-- **Compactness clause of `ds:farkas` with the symmetry clause and `C₀ ≥ 0`**: positive measures
`ν_j` carried by `X_j` with the budget `∫ w dν_j ≤ C₀` and all moments `∫ f_i dν_j = a_i` have,
along every ultrafilter `𝒰 ≤ atTop`, a vague limit `ν'` carried by `⋂ X_j` with the same budget and
moments; and if a homeomorphism `σ` of `Y` preserves every `ν_j`, it preserves `ν'`. -/
theorem farkas_compactness_symm {I : Type*} {w : Y → ℝ} (hw : Continuous w)
    (hwpos : ∀ y, 0 < w y) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {X : ℕ → Set Y} (hXc : ∀ j, IsClosed (X j))
    (hXa : Antitone X) {f : I → Y → ℝ} (hf : ∀ i, Continuous (f i))
    (hdecay : ∀ i, ∀ ε > 0, ∃ K : Set Y, IsCompact K ∧ ∀ y ∈ X 0, y ∉ K → |f i y| ≤ ε * w y)
    {a : I → ℝ} (ν : ℕ → Measure Y) [∀ j, IsFiniteMeasureOnCompacts (ν j)]
    (hsupp : ∀ j, ν j (X j)ᶜ = 0)
    (hbudget : ∀ j, ∫⁻ y, ENNReal.ofReal (w y) ∂(ν j) ≤ ENNReal.ofReal C₀)
    (hmom : ∀ j i, ∫ y, f i y ∂(ν j) = a i) (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ ν' : Measure Y, IsFiniteMeasureOnCompacts ν' ∧ IsVagueLimitAlong (𝒰 : Filter ℕ) ν ν' ∧
      ν' (⋂ j, X j)ᶜ = 0 ∧ ∫⁻ y, ENNReal.ofReal (w y) ∂ν' ≤ ENNReal.ofReal C₀ ∧
      (∀ i, Integrable (f i) ν' ∧ ∫ y, f i y ∂ν' = a i) ∧
      ∀ σ : Y ≃ₜ Y, (∀ j, (ν j).map σ = ν j) → ν'.map σ = ν' := by
  by_cases h0 : C₀ = 0
  · subst h0
    have hz : ∀ j, ν j = 0 := fun j => by
      have hb : ∫⁻ y, ENNReal.ofReal (w y) ∂(ν j) = 0 := le_antisymm (by simpa using hbudget j) bot_le
      rw [lintegral_eq_zero_iff hw.measurable.ennreal_ofReal] at hb
      have hae : ∀ᵐ y ∂(ν j), False := by
        filter_upwards [hb] with y hy
        have : ENNReal.ofReal (w y) = 0 := hy
        exact absurd (ENNReal.ofReal_eq_zero.1 this) (not_le.2 (hwpos y))
      simpa using hae
    refine ⟨0, inferInstance, ?_, by simp, by simp, fun i => ⟨integrable_zero_measure, ?_⟩,
      fun σ _ => by simp⟩
    · intro g _ _
      simp [hz]
    · rw [integral_zero_measure]
      have := hmom 0 i
      simpa [hz] using this
  · obtain ⟨ν', h1, h2, h3, h4, h5⟩ := farkas_compactness hw hwpos
      (lt_of_le_of_ne hC₀ (Ne.symm h0)) hXc hXa hf hdecay ν hsupp hbudget hmom 𝒰 h𝒰
    exact ⟨ν', h1, h2, h3, h4, h5, fun σ hσ => h2.map_eq_of_invariant σ hσ⟩

end Full



/-- info: 'FormalResearch.ModularBootstrap.Duality.IsVagueLimitAlong.map_eq_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.IsVagueLimitAlong.map_eq_of_invariant

end FormalResearch.ModularBootstrap.Duality
