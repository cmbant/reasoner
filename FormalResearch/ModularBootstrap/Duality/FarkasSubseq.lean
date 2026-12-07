module

public import FormalResearch.ModularBootstrap.Duality.FarkasFull
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# `ds:farkas` in the paper's form (`dual_spectrum.tex`, Lemma `F_sep`)

* `exists_subseq_vagueLimit`: an ultrafilter vague limit of locally uniformly bounded measures on a
  locally compact second countable Hausdorff space is the vague limit of a subsequence (a countable
  dense subset of `C(Y, ℝ)` in the compact-open topology, cut off by compactly supported plateaus,
  and a diagonal argument).
* `ds_farkas`: the whole of Lemma `F_sep` for a locally compact Hausdorff `Y` with metrizable
  one-point compactification: the positive extension with a moment bound for `C₀ ≥ 0`, the
  Carathéodory bound `n + 1` on the number of atoms, and the compactness clause with the symmetry
  clause, the limit taken along a subsequence.  Built from `FarkasFull` (the symmetry clause, the
  zero budget, the Carathéodory clause on `X = ⋂ X_j`) and `PositiveExtension`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Duality

section Subseq

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Subsequence extraction** (`C(Y, ℝ)` is separable in the compact-open topology): if `ν'` is a
vague limit of locally uniformly bounded measures `ν_j` along an ultrafilter `𝒰 ≤ atTop`, then
`ν'` is the vague limit of a subsequence `ν_{φ n}`. -/
theorem exists_subseq_vagueLimit {ν : ℕ → Measure Y} [∀ j, IsFiniteMeasureOnCompacts (ν j)]
    (hbd : ∀ K : Set Y, IsCompact K → ∃ M : ℝ, ∀ j, (ν j K).toReal ≤ M)
    {ν' : Measure Y} [IsFiniteMeasureOnCompacts ν'] {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (h : IsVagueLimitAlong (𝒰 : Filter ℕ) ν ν') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsVagueLimitAlong atTop (fun n => ν (φ n)) ν' := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(Y, ℝ)
  obtain ⟨KE⟩ : Nonempty (CompactExhaustion Y) := inferInstance
  choose χ hχ1 _hχ0 hχcs hχ01 using fun m : ℕ =>
    exists_continuous_one_zero_of_isCompact (KE.isCompact m) isClosed_empty (disjoint_empty _)
  have : Countable D := hDc.to_subtype
  have : Nonempty D := hDd.nonempty.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × D)
  let F : ℕ → Y → ℝ := fun k y => χ (e k).1 y * ((e k).2 : C(Y, ℝ)) y
  have hFc : ∀ k, Continuous (F k) := fun k => (χ (e k).1).continuous.mul ((e k).2 : C(Y, ℝ)).continuous
  have hFcs : ∀ k, HasCompactSupport (F k) := fun k => (hχcs (e k).1).mul_right
  have hfreq : ∀ n : ℕ, ∃ᶠ j in atTop, ∀ k ∈ Finset.range (n + 1),
      |∫ y, F k y ∂(ν j) - ∫ y, F k y ∂ν'| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hev : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ k ∈ Finset.range (n + 1),
        |∫ y, F k y ∂(ν j) - ∫ y, F k y ∂ν'| < 1 / ((n : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro k _
      have := Metric.tendsto_nhds.1 (h (F k) (hFc k) (hFcs k)) (1 / ((n : ℝ) + 1)) (by positivity)
      filter_upwards [this] with j hj
      rwa [Real.dist_eq] at hj
    exact (hev.frequently).filter_mono h𝒰
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨φ, hφ, fun g hg hcs => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := KE.exists_superset_of_isCompact hcs
  set T := tsupport (χ m) with hT
  have hTc : IsCompact T := hχcs m
  have hKT : KE m ⊆ T := fun y hy => subset_tsupport _ (by simp [hχ1 m hy])
  obtain ⟨M, hM⟩ := hbd T hTc
  set M' : ℝ := max M 0 + (ν' T).toReal + 1 with hM'
  have hM'pos : 0 < M' := by
    have := ENNReal.toReal_nonneg (a := ν' T)
    have := le_max_right M 0
    linarith
  set δ : ℝ := ε / (4 * M') with hδ
  have hδpos : 0 < δ := by positivity
  -- approximant
  set g0 : C(Y, ℝ) := ⟨g, hg⟩ with hg0
  have hnb : (𝓝[D] g0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hDd g0)
  have hlim : Tendsto (fun f : C(Y, ℝ) => f) (𝓝[D] g0) (𝓝 g0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hunif := Metric.tendstoUniformlyOn_iff.1
    ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim) T hTc) δ hδpos
  have hmemD : ∀ᶠ f in 𝓝[D] g0, f ∈ D := self_mem_nhdsWithin
  obtain ⟨d, hdunif, hdD⟩ := (hunif.and hmemD).exists
  obtain ⟨k₀, hk₀⟩ := he (m, ⟨d, hdD⟩)
  have hFk : ∀ y, F k₀ y = χ m y * d y := fun y => by simp [F, hk₀]
  -- pointwise approximation
  have hpt : ∀ y, |g y - F k₀ y| ≤ δ := by
    intro y
    rw [hFk]
    by_cases hyT : y ∈ T
    · have hgχ : g y = χ m y * g y := by
        by_cases hyK : y ∈ KE m
        · rw [hχ1 m hyK]; simp
        · have : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hyK (hm hy))
          rw [this]; simp
      have h1 : |g y - d y| < δ := by
        have := hdunif y hyT
        rw [Real.dist_eq] at this
        exact this
      have h01 := hχ01 m y
      calc |g y - χ m y * d y| = |χ m y * (g y - d y)| := by rw [mul_sub, ← hgχ]
        _ = χ m y * |g y - d y| := by rw [abs_mul, abs_of_nonneg h01.1]
        _ ≤ 1 * δ := mul_le_mul h01.2 h1.le (abs_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · have hχ0y : χ m y = 0 := image_eq_zero_of_notMem_tsupport hyT
      have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hyT (hKT (hm hy)))
      rw [hχ0y, hgy]; simpa using hδpos.le
  have hdiff_cs : HasCompactSupport (fun y => g y - F k₀ y) := hcs.sub (hFcs k₀)
  have hdiff_sub : tsupport (fun y => g y - F k₀ y) ⊆ T := by
    refine closure_minimal (fun y hy => ?_) hTc.isClosed
    by_contra hyT
    apply hy
    have : g y = 0 := image_eq_zero_of_notMem_tsupport (fun hy' => hyT (hKT (hm hy')))
    have h2 : F k₀ y = 0 := by
      rw [hFk, image_eq_zero_of_notMem_tsupport (f := χ m) hyT]; simp
    simp [this, h2]
  have hbound : ∀ μ : Measure Y, [IsFiniteMeasureOnCompacts μ] →
      |∫ y, g y ∂μ - ∫ y, F k₀ y ∂μ| ≤ δ * (μ T).toReal := by
    intro μ _
    have hint1 : Integrable g μ := integrable_of_cs' hg hcs
    have hint2 : Integrable (F k₀) μ := integrable_of_cs' (hFc k₀) (hFcs k₀)
    rw [← integral_sub hint1 hint2]
    refine (abs_integral_le_of_support' hdiff_cs hpt).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hδpos.le
    exact ENNReal.toReal_mono hTc.measure_lt_top.ne (measure_mono hdiff_sub)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ k₀, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : k₀ ≤ n := (le_max_right _ _).trans hn
  have hmid := hP n k₀ (Finset.mem_range.2 (Nat.lt_succ_of_le hn2))
  have hb1 := hbound (ν (φ n))
  have hb2 := hbound ν'
  have hm1 : (ν (φ n) T).toReal ≤ M' := by
    have := hM (φ n)
    have := le_max_left M 0
    have := ENNReal.toReal_nonneg (a := ν' T)
    linarith
  have hm2 : (ν' T).toReal ≤ M' := by
    have := le_max_right M 0
    linarith
  have hsmall : 1 / ((n : ℝ) + 1) < ε / 2 := by
    have hn' : (N₁ : ℝ) ≤ n := Nat.cast_le.2 hn1
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h2
    linarith
  have hδM : δ * M' = ε / 4 := by rw [hδ]; field_simp
  rw [Real.dist_eq]
  have e1 : ∫ u, g u ∂(ν (φ n)) - ∫ u, g u ∂ν' =
      (∫ y, g y ∂(ν (φ n)) - ∫ y, F k₀ y ∂(ν (φ n))) +
        (∫ y, F k₀ y ∂(ν (φ n)) - ∫ y, F k₀ y ∂ν') -
        (∫ y, g y ∂ν' - ∫ y, F k₀ y ∂ν') := by ring
  rw [e1]
  have a1 : |∫ y, g y ∂(ν (φ n)) - ∫ y, F k₀ y ∂(ν (φ n))| ≤ ε / 4 :=
    hb1.trans (by nlinarith [hδpos, hm1, hδM])
  have a3 : |∫ y, g y ∂ν' - ∫ y, F k₀ y ∂ν'| ≤ ε / 4 :=
    hb2.trans (by nlinarith [hδpos, hm2, hδM])
  calc _ ≤ |(∫ y, g y ∂(ν (φ n)) - ∫ y, F k₀ y ∂(ν (φ n))) +
        (∫ y, F k₀ y ∂(ν (φ n)) - ∫ y, F k₀ y ∂ν')| + |∫ y, g y ∂ν' - ∫ y, F k₀ y ∂ν'| :=
        abs_sub _ _
    _ ≤ (|∫ y, g y ∂(ν (φ n)) - ∫ y, F k₀ y ∂(ν (φ n))| +
        |∫ y, F k₀ y ∂(ν (φ n)) - ∫ y, F k₀ y ∂ν'|) +
        |∫ y, g y ∂ν' - ∫ y, F k₀ y ∂ν'| := by gcongr; exact abs_add_le _ _
    _ < ε := by linarith

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
/-- A weighted budget bounds the mass of compact sets uniformly. -/
lemma mass_bound_of_budget {w : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) {ν : ℕ → Measure Y}
    (hb : ∀ j, ∫⁻ y, ENNReal.ofReal (w y) ∂(ν j) ≤ ENNReal.ofReal C₀) :
    ∀ K : Set Y, IsCompact K → ∃ M : ℝ, ∀ j, (ν j K).toReal ≤ M := by
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun j => by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hw.continuousOn
  have hmpos : 0 < w y₀ := hwpos y₀
  refine ⟨C₀ / w y₀, fun j => ?_⟩
  have h1 : ENNReal.ofReal (w y₀) * ν j K ≤ ENNReal.ofReal C₀ := by
    calc ENNReal.ofReal (w y₀) * ν j K = ∫⁻ y in K, ENNReal.ofReal (w y₀) ∂(ν j) :=
          (setLIntegral_const K _).symm
      _ ≤ ∫⁻ y in K, ENNReal.ofReal (w y) ∂(ν j) :=
          setLIntegral_mono' hK.measurableSet fun y hy =>
            ENNReal.ofReal_le_ofReal (isMinOn_iff.1 hmin y hy)
      _ ≤ ∫⁻ y, ENNReal.ofReal (w y) ∂(ν j) := setLIntegral_le_lintegral _ _
      _ ≤ _ := hb j
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmpos.le, ENNReal.toReal_ofReal hC₀] at h2
  rw [le_div_iff₀ hmpos]; linarith

end Subseq

section Headline

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MetrizableSpace (OnePoint Y)] [MeasurableSpace Y] [BorelSpace Y]

/-- **`ds:farkas`** (Lemma `F_sep`, positive extension with a moment bound) in the paper's form:
`Y` locally compact Hausdorff with metrizable one-point compactification, closed `X_1 ⊇ X_2 ⊇ ⋯`
(`X = ⋂ X_j`), `w > 0` continuous, `f_i / w ∈ C₀(Y)`, `C₀ ≥ 0`, any family `i : I` of constraints
with moments `a_i`.  Conclusions:

1. under the separation hypothesis (`ds:positive-moments`) for every `j`, finite combination and
   `b ≥ 0`: a positive Radon measure `ν` carried by `X` with `∫ w dν ≤ C₀`, `f_i ∈ L¹(ν)` and
   `∫ f_i dν = a_i`; and for every finite subfamily `u` a finitely atomic measure with at most
   `|u| + 1` atoms in `X`, budget `≤ C₀` and the moments of `u`;
2. (compactness, no separation hypothesis) any sequence of positive Radon measures `ν_j` carried by
   `X_j` with the budget and all moments has a vaguely convergent subsequence whose limit is carried
   by `X`, has the budget and the moments, and is invariant under every homeomorphism of `Y` that
   preserves all `ν_j` (the symmetry clause).

Scope: the index type is `I : Type` (Lean universe restriction of `exists_atomic_exact`); a locally
compact Hausdorff space has a metrizable one-point compactification iff it is second countable
(`secondCountable_of_metrizable_onePoint`), the hypothesis of the paper's "moreover" clause, which
is here assumed throughout (the paper's existence clause for a general locally compact Hausdorff
`Y` is not formalised; every use in the papers is a subset of a Euclidean space). -/
theorem ds_farkas {I : Type} {w : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {X : ℕ → Set Y} (hXc : ∀ j, IsClosed (X j)) (hXa : Antitone X)
    {f : I → Y → ℝ} (hF : ∀ i, Continuous fun y => f i y / w y)
    (hF0 : ∀ i, Tendsto (fun y => f i y / w y) (cocompact Y) (𝓝 0)) {a : I → ℝ} :
    ((∀ (j : ℕ) (u : Finset I) (lam : I → ℝ) (b : ℝ), 0 ≤ b →
        (∀ y ∈ X j, 0 ≤ b + ∑ i ∈ u, lam i * (f i y / w y)) → 0 ≤ b * C₀ + ∑ i ∈ u, lam i * a i) →
      (∃ ν : Measure Y, IsFiniteMeasureOnCompacts ν ∧ ν (⋂ j, X j)ᶜ = 0 ∧
        ∫⁻ y, ENNReal.ofReal (w y) ∂ν ≤ ENNReal.ofReal C₀ ∧
        ∀ i, Integrable (f i) ν ∧ ∫ y, f i y ∂ν = a i) ∧
      ∀ u : Finset I, ∃ (ι : Type) (_ : Fintype ι) (y : ι → Y) (r : ι → ℝ),
        Fintype.card ι ≤ u.card + 1 ∧ (∀ k, y k ∈ ⋂ j, X j) ∧ (∀ k, 0 ≤ r k) ∧
        ∑ k, r k * w (y k) ≤ C₀ ∧ ∀ i ∈ u, ∑ k, r k * f i (y k) = a i) ∧
    ∀ (ν : ℕ → Measure Y), (∀ j, IsFiniteMeasureOnCompacts (ν j)) →
      (∀ j, ν j (X j)ᶜ = 0) → (∀ j, ∫⁻ y, ENNReal.ofReal (w y) ∂(ν j) ≤ ENNReal.ofReal C₀) →
      (∀ j i, ∫ y, f i y ∂(ν j) = a i) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν' : Measure Y, IsFiniteMeasureOnCompacts ν' ∧
        IsVagueLimitAlong atTop (fun n => ν (φ n)) ν' ∧
        ν' (⋂ j, X j)ᶜ = 0 ∧ ∫⁻ y, ENNReal.ofReal (w y) ∂ν' ≤ ENNReal.ofReal C₀ ∧
        (∀ i, Integrable (f i) ν' ∧ ∫ y, f i y ∂ν' = a i) ∧
        ∀ σ : Y ≃ₜ Y, (∀ j, (ν j).map σ = ν j) → ν'.map σ = ν' := by
  have := secondCountable_of_metrizable_onePoint (Y := Y)
  have hf : ∀ i, Continuous (f i) := fun i => by
    have := (hF i).mul hw
    refine this.congr fun y => ?_
    exact div_mul_cancel₀ _ (hwpos y).ne'
  have hdecay : ∀ i, ∀ ε > 0, ∃ K : Set Y, IsCompact K ∧ ∀ y ∈ X 0, y ∉ K → |f i y| ≤ ε * w y := by
    intro i ε hε
    have h := (Metric.tendsto_nhds.1 (hF0 i) ε hε)
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (Filter.eventually_iff.1 h)
    refine ⟨K, hK, fun y _ hyK => ?_⟩
    have h1 : dist (f i y / w y) 0 < ε := hKs hyK
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hwpos y), div_lt_iff₀ (hwpos y)] at h1
    linarith [mul_comm ε (w y)]
  refine ⟨fun H => ?_, fun ν hν hs hb hm => ?_⟩
  · obtain ⟨ν, h1, h2, h3, h4⟩ := farkas_separation_nonneg hw hwpos hC₀ hXc hXa hf hdecay H
    refine ⟨⟨ν, h1, h2, h3, h4⟩, fun u => ?_⟩
    by_cases h0 : C₀ = 0
    · subst h0
      refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, by simp, by simp, by simp,
        fun i _ => ?_⟩
      simpa using (moments_zero_of_budget_zero hw hwpos hf hdecay H i).symm
    · refine farkas_finite_of_measure (isClosed_iInter hXc) hw hwpos
        (lt_of_le_of_ne hC₀ (Ne.symm h0)) hf (fun i ε hε => ?_) ν h2 h3 h4 u
      obtain ⟨K, hK, hKd⟩ := hdecay i ε hε
      exact ⟨K, hK, fun y hy hyK => hKd y (mem_iInter.1 hy 0) hyK⟩
  · have := hν
    obtain ⟨ν', h1, h2, h3, h4, h5, h6⟩ := farkas_compactness_symm hw hwpos hC₀ hXc hXa hf hdecay ν
      hs hb hm (Ultrafilter.of atTop) (Ultrafilter.of_le _)
    obtain ⟨φ, hφ, hlim⟩ := exists_subseq_vagueLimit (mass_bound_of_budget hw hwpos hC₀ hb)
      (Ultrafilter.of_le _) h2
    exact ⟨φ, hφ, ν', h1, hlim, h3, h4, h5, h6⟩

end Headline

/-- info: 'FormalResearch.ModularBootstrap.Duality.exists_subseq_vagueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.exists_subseq_vagueLimit

/-- info: 'FormalResearch.ModularBootstrap.Duality.ds_farkas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.ds_farkas

end FormalResearch.ModularBootstrap.Duality
