module

public import FormalResearch.ModularBootstrap.Duality.FarkasSubseq
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# `ds:farkas` for a general locally compact Hausdorff space (`dual_spectrum.tex`, Lemma `F_sep`)

The existence and atoms clauses of `ds:farkas` for a locally compact Hausdorff space `Y` which
need not be second countable.  The route follows the paper: the finitely atomic measures of
`farkas_finite`, pushed to the one-point compactification `Z = OnePoint Y` with the weights
`r_k w(y_k)`, have mass `≤ C₀`; an ultrafilter vague limit on the compact space `Z`, regularised by
Riesz–Markov–Kakutani, is a regular finite measure `m`; the ratios `F_i = f_i / w` extend by `0`
at `∞` continuously; and `ν = (m ∘ coe) / w` on `Y`.

* `farkas_separation_general`: existence clause, no countability hypothesis.
* `ds_farkas_general`: Lemma `F_sep` with the existence and Carathéodory clauses for every
  locally compact Hausdorff `Y`, and the compactness and symmetry clauses under the paper's
  hypothesis that the one-point compactification is metrizable (`ds_farkas`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Duality

section Transfer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

local instance : MeasurableSpace (OnePoint Y) := borel (OnePoint Y)
local instance : BorelSpace (OnePoint Y) := ⟨rfl⟩

omit [T2Space Y] [LocallyCompactSpace Y] in
lemma onePoint_some_measurableEmbedding :
    MeasurableEmbedding (OnePoint.some : Y → OnePoint Y) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

/-- The measure `ν = (m ∘ coe) / w` on `Y` obtained from a measure `m` on `OnePoint Y`. -/
noncomputable def transferMeasure (w : Y → ℝ) (m : Measure (OnePoint Y)) : Measure Y :=
  (m.comap (OnePoint.some : Y → OnePoint Y)).withDensity fun y => ENNReal.ofReal (1 / w y)

omit [T2Space Y] [LocallyCompactSpace Y] in
lemma transferMeasure_budget {w : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y)
    (m : Measure (OnePoint Y)) :
    ∫⁻ y, ENNReal.ofReal (w y) ∂(transferMeasure w m) ≤ m univ := by
  have hd : Measurable fun y => ENNReal.ofReal (1 / w y) :=
    (continuous_const.div hw fun y => (hwpos y).ne').measurable.ennreal_ofReal
  unfold transferMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hw.measurable.ennreal_ofReal]
  have : ((fun y => ENNReal.ofReal (1 / w y)) * fun y => ENNReal.ofReal (w y)) = fun _ => 1 := by
    funext y
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by have := hwpos y; positivity)]
    rw [one_div, inv_mul_cancel₀ (hwpos y).ne']; simp
  rw [this, lintegral_const, one_mul, onePoint_some_measurableEmbedding.comap_apply, image_univ]
  exact measure_mono (subset_univ _)

omit [LocallyCompactSpace Y] in
lemma transferMeasure_isFiniteMeasureOnCompacts {w : Y → ℝ} (hw : Continuous w)
    (hwpos : ∀ y, 0 < w y) (m : Measure (OnePoint Y)) [IsFiniteMeasure m] :
    IsFiniteMeasureOnCompacts (transferMeasure w m) := by
  refine ⟨fun K hK => ?_⟩
  have hc : Continuous fun y => 1 / w y := continuous_const.div hw fun y => (hwpos y).ne'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  unfold transferMeasure
  rw [withDensity_apply _ hK.measurableSet]
  calc ∫⁻ y in K, ENNReal.ofReal (1 / w y) ∂(m.comap (OnePoint.some : Y → OnePoint Y))
      ≤ ∫⁻ _ in K, ENNReal.ofReal B ∂(m.comap (OnePoint.some : Y → OnePoint Y)) :=
        setLIntegral_mono measurable_const fun y hy =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hB y hy))
    _ < ⊤ := by
        rw [setLIntegral_const, onePoint_some_measurableEmbedding.comap_apply]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [T2Space Y] [LocallyCompactSpace Y] in
lemma transferMeasure_null {w : Y → ℝ} (m : Measure (OnePoint Y)) {A : Set Y}
    (hA : m ((OnePoint.some : Y → OnePoint Y) '' A) = 0) : transferMeasure w m A = 0 :=
  withDensity_absolutelyContinuous _ _
    (by rw [onePoint_some_measurableEmbedding.comap_apply]; exact hA)

omit [T2Space Y] [LocallyCompactSpace Y] in
/-- Moments pass from `m` on `OnePoint Y` to `ν = (m ∘ coe) / w`: if `F` vanishes at `∞` and
`F = h / w` on `Y`, then `∫ h dν = ∫ F dm`. -/
lemma transferMeasure_integral {w : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y)
    (m : Measure (OnePoint Y)) (h : Y → ℝ) (F : OnePoint Y → ℝ) (hFinf : F OnePoint.infty = 0)
    (hFh : ∀ y : Y, F y = h y / w y) (hFi : Integrable F m) :
    Integrable h (transferMeasure w m) ∧ ∫ y, h y ∂(transferMeasure w m) = ∫ z, F z ∂m := by
  have hd : Measurable fun y => ENNReal.ofReal (1 / w y) :=
    (continuous_const.div hw fun y => (hwpos y).ne').measurable.ennreal_ofReal
  have hlt : ∀ᵐ y ∂(m.comap (OnePoint.some : Y → OnePoint Y)),
      ENNReal.ofReal (1 / w y) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he := onePoint_some_measurableEmbedding (Y := Y)
  have hconv : ∀ y, (ENNReal.ofReal (1 / w y)).toReal = 1 / w y := fun y =>
    ENNReal.toReal_ofReal (by have := hwpos y; positivity)
  have hFe : ∀ y : Y, h y * (ENNReal.ofReal (1 / w y)).toReal = F y := fun y => by
    rw [hconv, hFh]; ring
  have hFe' : ∀ y : Y, (ENNReal.ofReal (1 / w y)).toReal • h y = F y := fun y => by
    rw [smul_eq_mul, mul_comm]; exact hFe y
  have hrange : ∀ z : OnePoint Y, z ∉ range (OnePoint.some : Y → OnePoint Y) → F z = 0 := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact hFinf
    | coe y => exact absurd ⟨y, rfl⟩ hz
  have hint : Integrable (fun y : Y => F y) (m.comap (OnePoint.some : Y → OnePoint Y)) := by
    have h1 : Integrable F (Measure.map (OnePoint.some : Y → OnePoint Y)
        (m.comap (OnePoint.some : Y → OnePoint Y))) := by
      rw [he.map_comap]; exact hFi.restrict
    exact (he.integrable_map_iff).1 h1
  refine ⟨?_, ?_⟩
  · unfold transferMeasure
    rw [integrable_withDensity_iff hd hlt]
    simpa only [hFe] using hint
  · unfold transferMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hd hlt]
    simp only [hFe']
    rw [← he.integral_map (μ := m.comap (OnePoint.some : Y → OnePoint Y)) F, he.map_comap]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hrange

omit [T2Space Y] [LocallyCompactSpace Y] in
lemma transferMeasure_le {w : Y → ℝ} (m : Measure (OnePoint Y)) {B : ℝ}
    {S : Set Y} (hS : MeasurableSet S) (hB : ∀ y ∈ S, 1 / w y ≤ B) :
    transferMeasure w m S ≤ ENNReal.ofReal B * m ((OnePoint.some : Y → OnePoint Y) '' S) := by
  unfold transferMeasure
  rw [withDensity_apply _ hS]
  calc ∫⁻ y in S, ENNReal.ofReal (1 / w y) ∂(m.comap (OnePoint.some : Y → OnePoint Y))
      ≤ ∫⁻ _ in S, ENNReal.ofReal B ∂(m.comap (OnePoint.some : Y → OnePoint Y)) :=
        setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal (hB y hy)
    _ = _ := by rw [setLIntegral_const, onePoint_some_measurableEmbedding.comap_apply]

/-- `ν = (m ∘ coe) / w` is inner regular (every Borel set, with respect to compact sets) when `m`
is a finite inner regular measure on `OnePoint Y`: cut `Y` into the open sets `{w > 1/(n+1)}`,
where the density is bounded, and approximate from inside by compact sets pulled back from
`OnePoint Y`. -/
lemma transferMeasure_innerRegular {w : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y)
    (m : Measure (OnePoint Y)) [IsFiniteMeasure m] [m.InnerRegular] :
    (transferMeasure w m).InnerRegular := by
  have he := onePoint_some_measurableEmbedding (Y := Y)
  have hinj : Function.Injective (OnePoint.some : Y → OnePoint Y) := OnePoint.coe_injective
  set ν := transferMeasure w m with hν
  let U : ℕ → Set Y := fun n => {y | 1 / ((n : ℝ) + 1) < w y}
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_lt continuous_const hw
  have hUm : Monotone U := fun n k hnk y hy => by
    have hy' : 1 / ((n : ℝ) + 1) < w y := hy
    show 1 / ((k : ℝ) + 1) < w y
    refine lt_of_le_of_lt ?_ hy'
    exact one_div_le_one_div_of_le (by positivity) (by simpa using hnk)
  have hU : ⋃ n, U n = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hwpos y)
    exact ⟨n, hn⟩
  have hbound : ∀ n (S : Set Y), MeasurableSet S → S ⊆ U n →
      ν S ≤ ENNReal.ofReal ((n : ℝ) + 1) * m ((OnePoint.some : Y → OnePoint Y) '' S) := by
    intro n S hS hSU
    refine transferMeasure_le m hS fun y hy => ?_
    have h1 := hSU hy
    have h1 : 1 / ((n : ℝ) + 1) < w y := h1
    rw [div_le_iff₀ (hwpos y)]
    have h2 : 1 / ((n : ℝ) + 1) * ((n : ℝ) + 1) = 1 := by field_simp
    nlinarith only [h1, h2, hwpos y, (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  refine ⟨fun A hA r hr => ?_⟩
  have hAeq : A = ⋃ n, A ∩ U n := by rw [← inter_iUnion, hU, inter_univ]
  have hmono : Monotone fun n => A ∩ U n := fun n k h => inter_subset_inter_right _ (hUm h)
  have hsup : ν A = ⨆ n, ν (A ∩ U n) := by
    conv_lhs => rw [hAeq]
    exact hmono.measure_iUnion
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hsup ▸ hr)
  set B := A ∩ U n with hBdef
  have hBm : MeasurableSet B := hA.inter (hUo n).measurableSet
  have hBA : B ⊆ A := inter_subset_left
  set N : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) + 1) with hN
  have hNtop : N ≠ ⊤ := ENNReal.ofReal_ne_top
  have hNpos : N ≠ 0 := by
    rw [hN]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hBfin : ν B ≠ ⊤ :=
    ((hbound n B hBm inter_subset_right).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hNtop) (measure_lt_top _ _))).ne
  set t := ν B - r with ht
  have htpos : t ≠ 0 := (tsub_pos_of_lt hn).ne'
  have htfin : t ≠ ⊤ := ne_top_of_le_ne_top hBfin tsub_le_self
  set δ : ℝ≥0∞ := t / (2 * N) with hδ
  have hδ0 : δ ≠ 0 := (ENNReal.div_pos htpos (ENNReal.mul_ne_top (by simp) hNtop)).ne'
  have hSm : MeasurableSet ((OnePoint.some : Y → OnePoint Y) '' B) := he.measurableSet_image.2 hBm
  obtain ⟨K', hK'S, hK'c, hK'⟩ := hSm.exists_isCompact_lt_add (measure_ne_top m _) hδ0
  set K : Set Y := (OnePoint.some : Y → OnePoint Y) ⁻¹' K' with hKdef
  have hrange : K' ⊆ range (OnePoint.some : Y → OnePoint Y) :=
    hK'S.trans (image_subset_range _ _)
  have hKimg : (OnePoint.some : Y → OnePoint Y) '' K = K' := image_preimage_eq_of_subset hrange
  have hKc : IsCompact K :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_iff).2 (by rwa [hKimg])
  have hKB : K ⊆ B := fun y hy => by
    obtain ⟨y', hy', hyy⟩ := hK'S hy
    rw [hinj hyy] at hy'; exact hy'
  have hdiff : ν (B \ K) ≤ t / 2 := by
    refine (hbound n (B \ K) (hBm.diff hKc.measurableSet) (sdiff_subset.trans inter_subset_right)).trans ?_
    rw [Set.image_sdiff hinj, hKimg]
    have h1 : m ((OnePoint.some : Y → OnePoint Y) '' B \ K') < δ := by
      rw [measure_sdiff hK'S hK'c.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
      exact ENNReal.sub_lt_of_lt_add (measure_mono hK'S) (by rwa [add_comm] at hK')
    calc N * m ((OnePoint.some : Y → OnePoint Y) '' B \ K') ≤ N * δ := mul_le_mul_right h1.le N
      _ = t / 2 := by
        rw [hδ, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
        calc N * (t * (2⁻¹ * N⁻¹)) = t * 2⁻¹ * (N * N⁻¹) := by ring
          _ = t / 2 := by rw [ENNReal.mul_inv_cancel hNpos hNtop, mul_one, div_eq_mul_inv]
  refine ⟨K, hKB.trans hBA, hKc, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ν (B \ K) = ν B - ν K := measure_sdiff hKB hKc.measurableSet.nullMeasurableSet
    (ne_top_of_le_ne_top hBfin (measure_mono hKB))
  have h2 : ν B - r ≤ ν B - ν K := tsub_le_tsub_left hcon _
  rw [← h1] at h2
  have := h2.trans hdiff
  exact absurd (ENNReal.half_lt_self htpos htfin) (not_lt.2 this)

end Transfer

section Regular

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MeasurableSpace Z]
  [BorelSpace Z] {𝒥 : Type*}

/-- A regular finite measure `m` which is the limit `∫ g dμ_p → ∫ g dm` of integrals of every
continuous `g` along `l` gives zero mass to every open set which is eventually `μ_p`-null. -/
lemma regular_limit_open_null {l : Filter 𝒥} [l.NeBot] {μ : 𝒥 → Measure Z}
    [∀ p, IsFiniteMeasure (μ p)] (m : Measure Z) [IsFiniteMeasure m] [m.Regular]
    (hlim : ∀ g : Z → ℝ, Continuous g → Tendsto (fun p => ∫ x, g x ∂(μ p)) l (𝓝 (∫ x, g x ∂m)))
    {U : Set Z} (hU : IsOpen U) (h0 : ∀ᶠ p in l, μ p U = 0) : m U = 0 := by
  rw [hU.measure_eq_iSup_isCompact m]
  refine le_antisymm (iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_) bot_le
  obtain ⟨f, hfK, hfU, hfcs, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  have hlim' := hlim f f.continuous
  have hz : ∀ᶠ p in l, ∫ u, f u ∂(μ p) = 0 := by
    filter_upwards [h0] with p hp
    have hae : f =ᵐ[μ p] 0 := by
      have : ∀ᵐ x ∂μ p, x ∉ U := measure_eq_zero_iff_ae_notMem.1 hp
      filter_upwards [this] with x hx
      exact hfU (by simpa using hx)
    rw [integral_congr_ae hae]; simp
  have hlim0 : Tendsto (fun p => ∫ u, f u ∂(μ p)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun p hp => hp.symm)
  have hm0 : ∫ u, f u ∂m = 0 := tendsto_nhds_unique hlim' hlim0
  have hint : Integrable f m := f.continuous.integrable_of_hasCompactSupport hfcs
  have h1 : m K ≤ ENNReal.ofReal (∫ u, f u ∂m) :=
    hint.measure_le_integral (Eventually.of_forall fun x => (hf01 x).1)
      (fun x hx => by simp [hfK hx])
  rw [hm0] at h1
  simpa using h1

end Regular

section Existence

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

local instance : MeasurableSpace (OnePoint Y) := borel (OnePoint Y)
local instance : BorelSpace (OnePoint Y) := ⟨rfl⟩

/-- **Existence clause of `ds:farkas` for a general locally compact Hausdorff `Y`** (`C₀ > 0`):
no countability hypothesis.  The finitely atomic measures of `farkas_finite` are pushed to
`OnePoint Y` with the weights `r_k w(y_k)`; an ultrafilter limit there, regularised by
Riesz–Markov–Kakutani, is a finite regular measure `m` of mass `≤ C₀`; the ratios `f_i / w` extend
by `0` at `∞`, and `ν = (m ∘ coe) / w`. -/
theorem farkas_separation_general {I : Type} {w : Y → ℝ} (hw : Continuous w)
    (hwpos : ∀ y, 0 < w y) {C₀ : ℝ} (hC₀ : 0 < C₀) {X : ℕ → Set Y} (hXc : ∀ j, IsClosed (X j))
    (hXa : Antitone X) {f : I → Y → ℝ} (hF : ∀ i, Continuous fun y => f i y / w y)
    (hF0 : ∀ i, Tendsto (fun y => f i y / w y) (cocompact Y) (𝓝 0)) {a : I → ℝ}
    (H : ∀ (j : ℕ) (u : Finset I) (lam : I → ℝ) (b : ℝ), 0 ≤ b →
      (∀ y ∈ X j, 0 ≤ b + ∑ i ∈ u, lam i * (f i y / w y)) → 0 ≤ b * C₀ + ∑ i ∈ u, lam i * a i) :
    ∃ ν : Measure Y, IsFiniteMeasureOnCompacts ν ∧ ν.InnerRegular ∧ ν (⋂ j, X j)ᶜ = 0 ∧
      ∫⁻ y, ENNReal.ofReal (w y) ∂ν ≤ ENNReal.ofReal C₀ ∧
      ∀ i, Integrable (f i) ν ∧ ∫ y, f i y ∂ν = a i := by
  classical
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
  have hX0 : ∀ j, X j ⊆ X 0 := fun j => hXa (Nat.zero_le j)
  have hfin : ∀ p : Finset I × ℕ, ∃ (ι : Type) (_ : Fintype ι) (y : ι → Y) (r : ι → ℝ),
      Fintype.card ι ≤ p.1.card + 1 ∧ (∀ k, y k ∈ X p.2) ∧ (∀ k, 0 ≤ r k) ∧
      ∑ k, r k * w (y k) ≤ C₀ ∧ ∀ i ∈ p.1, ∑ k, r k * f i (y k) = a i := fun p =>
    farkas_finite (hXc p.2) hw hwpos hC₀ hf
      (fun i ε hε => by
        obtain ⟨K, hK, hKd⟩ := hdecay i ε hε
        exact ⟨K, hK, fun y hy hyK => hKd y (hX0 p.2 hy) hyK⟩) p.1
      (fun lam b hb hnn => H p.2 p.1 lam b hb hnn)
  choose ι hι y r _ hyX hr hbud hmom using hfin
  -- the weighted atomic measures on `OnePoint Y`
  let μ : Finset I × ℕ → Measure (OnePoint Y) := fun p => by
    let _ := hι p
    exact atomicMeasure (fun k => ((y p k : Y) : OnePoint Y)) (fun k => r p k * w (y p k))
  have hμfin : ∀ p, IsFiniteMeasure (μ p) := fun p => by
    have := hι p
    exact inferInstance
  have hc : ∀ p k, 0 ≤ r p k * w (y p k) := fun p k => mul_nonneg (hr p k) (hwpos _).le
  have hint : ∀ p (g : OnePoint Y → ℝ), ∫ z, g z ∂(μ p) =
      ∑ k, r p k * w (y p k) * g (y p k) := fun p g => by
    let _ := hι p
    exact integral_atomic _ (hc p) g
  have hmass : ∀ p, ∫ z, (1 : ℝ) ∂(μ p) ≤ C₀ := fun p => by
    rw [hint]
    simpa using hbud p
  have : ∀ p, IsFiniteMeasure (μ p) := hμfin
  have hbd : ∀ K : Set (OnePoint Y), IsCompact K → ∃ M : ℝ, ∀ p, (μ p K).toReal ≤ M := by
    intro K _
    refine ⟨C₀, fun p => ?_⟩
    calc (μ p K).toReal ≤ (μ p univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ K))
      _ = ∫ z, (1 : ℝ) ∂(μ p) := by simp [Measure.real]
      _ ≤ C₀ := hmass p
  have hdir : Nonempty (Finset I × ℕ) := ⟨(∅, 0)⟩
  let 𝒰 : Ultrafilter (Finset I × ℕ) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset I × ℕ)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨νZ, hνZ, hlimZ⟩ := exists_vagueLimitAlong μ hbd 𝒰
  have : IsFiniteMeasure νZ := inferInstance
  obtain ⟨m, hreg, hmfin, hmg⟩ := Measure.exists_regular_eq_of_compactSpace νZ
  have hlim : ∀ g : OnePoint Y → ℝ, Continuous g →
      Tendsto (fun p => ∫ z, g z ∂(μ p)) (𝒰 : Filter (Finset I × ℕ)) (𝓝 (∫ z, g z ∂m)) := by
    intro g hg
    have h1 := hlimZ g hg (HasCompactSupport.of_compactSpace g)
    have h2 : ∫ z, g z ∂νZ = ∫ z, g z ∂m := hmg (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
    rwa [h2] at h1
  -- mass of `m`
  have hmtot : m univ ≤ ENNReal.ofReal C₀ := by
    have h1 : ∫ z, (1 : ℝ) ∂m ≤ C₀ :=
      le_of_tendsto (hlim (fun _ => 1) continuous_const) (Eventually.of_forall hmass)
    have h2 : ∫ z, (1 : ℝ) ∂m = (m univ).toReal := by simp [Measure.real]
    rw [h2] at h1
    calc m univ = ENNReal.ofReal (m univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h1
  -- supports
  have hnull : ∀ j, m ((OnePoint.some : Y → OnePoint Y) '' (X j)ᶜ) = 0 := by
    intro j
    have hU : IsOpen ((OnePoint.some : Y → OnePoint Y) '' (X j)ᶜ) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (hXc j).isOpen_compl
    refine regular_limit_open_null (l := (𝒰 : Filter (Finset I × ℕ))) (μ := μ) m hlim hU ?_
    filter_upwards [h𝒰 (eventually_ge_atTop ((∅ : Finset I), j))] with p hp
    let _ := hι p
    refine atomic_null _ _ hU.measurableSet fun k hk => ?_
    obtain ⟨y', hy', hyy⟩ := hk
    have := OnePoint.coe_injective hyy
    subst this
    exact hy' (hXa hp.2 (hyX p k))
  -- moments
  let F : I → OnePoint Y → ℝ := fun i z => z.elim 0 (fun y => f i y / w y)
  have hFc : ∀ i, Continuous (F i) := fun i => by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, by simpa [F] using hF i⟩
    rw [Filter.coclosedCompact_eq_cocompact]
    simpa [F] using hF0 i
  have hFm : ∀ i, ∫ z, F i z ∂m = a i := fun i => by
    have h1 := hlim (F i) (hFc i)
    have h2 : Tendsto (fun p => ∫ z, F i z ∂(μ p)) (𝒰 : Filter (Finset I × ℕ)) (𝓝 (a i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h𝒰 (eventually_ge_atTop (({i} : Finset I), 0))] with p hp
      rw [hint]
      have := hmom p i (hp.1 (Finset.mem_singleton_self i))
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [F, OnePoint.elim_some]
      have := (hwpos (y p k)).ne'
      field_simp
    exact tendsto_nhds_unique h1 h2
  -- transfer
  have : m.InnerRegular := inferInstance
  refine ⟨transferMeasure w m, transferMeasure_isFiniteMeasureOnCompacts hw hwpos m,
    transferMeasure_innerRegular hw hwpos m, ?_, ?_, fun i => ?_⟩
  · rw [compl_iInter]
    exact measure_iUnion_null fun j => transferMeasure_null m (hnull j)
  · exact (transferMeasure_budget hw hwpos m).trans hmtot
  · have hFi : Integrable (F i) m := (hFc i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have := transferMeasure_integral hw hwpos m (f i) (F i) rfl (fun y => by simp [F]) hFi
    exact ⟨this.1, this.2.trans (hFm i)⟩

end Existence

section Headline

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **`ds:farkas`** (Lemma `F_sep`, positive extension with a moment bound) for an arbitrary
locally compact Hausdorff space `Y` (`dual_spectrum.tex`, label `ds:farkas`).

Data: closed `X_1 ⊇ X_2 ⊇ ⋯` (`X = ⋂ X_j`), `w > 0` continuous, `f_i / w ∈ C₀(Y)`
(`hF`, `hF0`), `C₀ ≥ 0`, any family `i : I` of constraints with moments `a_i`.

1. (existence and Carathéodory clause, no hypothesis on `Y` beyond local compactness) under the
   separation hypothesis (`ds:positive-moments`) for every `j`, finite combination and `b ≥ 0`:
   a positive Radon measure `ν` (finite on compacts and inner regular for every Borel set with
   respect to compact sets), carried by `X`, with `∫ w dν ≤ C₀`, `f_i ∈ L¹(ν)`
   and `∫ f_i dν = a_i`; and for every finite subfamily `u` a finitely atomic measure with at
   most `|u| + 1` atoms in `X`, budget `≤ C₀` and the moments of `u`;
2. (compactness and symmetry clause, the paper's "moreover" under the hypothesis that the one-point
   compactification of `Y` is metrizable; no separation hypothesis) any sequence of positive
   measures `ν_j` carried by `X_j` with the budget and all moments has a vaguely convergent
   subsequence whose limit is carried by `X`, has the budget and moments, and is invariant under
   every homeomorphism of `Y` preserving all `ν_j`.

"Positive Radon measure" is formalised as `IsFiniteMeasureOnCompacts` together with
`Measure.InnerRegular` (inner regularity by compact sets for all Borel sets) on the Borel
`σ`-algebra (outer regularity is not stated). The limit measures of clause 2 are as in
`ds_farkas` (locally finite). -/
theorem ds_farkas_general {I : Type} {w : Y → ℝ} (hw : Continuous w) (hwpos : ∀ y, 0 < w y)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {X : ℕ → Set Y} (hXc : ∀ j, IsClosed (X j)) (hXa : Antitone X)
    {f : I → Y → ℝ} (hF : ∀ i, Continuous fun y => f i y / w y)
    (hF0 : ∀ i, Tendsto (fun y => f i y / w y) (cocompact Y) (𝓝 0)) {a : I → ℝ} :
    ((∀ (j : ℕ) (u : Finset I) (lam : I → ℝ) (b : ℝ), 0 ≤ b →
        (∀ y ∈ X j, 0 ≤ b + ∑ i ∈ u, lam i * (f i y / w y)) → 0 ≤ b * C₀ + ∑ i ∈ u, lam i * a i) →
      (∃ ν : Measure Y, IsFiniteMeasureOnCompacts ν ∧ ν.InnerRegular ∧ ν (⋂ j, X j)ᶜ = 0 ∧
        ∫⁻ y, ENNReal.ofReal (w y) ∂ν ≤ ENNReal.ofReal C₀ ∧
        ∀ i, Integrable (f i) ν ∧ ∫ y, f i y ∂ν = a i) ∧
      ∀ u : Finset I, ∃ (ι : Type) (_ : Fintype ι) (y : ι → Y) (r : ι → ℝ),
        Fintype.card ι ≤ u.card + 1 ∧ (∀ k, y k ∈ ⋂ j, X j) ∧ (∀ k, 0 ≤ r k) ∧
        ∑ k, r k * w (y k) ≤ C₀ ∧ ∀ i ∈ u, ∑ k, r k * f i (y k) = a i) ∧
    (MetrizableSpace (OnePoint Y) →
      ∀ (ν : ℕ → Measure Y), (∀ j, IsFiniteMeasureOnCompacts (ν j)) →
        (∀ j, ν j (X j)ᶜ = 0) → (∀ j, ∫⁻ y, ENNReal.ofReal (w y) ∂(ν j) ≤ ENNReal.ofReal C₀) →
        (∀ j i, ∫ y, f i y ∂(ν j) = a i) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν' : Measure Y, IsFiniteMeasureOnCompacts ν' ∧
          IsVagueLimitAlong atTop (fun n => ν (φ n)) ν' ∧
          ν' (⋂ j, X j)ᶜ = 0 ∧ ∫⁻ y, ENNReal.ofReal (w y) ∂ν' ≤ ENNReal.ofReal C₀ ∧
          (∀ i, Integrable (f i) ν' ∧ ∫ y, f i y ∂ν' = a i) ∧
          ∀ σ : Y ≃ₜ Y, (∀ j, (ν j).map σ = ν j) → ν'.map σ = ν') := by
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
  refine ⟨fun H => ?_, fun hm => ?_⟩
  · have hex : ∃ ν : Measure Y, IsFiniteMeasureOnCompacts ν ∧ ν.InnerRegular ∧ ν (⋂ j, X j)ᶜ = 0 ∧
        ∫⁻ y, ENNReal.ofReal (w y) ∂ν ≤ ENNReal.ofReal C₀ ∧
        ∀ i, Integrable (f i) ν ∧ ∫ y, f i y ∂ν = a i := by
      by_cases h0 : C₀ = 0
      · subst h0
        refine ⟨0, inferInstance, inferInstance, by simp, by simp, fun i => ⟨integrable_zero_measure, ?_⟩⟩
        rw [integral_zero_measure]
        exact (moments_zero_of_budget_zero hw hwpos hf hdecay H i).symm
      · exact farkas_separation_general hw hwpos (lt_of_le_of_ne hC₀ (Ne.symm h0)) hXc hXa hF hF0 H
    obtain ⟨ν, h1, hr, h2, h3, h4⟩ := hex
    refine ⟨⟨ν, h1, hr, h2, h3, h4⟩, fun u => ?_⟩
    by_cases h0 : C₀ = 0
    · subst h0
      refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, by simp, by simp, by simp,
        fun i _ => ?_⟩
      simpa using (moments_zero_of_budget_zero hw hwpos hf hdecay H i).symm
    · refine farkas_finite_of_measure (isClosed_iInter hXc) hw hwpos
        (lt_of_le_of_ne hC₀ (Ne.symm h0)) hf (fun i ε hε => ?_) ν h2 h3 h4 u
      obtain ⟨K, hK, hKd⟩ := hdecay i ε hε
      exact ⟨K, hK, fun y hy hyK => hKd y (mem_iInter.1 hy 0) hyK⟩
  · have := hm
    exact (ds_farkas hw hwpos hC₀ hXc hXa hF hF0 (a := a)).2

end Headline

/-- info: 'FormalResearch.ModularBootstrap.Duality.farkas_separation_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.farkas_separation_general

/-- info: 'FormalResearch.ModularBootstrap.Duality.ds_farkas_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.ds_farkas_general

end FormalResearch.ModularBootstrap.Duality
