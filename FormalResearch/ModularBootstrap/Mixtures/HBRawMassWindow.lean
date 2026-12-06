module

public import FormalResearch.ModularBootstrap.Mixtures.HBClustersSrc

/-!
# Window masses of the spectral measure at a Hermite-Biehler node (helpers for `dsl:hb-shrinking-raw`)

Generic helpers used by `HBRawMassShrink`, for a `CommonSource`:
* `spectralMeasureSrc_toReal_eq_setIntegral`: the spectral mass `μ_S(S)` as a `t`-side integral of the spectral
  weight `1/(2π V J)` over `{t > 0 | u_c(t) ∈ S}` (the change of variables of `integral_spectralMeasure` for a
  measurable test set);
* continuous tents `tentIn`, `tentOut` around a node, sandwiching the indicator of `(z - r, z + r)`;
* `window_mass_tendsto_of_tests`: if the two tent integrals against `μ_n` tend to `ω`, the window mass
  `μ_n (z - r, z + r)` tends to `ω`.

Scope: pure measure-theory helpers, no hypothesis about the Hermite-Biehler data.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.Special FormalResearch.SignUncertainty

/-- The spectral mass of a measurable set, as a `t`-side integral of the spectral weight over the
positive times whose Airy image lies in the set. -/
theorem spectralMeasureSrc_toReal_eq_setIntegral (C : CommonSource) {c : ℝ} (hc : 0 < c)
    (ha : 12 * C.a₀ ≤ c) (ν : Measure ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (spectralMeasureSrc C.src c ν S).toReal =
      ∫ t in {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ uAiry c t ∈ S}, spectralWeightSrc C.src c t ∂ν := by
  have hmS : Measurable (S.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hS
  have h1 : ∫ u, S.indicator 1 u ∂(spectralMeasureSrc C.src c ν) = (spectralMeasureSrc C.src c ν S).toReal := by
    rw [integral_indicator_one hS, measureReal_def]
  have h2 : ∫ u, S.indicator 1 u ∂(spectralMeasureSrc C.src c ν) =
      ∫ t in Ioi (0 : ℝ), spectralWeightSrc C.src c t * S.indicator 1 (uAiry c t) ∂ν := by
    unfold spectralMeasureSrc
    rw [integral_map (continuous_uAiry c).aemeasurable hmS.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (measurable_spectralDensitySrc C.src c)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    unfold spectralDensitySrc
    rw [ENNReal.toReal_ofReal (spectralWeightSrc_pos hc ha ht).le, smul_eq_mul]
  have hSt : MeasurableSet {t : ℝ | uAiry c t ∈ S} := (continuous_uAiry c).measurable hS
  have h3 : ∫ t in Ioi (0 : ℝ), spectralWeightSrc C.src c t * S.indicator 1 (uAiry c t) ∂ν =
      ∫ t in {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ uAiry c t ∈ S}, spectralWeightSrc C.src c t ∂ν := by
    have hpt : ∀ t, spectralWeightSrc C.src c t * S.indicator 1 (uAiry c t) =
        {t : ℝ | uAiry c t ∈ S}.indicator (spectralWeightSrc C.src c) t := by
      intro t
      by_cases ht : uAiry c t ∈ S <;> simp [Set.indicator, ht]
    simp_rw [hpt]
    rw [setIntegral_indicator hSt]
    rfl
  rw [← h1, h2, h3]

/-- Positivity of the source Cardy weight at a charge `c` with `12 a₀ ≤ c`. -/
lemma CommonSource.cardyV_pos_of (C : CommonSource) {c t : ℝ} (hc : 12 * C.a₀ ≤ c) (ht : 0 < t) :
    0 < C.src.cardyV (c / 12) t :=
  (C.at_ (by linarith : C.a₀ ≤ c / 12)).pos_V ht

/-- Inner tent: `1` on `|u - z| ≤ r - δ`, `0` for `|u - z| ≥ r`. -/
noncomputable def tentIn (z r δ : ℝ) (u : ℝ) : ℝ := max 0 (min 1 ((r - |u - z|) / δ))

/-- Outer tent: `1` on `|u - z| ≤ r`, `0` for `|u - z| ≥ r + δ`. -/
noncomputable def tentOut (z r δ : ℝ) (u : ℝ) : ℝ := max 0 (min 1 ((r + δ - |u - z|) / δ))

lemma continuous_tentIn (z r δ : ℝ) : Continuous (tentIn z r δ) := by
  unfold tentIn; fun_prop

lemma continuous_tentOut (z r δ : ℝ) : Continuous (tentOut z r δ) := by
  unfold tentOut; fun_prop

lemma tentIn_nonneg (z r δ u : ℝ) : 0 ≤ tentIn z r δ u := le_max_left _ _

lemma tentOut_nonneg (z r δ u : ℝ) : 0 ≤ tentOut z r δ u := le_max_left _ _

lemma tentIn_le_one (z r δ u : ℝ) : tentIn z r δ u ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma tentOut_le_one (z r δ u : ℝ) : tentOut z r δ u ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma tentIn_center {z r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) : tentIn z r δ z = 1 := by
  unfold tentIn
  have h1 : (1 : ℝ) ≤ (r - |z - z|) / δ := by
    rw [sub_self, abs_zero, sub_zero, le_div_iff₀ hδ, one_mul]; exact hδr
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma tentIn_eq_zero_of_far {z r δ u : ℝ} (hδ : 0 < δ) (hu : r ≤ |u - z|) : tentIn z r δ u = 0 := by
  unfold tentIn
  have h : (r - |u - z|) / δ ≤ 0 := div_nonpos_iff.mpr (Or.inr ⟨by linarith, hδ.le⟩)
  rw [max_eq_left (le_trans (min_le_right _ _) h)]

lemma tentOut_center {z r δ : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) : tentOut z r δ z = 1 := by
  unfold tentOut
  have h1 : (1 : ℝ) ≤ (r + δ - |z - z|) / δ := by
    rw [sub_self, abs_zero, sub_zero, le_div_iff₀ hδ, one_mul]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma tentOut_eq_one_of_abs_le {z r δ u : ℝ} (hδ : 0 < δ) (hu : |u - z| ≤ r) : tentOut z r δ u = 1 := by
  unfold tentOut
  have h1 : (1 : ℝ) ≤ (r + δ - |u - z|) / δ := by
    rw [le_div_iff₀ hδ, one_mul]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma tentOut_eq_zero_of_far {z r δ u : ℝ} (hδ : 0 < δ) (hu : r + δ ≤ |u - z|) :
    tentOut z r δ u = 0 := by
  unfold tentOut
  have h : (r + δ - |u - z|) / δ ≤ 0 := div_nonpos_iff.mpr (Or.inr ⟨by linarith, hδ.le⟩)
  rw [max_eq_left (le_trans (min_le_right _ _) h)]

lemma tentIn_hasCompactSupport {z r δ R : ℝ} (hδ : 0 < δ) (hrR : r ≤ R) :
    HasCompactSupport (tentIn z r δ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := z - R) (b := z + R)) fun u hu => ?_
  apply tentIn_eq_zero_of_far hδ
  by_contra h
  push Not at h
  apply hu
  have := abs_le.mp h.le
  constructor <;> linarith [this.1, this.2]

lemma tentOut_hasCompactSupport {z r δ R : ℝ} (hδ : 0 < δ) (hR : r + δ ≤ R) :
    HasCompactSupport (tentOut z r δ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := z - R) (b := z + R)) fun u hu => ?_
  apply tentOut_eq_zero_of_far hδ
  by_contra h
  push Not at h
  apply hu
  have := abs_le.mp h.le
  constructor <;> linarith [this.1, this.2]

/-- Window sandwich: the inner tent lies below the indicator of `(z - r, z + r)`. -/
lemma tentIn_le_indicator {z r δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    tentIn z r δ u ≤ (Ioo (z - r) (z + r)).indicator 1 u := by
  by_cases hu : u ∈ Ioo (z - r) (z + r)
  · rw [indicator_of_mem hu]; exact tentIn_le_one _ _ _ _
  · rw [indicator_of_notMem hu]
    apply le_of_eq
    apply tentIn_eq_zero_of_far hδ
    by_contra h
    push Not at h
    have := abs_lt.mp h
    exact hu ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Window sandwich: the indicator of `(z - r, z + r)` lies below the outer tent. -/
lemma indicator_le_tentOut {z r δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (Ioo (z - r) (z + r)).indicator 1 u ≤ tentOut z r δ u := by
  by_cases hu : u ∈ Ioo (z - r) (z + r)
  · rw [indicator_of_mem hu]
    have hab : |u - z| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    rw [tentOut_eq_one_of_abs_le hδ hab]
    simp
  · rw [indicator_of_notMem hu]; exact tentOut_nonneg _ _ _ _

/-- **Window mass from two tests.** If `∫ tentIn dμ_n → ω` and `∫ tentOut dμ_n → ω`, then the window mass
`μ_n((z - r, z + r))` tends to `ω`. The measures are locally finite eventually (no global finiteness). -/
theorem window_mass_tendsto_of_tests {μ : ℕ → Measure ℝ} {z r δ ω : ℝ} (hδ : 0 < δ)
    (hloc : ∀ᶠ n in atTop, IsLocallyFiniteMeasure (μ n))
    (hg : Tendsto (fun n => ∫ u, tentIn z r δ u ∂(μ n)) atTop (𝓝 ω))
    (hh : Tendsto (fun n => ∫ u, tentOut z r δ u ∂(μ n)) atTop (𝓝 ω)) :
    Tendsto (fun n => (μ n (Ioo (z - r) (z + r))).toReal) atTop (𝓝 ω) := by
  have hW : MeasurableSet (Ioo (z - r) (z + r)) := measurableSet_Ioo
  have hR_in : r ≤ r + δ := le_add_of_nonneg_right hδ.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [hloc] with n hn
    have := hn
    have hfin : μ n (Ioo (z - r) (z + r)) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_Icc (a := z - r) (b := z + r)).measure_lt_top.ne
        (measure_mono Ioo_subset_Icc_self)
    have hint_ind : Integrable ((Ioo (z - r) (z + r)).indicator (1 : ℝ → ℝ)) (μ n) :=
      (integrable_indicator_iff hW).2 (integrableOn_const hfin)
    have hint_in : Integrable (tentIn z r δ) (μ n) :=
      (continuous_tentIn z r δ).integrable_of_hasCompactSupport
        (tentIn_hasCompactSupport hδ (R := r + δ) hR_in)
    have hle := integral_mono hint_in hint_ind (fun u => tentIn_le_indicator hδ u)
    rw [integral_indicator_one hW, measureReal_def] at hle
    exact hle
  · filter_upwards [hloc] with n hn
    have := hn
    have hfin : μ n (Ioo (z - r) (z + r)) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_Icc (a := z - r) (b := z + r)).measure_lt_top.ne
        (measure_mono Ioo_subset_Icc_self)
    have hint_ind : Integrable ((Ioo (z - r) (z + r)).indicator (1 : ℝ → ℝ)) (μ n) :=
      (integrable_indicator_iff hW).2 (integrableOn_const hfin)
    have hint_out : Integrable (tentOut z r δ) (μ n) :=
      (continuous_tentOut z r δ).integrable_of_hasCompactSupport
        (tentOut_hasCompactSupport hδ (R := r + δ) le_rfl)
    have hle := integral_mono hint_ind hint_out (fun u => indicator_le_tentOut hδ u)
    rw [integral_indicator_one hW, measureReal_def] at hle
    exact hle

end FormalResearch.ModularBootstrap.Mixtures
