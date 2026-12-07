module

public import FormalResearch.ModularBootstrap.TwoLevel.ClarkClustering
public import FormalResearch.ModularBootstrap.Mixtures.SourceTwoLevel
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkUniform
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBSeqThreshold
public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkExclusion

/-!
# Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`) in full for every `CommonSource`

`CFT/modular_bootstrap/paper/virasoro_two_level.tex`, Corollary 2.2 (`gt:2.4`, aliases `gt:2.5`, `gt:2.6`),
for an arbitrary `CommonSource C` (covering fixed-weight problems via `CommonSource.ofProblem`, dominated
sources via `CommonSource.ofCriterion`, and rebased positive finite mixtures via `MixtureData.commonSource`):

* `src_strict_pos_of_isFeasibleOn`: Lemma M (`ds:M`) majorant perturbation `g := g₀ + ε h` upgrading
  `IsFeasibleOn` (`g_vac > 0`, `g ≥ 0` on `X`) to strict positivity `g > 0` on `X ⊆ [T₀, ∞)` (`virasoro_two_level.tex` line 72).
* `src_two_level_threshold_seq`: sequence-indexed sharp two-level threshold
  `(constrainedThresholdS C.src (c j) {t₁ j} - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`.
* `src_two_level_tau_upper_of_supp`: unconditional sequence-indexed upper bound
  `τ_j ≤ ξ̄ c_j + (A₂*(A₁) + ε) c_j^{1/3}` for any sequence of crossing measures on `{t₁ j} ∪ [τ_j, ∞)`
  (no lower-bound hypothesis on `τ_j`).
* `gt_2_4_moving_lower_src`: `gt:2.4`(a) moving-site lower bound (`se:3.2`) for both weakly feasible tests
  and `constrainedThresholdS C.src c {t₁}`.
* `gt_2_4_a_src`: full `gt:2.4`(a) (attainment and sharp leading-order asymptotic of `T₂(c; t₁ c)`, existence
  below `A₂*(A₁)` with positive mass at `t₁ c`, and strictly positive exclusion test `g(t₁ c) > 0` and `g > 0`
  on `[ξ̄ c + A₂ c^{1/3}, ∞)` above `A₂*(A₁)`).
* `gt_2_4_b_src`: full `gt:2.4`(b) under the exact TeX hypotheses (no redundant `c_pos`, `shift_le`, `t₁_pos`,
  or `lowest`): vague limit `μ_j → clarkMeasure α`, atom weight at `t₁ j` tending to `1/K(u₁, u₁)`, terminal
  levels `(τ_j - ξ̄ c_j)/c_j^{1/3} → A₂*(A₁)`, and higher-level clustering at `-c_* z_k` in units of `c_j^{1/3}`
  with weights `1/K_k` (in both `t`- and `u`-windows, plus off-node vanishing).
* `gt_2_4_b_nearOptimal_src`, `gt_2_4_b_extremal_src`: near-optimal (`τ_j ≥ T₂(c_j; t₁ j) - o(c_j^{1/3})`) and
  extremal (`τ_j = T₂(c_j; t₁ j)`) versions of `gt:2.4`(b), deriving the lower half
  `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}` from `src_two_level_threshold_seq` rather than assuming it.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.TwoLevel

/-! ### Spectral measure evaluation on physical `t`-intervals -/

lemma spectralMeasureSrc_apply (src : ShiftSource) (c : ℝ) (ν : Measure ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    spectralMeasureSrc src c ν B = ∫⁻ t in uAiry c ⁻¹' B ∩ Ioi 0, spectralDensitySrc src c t ∂ν := by
  unfold spectralMeasureSrc
  rw [Measure.map_apply (continuous_uAiry c).measurable hB,
    withDensity_apply _ ((continuous_uAiry c).measurable hB),
    Measure.restrict_restrict ((continuous_uAiry c).measurable hB)]

lemma spectralMeasureSrc_Icc_uAiry (src : ShiftSource) {c a b : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a ≤ b) (ν : Measure ℝ) :
    spectralMeasureSrc src c ν (Icc (uAiry c b) (uAiry c a)) =
      ∫⁻ t in Icc a b, spectralDensitySrc src c t ∂ν := by
  rw [spectralMeasureSrc_apply src c ν measurableSet_Icc, uAiry_preimage_Icc_inter_Ioi hc ha hab]

/-! ### Lemma M (`ds:M`) strict-positivity perturbation (`virasoro_two_level.tex`, line 72) -/

/-- **Strict positivity on `X` from `IsFeasibleOn` (`ds:M` perturbation, `virasoro_two_level.tex` line 72)**:
if `g₀ ∈ \overline{\mathcal A}` has `g₀_vac > 0` and `g₀ ≥ 0` on `X ⊆ [T₀, ∞)` (`T₀ > 0`), then
`g := g₀ + ε h` (with `h` the majorant of `ds:M` and `0 < ε < g₀_vac / C₀`) lies in the test class,
satisfies `g_vac > 0`, and is strictly positive at every point of `X`. -/
theorem src_strict_pos_of_isFeasibleOn (C : CommonSource) {c T₀ : ℝ} (hc : 12 * C.a₀ ≤ c)
    (hT₀ : 0 < T₀) {X : Set ℝ} (hX : X ⊆ Ici T₀) {g₀ : ℝ → ℝ}
    (hg₀ : C.src.IsFeasibleOn (c / 12) X g₀) :
    ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ 0 < C.src.gVac (c / 12) g ∧ ∀ t ∈ X, 0 < g t := by
  obtain ⟨β₀, S, hTest, hVac, hC₀pos, hMajGe, -, -, -⟩ := commonSource_lemma_M C hc hT₀
  set ε : ℝ := C.src.gVac (c / 12) g₀ / (2 * dualC0S C.src (c / 12) β₀) with hε_def
  have hεpos : 0 < ε := div_pos hg₀.2.1 (by linarith only [hC₀pos])
  set g : ℝ → ℝ := fun t => g₀ t + ε * hMaj C.src.w (c / 12) β₀ t
  refine ⟨g, testClass_add_src hg₀.1 (testClass_smul_src ε hTest), ?_, fun t ht => ?_⟩
  · rw [gVac_add_src hg₀.1 (testClass_smul_src ε hTest), gVac_smul_src, hVac]
    have hmul : ε * -dualC0S C.src (c / 12) β₀ = -(C.src.gVac (c / 12) g₀ / 2) := by
      rw [hε_def]; field_simp [hC₀pos.ne']
    linarith only [hmul, hg₀.2.1]
  · have htT₀ : T₀ ≤ t := hX ht
    have hwpos : 0 < wStar (c / 12) β₀ t := wStar_pos S.ha_pos.le S.hβ₀ (hT₀.le.trans htT₀)
    have hhpos : 0 < hMaj C.src.w (c / 12) β₀ t := lt_of_lt_of_le hwpos (hMajGe t htT₀)
    have hg₀t : 0 ≤ g₀ t := hg₀.2.2 t ht
    nlinarith only [hg₀t, hεpos, hhpos]

/-! ### Sequence-indexed threshold and unconditional upper bound -/

/-- **Sequence-indexed sharp two-level threshold (`gt:2.4`(a)/(b), `CommonSource`)**: along any
`c_j → ∞` and `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`, the maximal terminal threshold
`T₂(c_j; t₁ j) = constrainedThresholdS C.src (c j) {t₁ j}` satisfies
`(T₂(c_j; t₁ j) - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`. -/
theorem src_two_level_threshold_seq (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    Tendsto (fun j => (constrainedThresholdS C.src (c j) {t₁ j} - xiBar * c j) /
        (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) := by
  have hs : HBSiteAsymp (clarkDatumA hA₁) c (fun j _ => t₁ j) := by
    intro z hz hzt ε hε
    have hz1 : z = clarkNode (clarkAngle (-A₁ / cStar)) 1 := by
      rw [clarkDatumA_S, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [clarkDatumA_tm] at hzt
      rcases hz with rfl | rfl
      · rfl
      · exact absurd rfl hzt
    have e : -cStar * z = A₁ := by
      rw [hz1, clarkDatumA_z1 hA₁]
      field_simp [cStar_pos.ne']
    rw [e]
    exact ht₁ ε hε
  have hset : ∀ j, hbSiteSet (clarkDatumA hA₁) (fun _ => t₁ j) = {t₁ j} := fun j => by
    rw [clarkDatumA_hbSiteSet hA₁]
  refine tendsto_scaled_level_of_bounds hc (fun ε hε => ?_) (fun ε hε => ?_)
  · filter_upwards [src_hb_threshold_seq C (clarkDatumA hA₁) hc hs hε] with j hj
    rw [clarkDatumA_neg_cStar_tm hA₁, hset j] at hj
    exact hj.1
  · filter_upwards [src_hb_threshold_seq C (clarkDatumA hA₁) hc hs hε] with j hj
    rw [clarkDatumA_neg_cStar_tm hA₁, hset j] at hj
    exact hj.2

/-- **Unconditional sequence-indexed terminal-level upper bound (`gt:2.4`(b), `CommonSource`)**:
for any sequence of crossing measures `ν_j` on `{t₁ j} ∪ [τ_j, ∞)` with `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`
(with *no* lower-bound hypothesis on `τ_j`), eventually `τ_j ≤ ξ̄ c_j + (A₂*(A₁) + ε) c_j^{1/3}` for every `ε > 0`. -/
theorem src_two_level_tau_upper_of_supp (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure C.src (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, τ j ≤ levelTime (A2star A₁ + ε) (c j) := by
  have hthr := src_two_level_threshold_seq C hA₁ hc ht₁
  have ht₁pos : ∀ᶠ j in atTop, 0 < t₁ j := by
    filter_upwards [ht₁ 1 one_pos, hc.eventually (eventually_le_levelTime (A₁ - 1) 1)] with j h1 h2
    have e : levelTime A₁ (c j) - levelTime (A₁ - 1) (c j) = (c j) ^ ((1 : ℝ) / 3) := by
      rw [levelTime_sub]; ring
    have h1' := (abs_le.1 h1).1
    linarith only [h1', h2, e]
  have hB_up : ∀ᶠ j in atTop,
      constrainedThresholdS C.src (c j) {t₁ j} ≤ levelTime (A2star A₁ + ε) (c j) := by
    filter_upwards [hthr.eventually (gt_mem_nhds (show A2star A₁ < A2star A₁ + ε by linarith only [hε])),
      hc.eventually_gt_atTop 0] with j hj hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have h1 : constrainedThresholdS C.src (c j) {t₁ j} - xiBar * c j <
        (A2star A₁ + ε) * (c j) ^ ((1 : ℝ) / 3) := (div_lt_iff₀ hp).1 hj
    unfold levelTime
    linarith only [h1]
  filter_upwards [hsupp, ht₁pos, hB_up, hc.eventually_ge_atTop (12 * C.a₀),
    hc.eventually (eventually_le_levelTime (A2star A₁ + ε) 0)] with j hsup ht1 hB hc12 hL0
  rcases le_or_gt (τ j) 0 with hτ0 | hτpos
  · exact hτ0.trans hL0
  · have hdu := (pmix_duality_common C hc12).some.duality_E_b isCompact_singleton
      (singleton_subset_iff.2 ht1)
    exact (hdu.2.2.1.2 ⟨hτpos, meas j, hsup⟩).trans hB

/-! ### Complete Clause (a) for `CommonSource` (`gt:2.4`(a)) -/

/-- **`gt:2.4`(a), moving-site lower bound (`se:3.2`) for `CommonSource`**: for every compact
`J ⊂ (-∞, A_opt)` there exist `c₂, D_J` such that for all `c ≥ c₂` and `t₁` with
`A₁ := (t₁ - ξ̄ c)/c^{1/3} ∈ J`, every weakly feasible test `g` at `(c/12, T₂)` with `g(t₁) ≥ 0`
obeys `T₂ ≥ ξ̄ c + A₂*(A₁) c^{1/3} - D_J`, and in particular
`constrainedThresholdS C.src c {t₁} ≥ ξ̄ c + A₂*(A₁) c^{1/3} - D_J`. -/
theorem gt_2_4_moving_lower_src (C : CommonSource) {J : Set ℝ} (hJ : IsCompact J)
    (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D_J : ℝ, ∀ c : ℝ, c₂ ≤ c → ∀ t₁ : ℝ,
      (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) ∈ J →
      (∀ (T₂ : ℝ) (g : ℝ → ℝ), 0 ≤ g t₁ → C.src.IsWeaklyFeasible (c / 12) T₂ g →
        xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤ T₂) ∧
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤
        constrainedThresholdS C.src c {t₁} := by
  obtain ⟨c₂, D_J, hgen⟩ := genlower_two_src C (le_refl 0) hJ hJsub
  obtain ⟨K, hK0, hK⟩ := compact_abs_le hJ
  obtain ⟨c₃, hc₃⟩ := eventually_atTop.1 (eventually_le_levelTime (-K) 1)
  refine ⟨max (max c₂ (max c₃ 1)) (12 * C.a₀), D_J, fun c hc t₁ hJt => ?_⟩
  have hc₂ : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₃' : c₃ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hc12 : 12 * C.a₀ ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hweak : ∀ (T₂ : ℝ) (g : ℝ → ℝ), 0 ≤ g t₁ → C.src.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤ T₂ := by
    intro T₂ g hg hwf
    refine hgen _ hJt c hc₂ T₂ g t₁ ?_ hg hwf
    have e : (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) * c ^ ((1 : ℝ) / 3) = t₁ - xiBar * c :=
      div_mul_cancel₀ _ hp.ne'
    rw [abs_nonpos_iff]
    linarith only [e]
  refine ⟨hweak, ?_⟩
  have ht₁pos : 0 < t₁ := by
    have h1 := hc₃ c hc₃'
    have hA : -K ≤ (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) := (abs_le.1 (hK _ hJt)).1
    have h2 : -K * c ^ ((1 : ℝ) / 3) ≤ t₁ - xiBar * c := (le_div_iff₀ hp).1 hA
    unfold levelTime at h1
    linarith only [h1, h2]
  have hdu := (pmix_duality_common C hc12).some.duality_E_b isCompact_singleton
    (singleton_subset_iff.2 ht₁pos)
  unfold constrainedThresholdS
  refine le_csInf hdu.1.2 fun τ hτ => ?_
  obtain ⟨-, g, hg⟩ := hτ
  exact hweak τ g (hg.2.2 t₁ (Or.inl rfl)) (isWeaklyFeasible_of_isFeasibleOn C.src hg)

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`), part (a) in full for `CommonSource`**:
for `A₁ < A_opt` and `t₁ c = ξ̄ c + A₁ c^{1/3} + o(c^{1/3})`:
1. `T₂(c; t₁ c) = constrainedThresholdS C.src c {t₁ c}` is attained for large `c` and obeys
   `(T₂(c; t₁ c) - ξ̄ c) / c^{1/3} → A₂*(A₁)`;
2. for every fixed `A₂ < A₂*(A₁)` and large `c`, there is a crossing measure supported in
   `{t₁ c} ∪ [ξ̄ c + A₂ c^{1/3}, ∞)` with strictly positive mass at `t₁ c`;
3. for every fixed `A₂ > A₂*(A₁)` and large `c`, there is a strictly positive exclusion test
   `g ∈ \overline{\mathcal A}` with `g_vac > 0`, `g(t₁ c) > 0`, and `g > 0` on `[ξ̄ c + A₂ c^{1/3}, ∞)`
   (excluding every crossing measure on `{t₁ c} ∪ [ξ̄ c + A₂ c^{1/3}, ∞)`). -/
theorem gt_2_4_a_src (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - levelTime A₁ c| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    (∀ᶠ c : ℝ in atTop, 0 < constrainedThresholdS C.src c {t₁ c} ∧
      ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν ({t₁ c} ∪ Ici (constrainedThresholdS C.src c {t₁ c}))ᶜ = 0) ∧
    Tendsto (fun c => (constrainedThresholdS C.src c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) ∧
    (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
      ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0 ∧ 0 < meas.ν {t₁ c}) ∧
    (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
      (∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ 0 < C.src.gVac (c / 12) g ∧
        0 < g (t₁ c) ∧ ∀ t, levelTime A₂ c ≤ t → 0 < g t) ∧
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        ¬ meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0) := by
  set F := clarkSiteFamily hA₁ t₁ ht₁ with hF_def
  have hset : ∀ c, hbSiteSet (clarkDatumA hA₁) (F.s c) = {t₁ c} := fun c => by
    rw [clarkDatumA_hbSiteSet hA₁]; rfl
  have hB_eq : ∀ c, F.B C c = constrainedThresholdS C.src c {t₁ c} := fun c => by
    unfold HBSiteFamily.B; rw [hset c]
  have hthr_lim : Tendsto (fun c => (constrainedThresholdS C.src c {t₁ c} - xiBar * c) /
      c ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [src_hb_threshold C (clarkDatumA hA₁) F (half_pos hε),
      eventually_gt_atTop (0 : ℝ)] with c hc hc0
    rw [clarkDatumA_neg_cStar_tm hA₁, hB_eq c] at hc
    have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    unfold levelTime at hc
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h1 : (A2star A₁ - ε / 2) * c ^ ((1 : ℝ) / 3) ≤
          constrainedThresholdS C.src c {t₁ c} - xiBar * c := by linarith only [hc.1]
      have h1' : A2star A₁ - ε / 2 ≤
          (constrainedThresholdS C.src c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3) :=
        (le_div_iff₀ hp).2 h1
      linarith only [h1', hε]
    · have h2 : constrainedThresholdS C.src c {t₁ c} - xiBar * c ≤
          (A2star A₁ + ε / 2) * c ^ ((1 : ℝ) / 3) := by linarith only [hc.2]
      have h2' : (constrainedThresholdS C.src c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3) ≤
          A2star A₁ + ε / 2 := (div_le_iff₀ hp).2 h2
      linarith only [h2', hε]
  refine ⟨?_, hthr_lim, ?_, ?_⟩
  · filter_upwards [src_hb_attained C (clarkDatumA hA₁) F] with c hc
    rw [hB_eq c, hset c] at hc
    exact ⟨hc.1, hc.2.1⟩
  · intro A₂ hA₂
    filter_upwards [two_level_atom_src C hA₁ hA₂ F] with c hc
    rw [hset c] at hc
    exact hc
  · intro A₂ hA₂
    have hε : 0 < (A₂ - A2star A₁) / 2 := by linarith only [hA₂]
    have hA1ltA2 : A₁ < A₂ := lt_trans (lt_trans hA₁ (A2star_mem_Ioo hA₁).1) hA₂
    have hδ : 0 < (A₂ - A₁) / 2 := by linarith only [hA1ltA2]
    filter_upwards [src_hb_attained C (clarkDatumA hA₁) F,
      src_hb_threshold C (clarkDatumA hA₁) F hε,
      ht₁ ((A₂ - A₁) / 2) hδ,
      eventually_le_levelTime (A₁ - (A₂ - A₁) / 2) 1,
      eventually_ge_atTop (12 * C.a₀),
      eventually_gt_atTop (0 : ℝ)] with c hatt hthr ht1 hpos1 hc12 hc0
    rw [hB_eq c, hset c] at hatt
    rw [clarkDatumA_neg_cStar_tm hA₁, hB_eq c] at hthr
    have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have hBlt : constrainedThresholdS C.src c {t₁ c} < levelTime A₂ c :=
      lt_of_le_of_lt hthr.2 (levelTime_lt hc0 (by linarith only [hA₂]))
    obtain ⟨hnone, g₀, hg₀⟩ := hatt.2.2.1 (levelTime A₂ c) hBlt
    have ht1_pos : 0 < t₁ c := by
      have h1 := (abs_le.1 ht1).1
      have e : levelTime A₁ c - levelTime (A₁ - (A₂ - A₁) / 2) c =
          ((A₂ - A₁) / 2) * c ^ ((1 : ℝ) / 3) := by rw [levelTime_sub]; ring
      linarith only [h1, hpos1, e]
    have ht1_le : t₁ c ≤ levelTime A₂ c := by
      have h2 := (abs_le.1 ht1).2
      have e : levelTime A₂ c - levelTime A₁ c = (A₂ - A₁) * c ^ ((1 : ℝ) / 3) := by
        rw [levelTime_sub]
      nlinarith only [h2, e, hp, hδ]
    have hXsub : ({t₁ c} ∪ Ici (levelTime A₂ c) : Set ℝ) ⊆ Ici (t₁ c / 2) := by
      rintro t (rfl | ht)
      · exact show t₁ c / 2 ≤ t₁ c by linarith only [ht1_pos]
      · exact show t₁ c / 2 ≤ t by linarith only [ht1_pos, ht1_le, mem_Ici.1 ht]
    obtain ⟨g, hTc, hVac, hpos⟩ := src_strict_pos_of_isFeasibleOn C hc12 (half_pos ht1_pos) hXsub hg₀
    exact ⟨⟨g, hTc, hVac, hpos (t₁ c) (Or.inl rfl), fun t ht => hpos t (Or.inr ht)⟩, hnone⟩

/-! ### Complete Clause (b) for `CommonSource` (`gt:2.4`(b)) -/

/-- Helper: on the tail `j ↦ j + N`, raw sequences with `t₁_asymp`, `τ_lower` and `supp` form a
`SrcTwoLevelSequence C A₁`. -/
private lemma exists_tail_srcTwoLevelSequence (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure C.src (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j) :
    ∃ N : ℕ, ∃ S : SrcTwoLevelSequence C A₁,
      (∀ j, S.c j = c (j + N)) ∧ (∀ j, S.t₁ j = t₁ (j + N)) ∧ (∀ j, S.τ j = τ (j + N)) ∧
      (∀ j, (S.meas j).ν = (meas (j + N)).ν) := by
  have hgap : 0 < A2star A₁ - A₁ := by linarith only [hA₁, (A2star_mem_Ioo hA₁).1]
  set δ : ℝ := (A2star A₁ - A₁) / 3 with hδ_def
  have hδ : 0 < δ := by linarith only [hgap, hδ_def]
  have ht₁pos : ∀ᶠ j in atTop, 0 < t₁ j := by
    filter_upwards [ht₁ 1 one_pos, hc.eventually (eventually_le_levelTime (A₁ - 1) 1)] with j h1 h2
    have e : levelTime A₁ (c j) - levelTime (A₁ - 1) (c j) = (c j) ^ ((1 : ℝ) / 3) := by
      rw [levelTime_sub]; ring
    linarith only [(abs_le.1 h1).1, h2, e]
  have ht₁lt : ∀ᶠ j in atTop, t₁ j < τ j := by
    filter_upwards [ht₁ δ hδ, hτ_lower δ hδ, hc.eventually_gt_atTop 0] with j h1 h2 hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have e := levelTime_sub (A2star A₁ - δ) A₁ (c j)
    have h1' := (abs_le.1 h1).2
    nlinarith only [h1', h2, e, hp, hδ_def, hgap]
  have hev := hc.eventually_gt_atTop 0 |>.and (hc.eventually_ge_atTop (12 * C.a₀) |>.and
    (ht₁pos.and (ht₁lt.and hsupp)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨N, {
    c := fun j => c (j + N)
    meas := fun j => meas (j + N)
    t₁ := fun j => t₁ (j + N)
    τ := fun j => τ (j + N)
    tendsto_c := hc.comp hsh
    c_pos := fun j => (hN (j + N) (by omega)).1
    shift_le := fun j => (hN (j + N) (by omega)).2.1
    t₁_pos := fun j => (hN (j + N) (by omega)).2.2.1
    lowest := fun j => by
      have hlt := (hN (j + N) (by omega)).2.2.2.1
      have hsup := (hN (j + N) (by omega)).2.2.2.2
      refine measure_mono_null (fun t (ht : t < t₁ (j + N)) => ?_) hsup
      rintro (h1 | h1)
      · exact absurd h1 (ne_of_lt ht)
      · exact absurd (lt_trans ht hlt) (not_lt.2 (mem_Ici.1 h1))
    supp := fun j => (hN (j + N) (by omega)).2.2.2.2
    t₁_asymp := fun ε hε => hsh.eventually (ht₁ ε hε)
    τ_lower := fun ε hε => hsh.eventually (hτ_lower ε hε)
  }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`), part (b) in full for `CommonSource`**:
under the exact TeX hypotheses (`c_j → ∞`, `ν_j` on `{t₁ j} ∪ [τ_j, ∞)`, `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`,
`τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}`), with `α = α(-A₁/c_*)`:
1. `μ_{ν_j} → clarkMeasure α` vaguely;
2. the normalised weight of the atom at `t₁ j` tends to `1/K(u₁, u₁) = (clarkKernel α 1)⁻¹`;
3. `(τ_j - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`;
4. higher-level clustering at `-c_* z_k` in units of `c_j^{1/3}` with weights `1/K_k` (for every `k ≥ 1`,
   in particular every higher level `k ≥ 2`), in both physical `t`-windows and `u`-windows, together with
   off-node vanishing on every compact set. -/
theorem gt_2_4_b_src (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure C.src (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasureSrc C.src (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensitySrc C.src (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) := by
  intro α
  obtain ⟨N, S, hSc, hSt₁, hSτ, hSν⟩ := exists_tail_srcTwoLevelSequence C hA₁ hc meas hsupp ht₁ hτ_lower
  have hvlS : IsVagueLimit atTop S.μ (clarkMeasure α) := src_theorem_two_six C hA₁ S
  have hμeq : ∀ j, S.μ j = spectralMeasureSrc C.src (c (j + N)) (meas (j + N)).ν := fun j => by
    change spectralMeasureSrc C.src (S.c j) (S.meas j).ν = _
    rw [hSν j, hSc j]
  have hvl : IsVagueLimit atTop (fun j => spectralMeasureSrc C.src (c j) (meas j).ν) (clarkMeasure α) := by
    intro g hg hcs
    rw [← tendsto_add_atTop_iff_nat N]
    exact (hvlS g hg hcs).congr fun j => by rw [hμeq j]
  have hatom : Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact (src_tendsto_atom_weight C hA₁ S).congr fun j => by rw [hμeq j, hSc j, hSt₁ j]
  have hτ_up : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, τ j ≤ levelTime (A2star A₁ + ε) (c j) := fun ε hε => by
    have h := vague_clark_tau_upper hA₁ S.tendsto_c hvlS
      (Eventually.of_forall fun j => S.spectral_gap_null j)
      (by rw [(clarkAngle_spec (mem_gap_one_of_lt_Aopt hA₁)).2]; exact S.tendsto_uAiry_t₁) hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    exact eventually_atTop.2 ⟨M + N, fun j hj => by
      have h' := hM (j - N) (by omega)
      rw [hSc, hSτ, Nat.sub_add_cancel (by omega)] at h'
      exact h'⟩
  have hτ_lim : Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) :=
    tendsto_scaled_level_of_bounds hc hτ_lower hτ_up
  refine ⟨hvl, hatom, hτ_lim, ?_, ?_, ?_, ?_⟩
  · intro k hk ρ hρ hsep
    have h := vague_clark_t_cluster_mass S.tendsto_c hvlS hk hρ hsep
    rw [← tendsto_add_atTop_iff_nat N]
    refine h.congr' ?_
    filter_upwards [S.tendsto_c.eventually (eventually_le_levelTime (-cStar * clarkNode α k - ρ) 1),
      S.tendsto_c.eventually_gt_atTop 0] with j hpos hc0
    have hle : levelTime (-cStar * clarkNode α k - ρ) (S.c j) ≤
        levelTime (-cStar * clarkNode α k + ρ) (S.c j) :=
      levelTime_mono hc0.le (by linarith only [hρ])
    rw [hμeq j, hSc j]
    have hc0' : 0 < c (j + N) := by rwa [← hSc j]
    have hpos' : 0 < levelTime (-cStar * clarkNode α k - ρ) (c (j + N)) := by
      rw [← hSc j]; linarith only [hpos]
    have hle' : levelTime (-cStar * clarkNode α k - ρ) (c (j + N)) ≤
        levelTime (-cStar * clarkNode α k + ρ) (c (j + N)) := by rwa [← hSc j]
    rw [spectralMeasureSrc_Icc_uAiry C.src hc0' hpos' hle']
  · intro k hk r hr hsep
    have h := vague_clark_node_mass hvlS hk hr hsep
    rw [← tendsto_add_atTop_iff_nat N]
    exact h.congr fun j => by rw [hμeq j]
  · intro K hK ρ hρ
    have h := vague_clark_t_off_nodes S.tendsto_c hvlS hK hρ
    rw [← tendsto_add_atTop_iff_nat N]
    exact h.congr fun j => by rw [hμeq j, hSc j]
  · intro K hK r hr
    have h := vague_clark_off_nodes hvlS hK hr
    rw [← tendsto_add_atTop_iff_nat N]
    exact h.congr fun j => by rw [hμeq j]

/-- **Corollary 2.2 (`gt:2.4`(b)), near-optimal form for `CommonSource` (derives `τ_j` lower half)**:
for any sequence of near-optimal crossing measures `ν_j` on `{t₁ j} ∪ [τ_j, ∞)` with
`t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})` and `τ_j ≥ T₂(c_j; t₁ j) - o(c_j^{1/3})`
(*no* `A₂*(A₁)` lower bound is assumed), the lower half `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}` is
derived from `src_two_level_threshold_seq` and all four conclusions of `gt:2.4`(b) hold. -/
theorem gt_2_4_b_nearOptimal_src (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure C.src (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      constrainedThresholdS C.src (c j) {t₁ j} - ε * (c j) ^ ((1 : ℝ) / 3) ≤ τ j) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasureSrc C.src (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensitySrc C.src (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) := by
  have hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j := by
    intro ε hε
    have hthr := src_two_level_threshold_seq C hA₁ hc ht₁
    filter_upwards [hthr.eventually (lt_mem_nhds (show A2star A₁ - ε / 2 < A2star A₁ by
        linarith only [hε])),
      hnear (ε / 2) (half_pos hε), hc.eventually_gt_atTop 0] with j hj hnj hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have h1 : (A2star A₁ - ε / 2) * (c j) ^ ((1 : ℝ) / 3) <
        constrainedThresholdS C.src (c j) {t₁ j} - xiBar * c j := (lt_div_iff₀ hp).1 hj
    unfold levelTime
    nlinarith only [h1, hnj]
  exact gt_2_4_b_src C hA₁ hc meas hsupp ht₁ hτ_lower

/-- **Corollary 2.2 (`gt:2.4`(b)), extremal specialization for `CommonSource`**: along attaining
measures on `{t₁ j} ∪ [T₂(c_j; t₁ j), ∞)`, all four conclusions of `gt:2.4`(b) hold with no
hypothesis on `T₂`. -/
theorem gt_2_4_b_extremal_src (C : CommonSource) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure C.src (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (constrainedThresholdS C.src (c j) {t₁ j}))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasureSrc C.src (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (constrainedThresholdS C.src (c j) {t₁ j} - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensitySrc C.src (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasureSrc C.src (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) :=
  gt_2_4_b_nearOptimal_src C hA₁ hc meas hsupp ht₁ (fun ε hε => by
    filter_upwards [hc.eventually_gt_atTop 0] with j hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    nlinarith only [hε, hp])

/-! ### Guard checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_strict_pos_of_isFeasibleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_strict_pos_of_isFeasibleOn

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_two_level_threshold_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_two_level_threshold_seq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_two_level_tau_upper_of_supp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_two_level_tau_upper_of_supp

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_moving_lower_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_moving_lower_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_a_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_a_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_b_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_b_nearOptimal_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_nearOptimal_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_b_extremal_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_extremal_src

end FormalResearch.ModularBootstrap.Mixtures
