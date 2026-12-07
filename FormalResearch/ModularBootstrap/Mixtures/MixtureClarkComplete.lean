module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkComplete
public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkAssembly

/-!
# Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`) in full for positive finite mixtures (`MixtureData`)

`CFT/modular_bootstrap/paper/virasoro_two_level.tex`, Corollary 2.2 (`gt:2.4`, aliases `gt:2.5`, `gt:2.6`),
for an arbitrary positive finite mixture `M : MixtureData` of setting `(H_{w,mix})`, at the original
charge `c = n` (`a = c / 12`), completing `Mixtures/MixtureClarkAssembly`:

* `mix_strict_pos_of_isFeasibleOn`: Lemma M (`ds:M`) majorant perturbation upgrading `IsFeasibleOn`
  to strict positivity `g > 0` on `X ⊆ [T₀, ∞)` for a mixture (via rebasing).
* `mix_two_level_threshold_seq`: sequence-indexed sharp two-level threshold
  `(constrainedThresholdS M.toSource (c j) {t₁ j} - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`.
* `gt_2_4_moving_lower_mixture_full`: `gt:2.4`(a), moving-site lower bound (`se:3.2`) for both weakly
  feasible tests and `constrainedThresholdS M.toSource c {t₁}`.
* `gt_2_4_a_mixture_full`: full `gt:2.4`(a) with attainment, sharp leading-order asymptotic of `T₂`,
  existence below `A₂*(A₁)` with positive mass at `t₁ c`, and strictly positive exclusion test
  `g(t₁ c) > 0` and `g > 0` on `[ξ̄ c + A₂ c^{1/3}, ∞)` above `A₂*(A₁)`.
* `gt_2_4_tau_upper_mixture`: unconditional sequence-indexed upper bound `τ_j ≤ ξ̄ c_j + (A₂*(A₁) + ε) c_j^{1/3}`
  for any sequence of mixed crossing measures on `{t₁ j} ∪ [τ_j, ∞)` (no lower-bound hypothesis on `τ_j`).
* `gt_2_4_b_mixture`: full `gt:2.4`(b) under the exact minimal TeX hypotheses (`c_j → ∞`, `ν_j` on
  `{t₁ j} ∪ [τ_j, ∞)`, `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`, `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}`):
  vague limit `μ_{ν_j} → clarkMeasure α`, prescribed atom weight `→ 1/K(u₁, u₁)`, terminal levels
  `(τ_j - ξ̄ c_j)/c_j^{1/3} → A₂*(A₁)`, and higher-level clustering at `-c_* z_k` in units of `c_j^{1/3}`
  with weights `1/K_k` (in both `t`- and `u`-windows, plus off-node vanishing).
* `gt_2_4_b_nearOptimal_mixture`, `gt_2_4_b_extremal_mixture`: near-optimal
  (`τ_j ≥ T₂(c_j; t₁ j) - o(c_j^{1/3})`) and extremal (`τ_j = T₂(c_j; t₁ j)`) versions of `gt:2.4`(b),
  deriving the `τ_j` lower half rather than assuming it.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.TwoLevel

/-! ### Strict-positivity perturbation and sequence-indexed threshold for mixtures -/

/-- **Strict positivity on `X` from `IsFeasibleOn` (`ds:M` perturbation, `MixtureData`)**:
for `c ≥ M.chargeBound`, `0 < T₀`, `X ⊆ [T₀, ∞)`, and `M.toSource.IsFeasibleOn (c / 12) X g₀`,
there exists `g` in the test class with `g_{vac,mix} > 0` and `g > 0` on `X`. -/
theorem mix_strict_pos_of_isFeasibleOn (M : MixtureData) {c T₀ : ℝ} (hc : M.chargeBound ≤ c)
    (hT₀ : 0 < T₀) {X : Set ℝ} (hX : X ⊆ Ici T₀) {g₀ : ℝ → ℝ}
    (hg₀ : M.toSource.IsFeasibleOn (c / 12) X g₀) :
    ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ 0 < M.toSource.gVac (c / 12) g ∧
      ∀ t ∈ X, 0 < g t := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hc' : 12 * (M.rebase.commonSource hi₀).a₀ ≤ c - 12 * M.rmin := M.rebase_charge_ge hi₀ hc
  have hg₀' : (M.rebase.commonSource hi₀).src.IsFeasibleOn ((c - 12 * M.rmin) / 12) X g₀ := by
    show M.rebase.toSource.IsFeasibleOn ((c - 12 * M.rmin) / 12) X g₀
    rw [M.rebase_charge c]
    exact M.rebase_isFeasibleOn_iff.2 hg₀
  obtain ⟨g, hTc, hVac, hpos⟩ := src_strict_pos_of_isFeasibleOn (M.rebase.commonSource hi₀) hc' hT₀ hX hg₀'
  have hTc' : TestClass M.rebase.toSource (c / 12 - M.rmin) g := by rwa [M.rebase_charge c] at hTc
  have hVac' : 0 < M.rebase.toSource.gVac (c / 12 - M.rmin) g := by rwa [M.rebase_charge c] at hVac
  exact ⟨g, M.rebase_testClass_iff.1 hTc', by rwa [M.rebase_gVac] at hVac', hpos⟩

/-- **Sequence-indexed sharp two-level threshold for positive finite mixtures (`gt:2.4`)**:
along any `c_j → ∞` and `t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`,
`(constrainedThresholdS M.toSource (c j) {t₁ j} - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`. -/
theorem mix_two_level_threshold_seq (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    Tendsto (fun j => (constrainedThresholdS M.toSource (c j) {t₁ j} - xiBar * c j) /
        (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hc' : Tendsto (fun j => c j - 12 * M.rmin) atTop atTop :=
    (tendsto_sub_const_atTop (12 * M.rmin)).comp hc
  have ht₁' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j - 12 * M.rmin)| ≤ ε * (c j - 12 * M.rmin) ^ ((1 : ℝ) / 3) := by
    intro ε hε
    filter_upwards [ht₁ (ε / 4) (by positivity),
      hc.eventually (siteTransfer A₁ M.rmin_nonneg hε)] with j h1 h2
    exact h2 _ h1
  have hthr := src_two_level_threshold_seq (M.rebase.commonSource hi₀) hA₁ hc' ht₁'
  refine tendsto_scaled_level_of_bounds hc (fun ε hε => ?_) (fun ε hε => ?_)
  · filter_upwards [hthr.eventually (lt_mem_nhds (show A2star A₁ - ε / 2 < A2star A₁ by
        linarith only [hε])),
      hc'.eventually_gt_atTop 0,
      hc.eventually (levelTime_shift_cmp (A := A2star A₁ - ε) (B := A2star A₁ - ε / 2)
        (by linarith only [hε]) M.rmin_nonneg)] with j hj hc'0 hcmp
    have hp' : 0 < (c j - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc'0 _
    have h1 : (A2star A₁ - ε / 2) * (c j - 12 * M.rmin) ^ ((1 : ℝ) / 3) <
        constrainedThresholdS M.rebase.toSource (c j - 12 * M.rmin) {t₁ j} -
          xiBar * (c j - 12 * M.rmin) := (lt_div_iff₀ hp').1 hj
    rw [M.rebase_constrainedThresholdS] at h1
    have h2 : levelTime (A2star A₁ - ε / 2) (c j - 12 * M.rmin) ≤
        constrainedThresholdS M.toSource (c j) {t₁ j} := by
      unfold levelTime; linarith only [h1]
    exact hcmp.1.trans h2
  · filter_upwards [hthr.eventually (gt_mem_nhds (show A2star A₁ < A2star A₁ + ε / 2 by
        linarith only [hε])),
      hc'.eventually_gt_atTop 0,
      hc.eventually (levelTime_shift_cmp (A := A2star A₁ + ε / 2) (B := A2star A₁ + ε)
        (by linarith only [hε]) M.rmin_nonneg)] with j hj hc'0 hcmp
    have hp' : 0 < (c j - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc'0 _
    have h1 : constrainedThresholdS M.rebase.toSource (c j - 12 * M.rmin) {t₁ j} -
        xiBar * (c j - 12 * M.rmin) <
        (A2star A₁ + ε / 2) * (c j - 12 * M.rmin) ^ ((1 : ℝ) / 3) := (div_lt_iff₀ hp').1 hj
    rw [M.rebase_constrainedThresholdS] at h1
    have h2 : constrainedThresholdS M.toSource (c j) {t₁ j} ≤
        levelTime (A2star A₁ + ε / 2) (c j - 12 * M.rmin) := by
      unfold levelTime; linarith only [h1]
    exact h2.trans hcmp.2

/-! ### Complete Clause (a) for positive finite mixtures (`gt:2.4`(a)) -/

/-- **`gt:2.4`(a), moving-site lower bound (`se:3.2`) for positive finite mixtures**:
both the weakly-feasible-test form and the `constrainedThresholdS M.toSource c {t₁}` form. -/
theorem gt_2_4_moving_lower_mixture_full (M : MixtureData) {J : Set ℝ} (hJ : IsCompact J)
    (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D_J : ℝ, ∀ c : ℝ, c₂ ≤ c → ∀ t₁ : ℝ,
      (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) ∈ J →
      (∀ (T₂ : ℝ) (g : ℝ → ℝ), 0 ≤ g t₁ → M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
        xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤ T₂) ∧
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤
        constrainedThresholdS M.toSource c {t₁} := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨c₂, D_J, hlow⟩ := gt_2_4_moving_lower_mixture M hJ hJsub
  obtain ⟨K, -, hK⟩ := compact_abs_le hJ
  obtain ⟨c₃, hc₃⟩ := eventually_atTop.1 (eventually_le_levelTime (-K) 1)
  refine ⟨max (max c₂ (max c₃ 1)) M.chargeBound, D_J, fun c hc t₁ hJt => ?_⟩
  have hc₂ : c₂ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc₃' : c₃ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcb : M.chargeBound ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hweak : ∀ (T₂ : ℝ) (g : ℝ → ℝ), 0 ≤ g t₁ → M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤ T₂ :=
    fun T₂ g hg hwf => hlow c hc₂ T₂ g t₁ hJt hg hwf
  refine ⟨hweak, ?_⟩
  have ht₁pos : 0 < t₁ := by
    have h1 := hc₃ c hc₃'
    have hA : -K ≤ (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) := (abs_le.1 (hK _ hJt)).1
    have h2 : -K * c ^ ((1 : ℝ) / 3) ≤ t₁ - xiBar * c := (le_div_iff₀ hp).1 hA
    unfold levelTime at h1
    linarith only [h1, h2]
  have hdu := (pmix_duality_common (M.rebase.commonSource hi₀) (M.rebase_charge_ge hi₀ hcb)).some.duality_E_b
    isCompact_singleton (singleton_subset_iff.2 ht₁pos)
  rw [← M.rebase_constrainedThresholdS]
  unfold constrainedThresholdS
  refine le_csInf hdu.1.2 fun τ hτ => ?_
  obtain ⟨-, g, hg⟩ := hτ
  have hg' : M.toSource.IsFeasibleOn (c / 12) ({t₁} ∪ Ici τ) g := by
    have h1 : M.rebase.toSource.IsFeasibleOn (c / 12 - M.rmin) ({t₁} ∪ Ici τ) g := by
      rwa [M.rebase_charge c] at hg
    exact M.rebase_isFeasibleOn_iff.1 h1
  exact hweak τ g (hg'.2.2 t₁ (Or.inl rfl)) (isWeaklyFeasible_of_isFeasibleOn M.toSource hg')

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`), part (a) in full for positive finite mixtures**:
attainment and sharp leading-order asymptotic of `T₂(c; t₁ c) = constrainedThresholdS M.toSource c {t₁ c}`,
existence below `A₂*(A₁)` with strictly positive mass at `t₁ c`, and strictly positive exclusion test
`g(t₁ c) > 0` and `g > 0` on `[ξ̄ c + A₂ c^{1/3}, ∞)` above `A₂*(A₁)`. -/
theorem gt_2_4_a_mixture_full (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - levelTime A₁ c| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    (∀ᶠ c : ℝ in atTop, 0 < constrainedThresholdS M.toSource c {t₁ c} ∧
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν ({t₁ c} ∪ Ici (constrainedThresholdS M.toSource c {t₁ c}))ᶜ = 0) ∧
    Tendsto (fun c => (constrainedThresholdS M.toSource c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) ∧
    (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0 ∧ 0 < meas.ν {t₁ c}) ∧
    (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
      (∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ 0 < M.toSource.gVac (c / 12) g ∧
        0 < g (t₁ c) ∧ ∀ t, levelTime A₂ c ≤ t → 0 < g t) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        ¬ meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set F := clarkSiteFamily hA₁ t₁ ht₁ with hF_def
  have hset : ∀ c, hbSiteSet (clarkDatumA hA₁) (F.s c) = {t₁ c} := fun c => by
    rw [clarkDatumA_hbSiteSet hA₁]; rfl
  have hB_eq : ∀ c, M.hbB (clarkDatumA hA₁) F c = constrainedThresholdS M.toSource c {t₁ c} := fun c => by
    unfold MixtureData.hbB; rw [hset c]
  have hgt := gt_2_4_mixture M hA₁ t₁ ht₁
  refine ⟨?_, ?_, hgt.2.1, ?_⟩
  · have hatt := src_hb_attained (M.rebase.commonSource hi₀) (clarkDatumA hA₁) (F.rebase M.rmin_nonneg)
    filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually hatt] with c hc
    have hB : (F.rebase M.rmin_nonneg).B (M.rebase.commonSource hi₀) (c - 12 * M.rmin) =
        constrainedThresholdS M.toSource c {t₁ c} := by
      rw [M.hbB_rebase hi₀ (clarkDatumA hA₁) F c, hB_eq c]
    rw [hB, HBSiteFamily.rebase_s_sub, hset c] at hc
    obtain ⟨hpos, ⟨meas, hν⟩, -, -⟩ := hc
    exact ⟨hpos, M.crossingUnrebaseAt meas, hν⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hgt.1 (ε / 2) (half_pos hε), eventually_gt_atTop (0 : ℝ)] with c hc hc0
    rw [hB_eq c] at hc
    have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    unfold levelTime at hc
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h1 : (A2star A₁ - ε / 2) * c ^ ((1 : ℝ) / 3) ≤
          constrainedThresholdS M.toSource c {t₁ c} - xiBar * c := by linarith only [hc.1]
      have h1' : A2star A₁ - ε / 2 ≤
          (constrainedThresholdS M.toSource c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3) :=
        (le_div_iff₀ hp).2 h1
      linarith only [h1', hε]
    · have h2 : constrainedThresholdS M.toSource c {t₁ c} - xiBar * c ≤
          (A2star A₁ + ε / 2) * c ^ ((1 : ℝ) / 3) := by linarith only [hc.2]
      have h2' : (constrainedThresholdS M.toSource c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3) ≤
          A2star A₁ + ε / 2 := (div_le_iff₀ hp).2 h2
      linarith only [h2', hε]
  · intro A₂ hA₂
    have hA1ltA2 : A₁ < A₂ := lt_trans (lt_trans hA₁ (A2star_mem_Ioo hA₁).1) hA₂
    have hδ : 0 < (A₂ - A₁) / 2 := by linarith only [hA1ltA2]
    filter_upwards [hgt.2.2.1 A₂ hA₂, ht₁ ((A₂ - A₁) / 2) hδ,
      eventually_le_levelTime (A₁ - (A₂ - A₁) / 2) 1,
      eventually_ge_atTop M.chargeBound,
      eventually_gt_atTop (0 : ℝ)] with c ⟨hnone, g₀, hg₀⟩ ht1 hpos1 hcb hc0
    have hp : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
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
    obtain ⟨g, hTc, hVac, hpos⟩ := mix_strict_pos_of_isFeasibleOn M hcb (half_pos ht1_pos) hXsub hg₀
    exact ⟨⟨g, hTc, hVac, hpos (t₁ c) (Or.inl rfl), fun t ht => hpos t (Or.inr ht)⟩, hnone⟩

/-! ### Complete Clause (b) for positive finite mixtures (`gt:2.4`(b)) -/

/-- **Unconditional sequence-indexed terminal-level upper bound (`gt:2.4`(b), positive finite mixtures)**:
for any sequence of mixed crossing measures `ν_j` on `{t₁ j} ∪ [τ_j, ∞)` with
`t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})` (no lower-bound hypothesis on `τ_j`), eventually
`τ_j ≤ ξ̄ c_j + (A₂*(A₁) + ε) c_j^{1/3}` for every `ε > 0`. -/
theorem gt_2_4_tau_upper_mixture (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, τ j ≤ levelTime (A2star A₁ + ε) (c j) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hthr := mix_two_level_threshold_seq M hA₁ hc ht₁
  have ht₁pos : ∀ᶠ j in atTop, 0 < t₁ j := by
    filter_upwards [ht₁ 1 one_pos, hc.eventually (eventually_le_levelTime (A₁ - 1) 1)] with j h1 h2
    have e : levelTime A₁ (c j) - levelTime (A₁ - 1) (c j) = (c j) ^ ((1 : ℝ) / 3) := by
      rw [levelTime_sub]; ring
    linarith only [(abs_le.1 h1).1, h2, e]
  have hB_up : ∀ᶠ j in atTop,
      constrainedThresholdS M.toSource (c j) {t₁ j} ≤ levelTime (A2star A₁ + ε) (c j) := by
    filter_upwards [hthr.eventually (gt_mem_nhds (show A2star A₁ < A2star A₁ + ε by linarith only [hε])),
      hc.eventually_gt_atTop 0] with j hj hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have h1 : constrainedThresholdS M.toSource (c j) {t₁ j} - xiBar * c j <
        (A2star A₁ + ε) * (c j) ^ ((1 : ℝ) / 3) := (div_lt_iff₀ hp).1 hj
    unfold levelTime
    linarith only [h1]
  filter_upwards [hsupp, ht₁pos, hB_up, hc.eventually_ge_atTop M.chargeBound,
    hc.eventually (eventually_le_levelTime (A2star A₁ + ε) 0)] with j hsup ht1 hB hcb hL0
  rcases le_or_gt (τ j) 0 with hτ0 | hτpos
  · exact hτ0.trans hL0
  · have hdu := (pmix_duality_common (M.rebase.commonSource hi₀) (M.rebase_charge_ge hi₀ hcb)).some.duality_E_b
      isCompact_singleton (singleton_subset_iff.2 ht1)
    have hle : τ j ≤ constrainedThresholdS M.rebase.toSource (c j - 12 * M.rmin) {t₁ j} :=
      hdu.2.2.1.2 ⟨hτpos, M.crossingRebaseAt (meas j), hsup⟩
    rw [M.rebase_constrainedThresholdS] at hle
    exact hle.trans hB

/-- Helper: local finiteness of `spectralMeasureSrc M.toSource c meas.ν` above `M.chargeBound`. -/
private lemma isLocallyFiniteMeasure_mix_spectral (M : MixtureData) {i₀ : Fin M.s}
    (hi₀ : M.rebase.r i₀ = 0) {c τ : ℝ} (hcb : M.chargeBound ≤ c)
    (meas : SourceCrossingMeasure M.toSource (c / 12)) (hτ : 0 < τ)
    (hgap : meas.ν (Iio τ) = 0) :
    IsLocallyFiniteMeasure (spectralMeasureSrc M.toSource c meas.ν) := by
  have hc0 : 0 < c := lt_of_le_of_lt (by have := M.rmin_nonneg; positivity) (M.rmin_lt_of_chargeBound hcb)
  have hc'0 : 0 < c - 12 * M.rmin := M.rebase_charge_pos hcb
  set W : ℝ → ℝ := fun t => 1 / (2 * π * M.toSource.cardyV (c / 12) t) with hW_def
  have hWm : Measurable W :=
    measurable_const.div (measurable_const.mul (M.toSource.continuous_cardyV (c / 12)).measurable)
  have hR : spectralMeasureSrc M.rebase.toSource (c - 12 * M.rmin) meas.ν =
      wpush (uAiry (c - 12 * M.rmin)) (jAiry (c - 12 * M.rmin)) W (meas.ν.restrict (Ioi 0)) := by
    rw [spectralMeasureSrc_eq_wpush]
    congr 2
    funext t
    rw [M.rebase_charge, M.rebase_cardyV]
  have hlf' : IsLocallyFiniteMeasure
      (wpush (uAiry (c - 12 * M.rmin)) (jAiry (c - 12 * M.rmin)) W (meas.ν.restrict (Ioi 0))) := by
    rw [← hR]
    exact isLocallyFiniteMeasure_spectralMeasureSrc (M.rebase.commonSource hi₀) hc'0
      (M.rebase_charge_ge hi₀ hcb) (M.crossingRebaseAt meas) hτ hgap
  rw [spectralMeasureSrc_eq_wpush]
  exact isLocallyFiniteMeasure_wpush_of_rebase hc0 hc'0 W hWm (meas.ν.restrict (Ioi 0))
    (restrict_Ioi_Iic_null _)

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`), part (b) in full for positive finite mixtures**:
under the exact minimal TeX hypotheses (`c_j → ∞`, `ν_j` on `{t₁ j} ∪ [τ_j, ∞)`,
`t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})`, `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}`),
with `α = α(-A₁/c_*)`:
1. `μ_{ν_j} → clarkMeasure α` vaguely (original chart);
2. the normalised weight of the atom at `t₁ j` tends to `1/K(u₁, u₁) = (clarkKernel α 1)⁻¹`;
3. `(τ_j - ξ̄ c_j) / c_j^{1/3} → A₂*(A₁)`;
4. higher-level clustering at `-c_* z_k` in units of `c_j^{1/3}` with weights `1/K_k` (in both
   physical `t`-windows and `u`-windows, together with off-node vanishing on every compact set). -/
theorem gt_2_4_b_mixture (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensitySrc M.toSource (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) := by
  intro α
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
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
    nlinarith only [(abs_le.1 h1).2, h2, e, hp, hδ_def, hgap]
  have hev := hc.eventually_gt_atTop 0 |>.and (hc.eventually_ge_atTop M.chargeBound |>.and
    (ht₁pos.and (ht₁lt.and hsupp)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  let S : MixTwoLevelSequence M A₁ :=
    { c := fun j => c (j + N)
      meas := fun j => meas (j + N)
      t₁ := fun j => t₁ (j + N)
      τ := fun j => τ (j + N)
      tendsto_c := hc.comp hsh
      c_pos := fun j => (hN (j + N) (by omega)).1
      t₁_pos := fun j => (hN (j + N) (by omega)).2.2.1
      supp := fun j => (hN (j + N) (by omega)).2.2.2.2
      t₁_asymp := fun ε hε => hsh.eventually (ht₁ ε hε)
      τ_lower := fun ε hε => hsh.eventually (hτ_lower ε hε) }
  have hvlS : IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν)
      (clarkMeasure α) := mix_theorem_two_six M hA₁ S
  have hvl : IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (meas j).ν)
      (clarkMeasure α) := fun g hg hcs => (tendsto_add_atTop_iff_nat N).1 (hvlS g hg hcs)
  have hatom : Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
      {uAiry (c j) (t₁ j)}).toReal) atTop (𝓝 (clarkKernel α 1)⁻¹) :=
    (tendsto_add_atTop_iff_nat N).1 (mix_tendsto_atom_weight M hA₁ S)
  have hτ_lim : Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) :=
    tendsto_scaled_level_of_bounds hc hτ_lower
      (fun ε hε => gt_2_4_tau_upper_mixture M hA₁ hc meas hsupp ht₁ hε)
  let _ : ∀ j, IsLocallyFiniteMeasure (spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν) := fun j => by
    have hlow : (S.meas j).ν (Iio (S.t₁ j)) = 0 := by
      have hlt := (hN (j + N) (by omega)).2.2.2.1
      refine measure_mono_null (fun t (ht : t < t₁ (j + N)) => ?_) (S.supp j)
      rintro (h1 | h1)
      · exact absurd h1 (ne_of_lt ht)
      · exact absurd (lt_trans ht hlt) (not_lt.2 (mem_Ici.1 h1))
    exact isLocallyFiniteMeasure_mix_spectral M hi₀ (hN (j + N) (by omega)).2.1 (S.meas j)
      (S.t₁_pos j) hlow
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
    rw [spectralMeasureSrc_Icc_uAiry M.toSource hc0 (by linarith only [hpos]) hle]
  · intro k hk r hr hsep
    exact (tendsto_add_atTop_iff_nat N).1 (vague_clark_node_mass hvlS hk hr hsep)
  · intro K hK ρ hρ
    exact (tendsto_add_atTop_iff_nat N).1 (vague_clark_t_off_nodes S.tendsto_c hvlS hK hρ)
  · intro K hK r hr
    exact (tendsto_add_atTop_iff_nat N).1 (vague_clark_off_nodes hvlS hK hr)

/-- **Corollary 2.2 (`gt:2.4`(b)), near-optimal form for positive finite mixtures (derives `τ_j` lower half)**:
for any sequence of near-optimal mixed crossing measures `ν_j` on `{t₁ j} ∪ [τ_j, ∞)` with
`t₁ j = ξ̄ c_j + A₁ c_j^{1/3} + o(c_j^{1/3})` and `τ_j ≥ T₂(c_j; t₁ j) - o(c_j^{1/3})`
(*no* `A₂*(A₁)` lower bound is assumed), the lower half `τ_j ≥ ξ̄ c_j + (A₂*(A₁) - o(1)) c_j^{1/3}` is
derived from `mix_two_level_threshold_seq` and all conclusions of `gt:2.4`(b) hold. -/
theorem gt_2_4_b_nearOptimal_mixture (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ τ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3))
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      constrainedThresholdS M.toSource (c j) {t₁ j} - ε * (c j) ^ ((1 : ℝ) / 3) ≤ τ j) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensitySrc M.toSource (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) := by
  have hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j := by
    intro ε hε
    have hthr := mix_two_level_threshold_seq M hA₁ hc ht₁
    filter_upwards [hthr.eventually (lt_mem_nhds (show A2star A₁ - ε / 2 < A2star A₁ by
        linarith only [hε])),
      hnear (ε / 2) (half_pos hε), hc.eventually_gt_atTop 0] with j hj hnj hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    have h1 : (A2star A₁ - ε / 2) * (c j) ^ ((1 : ℝ) / 3) <
        constrainedThresholdS M.toSource (c j) {t₁ j} - xiBar * c j := (lt_div_iff₀ hp).1 hj
    unfold levelTime
    nlinarith only [h1, hnj]
  exact gt_2_4_b_mixture M hA₁ hc meas hsupp ht₁ hτ_lower

/-- **Corollary 2.2 (`gt:2.4`(b)), extremal specialization for positive finite mixtures**:
along attaining mixed crossing measures on `{t₁ j} ∪ [T₂(c_j; t₁ j), ∞)`, all conclusions of
`gt:2.4`(b) hold with no hypothesis on `T₂`. -/
theorem gt_2_4_b_extremal_mixture (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt)
    {c t₁ : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12))
    (hsupp : ∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (constrainedThresholdS M.toSource (c j) {t₁ j}))ᶜ = 0)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) :
    let α := clarkAngle (-A₁ / cStar)
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (meas j).ν) (clarkMeasure α) ∧
    Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
      atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
    Tendsto (fun j => (constrainedThresholdS M.toSource (c j) {t₁ j} - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3))
      atTop (𝓝 (A2star A₁)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
          (levelTime (-cStar * clarkNode α k + ρ) (c j)),
          spectralDensitySrc M.toSource (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
      (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
            ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
              (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)) :=
  gt_2_4_b_nearOptimal_mixture M hA₁ hc meas hsupp ht₁ (fun ε hε => by
    filter_upwards [hc.eventually_gt_atTop 0] with j hc0
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
    nlinarith only [hε, hp])

/-! ### Guard checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_strict_pos_of_isFeasibleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_strict_pos_of_isFeasibleOn

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_two_level_threshold_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_two_level_threshold_seq

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_moving_lower_mixture_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_moving_lower_mixture_full

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_a_mixture_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_a_mixture_full

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_tau_upper_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_tau_upper_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_b_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_b_nearOptimal_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_nearOptimal_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_b_extremal_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_b_extremal_mixture

end FormalResearch.ModularBootstrap.Mixtures
