module

public import FormalResearch.ModularBootstrap.Mixtures.PmixMain
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBLevels

/-!
# Theorem PM (`pmix:main`), clause (2): large-`n` equality chain and unconditional integer attainment

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`) clause (2)
display `(pmix:main-dual)` (`positive_mixtures.tex` line 78) and `integrality.tex` (`int:obstr`(a)).

Companion to `Mixtures/PmixMain.lean` (which holds the fixed-charge theorems `pmix_main_1_levels_exact`,
`pmix_main_1_levels`, `pmix_main_2_compact_F`, `pmix_main_2_duality`, and `pmix_main_2_integer`, using
`ds_LP_compact_src` from `Mixtures/DualityLP.lean`):

* `pmix_main_2_dual_chain`: large-`n` equality chain `(pmix:main-dual)`, combining `pmix_main_2_weak_eq`,
  weak-minimum attainment at `T_mix(c)` from `int_hb_reserve_weak_mixture` at `ShellHBData.airy`, and
  the LP/attainment equalities of `pmix_main_2_duality`.
* `pmix_main_2_integer_uncond`: unconditional large-`n` `int:obstr`(a) package at `F = ∅`, discharging
  `(constrainedIntGapsS M.toSource c ∅).Nonempty` via `hb_integer_core_mixture` at `ShellHBData.airy`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.LP
  FormalResearch.ModularBootstrap.Integrality

/-- **`pmix:main` (2), large-`n` equality chain `(pmix:main-dual)`** (`positive_mixtures.tex` line 78):
for all sufficiently large `c = n`,
`T_weak,mix(c) = T_mix(c) = T_∅^{[∞]}(c) = inf_{P ≥ 1} T_{mix,P}(c) = max {τ > 0 : ∃ mixed crossing
measure at gap τ}`, and `T_mix(c)` is also the **least** weak-test threshold. -/
theorem pmix_main_2_dual_chain (M : MixtureData) :
    ∀ᶠ c : ℝ in atTop,
      0 < M.toSource.T_weak c ∧
      M.toSource.T_weak c = M.toSource.T_V c ∧
      IsLeast {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ≥ τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g} (M.toSource.T_V c) ∧
      thrInfS M.toSource (c / 12) ∅ = ENNReal.ofReal (M.toSource.T_V c) ∧
      Tendsto (fun N => thrNS M.toSource (c / 12) ∅ N) atTop
        (𝓝 (ENNReal.ofReal (M.toSource.T_V c))) ∧
      (⨅ P : ℕ, thrNS M.toSource (c / 12) ∅ (2 * P + 1)) =
        ENNReal.ofReal (M.toSource.T_V c) ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (Ici τ)ᶜ = 0} (M.toSource.T_V c) := by
  let F : HBSiteFamily ShellHBData.airy := ⟨fun _ _ => 0, fun _ hz hzt => (airy_no_site hz hzt).elim⟩
  have hw := int_hb_reserve_weak_mixture M ShellHBData.airy F
  filter_upwards [pmix_main_2_weak_eq M, hw,
    eventually_gt_atTop (12 * max M.rebase.Smax 0 + 12 * M.rmin)] with c hweq hleast hc
  have hpos : 0 < c - 12 * M.rmin := by
    have : 0 ≤ max M.rebase.Smax 0 := le_max_right _ _
    linarith
  have hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin := by
    have : M.rebase.Smax ≤ max M.rebase.Smax 0 := le_max_left _ _
    linarith
  obtain ⟨hTw_pos, -, -, hmax, ⟨hlp1, hlp2, hlp3⟩, -⟩ := pmix_main_2_duality M hpos hS
  simp only [hbSiteSet_airy, empty_union, mem_Ici, M.hbB_airy F c] at hleast
  exact ⟨hTw_pos, hweq, hleast, hlp1, hlp2, hlp3, hmax⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_dual_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_dual_chain

/-- **`pmix:main` (2) / `int:obstr`(a), unconditional large-`n` integer-optimum attainment and
equality criterion** (`F = ∅`): for all sufficiently large `c = n`, `(constrainedIntGapsS M.toSource c ∅)`
is automatically nonempty (discharged via `hb_integer_core_mixture` at `ShellHBData.airy`), so the
integer threshold `T_{ℤ,mix}(c)` is positive and attained (`IsGreatest`), and both criteria of
`int:obstr`(a) hold unconditionally. -/
theorem pmix_main_2_integer_uncond (M : MixtureData) :
    ∀ᶠ c : ℝ in atTop,
      0 < constrainedIntThresholdS M.toSource c ∅ ∧
      constrainedIntThresholdS M.toSource c ∅ ≤ M.toSource.T_V c ∧
      IsGreatest (constrainedIntGapsS M.toSource c ∅) (constrainedIntThresholdS M.toSource c ∅) ∧
      ((constrainedDeltaBestIntS M.toSource c ∅ = constrainedDeltaBestS M.toSource c ∅) ↔
        ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Ici (M.toSource.T_V c))ᶜ = 0 ∧ IsIntegerCounting meas.ν) ∧
      ((constrainedDeltaBestIntS M.toSource c ∅ < constrainedDeltaBestS M.toSource c ∅) ↔
        ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Ici (M.toSource.T_V c))ᶜ = 0 →
          ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) := by
  let F : HBSiteFamily ShellHBData.airy := ⟨fun _ _ => 0, fun _ hz hzt => (airy_no_site hz hzt).elim⟩
  obtain ⟨_, hcore⟩ := hb_integer_core_mixture M ShellHBData.airy F
  filter_upwards [hcore,
    eventually_gt_atTop (12 * max M.rebase.Smax 0 + 12 * M.rmin)] with c hcc hc
  have hpos : 0 < c - 12 * M.rmin := by
    have : 0 ≤ max M.rebase.Smax 0 := le_max_right _ _
    linarith
  have hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin := by
    have : M.rebase.Smax ≤ max M.rebase.Smax 0 := le_max_left _ _
    linarith
  have hne : (constrainedIntGapsS M.toSource c ∅).Nonempty := by
    obtain ⟨hG, -, -, -⟩ := hcc
    rw [hbSiteSet_airy] at hG
    exact ⟨_, hG.1⟩
  have hfull := pmix_main_2_integer M hpos hS isCompact_empty (empty_subset _) hne
  rw [constrainedThresholdS_empty] at hfull
  simp only [empty_union] at hfull
  obtain ⟨⟨h1, h2, -⟩, h3, h4, h5⟩ := hfull
  exact ⟨h1, h2, h3, h4, h5⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_integer_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_integer_uncond

end FormalResearch.ModularBootstrap.Mixtures
