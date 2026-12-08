module

public import FormalResearch.ModularBootstrap.Mixtures.O1Liminf
public import FormalResearch.ModularBootstrap.Mixtures.Duality
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidity
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptVague
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptMass
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture
public import FormalResearch.ModularBootstrap.Mixtures.HBTheorem
public import FormalResearch.ModularBootstrap.Mixtures.HBTheoremSeq
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB
public import FormalResearch.ModularBootstrap.Mixtures.DominatedHB
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerMixture
public import FormalResearch.ModularBootstrap.Integrality.HBReserveMixture
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstructionSrc
public import FormalResearch.ModularBootstrap.Duality.Primal.PrimalFull
public import FormalResearch.ModularBootstrap.GeneralWeight.Main

/-!
# Assembly of `pmix:main` (Theorem PM) and `pmix:dominated` (Corollary PM-S) from proved Lean theorems

Base packaging module for `CFT/modular_bootstrap/paper/positive_mixtures.tex`: states clauses (1), (2),
(3), and (5) of Theorem PM (`pmix:main`) and the core clauses of Corollary PM-S (`pmix:dominated`) in the
Lean objects (without importing `MixtureClark*`, which imports this file). For the full single-entry-point
bundles covering all five clauses of `pmix:main` and all three parts `(a)`–`(c)` of `pmix:dominated`, see
`Mixtures/PmixComplete.lean` (`pmix_main_complete`) and `Mixtures/PmixDominatedComplete.lean`
(`pmix_dominated_complete`).

## Theorem PM (`pmix:main`), positive finite mixtures `M : MixtureData`

* **(1), two-sided `O(1)` law, level bound, and sharp liminf (complete):** `pmix_main_1_two_sided`
  (`MixtureData.pmix_o1_mixture`), `pmix_main_1_Delta` (`MixtureData.pmix_o1_Delta`),
  `pmix_main_1_levels_exact` and `pmix_main_1_levels` (exact fixed-charge level bound `0 < ν([0, T_mix(c)])`
  for **every** positive mixed crossing measure at `0 < a'`, `S'_max <= a'`, together with the countable/discrete
  atom corollary and the unified `C_+` large-`c` bound sharing `D_m, D_p` with `pmix_main_1_two_sided`),
  and the unconditional sharp liminf `pmix_main_1_liminf` (`GeneralWeight.pmix_liminf_unconditional`).
* **(2), duality, attainment, LP limits, weak extremal, and integer side:** `pmix_main_2_compact_F`
  (compact-`F` attainment, infinite-order constrained derivative LP equality `thrInfS = lim_N thrNS =
  inf_P thrNS(2P+1) = T_F`, and primal weak extremal `g_*` with `{g_* = 0}` support and atomicity at the
  exact paper scope `0 < a'`, `S'_max <= a'`), `pmix_main_2_duality` (`F = ∅` unconstrained duality,
  attainment, LP equality, and primal weak extremal at `0 < a'`, `S'_max <= a'`), `pmix_main_2_weak_eq`
  (`T_weak,mix = T_mix` for all large `c`), and `pmix_main_2_integer` (`int:obstr`(a) integer attainment
  and primal non-integer-atom dichotomy on `F ∪ [τ, ∞)`). The large-`c` equality chain `(pmix:main-dual)`
  and unconditional `F = ∅` integer attainment are in `Mixtures/MixtureDualityExact.lean`; the canonical
  linear reserve (`int:reserve`) is `int_reserve_mixture` in `Mixtures/MixtureHBLevels.lean`; and the
  sharp `c^{17/6} / (log c)^2 exp(-L(ξ_*) c - Γ_* c^{1/3})` integrality gap (`int:main`) is
  `int_main_gap_mixture` in `Integrality/IntMainSrc.lean`. (Not formalised: `int:main` higher-cluster
  `k > 1` / `e^{-α n}` mass windows and integer-optimiser rigidity.)
* **(3), rigidity and clusters:** this file packages the rebased-chart near-optimal vague limit
  `pmix_main_3_vague` (`mixture_near_opt_isVagueLimit`), first-node window mass `pmix_main_3_first_node_mass`
  (`mixture_near_opt_first_node_mass`), and original-parameter first-cluster window mass asymptotic
  `pmix_main_3_first_atom_window` (`sr_single_level_mixture_asym`, under `0 <= η_n <= exp(-γ c_n^{1/3})`).
  The original-chart near-optimal and attaining vague limits, `τ_j = T_*(c_j) + o(c_j^{1/3})`, no escaping
  positive pairing mass, the full `dsl:one-level-clusters` attaining single-atom theorem (`all K` node
  weights, density ratios, simple/double Langer-chart zeros, `dsl:d1-asym`), and qualitative Theorem R
  (`rig:R`) are proved in `Mixtures/MixtureOneLevelComplete.lean` and `Mixtures/MixtureRigidityR.lean`;
  the fixed-radius `log D_1(r)` asymptotic is `MixtureD1.pmix_D1` (without the shrinking-window `r_j ↓ 0`
  refinement; Theorem R quantitative profile rates and the `O(n^{-1/18} (log n)^{1/6})` position rate are
  not formalised).
* **(4), two-level Clark boundary (complete):** `Mixtures/MixtureClarkAssembly.pmix_main_4_full` and
  `Mixtures/MixtureClarkComplete` (`gt_2_4_a_mixture_full`, `gt_2_4_b_mixture`,
  `gt_2_4_b_nearOptimal_mixture`, `gt_2_4_b_extremal_mixture`).
* **(5), intrinsic Hermite--Biehler thresholds:** this file packages `pmix_main_5_threshold`
  (`mix_hb_threshold`), `pmix_main_5_offset_lower` (`ftlfw_hb_mixture`, zero vacuum slack),
  `pmix_main_5_weak_inf` (`int_hb_reserve_weak_mixture`), `pmix_main_5_reserve`
  (`int_hb_reserve_lower_mixture`), `pmix_main_5_occupancy` (`mix_hb_occupancy`), and
  `pmix_main_5_integer_gap` (`int_hb_integer_gap_mixture`). The per-`B_n` attainment, primal weak extremal,
  infinite-order LP limit, direct `B_n` bounded-offset lower bound (`MixHBLevelStatement` / `mix_hb_levels`),
  and original-chart `τ_j >= B_{n_j} - o(n_j^{1/3})` rigidity are in `Mixtures/MixtureHBLevels.lean`;
  exact `dsl:hb-clusters` and `dsl:hb-mass` for mixtures in the original parameter are in
  `Mixtures/MixtureHBClusters.lean`, `Mixtures/MixtureHBMass.lean`, `Mixtures/MixtureHBRawMass.lean`,
  and `Mixtures/MixtureHBRawMassGeneral.lean`.

## Corollary PM-S (`pmix:dominated`), Laplace-positive `lambda`

Stated for a `ShiftSource` `src` with `0 < src.zeroMass` (`lambda({0}) > 0`) and `0 < src.ampl x` for `x > 0`,
through `CommonSource.ofCriterion src hZ hA` (`Mixtures/DominatedHB`), at `n' = n`. This file packages
`pmix_dominated_o1`, `pmix_dominated_duality`, `pmix_dominated_rigidity`, `pmix_dominated_hb_levels`,
`pmix_dominated_threshold`, `pmix_dominated_occupancy`, and `pmix_dominated_offset_lower`; the complete
`(a)`–`(c)` assembly (including `pmix:vac` for all `(f, r)` in `Mixtures/VacGeneralFR.lean`, `pmix:D1`
and near-optimal no-escape for sources in `Mixtures/SourceD1.lean`, and `int:main` in
`Integrality/IntMainSrc.lean`) is `pmix_dominated_complete` in `Mixtures/PmixDominatedComplete.lean`.

Theorem PM (3) has no offset clause in the TeX; the bounded offsets `R_off` of clause (4) are part of
`genlower_two_mixture` and `mix_two_level_positive_mass`. See `FormalResearch/ModularBootstrap/PLAN.md`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Integrality FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.LP

namespace FormalResearch.ModularBootstrap.Mixtures

/-! ### Rebase invariance of constrained derivative LP thresholds -/

namespace MixtureData

variable (M : MixtureData)

/-- **`pmix:rebase` (a) for finite odd-Laguerre feasibility**: `OddFeasibleS` is unchanged under rebasing
`a' = a - r_min`. -/
lemma rebase_oddFeasibleS_iff {a : ℝ} {N : ℕ} {X : Set ℝ} {p : ℝ → ℝ} :
    OddFeasibleS M.rebase.toSource (a - M.rmin) N X p ↔ OddFeasibleS M.toSource a N X p := by
  unfold OddFeasibleS
  rw [M.rebase_toSource_w, M.rebase_gVac]

/-- **`pmix:rebase` (a) for finite-order constrained derivative LP thresholds**:
`T_F^{[N]}` is unchanged under rebasing `c' = c - 12 r_min`. -/
theorem rebase_thrNS (c : ℝ) (F : Set ℝ) (N : ℕ) :
    thrNS M.rebase.toSource ((c - 12 * M.rmin) / 12) F N = thrNS M.toSource (c / 12) F N := by
  unfold thrNS
  simp only [M.rebase_charge, M.rebase_oddFeasibleS_iff]

/-- **`pmix:rebase` (a) for the infinite-order constrained derivative LP limit**:
`T_F^{[∞]}` is unchanged under rebasing `c' = c - 12 r_min`. -/
theorem rebase_thrInfS (c : ℝ) (F : Set ℝ) :
    thrInfS M.rebase.toSource ((c - 12 * M.rmin) / 12) F = thrInfS M.toSource (c / 12) F := by
  unfold thrInfS
  simp only [M.rebase_thrNS]

end MixtureData

/-! ### Theorem PM (1): two-sided `O(1)` law, exact level bound, and sharp liminf -/

/-- **`pmix:main` (1), two-sided bounded remainder** for a positive finite mixture (`pmix:main-o1`, original
charge `c = n`, with `T_mix = T_V` and `T_*(c) = xi_bar c + A_opt c^{1/3}`): for some constants `C_-, C_+ >= 0`
and all large `c`, `T_*(c) - C_- <= T_weak,mix(c) <= T_mix(c) <= T_*(c) + C_+`. Lean form: `pmix_o1_mixture`
(the constants are named `D_m`, `D_p`, and the threshold `c_1` is explicit). -/
theorem pmix_main_1_two_sided (M : MixtureData) :
    ∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ ∀ {c : ℝ}, c₁ ≤ c →
      TStar c - D_m ≤ M.toSource.T_weak c ∧ M.toSource.T_weak c ≤ M.toSource.T_V c ∧
        M.toSource.T_V c ≤ TStar c + D_p :=
  M.pmix_o1_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_two_sided

/-- **`pmix:main` (1), optimal dimension asymptotic** (`positive_mixtures.tex` line 71, `pmix:o1`):
`Δ_mix(c) = c / Λ_V + A_opt c^{1/3} + O(1)`, where `Δ_mix(c) = c/12 + T_mix(c)`. Lean: `MixtureData.pmix_o1_Delta`. -/
theorem pmix_main_1_Delta (M : MixtureData) :
    ∃ c₁ D : ℝ, 0 ≤ D ∧ ∀ {c : ℝ}, c₁ ≤ c →
      |M.toSource.Delta_best c - (c / lambdaV + Aopt * c ^ ((1 : ℝ) / 3))| ≤ D :=
  M.pmix_o1_Delta

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_Delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_Delta

/-- **`pmix:main` (1), exact fixed-charge level bound for every positive mixed crossing measure**
(strengthening `positive_mixtures.tex` line 75 by dropping discreteness): at every charge `c` with
rebased `a' = c/12 - r_min > 0` and `a' ≥ S'_max`, every positive mixed crossing measure `ν` at `c/12`
satisfies `0 < ν([0, T_mix(c)])` (hence `0 < ν((-∞, T_mix(c)])` and `supp ν` meets `[0, T_mix(c)]`). -/
theorem pmix_main_1_levels_exact (M : MixtureData) {c : ℝ}
    (hpos : 0 < c - 12 * M.rmin) (hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin)
    (meas : SourceCrossingMeasure M.toSource (c / 12)) :
    0 < meas.ν (Icc 0 (M.toSource.T_V c)) ∧
      0 < meas.ν (Iic (M.toSource.T_V c)) ∧
      ∃ t ∈ meas.ν.support, 0 ≤ t ∧ t ≤ M.toSource.T_V c := by
  obtain ⟨⟨hTV, -, -⟩, ⟨_, -, -, ⟨-, hatom⟩, -⟩, -⟩ :=
    theorem_primal_full_mixture M hpos hS isCompact_empty (empty_subset _)
  have hIcc : 0 < meas.ν (Icc 0 (M.toSource.T_V c)) := by
    by_contra hnot
    have h0 : meas.ν (Icc 0 (M.toSource.T_V c)) = 0 := le_antisymm (not_lt.1 hnot) (by positivity)
    have hsupp : meas.ν (∅ ∪ Ici (constrainedThresholdS M.toSource c ∅))ᶜ = 0 := by
      rw [empty_union, constrainedThresholdS_empty, compl_Ici]
      refine measure_mono_null (fun t ht => ?_) (measure_union_null meas.supp_nonneg h0)
      by_cases hlt : t < 0
      · exact Or.inl hlt
      · exact Or.inr ⟨not_lt.1 hlt, (mem_Iio.1 ht).le⟩
    have hpt : 0 < meas.ν {M.toSource.T_V c} := by
      have h1 := (hatom meas hsupp).2
      rwa [constrainedThresholdS_empty] at h1
    have hsub : ({M.toSource.T_V c} : Set ℝ) ⊆ Icc 0 (M.toSource.T_V c) := by
      intro t ht
      rw [mem_singleton_iff.1 ht]
      exact ⟨hTV.le, le_rfl⟩
    exact absurd (lt_of_lt_of_le hpt (measure_mono hsub)) (by simp [h0])
  refine ⟨hIcc, lt_of_lt_of_le hIcc (measure_mono fun _ h => h.2), ?_⟩
  by_contra hns
  push Not at hns
  have hsub : Icc 0 (M.toSource.T_V c) ⊆ (meas.ν.support)ᶜ := fun t ht hmem =>
    not_lt_of_ge ht.2 (hns t hmem ht.1)
  have hnull : meas.ν (Icc 0 (M.toSource.T_V c)) = 0 :=
    measure_mono_null hsub Measure.measure_compl_support
  exact hIcc.ne' hnull

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_levels_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_levels_exact

/-- **`pmix:main` (1), exact fixed-charge level bound, discrete-spectrum corollary, and unified `C_+`
asymptotic bound** (`positive_mixtures.tex` line 75):
1. At every fixed charge with `0 < a'` and `S'_max ≤ a'` (`a' = c/12 - r_min`), every positive mixed
   crossing measure `ν` charges `[0, T_mix(c)]` (without assuming discreteness), and every mixed crossing
   measure carried by a countable set `S` (an admissible discrete spectrum) has an atom `t ∈ S` with
   `0 ≤ t ≤ T_mix(c)` and `0 < ν({t})`.
2. With the **same** constants `D_m, D_p ≥ 0` (`C_-, C_+`) as `pmix_main_1_two_sided`, for all large `c`,
   `T_*(c) - D_m ≤ T_weak,mix(c) ≤ T_mix(c) ≤ T_*(c) + D_p`, every mixed crossing measure charges
   `[0, T_*(c) + D_p]`, and every discrete mixed crossing measure carried by a countable `S` has an atom
   `t ∈ S` with `0 ≤ t ≤ T_mix(c) ≤ T_*(c) + D_p`. -/
theorem pmix_main_1_levels (M : MixtureData) :
    (∀ {c : ℝ}, 0 < c - 12 * M.rmin → 12 * M.rebase.Smax ≤ c - 12 * M.rmin →
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        0 < meas.ν (Icc 0 (M.toSource.T_V c)) ∧
          (∃ t ∈ meas.ν.support, 0 ≤ t ∧ t ≤ M.toSource.T_V c) ∧
          ∀ {S : Set ℝ}, S.Countable → meas.ν Sᶜ = 0 →
            ∃ t ∈ S, 0 ≤ t ∧ t ≤ M.toSource.T_V c ∧ 0 < meas.ν {t}) ∧
    (∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ ∀ {c : ℝ}, c₁ ≤ c →
      (TStar c - D_m ≤ M.toSource.T_weak c ∧ M.toSource.T_weak c ≤ M.toSource.T_V c ∧
        M.toSource.T_V c ≤ TStar c + D_p) ∧
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        0 < meas.ν (Icc 0 (TStar c + D_p))) ∧
      (∀ (meas : SourceCrossingMeasure M.toSource (c / 12)) {S : Set ℝ},
        S.Countable → meas.ν Sᶜ = 0 →
        ∃ t ∈ S, 0 ≤ t ∧ t ≤ M.toSource.T_V c ∧ t ≤ TStar c + D_p ∧ 0 < meas.ν {t})) := by
  have hdisc : ∀ {c : ℝ}, 0 < c - 12 * M.rmin → 12 * M.rebase.Smax ≤ c - 12 * M.rmin →
      ∀ (meas : SourceCrossingMeasure M.toSource (c / 12)) {S : Set ℝ},
        S.Countable → meas.ν Sᶜ = 0 →
        ∃ t ∈ S, 0 ≤ t ∧ t ≤ M.toSource.T_V c ∧ 0 < meas.ν {t} := by
    intro c hpos hS meas S hSc hSν
    have hIcc := (pmix_main_1_levels_exact M hpos hS meas).1
    by_contra hno
    push Not at hno
    have hzero : ∀ t ∈ S ∩ Icc 0 (M.toSource.T_V c), meas.ν {t} = 0 := fun t ht =>
      le_antisymm (hno t ht.1 ht.2.1 ht.2.2) (by positivity)
    have h1 : meas.ν (S ∩ Icc 0 (M.toSource.T_V c)) = 0 := by
      rw [← biUnion_of_singleton (S ∩ Icc 0 (M.toSource.T_V c))]
      exact (measure_biUnion_null_iff (hSc.mono inter_subset_left)).2 hzero
    have hsub : Icc 0 (M.toSource.T_V c) ⊆ S ∩ Icc 0 (M.toSource.T_V c) ∪ Sᶜ := fun t ht => by
      by_cases htS : t ∈ S
      · exact Or.inl ⟨htS, ht⟩
      · exact Or.inr htS
    exact hIcc.ne' (measure_mono_null hsub (measure_union_null h1 hSν))
  refine ⟨fun {c} hpos hS meas => ?_, ?_⟩
  · obtain ⟨hIcc, -, hsupp⟩ := pmix_main_1_levels_exact M hpos hS meas
    exact ⟨hIcc, hsupp, fun {S} hSc hSν => hdisc hpos hS meas hSc hSν⟩
  · obtain ⟨c₀, D_m, D_p, hDm, hDp, ho1⟩ := M.pmix_o1_mixture
    refine ⟨max c₀ (12 * max M.rebase.Smax 0 + 12 * M.rmin + 1), D_m, D_p, hDm, hDp, fun {c} hc => ?_⟩
    have hc0 : c₀ ≤ c := (le_max_left _ _).trans hc
    have hcr : 12 * max M.rebase.Smax 0 + 12 * M.rmin + 1 ≤ c := (le_max_right _ _).trans hc
    have hpos : 0 < c - 12 * M.rmin := by
      have : 0 ≤ max M.rebase.Smax 0 := le_max_right _ _
      linarith
    have hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin := by
      have : M.rebase.Smax ≤ max M.rebase.Smax 0 := le_max_left _ _
      linarith
    have hb := ho1 hc0
    refine ⟨hb, fun meas => ?_, fun meas {S} hSc hSν => ?_⟩
    · exact lt_of_lt_of_le (pmix_main_1_levels_exact M hpos hS meas).1
        (measure_mono (Icc_subset_Icc_right hb.2.2))
    · obtain ⟨t, htS, ht0, htV, hpt⟩ := hdisc hpos hS meas hSc hSν
      exact ⟨t, htS, ht0, htV, htV.trans hb.2.2, hpt⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_levels

/-- **`pmix:main` (1), sharp liminf** (`pmix:main-liminf`, unconditional). With `c0_i = c_0^*(w, Q_i)`
(`c0StarOf`) and `m0 = min_i (c0_i - 12 xi_bar r_i)`, the liminf of `T_mix(c) - T_*(c)` is at least `m0`. The component
hypothesis `T_weak,i(n) >= T_*(n) + c0_i - o(1)` (the paper's `ctu:c0` with `int:strict-weak`) is the general-weight
lower bound `generalWeight_T_weak_c0_lower` (FIVE-W, mesoscopic-circle route), so no hypothesis remains. The first
conjunct is the eventual two-sided bound `m0 - eps <= T_weak - T_* <= T_V - T_*`; the second is the liminf chain.
Lean: `GeneralWeight.pmix_liminf_unconditional`. -/
theorem pmix_main_1_liminf (M : MixtureData) :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧ M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop) :=
  GeneralWeight.pmix_liminf_unconditional M

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_1_liminf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_1_liminf

/-! ### Theorem PM (2): duality, attainment, LP limits, weak extremal, weak = strict, integer side -/

/-- **`pmix:main` (2), constrained attainment, primal discreteness, and infinite-order LP equality
on `F ∪ [τ, ∞)` for any compact `F ⊂ (0, ∞)`**, at the paper's exact charge scope `0 < a'`,
`S'_max ≤ a'` (`a' = c/12 - r_min`, original parameter `c = n`). -/
theorem pmix_main_2_compact_F (M : MixtureData) {c : ℝ}
    (hpos : 0 < c - 12 * M.rmin) (hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    let TF := constrainedThresholdS M.toSource c F
    (0 < M.toSource.T_V c ∧ M.toSource.T_V c ≤ TF ∧
      (constrainedGapsS M.toSource c F).Nonempty) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν (F ∪ Ici τ)ᶜ = 0} TF ∧
    (thrInfS M.toSource (c / 12) F = ENNReal.ofReal TF ∧
      Tendsto (fun N => thrNS M.toSource (c / 12) F N) atTop (𝓝 (ENNReal.ofReal TF)) ∧
      (⨅ P : ℕ, thrNS M.toSource (c / 12) F (2 * P + 1)) = ENNReal.ofReal TF) ∧
    ∃ gs : ℝ → ℝ,
      (TestClass M.toSource (c / 12) gs ∧ M.toSource.cardyNorm (c / 12) gs = 1 ∧
        M.toSource.gVac (c / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs) openStrip) ∧
      (activeSet F gs TF).Finite ∧ TF ∉ F ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (F ∪ Ici TF)ᶜ = 0 →
          (∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {TF} := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hAt : (M.rebase.floorData i₀).At ((c - 12 * M.rmin) / 12) :=
    M.rebase.floorAt hi₀ (by linarith) (by linarith)
  obtain ⟨hlp1, hlp2, hlp3, hmax⟩ := ds_LP_compact_src hAt (T_V_pos_of_floor hAt) hFc hF
  rw [rebase_constrainedThresholdS M c F] at hlp1 hlp2 hlp3 hmax
  rw [M.rebase_thrInfS c F] at hlp1
  simp only [M.rebase_thrNS c F] at hlp2 hlp3
  obtain ⟨h1, ⟨gs, hgs, ⟨hae, hact, -, -⟩, ⟨hnotF, hatom⟩, -⟩, -⟩ :=
    theorem_primal_full_mixture M hpos hS hFc hF
  have hmax' : IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν (F ∪ Ici τ)ᶜ = 0} (constrainedThresholdS M.toSource c F) := by
    obtain ⟨⟨hTF_pos, meas, hmeas⟩, hub⟩ := hmax
    exact ⟨⟨hTF_pos, M.crossingUnrebaseAt meas, hmeas⟩,
      fun τ ⟨hτ, m, hm⟩ => hub ⟨hτ, M.crossingRebaseAt m, hm⟩⟩
  exact ⟨h1, hmax', ⟨hlp1, hlp2, hlp3⟩, gs, hgs, hact, hnotF,
    fun meas hν => ⟨hae meas hν, (hatom meas hν).1, (hatom meas hν).2⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_compact_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_compact_F

/-- **`pmix:main` (2), fixed-charge strong duality, attainment, infinite-order LP limit, and primal
weak extremal** at the paper's exact scope `0 < a'` and `S'_max ≤ a'` (`a' = c/12 - r_min`,
`positive_mixtures.tex` lines 76 and 80), all thresholds stated directly on `M.toSource` at `c = n`
(with analyticity and strip continuation of `g_*` in the rebased parameter `a'`, `c' = c - 12 r_min`,
matching `dual_spectrum.tex` line 190). -/
theorem pmix_main_2_duality (M : MixtureData) {c : ℝ}
    (hpos : 0 < c - 12 * M.rmin) (hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin) :
    0 < M.toSource.T_weak c ∧
    M.toSource.T_weak c ≤ M.toSource.T_V c ∧
    (∃ T : ℝ, 0 < T ∧ ∃ g, M.toSource.IsFeasible (c / 12) T g) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν (Ici τ)ᶜ = 0} (M.toSource.T_V c) ∧
    (thrInfS M.toSource (c / 12) ∅ = ENNReal.ofReal (M.toSource.T_V c) ∧
      Tendsto (fun N => thrNS M.toSource (c / 12) ∅ N) atTop
        (𝓝 (ENNReal.ofReal (M.toSource.T_V c))) ∧
      (⨅ P : ℕ, thrNS M.toSource (c / 12) ∅ (2 * P + 1)) =
        ENNReal.ofReal (M.toSource.T_V c)) ∧
    ∃ gs : ℝ → ℝ,
      (TestClass M.toSource (c / 12) gs ∧ M.toSource.cardyNorm (c / 12) gs = 1 ∧
        M.toSource.gVac (c / 12) gs = 0 ∧ (∀ t, M.toSource.T_V c ≤ t → 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs) openStrip) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (Ici (M.toSource.T_V c))ᶜ = 0 →
          (∀ᵐ t ∂meas.ν, M.toSource.T_V c ≤ t ∧ gs t = 0) ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {M.toSource.T_V c} := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  let C : CommonSource :=
    { src := M.rebase.toSource
      F := M.rebase.floorData i₀
      a₀ := (c - 12 * M.rmin) / 12
      at_ := fun {a} ha => M.rebase.floorAt hi₀ (by linarith) (by linarith) }
  have hc' : 12 * C.a₀ ≤ c - 12 * M.rmin := by dsimp [C]; linarith
  obtain ⟨B⟩ := pmix_duality_common C hc'
  have hTw : M.rebase.toSource.T_weak (c - 12 * M.rmin) = M.toSource.T_weak c := M.rebase_T_weak c
  have hTV : M.rebase.toSource.T_V (c - 12 * M.rmin) = M.toSource.T_V c := M.rebase_T_V c
  obtain ⟨T, hT, g, hg⟩ := B.feasible_nonempty
  have hg' : M.toSource.IsFeasible (c / 12) T g := by
    change M.rebase.toSource.IsFeasible ((c - 12 * M.rmin) / 12) T g at hg
    rw [M.rebase_charge c] at hg
    exact M.rebase_isFeasible_iff.1 hg
  have hF := pmix_main_2_compact_F M hpos hS isCompact_empty (empty_subset _)
  dsimp only at hF
  rw [constrainedThresholdS_empty] at hF
  simp only [empty_union, mem_Ici] at hF
  obtain ⟨-, hmax, hlp, gs, ⟨htc, hM, hvac, hnn, hne, han, hz, hdiff⟩, -, -, hmeas⟩ := hF
  exact ⟨hTw ▸ B.T_weak_pos, by rw [← hTw, ← hTV]; exact B.T_weak_le_T_V,
    ⟨T, hT, g, hg'⟩, hmax, hlp, gs, ⟨htc, hM, hvac, hnn, hne, han, hz, hdiff⟩, hmeas⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_duality

/-- **`pmix:main` (2), weak equals strict threshold for all large `n`** (`T_weak,mix(n) = T_mix(n)`, the
`pmix:main-dual` display, weak-infimum part). Proved from the common-source statement `src_T_weak_eq_T_V` for the
rebased mixture, transported back by `rebase_T_weak` and `rebase_T_V` (the thresholds are invariant under
`pmix:rebase`). -/
theorem pmix_main_2_weak_eq (M : MixtureData) :
    ∀ᶠ c : ℝ in atTop, M.toSource.T_weak c = M.toSource.T_V c := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have h := (tendsto_sub_const_atTop (12 * M.rmin)).eventually
    (src_T_weak_eq_T_V (M.rebase.commonSource hi₀))
  filter_upwards [h] with c hc
  rw [← M.rebase_T_weak c, ← M.rebase_T_V c]
  exact hc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_weak_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_weak_eq

/-- **`pmix:main` (2) / `int:obstr`(a), complete fixed-charge integer attainment and primal
non-integer-atom dichotomy** (`integrality.tex` lines 592–598) for a positive finite mixture `M` on
`F ∪ [τ, ∞)` (`F ⊂ (0, ∞)` compact, `0 < a'`, `S'_max ≤ a'`): combines `int_obstr_a_mixture` with the
primal-atomicity criterion `int_obstr_a_primal_mixture` (`Δ_best^ℤ < Δ_best^ℝ` iff every attaining real
mixed crossing measure has an atom of non-integer weight). Note: `int:obstr`(b) (`integrality.tex`
line 599) concerns 2D spin-resolving cones `Ω ⊂ [-B, ∞)^2`, not mixtures. -/
theorem pmix_main_2_integer (M : MixtureData) {c : ℝ}
    (hpos : 0 < c - 12 * M.rmin) (hS : 12 * M.rebase.Smax ≤ c - 12 * M.rmin)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    (hneZ : (constrainedIntGapsS M.toSource c F).Nonempty) :
    (0 < constrainedIntThresholdS M.toSource c F ∧
      constrainedIntThresholdS M.toSource c F ≤ constrainedThresholdS M.toSource c F ∧
      0 < M.toSource.T_V c) ∧
    IsGreatest (constrainedIntGapsS M.toSource c F) (constrainedIntThresholdS M.toSource c F) ∧
    ((constrainedDeltaBestIntS M.toSource c F = constrainedDeltaBestS M.toSource c F) ↔
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource c F))ᶜ = 0 ∧
        IsIntegerCounting meas.ν) ∧
    ((constrainedDeltaBestIntS M.toSource c F < constrainedDeltaBestS M.toSource c F) ↔
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (F ∪ Ici (constrainedThresholdS M.toSource c F))ᶜ = 0 →
        ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n) := by
  obtain ⟨h1, h2, h3, -⟩ := int_obstr_a_mixture M hpos hS hFc hF hneZ
  obtain ⟨-, h4⟩ := int_obstr_a_primal_mixture M hpos hS hFc hF hneZ
  exact ⟨h1, h2, h3, h4⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_2_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_2_integer

/-! ### Theorem PM (3): rigidity and clusters (rebased chart) -/

/-- **`pmix:main` (3), vague limit of near-optimal mixed crossing measures** (paper: `mu_nu_j -> mu_A` vaguely for
`tau_j >= T_*(n_j) - o(n_j^{1/3})`). Lean form, in the **rebased chart** `(M.rebase.toSource, c - 12 r_min)`:
for charges `c_j -> oo` and mixed crossing measures `nu_j` at `c_j/12` with
`nu_j((T_mix(c_j) - eta_j, oo)^c) = 0`, `eta_j = o(c_j^{1/3})`, the pushforwards of `nu_j` converge vaguely to
`airyMeasure`. The original-chart statement is not composed here (`pmix:rebase` (c), `rebase_vague_iff`).
Lean: `mixture_near_opt_isVagueLimit`. -/
theorem pmix_main_3_vague (M : MixtureData) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    IsVagueLimit atTop
      (fun n => spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)) airyMeasure :=
  mixture_near_opt_isVagueLimit M hc hη_o hν

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_3_vague' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_3_vague

/-- **`pmix:main` (3), first Airy node carries mass `Ai'(a_1)^{-2}` in a fixed window** (rebased chart, same
hypotheses as `pmix_main_3_vague`, window radius `0 < r < |a_1 - a_2|`, open and closed window). Lean:
`mixture_near_opt_first_node_mass`. This is the first-cluster part of (3); "no escaping pairing mass" is not stated. -/
theorem pmix_main_3_first_node_mass (M : MixtureData) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun n => (spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)
        (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)
        (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) :=
  mixture_near_opt_first_node_mass M hc hη_o hν hr hr_sep

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_3_first_node_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_3_first_node_mass

/-- **`pmix:main` (3), first-cluster window mass asymptotic for attaining (and near-attaining) measures**
(`dsl:d1-asym` / `dsl:near-opt-mass` for mixtures, rebased-free original parameter). For `0 < r < |a_1 - a_2|` and
`gamma > 2 pi r / (3 beta)`, with `0 <= eta_n <= exp(-gamma c_n^{1/3})`, the normalised mass of the window
`|u_n(t) - a_1| < r` is asymptotically `1` times the prefactor
`2 sqrt(xi_*) (2 xi_*)^{w-1} A(xi_*) / (sqrt 3 beta Ai'(a_1)^2) n^{-1/6} exp[(2/3) arsinh(1) n + (2 pi |a_1|/(3 beta)) n^{1/3}
+ (pi/xi_*)(T_mix(n) - T_*(n))]`. Attaining measures are the case `eta = 0` (support in `Ici T_V`).
Lean: `sr_single_level_mixture_asym`. Differences from the TeX display `dsl:d1-asym`: the TeX states the atomic weight
`d_1(nu_*)` of the first atom, which equals this window mass only once each cluster is a single atom (not packaged); the
TeX's `b_n = T_mix - T_*` in the exponent is `T_V - TStar` here. -/
theorem pmix_main_3_first_atom_window (M : MixtureData) {r γ : ℝ}
    (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = m.ν ∧ m.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
        (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
          (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
            (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
      atTop (𝓝 1) :=
  sr_single_level_mixture_asym M hr hr_sep hγ hc hη ν hν

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_3_first_atom_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_3_first_atom_window

/-! ### Theorem PM (5): intrinsic Hermite--Biehler thresholds -/

/-- **`pmix:main` (5), threshold** for a strict Hermite--Biehler datum `D` (its terminal zero `D.tm` is `z_{m_0}`)
and prescribed sites `F` with `o(n^{1/3})` offsets: for every `eps > 0`, eventually
`xi_bar n - c_* z_{m_0} n^{1/3} - eps n^{1/3} <= B_n <= xi_bar n - c_* z_{m_0} n^{1/3} + eps n^{1/3}`, where
`B_n = M.hbB D F n` is the terminal threshold. This is `B_n = xi_bar n - c_* z_{m_0} n^{1/3} + o(n^{1/3})`.
Lean: `mix_hb_threshold` (through `pmix:rebase`). -/
theorem pmix_main_5_threshold (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ M.hbB D F c ∧
      M.hbB D F c ≤ levelTime (-cStar * D.tm + ε) c :=
  mix_hb_threshold M D F hε

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_5_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_5_threshold

/-- **`pmix:main` (5), bounded-offset lower bound** (paper: `B_n >= xi_bar n - c_* z_{m_0} n^{1/3} - D_-` for offsets
`|r_{j,n}| <= R_off`). Lean form: there are `C_star, D_minus` such that for `c >= C_star`, every threshold `T` and
every weakly feasible test `g` of the mixture at `c/12` that is nonnegative at the prescribed points `t_s` (with
`|t_s - (xi_bar c - c_* c^{1/3} s)| <= R_off`) satisfies `T >= xi_bar c - c_* z_{m_0} c^{1/3} - D_minus`. Lean:
`ftlfw_hb_mixture`. Two differences from the TeX: the bound is stated for every such `T` rather than for `B_n` by name
(the identification of `hbB` with such a `T` is not stated here), and the vacuum slack `C_vac > 0` is not covered. -/
theorem pmix_main_5_offset_lower (M : MixtureData) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c : ℝ, C_star ≤ c → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      M.toSource.IsWeaklyFeasible (c / 12) T g →
      xiBar * c + cStar * |D.tm| * c ^ (1 / 3 : ℝ) - D_minus ≤ T :=
  ftlfw_hb_mixture M D hR_off

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_5_offset_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_5_offset_lower

/-- **`pmix:main` (5), constrained weak infimum is attained at `B_n`**: eventually, `B_n = M.hbB D F c` is the least
`tau` for which some test `g` in the mixture test class at `c/12` is nonzero, nonnegative on the prescribed sites and on
`[tau, oo)`, with `g_vac >= 0`. Lean: `int_hb_reserve_weak_mixture`. The paper's "equals the infinite-order LP limit and
the constrained weak infimum" is only the weak-infimum part here. -/
theorem pmix_main_5_weak_inf (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g}
      (M.hbB D F c) :=
  int_hb_reserve_weak_mixture M D F

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_weak_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_weak_mixture

/-- **`pmix:main` (5), constrained linear reserve below `B_n`** (`int:hb-reserve` for mixtures; Lean form): for
`0 < eps < 1` and `H = o(c^{1/3})`, eventually every `eta` with `0 < eta <= H(c)` and every test `g` that is nonnegative
on the prescribed sites and on `[B_n - eta, oo)` satisfies `(1 - eps) kappa c^{-1/3} eta g_norm <= int g V`. The TeX display
`int:hb-reserve` was not compared line by line with this statement. Lean: `int_hb_reserve_lower_mixture`. -/
theorem pmix_main_5_reserve (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass M.toSource (c / 12) g →
      (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
      (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) →
      (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * M.toSource.cardyNorm (c / 12) g ≤
        ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t :=
  int_hb_reserve_lower_mixture M D F hε0 hε1 hHo

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_reserve_lower_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_reserve_lower_mixture

/-- **`pmix:main` (5), occupancy** (paper: along any mixed crossing measures on the prescribed sites together with
`[tau_n, oo)` with `tau_n >= B_n - o(n^{1/3})`, every prescribed site carries positive mass for large `n`). Lean form
through the sequence structure `MixHBSequence` (and its
`s_asymp` field the prescribed-site asymptotics). Its `tau_lower` field gives `tau_n >= xi_bar n - c_* z_{m_0} n^{1/3} - o(n^{1/3})`,
which is `B_n - o(n^{1/3})` by `pmix_main_5_threshold`. Lean: `mix_hb_occupancy`. The vague limit to `sum_j omega_j delta_{z_j}` in the
paper's same clause is not packaged. -/
theorem pmix_main_5_occupancy (M : MixtureData) (D : ShellHBData) (S : MixHBSequence M D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} :=
  mix_hb_occupancy M D S hz hzt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_5_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_5_occupancy

/-- **`pmix:main` (5), integer threshold and gap** (`int:hb-integer`, mixture form; the exponent in the TeX is
`exp[-L(xi_*) n + O(n^{2/3})]`): for each strict HB datum and prescribed sites, eventually the integer optimum is
attained at the integer threshold `B_n^Z`, and `0 <= B_n - B_n^Z <= exp(-L n + C_1 n^{2/3})`. Lean:
`int_hb_integer_gap_mixture`. -/
theorem pmix_main_5_integer_gap (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (constrainedIntGapsS M.toSource c (hbSiteSet D (F.s c))) (M.hbIntThreshold D F c) ∧
      0 ≤ M.hbB D F c - M.hbIntThreshold D F c ∧
      M.hbB D F c - M.hbIntThreshold D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) :=
  int_hb_integer_gap_mixture M D F

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_gap_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_gap_mixture

/-! ### Corollary PM-S (`pmix:dominated`): Laplace-positive `lambda`, `n' = n` -/

/-- **`pmix:dominated` (b), two-sided `O(1)` law** for the common source of a measure source `src` with
`0 < src.zeroMass` and `0 < src.ampl x` for `x > 0`. Lean: `pmix_o1_common` for `CommonSource.ofCriterion`. -/
theorem pmix_dominated_o1 (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ ∀ {c : ℝ}, c₁ ≤ c →
      TStar c - D_m ≤ src.T_weak c ∧ src.T_weak c ≤ src.T_V c ∧ src.T_V c ≤ TStar c + D_p := by
  obtain ⟨c₁, D_m, D_p, hDm, hDp, -, h⟩ := pmix_o1_common (CommonSource.ofCriterion src hZ hA)
  exact ⟨c₁, D_m, D_p, hDm, hDp, fun {c} hc => ⟨(h hc).1, (h hc).2.1, (h hc).2.2.1⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_o1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_o1

/-- **`pmix:dominated` (a, b), strong duality and attainment** for the common source of `src`: for every charge above
the source's charge bound, the duality bundle (strong duality, primal and LP limits, attainment) holds. Lean:
`pmix_duality_common`. The test-class identity and axioms (a) of the Corollary are not restated here. -/
theorem pmix_dominated_duality (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ a₀ : ℝ, ∀ {cTilde : ℝ}, 12 * a₀ ≤ cTilde →
      Nonempty (DualityBundleS (CommonSource.ofCriterion src hZ hA) cTilde) := by
  refine ⟨(CommonSource.ofCriterion src hZ hA).a₀, fun {cTilde} hc => ?_⟩
  exact pmix_duality_common (CommonSource.ofCriterion src hZ hA) hc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_duality

/-- **`pmix:dominated` (c), unconditional rigidity at the canonical level** (`pmix:rigidity` (a) for the common source of
`src`): for every sufficiently large `c_j -> oo` there is an optimal crossing sequence whose gaps are `T_V(c_j)`, with both
`Sigma_0` and `Sigma` conclusions (vague limit to the Airy measure, no escaping mass). Lean: `src_sigma_unconditional`. -/
theorem pmix_dominated_rigidity (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ c₀ : ℝ, 12 * (CommonSource.ofCriterion src hZ hA).a₀ ≤ c₀ ∧
      ∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop → (∀ j, c₀ ≤ cSeq j) →
        ∃ S : SourceCrossingSequence (CommonSource.ofCriterion src hZ hA), S.c = cSeq ∧
          (∀ j, S.τ j = src.T_V (cSeq j)) ∧
          (∀ j, ∀ ε : ℝ, 0 < ε → 0 < (S.meas j).ν (Iio (S.τ j + ε))) ∧
          SigmaZeroConclusion S.c S.τ S.μS ∧ SigmaConclusion S.μS :=
  src_sigma_unconditional (CommonSource.ofCriterion src hZ hA)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_rigidity

/-- **`pmix:dominated` (c), all fixed Hermite--Biehler levels** (threshold, reserve, clusters and rigidity conclusions of
`gt:hb` for the common source of `src`, at every strict datum `D` and prescribed sites `F`). Lean: `gt_hb_levels`. -/
theorem pmix_dominated_hb_levels (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (F : HBSiteFamily D) :
    HBLevelStatement (CommonSource.ofCriterion src hZ hA) D F :=
  gt_hb_levels _ D F

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_hb_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_hb_levels

/-- **`pmix:dominated` (c), threshold** (`B_n = xi_bar n - c_* z_{m_0} n^{1/3} + o(n^{1/3})`). Lean: `dominated_hb_threshold`. -/
theorem pmix_dominated_threshold (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ constrainedThresholdS src c (hbSiteSet D (F.s c)) ∧
      constrainedThresholdS src c (hbSiteSet D (F.s c)) ≤ levelTime (-cStar * D.tm + ε) c :=
  dominated_hb_threshold src hZ hA D F hε

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_threshold

/-- **`pmix:dominated` (c), occupancy** (every prescribed site carries positive mass along a `DomHBSequence`).
Lean: `dominated_hb_occupancy`. -/
theorem pmix_dominated_occupancy (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (S : DomHBSequence src D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} :=
  dominated_hb_occupancy src hZ hA D S hz hzt

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_occupancy

/-- **`pmix:dominated` (c), bounded-offset lower bound** (`wone:ftlfw` at every strict HB level, zero vacuum slack).
Lean: `dominated_ftlfw_hb`. -/
theorem pmix_dominated_offset_lower (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      src.IsWeaklyFeasible (c' / 12) T g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T :=
  dominated_ftlfw_hb src hZ hA D hR_off

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_offset_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_offset_lower

end FormalResearch.ModularBootstrap.Mixtures
