module

public import FormalResearch.ModularBootstrap.Mixtures.PmixMain
public import FormalResearch.ModularBootstrap.Mixtures.MixtureDualityExact
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBLevels
public import FormalResearch.ModularBootstrap.Integrality.IntMainSrc
public import FormalResearch.ModularBootstrap.Mixtures.MixtureRigidityR
public import FormalResearch.ModularBootstrap.Mixtures.MixtureOneLevelComplete
public import FormalResearch.ModularBootstrap.Mixtures.MixtureD1
public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkAssembly
public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkComplete

/-!
# Clauses (1)–(4) of Theorem PM (`pmix:main`)

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`, lines 66–105).

Defines `PmixMainClause1`..`PmixMainClause4` and their proofs `pmix_main_clause1`..`pmix_main_clause4`
for any positive finite mixture `M : MixtureData` at the original parameter `c = n`, bundling every
proved conjunct (including the unified-`C_+` positive-measure and countable/discrete level bounds
from `PmixMain.pmix_main_1_levels`, all four conjuncts of `rig_R3_mixture` with `tScale (c n - 12 *
M.rmin) (z n)` zero spacing, the attaining corollary `mix_attaining_vague_and_no_escape_orig`, all
8 conjuncts of `mix_one_level_clusters`, and all 7 conjuncts of `gt_2_4_b_nearOptimal_mixture`).
Assembled with Clause (5) in `Mixtures/PmixComplete`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal Asymptotics

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Duality FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Rigidity
open FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.LP

/-- **Theorem PM (`pmix:main`), Clause (1)**: two-sided `O(1)` law for `T_{weak,mix}` and `T_mix`,
`Δ_mix` asymptotic, unconditional `c_0^*(w, Q_i)` liminf sharpening, exact fixed-charge level bound
for every positive mixed crossing measure (`0 < a'`, `S'_max ≤ a'`), and countable/discrete-spectrum
atom corollary with unified `D_m, D_p` (`C_-, C_+`). -/
structure PmixMainClause1 (M : MixtureData) : Prop where
  two_sided : ∃ c₁ D_m D_p : ℝ, 0 ≤ D_m ∧ 0 ≤ D_p ∧ ∀ {c : ℝ}, c₁ ≤ c →
    TStar c - D_m ≤ M.toSource.T_weak c ∧ M.toSource.T_weak c ≤ M.toSource.T_V c ∧
      M.toSource.T_V c ≤ TStar c + D_p
  delta_asymp : ∃ c₁ D : ℝ, 0 ≤ D ∧ ∀ {c : ℝ}, c₁ ≤ c →
    |M.toSource.Delta_best c - (c / lambdaV + Aopt * c ^ ((1 : ℝ) / 3))| ≤ D
  liminf_sharp :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧
        M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop)
  levels_exact : ∀ {c : ℝ}, 0 < c - 12 * M.rmin → 12 * M.rebase.Smax ≤ c - 12 * M.rmin →
    ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
      0 < meas.ν (Icc 0 (M.toSource.T_V c)) ∧ 0 < meas.ν (Iic (M.toSource.T_V c)) ∧
        ∃ t ∈ meas.ν.support, 0 ≤ t ∧ t ≤ M.toSource.T_V c
  levels :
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
        ∃ t ∈ S, 0 ≤ t ∧ t ≤ M.toSource.T_V c ∧ t ≤ TStar c + D_p ∧ 0 < meas.ν {t}))

/-- Proof of `PmixMainClause1`. -/
theorem pmix_main_clause1 (M : MixtureData) : PmixMainClause1 M where
  two_sided := pmix_main_1_two_sided M
  delta_asymp := pmix_main_1_Delta M
  liminf_sharp := pmix_main_1_liminf M
  levels_exact := fun {_} hpos hS meas => pmix_main_1_levels_exact M hpos hS meas
  levels := pmix_main_1_levels M

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_clause1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_clause1

/-- **Theorem PM (`pmix:main`), Clause (2)**: fixed-charge strong duality, primal attainment, weak
extremal `g_*`, and derivative-LP limit on `F ∪ [τ, ∞)` at `0 < a'`, `S'_max ≤ a'`; large-`n`
equality chain `(pmix:main-dual)`; `int:obstr`(a) (fixed-charge and unconditional `F = ∅`);
`int:reserve`; and sharp `int:main` integer gap and first-cluster prefactor. -/
structure PmixMainClause2 (M : MixtureData) : Prop where
  duality_exact : ∀ {c : ℝ}, 0 < c - 12 * M.rmin → 12 * M.rebase.Smax ≤ c - 12 * M.rmin →
    0 < M.toSource.T_weak c ∧ M.toSource.T_weak c ≤ M.toSource.T_V c ∧
    (∃ T : ℝ, 0 < T ∧ ∃ g, M.toSource.IsFeasible (c / 12) T g) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν (Ici τ)ᶜ = 0} (M.toSource.T_V c) ∧
    (thrInfS M.toSource (c / 12) ∅ = ENNReal.ofReal (M.toSource.T_V c) ∧
      Tendsto (fun N => thrNS M.toSource (c / 12) ∅ N) atTop
        (𝓝 (ENNReal.ofReal (M.toSource.T_V c))) ∧
      (⨅ P : ℕ, thrNS M.toSource (c / 12) ∅ (2 * P + 1)) = ENNReal.ofReal (M.toSource.T_V c)) ∧
    ∃ gs : ℝ → ℝ,
      (TestClass M.toSource (c / 12) gs ∧ M.toSource.cardyNorm (c / 12) gs = 1 ∧
        M.toSource.gVac (c / 12) gs = 0 ∧ (∀ t, M.toSource.T_V c ≤ t → 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧ AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs) openStrip) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12), meas.ν (Ici (M.toSource.T_V c))ᶜ = 0 →
        (∀ᵐ t ∂meas.ν, M.toSource.T_V c ≤ t ∧ gs t = 0) ∧
        (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
        0 < meas.ν {M.toSource.T_V c}
  compact_F : ∀ {c : ℝ}, 0 < c - 12 * M.rmin → 12 * M.rebase.Smax ≤ c - 12 * M.rmin →
    ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
      let TF := constrainedThresholdS M.toSource c F
      (0 < M.toSource.T_V c ∧ M.toSource.T_V c ≤ TF ∧ (constrainedGapsS M.toSource c F).Nonempty) ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (F ∪ Ici τ)ᶜ = 0} TF ∧
      (thrInfS M.toSource (c / 12) F = ENNReal.ofReal TF ∧
        Tendsto (fun N => thrNS M.toSource (c / 12) F N) atTop (𝓝 (ENNReal.ofReal TF)) ∧
        (⨅ P : ℕ, thrNS M.toSource (c / 12) F (2 * P + 1)) = ENNReal.ofReal TF) ∧
      ∃ gs : ℝ → ℝ,
        (TestClass M.toSource (c / 12) gs ∧ M.toSource.cardyNorm (c / 12) gs = 1 ∧
          M.toSource.gVac (c / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
          (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧ AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin))) ∧
          (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
          DifferentiableOn ℂ (hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs) openStrip) ∧
        (activeSet F gs TF).Finite ∧ TF ∉ F ∧
        ∀ meas : SourceCrossingMeasure M.toSource (c / 12), meas.ν (F ∪ Ici TF)ᶜ = 0 →
          (∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧ 0 < meas.ν {TF}
  dual_chain : ∀ᶠ c : ℝ in atTop,
    0 < M.toSource.T_weak c ∧ M.toSource.T_weak c = M.toSource.T_V c ∧
    IsLeast {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
      (∀ t ≥ τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g} (M.toSource.T_V c) ∧
    thrInfS M.toSource (c / 12) ∅ = ENNReal.ofReal (M.toSource.T_V c) ∧
    Tendsto (fun N => thrNS M.toSource (c / 12) ∅ N) atTop (𝓝 (ENNReal.ofReal (M.toSource.T_V c))) ∧
    (⨅ P : ℕ, thrNS M.toSource (c / 12) ∅ (2 * P + 1)) = ENNReal.ofReal (M.toSource.T_V c) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
      meas.ν (Ici τ)ᶜ = 0} (M.toSource.T_V c)
  integer_obstr :
    (∀ {c : ℝ}, 0 < c - 12 * M.rmin → 12 * M.rebase.Smax ≤ c - 12 * M.rmin →
      ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 → (constrainedIntGapsS M.toSource c F).Nonempty →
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
            ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n)) ∧
    (∀ᶠ c : ℝ in atTop,
      0 < constrainedIntThresholdS M.toSource c ∅ ∧
      constrainedIntThresholdS M.toSource c ∅ ≤ M.toSource.T_V c ∧
      IsGreatest (constrainedIntGapsS M.toSource c ∅) (constrainedIntThresholdS M.toSource c ∅) ∧
      ((constrainedDeltaBestIntS M.toSource c ∅ = constrainedDeltaBestS M.toSource c ∅) ↔
        ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Ici (M.toSource.T_V c))ᶜ = 0 ∧ IsIntegerCounting meas.ν) ∧
      ((constrainedDeltaBestIntS M.toSource c ∅ < constrainedDeltaBestS M.toSource c ∅) ↔
        ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Ici (M.toSource.T_V c))ᶜ = 0 →
          ∃ x ∈ meas.ν.support, ∀ n : ℕ, meas.ν {x} ≠ n))
  reserve : ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {H : ℝ → ℝ},
    H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
      (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass M.toSource (c / 12) g →
        (∃ t ≥ 0, g t ≠ 0) → (∀ t, M.toSource.T_V c - η ≤ t → 0 ≤ g t) →
          (1 - ε) * kappaRes * c ^ (-(1 / 3 : ℝ)) * η * M.toSource.cardyNorm (c / 12) g ≤
            ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t) ∧
      (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c →
        ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Ici (M.toSource.T_V c - η))ᶜ = 0 ∧
            ENNReal.ofReal (2 * (1 - ε) * kappaRes * (c ^ (-(1 / 3 : ℝ)) * η)) •
              sourceRayMeasure M.toSource (c / 12) (M.toSource.T_V c - η) ≤ meas.ν) ∧
      (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ m : ℝ,
        IsGLB {s : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
          (∀ t, M.toSource.T_V c - η ≤ t → 0 ≤ g t) ∧
          s = (M.toSource.cardyNorm (c / 12) g)⁻¹ *
            ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t} m ∧
        |m - kappaRes * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)) ∧
      (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ R : ℝ,
        IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Ici (M.toSource.T_V c - η))ᶜ = 0 ∧
          ENNReal.ofReal r • sourceRayMeasure M.toSource (c / 12) (M.toSource.T_V c - η) ≤ meas.ν} R ∧
        |R - (2 * kappaRes) * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η))
  int_main_gap :
    (∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      IsGreatest (constrainedIntGapsS M.toSource c ∅) (constrainedIntThresholdS M.toSource c ∅) ∧
      0 ≤ M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ ∧
      M.toSource.T_V c - constrainedIntThresholdS M.toSource c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))) ∧
    (∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ M.toSource.Delta_best c - constrainedDeltaBestIntS M.toSource c ∅ ∧
      M.toSource.Delta_best c - constrainedDeltaBestIntS M.toSource c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3)))) ∧
    (∀ {r γ : ℝ}, 0 < r → r < |airyZero 1 - airyZero 2| → 2 * Real.pi * r / (3 * betaTip) < γ →
      ∀ {c : ℕ → ℝ}, Tendsto c atTop atTop → ∀ (ν_seq : ℕ → Measure ℝ),
        (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
          ν_seq n = meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS M.toSource (c n) ∅))ᶜ = 0) →
        Tendsto (fun n => (ν_seq n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
            (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
              (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
          atTop (𝓝 1))

/-- Proof of `PmixMainClause2`. -/
theorem pmix_main_clause2 (M : MixtureData) : PmixMainClause2 M where
  duality_exact := fun {_} hpos hS => pmix_main_2_duality M hpos hS
  compact_F := fun {_} hpos hS {_} hFc hF => pmix_main_2_compact_F M hpos hS hFc hF
  dual_chain := pmix_main_2_dual_chain M
  integer_obstr := ⟨fun {_} hpos hS {_} hFc hF hne => pmix_main_2_integer M hpos hS hFc hF hne,
    pmix_main_2_integer_uncond M⟩
  reserve := fun {_} hε0 hε1 {_} hHo => int_reserve_mixture M hε0 hε1 hHo
  int_main_gap := ⟨int_main_threshold_mixture M, int_main_gap_mixture M,
    fun {_ _} hr hsep hγ {_} hc ν hν =>
      int_optimiser_first_cluster_mixture M hr hsep hγ hc ν hν⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_clause2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_clause2

/-- **Theorem PM (`pmix:main`), Clause (3)**: qualitative Theorem R (`(R1)`–`(R3)`, including the
full real-double vs conjugate-pair dichotomy and `tScale (c n - 12 * M.rmin) (z n)` zero spacing in
both rebased and original `c^{1/3}` normalisations), original-chart near-optimal gap
`τ_j = T_*(n_j) + o(n_j^{1/3})`, vague limit to `μ_A`, local boundedness and no escaping positive
pairing mass, attaining-sequence corollary (`τ_j = T_mix(c_j)`), `pmix:D1` (`log D_1(r)`), full
`dsl:one-level-clusters` for all `K` Airy nodes (with zero multiplicities `1` and `2` stated as
analytic orders of `psiTildeSrc` in the rebased Langer chart `chartUT (c - 12 r_min)`), and
`dsl:near-opt-mass`. -/
structure PmixMainClause3 (M : MixtureData) : Prop where
  rigidity_R : ∀ {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ}, Tendsto c atTop atTop →
    (∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ M.toSource.IsWeaklyFeasible (c n / 12) T (g n)) →
    Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 Aopt) →
    let Φ := fun n (s : ℂ) => psiS (psiTildeSrc M.rebase.toSource) (c n - 12 * M.rmin) (g n) s
    (Tendsto (fun n => uAiry (c n) (leastThreshold (g n))) atTop (𝓝 (airyZero 1)) ∧
      Tendsto (fun n => -uAiry (c n) (leastThreshold (g n)) / betaTip) atTop (𝓝 s1) ∧
      TendstoLocallyUniformlyOn Φ phiStar atTop univ ∧
      Tendsto (fun n => M.toSource.gVac (c n / 12) (g n) /
        (2 * π * M.toSource.cardyNorm (c n / 12) (g n))) atTop (𝓝 0)) ∧
    (Tendsto (fun n => ∫ s : ℝ, ‖fullLineSrc M.toSource (c n) (g n) s - phiStar (s : ℂ)‖)
        atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|}, ‖fullLineSrc M.toSource (c n) (g n) s‖ < ε) ∧
    ((∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
        zeroCount (Φ n) (s1 : ℂ) r = 1 ∧ ∃ z ∈ ball (s1 : ℂ) r, Φ n z = 0 ∧ z.im = 0 ∧
          analyticOrderNatAt (Φ n) z = 1 ∧ ∀ w ∈ ball (s1 : ℂ) r, Φ n w = 0 → w = z) ∧
      (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 → ∀ᶠ n in atTop,
        zeroCount (Φ n) (sNode k : ℂ) r = 2 ∧
        ((∃ z ∈ ball (sNode k : ℂ) r, Φ n z = 0 ∧ z.im = 0 ∧
            analyticOrderNatAt (Φ n) z = 2 ∧ ∀ w ∈ ball (sNode k : ℂ) r, Φ n w = 0 → w = z) ∨
         (∃ z ∈ ball (sNode k : ℂ) r, z.im ≠ 0 ∧ Φ n z = 0 ∧
            starRingEnd ℂ z ∈ ball (sNode k : ℂ) r ∧ Φ n (starRingEnd ℂ z) = 0 ∧
            analyticOrderNatAt (Φ n) z = 1 ∧ analyticOrderNatAt (Φ n) (starRingEnd ℂ z) = 1 ∧
            ∀ w ∈ ball (sNode k : ℂ) r, Φ n w = 0 → w = z ∨ w = starRingEnd ℂ z))) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ k : ℕ, 1 ≤ k → (sNode k : ℂ) ∉ K) → ∀ᶠ n in atTop,
        ∀ z ∈ K, Φ n z ≠ 0) ∧
      (∀ k : ℕ, 2 ≤ k → ∃ r0 > 0, ∀ z : ℕ → ℂ,
        (∀ᶠ n in atTop, dist (z n) (sNode k : ℂ) ≤ r0 ∧ Φ n (z n) = 0) →
        Tendsto (fun n => (tScale (c n - 12 * M.rmin) (z n) -
            ((xiBar * (c n - 12 * M.rmin) : ℝ) : ℂ)) /
            ((((c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)) atTop
          (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ)) ∧
        Tendsto (fun n => (tScale (c n - 12 * M.rmin) (z n) - ((xiBar * c n : ℝ) : ℂ)) /
            (((c n) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) atTop
          (𝓝 ((((|airyZero k| / |airyZero 1|) * Aopt : ℝ)) : ℂ))))
  near_opt_vague_and_no_escape : ∀ {c τ η : ℕ → ℝ}, Tendsto c atTop atTop →
    Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
    ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
        ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0) →
      (∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) →
      (∀ᶠ j in atTop, τ j ≤ M.toSource.T_V (c j)) ∧
      Tendsto (fun j => (τ j - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
      Tendsto (fun j => uAiry (c j) (τ j)) atTop (𝓝 (airyZero 1)) ∧
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) airyMeasure ∧
      LocallyBounded (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) ∧
      ∀ {D : Window} (T : DesignTest (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) D)
        {ε : ℝ}, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
          ∫ u in Iio (-R), T.Ψ j u ∂(spectralMeasureSrc M.toSource (c j) (ν j)) ≤ ε
  attaining_vague_and_no_escape : ∀ {c : ℕ → ℝ}, Tendsto c atTop atTop →
    ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
        ν j = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c j)))ᶜ = 0) →
      Tendsto (fun j => (M.toSource.T_V (c j) - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
      Tendsto (fun j => uAiry (c j) (M.toSource.T_V (c j))) atTop (𝓝 (airyZero 1)) ∧
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) airyMeasure ∧
      LocallyBounded (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) ∧
      ∀ {D : Window} (T : DesignTest (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) D)
        {ε : ℝ}, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
          ∫ u in Iio (-R), T.Ψ j u ∂(spectralMeasureSrc M.toSource (c j) (ν j)) ≤ ε
  log_D1 : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
    ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
    Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
    ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
        ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) →
      ∀ᶠ n in atTop,
        0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
        |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
          2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
            (1 / 6 : ℝ) * Real.log (c n) + K
  one_level_clusters : ∀ (K : ℕ) (hK : 1 ≤ K) {R : ℝ},
    |airyZero K| < R → R < |airyZero (K + 1)| → ∀ {c : ℕ → ℝ}, Tendsto c atTop atTop →
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ k : Fin K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (airyNode k.1)) ∧
        Tendsto (fun n => (tStar k n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
          (𝓝 ((|airyNode k.1| / |airyZero 1|) * Aopt))) ∧
      (∀ hK₂ : 2 ≤ K,
        Tendsto (fun n => (tStar ⟨1, hK₂⟩ n - tStar ⟨0, hK⟩ n) / (c n) ^ ((1 : ℝ) / 3))
          atTop (𝓝 ((|airyNode 1| / |airyZero 1| - 1) * Aopt))) ∧
      (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧ tStar ⟨0, hK⟩ n = M.toSource.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R)) ∧
      (∀ᶠ n in atTop, ∀ g : ℝ → ℝ, IsSourceWeakExtremal M.toSource (c n) g →
        ∀ k : Fin K, g (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) g)
            (chartUT (c n - 12 * M.rmin) (tStar k n) : ℂ) = if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
        m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n) t| ≤ R} =
          Set.range (fun k => tStar k n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 → ∀ k : Fin K,
          |spectralWeightSrc M.toSource (c n) (tStar k n) * (m.ν {tStar k n}).toReal -
            airyNodeWeight k.1| ≤ ε) ∧
      (∀ (k : Fin K) (hk₁ : 1 ≤ k.1) (hk₂ : k.1 + 1 < K),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
          m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
          |(m.ν {tStar k n}).toReal /
              (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) *
                ((tStar ⟨k.1 + 1, hk₂⟩ n - tStar ⟨k.1 - 1, by omega⟩ n) / 2)) -
            airyNodeWeight k.1 / ((|airyNode (k.1 + 1)| - |airyNode (k.1 - 1)|) / 2)| ≤ ε) ∧
      (let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
        M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)
      (∃ D : ℝ, ∀ᶠ n in atTop, |M.toSource.T_V (c n) - TStar (c n)| ≤ D) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        let b := M.toSource.T_V (c n) - TStar (c n)
        |(m.ν {tStar ⟨0, hK⟩ n}).toReal /
            (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * b)) - 1| ≤ ε)
  near_opt_first_window : ∀ {r γ : ℝ}, 0 < r → r < |airyZero 1 - airyZero 2| →
    2 * Real.pi * r / (3 * betaTip) < γ → ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
    (∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) →
    ∀ (ν : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure M.toSource (c n / 12),
        ν n = m.ν ∧ m.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) →
      Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
          (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.w - 1) * M.toSource.ampl xiStar /
            (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
              (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))))
        atTop (𝓝 1)

/-- Proof of `PmixMainClause3`. -/
theorem pmix_main_clause3 (M : MixtureData) : PmixMainClause3 M where
  rigidity_R := fun {_ _} hc hwf hAtt =>
    ⟨rig_R1_mixture M hc hwf hAtt, rig_R2_full_mixture M hc hwf hAtt,
      rig_R3_mixture M hc hwf hAtt⟩
  near_opt_vague_and_no_escape := fun {_ _ _} hc hη {_} hν hτ =>
    let hv := mix_near_opt_gap_and_vague_orig M hc hη hν hτ
    ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2,
      mix_near_opt_locallyBounded_orig M hc hη hν hτ,
      fun {_} T {_} hε => mix_near_opt_no_escape_orig M hc hη hν hτ T hε⟩
  attaining_vague_and_no_escape := fun {_} hc {_} hν =>
    mix_attaining_vague_and_no_escape_orig M hc hν
  log_D1 := pmix_D1 M
  one_level_clusters := fun K hK {_} hlo hhi {_} hc => mix_one_level_clusters M K hK hlo hhi hc
  near_opt_first_window := fun {_ _} hr hsep hγ {_ _} hc hη ν hν =>
    sr_single_level_mixture_asym M hr hsep hγ hc hη ν hν

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_clause3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_clause3

/-- **Theorem PM (`pmix:main`), Clause (4)**: two-level Clark boundary (`gt:2.4`, `gt:2.5`,
`gt:2.6`, including all 7 near-optimal cluster conjuncts in `t`- and `u`-windows) for
`M : MixtureData` in the original parameter `c = n`. -/
structure PmixMainClause4 (M : MixtureData) : Prop where
  clark_compact_J : ∀ {R_off : ℝ}, 0 ≤ R_off → ∀ {J : Set ℝ}, IsCompact J → J ⊆ Iio Aopt →
    (∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c : ℝ, c₂ ≤ c → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star A₁ * c ^ (1 / 3 : ℝ) - D₂ ≤ T₂) ∧
    (∀ A₁ ∈ J, ∀ t₁ : ℝ → ℝ,
      (∀ᶠ c : ℝ in atTop, |t₁ c - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off) →
      (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
        (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
          ¬ meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0) ∧
        ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12)
          ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ))) g) ∧
      (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
        ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧ 0 < meas.ν {t₁ c})) ∧
    (∀ A₁ ∈ J, ∀ S : MixTwoLevelSequence M A₁,
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν)
        (clarkMeasure (clarkAngle (-A₁ / cStar))))
  clark_a_full : ∀ {A₁ : ℝ}, A₁ < Aopt → ∀ (t₁ : ℝ → ℝ),
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop, |t₁ c - levelTime A₁ c| ≤ ε * c ^ ((1 : ℝ) / 3)) →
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
        ¬ meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0)
  clark_b_nearOptimal : ∀ {A₁ : ℝ}, A₁ < Aopt → ∀ {c t₁ τ : ℕ → ℝ}, Tendsto c atTop atTop →
    ∀ (meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12)),
      (∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        constrainedThresholdS M.toSource (c j) {t₁ j} - ε * (c j) ^ ((1 : ℝ) / 3) ≤ τ j) →
      let α := clarkAngle (-A₁ / cStar)
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (meas j).ν)
        (clarkMeasure α) ∧
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (meas j).ν
        {uAiry (c j) (t₁ j)}).toReal) atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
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
          (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0))

/-- Proof of `PmixMainClause4`. -/
theorem pmix_main_clause4 (M : MixtureData) : PmixMainClause4 M where
  clark_compact_J := fun {_} hR {_} hJ hJsub => pmix_main_4_full M hR hJ hJsub
  clark_a_full := fun {_} hA₁ t₁ ht₁ => gt_2_4_a_mixture_full M hA₁ t₁ ht₁
  clark_b_nearOptimal := fun {_} hA₁ {_ _ _} hc meas hsupp ht₁ hnear =>
    gt_2_4_b_nearOptimal_mixture M hA₁ hc meas hsupp ht₁ hnear

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_clause4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_clause4

end FormalResearch.ModularBootstrap.Mixtures
