module

public import FormalResearch.ModularBootstrap.Mixtures.PmixMain
public import FormalResearch.ModularBootstrap.Mixtures.HBTheorem
public import FormalResearch.ModularBootstrap.Mixtures.HBTheoremSeq
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBExclusion
public import FormalResearch.ModularBootstrap.Mixtures.MixtureSpectralVague
public import FormalResearch.ModularBootstrap.Duality.Primal.PrimalFull
public import FormalResearch.ModularBootstrap.Integrality.HBReserveMixture
public import FormalResearch.ModularBootstrap.Integrality.HBReserveAiry

/-!
# Theorem PM (`pmix:main`), clause (5), per-`B_n` Hermite--Biehler level package for positive mixtures

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`) clause (5) and
Theorem PM.12 (`pmix:rigidity`) (c), together with `CFT/modular_bootstrap/paper/virasoro_two_level.tex`,
Theorem HB (`gt:hb`) (2), and `CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-2 (`int:reserve`).

Transports the per-`B` package `HBLevelStatement` / `gt_hb_levels` (`Mixtures/HBTheorem`) from
`CommonSource` to an arbitrary (un-rebased) positive finite mixture `M : MixtureData` at the original
charge `c = n`, via `pmix:rebase` (`MixtureData.rebase`, `c' = c - 12 r_min`, using the LP-threshold
rebase invariance `MixtureData.rebase_oddFeasibleS_iff`, `rebase_thrNS`, `rebase_thrInfS` from
`Mixtures/PmixMain`):

* `mix_hb_attained`: attainment of `B_n = M.hbB D F c` by a mixed crossing measure on
  `{s_{j,n}} ∪ [B_n, ∞)`, positivity `0 < B_n`, exclusion above `B_n`, and first support point at `B_n`.
* `mix_hb_primal`: common real-analytic weak extremal `g_*` at `B_n` (real-analytic on `(-a', ∞)`,
  `a' = c/12 - r_min`, matching `dual_spectrum.tex` line 190), complementary slackness, locally finite
  atomicity, and positive atom at `B_n` (`ds:primal` via `theorem_primal_full_mixture`).
* `mix_hb_lp_limit`: equality of `B_n` with the infinite-order constrained derivative LP limit
  `thrInfS` and `lim_N thrNS` (`ds:LP` via `src_hb_lp_limit`).
* `mix_hb_lower_bdd`: bounded-offset lower bound stated directly for `B_n = M.hbB D F c`
  (`pmix:main-hb`, uniform in `F`, closing the gap where `ftlfw_hb_mixture` bounded only test thresholds).
* `MixHBLevelStatement` and `mix_hb_levels`: the 7-conjunct mixture analogue of `HBLevelStatement` and
  `gt_hb_levels` (differing from `HBLevelStatement` in conjunct 2, which states explicit
  `AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin)))` and `hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs`
  in the rebased parameter rather than `HBLevelStatement`'s existential `∃ G`).
* `mix_hb_vagueLimit_of_B`, `mix_hb_occupancy_of_B`: vague limit `μ_{ν_j} → Σ_k ω_k δ_{z_k}` (original
  chart) and prescribed-site occupancy under the paper's literal gap hypothesis `τ_j ≥ B_{n_j} - o(n_j^{1/3})`.
* `int_reserve_mixture`: canonical (`m_0 = 1`, `D = ShellHBData.airy`) linear reserve (`int:reserve`)
  for positive finite mixtures, with constants `κ_*^{res} = kappaRes` and `2 κ_*^{res}`.

All results are proved by rebase transport from the `CommonSource` theorems; no new analysis is added.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.LP FormalResearch.ModularBootstrap.Integrality
  FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Canonical Airy-level threshold specialization -/

namespace MixtureData

variable (M : MixtureData)

/-- At the canonical Airy level `ShellHBData.airy` (`m_0 = 1`), `M.hbB = M.toSource.T_V`. -/
lemma hbB_airy (F : HBSiteFamily ShellHBData.airy) (c : ℝ) :
    M.hbB ShellHBData.airy F c = M.toSource.T_V c := by
  unfold hbB
  rw [hbSiteSet_airy, constrainedThresholdS_empty]

end MixtureData

/-! ### `pmix:main` (5), attainment, primal weak extremal, LP limit, and bounded-offset lower bound for `B_n` -/

/-- **`pmix:main` (5) / `pmix:rigidity` (c), attainment, exclusion, and first support point for `B_n`**,
positive finite mixtures in the original parameter `c = n`. For all large `c`: `0 < B_n`, `B_n` is attained
by a mixed crossing measure on `{s_{j,n}} ∪ [B_n, ∞)`, every `τ > B_n` carries no mixed crossing measure and
admits a strictly feasible test, and every attaining measure charges `[B_n, B_n + η)` for every `η > 0`.
Proof: rebase transport of `src_hb_attained`. -/
theorem mix_hb_attained (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, 0 < M.hbB D F c ∧
      (∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c))ᶜ = 0) ∧
      (∀ τ : ℝ, M.hbB D F c < τ →
        (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
          ¬ meas.ν (hbSiteSet D (F.s c) ∪ Ici τ)ᶜ = 0) ∧
        ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12) (hbSiteSet D (F.s c) ∪ Ici τ) g) ∧
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c))ᶜ = 0 →
        ∀ η : ℝ, 0 < η → meas.ν (Ico (M.hbB D F c) (M.hbB D F c + η)) ≠ 0) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have h := src_hb_attained (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h] with c hc
  rw [M.hbB_rebase hi₀ D F c, HBSiteFamily.rebase_s_sub] at hc
  obtain ⟨hpos, ⟨meas, hmeas⟩, hgr, hfirst⟩ := hc
  refine ⟨hpos, ⟨M.crossingUnrebaseAt meas, hmeas⟩, fun τ hτ => ?_,
    fun meas hν η hη => hfirst (M.crossingRebaseAt meas) hν η hη⟩
  obtain ⟨hnone, g, hg⟩ := hgr τ hτ
  refine ⟨fun meas hν => hnone (M.crossingRebaseAt meas) hν, g, ?_⟩
  have hg' : M.rebase.toSource.IsFeasibleOn (c / 12 - M.rmin) (hbSiteSet D (F.s c) ∪ Ici τ) g := by
    rw [← M.rebase_charge c]; exact hg
  exact M.rebase_isFeasibleOn_iff.1 hg'

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_attained

/-- **`pmix:main` (5) / `ds:primal` at prescribed Hermite--Biehler sites**, positive finite mixtures in the
original parameter `c = n` (with real-analyticity and strip continuation in the rebased parameter
`a' = c/12 - r_min`, `c' = c - 12 r_min`, matching `dual_spectrum.tex` line 190). For all large `c`, there
exists a common nonzero weak extremal `g_*` with `M_mix[g_*] = 1`, `g_{*,vac,mix} = 0`, `g_* ≥ 0` on
`{s_{j,n}} ∪ [B_n, ∞)`, real-analytic on `(-a', ∞)`, locally finite zeros, and holomorphic strip
continuation, such that every attaining mixed crossing measure lives on `{g_* = 0}`, is locally finite
atomic, and carries positive mass at `B_n`. Proof: `theorem_primal_full_mixture`. -/
theorem mix_hb_primal (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, ∃ gs : ℝ → ℝ,
      (TestClass M.toSource (c / 12) gs ∧ M.toSource.cardyNorm (c / 12) gs = 1 ∧
        M.toSource.gVac (c / 12) gs = 0 ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c), 0 ≤ gs t) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧ (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin))) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs) openStrip) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c))ᶜ = 0 →
          (∀ᵐ t ∂meas.ν, t ∈ hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c) ∧ gs t = 0) ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {M.hbB D F c} := by
  filter_upwards [F.eventually_pos, eventually_ge_atTop M.chargeBound] with c hpos hcb
  have hXc : IsCompact (hbSiteSet D (F.s c)) := (hbSiteSet_finite D (F.s c)).isCompact
  have hXpos : hbSiteSet D (F.s c) ⊆ Ioi 0 := by
    rintro t ⟨z, hz, rfl⟩
    exact hpos z hz.1 hz.2
  have hc'pos : 0 < c - 12 * M.rmin := M.rebase_charge_pos hcb
  have hc'S : 12 * M.rebase.Smax ≤ c - 12 * M.rmin := by
    have h1 : M.rebase.Smax ≤ max M.rebase.Smax 1 := le_max_left _ _
    unfold MixtureData.chargeBound at hcb
    linarith
  obtain ⟨-, ⟨gs, ⟨htc, hM, hvac, hnn, hne, han, hzero, hdiff⟩, ⟨hae, -, -, -⟩, ⟨-, hatom⟩, -⟩, -⟩ :=
    theorem_primal_full_mixture M hc'pos hc'S hXc hXpos
  exact ⟨gs, ⟨htc, hM, hvac, hnn, hzero, hne, han, hdiff⟩,
    fun meas hν => ⟨hae meas hν, (hatom meas hν).1, (hatom meas hν).2⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_primal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_primal

/-- **`pmix:main` (5) / `ds:LP`, infinite-order constrained derivative LP limit at prescribed Hermite--Biehler
sites**, positive finite mixtures in the original parameter `c = n`: for all large `c`,
`T_F^{[∞]} = lim_N T_F^{[N]} = B_n = M.hbB D F c`. Proof: rebase transport of `src_hb_lp_limit` using
`rebase_thrInfS`, `rebase_thrNS`, and `hbB_rebase`. -/
theorem mix_hb_lp_limit (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop,
      thrInfS M.toSource (c / 12) (hbSiteSet D (F.s c)) = ENNReal.ofReal (M.hbB D F c) ∧
      Tendsto (fun N : ℕ => thrNS M.toSource (c / 12) (hbSiteSet D (F.s c)) N) atTop
        (𝓝 (ENNReal.ofReal (M.hbB D F c))) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have h := src_hb_lp_limit (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h] with c hc
  rw [M.hbB_rebase hi₀ D F c, HBSiteFamily.rebase_s_sub] at hc
  change thrInfS M.rebase.toSource ((c - 12 * M.rmin) / 12) (hbSiteSet D (F.s c)) =
      ENNReal.ofReal (M.hbB D F c) ∧
    Tendsto (fun N : ℕ => thrNS M.rebase.toSource ((c - 12 * M.rmin) / 12)
      (hbSiteSet D (F.s c)) N) atTop (𝓝 (ENNReal.ofReal (M.hbB D F c))) at hc
  simpa only [M.rebase_thrInfS, M.rebase_thrNS] using hc

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_lp_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_lp_limit

/-- **`pmix:main` (5), bounded-offset lower bound stated directly for `B_n = M.hbB D F c`** (`pmix:main-hb`,
`wone:ftlfw`): for `R_off ≥ 0` there exists `D_-` (depending only on `M`, `D`, `R_off`, independent of `F`)
such that for every prescribed site family `F` with bounded offsets
`|F.s c z - (ξ̄ c - c_* z c^{1/3})| ≤ R_off`, eventually `ξ̄ c - c_* z_{m_0} c^{1/3} - D_- ≤ B_n`.
Proof: `ftlfw_hb_mixture` combined with the strictly feasible exclusion test above `B_n` from
`mix_hb_exclusion`, matching `src_hb_lower_bdd`. -/
theorem mix_hb_lower_bdd (M : MixtureData) (D : ShellHBData) {R_off : ℝ} (hR : 0 ≤ R_off) :
    ∃ D_minus : ℝ, ∀ F : HBSiteFamily D,
      (∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → |F.s c z - levelTime (-cStar * z) c| ≤ R_off) →
      ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm) c - D_minus ≤ M.hbB D F c := by
  obtain ⟨C₁, D₁, hft⟩ := ftlfw_hb_mixture M D hR
  refine ⟨D₁, fun F hoff => ?_⟩
  filter_upwards [hoff, mix_hb_exclusion M D F, eventually_ge_atTop C₁] with c hoffc hexcl hc
  by_contra hlt
  push Not at hlt
  set τ : ℝ := (M.hbB D F c + (levelTime (-cStar * D.tm) c - D₁)) / 2 with hτ
  have hBτ : M.hbB D F c < τ := by rw [hτ]; linarith
  have hτL : τ < levelTime (-cStar * D.tm) c - D₁ := by rw [hτ]; linarith
  obtain ⟨g, hg⟩ := (hexcl τ hBτ).2
  have hweak := isWeaklyFeasible_of_isFeasibleOn M.toSource hg
  have h := hft c hc τ g (fun z => F.s c z) (fun z hz => by
      have hz' := Finset.mem_erase.1 hz
      refine ⟨?_, hg.2.2 _ (Or.inl ⟨z, ⟨hz'.2, hz'.1⟩, rfl⟩)⟩
      have := hoffc z hz'.2 hz'.1
      have e : levelTime (-cStar * z) c = xiBar * c - cStar * c ^ (1 / 3 : ℝ) * z := by
        unfold levelTime; ring
      rwa [e] at this) hweak
  have e2 : xiBar * c + cStar * |D.tm| * c ^ (1 / 3 : ℝ) = levelTime (-cStar * D.tm) c := by
    have : D.tm < 0 := lt_of_le_of_lt D.tm_le_airyZero_one (airyZero_neg 1)
    unfold levelTime
    rw [abs_of_neg this]; ring
  rw [e2] at h
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_lower_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_lower_bdd

/-! ### Complete per-`B_n` level statement for positive finite mixtures (`HBLevelStatement` mixture form) -/

/-- **Complete per-`B_n` clauses of `pmix:main` (5) / `gt:hb` (2) for a positive finite mixture `M`** at a
strict Hermite--Biehler datum `D` and prescribed sites `F`, in the original parameter `c = n` (`B_n = M.hbB D F c`).
Parallels the 7 conjuncts of `HBLevelStatement` (`Mixtures/HBTheorem`), except that conjunct 2 states explicit
real-analyticity `AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin)))` and strip continuation via
`hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs` in the rebased parameter (`dual_spectrum.tex` line 190)
rather than `HBLevelStatement`'s existential `∃ G` on `stripCoord c`. -/
def MixHBLevelStatement (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) : Prop :=
  (∀ᶠ c : ℝ in atTop, 0 < M.hbB D F c ∧
      (∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c))ᶜ = 0) ∧
      (∀ τ : ℝ, M.hbB D F c < τ →
        (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
          ¬ meas.ν (hbSiteSet D (F.s c) ∪ Ici τ)ᶜ = 0) ∧
        ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12) (hbSiteSet D (F.s c) ∪ Ici τ) g) ∧
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c))ᶜ = 0 →
        ∀ η : ℝ, 0 < η → meas.ν (Ico (M.hbB D F c) (M.hbB D F c + η)) ≠ 0)) ∧
  (∀ᶠ c : ℝ in atTop, ∃ gs : ℝ → ℝ,
      (TestClass M.toSource (c / 12) gs ∧ M.toSource.cardyNorm (c / 12) gs = 1 ∧
        M.toSource.gVac (c / 12) gs = 0 ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c), 0 ≤ gs t) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧ (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(c / 12 - M.rmin))) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w (c - 12 * M.rmin) gs) openStrip) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c))ᶜ = 0 →
          (∀ᵐ t ∂meas.ν, t ∈ hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c) ∧ gs t = 0) ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {M.hbB D F c}) ∧
  (∀ᶠ c : ℝ in atTop,
      thrInfS M.toSource (c / 12) (hbSiteSet D (F.s c)) = ENNReal.ofReal (M.hbB D F c) ∧
      Tendsto (fun N : ℕ => thrNS M.toSource (c / 12) (hbSiteSet D (F.s c)) N) atTop
        (𝓝 (ENNReal.ofReal (M.hbB D F c)))) ∧
  (∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g}
      (M.hbB D F c)) ∧
  (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {H : ℝ → ℝ}, H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
    (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass M.toSource (c / 12) g →
      (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
      (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) →
        (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * M.toSource.cardyNorm (c / 12) g ≤
          ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t) ∧
    (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c →
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c - η))ᶜ = 0 ∧
          ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
            sourceRayMeasure M.toSource (c / 12) (M.hbB D F c - η) ≤ meas.ν)) ∧
  (∀ {ε : ℝ}, 0 < ε → ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ M.hbB D F c ∧
      M.hbB D F c ≤ levelTime (-cStar * D.tm + ε) c) ∧
  (∀ {R_off : ℝ}, 0 ≤ R_off →
    (∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → |F.s c z - levelTime (-cStar * z) c| ≤ R_off) →
    ∃ D_minus : ℝ, ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm) c - D_minus ≤ M.hbB D F c)

/-- **`pmix:main` (5) / `gt:hb` (2), complete per-`B_n` package for every positive finite mixture `M` and
every strict Hermite--Biehler level `D`**, in the original parameter `c = n` (no extra hypotheses). -/
theorem mix_hb_levels (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    MixHBLevelStatement M D F := by
  refine ⟨mix_hb_attained M D F, mix_hb_primal M D F, mix_hb_lp_limit M D F,
    int_hb_reserve_weak_mixture M D F,
    fun {ε} hε0 hε1 {H} hH =>
      ⟨int_hb_reserve_lower_mixture M D F hε0 hε1 hH, int_hb_reserve_measure_mixture M D F hε0 hε1 hH⟩,
    fun {ε} hε => mix_hb_threshold M D F hε,
    fun {R_off} hR hoff => ?_⟩
  obtain ⟨D_minus, hD⟩ := mix_hb_lower_bdd M D hR
  exact ⟨D_minus, hD F hoff⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_levels

/-! ### `pmix:main` (5), vague limit and occupancy under `τ_j ≥ B_{n_j} - o(n_j^{1/3})` -/

/-- **`pmix:main` (5), vague limit and prescribed-site occupancy under the literal gap hypothesis
`τ_j ≥ B_{n_j} - o(n_j^{1/3})`** (original chart `c_j = n_j`): for any sequence of charges `c_j → ∞` and
mixed crossing measures `ν_j` on `{s_{j,z}} ∪ [τ_j, ∞)` with `τ_j ≥ M.hbB D F (c j) - η j`,
`η_j = o(c_j^{1/3})`, the original-chart spectral measures converge vaguely to `hbQuadMeasure D`, every
prescribed site carries normalised mass tending to `ω_z`, and every prescribed site carries strictly positive
`ν_j`-mass for all sufficiently large `j`. Proof: `mix_hb_threshold` supplies `MixHBSequence.τ_lower`, then
`mix_hb_vagueLimit`, `mix_hb_atom_tendsto`, and `mix_hb_occupancy`. -/
theorem mix_hb_rigidity_of_B (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D)
    {c τ η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (hbSiteSet D (F.s (c j)) ∪ Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, M.hbB D F (c j) - η j ≤ τ j) :
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (ν j))
      (FoldTip.hbQuadMeasure D) ∧
    (∀ z ∈ D.S, z ≠ D.tm →
      Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (ν j)
        {uAiry (c j) (F.s (c j) z)}).toReal) atTop (𝓝 (FoldTip.hbQuadWeight D z))) ∧
    (∀ z ∈ D.S, z ≠ D.tm → ∀ᶠ j in atTop, 0 < ν j {F.s (c j) z}) := by
  have hτ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (-cStar * D.tm - ε) (c j) ≤ τ j := by
    intro ε hε
    have hthr := hc.eventually (mix_hb_threshold M D F (half_pos hε))
    have hη_lt := hη.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hthr, hη_lt, hτ_ge, hc.eventually_gt_atTop 0] with j hB hηj hτj hcj
    have hp : 0 < (c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcj _
    have hη_le : η j ≤ (ε / 2) * (c j) ^ ((1 : ℝ) / 3) := ((div_lt_iff₀ hp).1 hηj).le
    have hB1 : levelTime (-cStar * D.tm - ε / 2) (c j) ≤ M.hbB D F (c j) := hB.1
    unfold levelTime at hB1 ⊢
    nlinarith
  have hτ_pos : ∀ᶠ j in atTop, 0 < τ j := by
    have h1 := hτ_lower 1 one_pos
    have h2 := hc.eventually (eventually_le_levelTime (-cStar * D.tm - 1) 1)
    filter_upwards [h1, h2] with j hj1 hj2
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hν.and ((hc.eventually_gt_atTop 0).and ((hc.eventually F.eventually_pos).and hτ_pos)))
  have hex : ∀ j, ∃ meas : SourceCrossingMeasure M.toSource (c (j + N) / 12),
      ν (j + N) = meas.ν ∧ meas.ν (hbSiteSet D (F.s (c (j + N))) ∪ Ici (τ (j + N)))ᶜ = 0 :=
    fun j => (hN (j + N) (by omega)).1
  choose meas hmeas hsupp using hex
  let S : MixHBSequence M D :=
    { c := fun j => c (j + N)
      meas := meas
      s := fun j => F.s (c (j + N))
      τ := fun j => τ (j + N)
      tendsto_c := hc.comp (tendsto_add_atTop_nat N)
      c_pos := fun j => (hN (j + N) (by omega)).2.1
      s_pos := fun j => (hN (j + N) (by omega)).2.2.1
      τ_pos := fun j => (hN (j + N) (by omega)).2.2.2
      supp := hsupp
      s_asymp := fun z hz hzt ε hε =>
        (hc.comp (tendsto_add_atTop_nat N)).eventually (F.s_asymp z hz hzt ε hε)
      τ_lower := fun ε hε => (tendsto_add_atTop_nat N).eventually (hτ_lower ε hε) }
  refine ⟨?_, fun z hz hzt => ?_, fun z hz hzt => ?_⟩
  · intro g hg hcs
    have h1 := mix_hb_vagueLimit M D S g hg hcs
    rw [← tendsto_add_atTop_iff_nat N]
    exact h1.congr fun j => by dsimp only; rw [hmeas j]
  · have h1 := mix_hb_atom_tendsto M D S hz hzt
    rw [← tendsto_add_atTop_iff_nat N]
    exact h1.congr fun j => by rw [hmeas j]
  · have h1 := mix_hb_occupancy M D S hz hzt
    refine eventually_of_add_nat (P := fun j => 0 < ν j {F.s (c j) z}) N ?_
    filter_upwards [h1] with j hj
    rwa [hmeas j]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_rigidity_of_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_rigidity_of_B

/-! ### `pmix:main` (2) / `int:reserve`: canonical (`m_0 = 1`) linear reserve for positive mixtures -/

/-- **Theorem INT-2 (`int:reserve`) for positive finite mixtures** (`pmix:main` (2), linear reserve clause,
original parameter `c = n`): instantiating `int_hb_reserve_{lower,measure,sharp_inf,sharp_R}_mixture` at the
canonical Airy datum `ShellHBData.airy` (`hbKappa = kappaRes`, `hbPN = 1/2`, `hbSiteSet = ∅`,
`M.hbB = M.toSource.T_V`) yields both the test lower bound, the Cardy ray-reserve crossing measure with
coefficient `2(1 - ε) κ_*^{res} c^{-1/3} η`, and both sharp asymptotic infimum/maximum equalities, for all
`0 < η ≤ H c` with `H = o(c^{1/3})` (in particular `H ≡ 1`, i.e. `η ∈ (0, 1]`). -/
theorem int_reserve_mixture (M : MixtureData) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℝ → ℝ}
    (hHo : H =o[atTop] fun c : ℝ => c ^ ((1 : ℝ) / 3)) :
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
        s = (M.toSource.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t} m ∧
      |m - kappaRes * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)) ∧
    (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ R : ℝ,
      IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (Ici (M.toSource.T_V c - η))ᶜ = 0 ∧
        ENNReal.ofReal r • sourceRayMeasure M.toSource (c / 12) (M.toSource.T_V c - η) ≤ meas.ν} R ∧
      |R - (2 * kappaRes) * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)) := by
  let F : HBSiteFamily ShellHBData.airy := ⟨fun _ _ => 0, fun _ hz hzt => (airy_no_site hz hzt).elim⟩
  have h1 := int_hb_reserve_lower_mixture M ShellHBData.airy F hε0 hε1 hHo
  have h2 := int_hb_reserve_measure_mixture M ShellHBData.airy F hε0 hε1 hHo
  have h3 := int_hb_reserve_sharp_inf_mixture M ShellHBData.airy F hε0 hHo
  have h4 := int_hb_reserve_sharp_R_mixture M ShellHBData.airy F hε0 hHo
  have hkp : hbKappa ShellHBData.airy / hbPN ShellHBData.airy = 2 * kappaRes := by
    rw [hbKappa_airy, hbPN_airy]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h1] with c hc η hη hηH g hg hne hge
    have key := hc η hη hηH g hg hne (fun _ hz hzt => (airy_no_site hz hzt).elim)
      (by rwa [M.hbB_airy F c])
    rwa [hbKappa_airy] at key
  · filter_upwards [h2] with c hc η hη hηH
    obtain ⟨meas, hsupp, hray⟩ := hc η hη hηH
    rw [hbSiteSet_airy, empty_union, M.hbB_airy F c] at hsupp
    rw [M.hbB_airy F c, hkp] at hray
    refine ⟨meas, hsupp, ?_⟩
    have e : (1 - ε) * (2 * kappaRes) * (c ^ (-(1 / 3 : ℝ)) * η) =
        2 * (1 - ε) * kappaRes * (c ^ (-(1 / 3 : ℝ)) * η) := by ring
    rwa [e] at hray
  · filter_upwards [h3] with c hc η hη hηH
    obtain ⟨m, hm, hmb⟩ := hc η hη hηH
    rw [hbKappa_airy] at hmb
    refine ⟨m, ?_, hmb⟩
    convert hm using 2
    ext s
    simp only [M.hbB_airy F c]
    constructor
    · rintro ⟨g, hg, hne, hge, hs⟩
      exact ⟨g, hg, hne, fun _ hz hzt => (airy_no_site hz hzt).elim, hge, hs⟩
    · rintro ⟨g, hg, hne, -, hge, hs⟩
      exact ⟨g, hg, hne, hge, hs⟩
  · filter_upwards [h4] with c hc η hη hηH
    obtain ⟨R, hRg, hRb⟩ := hc η hη hηH
    rw [hkp] at hRb
    rw [hbSiteSet_airy, empty_union, M.hbB_airy F c] at hRg
    exact ⟨R, hRg, hRb⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.int_reserve_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_reserve_mixture

end FormalResearch.ModularBootstrap.Mixtures
