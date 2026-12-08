module

public import FormalResearch.ModularBootstrap.Mixtures.PmixDominatedClauses
public import FormalResearch.ModularBootstrap.Mixtures.SourceD1
public import FormalResearch.ModularBootstrap.Mixtures.SourceOneLevelClusters
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelSrc
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkComplete
public import FormalResearch.ModularBootstrap.Mixtures.HBClustersSrc
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassShrink
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNear
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearTerminal
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerClusters

/-!
# Complete Clauses (a)–(c) of Corollary PM-S (`pmix:dominated`)

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Corollary PM-S (`pmix:dominated`,
lines 675–693).

Bundles the uniform-floor equivalence `pmix:floor-criterion` together with Clauses (a), (b)
(`Mixtures/PmixDominatedClauses`), and (c) (`PmixDominatedClauseC`, bundling every proved conjunct
of `src_near_opt_*`, `src_sigma_unconditional`, `pmix_dominated_D1`, `src_one_level_clusters` all 8
conjuncts, `sr_single_level_src_b_asym`, `gt_2_4_{moving_lower,a,b_nearOptimal}_src` all conjuncts,
`gt_hb_levels`, `dominated_ftlfw_hb`, `int_hb_reserve_*`, `src_hb_rigidity_of_B`,
`gt_hb_clusters_src` all 6 conjuncts, `gt_hb_clusters_{prescribed_raw,inactive}_src`,
`gt_hb_mass_{first_moment,second_moment,off_node}_src`,
`gt_hb_shrinking_raw_{terminal,double,nonS}_src`, `gt_hb_near_raw_{terminal,double}_src`, and
`int_hb_integer_{gap,optimiser,clusters_src}`) at `n' = n` (no rebasing).  Re-exported as
`pmix_dominated_complete` in `Mixtures/PmixComplete`.

Note on zero multiplicities: in `src_one_level_clusters` and `gt_hb_clusters_src`, the simple (`1`)
and double (`2`) zero orders at `tStar k n` are the analytic orders of the Langer-chart profile
`psiTildeSrc src (c n) gs` at `chartUT (c n) (tStar k n)`, not orders of `gs` directly on `ℝ`.

## Paper conjuncts not covered in Lean

1. **Theorem R (`rig:R`) and cluster-position quantitative rates:** Qualitative `(R1)`–`(R3)` and
   `u_n(t*_{k,n}) → z_k` (i.e. `o(n^{1/3})` physical position error) are covered; the quantitative
   `O(E_{c̃}^{1/6})` / `O(E_{c̃}^{1/12})` rates of `spectral_rigidity.tex` Theorem R and the
   quantitative `O(n^{-1/18} (log n)^{1/6})` cluster-position rate in `dsl:one-level-clusters` /
   `dsl:hb-clusters` (`dual_spectrum_limit.tex:333, 396`) are proved separately, not bundled here, as `rig_R_rates_dominated` and `sr_single_level_position_rate_dominated` (`Rigidity/QuantRigidityRatesSrc`).
2. **`pmix:D1` shrinking-window refinement:** Fixed radius `0 < r < |a₁ - a₂|` with explicit
   `O(r n_j^{1/3} + log n_j)` constants is covered (`pmix_dominated_D1`); the remark refining the
   remainder to `o(n_j^{1/3})` along a shrinking sequence `r_j ↓ 0` (`positive_mixtures.tex:557`) is
   not formalised.
3. **`int:main` higher-cluster (`k > 1`, `e^{-α n}`) windows and integer-optimiser rigidity:** The
   sharp `n^{17/6} / (log n)^2 exp(-L(ξ_*) n - Γ_* n^{1/3})` gap and the first-cluster prefactor at
   `m₀ = 1` (together with `int_hb_integer_clusters_src` across all `k ≥ m₀` including `[t*_{k,n} -
   e^{-α n}, t*_{k,n} + e^{-α n}]`) are covered here; the remaining `int:main` clauses (integer-optimiser Airy rigidity and the
   cluster masses at every node in fixed and `e^{-α n}` windows) are proved separately as
   `int_main_rigidity_dominated`, `int_main_clusters_dominated` (`Integrality/IntMainClusters`).
4. **Positive vacuum slack `C_vac > 0` in `dominated_ftlfw_hb`:** Zero vacuum slack (`IsWeaklyFeasible`)
   is covered.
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
open FormalResearch.ModularBootstrap.Duality FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Upper.FiniteReal FormalResearch.ModularBootstrap.Rigidity
open FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.LP

/-- **Corollary PM-S (`pmix:dominated`), Clause (c)** (`positive_mixtures.tex:689–693`):
all threshold and spectral-rigidity conclusions of `pmix:rigidity` at `n' = n` (canonical Airy level
including arbitrary near-optimal `LocallyBounded` and `DesignTest` no-escape, `pmix:D1`, all 8
conjuncts of `dsl:one-level-clusters`, and `dsl:near-opt-mass`; full two-level Clark boundary
including weak-test lower bound, strict exclusion test `g > 0`, and all 7 near-optimal cluster
conjuncts; and all fixed Hermite--Biehler levels including `HBLevelStatement`, `int:hb-reserve`,
all 6 conjuncts of `dsl:hb-clusters`, prescribed-site and inactive-set theorems, all moment,
off-node, shrinking-window, and general `η e^{q D} / D` fixed-window `dsl:hb-mass` clauses, and
`int:hb-integer` gap, optimiser attainment/site mass `≥ 1`, and cluster concentration).
Zero orders (`1` vs `2`) are analytic orders of `psiTildeSrc` in the Langer chart `chartUT`. -/
structure PmixDominatedClauseC (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : Prop where
  airy_rigidity :
    let C0 := CommonSource.ofCriterion src hZ hA
    (∀ {c τ η : ℕ → ℝ}, Tendsto c atTop atTop →
      Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
        (∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure src (c j / 12),
          ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0) →
        (∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) →
        (∀ᶠ j in atTop, τ j ≤ src.T_V (c j)) ∧
        Tendsto (fun j => (τ j - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
        Tendsto (fun j => uAiry (c j) (τ j)) atTop (𝓝 (airyZero 1)) ∧
        IsVagueLimit atTop (fun j => spectralMeasureSrc src (c j) (ν j)) airyMeasure ∧
        LocallyBounded (fun j => spectralMeasureSrc src (c j) (ν j)) ∧
        ∀ {D : Window} (T : DesignTest (fun j => spectralMeasureSrc src (c j) (ν j)) D)
          {ε : ℝ}, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
            ∫ u in Iio (-R), T.Ψ j u ∂(spectralMeasureSrc src (c j) (ν j)) ≤ ε) ∧
    (∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
      Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
        (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12),
          ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) →
        ∀ {r : ℝ}, 0 < r → r < |airyZero 1 - airyZero 2| →
          Tendsto (fun n => (spectralMeasureSrc src (c n) (ν n)
              (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
          Tendsto (fun n => (spectralMeasureSrc src (c n) (ν n)
              (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0))) ∧
    (∃ c₀ : ℝ, 12 * C0.a₀ ≤ c₀ ∧ ∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop →
      (∀ j, c₀ ≤ cSeq j) → ∃ S : SourceCrossingSequence C0, S.c = cSeq ∧
        (∀ j, S.τ j = src.T_V (cSeq j)) ∧
        (∀ j, ∀ ε : ℝ, 0 < ε → 0 < (S.meas j).ν (Iio (S.τ j + ε))) ∧
        SigmaZeroConclusion S.c S.τ S.μS ∧ SigmaConclusion S.μS) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
      Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
        (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12),
          ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) →
        ∀ᶠ n in atTop,
          0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
          |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
            2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
              (1 / 6 : ℝ) * Real.log (c n) + K) ∧
    (∀ (K : ℕ) (hK : 1 ≤ K) {R : ℝ}, |airyZero K| < R → R < |airyZero (K + 1)| →
      ∀ {c : ℕ → ℝ}, Tendsto c atTop atTop →
      ∃ tStar : Fin K → ℕ → ℝ,
        (∀ k : Fin K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (airyNode k.1)) ∧
          Tendsto (fun n => (tStar k n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
            (𝓝 ((|airyNode k.1| / |airyZero 1|) * Aopt))) ∧
        (∀ hK₂ : 2 ≤ K,
          Tendsto (fun n => (tStar ⟨1, hK₂⟩ n - tStar ⟨0, hK⟩ n) / (c n) ^ ((1 : ℝ) / 3))
            atTop (𝓝 ((|airyNode 1| / |airyZero 1| - 1) * Aopt))) ∧
        (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧ tStar ⟨0, hK⟩ n = src.T_V (c n) ∧
          (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R)) ∧
        (∀ᶠ n in atTop, ∀ g : ℝ → ℝ, IsSourceWeakExtremal src (c n) g →
          ∀ k : Fin K, g (tStar k n) = 0 ∧
            analyticOrderNatAt (psiTildeSrc src (c n) g) (chartUT (c n) (tStar k n) : ℂ) =
              if k.1 = 0 then 1 else 2) ∧
        (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure src (c n / 12),
          m.ν (Ici (src.T_V (c n)))ᶜ = 0 → (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
            m.ν.support ∩ {t ∈ Ici (src.T_V (c n)) | |uAiry (c n) t| ≤ R} =
              Set.range (fun k => tStar k n)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure src (c n / 12),
          m.ν (Ici (src.T_V (c n)))ᶜ = 0 → ∀ k : Fin K,
            |spectralWeightSrc src (c n) (tStar k n) * (m.ν {tStar k n}).toReal -
              airyNodeWeight k.1| ≤ ε) ∧
        (∀ (k : Fin K) (hk₁ : 1 ≤ k.1) (hk₂ : k.1 + 1 < K),
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure src (c n / 12),
            m.ν (Ici (src.T_V (c n)))ᶜ = 0 →
            |(m.ν {tStar k n}).toReal /
                (2 * Real.pi * src.cardyV (c n / 12) (tStar k n) *
                  ((tStar ⟨k.1 + 1, hk₂⟩ n - tStar ⟨k.1 - 1, by omega⟩ n) / 2)) -
              airyNodeWeight k.1 / ((|airyNode (k.1 + 1)| - |airyNode (k.1 - 1)|) / 2)| ≤ ε) ∧
        (let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (src.w - 1) *
          src.ampl xiStar / (Real.sqrt 3 * betaTip)
        (∃ D : ℝ, ∀ᶠ n in atTop, |src.T_V (c n) - TStar (c n)| ≤ D) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure src (c n / 12),
          m.ν (Ici (src.T_V (c n)))ᶜ = 0 →
          let b := src.T_V (c n) - TStar (c n)
          |(m.ν {tStar ⟨0, hK⟩ n}).toReal /
              (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
                Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                  (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                  (Real.pi / xiStar) * b)) - 1| ≤ ε)) ∧
    (∀ {r γ : ℝ}, 0 < r → r < |airyZero 1 - airyZero 2| →
      2 * Real.pi * r / (3 * betaTip) < γ → ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
      (∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) →
      ∀ (ν : ℕ → Measure ℝ),
        (∀ᶠ n in atTop, ∃ m : SourceCrossingMeasure src (c n / 12),
          ν n = m.ν ∧ m.ν (Ici (src.T_V (c n) - η n))ᶜ = 0) →
        Tendsto (fun n => (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal /
            (2 * Real.sqrt xiStar * (2 * xiStar) ^ (src.w - 1) * src.ampl xiStar /
              (Real.sqrt 3 * betaTip) * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * (src.T_V (c n) - TStar (c n)))))
          atTop (𝓝 1))
  clark_rigidity :
    (∀ {J : Set ℝ}, IsCompact J → J ⊆ Iio Aopt → ∃ c₂ D_J : ℝ, ∀ c : ℝ, c₂ ≤ c → ∀ t₁ : ℝ,
      (t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3) ∈ J →
      (∀ (T₂ : ℝ) (g : ℝ → ℝ), 0 ≤ g t₁ → src.IsWeaklyFeasible (c / 12) T₂ g →
        xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤ T₂) ∧
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ ((1 : ℝ) / 3)) * c ^ ((1 : ℝ) / 3) - D_J ≤
        constrainedThresholdS src c {t₁}) ∧
    (∀ {A₁ : ℝ}, A₁ < Aopt → ∀ (t₁ : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop, |t₁ c - levelTime A₁ c| ≤ ε * c ^ ((1 : ℝ) / 3)) →
      (∀ᶠ c : ℝ in atTop, 0 < constrainedThresholdS src c {t₁ c} ∧
        ∃ meas : SourceCrossingMeasure src (c / 12),
          meas.ν ({t₁ c} ∪ Ici (constrainedThresholdS src c {t₁ c}))ᶜ = 0) ∧
      Tendsto (fun c => (constrainedThresholdS src c {t₁ c} - xiBar * c) / c ^ ((1 : ℝ) / 3))
        atTop (𝓝 (A2star A₁)) ∧
      (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
        ∃ meas : SourceCrossingMeasure src (c / 12),
          meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0 ∧ 0 < meas.ν {t₁ c}) ∧
      (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
        (∃ g : ℝ → ℝ, TestClass src (c / 12) g ∧ 0 < src.gVac (c / 12) g ∧
          0 < g (t₁ c) ∧ ∀ t, levelTime A₂ c ≤ t → 0 < g t) ∧
        ∀ meas : SourceCrossingMeasure src (c / 12),
          ¬ meas.ν ({t₁ c} ∪ Ici (levelTime A₂ c))ᶜ = 0)) ∧
    (∀ {A₁ : ℝ}, A₁ < Aopt → ∀ {c t₁ τ : ℕ → ℝ}, Tendsto c atTop atTop →
      ∀ (meas : ∀ j, SourceCrossingMeasure src (c j / 12)),
        (∀ᶠ j in atTop, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          constrainedThresholdS src (c j) {t₁ j} - ε * (c j) ^ ((1 : ℝ) / 3) ≤ τ j) →
        let α := clarkAngle (-A₁ / cStar)
        IsVagueLimit atTop (fun j => spectralMeasureSrc src (c j) (meas j).ν) (clarkMeasure α) ∧
        Tendsto (fun j => (spectralMeasureSrc src (c j) (meas j).ν {uAiry (c j) (t₁ j)}).toReal)
          atTop (𝓝 (clarkKernel α 1)⁻¹) ∧
        Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 (A2star A₁)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ ρ : ℝ, 0 < ρ →
          (∀ m : ℕ, 1 ≤ m → m ≠ k → ρ < cStar * |clarkNode α m - clarkNode α k|) →
          Tendsto (fun j => (∫⁻ t in Icc (levelTime (-cStar * clarkNode α k - ρ) (c j))
              (levelTime (-cStar * clarkNode α k + ρ) (c j)),
              spectralDensitySrc src (c j) t ∂(meas j).ν).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 < r →
          (∀ m : ℕ, 1 ≤ m → m ≠ k → r < |clarkNode α m - clarkNode α k|) →
          Tendsto (fun j => (spectralMeasureSrc src (c j) (meas j).ν
              (Icc (clarkNode α k - r) (clarkNode α k + r))).toReal) atTop (𝓝 (clarkKernel α k)⁻¹)) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
          Tendsto (fun j => (spectralMeasureSrc src (c j) (meas j).ν
              (uAiry (c j) '' {t : ℝ | 0 < t ∧ (t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) ∈ K ∧
                ∀ k : ℕ, 1 ≤ k → ρ ≤ |(t - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3) -
                  (-cStar * clarkNode α k)|})).toReal) atTop (𝓝 0)) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ r : ℝ, 0 < r →
          Tendsto (fun j => (spectralMeasureSrc src (c j) (meas j).ν
              (K ∩ {u | ∀ k : ℕ, 1 ≤ k → r ≤ |u - clarkNode α k|})).toReal) atTop (𝓝 0)))
  hb_levels_and_rigidity :
    let C0 := CommonSource.ofCriterion src hZ hA
    (∀ (D : ShellHBData) (F : HBSiteFamily D), HBLevelStatement C0 D F) ∧
    (∀ (D : ShellHBData) {R_off : ℝ}, 0 ≤ R_off →
      ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
        (∀ s ∈ D.S.erase D.tm,
          |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
        src.IsWeaklyFeasible (c' / 12) T g →
        xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T) ∧
    (∀ (D : ShellHBData) (F : HBSiteFamily D),
      (∀ᶠ c : ℝ in atTop, IsLeast
        {τ : ℝ | ∃ g : ℝ → ℝ, TestClass src (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
          (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ src.gVac (c / 12) g}
        (F.B C0 c)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {H : ℝ → ℝ},
        H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
        (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass src (c / 12) g →
          (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
          (∀ t, F.B C0 c - η ≤ t → 0 ≤ g t) →
          (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * src.cardyNorm (c / 12) g ≤
            ∫ t in Ioi (0 : ℝ), g t * src.cardyV (c / 12) t) ∧
        (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c →
          ∃ meas : SourceCrossingMeasure src (c / 12),
            meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C0 c - η))ᶜ = 0 ∧
              ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
                sourceRayMeasure src (c / 12) (F.B C0 c - η) ≤ meas.ν)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {H : ℝ → ℝ}, H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
        (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ m : ℝ,
          IsGLB {s : ℝ | ∃ g : ℝ → ℝ, TestClass src (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
            (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧ (∀ t, F.B C0 c - η ≤ t → 0 ≤ g t) ∧
            s = (src.cardyNorm (c / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * src.cardyV (c / 12) t} m ∧
          |m - hbKappa D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)) ∧
        (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ R : ℝ,
          IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure src (c / 12),
            meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C0 c - η))ᶜ = 0 ∧
              ENNReal.ofReal r • sourceRayMeasure src (c / 12) (F.B C0 c - η) ≤ meas.ν} R ∧
          |R - hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)))) ∧
    (∀ (D : ShellHBData) (F : HBSiteFamily D) {c τ η : ℕ → ℝ},
      Tendsto c atTop atTop → Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
        (∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure src (c j / 12),
          ν j = meas.ν ∧ meas.ν (hbSiteSet D (F.s (c j)) ∪ Ici (τ j))ᶜ = 0) →
        (∀ᶠ j in atTop, F.B C0 (c j) - η j ≤ τ j) →
        IsVagueLimit atTop (fun j => spectralMeasureSrc src (c j) (ν j)) (hbQuadMeasure D) ∧
        (∀ z ∈ D.S, z ≠ D.tm →
          Tendsto (fun j => (spectralMeasureSrc src (c j) (ν j)
            {uAiry (c j) (F.s (c j) z)}).toReal) atTop (𝓝 (hbQuadWeight D z))) ∧
        (∀ z ∈ D.S, z ≠ D.tm → ∀ᶠ j in atTop, 0 < ν j {F.s (c j) z}))
  hb_clusters_mass_and_integer :
    let C0 := CommonSource.ofCriterion src hZ hA
    (∀ (D : ShellHBData) {c : ℕ → ℝ}, Tendsto c atTop atTop →
      ∀ {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ},
        (∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)) →
        (∀ {K_E : Set ℝ}, IsCompact K_E → (∀ u ∈ K_E, 0 < (normProfile D.G (u : ℂ)).re) →
          ∀ {E : ℕ → Set ℝ}, (∀ᶠ n in atTop, IsCompact (E n)) → (∀ᶠ n in atTop, E n ⊆ Ioi 0) →
            (∀ᶠ n in atTop, ∀ t ∈ E n, uAiry (c n) t ∈ K_E) →
            ∀ᶠ n in atTop,
              constrainedThresholdS src (c n) (hbPrescribedSet s n ∪ E n) =
                constrainedThresholdS src (c n) (hbPrescribedSet s n) ∧
              ∀ meas : SourceCrossingMeasure src (c n / 12),
                meas.ν ((hbPrescribedSet s n ∪ E n) ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
                meas.ν (E n) = 0) ∧
        ∀ (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ} (ha_lo : hbZeroEnum D K < a)
          (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
          (CD : HbClusterData (shellHBToHermiteBiehlerData D)),
          CD = shellHbClusterData D K hK ha_lo ha_hi hb →
          let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (src.w - 1) *
            src.ampl xiStar / (Real.sqrt 3 * betaTip)
          (∃ tStar : Fin CD.K → ℕ → ℝ,
            (∀ k : Fin CD.K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (CD.z k)) ∧
              Tendsto (fun n => chartUT (c n) (tStar k n)) atTop (𝓝 (CD.z k))) ∧
            (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧
              (∀ k : Fin CD.K, 0 < tStar k n) ∧
              (∀ k : Fin CD.K, CD.z k = D.tm →
                tStar k n = constrainedThresholdS src (c n) (hbPrescribedSet s n)) ∧
              (∀ (k : Fin CD.K) (hmem : CD.z k ∈ D.S ∧ CD.z k ≠ D.tm),
                tStar k n = s ⟨CD.z k, hmem⟩ n)) ∧
            (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
              IsSourceWeakExtremalOn src (c n) (hbPrescribedSet s n)
                (constrainedThresholdS src (c n) (hbPrescribedSet s n)) gs →
              ∀ k : Fin CD.K, gs (tStar k n) = 0 ∧
                analyticOrderNatAt (psiTildeSrc src (c n) gs) (chartUT (c n) (tStar k n) : ℂ) =
                  if CD.z k ∈ D.S then 1 else 2) ∧
            (∀ a' b' : ℝ, CD.a < a' → a' < CD.z ⟨CD.K - 1, Nat.sub_lt CD.hK zero_lt_one⟩ →
              CD.z ⟨0, CD.hK⟩ < b' → b' < CD.b → ∀ᶠ n in atTop,
                ∀ meas : SourceCrossingMeasure src (c n / 12),
                  meas.ν (hbPrescribedSet s n ∪
                    Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
                  (∀ k : Fin CD.K, 0 < meas.ν {tStar k n}) ∧
                  meas.ν ({t ∈ Ioi (0 : ℝ) | uAiry (c n) t ∈ Icc a' b'} \
                    Set.range (fun k => tStar k n)) = 0) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
              ∀ meas : SourceCrossingMeasure src (c n / 12),
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
                ∀ k : Fin CD.K,
                  |spectralWeightSrc src (c n) (tStar k n) * (meas.ν {tStar k n}).toReal -
                    CD.ω k| ≤ ε) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
              ∀ meas : SourceCrossingMeasure src (c n / 12),
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
                ∀ k : Fin CD.K,
                  let bk := tStar k n - xiBar * c n + cStar * CD.z k * (c n) ^ ((1 : ℝ) / 3)
                  |(meas.ν {tStar k n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
                    Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
                      (2 * Real.pi * CD.z k / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                      (Real.pi / xiStar) * bk)) - 1| ≤ ε)) ∧
          (∀ {τ η : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ η n) →
            Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
            (∀ᶠ n in atTop, constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n ≤ τ n) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
              ∀ meas : SourceCrossingMeasure src (c n / 12),
                meas.ν (hbPrescribedSet s n ∪ Ici (τ n))ᶜ = 0 →
                ∀ (i : HbNodes (shellHBToHermiteBiehlerData D)) (k : Fin CD.K), CD.z k = i.1 →
                  let bi := s i n - xiBar * c n + cStar * i.1 * (c n) ^ ((1 : ℝ) / 3)
                  |(meas.ν {s i n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
                    Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
                      (2 * Real.pi * i.1 / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                      (Real.pi / xiStar) * bi)) - 1| ≤ ε) ∧
          (∀ {η : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ η n) →
            Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
            (∀ {r : ℝ}, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
              (∀ k : Fin CD.K, CD.z k ≠ D.tm → r < |CD.z k - D.tm|) →
              ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ n in atTop,
                ∀ meas : SourceCrossingMeasure src (c n / 12),
                  meas.ν (hbPrescribedSet s n ∪
                    Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
                  IntegrableOn (fun t =>
                      max (t - constrainedThresholdS src (c n) (hbPrescribedSet s n)) 0 *
                        spectralWeightSrc src (c n) t)
                    {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r} meas.ν ∧
                  ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r},
                      max (t - constrainedThresholdS src (c n) (hbPrescribedSet s n)) 0 *
                        spectralWeightSrc src (c n) t ∂meas.ν ≤ C_r * η n) ∧
            (∀ (k : Fin CD.K), CD.z k ∉ D.S → ∀ {tStar : ℕ → ℝ},
              Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
              (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                IsSourceWeakExtremalOn src (c n) (hbPrescribedSet s n)
                  (constrainedThresholdS src (c n) (hbPrescribedSet s n)) gs →
                gs (tStar n) = 0 ∧
                analyticOrderNatAt (psiTildeSrc src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
              ∀ {r : ℝ}, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
              (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
              ∃ C_kr : ℝ, 0 < C_kr ∧ ∀ᶠ n in atTop,
                ∀ meas : SourceCrossingMeasure src (c n / 12),
                  meas.ν (hbPrescribedSet s n ∪
                    Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
                  IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc src (c n) t)
                    {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r} meas.ν ∧
                  ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r},
                      (t - tStar n) ^ 2 * spectralWeightSrc src (c n) t ∂meas.ν ≤
                    C_kr * (c n) ^ ((1 : ℝ) / 3) * η n) ∧
            (∀ {K_off : Set ℝ}, IsCompact K_off → K_off ⊆ Icc CD.a CD.b →
              (∀ k : Fin CD.K, CD.z k ∉ K_off) →
              ∃ C_K : ℝ, 0 < C_K ∧ ∀ᶠ n in atTop,
                ∀ meas : SourceCrossingMeasure src (c n / 12),
                  meas.ν (hbPrescribedSet s n ∪
                    Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
                  spectralMeasureSrc src (c n) meas.ν K_off < ⊤ ∧
                  (spectralMeasureSrc src (c n) meas.ν K_off).toReal ≤
                    C_K * η n / (c n) ^ ((1 : ℝ) / 3))) ∧
          (∀ {η h : ℕ → ℝ} (k : Fin CD.K), CD.z k = D.tm →
            (∀ᶠ n in atTop, 0 ≤ η n) →
            Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
            (∀ᶠ n in atTop, 0 < h n) → Tendsto h atTop (𝓝 0) →
            Tendsto (fun n => η n / h n) atTop (𝓝 0) →
            ∀ {r : ℝ}, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
            (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
            ∀ (ν : ℕ → Measure ℝ),
              (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
              Tendsto (fun n => (ν n (Icc
                  (constrainedThresholdS src (c n) (hbPrescribedSet s n) - h n)
                  (constrainedThresholdS src (c n) (hbPrescribedSet s n) + h n))).toReal /
                (2 * Real.pi * src.cardyV (c n / 12)
                    (constrainedThresholdS src (c n) (hbPrescribedSet s n)) *
                  jAiry (c n) (constrainedThresholdS src (c n) (hbPrescribedSet s n))))
                atTop (𝓝 (CD.ω k))) ∧
          (∀ {η h : ℕ → ℝ} (k : Fin CD.K), CD.z k ∉ D.S →
            (∀ᶠ n in atTop, 0 ≤ η n) →
            Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
            (∀ᶠ n in atTop, 0 < h n) → Tendsto h atTop (𝓝 0) →
            Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0) →
            ∀ {r : ℝ}, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
            (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
            ∀ (ν : ℕ → Measure ℝ),
              (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
              (∀ {tStar : ℕ → ℝ}, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
                (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                  IsSourceWeakExtremalOn src (c n) (hbPrescribedSet s n)
                    (constrainedThresholdS src (c n) (hbPrescribedSet s n)) gs →
                  gs (tStar n) = 0 ∧
                  analyticOrderNatAt (psiTildeSrc src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
                Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
                  (2 * Real.pi * src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
                  atTop (𝓝 (CD.ω k))) ∧
              ∃ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
                (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                  IsSourceWeakExtremalOn src (c n) (hbPrescribedSet s n)
                    (constrainedThresholdS src (c n) (hbPrescribedSet s n)) gs →
                  gs (tStar n) = 0 ∧
                  analyticOrderNatAt (psiTildeSrc src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
                Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
                  (2 * Real.pi * src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
                  atTop (𝓝 (CD.ω k))) ∧
          (∀ {η : ℕ → ℝ} (k : Fin CD.K), CD.z k = D.tm →
            (∀ᶠ n in atTop, 0 ≤ η n) →
            Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
            ∀ {r : ℝ}, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
            (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
            ∀ (ν : ℕ → Measure ℝ),
              (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
              Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
                nearD (c n) (CD.z k) r (constrainedThresholdS src (c n) (hbPrescribedSet s n))) /
                nearD (c n) (CD.z k) r (constrainedThresholdS src (c n) (hbPrescribedSet s n)))
                atTop (𝓝 0) →
              Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
                (2 * Real.pi * src.cardyV (c n / 12)
                    (constrainedThresholdS src (c n) (hbPrescribedSet s n)) *
                  jAiry (c n) (constrainedThresholdS src (c n) (hbPrescribedSet s n))))
                atTop (𝓝 (CD.ω k))) ∧
          (∀ {η tStar : ℕ → ℝ} (k : Fin CD.K), CD.z k ∉ D.S →
            (∀ᶠ n in atTop, 0 ≤ η n) →
            Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0) →
            Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
            (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
              IsSourceWeakExtremalOn src (c n) (hbPrescribedSet s n)
                (constrainedThresholdS src (c n) (hbPrescribedSet s n)) gs →
              gs (tStar n) = 0 ∧
              analyticOrderNatAt (psiTildeSrc src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) →
            ∀ {r : ℝ}, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
            (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
            ∀ (ν : ℕ → Measure ℝ),
              (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
              Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
                nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2)
                atTop (𝓝 0) →
              Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
                (2 * Real.pi * src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
                atTop (𝓝 (CD.ω k)))) ∧
    (∀ (D : ShellHBData) (F : HBSiteFamily D),
      (∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
        IsGreatest (hbIntGaps C0 D F c) (hbIntThreshold C0 D F c) ∧
        0 ≤ F.B C0 c - hbIntThreshold C0 D F c ∧
        F.B C0 c - hbIntThreshold C0 D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3))) ∧
      (∀ᶠ c : ℝ in atTop,
        (∃ meas : SourceCrossingMeasure src (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (hbIntThreshold C0 D F c))ᶜ = 0 ∧
            IsIntegerCounting meas.ν) ∧
        ∀ meas : SourceCrossingMeasure src (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (hbIntThreshold C0 D F c))ᶜ = 0 →
            ∀ z ∈ D.S, z ≠ D.tm → 1 ≤ meas.ν.real {F.s c z}) ∧
      (∀ {c : ℕ → ℝ}, Tendsto c atTop atTop →
        ∀ (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ} (ha_lo : hbZeroEnum D K < a)
          (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
          (CD : HbClusterData (shellHBToHermiteBiehlerData D)),
          CD = shellHbClusterData D K hK ha_lo ha_hi hb →
          ∀ {ν : ℕ → Measure ℝ},
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
              IsIntegerCounting meas.ν ∧
              meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (hbIntThreshold C0 D F (c n)))ᶜ = 0) →
            HBIntClusterClaim C0 D F c CD ν))

/-- **Complete Corollary PM-S (`pmix:dominated`) package** (`positive_mixtures.tex:675–693`) for a
compactly supported signed Borel shift source `src : ShiftSource` satisfying
`0 < src.zeroMass` (`λ({0}) > 0`) and `∀ x > 0, 0 < src.ampl x` (`A(x) > 0`), at `n' = n` (no
rebasing): bundles the uniform-floor equivalence `pmix:floor-criterion` together with Clauses
(a)–(c).

Paper conjuncts not bundled here or not covered:
* the quantitative Theorem R (`rig:R`) and one-level cluster-position rates, which are proved
  separately as `rig_R_rates_dominated` and `sr_single_level_position_rate_dominated` (`Rigidity/QuantRigidityRatesSrc`);
* the `pmix:D1` shrinking-window refinement `o(n_j^{1/3})` along `r_j ↓ 0` (fixed `r` with explicit
  `O(r n_j^{1/3} + log n_j)` constants is covered);
* positive vacuum slack `C_vac > 0` in `dominated_ftlfw_hb`. -/
structure PmixDominatedComplete (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : Prop where
  floor_iff : (∃ (F : FloorData src) (a₀ : ℝ), ∀ {a : ℝ}, a₀ ≤ a → F.At a) ↔
    0 < src.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < src.ampl x
  clause_a : PmixDominatedClauseA src hZ hA
  clause_b : PmixDominatedClauseB src hZ hA
  clause_c : PmixDominatedClauseC src hZ hA

/-- Proof of `PmixDominatedComplete` (exposed as `pmix_dominated_complete` in
`Mixtures/PmixComplete`). -/
theorem pmix_dominated_complete_core (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : PmixDominatedComplete src hZ hA := by
  let C0 := CommonSource.ofCriterion src hZ hA
  refine
    { floor_iff := floor_criterion src
      clause_a := pmix_dominated_clause_a src hZ hA
      clause_b := pmix_dominated_clause_b src hZ hA
      clause_c :=
        { airy_rigidity :=
            ⟨fun {c τ η} hc hη {ν} hν hτ =>
              let hv := src_near_opt_gap_and_vague C0 hc hη hν hτ
              ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2,
                src_near_opt_locallyBounded C0 hc hη hν hτ,
                fun {_} T {_} hε => src_near_opt_no_escape C0 hc hη hν hτ T hε⟩,
              fun {c η} hc hη {ν} hν {r} hr hsep =>
                src_near_opt_first_node_mass_TStar C0 hc hη hν hr hsep,
              src_sigma_unconditional C0,
              pmix_dominated_D1 src hZ hA,
              fun K hK {R} hlo hhi {c} hc => src_one_level_clusters C0 K hK hlo hhi hc,
              fun {r γ} hr hsep hγ {c η} hc hη ν hν =>
                sr_single_level_src_b_asym C0 hr hsep hγ hc hη ν hν⟩
          clark_rigidity :=
            ⟨fun {J} hJ hJsub => gt_2_4_moving_lower_src C0 hJ hJsub,
            fun {A₁} hA₁ t₁ ht₁ => gt_2_4_a_src C0 hA₁ t₁ ht₁,
            fun {A₁} hA₁ {c t₁ τ} hc meas hsupp ht₁ hnear =>
              gt_2_4_b_nearOptimal_src C0 hA₁ hc meas hsupp ht₁ hnear⟩
          hb_levels_and_rigidity :=
            ⟨fun D F => gt_hb_levels C0 D F,
              fun D {R_off} hR => dominated_ftlfw_hb src hZ hA D hR,
              fun D F =>
                ⟨int_hb_reserve_weak C0 D F,
                  fun {_} hε0 hε1 {_} hHo =>
                    ⟨int_hb_reserve_lower C0 D F hε0 hε1 hHo,
                      int_hb_reserve_measure C0 D F hε0 hε1 hHo⟩,
                  fun {_} hε0 {_} hHo =>
                    ⟨int_hb_reserve_sharp_inf C0 D F hε0 hHo,
                      int_hb_reserve_sharp_R C0 D F hε0 hHo⟩⟩,
              fun D F {c τ η} hc hη {ν} hν hτ => src_hb_rigidity_of_B C0 D F hc hη hν hτ⟩
          hb_clusters_mass_and_integer :=
            ⟨fun D {c} hc {s} hs =>
              ⟨fun {_} hKc hKp {_} hEc hEp hEi =>
                gt_hb_clusters_inactive_src C0 D hc hs hKc hKp hEc hEp hEi,
              fun K hK {a b} ha_lo ha_hi hb CD hCD =>
                ⟨gt_hb_clusters_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD,
                  fun {_ _} hη0 hηo hτ =>
                    gt_hb_clusters_prescribed_raw_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                      hη0 hηo hτ,
                  fun {_} hη0 hηo =>
                    ⟨fun {_} hr ha' hb' hsep =>
                      gt_hb_mass_first_moment_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                        hη0 hηo hr ha' hb' hsep,
                    fun k hkS {_} htS htz {_} hr ha' hb' hsep =>
                      gt_hb_mass_second_moment_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                        hη0 hηo k hkS htS htz hr ha' hb' hsep,
                    fun {_} hKc hKs hKd =>
                      gt_hb_mass_off_node_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                        hη0 hηo hKc hKs hKd⟩,
                  fun {_ _} k hk hη0 hηo hh0 hho hηh {_} hr ha' hb' hsep ν hν =>
                    gt_hb_shrinking_raw_terminal_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                      hη0 hηo hh0 hho hηh k hk hr ha' hb' hsep ν hν,
                  fun {_ _} k hkS hη0 hηo hh0 hho hrate {_} hr ha' hb' hsep ν hν =>
                    ⟨fun {_} htS htz =>
                      gt_hb_shrinking_raw_double_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                        hη0 hηo hh0 hho hrate k hkS htS htz hr ha' hb' hsep ν hν,
                    gt_hb_shrinking_raw_nonS_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                      hη0 hηo hh0 hho hrate k hkS hr ha' hb' hsep ν hν⟩,
                  fun {η} k hk hη0 hηo {r} hr ha' hb' hsep ν hν hnear =>
                    gt_hb_near_raw_terminal_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                      hη0 hηo k hk hr ha' hb' hsep ν hν hnear,
                  fun {η tStar} k hkS hη0 hpow htS htz {r} hr ha' hb' hsep ν hν hnear =>
                    gt_hb_near_raw_double_src C0 D hc hs K hK ha_lo ha_hi hb CD hCD
                      hη0 hpow k hkS htS htz hr ha' hb' hsep ν hν hnear⟩⟩,
            fun D F =>
              ⟨int_hb_integer_gap C0 D F, int_hb_integer_optimiser C0 D F,
                fun {c} hc K hK {a b} ha_lo ha_hi hb CD hCD {ν} hν =>
                  int_hb_integer_clusters_src C0 D F hc K hK ha_lo ha_hi hb CD hCD hν⟩⟩ } }

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_complete_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_complete_core

end FormalResearch.ModularBootstrap.Mixtures
