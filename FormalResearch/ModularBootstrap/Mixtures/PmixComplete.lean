module

public import FormalResearch.ModularBootstrap.Mixtures.PmixDominatedComplete
public import FormalResearch.ModularBootstrap.Mixtures.PmixMainClauses
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBClusters
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBMass
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBRawMass
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBRawMassGeneral
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerClustersMixture

/-!
# Complete Top-Level Packages for Theorem PM (`pmix:main`) and Corollary PM-S (`pmix:dominated`)

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`, lines 66–113)
and Corollary PM-S (`pmix:dominated`, lines 675–693).

Placed in a leaf module above `PmixMain` and `MixtureClarkAssembly` so as to avoid the
`MixtureClarkTransport → PmixMain` import cycle while bundling every formalised clause of Theorem PM
(clauses (1)–(5), with Clauses (1)–(4) in `Mixtures/PmixMainClauses` and Clause (5) below) into
`pmix_main_complete` and every formalised clause of Corollary PM-S (`pmix:floor-criterion` and
clauses (a)–(c) in `Mixtures/PmixDominatedClauses` and `Mixtures/PmixDominatedComplete`) into
`pmix_dominated_complete`.

Note on zero multiplicities: throughout Clauses (3) and (5) (`mix_one_level_clusters`,
`IsMixHBClusterPoints`, `gt_hb_mass_second_moment_mixture`, `gt_hb_shrinking_raw_*_mixture`,
`gt_hb_near_raw_*_mixture`), simple (`1`) and double (`2`) zero multiplicities at `tStar` are the
analytic orders of the Langer-chart profile `psiTildeSrc M.rebase.toSource (c - 12 r_min) gs` at
`chartUT (c - 12 r_min) tStar`, not orders of `gs` directly on `ℝ`.

## Paper conjuncts not covered in Lean

Across `pmix_main_complete` and `pmix_dominated_complete`, every clause of `pmix:main` (1)–(5) and
`pmix:dominated` (a)–(c) is proved at the paper's exact scope and original parameter `c = n`
(including the general fixed-window `η_n e^{q D} / D → 0` and `c_n^{1/3} η_n e^{q D} / D² → 0`
criteria of `dsl:hb-mass` for **both** `pmix:dominated` and `pmix:main` via
`Mixtures/MixtureHBRawMassGeneral`), with only the following secondary refinements omitted:

1. **Theorem R (`rig:R`) and cluster-position quantitative rates:** Qualitative `(R1)`–`(R3)`
   (locally uniform profile convergence, full-line `L¹` convergence and tight tails, Hurwitz zero
   multiplicity `1` at `s₁` and `2` at `s_k` for `k ≥ 2`, and `tScale` zero spacing) and
   `u_n(t*_{k,n}) → z_k` (`o(n^{1/3})` physical position error) are covered; the quantitative
   `O(E_{c̃}^{1/6})` / `O(E_{c̃}^{1/12})` error rates of `spectral_rigidity.tex` Theorem R and the
   quantitative `O(n^{-1/18} (log n)^{1/6})` cluster-position rate in `dsl:one-level-clusters` /
   `dsl:hb-clusters` (`dual_spectrum_limit.tex:333, 396`) are proved separately, not bundled here, as `rig_R_rates_mixture` and `sr_single_level_position_rate_mixture` (`Rigidity/QuantRigidityRatesMixture`).
2. **`pmix:D1` shrinking-window refinement:** The explicit `O(r n_j^{1/3} + log n_j)` bound for
   every fixed radius `0 < r < |a₁ - a₂|` is covered (`pmix_D1`, `pmix_dominated_D1`); the remark
   refining the remainder to `o(n_j^{1/3})` along a shrinking sequence `r_j ↓ 0`
   (`positive_mixtures.tex:557`) is not formalised.
3. **`int:main` higher-cluster (`k > 1`, `e^{-α n}`) windows and integer-optimiser rigidity:** The
   sharp `n^{17/6} / (log n)^2 exp(-L(ξ_*) n - Γ_* n^{1/3})` gap and the first-cluster prefactor at
   `m₀ = 1` (together with `int_hb_integer_clusters_mixture` across all `k ≥ m₀` including
   `[t*_{k,n} - e^{-α n}, t*_{k,n} + e^{-α n}]`) are covered; separate `m₀ = 1` higher-cluster /
   integer-optimiser rigidity packaging beyond `HBIntClusterClaimMix` is not added.
4. **Positive vacuum slack `C_vac > 0` in `wone:ftlfw` (`ftlfw_hb_mixture` / `dominated_ftlfw_hb`):**
   Zero vacuum slack (`IsWeaklyFeasible`) is covered.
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
open FormalResearch.ModularBootstrap.Upper.FiniteReal FormalResearch.ModularBootstrap.Rigidity
open FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.LP

/-! ### 1. Theorem PM (`pmix:main`), Clause (5) and Complete Bundle -/

/-- **Theorem PM (`pmix:main`), Clause (5)**: intrinsic Hermite--Biehler levels (`MixHBLevelStatement`,
bounded-offset lower bound, full `int:hb-reserve` sharp linear reserve, `τ_j ≥ B_{n_j} - o(n_j^{1/3})`
vague limit and occupancy, `dsl:hb-clusters` via `IsMixHBClusterPoints` including eventual weak-extremal
existence, prescribed-site and inactive-set theorems, **all** `dsl:hb-mass` moment, off-node,
shrinking-window, exponential-slack fixed-window, and general `η e^{q D} / D` / `c^{1/3} η e^{q D} / D²`
fixed-window theorems, and `int:hb-integer`) in the original parameter `c = n`. Zero multiplicities
(`1` vs `2`) are analytic orders of `psiTildeSrc` in the rebased Langer chart `chartUT (c - 12 r_min)`. -/
structure PmixMainClause5 (M : MixtureData) : Prop where
  hb_levels : ∀ (D : ShellHBData) (F : HBSiteFamily D), MixHBLevelStatement M D F
  hb_offset_lower : ∀ (D : ShellHBData) {R_off : ℝ}, 0 ≤ R_off →
    ∃ C_star D_minus : ℝ, ∀ c : ℝ, C_star ≤ c → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      M.toSource.IsWeaklyFeasible (c / 12) T g →
      xiBar * c + cStar * |D.tm| * c ^ (1 / 3 : ℝ) - D_minus ≤ T
  hb_reserve : ∀ (D : ShellHBData) (F : HBSiteFamily D),
    (∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ M.toSource.gVac (c / 12) g}
      (M.hbB D F c)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {H : ℝ → ℝ},
      H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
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
    (∀ {ε : ℝ}, 0 < ε → ∀ {H : ℝ → ℝ}, H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
      (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ m : ℝ,
        IsGLB {s : ℝ | ∃ g : ℝ → ℝ, TestClass M.toSource (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
          (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) ∧ (∀ t, M.hbB D F c - η ≤ t → 0 ≤ g t) ∧
          s = (M.toSource.cardyNorm (c / 12) g)⁻¹ *
            ∫ t in Ioi (0 : ℝ), g t * M.toSource.cardyV (c / 12) t} m ∧
        |m - hbKappa D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)) ∧
      (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∃ R : ℝ,
        IsGreatest {r : ℝ | 0 ≤ r ∧ ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbB D F c - η))ᶜ = 0 ∧
            ENNReal.ofReal r • sourceRayMeasure M.toSource (c / 12) (M.hbB D F c - η) ≤ meas.ν} R ∧
        |R - hbKappa D / hbPN D * (c ^ (-(1 / 3 : ℝ)) * η)| ≤ ε * (c ^ (-(1 / 3 : ℝ)) * η)))
  hb_rigidity : ∀ (D : ShellHBData) (F : HBSiteFamily D) {c τ η : ℕ → ℝ},
    Tendsto c atTop atTop → Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
    ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
        ν j = meas.ν ∧ meas.ν (hbSiteSet D (F.s (c j)) ∪ Ici (τ j))ᶜ = 0) →
      (∀ᶠ j in atTop, M.hbB D F (c j) - η j ≤ τ j) →
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (ν j))
        (hbQuadMeasure D) ∧
      (∀ z ∈ D.S, z ≠ D.tm →
        Tendsto (fun j => (spectralMeasureSrc M.toSource (c j) (ν j)
          {uAiry (c j) (F.s (c j) z)}).toReal) atTop (𝓝 (hbQuadWeight D z))) ∧
      (∀ z ∈ D.S, z ≠ D.tm → ∀ᶠ j in atTop, 0 < ν j {F.s (c j) z})
  hb_inactive : ∀ (D : ShellHBData) {c : ℕ → ℝ}, Tendsto c atTop atTop →
    ∀ {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ},
      (∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)) →
      ∀ {K_E : Set ℝ}, IsCompact K_E → (∀ u ∈ K_E, 0 < (normProfile D.G (u : ℂ)).re) →
      ∀ {E : ℕ → Set ℝ}, (∀ᶠ n in atTop, IsCompact (E n)) → (∀ᶠ n in atTop, E n ⊆ Ioi 0) →
        (∀ᶠ n in atTop, ∀ t ∈ E n, uAiry (c n) t ∈ K_E) →
        ∀ᶠ n in atTop,
          constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n ∪ E n) =
            constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) ∧
          ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
            meas.ν ((hbPrescribedSet s n ∪ E n) ∪
              Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))ᶜ = 0 →
            meas.ν (E n) = 0
  hb_clusters_and_mass : ∀ (D : ShellHBData) {c : ℕ → ℝ}, Tendsto c atTop atTop →
    ∀ {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ},
      (∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)) →
      ∀ (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ} (ha_lo : hbZeroEnum D K < a)
        (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
        (CD : HbClusterData (shellHBToHermiteBiehlerData D)),
        CD = shellHbClusterData D K hK ha_lo ha_hi hb →
        let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
          M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)
        (∃ tStar : Fin CD.K → ℕ → ℝ, IsMixHBClusterPoints M D c s CD tStar) ∧
        (∀ {τ η : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ η n) →
          Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
          (∀ᶠ n in atTop, constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n ≤ τ n) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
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
              ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
                IntegrableOn (fun t =>
                    max (t - constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) 0 *
                      spectralWeightSrc M.toSource (c n) t)
                  {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r} meas.ν ∧
                ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r},
                    max (t - constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) 0 *
                      spectralWeightSrc M.toSource (c n) t ∂meas.ν ≤ C_r * η n) ∧
          (∀ (k : Fin CD.K), CD.z k ∉ D.S → ∀ {tStar : ℕ → ℝ},
            Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
            (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
              IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
                (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
              gs (tStar n) = 0 ∧
              analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
                (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2) →
            ∀ {r : ℝ}, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
            (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
            ∃ C_kr : ℝ, 0 < C_kr ∧ ∀ᶠ n in atTop,
              ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
                IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t)
                  {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r} meas.ν ∧
                ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r},
                    (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t ∂meas.ν ≤
                  C_kr * (c n) ^ ((1 : ℝ) / 3) * η n) ∧
          (∀ {K_off : Set ℝ}, IsCompact K_off → K_off ⊆ Icc CD.a CD.b →
            (∀ k : Fin CD.K, CD.z k ∉ K_off) →
            ∃ C_K : ℝ, 0 < C_K ∧ ∀ᶠ n in atTop,
              ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
                meas.ν (hbPrescribedSet s n ∪
                  Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
                spectralMeasureSrc M.toSource (c n) meas.ν K_off < ⊤ ∧
                (spectralMeasureSrc M.toSource (c n) meas.ν K_off).toReal ≤
                  C_K * η n / (c n) ^ ((1 : ℝ) / 3))) ∧
        (∀ {η h : ℕ → ℝ} (k : Fin CD.K), CD.z k = D.tm →
          (∀ᶠ n in atTop, 0 ≤ η n) →
          Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
          (∀ᶠ n in atTop, 0 < h n) → Tendsto h atTop (𝓝 0) →
          Tendsto (fun n => η n / h n) atTop (𝓝 0) →
          ∀ {r : ℝ}, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
          (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
          ∀ (ν : ℕ → Measure ℝ),
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
              meas.ν (hbPrescribedSet s n ∪
                Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
            Tendsto (fun n => (ν n (Icc
                (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - h n)
                (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) + h n))).toReal /
              (2 * Real.pi * M.toSource.cardyV (c n / 12)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
                jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
              atTop (𝓝 (CD.ω k))) ∧
        (∀ {η h : ℕ → ℝ} (k : Fin CD.K), CD.z k ∉ D.S →
          (∀ᶠ n in atTop, 0 ≤ η n) →
          Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
          (∀ᶠ n in atTop, 0 < h n) → Tendsto h atTop (𝓝 0) →
          Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0) →
          ∀ {r : ℝ}, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
          (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
          ∀ (ν : ℕ → Measure ℝ),
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
              meas.ν (hbPrescribedSet s n ∪
                Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
            (∀ {tStar : ℕ → ℝ}, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
              (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
                gs (tStar n) = 0 ∧
                analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
                  (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2) →
              Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
                (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
                atTop (𝓝 (CD.ω k))) ∧
            ∃ tStar : Fin CD.K → ℕ → ℝ,
              IsMixHBClusterPoints M D c s CD tStar ∧
              Tendsto (fun n => (ν n (Icc (tStar k n - h n) (tStar k n + h n))).toReal /
                (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) * jAiry (c n) (tStar k n)))
                atTop (𝓝 (CD.ω k))) ∧
        (∀ {η : ℕ → ℝ} {γ r : ℝ} (k : Fin CD.K), CD.z k = D.tm →
          0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
          (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
          2 * Real.pi * r / (3 * betaTip) < γ →
          (∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) →
          ∀ (ν : ℕ → Measure ℝ),
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
              meas.ν (hbPrescribedSet s n ∪
                Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
            Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
              (2 * Real.pi * M.toSource.cardyV (c n / 12)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
                jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
              atTop (𝓝 (CD.ω k))) ∧
        (∀ {η : ℕ → ℝ} {γ r : ℝ} (k : Fin CD.K), CD.z k ∉ D.S →
          0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
          (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
          2 * Real.pi * r / (3 * betaTip) < γ →
          (∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3))) →
          ∀ (ν : ℕ → Measure ℝ),
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
              meas.ν (hbPrescribedSet s n ∪
                Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
            (∀ {tStar : ℕ → ℝ}, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
              (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
                gs (tStar n) = 0 ∧
                analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
                  (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2) →
              Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
                (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
                atTop (𝓝 (CD.ω k))) ∧
            ∃ tStar : Fin CD.K → ℕ → ℝ,
              IsMixHBClusterPoints M D c s CD tStar ∧
              Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
                (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) * jAiry (c n) (tStar k n)))
                atTop (𝓝 (CD.ω k))) ∧
        (∀ {η : ℕ → ℝ} (k : Fin CD.K), CD.z k = D.tm →
          (∀ᶠ n in atTop, 0 ≤ η n) →
          Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
          ∀ {r : ℝ}, 0 < r → CD.a < D.tm - r → D.tm + r < CD.b →
          (∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|) →
          ∀ (ν : ℕ → Measure ℝ),
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
              meas.ν (hbPrescribedSet s n ∪
                Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
            Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
              nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))) /
              nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))
              atTop (𝓝 0) →
            Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
              (2 * Real.pi * M.toSource.cardyV (c n / 12)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
                jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
              atTop (𝓝 (CD.ω k))) ∧
        (∀ {η : ℕ → ℝ} (k : Fin CD.K), CD.z k ∉ D.S →
          (∀ᶠ n in atTop, 0 ≤ η n) →
          Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0) →
          ∀ {r : ℝ}, 0 < r → CD.a < CD.z k - r → CD.z k + r < CD.b →
          (∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) →
          ∀ (ν : ℕ → Measure ℝ),
            (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
              meas.ν (hbPrescribedSet s n ∪
                Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
            (∀ {tStar : ℕ → ℝ}, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
              (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
                gs (tStar n) = 0 ∧
                analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
                  (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2) →
              Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
                nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2)
                atTop (𝓝 0) →
              Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
                (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
                atTop (𝓝 (CD.ω k))) ∧
            ((∀ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
              (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
                IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
                  (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
                gs (tStar n) = 0 ∧
                analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
                  (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2) →
              Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
                nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2)
                atTop (𝓝 0)) →
              ∃ tStar : Fin CD.K → ℕ → ℝ,
                IsMixHBClusterPoints M D c s CD tStar ∧
                Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
                  (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) * jAiry (c n) (tStar k n)))
                  atTop (𝓝 (CD.ω k))))
  hb_integer : ∀ (D : ShellHBData) (F : HBSiteFamily D),
    (∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (constrainedIntGapsS M.toSource c (hbSiteSet D (F.s c))) (M.hbIntThreshold D F c) ∧
      0 ≤ M.hbB D F c - M.hbIntThreshold D F c ∧
      M.hbB D F c - M.hbIntThreshold D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3))) ∧
    (∀ᶠ c : ℝ in atTop,
      (∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbIntThreshold D F c))ᶜ = 0 ∧
          IsIntegerCounting meas.ν) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbIntThreshold D F c))ᶜ = 0 →
          ∀ z ∈ D.S, z ≠ D.tm → 1 ≤ meas.ν.real {F.s c z}) ∧
    (∀ {c : ℕ → ℝ}, Tendsto c atTop atTop →
      ∀ (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ} (ha_lo : hbZeroEnum D K < a)
        (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
        (CD : HbClusterData (shellHBToHermiteBiehlerData D)),
        CD = shellHbClusterData D K hK ha_lo ha_hi hb →
        ∀ {ν : ℕ → Measure ℝ},
          (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
            IsIntegerCounting meas.ν ∧
            meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (M.hbIntThreshold D F (c n)))ᶜ = 0) →
          HBIntClusterClaimMix M D F c CD ν)

/-- **Complete Theorem PM (`pmix:main`) package** (`positive_mixtures.tex:66–113`) for a positive
finite mixture `M : MixtureData` at the original parameter `c = n`, bundling Clauses (1)–(5).

Paper conjuncts not bundled here or not covered:
* the quantitative Theorem R (`rig:R`) and one-level cluster-position rates, which are proved
  separately as `rig_R_rates_mixture` and `sr_single_level_position_rate_mixture` (`Rigidity/QuantRigidityRatesMixture`);
* the `pmix:D1` shrinking-window refinement `o(n_j^{1/3})` along `r_j ↓ 0` (fixed `r` with explicit
  `O(r n_j^{1/3} + log n_j)` constants is covered);
* separate `m₀ = 1` higher-cluster / integer-optimiser rigidity packaging in `int:main` beyond
  `HBIntClusterClaimMix`, and positive vacuum slack `C_vac > 0` in `wone:ftlfw`
  (`ftlfw_hb_mixture`).
(Both the exponential slack bound `0 ≤ η_n ≤ exp(-γ c_n^{1/3})` and the general fixed-window
`η_n e^{q D} / D → 0` and `c_n^{1/3} η_n e^{q D} / D² → 0` criteria of `dsl:hb-mass` **are** covered
in `clause5.hb_clusters_and_mass`.) -/
structure PmixMainComplete (M : MixtureData) : Prop where
  clause1 : PmixMainClause1 M
  clause2 : PmixMainClause2 M
  clause3 : PmixMainClause3 M
  clause4 : PmixMainClause4 M
  clause5 : PmixMainClause5 M

/-- **Theorem PM (`pmix:main`), complete Lean assembly**: every positive finite mixture
`M : MixtureData` satisfies Clauses (1)–(5) of `PmixMainComplete M`.

Not bundled: the Theorem R (`rig:R`) and cluster-position quantitative rates (proved separately as
`rig_R_rates_mixture` and `sr_single_level_position_rate_mixture` (`Rigidity/QuantRigidityRatesMixture`)). Not covered: the `pmix:D1`
shrinking-window refinement `r_j ↓ 0`, separate `m₀ = 1` higher-cluster / integer-optimiser rigidity
beyond `HBIntClusterClaimMix`, and positive vacuum slack `C_vac > 0` in `wone:ftlfw` (see
`PmixMainComplete` docstring). -/
theorem pmix_main_complete (M : MixtureData) : PmixMainComplete M where
  clause1 := pmix_main_clause1 M
  clause2 := pmix_main_clause2 M
  clause3 := pmix_main_clause3 M
  clause4 := pmix_main_clause4 M
  clause5 :=
    { hb_levels := fun D F => mix_hb_levels M D F
      hb_offset_lower := fun D {_} hR => ftlfw_hb_mixture M D hR
      hb_reserve := fun D F =>
        ⟨int_hb_reserve_weak_mixture M D F,
          fun {_} hε0 hε1 {_} hHo =>
            ⟨int_hb_reserve_lower_mixture M D F hε0 hε1 hHo,
              int_hb_reserve_measure_mixture M D F hε0 hε1 hHo⟩,
          fun {_} hε0 {_} hHo =>
            ⟨int_hb_reserve_sharp_inf_mixture M D F hε0 hHo,
              int_hb_reserve_sharp_R_mixture M D F hε0 hHo⟩⟩
      hb_rigidity := fun D F {_ _ _} hc hη {_} hν hτ => mix_hb_rigidity_of_B M D F hc hη hν hτ
      hb_inactive := fun D {_} hc {_} hs {_} hKc hKp {_} hEc hEp hEi =>
        gt_hb_clusters_inactive_mixture M D hc hs hKc hKp hEc hEp hEi
      hb_clusters_and_mass := fun D {_} hc {_} hs K hK {_ _} ha_lo ha_hi hb CD hCD =>
        ⟨gt_hb_clusters_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD,
          fun {_ _} hη0 hηo hτ =>
            gt_hb_clusters_prescribed_raw_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD hη0 hηo hτ,
          fun {_} hη0 hηo =>
            ⟨fun {_} hr ha' hb' hsep =>
              gt_hb_mass_first_moment_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                hη0 hηo hr ha' hb' hsep,
            fun k hkS {_} htS htz {_} hr ha' hb' hsep =>
              gt_hb_mass_second_moment_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                hη0 hηo k hkS htS htz hr ha' hb' hsep,
            fun {_} hKc hKs hKd =>
              gt_hb_mass_off_node_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                hη0 hηo hKc hKs hKd⟩,
          fun {_ _} k hk hη0 hηo hh0 hho hηh {_} hr ha' hb' hsep ν hν =>
            gt_hb_shrinking_raw_terminal_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
              hη0 hηo hh0 hho hηh k hk hr ha' hb' hsep ν hν,
          fun {_ _} k hkS hη0 hηo hh0 hho hrate {_} hr ha' hb' hsep ν hν =>
            ⟨fun {_} htS htz =>
              gt_hb_shrinking_raw_double_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                hη0 hηo hh0 hho hrate k hkS htS htz hr ha' hb' hsep ν hν,
            gt_hb_shrinking_raw_nonS_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
              hη0 hηo hh0 hho hrate k hkS hr ha' hb' hsep ν hν⟩,
          fun {_} {_ _} k hk hr ha' hb' hsep hγ hη ν hν =>
            gt_hb_near_raw_terminal_exp_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
              k hk hr ha' hb' hsep hγ hη ν hν,
          fun {_} {_ _} k hkS hr ha' hb' hsep hγ hη ν hν =>
            ⟨fun {_} htS htz =>
              gt_hb_near_raw_double_exp_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                k hkS htS htz hr ha' hb' hsep hγ hη ν hν,
            gt_hb_near_raw_double_exp_nonS_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
              k hkS hr ha' hb' hsep hγ hη ν hν⟩,
          fun {_} k hk hη0 hηo {_} hr ha' hb' hsep ν hν hnear =>
            gt_hb_near_raw_terminal_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
              hη0 hηo k hk hr ha' hb' hsep ν hν hnear,
          fun {_} k hkS hη0 hpow {_} hr ha' hb' hsep ν hν =>
            ⟨fun {_} htS htz hnear =>
              gt_hb_near_raw_double_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                hη0 hpow k hkS htS htz hr ha' hb' hsep ν hν hnear,
            fun hnear =>
              gt_hb_near_raw_double_nonS_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
                hη0 hpow k hkS hr ha' hb' hsep ν hν hnear⟩⟩
      hb_integer := fun D F =>
        ⟨int_hb_integer_gap_mixture M D F, int_hb_integer_optimiser_mixture M D F,
          fun {_} hc K hK {_ _} ha_lo ha_hi hb CD hCD {_} hν =>
            int_hb_integer_clusters_mixture M D F hc K hK ha_lo ha_hi hb CD hCD hν⟩ }

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_complete

/-! ### 2. Corollary PM-S (`pmix:dominated`), Complete Top-Level Theorem -/

/-- **Corollary PM-S (`pmix:dominated`), complete Lean assembly** (`positive_mixtures.tex:675–693`):
every compactly supported signed Borel shift source `src : ShiftSource` satisfying
`0 < src.zeroMass` (`λ({0}) > 0`) and `∀ x > 0, 0 < src.ampl x` (`A(x) > 0`) satisfies the
uniform-floor equivalence `pmix:floor-criterion` and Clauses (a)–(c) of
`PmixDominatedComplete src hZ hA` (`Mixtures/PmixDominatedComplete`) with `n' = n` (no rebasing).

Not bundled: the quantitative Theorem R (`rig:R`) and one-level cluster-position rates (proved
separately as `rig_R_rates_dominated` and `sr_single_level_position_rate_dominated`). Not covered: the `pmix:D1` shrinking-window refinement `r_j ↓ 0`, separate `m₀ = 1`
higher-cluster / integer-optimiser rigidity beyond `HBIntClusterClaim`, and positive vacuum slack
`C_vac > 0` in `dominated_ftlfw_hb`. -/
theorem pmix_dominated_complete (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : PmixDominatedComplete src hZ hA :=
  pmix_dominated_complete_core src hZ hA

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_complete

end FormalResearch.ModularBootstrap.Mixtures
