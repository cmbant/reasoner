module

public import FormalResearch.ModularBootstrap.Mixtures.HBClustersVague
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcClusters
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcExtras
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcMassOffNode

/-!
# Common exact clusters and near-optimal masses at every strict Hermite-Biehler level, common sources
(`dsl:hb-clusters`, `dsl:hb-mass`)

`dual_spectrum_limit.tex`, Theorem E'-HB (`dsl:hb-clusters`) (a), (b) and Proposition E'-HB-M (`dsl:hb-mass`) for a
`CommonSource` (`pmix:rigidity`, `pmix:dominated`: mixtures and dominated sources, in particular every
`FixedWeightProblem` via `CommonSource.ofProblem`), every strict Hermite-Biehler level `D : ShellHBData`, the window
datum `shellHbClusterData D K` (any `K ≥ |D.S|`, any `a, b` isolating the first `K` zeros of `N`) and prescribed sites
`s_{i,n} = ξ̄ c_n - c_* z_i c_n^{1/3} + o(c_n^{1/3})` along any charges `c_n → ∞`.  Each is the corresponding
common-source theorem (`hb_clusters_src`, `hb_clusters_prescribed_raw_src`, `hb_clusters_inactive_src`,
`hb_mass_first_moment_src`, `hb_mass_second_moment_src`, `hb_mass_off_node_src`) with its hypotheses `hs_pos`, `hs_tend`,
`hB_tend`, `hvag` discharged by `hbSites_pos`, `hbSites_tend`, `hbSitesSrc_B_tend` (`src_hb_threshold_seq`) and
`hbSitesSrc_vague` (`src_hb_vagueLimit`), exactly as `Mixtures/HBClustersFW` does at fixed weight; the conclusions are
those of the fixed-weight headlines `gt_hb_*_fixedWeight` with `prob.nullPoly(e^{-4π ξ*})` replaced by the source
amplitude `C.src.ampl ξ*` and `AdmissibleCrossingMeasure prob` by `SourceCrossingMeasure C.src`.

Scope: all hypotheses of the paper's statements; the amplitude is `C.src.ampl`.  Not covered here: the shrinking-window
and fixed-window raw-mass clauses (`dsl:hb-shrinking-raw`, `dsl:hb-near-raw`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

/-- **`dsl:hb-clusters` (a), common source, every strict Hermite-Biehler level** (Theorem E'-HB): for `D : ShellHBData`,
`K ≥ |D.S|`, a window `(a, b)` with `t_K < a < t_{K-1}`, `t_0 < b`, charges `c_n → ∞` and sites
`s_{i,n} = ξ̄ c_n - c_* z_i c_n^{1/3} + o(c_n^{1/3})`: the cluster positions `tStar k n` (common to all attaining
crossing measures), simple zeros on `D.S` and double zeros off it, `tStar k n = B_n` at `z_k = t_m`, the common support
in the window and the weight and raw-mass limits.  The conclusion is that of `hb_clusters_src` for
`CD = shellHbClusterData D K`; all four inputs of `hb_clusters_src` are proved.  Scope: every `CommonSource`. -/
theorem gt_hb_clusters_src (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb) :
    ∃ tStar : Fin CD.K → ℕ → ℝ,
      (∀ k : Fin CD.K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (CD.z k)) ∧
        Tendsto (fun n => chartUT (c n) (tStar k n)) atTop (𝓝 (CD.z k))) ∧
      (∀ᶠ n in atTop,
        StrictMono (fun k => tStar k n) ∧
        (∀ k : Fin CD.K, 0 < tStar k n) ∧
        (∀ k : Fin CD.K, CD.z k = D.tm →
          tStar k n = constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) ∧
        (∀ (k : Fin CD.K) (hmem : CD.z k ∈ D.S ∧ CD.z k ≠ D.tm),
          tStar k n = s ⟨CD.z k, hmem⟩ n)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
          (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
        ∀ k : Fin CD.K, gs (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar k n) : ℂ) =
            if CD.z k ∈ D.S then 1 else 2) ∧
      (∀ a' b' : ℝ, CD.a < a' → a' < CD.z ⟨CD.K - 1, Nat.sub_lt CD.hK zero_lt_one⟩ →
        CD.z ⟨0, CD.hK⟩ < b' → b' < CD.b →
        ∀ᶠ n in atTop, ∀ meas : SourceCrossingMeasure C.src (c n / 12),
          meas.ν (hbPrescribedSet s n ∪
            Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
          (∀ k : Fin CD.K, 0 < meas.ν {tStar k n}) ∧
          meas.ν ({t ∈ Ioi (0 : ℝ) | uAiry (c n) t ∈ Icc a' b'} \
            Set.range (fun k => tStar k n)) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ meas : SourceCrossingMeasure C.src (c n / 12),
          meas.ν (hbPrescribedSet s n ∪
            Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
          ∀ k : Fin CD.K,
            |spectralWeightSrc C.src (c n) (tStar k n) * (meas.ν {tStar k n}).toReal - CD.ω k| ≤ ε) ∧
      (let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
        C.src.ampl xiStar / (Real.sqrt 3 * betaTip)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ meas : SourceCrossingMeasure C.src (c n / 12),
          meas.ν (hbPrescribedSet s n ∪
            Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
          ∀ k : Fin CD.K,
            let bk := tStar k n - xiBar * c n + cStar * CD.z k * (c n) ^ ((1 : ℝ) / 3)
            |(meas.ν {tStar k n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
                (2 * Real.pi * CD.z k / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * bk)) - 1| ≤ ε) := by
  subst hCD
  exact hb_clusters_src C (shellHBToHermiteBiehlerData D) _ hc (hbSites_pos D hc hs) (hbSites_tend D hc hs)
    (hbSitesSrc_B_tend D hc hs C)
    (by
      intro ν_seq hν g hg hcs hsub
      exact hbSitesSrc_vague C D hc hs K hK ha_lo ha_hi hb
        (τ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n))
        (fun ε hε => hbSitesSrc_lower_B C D hc hs hε) ν_seq hν g hg hcs hsub)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_clusters_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_clusters_src

/-- **`dsl:hb-clusters` (a), near-optimal prescribed sites** (raw mass `dsl:hb-raw` at the prescribed sites for crossing
measures on `F_n ∪ [τ_n, ∞)` with `τ_n ≥ B_n - η_n`, `η_n = o(c_n^{1/3})`), common source, every strict level: the
conclusion of `hb_clusters_prescribed_raw_src` with all inputs proved. -/
theorem gt_hb_clusters_prescribed_raw_src (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {τ : ℕ → ℝ} {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hτ_lb : ∀ᶠ n in atTop, constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n ≤ τ n) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
      C.src.ampl xiStar / (Real.sqrt 3 * betaTip)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (τ n))ᶜ = 0 →
        ∀ (i : HbNodes (shellHBToHermiteBiehlerData D)) (k : Fin CD.K), CD.z k = i.1 →
          let bi := s i n - xiBar * c n + cStar * i.1 * (c n) ^ ((1 : ℝ) / 3)
          |(meas.ν {s i n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
              (2 * Real.pi * i.1 / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * bi)) - 1| ≤ ε := by
  subst hCD
  exact hb_clusters_prescribed_raw_src C (shellHBToHermiteBiehlerData D) _ hc (hbSites_pos D hc hs) (hbSites_tend D hc hs)
    (hbSitesSrc_B_tend D hc hs C)
    (η := η) (τ := τ) hη_nn hη_o hτ_lb
    (by
      intro ν_seq hν g hg hcs hsub
      exact hbSitesSrc_vague C D hc hs K hK ha_lo ha_hi hb
        (τ := fun n => min (τ n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
        (fun ε hε => hbSitesSrc_lower_of_sub_eta C D hc hs hη_o
          ((hτ_lb.and hη_nn).mono fun n h => le_min h.1 (by linarith [h.2])) hε)
        ν_seq hν g hg hcs hsub)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_clusters_prescribed_raw_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_clusters_prescribed_raw_src

/-- **`dsl:hb-clusters` (b), common source, every strict level**: additional compact sets of allowed sites `E_n` whose Airy
images lie in a fixed compact subset of `{u : G_N(u) > 0}` are inactive for large `n`.  The conclusion of
`hb_clusters_inactive_src` with all inputs proved. -/
theorem gt_hb_clusters_inactive_src (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {K_E : Set ℝ} (hKE_comp : IsCompact K_E)
    (hKE_pos : ∀ u ∈ K_E, 0 < (normProfile D.G (u : ℂ)).re)
    {E : ℕ → Set ℝ} (hE_comp : ∀ᶠ n in atTop, IsCompact (E n))
    (hE_pos : ∀ᶠ n in atTop, E n ⊆ Ioi 0)
    (hE_img : ∀ᶠ n in atTop, ∀ t ∈ E n, uAiry (c n) t ∈ K_E) :
    ∀ᶠ n in atTop,
      constrainedThresholdS C.src (c n) (hbPrescribedSet s n ∪ E n) =
        constrainedThresholdS C.src (c n) (hbPrescribedSet s n) ∧
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν ((hbPrescribedSet s n ∪ E n) ∪
          Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))ᶜ = 0 →
        meas.ν (E n) = 0 :=
  hb_clusters_inactive_src C (shellHBToHermiteBiehlerData D) hc (hbSites_pos D hc hs) (hbSites_tend D hc hs)
    (hbSitesSrc_B_tend D hc hs C)
    hKE_comp hKE_pos hE_comp hE_pos hE_img

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_clusters_inactive_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_clusters_inactive_src

/-- **`dsl:hb-mass`, first moment at the terminal node `t_m`** (common source, every strict level): the conclusion of
`hb_mass_first_moment_src` with all inputs proved. -/
theorem gt_hb_mass_first_moment_src (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ k : Fin CD.K, CD.z k ≠ D.tm → r < |CD.z k - D.tm|) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
            spectralWeightSrc C.src (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r},
            max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
              spectralWeightSrc C.src (c n) t ∂meas.ν ≤ C_r * η n := by
  subst hCD
  exact hb_mass_first_moment_src C (shellHBToHermiteBiehlerData D) _ hc (hbSites_pos D hc hs) (hbSites_tend D hc hs)
    (hbSitesSrc_B_tend D hc hs C)
    hη_nn hη_o
    (by
      intro ν_seq hν g hg hcs hsub
      exact hbSitesSrc_vague C D hc hs K hK ha_lo ha_hi hb
        (τ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n)
        (fun ε hε => hbSitesSrc_lower_of_sub_eta C D hc hs hη_o (Eventually.of_forall fun _ => le_rfl) hε)
        ν_seq hν g hg hcs hsub)
    hr_pos hr_a hr_b hr_sep

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_mass_first_moment_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_mass_first_moment_src

/-- **`dsl:hb-mass`, second moment at a double node `z_k ∉ D.S`** (common source, every strict level): the conclusion of
`hb_mass_second_moment_src` with all inputs proved. -/
theorem gt_hb_mass_second_moment_src (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {tStar : ℕ → ℝ} (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) :
    ∃ C_kr : ℝ, 0 < C_kr ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r},
            (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂meas.ν ≤
          C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
  subst hCD
  exact hb_mass_second_moment_src C (shellHBToHermiteBiehlerData D) _ hc (hbSites_pos D hc hs) (hbSites_tend D hc hs)
    (hbSitesSrc_B_tend D hc hs C)
    hη_nn hη_o
    (by
      intro ν_seq hν g hg hcs hsub
      exact hbSitesSrc_vague C D hc hs K hK ha_lo ha_hi hb
        (τ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n)
        (fun ε hε => hbSitesSrc_lower_of_sub_eta C D hc hs hη_o (Eventually.of_forall fun _ => le_rfl) hε)
        ν_seq hν g hg hcs hsub)
    k hkS htStar_tend htStar_zero hr_pos hr_a hr_b hr_sep

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_mass_second_moment_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_mass_second_moment_src

/-- **`dsl:hb-mass`, off-node compact mass bound** (common source, every strict level): the conclusion of
`hb_mass_off_node_src` with all inputs proved. -/
theorem gt_hb_mass_off_node_src (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {K_off : Set ℝ} (hK_comp : IsCompact K_off) (hK_sub : K_off ⊆ Icc CD.a CD.b)
    (hK_disj : ∀ k : Fin CD.K, CD.z k ∉ K_off) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        spectralMeasureSrc C.src (c n) meas.ν K_off < ⊤ ∧
        (spectralMeasureSrc C.src (c n) meas.ν K_off).toReal ≤ C_K * η n / (c n) ^ ((1 : ℝ) / 3) := by
  subst hCD
  exact hb_mass_off_node_src C (shellHBToHermiteBiehlerData D) _ hc (hbSites_pos D hc hs) (hbSites_tend D hc hs)
    (hbSitesSrc_B_tend D hc hs C)
    hη_nn hη_o
    (by
      intro ν_seq hν g hg hcs hsub
      exact hbSitesSrc_vague C D hc hs K hK ha_lo ha_hi hb
        (τ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n)
        (fun ε hε => hbSitesSrc_lower_of_sub_eta C D hc hs hη_o (Eventually.of_forall fun _ => le_rfl) hε)
        ν_seq hν g hg hcs hsub)
    hK_comp hK_sub hK_disj

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_mass_off_node_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_mass_off_node_src

end FormalResearch.ModularBootstrap.Mixtures
