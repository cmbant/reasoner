module

public import FormalResearch.ModularBootstrap.Mixtures.HBClustersInputs
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge

/-!
# The vague-limit input `hvag` of the fixed-weight cluster and mass theorems

`hbSitesSrc_vague` (`hbSites_vague` for a fixed-weight problem): for crossing measures `ν_n` of a common source on `F_n ∪ [τ_n, ∞)` (sites
`s_{i,n} = ξ̄ c_n - c_* z_i c_n^{1/3} + o(c_n^{1/3})`, `τ_n ≥ ξ̄ c_n - c_* t_m c_n^{1/3} - o(c_n^{1/3})`), the
Cardy-normalised measures `μ_{ν_n}` satisfy `∫ g dμ_{ν_n} → Σ_k ω_k g(z_k)` for continuous `g` with compact support
in the window `(a, b)` of `shellHbClusterData D K`.  `hbSitesSrc_vague` is `src_hb_vagueLimit`; `hbSites_vague` is the case `CommonSource.ofProblem prob`,
with `hbQuadMeasure D` evaluated on the window (`integral_hbQuad_window`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.Blowup

/-- `hbQuadMeasure D` against a test supported in the window of `shellHbClusterData D K`:
`∫ g d(Σ_n ω_n δ_{t_n}) = Σ_{k<K} ω_k g(z_k)`. -/
lemma integral_hbQuad_window (D : ShellHBData) (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    {g : ℝ → ℝ} (hg : Continuous g) (hsub : tsupport g ⊆ Ioo a b) :
    ∫ u, g u ∂(hbQuadMeasure D) =
      ∑ k : Fin (shellHbClusterData D K hK ha_lo ha_hi hb).K,
        (shellHbClusterData D K hK ha_lo ha_hi hb).ω k * g ((shellHbClusterData D K hK ha_lo ha_hi hb).z k) := by
  have := isLocallyFiniteMeasure_hbQuadMeasure D
  have hout : ∀ n ∉ Finset.range K, g (hbZeroEnum D n) = 0 := fun n hn => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := (hsub h).1
    have hle : hbZeroEnum D n ≤ hbZeroEnum D K :=
      (hbZeroEnum_spec D).1.antitone (not_lt.mp (fun hlt => hn (Finset.mem_range.2 hlt)))
    linarith
  rw [integral_eq_sum_hbAtoms_finset D (hbQuadMeasure_compl_range D) hg (Finset.range K) hout,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FoldTip.hbQuadMeasure_singleton, ENNReal.toReal_ofReal (hbQuadWeight_pos D k).le]
  change g (hbZeroEnum D k) * hbQuadWeight D (hbZeroEnum D k) =
    hbQuadWeight D (hbZeroEnum D k) * g (hbZeroEnum D k)
  ring

private instance (D : ShellHBData) : Finite (HbNodes (shellHBToHermiteBiehlerData D)) :=
  Finite.of_injective (fun i : HbNodes (shellHBToHermiteBiehlerData D) => (⟨i.1, i.2.1⟩ : D.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

section vague

variable (C : CommonSource) (prob : FixedWeightProblem) (D : ShellHBData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
  {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
  (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))

include hc hs

/-- **Vague limit at the prescribed sites** (`dsl:hb-clusters` input, common source): the `hvag` hypothesis of
`hb_clusters_src`, `hb_clusters_prescribed_raw_src` and `hb_mass_*_src`, for the window datum
`shellHbClusterData D K`. -/
theorem hbSitesSrc_vague (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    {τ : ℕ → ℝ} (hτ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤ τ n) :
    ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
        ν_seq n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪ Ici (τ n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
        tsupport g ⊆ Ioo (shellHbClusterData D K hK ha_lo ha_hi hb).a (shellHbClusterData D K hK ha_lo ha_hi hb).b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasureSrc C.src (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin (shellHbClusterData D K hK ha_lo ha_hi hb).K,
            (shellHbClusterData D K hK ha_lo ha_hi hb).ω k * g ((shellHbClusterData D K hK ha_lo ha_hi hb).z k))) := by
  intro ν_seq hν g hg hcs hsub
  classical
  have hsite_pos : ∀ᶠ n in atTop, ∀ z ∈ D.S, z ≠ D.tm → 0 < hbSiteFun D s n z := by
    have hall : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), 0 < s i n :=
      eventually_all.2 fun i => hbSites_pos D hc hs i
    filter_upwards [hall] with n hn z hz hzt
    rw [hbSiteFun_of_mem D s n ⟨hz, hzt⟩]
    exact hn ⟨z, hz, hzt⟩
  have hτpos : ∀ᶠ n in atTop, 0 < τ n := by
    filter_upwards [hτ 1 one_pos, hc.eventually (eventually_le_levelTime (-cStar * D.tm - 1) 1)]
      with n h1 h2
    linarith
  have hev := hν.and (hsite_pos.and (hτpos.and ((hc.eventually_gt_atTop 0).and
    (hc.eventually_ge_atTop (12 * C.a₀)))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsh : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  have hex : ∀ j, ∃ m : SourceCrossingMeasure C.src (c (j + N) / 12),
      ν_seq (j + N) = m.ν ∧ m.ν (hbPrescribedSet s (j + N) ∪ Ici (τ (j + N)))ᶜ = 0 :=
    fun j => (hN (j + N) (by omega)).1
  choose m hm using hex
  let S : SrcHBSequence C D :=
    { c := fun j => c (j + N)
      meas := m
      s := fun j => hbSiteFun D s (j + N)
      τ := fun j => τ (j + N)
      tendsto_c := hc.comp hsh
      c_pos := fun j => (hN (j + N) (by omega)).2.2.2.1
      shift_le := fun j => (hN (j + N) (by omega)).2.2.2.2
      s_pos := fun j => (hN (j + N) (by omega)).2.1
      τ_pos := fun j => (hN (j + N) (by omega)).2.2.1
      supp := fun j => by
        rw [hbSiteSet_hbSiteFun]
        exact (hm j).2
      s_asymp := fun z hz hzt ε hε => hsh.eventually (hbSiteAsymp_hbSiteFun D hs z hz hzt ε hε)
      τ_lower := fun ε hε => hsh.eventually (hτ ε hε) }
  have hvl := src_hb_vagueLimit C D S g hg hcs
  have hμ : ∀ j, S.μ j = spectralMeasureSrc C.src (c (j + N)) (ν_seq (j + N)) := fun j => by
    rw [(hm j).1]
    rfl
  have h1 : Tendsto (fun j => ∫ u, g u ∂(spectralMeasureSrc C.src (c (j + N)) (ν_seq (j + N)))) atTop
      (𝓝 (∫ u, g u ∂(hbQuadMeasure D))) := by
    refine hvl.congr fun j => ?_
    rw [hμ]
  rw [integral_hbQuad_window D K hK ha_lo ha_hi hb hg hsub] at h1
  exact (tendsto_add_atTop_iff_nat (f := fun n => ∫ u, g u ∂(spectralMeasureSrc C.src (c n) (ν_seq n))) N).1 h1

/-- **Vague limit at the prescribed sites** (`dsl:hb-clusters` input, fixed weight): the `hvag` hypothesis of
`hb_clusters`, `hb_clusters_prescribed_raw` and `hb_mass_*`, for the window datum `shellHbClusterData D K`
(`hbSitesSrc_vague` for `CommonSource.ofProblem prob`). -/
theorem hbSites_vague (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    {τ : ℕ → ℝ} (hτ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤ τ n) :
    ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12),
        ν_seq n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪ Ici (τ n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
        tsupport g ⊆ Ioo (shellHbClusterData D K hK ha_lo ha_hi hb).a (shellHbClusterData D K hK ha_lo ha_hi hb).b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure prob (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin (shellHbClusterData D K hK ha_lo ha_hi hb).K,
            (shellHbClusterData D K hK ha_lo ha_hi hb).ω k * g ((shellHbClusterData D K hK ha_lo ha_hi hb).z k))) := by
  intro ν_seq hν g hg hcs hsub
  have key := hbSitesSrc_vague (CommonSource.ofProblem prob) D hc hs K hK ha_lo ha_hi hb hτ ν_seq
    (by
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      exact ⟨SourceCrossingMeasure.ofAdmissible meas, h1, h2⟩) g hg hcs hsub
  simpa only [CommonSource.ofProblem_src, spectralMeasureSrc_ofProblem] using key

end vague

/-- The lower bound on the support threshold needed by `hbSites_vague` for `τ_n = B_n - η_n` or any `τ_n ≥ B_n - η_n`
with `η_n = o(c_n^{1/3})`, `η_n ≥ 0` (any common source). -/
lemma hbSitesSrc_lower_of_sub_eta (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {η τ : ℕ → ℝ} (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hτ : ∀ᶠ n in atTop, constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n ≤ τ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤ τ n := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsmall : ∀ᶠ n in atTop, η n / (c n) ^ ((1 : ℝ) / 3) < ε / 2 :=
    hη_o.eventually (gt_mem_nhds hε2)
  filter_upwards [hbSitesSrc_B_bounds D hc hs C hε2, hsmall, hτ, hc.eventually_gt_atTop 0]
    with n hB hsm hτn hcn
  have h3 : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcn _
  have hη : η n < ε / 2 * (c n) ^ ((1 : ℝ) / 3) := by
    rwa [div_lt_iff₀ h3] at hsm
  have e : levelTime (-cStar * D.tm - ε / 2) (c n) - levelTime (-cStar * D.tm - ε) (c n) =
      ε / 2 * (c n) ^ ((1 : ℝ) / 3) := by
    rw [levelTime_sub]; ring
  linarith [hB.1]

/-- The lower bound `B_n ≥ ξ̄ c_n - c_* t_m c_n^{1/3} - o(c_n^{1/3})` as the hypothesis of `hbSitesSrc_vague` with `τ = B`. -/
lemma hbSitesSrc_lower_B (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤
      constrainedThresholdS C.src (c n) (hbPrescribedSet s n) := by
  filter_upwards [hbSitesSrc_B_bounds D hc hs C hε] with n hn using hn.1

/-- Fixed-weight form of `hbSitesSrc_lower_of_sub_eta`. -/
lemma hbSites_lower_of_sub_eta (prob : FixedWeightProblem) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {η τ : ℕ → ℝ} (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hτ : ∀ᶠ n in atTop, constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n ≤ τ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤ τ n :=
  hbSitesSrc_lower_of_sub_eta (CommonSource.ofProblem prob) D hc hs hη_o
    (by simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using hτ) hε

/-- Fixed-weight form of `hbSitesSrc_lower_B`. -/
lemma hbSites_lower_B (prob : FixedWeightProblem) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤
      constrainedThreshold prob (c n) (hbPrescribedSet s n) := by
  simpa only [CommonSource.ofProblem_src, ofProblem_constrainedThresholdS] using
    hbSitesSrc_lower_B (CommonSource.ofProblem prob) D hc hs hε

end FormalResearch.ModularBootstrap.Mixtures
