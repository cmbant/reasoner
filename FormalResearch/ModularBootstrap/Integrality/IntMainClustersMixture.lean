module

public import FormalResearch.ModularBootstrap.Integrality.IntMainClusters
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerClustersMixture
public import FormalResearch.ModularBootstrap.Mixtures.MixtureD1
public import FormalResearch.ModularBootstrap.Mixtures.MixtureOneLevelComplete
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBLevels
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBClusters
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBRawMass
public import FormalResearch.ModularBootstrap.Integrality.HBIntegerMixture

/-!
# `int:main` (Theorem INT-3), clusters and rigidity of the integer optimisers for positive finite mixtures

Source: `integrality.tex`, Theorem INT-3 (`int:main`), clauses (i)--(iii) for a positive finite mixture in
setting `(H_{w,mix})`, in the original parameter `c = n`.  This is the mixture companion of
`Integrality/IntMainClusters.lean`: the canonical Airy datum `ShellHBData.airy` with
`int_hb_integer_clusters_mixture` (`HBIntClusterClaimMix`), with `M.hbB = M.toSource.T_V`
(`MixtureData.hbB_airy`) and `M.hbIntThreshold = constrainedIntThresholdS M.toSource · ∅`.

* `int_main_clusters_mixture`: for each node `k` (the paper's `k + 1`), the common cluster positions `t*_{k,n}`
  of the real attaining measures (`gt_hb_clusters_mixture`; `t*_{0,n} = T_mix(c_n)` eventually) with
  `u_n(t*_{k,n}) → a_{k+1}`, the real normalised atoms `→ ω_k = 1/Ai'(a_{k+1})^2`, and the integer optimiser
  mass in every fixed isolating Airy window and in `[t* ± e^{-α c_n}]` (`α < L(ξ_*)` for `k = 0`,
  `α < L(ξ_*)/2` for `k ≥ 1`) with normalised mass `spectralWeightSrc M.toSource · ν(·) → ω_k`.  For `k = 0` it
  uses `int_hb_integer_clusters_mixture`; for `k ≥ 1` it applies the real raw-mass results
  `gt_hb_near_raw_double_exp_mixture`, `gt_hb_shrinking_raw_double_mixture` to the integer spectra, with
  `η_n = B_n - B_n^ℤ` from `int_hb_integer_gap_mixture`, at the cluster points of the real optimum.
* `int_main_cluster_mass_equiv_mixture`: the real-atom form `ν_n(W)/μ_n({t*_{k,n}}) → 1`.
* `int_main_rigidity_mixture`: Airy spectral rigidity (`pmix:rigidity`(a), `sr:Sigma`, `pmix:D1`) of the integer
  optimisers: `τ = T_* + o(c^{1/3})`, vague convergence of the Cardy-normalised spectral measures to the Airy
  measure, no escaping pairing mass, first-node mass, and the `D_1(r)` log bound; all in the original chart.

All statements are **proved**.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.Upper.Assembly FormalResearch.ModularBootstrap.TipFront
  FormalResearch.Special FormalResearch.SignUncertainty

lemma hbIntThreshold_airy_mixture (M : MixtureData) (c : ℝ) :
    M.hbIntThreshold ShellHBData.airy airySiteFamily c = constrainedIntThresholdS M.toSource c ∅ := by
  unfold MixtureData.hbIntThreshold
  rw [hbSiteSet_airy]

/-- Mixture form of `hb_int_support`: the integer spectra as crossing measures for the real raw-mass results,
with `η_n = B_n - B_n^ℤ`, `B_n = M.hbB D F c_n`. -/
lemma hb_int_support_mixture {M : MixtureData} {D : ShellHBData} {F : HBSiteFamily D} {c : ℕ → ℝ}
    {ν : ℕ → Measure ℝ} {η : ℕ → ℝ} (hη : ∀ n, η n = M.hbB D F (c n) - M.hbIntThreshold D F (c n))
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (hbSiteSet D (F.s (c n)) ∪ Ici (M.hbIntThreshold D F (c n)))ᶜ = 0) :
    ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet (hbSeqSites D F c) n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet (hbSeqSites D F c) n) - η n))ᶜ = 0 := by
  filter_upwards [hν] with n hn
  obtain ⟨meas, hνn, -, hsupp⟩ := hn
  refine ⟨meas, hνn, ?_⟩
  have e : constrainedThresholdS M.toSource (c n) (hbPrescribedSet (hbSeqSites D F c) n) - η n =
      M.hbIntThreshold D F (c n) := by
    rw [hη n, hbSeqSites_prescribed]
    unfold MixtureData.hbB
    ring
  rw [e, hbSeqSites_prescribed]
  exact hsupp

/-- **Theorem INT-3 (`int:main`), cluster-mass equivalents and exponential concentration of the integer
optimisers, positive finite mixtures** (original parameter `c = n`; node `k` is the paper's `k + 1`).
`ν_n` are integer-degeneracy crossing measures of `M.toSource` carried by `[T_ℤ(c_n), ∞)`.  The positions
`t*_{k,n}` are the common cluster points of the real attaining measures (`gt_hb_clusters_mixture`; `T_mix(c_n)`
eventually for `k = 0`), the real normalised atoms tend to `ω_k`, and the integer windows satisfy the same limit.
The normalisation is `spectralWeightSrc M.toSource = 1/(2π V J)` of the un-rebased mixture. -/
theorem int_main_clusters_mixture (M : MixtureData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS M.toSource (c n) ∅))ᶜ = 0)
    (k : ℕ) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyZero (k + 1))) ∧
      (k = 0 → ∀ᶠ n in atTop, tStar n = M.toSource.T_V (c n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
        meas.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
          |spectralWeightSrc M.toSource (c n) (tStar n) * (meas.ν {tStar n}).toReal -
            airyNodeWeight k| ≤ ε) ∧
      IntMainClusterClaim M.toSource c ν k tStar := by
  classical
  have hanti : StrictAnti (hbZeroEnum ShellHBData.airy) := (hbZeroEnum_spec ShellHBData.airy).1
  have hK : ShellHBData.airy.S.card ≤ k + 2 := by rw [airy_S_card]; omega
  have h21 : hbZeroEnum ShellHBData.airy (k + 2) < hbZeroEnum ShellHBData.airy (k + 1) := hanti (by omega)
  have h10 : hbZeroEnum ShellHBData.airy (k + 1) < hbZeroEnum ShellHBData.airy k := hanti (by omega)
  have h0k : hbZeroEnum ShellHBData.airy k ≤ hbZeroEnum ShellHBData.airy 0 := hanti.antitone (Nat.zero_le k)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (hbZeroEnum ShellHBData.airy (k + 2) + hbZeroEnum ShellHBData.airy (k + 1)) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = hbZeroEnum ShellHBData.airy 0 +
      (hbZeroEnum ShellHBData.airy k - hbZeroEnum ShellHBData.airy (k + 1)) := ⟨_, rfl⟩
  have ha_lo : hbZeroEnum ShellHBData.airy (k + 2) < a := by rw [ha]; linarith
  have ha_hi : a < hbZeroEnum ShellHBData.airy (k + 2 - 1) := by
    have e : k + 2 - 1 = k + 1 := by omega
    rw [e, ha]; linarith
  have hb : hbZeroEnum ShellHBData.airy 0 < b := by rw [hbdef]; linarith
  obtain ⟨CD, hCD⟩ : ∃ CD, CD = shellHbClusterData ShellHBData.airy (k + 2) hK ha_lo ha_hi hb := ⟨_, rfl⟩
  have hCK : CD.K = k + 2 := by subst hCD; rfl
  have hCa : CD.a = a := by subst hCD; rfl
  have hCb : CD.b = b := by subst hCD; rfl
  have hz' : ∀ j : Fin CD.K, CD.z j = hbZeroEnum ShellHBData.airy j.1 := fun j => by subst hCD; rfl
  have hω : ∀ j : Fin CD.K, CD.ω j = airyNodeWeight j.1 := fun j => by
    subst hCD; exact airy_hbQuadWeight j.1
  let kk : Fin CD.K := ⟨k, by rw [hCK]; omega⟩
  have hzk' : CD.z kk = hbZeroEnum ShellHBData.airy k := hz' kk
  have hzk : CD.z kk = airyZero (k + 1) := hzk'.trans (airy_hbZeroEnum k)
  have hωk : CD.ω kk = airyNodeWeight k := hω kk
  have hs := hbSeqSites_hs ShellHBData.airy airySiteFamily hc
  obtain ⟨tSall, hcl⟩ := gt_hb_clusters_mixture M ShellHBData.airy hc hs (k + 2) hK ha_lo ha_hi hb CD hCD
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧
      meas.ν (hbSiteSet ShellHBData.airy (airySiteFamily.s (c n)) ∪
        Ici (M.hbIntThreshold ShellHBData.airy airySiteFamily (c n)))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    obtain ⟨meas, h1, h2, h3⟩ := hn
    exact ⟨meas, h1, h2, by rw [hbSiteSet_airy, empty_union, hbIntThreshold_airy_mixture]; exact h3⟩
  have hBT : ∀ n, M.hbB ShellHBData.airy airySiteFamily (c n) = M.toSource.T_V (c n) := fun n =>
    M.hbB_airy airySiteFamily (c n)
  have hsep' : ∀ (r : ℝ), (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
      ∀ j : Fin CD.K, j ≠ kk → r < |CD.z j - CD.z kk| := fun r hiso j hj => by
    rw [hz' j, hzk', airy_hbZeroEnum, airy_hbZeroEnum]
    exact hiso j.1 (fun h => hj (Fin.ext h))
  have hg : ∀ r : ℝ, (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
      r < hbZeroEnum ShellHBData.airy k - hbZeroEnum ShellHBData.airy (k + 1) := fun r hiso => by
    have h := hiso (k + 1) (by omega)
    rw [← airy_hbZeroEnum, ← airy_hbZeroEnum, abs_sub_comm, abs_of_pos (by linarith)] at h
    exact h
  have hra : ∀ r : ℝ, (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
      CD.a < CD.z kk - r := fun r hiso => by
    have := hg r hiso
    rw [hCa, hzk']; rw [ha] at *; linarith
  have hrb : ∀ r : ℝ, (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
      CD.z kk + r < CD.b := fun r hiso => by
    have := hg r hiso
    rw [hCb, hzk', hbdef]; linarith
  refine ⟨tSall kk, ?_, ?_, ?_, ?_⟩
  · have := (hcl.1 kk).1
    rwa [hzk] at this
  · intro hk0
    filter_upwards [hcl.2.1] with n hn
    have h := hn.2.2.1 kk (by rw [hzk, hk0]; rfl)
    rw [airy_prescribed_empty, constrainedThresholdS_empty] at h
    exact h
  · intro ε hε
    filter_upwards [hcl.2.2.2.2.1 ε hε] with n hn meas hmeas
    have h := hn meas (by simpa only [airy_prescribed_empty, empty_union, constrainedThresholdS_empty]
      using hmeas) kk
    rwa [hωk] at h
  · intro r hr hiso
    by_cases hk0 : k = 0
    · -- terminal node
      have hterm : CD.z kk = ShellHBData.airy.tm := by rw [hzk, hk0]; rfl
      have hteq : ∀ᶠ n in atTop, tSall kk n = M.toSource.T_V (c n) := by
        filter_upwards [hcl.2.1] with n hn
        have h := hn.2.2.1 kk hterm
        rw [airy_prescribed_empty, constrainedThresholdS_empty] at h
        exact h
      obtain ⟨hI, -⟩ := (by
        have h := int_hb_integer_clusters_mixture M ShellHBData.airy airySiteFamily hc (k + 2) hK ha_lo
          ha_hi hb CD hCD hν'
        unfold HBIntClusterClaimMix at h
        exact h)
      have hsepT : ∀ j : Fin CD.K, CD.z j ≠ ShellHBData.airy.tm → r < |CD.z j - ShellHBData.airy.tm| := by
        intro j hj
        rw [← hterm]
        exact hsep' r hiso j (fun h => hj (by rw [h, hterm]))
      have hraT : CD.a < ShellHBData.airy.tm - r := by rw [← hterm]; exact hra r hiso
      have hrbT : ShellHBData.airy.tm + r < CD.b := by rw [← hterm]; exact hrb r hiso
      obtain ⟨hfix, hconc⟩ := hI kk hterm r hr hraT hrbT hsepT
      simp only [hBT] at hfix hconc
      rw [hωk] at hfix hconc
      refine ⟨?_, fun α hα hαr => ?_⟩
      · simp only [spectralWeightSrc, mul_one_div]
        refine Tendsto.congr' ?_ (by rw [hzk] at hfix; exact hfix)
        filter_upwards [hteq] with n hn
        rw [hn]
      · have hαL : α < intL := by
          rcases hαr with h | h
          · exact h.2
          · omega
        have h2 := hconc α hα hαL
        simp only [spectralWeightSrc, mul_one_div]
        refine Tendsto.congr' ?_ h2
        filter_upwards [hteq] with n hn
        rw [hn]
    · -- subsequent nodes
      have hkS : CD.z kk ∉ ShellHBData.airy.S := by
        intro h
        have h1 := (CD.hS_top kk).1 h
        have h2 : hbZeroEnum ShellHBData.airy k < ShellHBData.airy.tm := by
          have h0 : hbZeroEnum ShellHBData.airy 0 = ShellHBData.airy.tm := airy_hbZeroEnum 0
          exact h0 ▸ hanti (show 0 < k by omega)
        rw [hzk'] at h1
        exact absurd h1 (not_le.2 h2)
      obtain ⟨C₁, hgap⟩ := int_hb_integer_gap_mixture M ShellHBData.airy airySiteFamily
      obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, ∀ n, η n = M.hbB ShellHBData.airy airySiteFamily (c n) -
          M.hbIntThreshold ShellHBData.airy airySiteFamily (c n) := ⟨_, fun n => rfl⟩
      have hη_bd : ∀ᶠ n in atTop, 0 ≤ η n ∧
          η n ≤ Real.exp (-intL * c n + C₁ * c n ^ ((2 : ℝ) / 3)) := by
        filter_upwards [hc.eventually hgap] with n hn
        rw [hη n]; exact ⟨hn.2.1, hn.2.2⟩
      have hη_all := eta_le_exp_cbrt hc hη_bd
      have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη_bd.mono fun _ h => h.1
      have hη_o := (exp_rate_eta_tendsto hc one_pos (hη_all 1)).1
      have hνη := hb_int_support_mixture hη hν'
      have hγ : 2 * Real.pi * r / (3 * betaTip) < 2 * Real.pi * r / (3 * betaTip) + 1 := by linarith
      have htS_tend := (hcl.1 kk).1
      have htS_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
          IsSourceWeakExtremalOn M.toSource (c n)
            (hbPrescribedSet (hbSeqSites ShellHBData.airy airySiteFamily c) n)
            (constrainedThresholdS M.toSource (c n)
              (hbPrescribedSet (hbSeqSites ShellHBData.airy airySiteFamily c) n)) gs →
          gs (tSall kk n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
            (chartUT (c n - 12 * M.rmin) (tSall kk n) : ℂ) = 2 := by
        filter_upwards [hcl.2.2.1] with n hn gs hgs
        have h1 := hn.2 gs hgs kk
        rwa [ite_eq_right hkS] at h1
      refine ⟨?_, fun α hα hαr => ?_⟩
      · have hf := gt_hb_near_raw_double_exp_mixture M ShellHBData.airy hc hs (k + 2) hK ha_lo ha_hi hb CD
          hCD kk hkS htS_tend htS_zero hr (hra r hiso) (hrb r hiso) (hsep' r hiso) hγ (hη_all _) ν hνη
        simp only [spectralWeightSrc, mul_one_div]
        rw [hzk, hωk] at hf
        exact hf
      · have hα2 : 2 * α < intL := by
          rcases hαr with h | h
          · exact absurd h.1 hk0
          · exact h.2
        have hh_o : Tendsto (fun n => Real.exp (-(α * c n))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (hc.const_mul_atTop hα)
        have hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (Real.exp (-(α * c n))) ^ 2)
            atTop (𝓝 0) := by
          refine Tendsto.congr (fun n => ?_)
            (gap_mul_exp_tendsto (p := (1 : ℝ) / 3) (β := 2 * α) hc (by linarith) hη_bd)
          rw [div_exp_neg_sq', mul_assoc (2 : ℝ) α (c n)]
        have hh_pos : ∀ᶠ n in atTop, 0 < Real.exp (-(α * c n)) :=
          Eventually.of_forall fun n => Real.exp_pos _
        have hconc := gt_hb_shrinking_raw_double_mixture M ShellHBData.airy hc hs (k + 2) hK ha_lo ha_hi hb
          CD hCD hη_nn hη_o hh_pos hh_o hrate kk hkS htS_tend htS_zero hr (hra r hiso) (hrb r hiso)
          (hsep' r hiso) ν hνη
        simp only [spectralWeightSrc, mul_one_div]
        rw [hωk] at hconc
        exact hconc

/-- **Theorem INT-3 (`int:main`), integer window mass equivalent to the real-optimum atom mass, positive finite
mixtures** (original parameter).  The mixture form of `int_main_cluster_mass_equiv_src`. -/
theorem int_main_cluster_mass_equiv_mixture (M : MixtureData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν μ : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS M.toSource (c n) ∅))ᶜ = 0)
    (hμ : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), μ n = meas.ν ∧
      meas.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0)
    (k : ℕ) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyZero (k + 1))) ∧
      (k = 0 → ∀ᶠ n in atTop, tStar n = M.toSource.T_V (c n)) ∧
      ∀ r : ℝ, 0 < r → (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
        Tendsto (fun n => (ν n (shrinkW (c n) (airyZero (k + 1)) r)).toReal / (μ n {tStar n}).toReal)
          atTop (𝓝 1) ∧
        ∀ α : ℝ, 0 < α → ((k = 0 ∧ α < intL) ∨ (1 ≤ k ∧ 2 * α < intL)) →
          Tendsto (fun n => (ν n (Icc (tStar n - Real.exp (-(α * c n)))
              (tStar n + Real.exp (-(α * c n))))).toReal / (μ n {tStar n}).toReal) atTop (𝓝 1) := by
  obtain ⟨tS, hu, hk0, hR, hClaim⟩ := int_main_clusters_mixture M hc hν k
  have hω := airyNodeWeight_pos k
  have hat := real_atom_tendsto M.toSource hR hμ
  exact ⟨tS, hu, hk0, fun r hr hiso =>
    ⟨tendsto_div_one_of_weights hω (hClaim r hr hiso).1 hat,
      fun α hα hαr => tendsto_div_one_of_weights hω ((hClaim r hr hiso).2 α hα hαr) hat⟩⟩

/-- **Theorem INT-3 (`int:main`), Airy spectral rigidity of the integer optimisers, positive finite mixtures**
(`pmix:rigidity`(a), `pmix:D1`; original parameter `c = n` and original chart).  Let `ν_n` be crossing measures of
`M.toSource` carried by `[T_ℤ(c_n), ∞)` (in particular the integer optimisers).  As `T_ℤ = T_* + o(c^{1/3})`:
(a) `(T_ℤ - T_*)/c^{1/3} → 0` and `u_n(T_ℤ) → a_1`; (b) `μ_{ν_n} → μ_A` vaguely; (c) no positive pairing mass
escapes; (d) the first-node spectral window masses tend to `1/Ai'(a_1)^2`; (e) `pmix:D1` for the first-cluster raw
degeneracy.  The sharp first-cluster prefactor is `int_optimiser_first_cluster_mixture`. -/
theorem int_main_rigidity_mixture (M : MixtureData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (Ici (constrainedIntThresholdS M.toSource (c n) ∅))ᶜ = 0) :
    Tendsto (fun n => (constrainedIntThresholdS M.toSource (c n) ∅ - TStar (c n)) /
      (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
    Tendsto (fun n => uAiry (c n) (constrainedIntThresholdS M.toSource (c n) ∅)) atTop
      (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun n => spectralMeasureSrc M.toSource (c n) (ν n)) airyMeasure ∧
    (∀ {D : Window} (T : DesignTest (fun n => spectralMeasureSrc M.toSource (c n) (ν n)) D) {ε : ℝ},
      0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n in atTop,
        ∫ u in Iio (-R), T.Ψ n u ∂(spectralMeasureSrc M.toSource (c n) (ν n)) ≤ ε) ∧
    (∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      Tendsto (fun n => (spectralMeasureSrc M.toSource (c n) (ν n)
          (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
      Tendsto (fun n => (spectralMeasureSrc M.toSource (c n) (ν n)
          (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| → ∀ᶠ n in atTop,
      0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
      |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
        2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
          (1 / 6 : ℝ) * Real.log (c n) + K) := by
  have hgap := fun γ : ℝ => hc.eventually (int_main_gap_exp_small_mixture M γ)
  have hη_o := (exp_rate_eta_tendsto hc one_pos (hgap 1)).1
  have hηT : Tendsto (fun n => (TStar (c n) - constrainedIntThresholdS M.toSource (c n) ∅) /
      (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := (mix_T_V_sub_TStar_littleO M hc).neg.add hη_o
    rw [neg_zero, zero_add] at h
    exact h.congr fun n => by ring
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (Ici (TStar (c n) - (TStar (c n) - constrainedIntThresholdS M.toSource (c n) ∅)))ᶜ = 0 := by
    filter_upwards [hν] with n ⟨meas, h1, h2⟩
    exact ⟨meas, h1, by rwa [sub_sub_cancel]⟩
  have hτ : ∀ᶠ n in atTop, TStar (c n) - (TStar (c n) - constrainedIntThresholdS M.toSource (c n) ∅) ≤
      constrainedIntThresholdS M.toSource (c n) ∅ := Eventually.of_forall fun n => (sub_sub_cancel _ _).le
  obtain ⟨-, hT1, hT2, hT3⟩ := mix_near_opt_gap_and_vague_orig M hc hηT hν hτ
  refine ⟨hT1, hT2, hT3, fun T _ hε => mix_near_opt_no_escape_orig M hc hηT hν hτ T hε,
    fun r hr hrs => mix_near_opt_first_node_mass_orig M hc hηT hν' hr hrs, ?_⟩
  obtain ⟨K, hK0, hK⟩ := pmix_D1 M
  exact ⟨K, hK0, fun r hr hrs => hK r hr hrs hc hηT hν'⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_clusters_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_clusters_mixture

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_cluster_mass_equiv_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_cluster_mass_equiv_mixture

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_rigidity_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_rigidity_mixture

end FormalResearch.ModularBootstrap.Integrality
