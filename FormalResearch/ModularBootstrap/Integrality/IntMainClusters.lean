module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerClusters
public import FormalResearch.ModularBootstrap.Integrality.IntMainSrc
public import FormalResearch.ModularBootstrap.Mixtures.HBClustersSrc
public import FormalResearch.ModularBootstrap.Mixtures.SourceD1

/-!
# `int:main` (Theorem INT-3): cluster-mass equivalents and exponential concentration of the integer optimisers

Source: `CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), the clauses

* (ii) for every fixed `k`, the total mass of an integer-degeneracy spectrum of gap `T_ℤ` in a fixed isolating
  Airy window about `a_k` is asymptotic to the mass of the common real-optimum atom at `t*_{k,n}`
  (`dsl:one-level-clusters`, `dsl:hb-mass`);
* (iii) the same holds in the windows `|t - t*_{k,n}| ≤ e^{-α n}` for `0 < α < L(ξ_*)` (`k = 1`) and
  `0 < α < L(ξ_*)/2` (`k > 1`).

`int:main` is the canonical Airy case `m_0 = 1` of `int:hb-integer`: the datum `ShellHBData.airy` has
`S = {t_m}`, so there is no prescribed site, `B_n = T_V(c_n)` and the integer threshold of
`hbIntThreshold` is `T_ℤ(c_n) = constrainedIntThresholdS · c_n ∅`.  This module specialises
`int_hb_integer_clusters_src` (`Integrality/HBIntegerClusters.lean`) to that datum, with node indices
`k ↦ a_{k+1} = airyZero (k+1)` (so the paper's `k = 1` is `k = 0` here), and exposes the cluster positions
`t*_{k,n}` of the real optimum so that the integer window mass is compared with the real atom.

## Declarations

* `airySiteFamily`: the (vacuous) site family of `ShellHBData.airy`; `hbIntThreshold_airy`.
* `int_main_clusters_src` (headline, `CommonSource`; `ν_n` integer-degeneracy crossing measures carried by
  `[T_ℤ(c_n), ∞)`, i.e. the integer optimisers): for each `k` there are positions `t*_{k,n}` with
  `u_n(t*_{k,n}) → a_{k+1}` (`= T_V(c_n)` eventually for `k = 0`) such that
  (R) every real attaining measure `μ_n` on `[T_V, ∞)` has `μ_n({t*_{k,n}}) / (2π V J)(t*_{k,n}) ` normalised
  weight `→ 1/Ai'(a_{k+1})^2` (`ω_k = airyNodeWeight k`, uniformly in `μ_n`);
  (W) `ν_n(W_{k,n}) / (2π V J)(t*) → ω_k` for the fixed isolating window `W_{k,n} = {t > 0 : |u_n(t) - a_{k+1}| < r}`;
  (E) `ν_n([t* - e^{-αn}, t* + e^{-αn}]) / (2π V J)(t*) → ω_k` for `0 < α < L(ξ_*)` (`k = 0`) or `0 < α < L(ξ_*)/2`
  (`k ≥ 1`).
* `int_main_cluster_mass_equiv_src`: the real-atom form `ν_n(W_{k,n}) / μ_n({t*_{k,n}}) → 1`, and the same for the
  concentration windows.
* `int_main_clusters_fixedWeight`, `int_main_clusters_dominated`: the same for a fixed-weight problem `prob`
  (`CommonSource.ofProblem prob`) and for a Laplace-positive signed source (`CommonSource.ofCriterion`).
* `int_main_rigidity_src`, `_fixedWeight`, `_dominated` (clause (i), Airy spectral rigidity of the integer
  optimisers): `T_ℤ = T_* + o(c^{1/3})`, `u_n(T_ℤ) → a_1`, vague convergence of the spectral measures to the Airy
  measure, no escaping pairing mass, first-node mass and `pmix:D1`, as instances of the near-optimal source results
  of `Mixtures/SourceD1` (the integer optimisers satisfy their gap hypothesis `τ ≥ T_* - o(c^{1/3})`).

The hypothesis on `ν` is the integer-spectrum hypothesis; the conclusions hold for every such sequence, and such
sequences exist (`int_hb_integer_spectra_exist`, applied to `airySiteFamily`).  All statements are **proved**.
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

/-- The (vacuous) site family of the canonical Airy datum `ShellHBData.airy` (`m_0 = 1`, no prescribed site). -/
noncomputable def airySiteFamily : HBSiteFamily ShellHBData.airy :=
  ⟨fun _ _ => 0, fun _ hz hzt => (airy_no_site hz hzt).elim⟩

/-- At the canonical level the integer terminal threshold of `int:hb-integer` is the free integer threshold
`T_ℤ`. -/
lemma hbIntThreshold_airy (C : CommonSource) (c : ℝ) :
    hbIntThreshold C ShellHBData.airy airySiteFamily c = constrainedIntThresholdS C.src c ∅ := by
  unfold hbIntThreshold
  rw [hbSiteSet_airy]

lemma airy_prescribed_empty (c : ℕ → ℝ) (n : ℕ) :
    hbPrescribedSet (hbSeqSites ShellHBData.airy airySiteFamily c) n = ∅ := by
  rw [hbSeqSites_prescribed, hbSiteSet_airy]

lemma airy_S_card : ShellHBData.airy.S.card = 1 :=
  ShellHBData.airy.m_eq.elim (fun h => h.2) (fun h => False.elim (h.1 rfl))

lemma airy_hbZeroEnum (j : ℕ) : hbZeroEnum ShellHBData.airy j = airyZero (j + 1) :=
  hbZeroEnum_airy_eq j

lemma airy_hbQuadWeight (j : ℕ) : hbQuadWeight ShellHBData.airy (hbZeroEnum ShellHBData.airy j) =
    airyNodeWeight j := by
  rw [hbZeroEnum_airy_eq]; exact hbQuadWeight_airy_eq j

/-- The conclusion of `int_main_clusters_src` for the node `k`, in terms of the positions `tStar`. -/
def IntMainClusterClaim (src : ShiftSource) (c : ℕ → ℝ) (ν : ℕ → Measure ℝ) (k : ℕ)
    (tStar : ℕ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
    Tendsto (fun n => (ν n (shrinkW (c n) (airyZero (k + 1)) r)).toReal *
        spectralWeightSrc src (c n) (tStar n)) atTop (𝓝 (airyNodeWeight k)) ∧
    ∀ α : ℝ, 0 < α → ((k = 0 ∧ α < intL) ∨ (1 ≤ k ∧ 2 * α < intL)) →
      Tendsto (fun n => (ν n (Icc (tStar n - Real.exp (-(α * c n))) (tStar n + Real.exp (-(α * c n))))).toReal *
          spectralWeightSrc src (c n) (tStar n)) atTop (𝓝 (airyNodeWeight k)))

/-- **Theorem INT-3 (`int:main`), cluster-mass equivalents and exponential concentration of the integer
optimisers** (`CommonSource`, canonical Airy datum; node `k` is the paper's `k + 1`).  Let `ν_n` be
integer-degeneracy crossing measures carried by `[T_ℤ(c_n), ∞)` (the integer optimisers, which exist by
`int_main_threshold_src`).  For every `k` there are positions `t*_{k,n}` (the common support of the real attaining
measures; `t*_{0,n} = T_V(c_n)` eventually) with `u_n(t*_{k,n}) → a_{k+1}` such that
(R) the real attaining measures have normalised atom `spectralWeightSrc · μ({t*}) → ω_k = 1/Ai'(a_{k+1})^2`,
uniformly over all attaining measures, and (W), (E) the integer windows have normalised mass `→ ω_k` in every fixed
isolating window `{|u_n - a_{k+1}| < r}` and in `[t* ± e^{-α c_n}]`, `α < L(ξ_*)` for `k = 0`, `α < L(ξ_*)/2` for
`k ≥ 1`.  Here `spectralWeightSrc = 1/(2π V J)`. -/
theorem int_main_clusters_src (S : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS S.src (c n) ∅))ᶜ = 0)
    (k : ℕ) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyZero (k + 1))) ∧
      (k = 0 → ∀ᶠ n in atTop, tStar n = S.src.T_V (c n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ meas : SourceCrossingMeasure S.src (c n / 12),
        meas.ν (Ici (S.src.T_V (c n)))ᶜ = 0 →
          |spectralWeightSrc S.src (c n) (tStar n) * (meas.ν {tStar n}).toReal - airyNodeWeight k| ≤ ε) ∧
      IntMainClusterClaim S.src c ν k tStar := by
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
  obtain ⟨tSall, hA, hB, hC, -, hE, -⟩ :=
    gt_hb_clusters_src S ShellHBData.airy hc hs (k + 2) hK ha_lo ha_hi hb CD hCD
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧
      meas.ν (hbSiteSet ShellHBData.airy (airySiteFamily.s (c n)) ∪
        Ici (hbIntThreshold S ShellHBData.airy airySiteFamily (c n)))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    obtain ⟨meas, h1, h2, h3⟩ := hn
    exact ⟨meas, h1, h2, by rw [hbSiteSet_airy, empty_union, hbIntThreshold_airy]; exact h3⟩
  refine ⟨tSall kk, ?_, ?_, ?_, ?_⟩
  · have := (hA kk).1
    rwa [hzk] at this
  · intro hk0
    filter_upwards [hB] with n hn
    have h := hn.2.2.1 kk (by rw [hzk, hk0]; rfl)
    rw [airy_prescribed_empty, constrainedThresholdS_empty] at h
    exact h
  · intro ε hε
    filter_upwards [hE ε hε] with n hn meas hmeas
    have h := hn meas (by simpa only [airy_prescribed_empty, empty_union, constrainedThresholdS_empty]
      using hmeas) kk
    rwa [hωk] at h
  · intro r hr hiso
    have hsep' : ∀ j : Fin CD.K, j ≠ kk → r < |CD.z j - CD.z kk| := fun j hj => by
      rw [hz' j, hzk', airy_hbZeroEnum, airy_hbZeroEnum]
      exact hiso j.1 (fun h => hj (Fin.ext h))
    have hg : r < hbZeroEnum ShellHBData.airy k - hbZeroEnum ShellHBData.airy (k + 1) := by
      have h := hiso (k + 1) (by omega)
      rw [← airy_hbZeroEnum, ← airy_hbZeroEnum, abs_sub_comm, abs_of_pos (by linarith)] at h
      exact h
    have hra : CD.a < CD.z kk - r := by rw [hCa, hzk']; rw [ha] at *; linarith
    have hrb : CD.z kk + r < CD.b := by rw [hCb, hzk', hbdef]; linarith
    obtain ⟨C₁, hgap⟩ := hb_int_gap_seq S ShellHBData.airy airySiteFamily hc
    obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, ∀ n, η n =
        airySiteFamily.B S (c n) - hbIntThreshold S ShellHBData.airy airySiteFamily (c n) :=
      ⟨_, fun n => rfl⟩
    have hη_bd : ∀ᶠ n in atTop, 0 ≤ η n ∧
        η n ≤ Real.exp (-intL * c n + C₁ * c n ^ ((2 : ℝ) / 3)) := by
      filter_upwards [hgap] with n hn
      rw [hη n]; exact hn
    have hη_all := eta_le_exp_cbrt hc hη_bd
    have hη_nn : ∀ᶠ n in atTop, 0 ≤ η n := hη_bd.mono fun _ h => h.1
    have hη_o := (exp_rate_eta_tendsto hc one_pos (hη_all 1)).1
    have hνη := hb_int_support hη hν'
    have hγ : 2 * Real.pi * r / (3 * betaTip) < 2 * Real.pi * r / (3 * betaTip) + 1 := by linarith
    by_cases hk0 : k = 0
    · -- terminal node: `int_hb_integer_clusters_src` at the terminal node
      have hterm : CD.z kk = ShellHBData.airy.tm := by rw [hzk, hk0]; rfl
      have hBT : ∀ n, airySiteFamily.B S (c n) = S.src.T_V (c n) := fun n =>
        HBSiteFamily.B_airy S airySiteFamily (c n)
      have hteq : ∀ᶠ n in atTop, tSall kk n = S.src.T_V (c n) := by
        filter_upwards [hB] with n hn
        have h := hn.2.2.1 kk hterm
        rw [airy_prescribed_empty, constrainedThresholdS_empty] at h
        exact h
      obtain ⟨hI, -⟩ := int_hb_integer_clusters_src S ShellHBData.airy airySiteFamily hc (k + 2) hK ha_lo
        ha_hi hb CD hCD hν'
      have hsepT : ∀ j : Fin CD.K, CD.z j ≠ ShellHBData.airy.tm → r < |CD.z j - ShellHBData.airy.tm| := by
        intro j hj
        rw [← hterm]
        exact hsep' j (fun h => hj (by rw [h, hterm]))
      have hraT : CD.a < ShellHBData.airy.tm - r := by rw [← hterm]; exact hra
      have hrbT : ShellHBData.airy.tm + r < CD.b := by rw [← hterm]; exact hrb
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
      have htS_tend := (hA kk).1
      have htS_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
          IsSourceWeakExtremalOn S.src (c n)
            (hbPrescribedSet (hbSeqSites ShellHBData.airy airySiteFamily c) n)
            (constrainedThresholdS S.src (c n)
              (hbPrescribedSet (hbSeqSites ShellHBData.airy airySiteFamily c) n)) gs →
          gs (tSall kk n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc S.src (c n) gs) (chartUT (c n) (tSall kk n) : ℂ) = 2 := by
        filter_upwards [hC] with n hn gs hgs
        have := hn gs hgs kk
        simp only [hkS, ite_false] at this
        exact this
      refine ⟨?_, fun α hα hαr => ?_⟩
      · have hcl := gt_hb_near_raw_double_exp_src S ShellHBData.airy hc hs (k + 2) hK ha_lo ha_hi hb CD hCD
          kk hkS htS_tend htS_zero hr hra hrb hsep' hγ (hη_all _) ν hνη
        simp only [spectralWeightSrc, mul_one_div]
        rw [hzk, hωk] at hcl
        exact hcl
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
        have hconc := gt_hb_shrinking_raw_double_src S ShellHBData.airy hc hs (k + 2) hK ha_lo ha_hi hb CD
          hCD hη_nn hη_o hh_pos hh_o hrate kk hkS htS_tend htS_zero hr hra hrb hsep' ν hνη
        simp only [spectralWeightSrc, mul_one_div]
        rw [hωk] at hconc
        exact hconc

/-- `x s → ω`, `s y → ω` with `ω > 0` give `x / y → 1`. -/
lemma tendsto_div_one_of_weights {x y s : ℕ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hx : Tendsto (fun n => x n * s n) atTop (𝓝 ω)) (hy : Tendsto (fun n => s n * y n) atTop (𝓝 ω)) :
    Tendsto (fun n => x n / y n) atTop (𝓝 1) := by
  have h := hx.div hy hω.ne'
  rw [div_self hω.ne'] at h
  refine h.congr' ?_
  filter_upwards [hy.eventually_ne hω.ne'] with n hn
  have hs : s n ≠ 0 := left_ne_zero_of_mul hn
  have hy0 : y n ≠ 0 := right_ne_zero_of_mul hn
  show x n * s n / (s n * y n) = x n / y n
  field_simp

/-- The normalised real atom of an attaining sequence tends to `ω`. -/
lemma real_atom_tendsto (src : ShiftSource) {c : ℕ → ℝ} {k : ℕ} {tStar : ℕ → ℝ}
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ meas : SourceCrossingMeasure src (c n / 12),
        meas.ν (Ici (src.T_V (c n)))ᶜ = 0 →
          |spectralWeightSrc src (c n) (tStar n) * (meas.ν {tStar n}).toReal - airyNodeWeight k| ≤ ε)
    {μ : ℕ → Measure ℝ}
    (hμ : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), μ n = meas.ν ∧
      meas.ν (Ici (src.T_V (c n)))ᶜ = 0) :
    Tendsto (fun n => spectralWeightSrc src (c n) (tStar n) * (μ n {tStar n}).toReal) atTop
      (𝓝 (airyNodeWeight k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR (ε / 2) (by linarith), hμ] with n hn ⟨meas, h1, h2⟩
  rw [Real.dist_eq, h1]
  have := hn meas h2
  linarith

/-- **Theorem INT-3 (`int:main`), integer window mass equivalent to the real-optimum atom mass**
(`CommonSource`).  With `ν_n` the integer optimisers and `μ_n` any real attaining measures, the total mass of the
integer spectrum in the fixed isolating window about `a_{k+1}`, and in `[t* ± e^{-α c_n}]` (`α < L(ξ_*)` for
`k = 0`, `α < L(ξ_*)/2` for `k ≥ 1`), is asymptotic to the real-optimum atom mass `μ_n({t*_{k,n}})`. -/
theorem int_main_cluster_mass_equiv_src (S : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν μ : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS S.src (c n) ∅))ᶜ = 0)
    (hμ : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12), μ n = meas.ν ∧
      meas.ν (Ici (S.src.T_V (c n)))ᶜ = 0)
    (k : ℕ) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyZero (k + 1))) ∧
      (k = 0 → ∀ᶠ n in atTop, tStar n = S.src.T_V (c n)) ∧
      ∀ r : ℝ, 0 < r → (∀ j : ℕ, j ≠ k → r < |airyZero (j + 1) - airyZero (k + 1)|) →
        Tendsto (fun n => (ν n (shrinkW (c n) (airyZero (k + 1)) r)).toReal / (μ n {tStar n}).toReal)
          atTop (𝓝 1) ∧
        ∀ α : ℝ, 0 < α → ((k = 0 ∧ α < intL) ∨ (1 ≤ k ∧ 2 * α < intL)) →
          Tendsto (fun n => (ν n (Icc (tStar n - Real.exp (-(α * c n)))
              (tStar n + Real.exp (-(α * c n))))).toReal / (μ n {tStar n}).toReal) atTop (𝓝 1) := by
  obtain ⟨tS, hu, hk0, hR, hClaim⟩ := int_main_clusters_src S hc hν k
  have hω := airyNodeWeight_pos k
  have hat := real_atom_tendsto S.src hR hμ
  exact ⟨tS, hu, hk0, fun r hr hiso =>
    ⟨tendsto_div_one_of_weights hω (hClaim r hr hiso).1 hat,
      fun α hα hαr => tendsto_div_one_of_weights hω ((hClaim r hr hiso).2 α hα hαr) hat⟩⟩

/-- **Fixed-weight form** (`int:main` at `(H_w)`): `int_main_clusters_src` for `CommonSource.ofProblem prob`. -/
theorem int_main_clusters_fixedWeight (prob : FixedWeightProblem) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (CommonSource.ofProblem prob).src (c n / 12),
      ν n = meas.ν ∧ IsIntegerCounting meas.ν ∧
      meas.ν (Ici (constrainedIntThresholdS (CommonSource.ofProblem prob).src (c n) ∅))ᶜ = 0)
    (k : ℕ) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyZero (k + 1))) ∧
      (k = 0 → ∀ᶠ n in atTop, tStar n = (CommonSource.ofProblem prob).src.T_V (c n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ meas : SourceCrossingMeasure (CommonSource.ofProblem prob).src (c n / 12),
        meas.ν (Ici ((CommonSource.ofProblem prob).src.T_V (c n)))ᶜ = 0 →
          |spectralWeightSrc (CommonSource.ofProblem prob).src (c n) (tStar n) *
            (meas.ν {tStar n}).toReal - airyNodeWeight k| ≤ ε) ∧
      IntMainClusterClaim (CommonSource.ofProblem prob).src c ν k tStar :=
  int_main_clusters_src (CommonSource.ofProblem prob) hc hν k

/-- **Dominated-source form** (`int:main` for `pmix:dominated`): `int_main_clusters_src` for a Laplace-positive
signed shift source `src` (`CommonSource.ofCriterion src hZ hA`, whose source is `src`). -/
theorem int_main_clusters_dominated (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
      IsIntegerCounting meas.ν ∧ meas.ν (Ici (constrainedIntThresholdS src (c n) ∅))ᶜ = 0)
    (k : ℕ) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyZero (k + 1))) ∧
      (k = 0 → ∀ᶠ n in atTop, tStar n = src.T_V (c n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ meas : SourceCrossingMeasure src (c n / 12),
        meas.ν (Ici (src.T_V (c n)))ᶜ = 0 →
          |spectralWeightSrc src (c n) (tStar n) * (meas.ν {tStar n}).toReal - airyNodeWeight k| ≤ ε) ∧
      IntMainClusterClaim src c ν k tStar :=
  int_main_clusters_src (CommonSource.ofCriterion src hZ hA) hc hν k

/-! ### Airy spectral rigidity of the integer optimisers -/

/-- **Theorem INT-3 (`int:main`), Airy spectral rigidity of the integer optimisers** (`sr:Sigma`,
`pmix:rigidity`(a), `pmix:D1`; `CommonSource`).  Let `ν_n` be crossing measures carried by `[T_ℤ(c_n), ∞)` (in
particular the integer-degeneracy optimisers; integrality is not used).  Since `T_ℤ(c_n) = T_*(c_n) + o(c_n^{1/3})`
(indeed `O(1)`), they satisfy the near-optimality hypothesis `τ_n ≥ T_* - o(c^{1/3})` of the source results of
`Mixtures/SourceD1`, and so:
(a) `(T_ℤ - T_*)/c^{1/3} → 0` and `u_n(T_ℤ) → a_1`;
(b) the Cardy-normalised spectral measures `μ_{ν_n}` converge vaguely to the Airy measure `μ_A`;
(c) no positive pairing mass escapes: for every design test `T` and `ε > 0` there is `R₀` with
`∫_{u < -R} T.Ψ_n dμ_{ν_n} ≤ ε` eventually, for all `R ≥ R₀`;
(d) for `0 < r < |a_1 - a_2|` the spectral mass of `{|u - a_1| < r}` (and of the closed window) tends to
`1/Ai'(a_1)^2`;
(e) `pmix:D1`: the first-cluster raw degeneracy `D_1(r)` satisfies
`|log D_1(r) - d1Main(c_n)| ≤ 2(π/ξ_* + 1) c_* r c_n^{1/3} + (1/6) log c_n + K`.
(The sharp first-cluster prefactor is `int_optimiser_first_cluster_src`.) -/
theorem int_main_rigidity_src (S : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12), ν n = meas.ν ∧
      meas.ν (Ici (constrainedIntThresholdS S.src (c n) ∅))ᶜ = 0) :
    Tendsto (fun n => (constrainedIntThresholdS S.src (c n) ∅ - TStar (c n)) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) ∧
    Tendsto (fun n => uAiry (c n) (constrainedIntThresholdS S.src (c n) ∅)) atTop (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun n => spectralMeasureSrc S.src (c n) (ν n)) airyMeasure ∧
    (∀ {D : Window} (T : DesignTest (fun n => spectralMeasureSrc S.src (c n) (ν n)) D) {ε : ℝ},
      0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n in atTop,
        ∫ u in Iio (-R), T.Ψ n u ∂(spectralMeasureSrc S.src (c n) (ν n)) ≤ ε) ∧
    (∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      Tendsto (fun n => (spectralMeasureSrc S.src (c n) (ν n)
          (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
      Tendsto (fun n => (spectralMeasureSrc S.src (c n) (ν n)
          (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| → ∀ᶠ n in atTop,
      0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
      |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
        2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
          (1 / 6 : ℝ) * Real.log (c n) + K) := by
  have hgap := fun γ : ℝ => hc.eventually (int_main_gap_exp_small_src S γ)
  have hη_o := (exp_rate_eta_tendsto hc one_pos (hgap 1)).1
  have hηT : Tendsto (fun n => (TStar (c n) - constrainedIntThresholdS S.src (c n) ∅) /
      (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := (src_T_V_sub_TStar_littleO S hc).neg.add hη_o
    rw [neg_zero, zero_add] at h
    exact h.congr fun n => by ring
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure S.src (c n / 12), ν n = meas.ν ∧
      meas.ν (Ici (TStar (c n) - (TStar (c n) - constrainedIntThresholdS S.src (c n) ∅)))ᶜ = 0 := by
    filter_upwards [hν] with n ⟨meas, h1, h2⟩
    exact ⟨meas, h1, by rwa [sub_sub_cancel]⟩
  have hτ : ∀ᶠ n in atTop, TStar (c n) - (TStar (c n) - constrainedIntThresholdS S.src (c n) ∅) ≤
      constrainedIntThresholdS S.src (c n) ∅ := Eventually.of_forall fun n => (sub_sub_cancel _ _).le
  obtain ⟨-, hT1, hT2, hT3⟩ := src_near_opt_gap_and_vague S hc hηT hν hτ
  refine ⟨hT1, hT2, hT3, fun T _ hε => src_near_opt_no_escape S hc hηT hν hτ T hε,
    fun r hr hrs => src_near_opt_first_node_mass_TStar S hc hηT hν' hr hrs, ?_⟩
  obtain ⟨K, hK0, hK⟩ := src_D1 S
  exact ⟨K, hK0, fun r hr hrs => hK r hr hrs hc hηT hν'⟩

/-- **Fixed-weight form** of `int_main_rigidity_src` (`CommonSource.ofProblem prob`). -/
theorem int_main_rigidity_fixedWeight (prob : FixedWeightProblem) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (CommonSource.ofProblem prob).src (c n / 12),
      ν n = meas.ν ∧
      meas.ν (Ici (constrainedIntThresholdS (CommonSource.ofProblem prob).src (c n) ∅))ᶜ = 0) :
    Tendsto (fun n => (constrainedIntThresholdS (CommonSource.ofProblem prob).src (c n) ∅ - TStar (c n)) /
      (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
    Tendsto (fun n => uAiry (c n) (constrainedIntThresholdS (CommonSource.ofProblem prob).src (c n) ∅))
      atTop (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun n => spectralMeasureSrc (CommonSource.ofProblem prob).src (c n) (ν n))
      airyMeasure ∧
    (∀ {D : Window}
      (T : DesignTest (fun n => spectralMeasureSrc (CommonSource.ofProblem prob).src (c n) (ν n)) D) {ε : ℝ},
      0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n in atTop,
        ∫ u in Iio (-R), T.Ψ n u ∂(spectralMeasureSrc (CommonSource.ofProblem prob).src (c n) (ν n)) ≤ ε) ∧
    (∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      Tendsto (fun n => (spectralMeasureSrc (CommonSource.ofProblem prob).src (c n) (ν n)
          (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
      Tendsto (fun n => (spectralMeasureSrc (CommonSource.ofProblem prob).src (c n) (ν n)
          (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| → ∀ᶠ n in atTop,
      0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
      |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
        2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
          (1 / 6 : ℝ) * Real.log (c n) + K) :=
  int_main_rigidity_src (CommonSource.ofProblem prob) hc hν

/-- **Dominated-source form** of `int_main_rigidity_src` (`CommonSource.ofCriterion src hZ hA`). -/
theorem int_main_rigidity_dominated (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12), ν n = meas.ν ∧
      meas.ν (Ici (constrainedIntThresholdS src (c n) ∅))ᶜ = 0) :
    Tendsto (fun n => (constrainedIntThresholdS src (c n) ∅ - TStar (c n)) / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) ∧
    Tendsto (fun n => uAiry (c n) (constrainedIntThresholdS src (c n) ∅)) atTop (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun n => spectralMeasureSrc src (c n) (ν n)) airyMeasure ∧
    (∀ {D : Window} (T : DesignTest (fun n => spectralMeasureSrc src (c n) (ν n)) D) {ε : ℝ},
      0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n in atTop,
        ∫ u in Iio (-R), T.Ψ n u ∂(spectralMeasureSrc src (c n) (ν n)) ≤ ε) ∧
    (∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      Tendsto (fun n => (spectralMeasureSrc src (c n) (ν n)
          (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
      Tendsto (fun n => (spectralMeasureSrc src (c n) (ν n)
          (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| → ∀ᶠ n in atTop,
      0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
      |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
        2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
          (1 / 6 : ℝ) * Real.log (c n) + K) :=
  int_main_rigidity_src (CommonSource.ofCriterion src hZ hA) hc hν

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_clusters_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_clusters_src

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_cluster_mass_equiv_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_cluster_mass_equiv_src

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_clusters_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_clusters_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_rigidity_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_rigidity_src

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_clusters_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_clusters_dominated

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_rigidity_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_rigidity_dominated

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_rigidity_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_rigidity_fixedWeight

end FormalResearch.ModularBootstrap.Integrality
