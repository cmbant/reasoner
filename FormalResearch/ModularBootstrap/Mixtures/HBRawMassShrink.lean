module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassTools
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem

/-!
# Shrinking-window raw masses at Hermite-Biehler nodes (`dsl:hb-shrinking-raw`, fixed weight)

Headlines `gt_hb_shrinking_raw_terminal_src` (`k = m_0`) and `gt_hb_shrinking_raw_double_src`
(`k > m_0`), from the vague limit `hbSites_vague` and the moment bounds of the fixed-weight Hermite-Biehler
clusters.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple
/-- Instance: the nodes of a Hermite-Biehler datum are finite (as in `HbClusters`). -/
private instance hbNodes_finite_shrink (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- **Window mass at a Hermite-Biehler node** (fixed weight, every strict level): for near-optimal crossing
measures `ν_n` supported on `F_n ∪ [B_n - η_n, ∞)`, the spectral mass of the window `(z_k - r, z_k + r)` around
the node `z_k` tends to the node weight `ω_k` (vague rigidity, `dsl:hb-clusters` input `hbSites_vague`). -/
theorem hb_window_mass_tendsto (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ}
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (k : Fin CD.K) {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) :
    Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν n) (Ioo (CD.z k - r) (CD.z k + r))).toReal)
      atTop (𝓝 (CD.ω k)) := by
  have hτ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤
      (fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n) n := fun ε hε =>
    hbSitesSrc_lower_of_sub_eta C D hc hs hη_o (Eventually.of_forall fun _ => le_rfl) hε
  have hτpos : ∀ᶠ n in atTop, 0 < constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n := by
    filter_upwards [hτ 1 one_pos, hc.eventually (eventually_le_levelTime (-cStar * D.tm - 1) 1)]
      with n h1 h2
    linarith
  have hsites : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), 0 < s i n :=
    eventually_all.2 (hbSites_pos D hc hs)
  have hcpos : ∀ᶠ n in atTop, 0 < c n ∧ 12 * C.a₀ ≤ c n := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hloc : ∀ᶠ n in atTop, IsLocallyFiniteMeasure (spectralMeasureSrc C.src (c n) (ν n)) := by
    filter_upwards [hν, hsites, hτpos, hcpos] with n ⟨meas, hνn, hcov⟩ hpos hτ0 hcn
    rw [hνn]
    exact spectral_locFin_of_sites hcn.1 hcn.2 meas (F := hbPrescribedSet s n)
      (Set.finite_range _) (by rintro x ⟨i, rfl⟩; exact hpos i) hτ0 hcov
  obtain ⟨δ, hδ, hδr, hδA, hδB, hδsep⟩ :=
    exists_tent_delta CD.z k hr_pos hr_a hr_b hr_sep
  have hδ_le : r ≤ r + δ := le_add_of_nonneg_right hδ.le
  have hin_zero : ∀ u, u ∉ Icc (CD.z k - (r + δ)) (CD.z k + (r + δ)) → tentIn (CD.z k) r δ u = 0 :=
    fun u hu => tentIn_eq_zero_of_far hδ (le_of_lt (lt_of_le_of_lt hδ_le (abs_gt_of_notMem_Icc hu)))
  have hout_zero : ∀ u, u ∉ Icc (CD.z k - (r + δ)) (CD.z k + (r + δ)) →
      tentOut (CD.z k) r δ u = 0 :=
    fun u hu => tentOut_eq_zero_of_far hδ (le_of_lt (abs_gt_of_notMem_Icc hu))
  have hsub : Icc (CD.z k - (r + δ)) (CD.z k + (r + δ)) ⊆ Ioo CD.a CD.b :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hvag := hbSitesSrc_vague C D hc hs K hK ha_lo ha_hi hb
    (τ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n)
    (fun ε hε => hbSitesSrc_lower_of_sub_eta C D hc hs hη_o (Eventually.of_forall fun _ => le_rfl) hε)
    ν hν
  rw [← hCD] at hvag
  have hg := hvag (tentIn (CD.z k) r δ) (continuous_tentIn _ _ _)
    (tentIn_hasCompactSupport hδ hδ_le)
    (tsupport_subset_of_zero_off isClosed_Icc hin_zero |>.trans hsub)
  have hh := hvag (tentOut (CD.z k) r δ) (continuous_tentOut _ _ _)
    (tentOut_hasCompactSupport hδ le_rfl)
    (tsupport_subset_of_zero_off isClosed_Icc hout_zero |>.trans hsub)
  have hsum_in : ∑ j : Fin CD.K, CD.ω j * tentIn (CD.z k) r δ (CD.z j) = CD.ω k := by
    rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [tentIn_eq_zero_of_far hδ (le_of_lt (hr_sep j hj)), mul_zero])
      (fun h => absurd (Finset.mem_univ k) h)]
    rw [tentIn_center hδ hδr, mul_one]
  have hsum_out : ∑ j : Fin CD.K, CD.ω j * tentOut (CD.z k) r δ (CD.z j) = CD.ω k := by
    rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [tentOut_eq_zero_of_far hδ (hδsep j hj), mul_zero])
      (fun h => absurd (Finset.mem_univ k) h)]
    rw [tentOut_center hδ hr_pos.le, mul_one]
  rw [hsum_in] at hg
  rw [hsum_out] at hh
  exact window_mass_tendsto_of_tests hδ hloc hg hh

/-- The constrained threshold minus the gap is eventually positive. -/
lemma constrained_sub_eta_pos (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {η : ℕ → ℝ} (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n := by
  have hτ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, levelTime (-cStar * D.tm - ε) (c n) ≤
      constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n := fun ε hε =>
    hbSitesSrc_lower_of_sub_eta C D hc hs hη_o (Eventually.of_forall fun _ => le_rfl) hε
  filter_upwards [hτ 1 one_pos, hc.eventually (eventually_le_levelTime (-cStar * D.tm - 1) 1)]
    with n h1 h2
  linarith

/-- Local finiteness of the spectral measures of the near-optimal crossing measures at a Hermite-Biehler
level, from the cover `ν_n(F_n ∪ [B_n - η_n, ∞))ᶜ = 0`. -/
lemma hb_locFin_eventually (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {η : ℕ → ℝ} (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    ∀ᶠ n in atTop, IsLocallyFiniteMeasure (spectralMeasureSrc C.src (c n) (ν n)) := by
  have hτpos := constrained_sub_eta_pos C D hc hs hη_o
  have hsites : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), 0 < s i n :=
    eventually_all.2 (hbSites_pos D hc hs)
  have hcpos : ∀ᶠ n in atTop, 0 < c n ∧ 12 * C.a₀ ≤ c n := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  filter_upwards [hν, hsites, hτpos, hcpos] with n ⟨meas, hνn, hcov⟩ hpos hτ0 hcn
  rw [hνn]
  exact spectral_locFin_of_sites hcn.1 hcn.2 meas (F := hbPrescribedSet s n)
    (Set.finite_range _) (by rintro x ⟨i, rfl⟩; exact hpos i) hτ0 hcov

/-- Almost every near-optimal crossing point is positive. -/
lemma hb_ae_pos_eventually (C : CommonSource) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {η : ℕ → ℝ} (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), 0 < t := by
  have hτpos := constrained_sub_eta_pos C D hc hs hη_o
  have hsites : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D), 0 < s i n :=
    eventually_all.2 (hbSites_pos D hc hs)
  filter_upwards [hν, hsites, hτpos] with n ⟨meas, hνn, hcov⟩ hpos hτ0
  rw [hνn]
  have hae := measure_eq_zero_iff_ae_notMem.1 hcov
  filter_upwards [hae] with t ht
  have hm : t ∈ hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n) :=
    not_not.mp ht
  rcases hm with ⟨i, rfl⟩ | hm
  · exact hpos i
  · exact lt_of_lt_of_le hτ0 hm

/-- **`dsl:hb-shrinking-raw`, terminal node** (`k = m_0`, common source, every strict Hermite-Biehler level):
for near-optimal crossing measures `ν_n` on `F_n ∪ [B_n - η_n, ∞)` with `0 ≤ η_n = o(n^{1/3})`, `h_n → 0` and
`η_n / h_n → 0`, the raw mass of the physical window `[B_n - h_n, B_n + h_n]` satisfies
`ν_n([B_n - h_n, B_n + h_n]) / (2π V(c/12, B_n) J(B_n)) → ω_{m_0}`. -/
theorem gt_hb_shrinking_raw_terminal_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hηh : Tendsto (fun n => η n / h n) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (Icc (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - h n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) + h n))).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  have hBtend := hbSitesSrc_B_tend D hc hs C
  have hT_u : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 (CD.z k)) := by rw [hk]; exact hBtend
  have hBpos : ∀ᶠ n in atTop, 0 < constrainedThresholdS C.src (c n) (hbPrescribedSet s n) :=
    eventually_pos_of_uAiry_tendsto hc hBtend
  have hloc := hb_locFin_eventually C D hc hs hη_o ν hν
  have hpos := hb_ae_pos_eventually C D hc hs hη_o ν hν
  have hwin := hb_window_mass_tendsto C D hc hs K hK ha_lo ha_hi hb CD hCD hη_o ν hν k hr_pos
    (by rw [hk]; exact hr_a) (by rw [hk]; exact hr_b)
    (fun j hj => by
      rw [hk]
      exact hr_sep j (fun hz => hj (CD.hz_anti.injective (hz.trans hk.symm))))
  -- the sites lie outside the isolating window of `t_{m_0}`
  have hfar : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ᶠ n in atTop,
      r < |uAiry (c n) (s i n) - CD.z k| := by
    intro i
    obtain ⟨j, hj⟩ := CD.hS_sub i.1 i.2.1
    have hgap : r < |i.1 - CD.z k| := by
      rw [hk, hj]
      exact hr_sep j (fun hz => i.2.2 (hj ▸ hz))
    have hρ : 0 < |i.1 - CD.z k| - r := by linarith
    have htend := Metric.tendsto_nhds.1 (hbSites_tend D hc hs i) _ hρ
    filter_upwards [htend] with n hn
    rw [Real.dist_eq] at hn
    have htri := abs_sub_le i.1 (uAiry (c n) (s i n)) (CD.z k)
    rw [abs_sub_comm i.1 (uAiry (c n) (s i n))] at htri
    linarith
  have hsites_out : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D),
      s i n ∉ shrinkW (c n) (CD.z k) r := by
    filter_upwards [eventually_all.2 hfar] with n hn i hmem
    have h1 := hmem.2
    have h2 : |uAiry (c n) (s i n) - CD.z k| < r :=
      abs_sub_lt_iff.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
    linarith [hn i]
  have hηh1 : ∀ᶠ n in atTop, η n < h n :=
    (hηh.eventually (gt_mem_nhds one_pos)).and hh_pos |>.mono fun n hn => (div_lt_one hn.2).mp hn.1
  let G : ℕ → ℝ → ℝ := fun n t => max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 / h n
  have hG_nn : ∀ᶠ n in atTop, ∀ t, 0 ≤ G n t := by
    filter_upwards [hh_pos] with n hn t
    exact div_nonneg (le_max_right _ _) hn.le
  have hG_ge : ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n),
      t ∈ shrinkW (c n) (CD.z k) r \ shrinkI (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) (h n) →
        1 ≤ G n t := by
    filter_upwards [hν, hsites_out, hηh1, hh_pos, hpos] with n ⟨meas, hνn, hcov⟩ hso hηn hhn hpos_ae
    rw [← hνn] at hcov
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcov, hpos_ae] with t ht htpos hmem
    have hmF : t ∈ hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n) :=
      not_not.mp ht
    have hnotF : t ∉ hbPrescribedSet s n := by
      rintro ⟨i, rfl⟩
      exact hso i hmem.1
    have hgeB : constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n ≤ t := by
      rcases hmF with h1 | h1
      · exact absurd h1 hnotF
      · exact h1
    have hfarI : h n < |t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)| := by
      by_contra hcon
      push Not at hcon
      exact hmem.2 ⟨htpos, hcon⟩
    have hgt : h n + constrainedThresholdS C.src (c n) (hbPrescribedSet s n) < t := by
      rcases lt_abs.mp hfarI with h1 | h1
      · linarith
      · linarith
    show 1 ≤ max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 / h n
    rw [max_eq_left (by linarith), one_le_div hhn]
    linarith
  obtain ⟨C_r, hCr, hmomC⟩ := gt_hb_mass_first_moment_src C D hc hs K hK ha_lo ha_hi hb CD
    hCD hη_nn hη_o hr_pos hr_a hr_b hr_sep
  have hWc_eq : ∀ n, shrinkWc (c n) (CD.z k) r =
      {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |uAiry (c n) t - D.tm| ≤ r} := by
    intro n; unfold shrinkWc; rw [hk]
  have hcomb : ∀ (n : ℕ) (μ : Measure ℝ), ∫ t in shrinkWc (c n) (CD.z k) r,
      G n t * spectralWeightSrc C.src (c n) t ∂μ = (1 / h n) * ∫ t in shrinkWc (c n) (CD.z k) r,
        max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
          spectralWeightSrc C.src (c n) t ∂μ := by
    intro n μ
    rw [← integral_const_mul]
    congr 1
    funext t
    simp only [G]
    ring
  have hGint : ∀ᶠ n in atTop, IntegrableOn (fun t => G n t * spectralWeightSrc C.src (c n) t)
      (shrinkWc (c n) (CD.z k) r) (ν n) := by
    filter_upwards [hmomC, hν, hh_pos] with n hm ⟨meas, hνn, hcov⟩ hhn
    obtain ⟨hint, _⟩ := hm meas hcov
    rw [hνn, hWc_eq n]
    have hfun : (fun t => G n t * spectralWeightSrc C.src (c n) t) = fun t =>
        (1 / h n) * (max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
          spectralWeightSrc C.src (c n) t) := by
      funext t
      simp only [G]
      ring
    rw [hfun]
    exact hint.const_mul _
  have hmom : Tendsto (fun n => ∫ t in shrinkWc (c n) (CD.z k) r,
      G n t * spectralWeightSrc C.src (c n) t ∂(ν n)) atTop (𝓝 0) := by
    have hub : ∀ᶠ n in atTop, ∫ t in shrinkWc (c n) (CD.z k) r,
        G n t * spectralWeightSrc C.src (c n) t ∂(ν n) ≤ C_r * (η n / h n) := by
      filter_upwards [hmomC, hν, hh_pos] with n hm ⟨meas, hνn, hcov⟩ hhn
      obtain ⟨_, hle⟩ := hm meas hcov
      rw [hνn, hcomb n meas.ν, hWc_eq n]
      have h1 := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 1 / h n by positivity)
      calc (1 / h n) * ∫ t in {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |uAiry (c n) t - D.tm| ≤ r},
              max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
                spectralWeightSrc C.src (c n) t ∂meas.ν
          ≤ (1 / h n) * (C_r * η n) := h1
        _ = C_r * (η n / h n) := by ring
    have hlo : ∀ᶠ n in atTop, 0 ≤ ∫ t in shrinkWc (c n) (CD.z k) r,
        G n t * spectralWeightSrc C.src (c n) t ∂(ν n) := by
      filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀),
        hG_nn] with n h1 h2 hgn
      refine setIntegral_nonneg (measurableSet_shrinkWc _ _ _) ?_
      intro t ht
      exact mul_nonneg (hgn t) (spectralWeightSrc_pos h1 (by linarith) ht.1).le
    have hlim : Tendsto (fun n => C_r * (η n / h n)) atTop (𝓝 0) := by
      simpa using hηh.const_mul C_r
    exact squeeze_zero' hlo hub hlim
  have hI_fin : ∀ᶠ n in atTop,
      ν n (shrinkI (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) (h n)) < ⊤ := by
    filter_upwards [hν] with n ⟨meas, hνn, _⟩
    rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top_src meas
      (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) + h n))
    intro t ht
    exact ⟨le_of_lt ht.1, by linarith [(abs_le.mp ht.2).2]⟩
  have hmain := shrink_mass_tendsto C hc hr_pos hT_u hBpos hh_pos hh_o ν hloc hwin G hG_nn hG_ge
    hGint hmom hI_fin
  exact shrink_final_icc C ν hpos hmain

/-- **`dsl:hb-shrinking-raw`, double node** (`k > m_0`, `z_k ∉ D.S`, common source, every strict level): for
near-optimal crossing measures `ν_n` on `F_n ∪ [B_n - η_n, ∞)` with `0 ≤ η_n = o(n^{1/3})`, a double-zero
position `t*_{k,n}` (the positions of `gt_hb_clusters_fixedWeight`, given through `htStar_zero`), `h_n → 0` and
`n^{1/3} η_n / h_n² → 0`, the raw mass of `[t*_{k,n} - h_n, t*_{k,n} + h_n]` satisfies
`ν_n(...) / (2π V(c/12, t*) J(t*)) → ω_k`. -/
theorem gt_hb_shrinking_raw_double_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hTpos : ∀ᶠ n in atTop, 0 < tStar n := eventually_pos_of_uAiry_tendsto hc htStar_tend
  have hloc := hb_locFin_eventually C D hc hs hη_o ν hν
  have hpos := hb_ae_pos_eventually C D hc hs hη_o ν hν
  have hwin := hb_window_mass_tendsto C D hc hs K hK ha_lo ha_hi hb CD hCD hη_o ν hν k hr_pos
    hr_a hr_b hr_sep
  obtain ⟨C_kr, hC, hmomC⟩ := gt_hb_mass_second_moment_src C D hc hs K hK ha_lo ha_hi hb CD hCD
    hη_nn hη_o k hkS htStar_tend htStar_zero hr_pos hr_a hr_b hr_sep
  let G : ℕ → ℝ → ℝ := fun n t => (t - tStar n) ^ 2 / (h n) ^ 2
  have hG_nn : ∀ᶠ n in atTop, ∀ t, 0 ≤ G n t := by
    filter_upwards with n t
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG_ge : ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n),
      t ∈ shrinkW (c n) (CD.z k) r \ shrinkI (tStar n) (h n) → 1 ≤ G n t := by
    filter_upwards [hh_pos] with n hhn
    refine ae_of_all _ fun t ht => ?_
    have hfar : h n < |t - tStar n| := by
      by_contra hcon
      push Not at hcon
      exact ht.2 ⟨ht.1.1, hcon⟩
    have hsq : (h n) ^ 2 < (t - tStar n) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hhn]
      exact hfar
    show 1 ≤ (t - tStar n) ^ 2 / (h n) ^ 2
    rw [one_le_div (by positivity)]
    exact hsq.le
  have hcomb : ∀ (n : ℕ) (μ : Measure ℝ), ∫ t in shrinkWc (c n) (CD.z k) r,
      G n t * spectralWeightSrc C.src (c n) t ∂μ = (1 / (h n) ^ 2) * ∫ t in shrinkWc (c n) (CD.z k) r,
        (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂μ := by
    intro n μ
    rw [← integral_const_mul]
    congr 1
    funext t
    simp only [G]
    ring
  have hGint : ∀ᶠ n in atTop, IntegrableOn (fun t => G n t * spectralWeightSrc C.src (c n) t)
      (shrinkWc (c n) (CD.z k) r) (ν n) := by
    filter_upwards [hmomC, hν, hh_pos] with n hm ⟨meas, hνn, hcov⟩ hhn
    obtain ⟨hint, _⟩ := hm meas hcov
    rw [hνn]
    have hfun : (fun t => G n t * spectralWeightSrc C.src (c n) t) = fun t =>
        (1 / (h n) ^ 2) * ((t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t) := by
      funext t
      simp only [G]
      ring
    rw [hfun]
    exact hint.const_mul _
  have hmom : Tendsto (fun n => ∫ t in shrinkWc (c n) (CD.z k) r,
      G n t * spectralWeightSrc C.src (c n) t ∂(ν n)) atTop (𝓝 0) := by
    have hub : ∀ᶠ n in atTop, ∫ t in shrinkWc (c n) (CD.z k) r,
        G n t * spectralWeightSrc C.src (c n) t ∂(ν n) ≤
          C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) := by
      filter_upwards [hmomC, hν, hh_pos] with n hm ⟨meas, hνn, hcov⟩ hhn
      obtain ⟨_, hle⟩ := hm meas hcov
      rw [hνn, hcomb n meas.ν]
      have h1 := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 1 / (h n) ^ 2 by positivity)
      calc (1 / (h n) ^ 2) * ∫ t in shrinkWc (c n) (CD.z k) r,
              (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂meas.ν
          ≤ (1 / (h n) ^ 2) * (C_kr * (c n) ^ ((1 : ℝ) / 3) * η n) := h1
        _ = C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) := by ring
    have hlo : ∀ᶠ n in atTop, 0 ≤ ∫ t in shrinkWc (c n) (CD.z k) r,
        G n t * spectralWeightSrc C.src (c n) t ∂(ν n) := by
      filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
        with n h1 h2
      refine setIntegral_nonneg (measurableSet_shrinkWc _ _ _) ?_
      intro t ht
      exact mul_nonneg (by simp only [G]; positivity)
        (spectralWeightSrc_pos h1 (by linarith) ht.1).le
    have hlim : Tendsto (fun n => C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2)) atTop (𝓝 0) := by
      simpa using hrate.const_mul C_kr
    exact squeeze_zero' hlo hub hlim
  have hI_fin : ∀ᶠ n in atTop, ν n (shrinkI (tStar n) (h n)) < ⊤ := by
    filter_upwards [hν] with n ⟨meas, hνn, _⟩
    rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top_src meas (tStar n + h n))
    intro t ht
    exact ⟨le_of_lt ht.1, by linarith [(abs_le.mp ht.2).2]⟩
  have hmain := shrink_mass_tendsto C hc hr_pos htStar_tend hTpos hh_pos hh_o ν hloc hwin G hG_nn
    hG_ge hGint hmom hI_fin
  exact shrink_final_icc C ν hpos hmain


/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_terminal_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_terminal_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_double_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_double_src

/-- **`dsl:hb-shrinking-raw` at a double node, with the positions from the clusters theorem** (common source, every
strict level): for every node `z_k ∉ D.S`, the common cluster positions `t*_{k,n}` of `gt_hb_clusters_fixedWeight` exist,
are double zeros of every weak extremal, and the raw mass of `[t*_{k,n} - h_n, t*_{k,n} + h_n]` satisfies
`ν_n(...) / (2π V(c/12, t*) J(t*)) → ω_k` under `n^{1/3} η_n / h_n² → 0`. No `tStar` hypothesis is needed. -/
theorem gt_hb_shrinking_raw_nonS_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    ∃ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
          (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
      Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
        (2 * Real.pi * C.src.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
        atTop (𝓝 (CD.ω k)) := by
  obtain ⟨tS, hA, -, hC, -, -, -⟩ :=
    gt_hb_clusters_src C D hc hs K hK ha_lo ha_hi hb CD hCD
  have hzero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tS k n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tS k n) : ℂ) = 2 := by
    filter_upwards [hC] with n hn gs hgs
    have := hn gs hgs k
    rw [ite_eq_right hkS] at this
    exact this
  have hlim := gt_hb_shrinking_raw_double_src C D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hη_o
    hh_pos hh_o hrate k hkS (tStar := fun n => tS k n) (hA k).1 hzero hr_pos hr_a hr_b hr_sep ν hν
  exact ⟨fun n => tS k n, (hA k).1, hzero, hlim⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_nonS_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_nonS_src

/-! ### Fixed-weight forms (`CommonSource.ofProblem` cases)

The three fixed-weight headlines of `dsl:hb-shrinking-raw` are the common-source ones at
`CommonSource.ofProblem prob`: the crossing measures, the threshold and the spectral objects agree by the
bridge lemmas of `Mixtures/HbSrcBridge` and `Mixtures/CommonSourceProblem`. -/

/-- **`dsl:hb-shrinking-raw`, terminal node, fixed weight**: the common-source headline at
`CommonSource.ofProblem prob`. -/
theorem gt_hb_shrinking_raw_terminal_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hηh : Tendsto (fun n => η n / h n) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (Icc (constrainedThreshold prob (c n) (hbPrescribedSet s n) - h n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n) + h n))).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (constrainedThreshold prob (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThreshold prob (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (ShiftSource.ofProblem prob) (c n / 12),
      ν n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    rw [ofProblem_constrainedThresholdS]
    exact (exists_admissible_iff prob (c n / 12) (fun μ => ν n = μ ∧
      μ (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)).1 hn
  simp only [← ofProblem_constrainedThresholdS]
  simpa only [CommonSource.ofProblem_src, ofProblem_cardyV] using
    gt_hb_shrinking_raw_terminal_src (CommonSource.ofProblem prob) D hc hs K hK ha_lo ha_hi hb CD hCD
      hη_nn hη_o hh_pos hh_o hηh k hk hr_pos hr_a hr_b hr_sep ν hν'

/-- **`dsl:hb-shrinking-raw`, double node, fixed weight**: the common-source headline at
`CommonSource.ofProblem prob`. -/
theorem gt_hb_shrinking_raw_double_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal prob (c n) (hbPrescribedSet s n)
        (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
      (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (ShiftSource.ofProblem prob) (c n / 12),
      ν n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    rw [ofProblem_constrainedThresholdS]
    exact (exists_admissible_iff prob (c n / 12) (fun μ => ν n = μ ∧
      μ (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)).1 hn
  have htS : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)
        (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc (ShiftSource.ofProblem prob) (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2 := by
    filter_upwards [htStar_zero] with n hn gs hgs
    rw [isSourceWeakExtremalOn_ofProblem, ofProblem_constrainedThresholdS] at hgs
    rw [psiTildeSrc_ofProblem]
    exact hn gs hgs
  simpa only [CommonSource.ofProblem_src, ofProblem_cardyV] using
    gt_hb_shrinking_raw_double_src (CommonSource.ofProblem prob) D hc hs K hK ha_lo ha_hi hb CD hCD
      hη_nn hη_o hh_pos hh_o hrate k hkS htStar_tend htS hr_pos hr_a hr_b hr_sep ν hν'

/-- **`dsl:hb-shrinking-raw` at a double node, fixed weight, positions from the clusters theorem**: the
common-source headline `gt_hb_shrinking_raw_nonS_src` at `CommonSource.ofProblem prob`. -/
theorem gt_hb_shrinking_raw_fixedWeight_nonS (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    ∃ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal prob (c n) (hbPrescribedSet s n)
          (constrainedThreshold prob (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTilde prob (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
      Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
        (2 * Real.pi * prob.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
        atTop (𝓝 (CD.ω k)) := by
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (ShiftSource.ofProblem prob) (c n / 12),
      ν n = meas.ν ∧ meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    filter_upwards [hν] with n hn
    rw [ofProblem_constrainedThresholdS]
    exact (exists_admissible_iff prob (c n / 12) (fun μ => ν n = μ ∧
      μ (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)).1 hn
  obtain ⟨tStar, h1, h2, h3⟩ := gt_hb_shrinking_raw_nonS_src (CommonSource.ofProblem prob) D hc hs K hK ha_lo
    ha_hi hb CD hCD hη_nn hη_o hh_pos hh_o hrate k hkS hr_pos hr_a hr_b hr_sep ν hν'
  refine ⟨tStar, h1, ?_, by simpa only [CommonSource.ofProblem_src, ofProblem_cardyV] using h3⟩
  filter_upwards [h2] with n hn gs hgs
  have hgs' : IsSourceWeakExtremalOn (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)
      (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)) gs := by
    rw [isSourceWeakExtremalOn_ofProblem, ofProblem_constrainedThresholdS]
    exact hgs
  have key : gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc (ShiftSource.ofProblem prob) (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2 :=
    hn gs hgs'
  rw [psiTildeSrc_ofProblem] at key
  exact key


/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_terminal_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_terminal_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_double_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_double_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_fixedWeight_nonS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_fixedWeight_nonS

end FormalResearch.ModularBootstrap.Mixtures
