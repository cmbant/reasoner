module

public import FormalResearch.ModularBootstrap.Mixtures.HBClustersSrc
public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture
public import FormalResearch.ModularBootstrap.Mixtures.MixtureRebaseHelpers
public import FormalResearch.ModularBootstrap.Mixtures.MixtureRigidityR
public import FormalResearch.ModularBootstrap.Duality.Primal.PrimalFull

/-!
# Theorem PM (`pmix:main`), clause (5): `dsl:hb-clusters` for positive finite mixtures

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`) clause (5) and
Theorem PM.12 (`pmix:rigidity`) (c), together with `dual_spectrum_limit.tex`, Theorem E'-HB
(`dsl:hb-clusters`) (a), (b).  The companion `dsl:hb-mass` bounds and raw-mass limits are in
`Mixtures/MixtureHBMass`, `Mixtures/MixtureHBRawMass`, and `Mixtures/MixtureHBRawMassGeneral`.

Transports `gt_hb_clusters_src`, `gt_hb_clusters_prescribed_raw_src`, and
`gt_hb_clusters_inactive_src` (`Mixtures/HBClustersSrc`) from the rebased common source
`M.rebase.commonSource` at `c' = c - 12 r_min` to any positive finite mixture `M : MixtureData` in
the **original parameter `c = n`**, original Airy chart `u_n = uAiry c`, and un-rebased amplitude
`A_orig(ξ_*) = M.toSource.ampl xiStar`:

1. `IsMixHBClusterPoints` and `gt_hb_clusters_mixture`: Theorem E'-HB (`dsl:hb-clusters`) (a) at
   every strict Hermite--Biehler level `D : ShellHBData` (common cluster positions `tStar k n`,
   `u_n` and `chartUT` limits, terminal and prescribed-site identifications, eventual existence of
   weak extremals `gs` and their zeros with simple/double orders `1` and `2` expressed as analytic
   orders of `psiTildeSrc` in the rebased Langer chart `chartUT (c - 12 r_min)` rather than of `gs`
   directly on `ℝ`, window support isolation, uniform normalised weights `dsl:hb-dk`, and uniform
   raw-mass equivalents `dsl:hb-raw` with `A_orig(ξ_*)` and `b_{k,n} = o(n^{1/3})`).
2. `gt_hb_clusters_prescribed_raw_mixture`: `dsl:hb-clusters` (a) raw-mass equivalents at the
   prescribed sites along near-optimal crossing sequences `τ_n ≥ B_n - o(n^{1/3})`.
3. `gt_hb_clusters_inactive_mixture`: Theorem E'-HB (`dsl:hb-clusters`) (b), exact inactivity of
   additional compact site sets `E_n` whose original-chart images lie in a fixed compact subset of
   `{u : Re G_N(u) > 0}`.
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
  FormalResearch.ModularBootstrap.FoldTip FormalResearch.ModularBootstrap.Duality
  FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

/-! ### 1. HB-specific rebase helpers (built on `MixtureRebaseHelpers` and `MixtureHBShift`) -/

/-- Prescribed-site accuracy `|s_{i,n} - levelTime (-c_* z_i) c_n| ≤ ε c_n^{1/3}` transports from
the original parameter `c_n` to the rebased parameter `c_n - 12 r_min`. -/
lemma mix_hbSites_rebase (M : MixtureData) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)) :
    ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n - 12 * M.rmin)| ≤
        ε * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := by
  intro i ε hε
  filter_upwards [hs i (ε / 4) (by positivity),
    hc.eventually (siteTransfer (-cStar * i.1) M.rmin_nonneg hε)] with n h1 h2
  exact h2 _ h1

/-- Rebase invariance of `IsSourceWeakExtremalOn`. -/
lemma rebase_isSourceWeakExtremalOn_iff (M : MixtureData) (c : ℝ) (F : Set ℝ) (B : ℝ)
    (gs : ℝ → ℝ) :
    IsSourceWeakExtremalOn M.rebase.toSource (c - 12 * M.rmin) F B gs ↔
      IsSourceWeakExtremalOn M.toSource c F B gs := by
  unfold IsSourceWeakExtremalOn
  rw [M.rebase_charge c, M.rebase_testClass_iff, M.rebase_cardyNorm, M.rebase_gVac]

/-- Eventual existence of a weak extremal `gs` on `hbPrescribedSet s n ∪ [B_n, ∞)` for a positive
finite mixture `M : MixtureData` along `c_n → ∞` (`ds:primal` via `theorem_primal_full_mixture`). -/
lemma mix_hb_weakExtremal_exists (M : MixtureData) (D : ShellHBData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3)) :
    ∀ᶠ n in atTop, ∃ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs := by
  have hs_pos : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ᶠ n in atTop, 0 < s i n :=
    fun i => eventually_pos_of_uAiry_tendsto hc (hbSites_tend D hc hs i)
  filter_upwards [hbPrescribedSet_subset_Ioi hs_pos,
    hc.eventually_gt_atTop (12 * max M.rebase.Smax 0 + 12 * M.rmin)] with n hFpos hcn
  have hc'pos : 0 < c n - 12 * M.rmin := by
    have : 0 ≤ max M.rebase.Smax 0 := le_max_right _ _
    linarith
  have hc'S : 12 * M.rebase.Smax ≤ c n - 12 * M.rmin := by
    have : M.rebase.Smax ≤ max M.rebase.Smax 0 := le_max_left _ _
    linarith
  obtain ⟨-, ⟨gs, ⟨htc, hM, hvac, hnn, -⟩, -⟩, -⟩ :=
    theorem_primal_full_mixture M hc'pos hc'S (isCompact_hbPrescribedSet s n) hFpos
  exact ⟨gs, htc, hM, hvac, hnn⟩

/-- Any strict isolating radius `r` around `z₀` in `(CD.a, CD.b)` can be enlarged slightly to
`r' > r` while preserving isolation from `CD.a`, `CD.b`, and all `CD.z j ≠ z₀`. -/
lemma exists_larger_isolating_radius {H : HermiteBiehlerData} (CD : HbClusterData H)
    {z₀ r : ℝ} (hr_a : CD.a < z₀ - r) (hr_b : z₀ + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ z₀ → r < |CD.z j - z₀|) :
    ∃ r' : ℝ, r < r' ∧ CD.a < z₀ - r' ∧ z₀ + r' < CD.b ∧
      ∀ j : Fin CD.K, CD.z j ≠ z₀ → r' < |CD.z j - z₀| := by
  classical
  let S_sep : Finset ℝ :=
    (Finset.univ.filter fun j : Fin CD.K => CD.z j ≠ z₀).image fun j => |CD.z j - z₀| - r
  let δ_sep : ℝ := if h : S_sep.Nonempty then S_sep.min' h else 1
  have hδ_sep : 0 < δ_sep := by
    dsimp [δ_sep]
    split_ifs with h
    · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (S_sep.min'_mem h)
      have hj' := (Finset.mem_filter.mp hj).2
      rw [← hjeq]
      linarith [hr_sep j hj']
    · exact one_pos
  have hδ_le : ∀ j : Fin CD.K, CD.z j ≠ z₀ → δ_sep ≤ |CD.z j - z₀| - r := by
    intro j hj
    have hmem : |CD.z j - z₀| - r ∈ S_sep :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hne : S_sep.Nonempty := ⟨_, hmem⟩
    dsimp [δ_sep]
    rw [dite_eq_left hne]
    exact S_sep.min'_le _ hmem
  set δ : ℝ := min (z₀ - r - CD.a) (min (CD.b - (z₀ + r)) δ_sep) / 2
  have hδ : 0 < δ := half_pos (lt_min (by linarith) (lt_min (by linarith) hδ_sep))
  refine ⟨r + δ, by linarith, ?_, ?_, fun j hj => ?_⟩
  · have : δ < z₀ - r - CD.a :=
      (half_lt_self (lt_min (by linarith) (lt_min (by linarith) hδ_sep))).trans_le (min_le_left _ _)
    linarith
  · have : δ < CD.b - (z₀ + r) :=
      (half_lt_self (lt_min (by linarith) (lt_min (by linarith) hδ_sep))).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have : δ < δ_sep :=
      (half_lt_self (lt_min (by linarith) (lt_min (by linarith) hδ_sep))).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hδ_le j hj]

/-! ### 2. Theorem E'-HB (`dsl:hb-clusters`) (a) and (b) for positive finite mixtures -/

/-- Full cluster-point specification of Theorem E'-HB (`dsl:hb-clusters` (a)) for a positive finite
mixture `M : MixtureData` in the original parameter `c = n` and original chart `u_n = uAiry c`,
including eventual existence of a weak extremal `gs` on `hbPrescribedSet s n ∪ [B_n, ∞)`.
Note: the simple/double zero multiplicities (`1` at `z_k ∈ D.S` and `2` at `z_k ∉ D.S`) are
analytic orders of the holomorphic Langer-chart profile
`psiTildeSrc M.rebase.toSource (c_n - 12 r_min) gs` at `chartUT (c_n - 12 r_min) (tStar k n)`
(`dual_spectrum.tex` line 190), not orders of `gs` directly on `ℝ`. -/
def IsMixHBClusterPoints (M : MixtureData) (D : ShellHBData) (c : ℕ → ℝ)
    (s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (tStar : Fin CD.K → ℕ → ℝ) : Prop :=
  (∀ k : Fin CD.K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (CD.z k)) ∧
    Tendsto (fun n => chartUT (c n) (tStar k n)) atTop (𝓝 (CD.z k))) ∧
  (∀ᶠ n in atTop,
    StrictMono (fun k => tStar k n) ∧
    (∀ k : Fin CD.K, 0 < tStar k n) ∧
    (∀ k : Fin CD.K, CD.z k = D.tm →
      tStar k n = constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) ∧
    (∀ (k : Fin CD.K) (hmem : CD.z k ∈ D.S ∧ CD.z k ≠ D.tm),
      tStar k n = s ⟨CD.z k, hmem⟩ n)) ∧
  (∀ᶠ n in atTop,
    (∃ gs : ℝ → ℝ, IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
      (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs) ∧
    ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
      ∀ k : Fin CD.K, gs (tStar k n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
          (chartUT (c n - 12 * M.rmin) (tStar k n) : ℂ) =
            if CD.z k ∈ D.S then 1 else 2) ∧
  (∀ a' b' : ℝ, CD.a < a' → a' < CD.z ⟨CD.K - 1, Nat.sub_lt CD.hK zero_lt_one⟩ →
    CD.z ⟨0, CD.hK⟩ < b' → b' < CD.b →
    ∀ᶠ n in atTop, ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))ᶜ = 0 →
      (∀ k : Fin CD.K, 0 < meas.ν {tStar k n}) ∧
      meas.ν ({t ∈ Ioi (0 : ℝ) | uAiry (c n) t ∈ Icc a' b'} \
        Set.range (fun k => tStar k n)) = 0) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))ᶜ = 0 →
      ∀ k : Fin CD.K,
        |spectralWeightSrc M.toSource (c n) (tStar k n) * (meas.ν {tStar k n}).toReal -
          CD.ω k| ≤ ε) ∧
  (let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
    M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)
  (∀ k : Fin CD.K, Tendsto (fun n =>
    (tStar k n - xiBar * c n + cStar * CD.z k * (c n) ^ ((1 : ℝ) / 3)) /
      (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))ᶜ = 0 →
      ∀ k : Fin CD.K,
        let bk := tStar k n - xiBar * c n + cStar * CD.z k * (c n) ^ ((1 : ℝ) / 3)
        |(meas.ν {tStar k n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
            (2 * Real.pi * CD.z k / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) * bk)) - 1| ≤ ε)

/-- **`dsl:hb-clusters` (a) for positive finite mixtures** (`dual_spectrum_limit.tex`, Theorem E'-HB
(a), `pmix:main` (5)), in the original parameter `c = n`, original Airy chart `u_n = uAiry c`, and
un-rebased amplitude `A_orig(ξ_*) = M.toSource.ampl xiStar` (with `b_{k,n} = o(c_n^{1/3})` and
eventual existence of weak extremals `gs` proved explicitly). Note: zero multiplicities (`1` at
`z_k ∈ D.S` and `2` at `z_k ∉ D.S`) are analytic orders of `psiTildeSrc` in the rebased Langer chart
`chartUT (c - 12 r_min)`, not orders of `gs` directly on `ℝ`. -/
theorem gt_hb_clusters_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb) :
    ∃ tStar : Fin CD.K → ℕ → ℝ, IsMixHBClusterPoints M D c s CD tStar := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hs' := mix_hbSites_rebase M D hc hs
  obtain ⟨tStar, hm1, hm2, hm3, hm4, hm5, hm6⟩ :=
    gt_hb_clusters_src C D hc' hs' K hK ha_lo ha_hi hb CD hCD
  have hB : ∀ n, constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) := fun n =>
    M.rebase_constrainedThresholdS (c n) (hbPrescribedSet s n)
  have hqinv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)).inv₀ one_ne_zero
  have hu_orig : ∀ k : Fin CD.K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (CD.z k)) :=
    fun k => (mix_uAiry_rebase_tendsto_iff M hc (CD.z k)).1 (hm1 k).1
  refine ⟨tStar, fun k => ⟨hu_orig k, mix_chartUT_tendsto_of_uAiry hc (hu_orig k)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hm2] with n hn
    refine ⟨hn.1, hn.2.1, fun k hk => (hn.2.2.1 k hk).trans (hB n), hn.2.2.2⟩
  · filter_upwards [mix_hb_weakExtremal_exists M D hc hs, hm3] with n hex hn
    refine ⟨hex, fun gs hgs k => ?_⟩
    have hgs' : IsSourceWeakExtremalOn C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) gs := by
      rw [hB n]
      exact (rebase_isSourceWeakExtremalOn_iff M (c n) _ _ gs).2 hgs
    exact hn gs hgs' k
  · intro a' b' ha' ha'z hzb' hb'
    set a'' := (CD.a + a') / 2
    set b'' := (b' + CD.b) / 2
    have ha1 : CD.a < a'' := by dsimp [a'']; linarith
    have ha2 : a'' < CD.z ⟨CD.K - 1, Nat.sub_lt CD.hK zero_lt_one⟩ := by dsimp [a'']; linarith
    have hb1 : CD.z ⟨0, CD.hK⟩ < b'' := by dsimp [b'']; linarith
    have hb2 : b'' < CD.b := by dsimp [b'']; linarith
    have hδ : 0 < min (a' - a'') (b'' - b') := lt_min (by dsimp [a'']; linarith)
      (by dsimp [b'']; linarith)
    set B_u : ℝ := max |a'| |b'|
    filter_upwards [hm4 a'' b'' ha1 ha2 hb1 hb2,
      mix_uAiry_sub_eventually_lt M hc (le_max_of_le_left (abs_nonneg a') : 0 ≤ B_u) hδ]
      with n h4 hsub meas hmeas
    have hmeas' : (M.crossingRebaseAt meas).ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)))ᶜ = 0 := by
      rw [hB n]; exact hmeas
    obtain ⟨hatoms, hnull⟩ := h4 (M.crossingRebaseAt meas) hmeas'
    refine ⟨hatoms, measure_mono_null ?_ hnull⟩
    intro t ht
    refine ⟨⟨ht.1.1, ?_⟩, ht.2⟩
    have hu_in : uAiry (c n) t ∈ Icc a' b' := ht.1.2
    have hu_B : |uAiry (c n) t| ≤ B_u := by
      rw [abs_le]; dsimp [B_u]
      exact ⟨by linarith [neg_abs_le a', le_max_left |a'| |b'|, hu_in.1],
        by linarith [le_abs_self b', le_max_right |a'| |b'|, hu_in.2]⟩
    have hd := abs_lt.mp (hsub t (Or.inl hu_B))
    have hm_l := min_le_left (a' - a'') (b'' - b')
    have hm_r := min_le_right (a' - a'') (b'' - b')
    exact ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
  · intro ε hε
    have hq_all : ∀ᶠ n in atTop, ∀ k : Fin CD.K,
        |(((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ - 1| ≤
          min 1 (ε / (4 * (|CD.ω k| + 1))) := by
      rw [eventually_all]
      intro k
      have hηk : 0 < min 1 (ε / (4 * (|CD.ω k| + 1))) := lt_min one_pos (by positivity)
      exact (Metric.tendsto_nhds.1 hqinv _ hηk).mono fun n h => by
        rw [Real.dist_eq] at h; exact h.le
    filter_upwards [hm5 (ε / 4) (by positivity), hq_all,
      hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h5 hq hc0 hc'0 meas hmeas k
    have hmeas' : (M.crossingRebaseAt meas).ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)))ᶜ = 0 := by
      rw [hB n]; exact hmeas
    have hx := h5 (M.crossingRebaseAt meas) hmeas' k
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) (tStar k n) =
        M.toSource.cardyV (c n / 12) (tStar k n) := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
      rw [M.rebase_charge, M.rebase_cardyV]
    have hJ : jAiry (c n) (tStar k n) =
        jAiry (c n - 12 * M.rmin) (tStar k n) * ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) :=
      jAiry_eq_mul_ratio hc'0 hc0 _
    have hprod : spectralWeightSrc M.toSource (c n) (tStar k n) * (meas.ν {tStar k n}).toReal =
        (spectralWeightSrc C.src (c n - 12 * M.rmin) (tStar k n) * (meas.ν {tStar k n}).toReal) *
          (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
      unfold spectralWeightSrc
      rw [hV, hJ]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hprod]
    exact ratio_uniform_bound hε hx (hq k)
  · dsimp only
    refine ⟨fun k => ?_, fun ε hε => ?_⟩
    · have hpos := tendsto_position_of_uAiry hc (hu_orig k)
      have hadd := hpos.add (tendsto_const_nhds (x := cStar * CD.z k))
      rw [neg_mul, neg_add_cancel] at hadd
      refine hadd.congr' ?_
      filter_upwards [hc.eventually_gt_atTop 0] with n h0
      have hp : (c n) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
      field_simp [hp]
    · have hη1 : 0 < min 1 (ε / (4 * (|(1 : ℝ)| + 1))) := lt_min one_pos (by positivity)
      have hqev := (Metric.tendsto_nhds.1 hqinv _ hη1).mono fun n h => by
        rw [Real.dist_eq] at h; exact h.le
      filter_upwards [hm6 (ε / 4) (by positivity), hqev,
        hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h6 hqn hc0 hc'0 meas hmeas k
      have hmeas' : (M.crossingRebaseAt meas).ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)))ᶜ = 0 := by
        rw [hB n]; exact hmeas
      have hx := h6 (M.crossingRebaseAt meas) hmeas' k
      dsimp only at hx ⊢
      set ao := (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
        M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * CD.ω k
      set ar := (2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
        C.src.ampl xiStar / (Real.sqrt 3 * betaTip)) * CD.ω k
      have hr_amp : ar = Real.exp (4 * π * M.rmin * xiStar) * ao := by
        dsimp [ao, ar]
        change (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.rebase.toSource.w - 1) *
          M.rebase.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * CD.ω k = _
        rw [M.rebase_toSource_w, MixtureData.rebase_ampl, show M.toSource.w = M.w from rfl]
        ring
      have hden := hbRaw_den_eq M.rmin (c n) (tStar k n) (CD.z k) ao ar hc0 hc'0 hr_amp
      dsimp only at hden
      have hprod : (meas.ν {tStar k n}).toReal /
          (ao * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
              (2 * Real.pi * CD.z k / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) *
                (tStar k n - xiBar * c n + cStar * CD.z k * (c n) ^ ((1 : ℝ) / 3)))) =
          ((meas.ν {tStar k n}).toReal /
            (ar * (c n - 12 * M.rmin) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * (c n - 12 * M.rmin) -
                (2 * Real.pi * CD.z k / (3 * betaTip)) *
                  (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) *
                  (tStar k n - xiBar * (c n - 12 * M.rmin) +
                    cStar * CD.z k * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3))))) *
            (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
        rw [hden]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      dsimp only [ao] at hprod
      rw [hprod]
      exact ratio_uniform_bound hε hx hqn

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_clusters_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_clusters_mixture

/-- **`dsl:hb-clusters` (a), near-optimal prescribed sites for positive finite mixtures** (raw mass
`dsl:hb-raw` at the prescribed sites for mixed crossing measures on `F_n ∪ [τ_n, ∞)` with
`τ_n ≥ B_n - η_n`, `η_n = o(c_n^{1/3})`), in the original parameter `c = n` with un-rebased
amplitude `A_orig(ξ_*) = M.toSource.ampl xiStar`. -/
theorem gt_hb_clusters_prescribed_raw_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {τ : ℕ → ℝ} {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hτ_lb : ∀ᶠ n in atTop, constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n ≤ τ n) :
    let amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
      M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (τ n))ᶜ = 0 →
        ∀ (i : HbNodes (shellHBToHermiteBiehlerData D)) (k : Fin CD.K), CD.z k = i.1 →
          let bi := s i n - xiBar * c n + cStar * i.1 * (c n) ^ ((1 : ℝ) / 3)
          |(meas.ν {s i n}).toReal / (amp * CD.ω k * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
              (2 * Real.pi * i.1 / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * bi)) - 1| ≤ ε := by
  dsimp only
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hτ_lb' : ∀ᶠ n in atTop,
      constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n ≤ τ n := by
    filter_upwards [hτ_lb] with n hn
    change constrainedThresholdS M.rebase.toSource (c n - 12 * M.rmin) _ - η n ≤ τ n
    rwa [M.rebase_constrainedThresholdS]
  have hsrc := gt_hb_clusters_prescribed_raw_src C D hc' (mix_hbSites_rebase M D hc hs)
    K hK ha_lo ha_hi hb CD hCD hη_nn (mix_eta_littleO_rebase M hc hη_o) hτ_lb'
  have hqinv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)).inv₀ one_ne_zero
  intro ε hε
  have hη1 : 0 < min 1 (ε / (4 * (|(1 : ℝ)| + 1))) := lt_min one_pos (by positivity)
  have hqev := (Metric.tendsto_nhds.1 hqinv _ hη1).mono fun n h => by
    rw [Real.dist_eq] at h; exact h.le
  filter_upwards [hsrc (ε / 4) (by positivity), hqev,
    hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0]
    with n hpn hqn hc0 hc'0 meas hmeas i k hik
  have hx := hpn (M.crossingRebaseAt meas) hmeas i k hik
  dsimp only at hx ⊢
  set ao := (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
    M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * CD.ω k
  set ar := (2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
    C.src.ampl xiStar / (Real.sqrt 3 * betaTip)) * CD.ω k
  have hr_amp : ar = Real.exp (4 * π * M.rmin * xiStar) * ao := by
    dsimp [ao, ar]
    change (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.rebase.toSource.w - 1) *
      M.rebase.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * CD.ω k = _
    rw [M.rebase_toSource_w, MixtureData.rebase_ampl, show M.toSource.w = M.w from rfl]
    ring
  have hden := hbRaw_den_eq M.rmin (c n) (s i n) i.1 ao ar hc0 hc'0 hr_amp
  dsimp only at hden
  have hprod : (meas.ν {s i n}).toReal /
      (ao * (c n) ^ (-(1 / 6 : ℝ)) *
        Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n -
          (2 * Real.pi * i.1 / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
          (Real.pi / xiStar) *
            (s i n - xiBar * c n + cStar * i.1 * (c n) ^ ((1 : ℝ) / 3)))) =
      ((meas.ν {s i n}).toReal /
        (ar * (c n - 12 * M.rmin) ^ (-(1 / 6 : ℝ)) *
          Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * (c n - 12 * M.rmin) -
            (2 * Real.pi * i.1 / (3 * betaTip)) *
              (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) +
            (Real.pi / xiStar) *
              (s i n - xiBar * (c n - 12 * M.rmin) +
                cStar * i.1 * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3))))) *
        (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
    rw [hden]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  dsimp only [ao] at hprod
  rw [hprod]
  exact ratio_uniform_bound hε hx hqn

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_clusters_prescribed_raw_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_clusters_prescribed_raw_mixture

/-- **`dsl:hb-clusters` (b) for positive finite mixtures** (`dual_spectrum_limit.tex`, Theorem E'-HB
(b)): additional compact sets of allowed sites `E_n` whose original-chart Airy images `u_{c_n}(E_n)`
lie in a fixed compact subset `K_E ⊂ {u : Re G_N(u) > 0}` are inactive for large `n`. -/
theorem gt_hb_clusters_inactive_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    {K_E : Set ℝ} (hKE_comp : IsCompact K_E)
    (hKE_pos : ∀ u ∈ K_E, 0 < (normProfile D.G (u : ℂ)).re)
    {E : ℕ → Set ℝ} (hE_comp : ∀ᶠ n in atTop, IsCompact (E n))
    (hE_pos : ∀ᶠ n in atTop, E n ⊆ Ioi 0)
    (hE_img : ∀ᶠ n in atTop, ∀ t ∈ E n, uAiry (c n) t ∈ K_E) :
    ∀ᶠ n in atTop,
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n ∪ E n) =
        constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
        meas.ν ((hbPrescribedSet s n ∪ E n) ∪
          Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))ᶜ = 0 →
        meas.ν (E n) = 0 := by
  rcases K_E.eq_empty_or_nonempty with rfl | hKne
  · filter_upwards [hE_img] with n hn
    have hE0 : E n = ∅ := Set.eq_empty_iff_forall_notMem.2 fun t ht => hn t ht
    rw [hE0, Set.union_empty]
    exact ⟨rfl, fun meas _ => measure_empty⟩
  · obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
    set C := M.rebase.commonSource hi₀
    have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
      tendsto_atTop_add_const_right _ _ hc
    let f : ℝ → ℝ := fun u => (normProfile D.G (u : ℂ)).re
    have hf_cont : Continuous f := by
      have hG : Continuous (normProfile D.G) := by
        have heq : normProfile D.G = fun z : ℂ => (((profileMass D.G)⁻¹ : ℝ) : ℂ) * D.G z :=
          rfl
        rw [heq]
        exact continuous_const.mul D.G_diff.continuous
      exact Complex.continuous_re.comp (hG.comp Complex.continuous_ofReal)
    have hloc : ∀ x : ℝ, ∃ rx : ℝ, 0 < rx ∧ (x ∈ K_E → ∀ u ∈ closedBall x (2 * rx), 0 < f u) := by
      intro x
      by_cases hx : x ∈ K_E
      · obtain ⟨η, hη, hball⟩ :=
          Metric.eventually_nhds_iff.1 (hf_cont.continuousAt.tendsto.eventually
            (lt_mem_nhds (hKE_pos x hx)))
        refine ⟨η / 3, by linarith, fun _ u hu => hball ?_⟩
        rw [Metric.mem_closedBall] at hu
        linarith
      · exact ⟨1, one_pos, fun h => absurd h hx⟩
    choose r hr_pos hr_ball using hloc
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      hKE_comp.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball (x := x) (ε := r x))
        (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (hr_pos x)))
    have ht_ne : ht_fin.toFinset.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨x, hxt, _⟩ := Set.mem_iUnion₂.1 (ht_cov hx₀)
      exact ⟨x, ht_fin.mem_toFinset.2 hxt⟩
    set δ : ℝ := ht_fin.toFinset.inf' ht_ne r
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun x hx => hr_pos x
    set K_E' : Set ℝ := ⋃ x ∈ ht_fin.toFinset, closedBall x (2 * r x)
    have hKE'_comp : IsCompact K_E' :=
      ht_fin.toFinset.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall x (2 * r x)
    have hKE'_pos : ∀ u ∈ K_E', 0 < (normProfile D.G (u : ℂ)).re := by
      intro u hu
      obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 hu
      exact hr_ball x (ht_sub (ht_fin.mem_toFinset.1 hx)) u hux
    obtain ⟨B_K, hB_K⟩ := hKE_comp.isBounded.subset_closedBall (0 : ℝ)
    set B : ℝ := max B_K 0
    have hE_img' : ∀ᶠ n in atTop, ∀ t₀ ∈ E n, uAiry (c n - 12 * M.rmin) t₀ ∈ K_E' := by
      filter_upwards [hE_img, mix_uAiry_sub_eventually_lt M hc (le_max_right B_K 0) hδ]
        with n hEn hsub t₀ ht₀
      have huK : uAiry (c n) t₀ ∈ K_E := hEn t₀ ht₀
      have huB : |uAiry (c n) t₀| ≤ B := by
        have h1 := hB_K huK
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hd := hsub t₀ (Or.inl huB)
      obtain ⟨x, hxt, hux⟩ := Set.mem_iUnion₂.1 (ht_cov huK)
      have hx_fin : x ∈ ht_fin.toFinset := ht_fin.mem_toFinset.2 hxt
      have hδ_le : δ ≤ r x := ht_fin.toFinset.inf'_le r hx_fin
      refine Set.mem_iUnion₂.2 ⟨x, hx_fin, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq]
      rw [Metric.mem_ball, Real.dist_eq] at hux
      have htri := abs_sub_le (uAiry (c n - 12 * M.rmin) t₀) (uAiry (c n) t₀) x
      rw [abs_sub_comm (uAiry (c n - 12 * M.rmin) t₀) (uAiry (c n) t₀)] at htri
      linarith
    filter_upwards [gt_hb_clusters_inactive_src C D hc' (mix_hbSites_rebase M D hc hs)
      hKE'_comp hKE'_pos hE_comp hE_pos hE_img'] with n ⟨hth, hnull⟩
    have hB1 : constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n ∪ E n) =
        constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n ∪ E n) :=
      M.rebase_constrainedThresholdS (c n) _
    have hB2 : constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
        constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) :=
      M.rebase_constrainedThresholdS (c n) _
    rw [hB1, hB2] at hth
    refine ⟨hth, fun meas hmeas => ?_⟩
    apply hnull (M.crossingRebaseAt meas)
    rwa [hB2]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_clusters_inactive_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_clusters_inactive_mixture

end FormalResearch.ModularBootstrap.Mixtures
