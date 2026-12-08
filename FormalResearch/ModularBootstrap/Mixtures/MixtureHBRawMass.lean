module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBMass
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassShrink
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearExp

/-!
# Theorem PM (`pmix:main`), clause (5): `dsl:hb-mass` shrinking and fixed-window raw masses

Source: `CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`, Proposition E'-HB-M (`dsl:hb-mass`,
second half: `dsl:hb-shrinking-raw` and `dsl:hb-near-raw`), and `positive_mixtures.tex`, Theorem PM
(`pmix:main`) clause (5) and Theorem PM.12 (`pmix:rigidity`) (c).

Transports the shrinking-window (`Mixtures/HBRawMassShrink`) and fixed-window exponential
near-optimality (`Mixtures/HBRawMassNearExp`) raw-mass limits from `M.rebase.commonSource` to any
positive finite mixture `M : MixtureData` in the **original parameter `c = n`** and original Airy
chart `u_n = uAiry c`:

1. `gt_hb_shrinking_raw_terminal_mixture`, `gt_hb_shrinking_raw_double_mixture`,
   `gt_hb_shrinking_raw_nonS_mixture`: `dsl:hb-shrinking-raw` on `[t*_{k,n} - h_n, t*_{k,n} + h_n]`
   with `h_n = o(1)` (`η_n / h_n → 0` at `k = m_0`; `c_n^{1/3} η_n / h_n² → 0` at `k > m_0`).
2. `gt_hb_near_raw_terminal_exp_mixture`, `gt_hb_near_raw_double_exp_mixture`,
   `gt_hb_near_raw_double_exp_nonS_mixture`: `dsl:hb-near-raw` on the full fixed original-chart
   window `shrinkW (c n) (CD.z k) r = {t > 0 : |u_{c_n}(t) - z_k| < r}` under
   `0 ≤ η_n ≤ exp(-γ c_n^{1/3})`, `γ > 2π r / (3β)`. (The general supremum criteria
   `η_n e^{q_{k,n} D_{k,n}} / D_{k,n} → 0` and `c_n^{1/3} η_n e^{q_{k,n} D_{k,n}} / D_{k,n}² → 0`
   are proved in `Mixtures/MixtureHBRawMassGeneral`.)

Note: throughout these double-node theorems, multiplicity `2` at `tStar` is the analytic order of
the holomorphic profile `psiTildeSrc M.rebase.toSource (c_n - 12 r_min) gs` in the rebased Langer
chart `chartUT (c_n - 12 r_min)`, not of `gs` directly on `ℝ`.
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

/-! ### 1. Window squeeze helpers for original-chart vs rebased-chart `shrinkW` -/

private lemma mix_mass_squeeze {ν : ℕ → Measure ℝ} {X lo hi : ℕ → Set ℝ} {Dn D'n qn : ℕ → ℝ}
    {ω : ℝ} (hX : ∀ᶠ n in atTop, lo n ⊆ X n ∧ X n ⊆ hi n)
    (hfin : ∀ᶠ n in atTop, ν n (hi n) < ⊤)
    (hD' : ∀ᶠ n in atTop, 0 ≤ D'n n)
    (hDq : ∀ᶠ n in atTop, Dn n = D'n n * qn n)
    (hq : Tendsto qn atTop (𝓝 1)) (hqpos : ∀ᶠ n in atTop, 0 < qn n)
    (hlo : Tendsto (fun n => (ν n (lo n)).toReal / D'n n) atTop (𝓝 ω))
    (hhi : Tendsto (fun n => (ν n (hi n)).toReal / D'n n) atTop (𝓝 ω)) :
    Tendsto (fun n => (ν n (X n)).toReal / Dn n) atTop (𝓝 ω) := by
  have hA : Tendsto (fun n => (ν n (lo n)).toReal / D'n n / qn n) atTop (𝓝 ω) := by
    have h := hlo.div hq one_ne_zero; rwa [div_one] at h
  have hB : Tendsto (fun n => (ν n (hi n)).toReal / D'n n / qn n) atTop (𝓝 ω) := by
    have h := hhi.div hq one_ne_zero; rwa [div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB ?_ ?_
  · filter_upwards [hX, hfin, hD', hDq, hqpos] with n hXn hfn hD0 hDn hqn
    have hsub1 : ν n (lo n) ≤ ν n (X n) := measure_mono hXn.1
    have hsub2 : ν n (X n) ≤ ν n (hi n) := measure_mono hXn.2
    have hXfin : ν n (X n) ≠ ⊤ := (lt_of_le_of_lt hsub2 hfn).ne
    have h1 : (ν n (lo n)).toReal ≤ (ν n (X n)).toReal := ENNReal.toReal_mono hXfin hsub1
    rw [hDn, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hD0) hqn.le
  · filter_upwards [hX, hfin, hD', hDq, hqpos] with n hXn hfn hD0 hDn hqn
    have hsub2 : ν n (X n) ≤ ν n (hi n) := measure_mono hXn.2
    have h2 : (ν n (X n)).toReal ≤ (ν n (hi n)).toReal := ENNReal.toReal_mono hfn.ne hsub2
    rw [hDn, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 hD0) hqn.le

private lemma mix_shrinkW_subset_Icc {c z r : ℝ} (hc : 0 < c)
    (hz : |z - r| ≤ betaTip * c ^ ((2 : ℝ) / 3)) :
    shrinkW c z r ⊆ Icc 0 (c * (xiStar + 1) ^ 2 / 3) := by
  rintro t ⟨htpos, hu⟩
  refine ⟨htpos.le, ?_⟩
  simp only [mem_Ioo] at hu
  by_contra hcon
  have hlt : c * (xiStar + 1) ^ 2 / 3 < t := not_le.mp hcon
  have hξ : 0 < xiStar := xiStar_pos
  have hsq : (xiStar + 1) ^ 2 < 3 * t / c := by rw [lt_div_iff₀ hc]; linarith
  have hsqrt : xiStar + 1 < Real.sqrt (3 * t / c) := by
    rw [Real.lt_sqrt (by positivity)]; exact hsq
  have hβc : 0 < betaTip * c ^ ((2 : ℝ) / 3) := mul_pos betaTip_pos (Real.rpow_pos_of_pos hc _)
  have hu' : uAiry c t = -betaTip * (Real.sqrt (3 * t / c) - xiStar) * c ^ ((2 : ℝ) / 3) := rfl
  have hneg := neg_abs_le (z - r)
  have hab := abs_le.mp hz
  have h5 : betaTip * c ^ ((2 : ℝ) / 3) <
      betaTip * (Real.sqrt (3 * t / c) - xiStar) * c ^ ((2 : ℝ) / 3) := by
    have : 1 < Real.sqrt (3 * t / c) - xiStar := by linarith
    nlinarith
  rw [hu'] at hu
  nlinarith [hu.1, hab.1, hneg]

lemma mix_shrinkW_sandwich_ev (M : MixtureData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {z r₁ r r₂ : ℝ} (h01 : 0 < r₁) (h1 : r₁ < r) (h2 : r < r₂) :
    ∀ᶠ n in atTop,
      shrinkW (c n - 12 * M.rmin) z r₁ ⊆ shrinkW (c n) z r ∧
      shrinkW (c n) z r ⊆ shrinkW (c n - 12 * M.rmin) z r₂ := by
  have hr₂ : 0 < r₂ := lt_trans (lt_trans h01 h1) h2
  have hδ : 0 < min (r - r₁) (r₂ - r) := lt_min (by linarith) (by linarith)
  filter_upwards [mix_uAiry_sub_eventually_lt M hc (by positivity : 0 ≤ |z| + r₂) hδ]
    with n hsub
  have hm1 : min (r - r₁) (r₂ - r) ≤ r - r₁ := min_le_left _ _
  have hm2 : min (r - r₁) (r₂ - r) ≤ r₂ - r := min_le_right _ _
  constructor
  · rintro t ⟨htpos, hu⟩
    have huB : |uAiry (c n - 12 * M.rmin) t| ≤ |z| + r₂ := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, neg_abs_le z, le_abs_self z]
    have hd := abs_lt.mp (hsub t (Or.inr huB))
    exact ⟨htpos, by linarith [hu.1], by linarith [hu.2]⟩
  · rintro t ⟨htpos, hu⟩
    have huB : |uAiry (c n) t| ≤ |z| + r₂ := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, neg_abs_le z, le_abs_self z]
    have hd := abs_lt.mp (hsub t (Or.inl huB))
    exact ⟨htpos, by linarith [hu.1], by linarith [hu.2]⟩

/-! ### 2. Shrinking physical windows (`dsl:hb-shrinking-raw`) for positive mixtures -/

/-- **`dsl:hb-shrinking-raw`, terminal node `k = m_0` for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), in the original parameter `c = n`. -/
theorem gt_hb_shrinking_raw_terminal_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hηh : Tendsto (fun n => η n / h n) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (Icc (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - h n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) + h n))).toReal /
      (2 * Real.pi * M.toSource.cardyV (c n / 12)
          (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hB : ∀ n, constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) := fun n =>
    M.rebase_constrainedThresholdS (c n) _
  have hν' : ∀ᶠ n in atTop,
      ∃ meas : SourceCrossingMeasure C.src ((c n - 12 * M.rmin) / 12), ν n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 :=
    hν.mono fun n ⟨meas, hm, hcov⟩ => ⟨M.crossingRebaseAt meas, hm, by rwa [hB n]⟩
  have hsrc := gt_hb_shrinking_raw_terminal_src C D hc' (mix_hbSites_rebase M D hc hs)
    K hK ha_lo ha_hi hb CD hCD hη_nn (mix_eta_littleO_rebase M hc hη_o)
    hh_pos hh_o hηh k hk hr_pos hr_a hr_b hr_sep ν hν'
  have hq : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)
  have hdiv : Tendsto (fun n =>
      (ν n (Icc (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - h n)
          (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) + h n))).toReal /
        (2 * Real.pi * C.src.cardyV ((c n - 12 * M.rmin) / 12)
            (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) *
          jAiry (c n - 12 * M.rmin)
            (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n))) /
        (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))) atTop (𝓝 (CD.ω k)) := by
    have h := hsrc.div hq one_ne_zero; rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
  rw [hB n]
  have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12)
      (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) =
      M.toSource.cardyV (c n / 12)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) := by
    change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
    rw [M.rebase_charge, M.rebase_cardyV]
  rw [hV, jAiry_eq_mul_ratio hc'0 hc0, div_div]
  ring_nf

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_terminal_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_terminal_mixture

/-- **`dsl:hb-shrinking-raw`, double node `z_k ∉ D.S` for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), in the original parameter `c = n`. -/
theorem gt_hb_shrinking_raw_double_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
      (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hB : ∀ n, constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) := fun n =>
    M.rebase_constrainedThresholdS (c n) _
  have hν' : ∀ᶠ n in atTop,
      ∃ meas : SourceCrossingMeasure C.src ((c n - 12 * M.rmin) / 12), ν n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 :=
    hν.mono fun n ⟨meas, hm, hcov⟩ => ⟨M.crossingRebaseAt meas, hm, by rwa [hB n]⟩
  have hrate' : Tendsto (fun n => (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2)
      atTop (𝓝 0) := by
    have h1 := (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 3)).mul hrate
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
    have hp : (c n) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
    rw [Real.div_rpow hc'0.le hc0.le]
    field_simp [hp]
  have htStar_zero' : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2 := by
    filter_upwards [htStar_zero] with n hn gs hgs
    change IsSourceWeakExtremalOn M.rebase.toSource (c n - 12 * M.rmin) _
      (constrainedThresholdS M.rebase.toSource (c n - 12 * M.rmin) _) gs at hgs
    rw [M.rebase_constrainedThresholdS, rebase_isSourceWeakExtremalOn_iff] at hgs
    exact hn gs hgs
  have hsrc := gt_hb_shrinking_raw_double_src C D hc' (mix_hbSites_rebase M D hc hs)
    K hK ha_lo ha_hi hb CD hCD hη_nn (mix_eta_littleO_rebase M hc hη_o)
    hh_pos hh_o hrate' k hkS
    ((mix_uAiry_rebase_tendsto_iff M hc (CD.z k)).2 htStar_tend) htStar_zero'
    hr_pos hr_a hr_b hr_sep ν hν'
  have hq : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)
  have hdiv : Tendsto (fun n =>
      (ν n (Icc (tStar n - h n) (tStar n + h n))).toReal /
        (2 * Real.pi * C.src.cardyV ((c n - 12 * M.rmin) / 12) (tStar n) *
          jAiry (c n - 12 * M.rmin) (tStar n)) /
        (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))) atTop (𝓝 (CD.ω k)) := by
    have h := hsrc.div hq one_ne_zero; rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
  have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) (tStar n) =
      M.toSource.cardyV (c n / 12) (tStar n) := by
    change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
    rw [M.rebase_charge, M.rebase_cardyV]
  rw [hV, jAiry_eq_mul_ratio hc'0 hc0, div_div]
  ring_nf

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_double_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_double_mixture

/-- **`dsl:hb-shrinking-raw` at a double node `z_k ∉ D.S` for positive finite mixtures, with
cluster positions `tStar : Fin CD.K → ℕ → ℝ` tied directly to `IsMixHBClusterPoints` of
`gt_hb_clusters_mixture` (including eventual existence of a weak extremal `gs`, whose Langer-chart
profile `psiTildeSrc` has analytic order `2` at `chartUT (c_n - 12 r_min) (tStar k n)`)**. -/
theorem gt_hb_shrinking_raw_nonS_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η h : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_o : Tendsto h atTop (𝓝 0))
    (hrate : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n / (h n) ^ 2) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    ∃ tStar : Fin CD.K → ℕ → ℝ,
      IsMixHBClusterPoints M D c s CD tStar ∧
      Tendsto (fun n => (ν n (Icc (tStar k n - h n) (tStar k n + h n))).toReal /
        (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) * jAiry (c n) (tStar k n)))
        atTop (𝓝 (CD.ω k)) := by
  obtain ⟨tS, hcl⟩ := gt_hb_clusters_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
  have hzero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
      gs (tS k n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tS k n) : ℂ) = 2 := by
    filter_upwards [hcl.2.2.1] with n hn gs hgs
    have h1 := hn.2 gs hgs k
    rwa [ite_eq_right hkS] at h1
  exact ⟨tS, hcl,
    gt_hb_shrinking_raw_double_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
      hη_nn hη_o hh_pos hh_o hrate k hkS (hcl.1 k).1 hzero hr_pos hr_a hr_b hr_sep ν hν⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_shrinking_raw_nonS_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_shrinking_raw_nonS_mixture

/-! ### 3. Fixed-window exponential near-optimality (`dsl:hb-near-raw`) for positive mixtures -/

/-- **`dsl:hb-near-raw`, `exp(-γ c^{1/3})` terminal-node raw mass for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), on the fixed original-chart window
`shrinkW (c n) (CD.z k) r = {t > 0 : |u_{c_n}(t) - z_{m_0}| < r}`. -/
theorem gt_hb_near_raw_terminal_exp_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * M.toSource.cardyV (c n / 12)
          (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hB : ∀ n, constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) := fun n =>
    M.rebase_constrainedThresholdS (c n) _
  have hν' : ∀ᶠ n in atTop,
      ∃ meas : SourceCrossingMeasure C.src ((c n - 12 * M.rmin) / 12), ν n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 :=
    hν.mono fun n ⟨meas, hm, hcov⟩ => ⟨M.crossingRebaseAt meas, hm, by rwa [hB n]⟩
  set r₁ : ℝ := r / 2
  obtain ⟨r_iso, hriso, hriso_a, hriso_b, hriso_sep⟩ :=
    exists_larger_isolating_radius CD hr_a hr_b hr_sep
  have hβ : 0 < betaTip := betaTip_pos
  have hπ : 0 < Real.pi := Real.pi_pos
  have hr_γ : r < 3 * betaTip * γ / (2 * Real.pi) := by
    have h1 : 2 * Real.pi * r < γ * (3 * betaTip) := (div_lt_iff₀ (by positivity)).1 hγ
    rw [lt_div_iff₀ (by positivity)]; linarith
  set r₂ : ℝ := min r_iso ((r + 3 * betaTip * γ / (2 * Real.pi)) / 2)
  have hrr₂ : r < r₂ := lt_min hriso (by linarith)
  have hr₂_le : r₂ ≤ r_iso := min_le_left _ _
  have hr₂_γ : 2 * Real.pi * r₂ / (3 * betaTip) < γ := by
    have h1 : r₂ ≤ (r + 3 * betaTip * γ / (2 * Real.pi)) / 2 := min_le_right _ _
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 2 * Real.pi * r₂ ≤ 2 * Real.pi * ((r + 3 * betaTip * γ / (2 * Real.pi)) / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * Real.pi * ((r + 3 * betaTip * γ / (2 * Real.pi)) / 2) =
        Real.pi * r + 3 * betaTip * γ / 2 := by field_simp
    have h4 : 2 * Real.pi * r < 3 * betaTip * γ := by
      have := (div_lt_iff₀ (by positivity)).1 hγ; linarith
    linarith
  have hr₁_γ : 2 * Real.pi * r₁ / (3 * betaTip) < γ := by
    refine lt_trans ?_ hγ
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (half_lt_self hr_pos) (by positivity))
      (by positivity)
  have hγ_pos : 0 < γ := lt_trans (by positivity) hγ
  have hη_same : ∀ᶠ n in atTop,
      0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) := by
    filter_upwards [hη, hc'.eventually_gt_atTop 0] with n ⟨hnn, hle⟩ hc'0
    refine ⟨hnn, hle.trans (Real.exp_le_exp.2 ?_)⟩
    have hc'_le : (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) ≤ (c n) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hc'0.le (by linarith [M.rmin_nonneg]) (by norm_num)
    nlinarith
  have hs' := mix_hbSites_rebase M D hc hs
  have hlo := gt_hb_near_raw_terminal_exp_src C D hc' hs' K hK ha_lo ha_hi hb CD hCD k hk
    (half_pos hr_pos) (by linarith) (by linarith)
    (fun j hj => lt_trans (half_lt_self hr_pos) (hr_sep j hj)) hr₁_γ hη_same ν hν'
  have hhi := gt_hb_near_raw_terminal_exp_src C D hc' hs' K hK ha_lo ha_hi hb CD hCD k hk
    (lt_trans hr_pos hrr₂) (by linarith) (by linarith)
    (fun j hj => lt_of_le_of_lt hr₂_le (hriso_sep j hj)) hr₂_γ hη_same ν hν'
  have hc'pow : Tendsto (fun n => betaTip * (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp hc').const_mul_atTop hβ
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n - 12 * M.rmin) (CD.z k) r₂) < ⊤ := by
    filter_upwards [hν', hc'.eventually_gt_atTop 0,
      hc'pow.eventually_ge_atTop |CD.z k - r₂|] with n ⟨meas, hνn, _⟩ hc'0 hbd
    rw [hνn]
    exact lt_of_le_of_lt (measure_mono (mix_shrinkW_subset_Icc hc'0 hbd))
      (measure_Icc_lt_top_src meas _)
  have hBtend := hbSitesSrc_B_tend D hc' hs' C
  have hBpos : ∀ᶠ n in atTop,
      0 < constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) :=
    eventually_pos_of_uAiry_tendsto hc' hBtend
  have hD' : ∀ᶠ n in atTop, 0 ≤ 2 * Real.pi * C.src.cardyV ((c n - 12 * M.rmin) / 12)
      (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) *
      jAiry (c n - 12 * M.rmin)
        (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) := by
    filter_upwards [hc'.eventually_gt_atTop 0, hc'.eventually_ge_atTop (12 * C.a₀), hBpos]
      with n hc'0 ha₀ hBn
    have hVp := (C.at_ (by linarith : C.a₀ ≤ (c n - 12 * M.rmin) / 12)).pos_V hBn
    have hJp := jAiry_pos hc'0 hBn
    positivity
  have hq : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)
  have hqpos : ∀ᶠ n in atTop, 0 < ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
    exact Real.rpow_pos_of_pos (div_pos hc'0 hc0) _
  have hDq : ∀ᶠ n in atTop,
      2 * Real.pi * M.toSource.cardyV (c n / 12)
          (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) =
      (2 * Real.pi * C.src.cardyV ((c n - 12 * M.rmin) / 12)
          (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) *
        jAiry (c n - 12 * M.rmin)
          (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n))) *
        ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
    rw [hB n]
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) =
        M.toSource.cardyV (c n / 12)
          (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
      rw [M.rebase_charge, M.rebase_cardyV]
    rw [hV, jAiry_eq_mul_ratio hc'0 hc0]
    ring
  exact mix_mass_squeeze (mix_shrinkW_sandwich_ev M hc (half_pos hr_pos) (half_lt_self hr_pos) hrr₂)
    hfin hD' hDq hq hqpos hlo hhi

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_exp_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_exp_mixture

/-- **`dsl:hb-near-raw`, `exp(-γ c^{1/3})` double-node raw mass for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), on the fixed original-chart window
`shrinkW (c n) (CD.z k) r = {t > 0 : |u_{c_n}(t) - z_k| < r}` (`z_k ∉ D.S`). -/
theorem gt_hb_near_raw_double_exp_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hB : ∀ n, constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) := fun n =>
    M.rebase_constrainedThresholdS (c n) _
  have hν' : ∀ᶠ n in atTop,
      ∃ meas : SourceCrossingMeasure C.src ((c n - 12 * M.rmin) / 12), ν n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 :=
    hν.mono fun n ⟨meas, hm, hcov⟩ => ⟨M.crossingRebaseAt meas, hm, by rwa [hB n]⟩
  have htStar_tend' := (mix_uAiry_rebase_tendsto_iff M hc (CD.z k)).2 htStar_tend
  have htStar_zero' : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2 := by
    filter_upwards [htStar_zero] with n hn gs hgs
    change IsSourceWeakExtremalOn M.rebase.toSource (c n - 12 * M.rmin) _
      (constrainedThresholdS M.rebase.toSource (c n - 12 * M.rmin) _) gs at hgs
    rw [M.rebase_constrainedThresholdS, rebase_isSourceWeakExtremalOn_iff] at hgs
    exact hn gs hgs
  set r₁ : ℝ := r / 2
  obtain ⟨r_iso, hriso, hriso_a, hriso_b, hriso_sep_ne⟩ :=
    exists_larger_isolating_radius CD hr_a hr_b
      (fun j hj => hr_sep j (fun hjk => hj (congrArg CD.z hjk)))
  have hriso_sep : ∀ j : Fin CD.K, j ≠ k → r_iso < |CD.z j - CD.z k| :=
    fun j hj => hriso_sep_ne j (fun hz => hj (CD.hz_anti.injective hz))
  have hβ : 0 < betaTip := betaTip_pos
  have hπ : 0 < Real.pi := Real.pi_pos
  have hr_γ : r < 3 * betaTip * γ / (2 * Real.pi) := by
    have h1 : 2 * Real.pi * r < γ * (3 * betaTip) := (div_lt_iff₀ (by positivity)).1 hγ
    rw [lt_div_iff₀ (by positivity)]; linarith
  set r₂ : ℝ := min r_iso ((r + 3 * betaTip * γ / (2 * Real.pi)) / 2)
  have hrr₂ : r < r₂ := lt_min hriso (by linarith)
  have hr₂_le : r₂ ≤ r_iso := min_le_left _ _
  have hr₂_γ : 2 * Real.pi * r₂ / (3 * betaTip) < γ := by
    have h1 : r₂ ≤ (r + 3 * betaTip * γ / (2 * Real.pi)) / 2 := min_le_right _ _
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 2 * Real.pi * r₂ ≤ 2 * Real.pi * ((r + 3 * betaTip * γ / (2 * Real.pi)) / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * Real.pi * ((r + 3 * betaTip * γ / (2 * Real.pi)) / 2) =
        Real.pi * r + 3 * betaTip * γ / 2 := by field_simp
    have h4 : 2 * Real.pi * r < 3 * betaTip * γ := by
      have := (div_lt_iff₀ (by positivity)).1 hγ; linarith
    linarith
  have hr₁_γ : 2 * Real.pi * r₁ / (3 * betaTip) < γ := by
    refine lt_trans ?_ hγ
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (half_lt_self hr_pos) (by positivity))
      (by positivity)
  have hγ_pos : 0 < γ := lt_trans (by positivity) hγ
  have hη_same : ∀ᶠ n in atTop,
      0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) := by
    filter_upwards [hη, hc'.eventually_gt_atTop 0] with n ⟨hnn, hle⟩ hc'0
    refine ⟨hnn, hle.trans (Real.exp_le_exp.2 ?_)⟩
    have hc'_le : (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) ≤ (c n) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hc'0.le (by linarith [M.rmin_nonneg]) (by norm_num)
    nlinarith
  have hs' := mix_hbSites_rebase M D hc hs
  have hlo := gt_hb_near_raw_double_exp_src C D hc' hs' K hK ha_lo ha_hi hb CD hCD k hkS
    htStar_tend' htStar_zero' (half_pos hr_pos) (by linarith) (by linarith)
    (fun j hj => lt_trans (half_lt_self hr_pos) (hr_sep j hj)) hr₁_γ hη_same ν hν'
  have hhi := gt_hb_near_raw_double_exp_src C D hc' hs' K hK ha_lo ha_hi hb CD hCD k hkS
    htStar_tend' htStar_zero' (lt_trans hr_pos hrr₂) (by linarith) (by linarith)
    (fun j hj => lt_of_le_of_lt hr₂_le (hriso_sep j hj)) hr₂_γ hη_same ν hν'
  have hc'pow : Tendsto (fun n => betaTip * (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp hc').const_mul_atTop hβ
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n - 12 * M.rmin) (CD.z k) r₂) < ⊤ := by
    filter_upwards [hν', hc'.eventually_gt_atTop 0,
      hc'pow.eventually_ge_atTop |CD.z k - r₂|] with n ⟨meas, hνn, _⟩ hc'0 hbd
    rw [hνn]
    exact lt_of_le_of_lt (measure_mono (mix_shrinkW_subset_Icc hc'0 hbd))
      (measure_Icc_lt_top_src meas _)
  have hTpos : ∀ᶠ n in atTop, 0 < tStar n := eventually_pos_of_uAiry_tendsto hc' htStar_tend'
  have hD' : ∀ᶠ n in atTop, 0 ≤ 2 * Real.pi * C.src.cardyV ((c n - 12 * M.rmin) / 12) (tStar n) *
      jAiry (c n - 12 * M.rmin) (tStar n) := by
    filter_upwards [hc'.eventually_gt_atTop 0, hc'.eventually_ge_atTop (12 * C.a₀), hTpos]
      with n hc'0 ha₀ hTn
    have hVp := (C.at_ (by linarith : C.a₀ ≤ (c n - 12 * M.rmin) / 12)).pos_V hTn
    have hJp := jAiry_pos hc'0 hTn
    positivity
  have hq : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)
  have hqpos : ∀ᶠ n in atTop, 0 < ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
    exact Real.rpow_pos_of_pos (div_pos hc'0 hc0) _
  have hDq : ∀ᶠ n in atTop,
      2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n) =
      (2 * Real.pi * C.src.cardyV ((c n - 12 * M.rmin) / 12) (tStar n) *
        jAiry (c n - 12 * M.rmin) (tStar n)) *
        ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n hc0 hc'0
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) (tStar n) =
        M.toSource.cardyV (c n / 12) (tStar n) := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
      rw [M.rebase_charge, M.rebase_cardyV]
    rw [hV, jAiry_eq_mul_ratio hc'0 hc0]
    ring
  exact mix_mass_squeeze (mix_shrinkW_sandwich_ev M hc (half_pos hr_pos) (half_lt_self hr_pos) hrr₂)
    hfin hD' hDq hq hqpos hlo hhi

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_exp_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_exp_mixture

/-- **`dsl:hb-near-raw`, `exp(-γ c^{1/3})` double-node raw mass for positive finite mixtures, with
cluster positions `tStar : Fin CD.K → ℕ → ℝ` tied directly to `IsMixHBClusterPoints` of
`gt_hb_clusters_mixture` (including eventual existence of a weak extremal `gs`, whose Langer-chart
profile `psiTildeSrc` has analytic order `2` at `chartUT (c_n - 12 r_min) (tStar k n)`)**. -/
theorem gt_hb_near_raw_double_exp_nonS_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} {γ : ℝ}
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (hγ : 2 * Real.pi * r / (3 * betaTip) < γ)
    (hη : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ Real.exp (-γ * (c n) ^ ((1 : ℝ) / 3)))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) :
    ∃ tStar : Fin CD.K → ℕ → ℝ,
      IsMixHBClusterPoints M D c s CD tStar ∧
      Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
        (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) * jAiry (c n) (tStar k n)))
        atTop (𝓝 (CD.ω k)) := by
  obtain ⟨tS, hcl⟩ := gt_hb_clusters_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
  have hzero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
      gs (tS k n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tS k n) : ℂ) = 2 := by
    filter_upwards [hcl.2.2.1] with n hn gs hgs
    have h1 := hn.2 gs hgs k
    rwa [ite_eq_right hkS] at h1
  exact ⟨tS, hcl,
    gt_hb_near_raw_double_exp_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
      k hkS (hcl.1 k).1 hzero hr_pos hr_a hr_b hr_sep hγ hη ν hν⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_exp_nonS_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_exp_nonS_mixture

end FormalResearch.ModularBootstrap.Mixtures
