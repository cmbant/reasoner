module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBRawMass
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNear
public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearTerminal
public import FormalResearch.ModularBootstrap.Mixtures.SourceCardyWindow

/-!
# Theorem PM (`pmix:main`), clause (5): general `dsl:hb-near-raw` criterion for positive mixtures

Source: `CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`, Proposition E'-HB-M (`dsl:hb-mass`,
lines 459–463), and `positive_mixtures.tex`, Theorem PM (`pmix:main`) (5) and `pmix:rigidity` (c).
Proves the fixed-window raw-mass limits `dsl:hb-near-raw` for any positive finite mixture
`M : MixtureData` in the **original parameter `c = n`** and original Airy chart `u_n = uAiry c`
under the paper's **general supremum criteria** (`D_{k,n} = nearD (c n) (CD.z k) r t*_{k,n}`,
`q_{k,n} = nearQ (c n) (CD.z k) r`):
1. `gt_hb_near_raw_terminal_mixture`: terminal node `k = m_0`, under `η_n e^{q D} / D → 0`.
2. `gt_hb_near_raw_double_mixture`: double node `z_k ∉ D.S`, under `c_n^{1/3} η_n e^{q D} / D² → 0`.
3. `gt_hb_near_raw_double_nonS_mixture`: double node `z_k ∉ D.S` tied to `IsMixHBClusterPoints`.

Note: as in `MixtureHBClusters` and `MixtureHBRawMass`, the double-zero multiplicity `2` at `tStar`
is the analytic order of `psiTildeSrc M.rebase.toSource (c_n - 12 r_min) gs` in the rebased Langer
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

/-! ### 1. Original-parameter Cardy--Jacobian window ratios for `MixtureData` -/

lemma MixtureData.toSource_ampl_pos (M : MixtureData) {x : ℝ} (hx : 0 < x) :
    0 < M.toSource.ampl x := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hC : 0 < (M.rebase.commonSource hi₀).src.ampl x := (M.rebase.commonSource hi₀).ampl_pos hx
  change 0 < M.rebase.toSource.ampl x at hC
  rw [MixtureData.rebase_ampl] at hC
  exact pos_of_mul_pos_right hC (Real.exp_pos _).le

lemma MixtureData.cardyV_pos_of_chargeBound (M : MixtureData) {c t : ℝ}
    (hc : M.chargeBound ≤ c) (ht : 0 < t) :
    0 < M.toSource.cardyV (c / 12) t := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have h12 : 12 * C.a₀ ≤ c - 12 * M.rmin := by
    have := M.rebase_charge_ge hi₀ hc; linarith
  have hpos : 0 < C.src.cardyV ((c - 12 * M.rmin) / 12) t := C.cardyV_pos_of h12 ht
  change 0 < M.rebase.toSource.cardyV ((c - 12 * M.rmin) / 12) t at hpos
  rwa [M.rebase_charge, M.rebase_cardyV] at hpos

lemma MixtureData.spectralWeightSrc_pos_of_chargeBound (M : MixtureData) {c t : ℝ}
    (hc : M.chargeBound ≤ c) (ht : 0 < t) :
    0 < spectralWeightSrc M.toSource c t := by
  have hc0 : 0 < c := by
    have := M.rebase_charge_pos hc; have := M.rmin_nonneg; linarith
  unfold spectralWeightSrc
  have hV := M.cardyV_pos_of_chargeBound hc ht
  have hJ := jAiry_pos hc0 ht
  positivity

/-- Uniform Cardy--Jacobian window ratio for a positive finite mixture `M : MixtureData` in the
original parameter `c = n` (`cardyV_window_ratio_of_amp` applied directly to `M.toSource`). -/
theorem mix_cardyV_mul_jAiry_window_ratio (M : MixtureData) {B_u : ℝ} :
    ∀ ε > 0, ∃ c₀ : ℝ, max 1 M.chargeBound ≤ c₀ ∧
      ∀ {c t t₀ : ℝ}, c₀ ≤ c → 0 < t → 0 < t₀ → |uAiry c t| ≤ B_u → |uAiry c t₀| ≤ B_u →
        let x := Real.sqrt (3 * t / c)
        let x₀ := Real.sqrt (3 * t₀ / c)
        let q := Real.pi / min x x₀
        xiStar / 2 ≤ x ∧ xiStar / 2 ≤ x₀ ∧
        |(M.toSource.cardyV (c / 12) t * jAiry c t) /
            (M.toSource.cardyV (c / 12) t₀ * jAiry c t₀) *
            Real.exp (-(c * (2 * Real.pi / 3) * (x - x₀))) - 1| ≤ ε ∧
        |c * (2 * Real.pi / 3) * (x - x₀)| ≤ q * |t - t₀| ∧
        |q - Real.pi / xiStar| ≤ ε := by
  obtain ⟨K, c₁, -, -, hK⟩ := M.toSource.real_asymp (le_refl M.toSource.S) (half_pos xiStar_pos)
  set c_base : ℝ := max (max 1 M.chargeBound) c₁
  have hc0 : (1 : ℝ) ≤ c_base := (le_max_left _ _).trans (le_max_left _ _)
  have hV_ex : ∃ C_V : ℝ, ∀ {c' x : ℝ}, c_base ≤ c' → xiStar / 2 ≤ x →
      |M.toSource.cardyV (c' / 12) (c' * x ^ 2 / 3) /
        ((2 * x) ^ (M.toSource.w - 1) * besselAs (c' * (2 * Real.pi * x / 3))) -
          M.toSource.ampl x| ≤ C_V / c' :=
    ⟨K, fun {c' x} hc' hx => hK ((le_max_right _ _).trans hc') hx⟩
  have hVpos : ∀ {c t : ℝ}, c_base ≤ c → 0 < t → 0 < M.toSource.cardyV (c / 12) t :=
    fun {c t} hc ht => M.cardyV_pos_of_chargeBound
      (((le_max_right _ _).trans (le_max_left _ _)).trans hc) ht
  intro ε hε
  obtain ⟨c₀, hc₀, h⟩ := cardyV_window_ratio_of_amp (V := fun a t => M.toSource.cardyV a t)
    (A := M.toSource.ampl) (w := M.toSource.w) (M := B_u) hc0
    M.toSource.continuous_ampl.continuousAt (M.toSource_ampl_pos xiStar_pos) hV_ex hVpos ε hε
  exact ⟨c₀, (le_max_left _ _).trans hc₀, h⟩

private lemma mix_sw_diff_le_of_exp_bound (M : MixtureData) {B_u : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max 1 M.chargeBound ≤ c₀ ∧
      ∀ {c t T q Φ : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ B_u → |uAiry c T| ≤ B_u →
        Real.pi / Real.sqrt (3 * t / c) ≤ q → Real.pi / Real.sqrt (3 * T / c) ≤ q →
        Real.exp (q * |t - T|) - 1 ≤ Φ →
        |spectralWeightSrc M.toSource c T - spectralWeightSrc M.toSource c t| ≤
          (ε + (ε + 1) * Φ) * spectralWeightSrc M.toSource c t := by
  obtain ⟨c₀, hc₀, H⟩ :=
    mix_cardyV_mul_jAiry_window_ratio M (B_u := B_u) (min ε 1) (lt_min hε one_pos)
  refine ⟨c₀, hc₀, fun {c t T q Φ} hc ht hT hu hu0 hqt hqT hexpΦ => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (hc₀.trans hc))
  have hcb : M.chargeBound ≤ c := (le_max_right _ _).trans (hc₀.trans hc)
  obtain ⟨_, _, hratio, hE, _⟩ := H hc ht hT hu hu0
  have hqmin : Real.pi / min (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) ≤ q := by
    rcases le_total (Real.sqrt (3 * t / c)) (Real.sqrt (3 * T / c)) with h | h
    · rw [min_eq_left h]; exact hqt
    · rw [min_eq_right h]; exact hqT
  set E := c * (2 * Real.pi / 3) * (Real.sqrt (3 * t / c) - Real.sqrt (3 * T / c))
  set P := (M.toSource.cardyV (c / 12) t * jAiry c t) /
    (M.toSource.cardyV (c / 12) T * jAiry c T)
  have hexpq : Real.exp |E| - 1 ≤ Φ := by
    have h1 := Real.exp_le_exp.mpr (hE.trans (mul_le_mul_of_nonneg_right hqmin (abs_nonneg _)))
    linarith
  have hX : spectralWeightSrc M.toSource c T / spectralWeightSrc M.toSource c t = P := by
    have := M.cardyV_pos_of_chargeBound hcb ht; have := M.cardyV_pos_of_chargeBound hcb hT
    have := jAiry_pos hc0 ht; have := jAiry_pos hc0 hT
    unfold spectralWeightSrc; dsimp [P]; field_simp
  have hswt : 0 < spectralWeightSrc M.toSource c t := M.spectralWeightSrc_pos_of_chargeBound hcb ht
  have hsplit : P - 1 = (P * Real.exp (-E) - 1) * Real.exp E + (Real.exp E - 1) := by
    have h1 : P * Real.exp (-E) * Real.exp E = P := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hA1 : |(P * Real.exp (-E) - 1) * Real.exp E| ≤ ε * Real.exp |E| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos E)]
    exact mul_le_mul (hratio.trans (min_le_left _ _)) (Real.exp_le_exp.mpr (le_abs_self E))
      (Real.exp_pos E).le hε.le
  have hPb : |P - 1| ≤ ε * Real.exp |E| + (Real.exp |E| - 1) := by
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hA1 (abs_exp_sub_one_le_exp_abs E))
  have hPfin : |P - 1| ≤ ε + (ε + 1) * Φ := by
    have h3 : ε * Real.exp |E| ≤ ε * (1 + Φ) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    nlinarith [h3, hexpq, hPb]
  rw [(div_eq_iff hswt.ne').mp hX, show P * spectralWeightSrc M.toSource c t -
    spectralWeightSrc M.toSource c t = (P - 1) * spectralWeightSrc M.toSource c t by ring,
    abs_mul, abs_of_pos hswt]
  exact mul_le_mul_of_nonneg_right hPfin hswt.le

/-- Linear window spectral-weight comparison for `M.toSource` in the original parameter `c`. -/
theorem mix_sw_diff_le_window (M : MixtureData) {B_u : ℝ} (_hM : 0 ≤ B_u) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, max 1 M.chargeBound ≤ c₀ ∧
      ∀ {c t T D q : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ B_u → |uAiry c T| ≤ B_u →
        |t - T| ≤ D → 0 ≤ q → Real.pi / Real.sqrt (3 * t / c) ≤ q →
        Real.pi / Real.sqrt (3 * T / c) ≤ q →
        |spectralWeightSrc M.toSource c T - spectralWeightSrc M.toSource c t| ≤
          (ε + (ε + 1) * ((Real.exp (q * D) - 1) / D) * |t - T|) *
            spectralWeightSrc M.toSource c t := by
  obtain ⟨c₀, hc₀, H⟩ := mix_sw_diff_le_of_exp_bound M (B_u := B_u) hε
  refine ⟨c₀, hc₀, fun {c t T D q} hc ht hT hu hu0 hD hq0 hqt hqT => ?_⟩
  simpa only [mul_assoc] using
    H hc ht hT hu hu0 hqt hqT (exp_mul_sub_one_le hq0 (abs_nonneg (t - T)) hD)

/-- Quadratic window spectral-weight comparison for `M.toSource` in the original parameter `c`. -/
theorem mix_sw_diff_le_window_quad (M : MixtureData) {B_u : ℝ} (_hM : 0 ≤ B_u) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c₀ : ℝ, max 1 M.chargeBound ≤ c₀ ∧
      ∀ {c t T D q : ℝ}, c₀ ≤ c → 0 < t → 0 < T → |uAiry c t| ≤ B_u → |uAiry c T| ≤ B_u →
        |t - T| ≤ D → 0 ≤ q → Real.pi / Real.sqrt (3 * t / c) ≤ q →
        Real.pi / Real.sqrt (3 * T / c) ≤ q →
        |spectralWeightSrc M.toSource c T - spectralWeightSrc M.toSource c t| ≤
          (ε + (ε + 1) * (q * |t - T| + (Real.exp (q * D) / D ^ 2) * (t - T) ^ 2)) *
            spectralWeightSrc M.toSource c t := by
  obtain ⟨c₀, hc₀, H⟩ := mix_sw_diff_le_of_exp_bound M (B_u := B_u) hε
  refine ⟨c₀, hc₀, fun {c t T D q} hc ht hT hu hu0 hD hq0 hqt hqT => ?_⟩
  have h2 := exp_mul_sub_one_le_quad hq0 (abs_nonneg (t - T)) hD
  rw [sq_abs] at h2
  exact H hc ht hT hu hu0 hqt hqT h2

/-! ### 2. Original-chart window spectral integral limit and integrability helpers -/

private lemma mix_hb_window_ae_lower (M : MixtureData) (D : ShellHBData) {c : ℕ → ℝ}
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ} {η : ℕ → ℝ} (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (z r : ℝ)
    (hso : ∀ᶠ n in atTop, ∀ i : HbNodes (shellHBToHermiteBiehlerData D),
      s i n ∉ shrinkW (c n) z r) :
    ∀ᶠ n in atTop, ∀ᵐ t ∂(ν n), t ∈ shrinkW (c n) z r →
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n ≤ t := by
  filter_upwards [hν, hso] with n ⟨meas, hνn, hcov⟩ hso_n
  rw [← hνn] at hcov
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcov] with t ht hW
  rcases not_not.mp ht with ⟨i, rfl⟩ | hm
  · exact absurd hW (hso_n i)
  · exact hm

/-- On any fixed isolating original-chart window `shrinkW (c n) (CD.z k) r`, `spectralWeightSrc` is
eventually integrable and its integral against `ν n` converges to `CD.ω k` along any near-optimal
sequence `η_n = o(c_n^{1/3})` (by sandwiching between rebased windows of radii `r / 2` and `r₂ > r`
and scaling by `(((c_n - 12 r_min) / c_n)^{1/6})⁻¹ → 1`). -/
lemma mix_hb_window_setIntegral_tendsto (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (k : Fin CD.K) {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r)
    (hr_b : CD.z k + r < CD.b) (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) :
    (∀ᶠ n in atTop, IntegrableOn (spectralWeightSrc M.toSource (c n))
      (shrinkW (c n) (CD.z k) r) (ν n)) ∧
    Tendsto (fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeightSrc M.toSource (c n) t ∂(ν n)) atTop (𝓝 (CD.ω k)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hs' := mix_hbSites_rebase M D hc hs
  have hη' := mix_eta_littleO_rebase M hc hη_o
  have hB : ∀ n, constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) := fun n =>
    M.rebase_constrainedThresholdS (c n) _
  have hν' : ∀ᶠ n in atTop,
      ∃ meas : SourceCrossingMeasure C.src ((c n - 12 * M.rmin) / 12), ν n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 :=
    hν.mono fun n ⟨meas, hm, hcov⟩ => ⟨M.crossingRebaseAt meas, hm, by rwa [hB n]⟩
  obtain ⟨r₂, hrr₂, hr₂_a, hr₂_b, hr₂_sep_ne⟩ :=
    exists_larger_isolating_radius CD hr_a hr_b
      (fun j hj => hr_sep j (fun hjk => hj (congrArg CD.z hjk)))
  have hr₂_sep : ∀ j : Fin CD.K, j ≠ k → r₂ < |CD.z j - CD.z k| :=
    fun j hj => hr₂_sep_ne j (fun hz => hj (CD.hz_anti.injective hz))
  have hr₂_pos : 0 < r₂ := lt_trans hr_pos hrr₂
  have hr₁_pos : 0 < r / 2 := half_pos hr_pos
  have hr₁_a : CD.a < CD.z k - r / 2 := by linarith
  have hr₁_b : CD.z k + r / 2 < CD.b := by linarith
  have hr₁_sep : ∀ j : Fin CD.K, j ≠ k → r / 2 < |CD.z j - CD.z k| :=
    fun j hj => lt_trans (half_lt_self hr_pos) (hr_sep j hj)
  have hloc := hb_locFin_eventually C D hc' hs' hη' ν hν'
  have hwin1 := hb_window_mass_tendsto C D hc' hs' K hK ha_lo ha_hi hb CD hCD hη' ν hν' k
    hr₁_pos hr₁_a hr₁_b hr₁_sep
  have hwin2 := hb_window_mass_tendsto C D hc' hs' K hK ha_lo ha_hi hb CD hCD hη' ν hν' k
    hr₂_pos hr₂_a hr₂_b hr₂_sep
  have hsand := mix_shrinkW_sandwich_ev M hc (z := CD.z k) hr₁_pos (half_lt_self hr_pos) hrr₂
  set q : ℕ → ℝ := fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹
  have hq : Tendsto q atTop (𝓝 1) := by
    simpa [q] using
      (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)).inv₀ one_ne_zero
  have hcs' : ∀ᶠ n in atTop,
      0 < c n ∧ 0 < c n - 12 * M.rmin ∧ 12 * C.a₀ ≤ c n - 12 * M.rmin ∧ M.chargeBound ≤ c n := by
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0,
      hc'.eventually_ge_atTop (12 * C.a₀), hc.eventually_ge_atTop M.chargeBound]
      with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hsw_eq : ∀ {n : ℕ}, 0 < c n → 0 < c n - 12 * M.rmin →
      spectralWeightSrc M.toSource (c n) =
        fun t => q n * spectralWeightSrc C.src (c n - 12 * M.rmin) t := fun {n} hc0 hc'0 => by
    funext t
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) t = M.toSource.cardyV (c n / 12) t := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) t = _
      rw [M.rebase_charge, M.rebase_cardyV]
    unfold spectralWeightSrc
    rw [← hV, jAiry_eq_mul_ratio hc'0 hc0 t]; dsimp [q]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hint_ev : ∀ᶠ n in atTop, IntegrableOn (spectralWeightSrc M.toSource (c n))
      (shrinkW (c n) (CD.z k) r) (ν n) := by
    filter_upwards [hcs', hloc, hsand] with n ⟨hc0, hc'0, hca, _⟩ hl hsn
    have := hl
    have hi2 := (spectralWeight_integrableOn_shrinkW C (z := CD.z k) hc'0 hca (ν n) hr₂_pos).const_mul (q n)
    rw [← hsw_eq hc0 hc'0] at hi2; exact IntegrableOn.mono_set hi2 hsn.2
  refine ⟨hint_ev, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hq.mul hwin1) (by simpa using hq.mul hwin2) ?_ ?_⟩
  · filter_upwards [hcs', hloc, hsand, hint_ev] with n ⟨hc0, hc'0, hca, hcb⟩ hl hsn hi
    have := hl; rw [spectralMeasureSrc_toReal_eq_setIntegral C hc'0 hca (ν n) measurableSet_Ioo]
    change q n * (∫ t in shrinkW (c n - 12 * M.rmin) (CD.z k) (r / 2),
        spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂(ν n)) ≤ _
    rw [← integral_const_mul, show (fun t => q n * spectralWeightSrc C.src (c n - 12 * M.rmin) t) =
      spectralWeightSrc M.toSource (c n) from (hsw_eq hc0 hc'0).symm]
    exact setIntegral_mono_set hi ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht =>
      (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le) (ae_of_all _ fun t ht => hsn.1 ht)
  · filter_upwards [hcs', hloc, hsand] with n ⟨hc0, hc'0, hca, hcb⟩ hl hsn
    have := hl; rw [spectralMeasureSrc_toReal_eq_setIntegral C hc'0 hca (ν n) measurableSet_Ioo]
    change _ ≤ q n * (∫ t in shrinkW (c n - 12 * M.rmin) (CD.z k) r₂,
        spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂(ν n))
    have heq := (hsw_eq hc0 hc'0).symm
    rw [← integral_const_mul, heq]
    have hi2 : IntegrableOn (spectralWeightSrc M.toSource (c n))
        (shrinkW (c n - 12 * M.rmin) (CD.z k) r₂) (ν n) := by
      rw [← heq]; exact (spectralWeight_integrableOn_shrinkW C (z := CD.z k) hc'0 hca (ν n) hr₂_pos).const_mul (q n)
    exact setIntegral_mono_set hi2 ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht =>
      (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le) (ae_of_all _ fun t ht => hsn.2 ht)

/-! ### 3. General `dsl:hb-near-raw` fixed-window raw-mass limits for positive mixtures -/

/-- **`dsl:hb-near-raw`, general supremum criterion at the terminal node `k = m_0` for positive
finite mixtures** (`dual_spectrum_limit.tex`, Proposition E'-HB-M, lines 459–462), in the original
parameter `c = n` and fixed original-chart window `W = shrinkW (c n) (CD.z k) r`: whenever
`0 ≤ η_n = o(c_n^{1/3})` and `η_n e^{q_{k,n} D_{k,n}} / D_{k,n} → 0`
(`D_{k,n} = nearD (c n) (CD.z k) r B_n`, `q_{k,n} = nearQ (c n) (CD.z k) r`),
`ν_n(W) / (2π V_mix(c_n/12, B_n) J_{c_n}(B_n)) → ω_{m_0}`. -/
theorem gt_hb_near_raw_terminal_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))) /
        nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * M.toSource.cardyV (c n / 12)
          (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  have hBtend' := hbSitesSrc_B_tend D hc' (mix_hbSites_rebase M D hc hs) C
  have hT_u : Tendsto (fun n => uAiry (c n)
      (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))) atTop (𝓝 (CD.z k)) := by
    rw [hk]
    have h1 := (mix_uAiry_rebase_tendsto_iff M hc D.tm).1 hBtend'
    exact h1.congr fun n => by
      change uAiry (c n) (constrainedThresholdS M.rebase.toSource (c n - 12 * M.rmin) _) = _
      rw [M.rebase_constrainedThresholdS (c n)]
  have hBpos : ∀ᶠ n in atTop, 0 < constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) :=
    eventually_pos_of_uAiry_tendsto hc hT_u
  have hTW : ∀ᶠ n in atTop,
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) ∈ shrinkW (c n) (CD.z k) r := by
    filter_upwards [hBpos, hT_u.eventually (Metric.ball_mem_nhds (CD.z k) hr_pos)] with n h1 h2
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_lt_iff.mp h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨c₁, _, hfacts⟩ := shrinkW_sup_facts (CD.z k) r hr_pos.le
  have hr_sep' : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k| := fun j hj => by
    rw [hk]; exact hr_sep j (fun hz => hj (CD.hz_anti.injective (hz.trans hk.symm)))
  obtain ⟨hint_sw, hA_tend⟩ := mix_hb_window_setIntegral_tendsto M D hc hs K hK ha_lo ha_hi hb CD
    hCD hη_o ν hν k hr_pos (by rw [hk]; exact hr_a) (by rw [hk]; exact hr_b) hr_sep'
  obtain ⟨C_r, hCr, hmomC⟩ := gt_hb_mass_first_moment_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD
    hη_nn hη_o hr_pos hr_a hr_b hr_sep
  have hWc_eq : ∀ n, shrinkWc (c n) (CD.z k) r =
      {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |uAiry (c n) t - D.tm| ≤ r} := fun n => by
    unfold shrinkWc; rw [hk]
  have hae := mix_hb_window_ae_lower M D ν hν (CD.z k) r
    (hb_sites_out_window D hc hs CD k hk hr_sep)
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n) (CD.z k) r) < ⊤ := by
    filter_upwards [hν, hc.eventually_ge_atTop c₁, hTW] with n ⟨meas, hνn, _⟩ hcn hTn
    have hDm := (hfacts hcn hTn).2.2.1; rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top_src meas
      (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) +
        nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))))
    exact fun t ht => ⟨le_of_lt ht.1, by linarith [(abs_le.mp (hDm t ht)).2]⟩
  set e : ℕ → ℝ := fun n =>
    ((Real.exp (nearQ (c n) (CD.z k) r * nearD (c n) (CD.z k) r
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))) - 1) /
      nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))) * η n
  have he_nn : ∀ᶠ n in atTop, 0 ≤ e n := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW, hη_nn] with n hcn hTn hηn
    obtain ⟨_, _, _, _, hD0, hQ0, _⟩ := hfacts hcn hTn
    exact mul_nonneg (div_nonneg (by linarith [Real.one_le_exp (mul_nonneg hQ0 hD0)]) hD0) hηn
  have he_le : ∀ᶠ n in atTop, e n ≤ η n * Real.exp (nearQ (c n) (CD.z k) r *
      nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n))) /
      nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW, hη_nn] with n hcn hTn hηn
    have hD0 := (hfacts hcn hTn).2.2.2.2.1; dsimp [e]
    rw [div_mul_eq_mul_div, mul_comm (_ - 1) (η n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (nearQ (c n) (CD.z k) r *
      nearD (c n) (CD.z k) r (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))]) hηn) hD0
  have he : Tendsto e atTop (𝓝 0) := squeeze_zero' he_nn he_le hnear
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeightSrc M.toSource (c n)
            (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n)| ≤
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n)) +
          (ε + 1) * (C_r * e n + e n * (∫ t in shrinkW (c n) (CD.z k) r,
            spectralWeightSrc M.toSource (c n) t ∂(ν n))) := by
    intro ε hε
    obtain ⟨c₀, _, H⟩ := mix_sw_diff_le_window M (B_u := |CD.z k| + r) (by positivity) hε
    filter_upwards [hc.eventually_ge_atTop (max (max c₀ c₁) M.chargeBound), hint_sw, hfin, hTW,
      hae, hν, hη_nn, hBpos, hmomC] with n hcn hIsw hfin_n hTW_n hae_n hν_n hηn hBn hm_n
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint_n, hle_n⟩ := hm_n meas hcov
    have hc0 : c₀ ≤ c n := ((le_max_left _ _).trans (le_max_left _ _)).trans hcn
    have hc1 : c₁ ≤ c n := ((le_max_right _ _).trans (le_max_left _ _)).trans hcn
    have hcb : M.chargeBound ≤ c n := (le_max_right _ _).trans hcn
    obtain ⟨_, _, hDm, hQm, hD0, hQ0, hQB⟩ := hfacts hc1 hTW_n
    set B := constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)
    set W := shrinkW (c n) (CD.z k) r
    set Dn := nearD (c n) (CD.z k) r B
    set Qn := nearQ (c n) (CD.z k) r
    set Kn := (Real.exp (Qn * Dn) - 1) / Dn
    have hK0 : 0 ≤ Kn := div_nonneg (by linarith [Real.one_le_exp (mul_nonneg hQ0 hD0)]) hD0
    set A := ∫ t in W, spectralWeightSrc M.toSource (c n) t ∂(ν n)
    have hsw_nn : ∀ t ∈ W, 0 ≤ spectralWeightSrc M.toSource (c n) t := fun t ht =>
      (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le
    have hpt : ∀ t ∈ W, |spectralWeightSrc M.toSource (c n) B -
        spectralWeightSrc M.toSource (c n) t| ≤
        (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc M.toSource (c n) t := fun t ht =>
      H hc0 ht.1 hBn (abs_uAiry_le_of_mem ht) (abs_uAiry_le_of_mem hTW_n) (hDm t ht) hQ0
        (hQm t ht) hQB
    have hdiff : (ν n W).toReal * spectralWeightSrc M.toSource (c n) B - A =
        ∫ t in W, (spectralWeightSrc M.toSource (c n) B -
          spectralWeightSrc M.toSource (c n) t) ∂(ν n) := by
      rw [show (ν n W).toReal * spectralWeightSrc M.toSource (c n) B =
          ∫ t in W, spectralWeightSrc M.toSource (c n) B ∂(ν n) by
        rw [setIntegral_const, smul_eq_mul, measureReal_def],
        integral_sub (integrableOn_const hfin_n.ne) hIsw]
    have hI2 : IntegrableOn (fun t => |t - B| * spectralWeightSrc M.toSource (c n) t) W (ν n) := by
      refine Integrable.mono' (hIsw.const_mul Dn)
        (((by fun_prop : Measurable fun t : ℝ => |t - B|)).mul
          (measurable_spectralWeightSrc M.toSource (c n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hsw_nn t ht))]
      exact mul_le_mul_of_nonneg_right (hDm t ht) (hsw_nn t ht)
    have hg_int : IntegrableOn
        (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc M.toSource (c n) t) W (ν n) := by
      have hfun : (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc M.toSource (c n) t) =
          fun t => ε * spectralWeightSrc M.toSource (c n) t +
            ((ε + 1) * Kn) * (|t - B| * spectralWeightSrc M.toSource (c n) t) :=
        funext fun t => by ring
      rw [hfun]; exact (hIsw.const_mul ε).add (hI2.const_mul _)
    have hbound1 : |∫ t in W, (spectralWeightSrc M.toSource (c n) B -
        spectralWeightSrc M.toSource (c n) t) ∂(ν n)| ≤
        ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc M.toSource (c n) t ∂(ν n) := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hg_int
        ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht => by
          rw [Real.norm_eq_abs]; exact hpt t ht)
    have hsplit : ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) *
        spectralWeightSrc M.toSource (c n) t ∂(ν n) =
        ε * A + (ε + 1) * Kn * ∫ t in W, |t - B| * spectralWeightSrc M.toSource (c n) t ∂(ν n) := by
      have hfun : (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc M.toSource (c n) t) =
          fun t => ε * spectralWeightSrc M.toSource (c n) t +
            ((ε + 1) * Kn) * (|t - B| * spectralWeightSrc M.toSource (c n) t) :=
        funext fun t => by ring
      rw [hfun, integral_add (hIsw.const_mul ε) (hI2.const_mul _), integral_const_mul,
        integral_const_mul]
    have hWc_int : IntegrableOn (fun t => max (t - B) 0 * spectralWeightSrc M.toSource (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by rw [hνn, hWc_eq n]; exact hint_n
    have hWmono : IntegrableOn (fun t => max (t - B) 0 * spectralWeightSrc M.toSource (c n) t)
        W (ν n) := hWc_int.mono_set (shrinkW_subset_shrinkWc _ _ _)
    have hMle : ∫ t in W, |t - B| * spectralWeightSrc M.toSource (c n) t ∂(ν n) ≤
        C_r * η n + η n * A := by
      have hle1 : ∫ t in W, |t - B| * spectralWeightSrc M.toSource (c n) t ∂(ν n) ≤
          ∫ t in W, (max (t - B) 0 * spectralWeightSrc M.toSource (c n) t +
            η n * spectralWeightSrc M.toSource (c n) t) ∂(ν n) := by
        refine integral_mono_ae hI2 (hWmono.add (hIsw.const_mul (η n))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _), ae_restrict_of_ae hae_n]
          with t ht hlow
        have hl' := hlow ht
        have hab : |t - B| ≤ max (t - B) 0 + η n := by
          rcases le_total B t with h | h
          · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h)]; linarith
          · rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith [le_max_right (t - B) 0]
        calc |t - B| * spectralWeightSrc M.toSource (c n) t
            ≤ (max (t - B) 0 + η n) * spectralWeightSrc M.toSource (c n) t :=
              mul_le_mul_of_nonneg_right hab (hsw_nn t ht)
          _ = max (t - B) 0 * spectralWeightSrc M.toSource (c n) t +
              η n * spectralWeightSrc M.toSource (c n) t := by ring
      have hle2 : ∫ t in W, (max (t - B) 0 * spectralWeightSrc M.toSource (c n) t +
          η n * spectralWeightSrc M.toSource (c n) t) ∂(ν n) =
          ∫ t in W, max (t - B) 0 * spectralWeightSrc M.toSource (c n) t ∂(ν n) + η n * A := by
        rw [integral_add hWmono (hIsw.const_mul _), integral_const_mul]
      have hle3 : ∫ t in W, max (t - B) 0 * spectralWeightSrc M.toSource (c n) t ∂(ν n) ≤
          C_r * η n := by
        have hnn : 0 ≤ᵐ[(ν n).restrict (shrinkWc (c n) (CD.z k) r)]
            fun t => max (t - B) 0 * spectralWeightSrc M.toSource (c n) t :=
          (ae_restrict_mem (measurableSet_shrinkWc _ _ _)).mono fun t ht =>
            mul_nonneg (le_max_right _ _) (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le
        have h1 := setIntegral_mono_set hWc_int hnn
          (ae_of_all _ fun t ht => shrinkW_subset_shrinkWc _ _ _ ht)
        have h2 : ∫ t in shrinkWc (c n) (CD.z k) r,
            max (t - B) 0 * spectralWeightSrc M.toSource (c n) t ∂(ν n) ≤ C_r * η n := by
          rw [hνn, hWc_eq n]; exact hle_n
        exact h1.trans h2
      linarith
    rw [hdiff]
    have hcoef : 0 ≤ (ε + 1) * Kn := mul_nonneg (by linarith) hK0
    calc |∫ t in W, (spectralWeightSrc M.toSource (c n) B -
          spectralWeightSrc M.toSource (c n) t) ∂(ν n)|
        ≤ _ := hbound1
      _ = ε * A + (ε + 1) * Kn * ∫ t in W, |t - B| *
            spectralWeightSrc M.toSource (c n) t ∂(ν n) := hsplit
      _ ≤ ε * A + (ε + 1) * Kn * (C_r * η n + η n * A) := by
          have := mul_le_mul_of_nonneg_left hMle hcoef; linarith
      _ = ε * A + (ε + 1) * (C_r * e n + e n * A) := by
          have he_eq : e n = Kn * η n := rfl; rw [he_eq]; ring
  have hmain := tendsto_of_ratio_bound (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeightSrc M.toSource (c n) t ∂(ν n))
    (B := fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal *
      spectralWeightSrc M.toSource (c n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)))
    (e := e) hA_tend he he_nn hCr.le hbound
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  unfold spectralWeightSrc
  rw [mul_one_div]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_mixture

/-- **`dsl:hb-near-raw`, general supremum criterion at a double node `z_k ∉ D.S` for positive
finite mixtures** (`dual_spectrum_limit.tex`, Proposition E'-HB-M, line 463), in the original
parameter `c = n` and fixed original-chart window `W = shrinkW (c n) (CD.z k) r`: whenever
`0 ≤ η_n`, `c_n^{1/3} η_n → 0`, and
`c_n^{1/3} η_n e^{q_{k,n} D_{k,n}} / D_{k,n}² → 0` (`D_{k,n} = nearD (c n) (CD.z k) r (tStar n)`,
`q_{k,n} = nearQ (c n) (CD.z k) r`),
`ν_n(W) / (2π V_mix(c_n/12, tStar n) J_{c_n}(tStar n)) → ω_k`. -/
theorem gt_hb_near_raw_double_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η tStar : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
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
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar n) * jAiry (c n) (tStar n)))
      atTop (𝓝 (CD.ω k)) := by
  have hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hcr : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    have h1 := hpow.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hcr)
    refine h1.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0] with n hn
    have hpos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn _
    simp only [Function.comp]
    field_simp
  have hTpos : ∀ᶠ n in atTop, 0 < tStar n := eventually_pos_of_uAiry_tendsto hc htStar_tend
  have hTW : ∀ᶠ n in atTop, tStar n ∈ shrinkW (c n) (CD.z k) r := by
    filter_upwards [hTpos, htStar_tend.eventually (Metric.ball_mem_nhds (CD.z k) hr_pos)]
      with n h1 h2
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_lt_iff.mp h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨c₁, _, hfacts⟩ := shrinkW_sup_facts (CD.z k) r hr_pos.le
  obtain ⟨c₂, hQle⟩ := nearQ_le_two_pi (CD.z k) r hr_pos.le
  obtain ⟨hint_sw, hA_tend⟩ := mix_hb_window_setIntegral_tendsto M D hc hs K hK ha_lo ha_hi hb CD
    hCD hη_o ν hν k hr_pos hr_a hr_b hr_sep
  obtain ⟨C_kr, _, hmomC⟩ := gt_hb_mass_second_moment_mixture M D hc hs K hK ha_lo ha_hi hb CD
    hCD hη_nn hη_o k hkS htStar_tend htStar_zero hr_pos hr_a hr_b hr_sep
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n) (CD.z k) r) < ⊤ := by
    filter_upwards [hν, hc.eventually_ge_atTop c₁, hTW] with n ⟨meas, hνn, _⟩ hcn hTn
    have hDm := (hfacts hcn hTn).2.2.1; rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_)
      (measure_Icc_lt_top_src meas (tStar n + nearD (c n) (CD.z k) r (tStar n)))
    exact fun t ht => ⟨le_of_lt ht.1, by linarith [(abs_le.mp (hDm t ht)).2]⟩
  let Dn : ℕ → ℝ := fun n => nearD (c n) (CD.z k) r (tStar n)
  let Qn : ℕ → ℝ := fun n => nearQ (c n) (CD.z k) r
  let Q2 : ℕ → ℝ := fun n => Real.exp (Qn n * Dn n) / (Dn n) ^ 2
  let M1 : ℕ → ℝ := fun n => ∫ t in shrinkW (c n) (CD.z k) r, |t - tStar n| * spectralWeightSrc M.toSource (c n) t ∂(ν n)
  let M2 : ℕ → ℝ := fun n => ∫ t in shrinkW (c n) (CD.z k) r, (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t ∂(ν n)
  have hcb_ev : ∀ᶠ n in atTop, M.chargeBound ≤ c n := hc.eventually_ge_atTop M.chargeBound
  have hM2_nn : ∀ᶠ n in atTop, 0 ≤ M2 n := hcb_ev.mono fun n hcb =>
    setIntegral_nonneg (measurableSet_shrinkW _ _ _) fun t ht =>
      mul_nonneg (sq_nonneg _) (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le
  have hM2_le : ∀ᶠ n in atTop, M2 n ≤ C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n) := by
    filter_upwards [hmomC, hν, hcb_ev] with n hm ⟨meas, hνn, hcov⟩ hcb
    obtain ⟨hint, hle⟩ := hm meas hcov
    have hint' : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by rw [hνn]; exact hint
    have h1 := setIntegral_mono_set hint' ((ae_restrict_mem (measurableSet_shrinkWc _ _ _)).mono fun t ht =>
      mul_nonneg (sq_nonneg _) (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le)
      (ae_of_all _ fun t ht => shrinkW_subset_shrinkWc _ _ _ ht)
    have h2 : ∫ t in shrinkWc (c n) (CD.z k) r, (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t ∂(ν n) ≤
        C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by rw [hνn]; exact hle
    dsimp [M2]; linarith
  have hM2_tend : Tendsto M2 atTop (𝓝 0) := squeeze_zero' hM2_nn hM2_le (by simpa using hpow.const_mul C_kr)
  have hM1_nn : ∀ᶠ n in atTop, 0 ≤ M1 n := hcb_ev.mono fun n hcb =>
    setIntegral_nonneg (measurableSet_shrinkW _ _ _) fun t ht =>
      mul_nonneg (abs_nonneg _) (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le
  have hpieces : ∀ᶠ n in atTop,
      IntegrableOn (spectralWeightSrc M.toSource (c n)) (shrinkW (c n) (CD.z k) r) (ν n) ∧
      IntegrableOn (fun t => |t - tStar n| * spectralWeightSrc M.toSource (c n) t) (shrinkW (c n) (CD.z k) r) (ν n) ∧
      IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t) (shrinkW (c n) (CD.z k) r) (ν n) := by
    filter_upwards [hcb_ev, hint_sw, hc.eventually_ge_atTop c₁, hTW, hmomC, hν]
      with n hcb hIsw hc1n hTWn hm ⟨meas, hνn, hcov⟩
    have hint2 : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by rw [hνn]; exact (hm meas hcov).1
    refine ⟨hIsw, Integrable.mono' (hIsw.const_mul (Dn n)) (((by fun_prop : Measurable fun t : ℝ => |t - tStar n|)).mul
      (measurable_spectralWeightSrc M.toSource (c n))).aestronglyMeasurable ?_,
      hint2.mono_set (shrinkW_subset_shrinkWc _ _ _)⟩
    filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
    have hsw := (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hsw)]
    exact mul_le_mul_of_nonneg_right ((hfacts hc1n hTWn).2.2.1 t ht) hsw
  have hamgm : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      M1 n ≤ δ / 2 * (∫ t in shrinkW (c n) (CD.z k) r,
        spectralWeightSrc M.toSource (c n) t ∂(ν n)) + M2 n / (2 * δ) := by
    intro δ hδ
    filter_upwards [hcb_ev, hpieces] with n hcb ⟨hpc1, hpc2, hpc3⟩
    have hw_nn : ∀ t ∈ shrinkW (c n) (CD.z k) r, 0 ≤ spectralWeightSrc M.toSource (c n) t :=
      fun t ht => (M.spectralWeightSrc_pos_of_chargeBound hcb ht.1).le
    have key := amgm_set_integral (μ := ν n) (measurableSet_shrinkW _ _ _) (T := tStar n) hδ
      hw_nn hpc1 hpc3 hpc2
    rwa [show M2 n / (2 * δ) = 1 / (2 * δ) * M2 n by ring]
  have hM1_tend : Tendsto M1 atTop (𝓝 0) :=
    tendsto_zero_of_amgm hA_tend hM2_tend hM1_nn hamgm
  let f : ℕ → ℝ := fun n => Qn n * M1 n + Q2 n * M2 n
  have hQ_nn : ∀ᶠ n in atTop, 0 ≤ Qn n := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW] with n hcn hTn
    exact (hfacts hcn hTn).2.2.2.2.2.1
  have hf_nn : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [hQ_nn, hM1_nn, hM2_nn] with n hq hm1 hm2
    exact add_nonneg (mul_nonneg hq hm1)
      (mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) hm2)
  have hf_le : ∀ᶠ n in atTop, f n ≤ 2 * Real.pi / xiStar * M1 n +
      C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (Qn n * Dn n) / (Dn n) ^ 2) := by
    filter_upwards [hQ_nn, hM1_nn, hM2_le, hc.eventually_ge_atTop c₂, hTW]
      with n _ hm1 hm2 hcn hTn
    have hqle : Qn n ≤ 2 * Real.pi / xiStar := hQle hcn hTn
    have hQ2 : 0 ≤ Q2 n := div_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc f n = Qn n * M1 n + Q2 n * M2 n := rfl
      _ ≤ 2 * Real.pi / xiStar * M1 n + Q2 n * (C_kr * ((c n) ^ ((1 : ℝ) / 3) * η n)) :=
          add_le_add (mul_le_mul_of_nonneg_right hqle hm1) (mul_le_mul_of_nonneg_left hm2 hQ2)
      _ = _ := by simp only [Q2]; ring
  have hf_tend : Tendsto f atTop (𝓝 0) :=
    squeeze_zero' hf_nn hf_le
      (by simpa using (hM1_tend.const_mul (2 * Real.pi / xiStar)).add (hnear.const_mul C_kr))
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeightSrc M.toSource (c n) (tStar n) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n)| ≤
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n)) +
          (ε + 1) * f n := by
    intro ε hε
    obtain ⟨c₀, _, H⟩ := mix_sw_diff_le_window_quad M (B_u := |CD.z k| + r) (by positivity) hε
    filter_upwards [hc.eventually_ge_atTop (max c₀ c₁), hpieces, hfin, hTW, hTpos]
      with n hcn ⟨hpc1, hpc2, hpc3⟩ hfin_n hTW_n hTp
    have hc0 : c₀ ≤ c n := (le_max_left _ _).trans hcn
    have hc1 : c₁ ≤ c n := (le_max_right _ _).trans hcn
    obtain ⟨_, _, hDm, hQm, _, hQ0, hQT⟩ := hfacts hc1 hTW_n
    have hpt : ∀ t ∈ shrinkW (c n) (CD.z k) r,
        |spectralWeightSrc M.toSource (c n) (tStar n) - spectralWeightSrc M.toSource (c n) t| ≤
          (ε + (ε + 1) * (Qn n * |t - tStar n| + Q2 n * (t - tStar n) ^ 2)) *
            spectralWeightSrc M.toSource (c n) t := fun t ht =>
      H hc0 ht.1 hTp (abs_uAiry_le_of_mem ht) (abs_uAiry_le_of_mem hTW_n) (hDm t ht) hQ0
        (hQm t ht) hQT
    have hdiff : (ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeightSrc M.toSource (c n) (tStar n) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n) =
        ∫ t in shrinkW (c n) (CD.z k) r,
          (spectralWeightSrc M.toSource (c n) (tStar n) -
            spectralWeightSrc M.toSource (c n) t) ∂(ν n) := by
      rw [show (ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeightSrc M.toSource (c n) (tStar n) =
          ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) (tStar n) ∂(ν n) by
        rw [setIntegral_const, smul_eq_mul, measureReal_def],
        integral_sub (integrableOn_const hfin_n.ne) hpc1]
    have hgeq : (fun t => (ε + (ε + 1) * (Qn n * |t - tStar n| + Q2 n * (t - tStar n) ^ 2)) *
        spectralWeightSrc M.toSource (c n) t) = fun t => ε * spectralWeightSrc M.toSource (c n) t +
          ((ε + 1) * Qn n) * (|t - tStar n| * spectralWeightSrc M.toSource (c n) t) +
          ((ε + 1) * Q2 n) * ((t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t) :=
      funext fun t => by ring
    have hg_int : IntegrableOn (fun t => (ε + (ε + 1) * (Qn n * |t - tStar n| +
        Q2 n * (t - tStar n) ^ 2)) * spectralWeightSrc M.toSource (c n) t)
        (shrinkW (c n) (CD.z k) r) (ν n) := by
      rw [hgeq]; exact ((hpc1.const_mul ε).add (hpc2.const_mul _)).add (hpc3.const_mul _)
    have hbound1 : |∫ t in shrinkW (c n) (CD.z k) r,
        (spectralWeightSrc M.toSource (c n) (tStar n) -
          spectralWeightSrc M.toSource (c n) t) ∂(ν n)| ≤
        ∫ t in shrinkW (c n) (CD.z k) r, (ε + (ε + 1) * (Qn n * |t - tStar n| +
          Q2 n * (t - tStar n) ^ 2)) * spectralWeightSrc M.toSource (c n) t ∂(ν n) := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hg_int
        ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht => by
          rw [Real.norm_eq_abs]; exact hpt t ht)
    have hsplit : ∫ t in shrinkW (c n) (CD.z k) r, (ε + (ε + 1) * (Qn n * |t - tStar n| +
          Q2 n * (t - tStar n) ^ 2)) * spectralWeightSrc M.toSource (c n) t ∂(ν n) =
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n)) +
          (ε + 1) * f n := by
      rw [hgeq, integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_const_mul]
      · simp only [f, Qn, Q2, M1, M2, Dn]; ring
      all_goals first
        | exact hpc1.const_mul ε
        | exact hpc2.const_mul _
        | exact hpc3.const_mul _
        | exact (hpc1.const_mul ε).add (hpc2.const_mul _)
    rw [hdiff]
    exact hbound1.trans_eq hsplit
  have hmain := tendsto_of_ratio_bound_f
    (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc M.toSource (c n) t ∂(ν n))
    (B := fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal *
      spectralWeightSrc M.toSource (c n) (tStar n))
    (f := f) hA_tend hf_tend hbound
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  unfold spectralWeightSrc
  rw [mul_one_div]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_mixture

/-- **`dsl:hb-near-raw`, general supremum criterion at a double node `z_k ∉ D.S` for positive
finite mixtures, with cluster positions `tStar : Fin CD.K → ℕ → ℝ` tied directly to
`IsMixHBClusterPoints` of `gt_hb_clusters_mixture`**. -/
theorem gt_hb_near_raw_double_nonS_mixture (M : MixtureData) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D))
    (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hpow : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n) atTop (𝓝 0))
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪
        Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : ∀ tStar : ℕ → ℝ, Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)) →
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
          (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
        gs (tStar n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
          (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2) →
      Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3) * η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (tStar n)) / (nearD (c n) (CD.z k) r (tStar n)) ^ 2)
        atTop (𝓝 0)) :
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
  have hend : Tendsto (fun n => uAiry (c n) (tS k n)) atTop (𝓝 (CD.z k)) := (hcl.1 k).1
  exact ⟨tS, hcl,
    gt_hb_near_raw_double_mixture M D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hpow k hkS
      hend hzero hr_pos hr_a hr_b hr_sep ν hν (hnear (tS k) hend hzero)⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_double_nonS_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_double_nonS_mixture

end FormalResearch.ModularBootstrap.Mixtures
