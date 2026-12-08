module

public import FormalResearch.ModularBootstrap.Mixtures.HBRawMassNearBase
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem

/-!
# Near-raw mass at the terminal node (`dsl:hb-near-raw`, `k = m_0`, fixed weight)

The terminal case of the near-raw clause, on the fixed window. Helpers are in `HBRawMassNearBase`.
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


/-- **`dsl:hb-near-raw`, terminal node** (`k = m_0`, common source, every strict Hermite-Biehler level): on the fixed
window `W = {t > 0 : |u_n(t) - z_{m_0}| < r}`, with `D_{k,n} = sup_W |t - B_n|` and `q_{k,n} = sup_W π/√(3t/n)`,
the raw mass satisfies `ν_n(W) / (2π V(c/12, B_n) J(B_n)) → ω_{m_0}` whenever
`η_n e^{q_{k,n} D_{k,n}} / D_{k,n} → 0` and `0 ≤ η_n = o(n^{1/3})`. The suprema are finite eventually (proved). -/
theorem gt_hb_near_raw_terminal_src (C : CommonSource) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))) /
        nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
      (2 * Real.pi * C.src.cardyV (c n / 12) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) *
        jAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))))
      atTop (𝓝 (CD.ω k)) := by
  have hBtend := hbSitesSrc_B_tend D hc hs C
  have hT_u : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 (CD.z k)) := by rw [hk]; exact hBtend
  have hBpos : ∀ᶠ n in atTop, 0 < constrainedThresholdS C.src (c n) (hbPrescribedSet s n) :=
    eventually_pos_of_uAiry_tendsto hc hT_u
  have hTclose : ∀ᶠ n in atTop,
      |uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) - CD.z k| < r := by
    have := hT_u.eventually (Metric.ball_mem_nhds (CD.z k) hr_pos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    exact hn
  have hTW : ∀ᶠ n in atTop,
      constrainedThresholdS C.src (c n) (hbPrescribedSet s n) ∈ shrinkW (c n) (CD.z k) r := by
    filter_upwards [hBpos, hTclose] with n h1 h2
    have h3 := abs_sub_lt_iff.mp h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨c₁, hc₁, hfacts⟩ := shrinkW_sup_facts (CD.z k) r hr_pos.le
  have hloc := hb_locFin_eventually C D hc hs hη_o ν hν
  have hwin := hb_window_mass_tendsto C D hc hs K hK ha_lo ha_hi hb CD hCD hη_o ν hν k hr_pos
    (by rw [hk]; exact hr_a) (by rw [hk]; exact hr_b)
    (fun j hj => by
      rw [hk]
      exact hr_sep j (fun hz => hj (CD.hz_anti.injective (hz.trans hk.symm))))
  have hcs : ∀ᶠ n in atTop, 0 < c n ∧ 12 * C.a₀ ≤ c n := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)]
      with n h1 h2
    exact ⟨h1, by linarith⟩
  have hA_tend : Tendsto (fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeightSrc C.src (c n) t ∂(ν n)) atTop (𝓝 (CD.ω k)) := by
    refine hwin.congr' ?_
    filter_upwards [hcs] with n hn
    exact spectralMeasureSrc_toReal_eq_setIntegral C hn.1 hn.2 (ν n) measurableSet_Ioo
  obtain ⟨C_r, hCr, hmomC⟩ := gt_hb_mass_first_moment_src C D hc hs K hK ha_lo ha_hi hb CD hCD
    hη_nn hη_o hr_pos hr_a hr_b hr_sep
  have hWc_eq : ∀ n, shrinkWc (c n) (CD.z k) r =
      {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ |uAiry (c n) t - D.tm| ≤ r} := by
    intro n; unfold shrinkWc; rw [hk]
  have hso := hb_sites_out_window D hc hs CD k hk hr_sep
  have hae := hb_window_ae_lower (C := C) D ν hν (CD.z k) r hso
  have hfin : ∀ᶠ n in atTop, ν n (shrinkW (c n) (CD.z k) r) < ⊤ := by
    filter_upwards [hν, hc.eventually_ge_atTop c₁, hTW] with n ⟨meas, hνn, _⟩ hcn hTn
    obtain ⟨_, _, hDm, _, _, _, _⟩ := hfacts hcn hTn
    rw [hνn]
    refine lt_of_le_of_lt (measure_mono ?_) (measure_Icc_lt_top_src meas
      (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) + nearD (c n) (CD.z k) r
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))))
    intro t ht
    have h1 := (abs_le.mp (hDm t ht)).2
    exact ⟨le_of_lt ht.1, by linarith⟩
  -- the error sequence
  set e : ℕ → ℝ := fun n =>
    ((Real.exp (nearQ (c n) (CD.z k) r * nearD (c n) (CD.z k) r
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))) - 1) /
      nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))) * η n with he_def
  have he_nn : ∀ᶠ n in atTop, 0 ≤ e n := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW, hη_nn] with n hcn hTn hηn
    obtain ⟨_, _, _, _, hD0, hQ0, _⟩ := hfacts hcn hTn
    have hK0 : 0 ≤ (Real.exp (nearQ (c n) (CD.z k) r * nearD (c n) (CD.z k) r
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))) - 1) /
        nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) := by
      apply div_nonneg _ hD0
      have := Real.one_le_exp (mul_nonneg hQ0 hD0)
      linarith
    exact mul_nonneg hK0 hηn
  have he_le : ∀ᶠ n in atTop, e n ≤ η n * Real.exp (nearQ (c n) (CD.z k) r *
      nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n))) /
      nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) := by
    filter_upwards [hc.eventually_ge_atTop c₁, hTW, hη_nn] with n hcn hTn hηn
    obtain ⟨_, _, _, _, hD0, _, _⟩ := hfacts hcn hTn
    show ((Real.exp _ - 1) / _) * η n ≤ _
    calc ((Real.exp _ - 1) / _) * η n
        = ((Real.exp _ - 1) * η n) / _ := div_mul_eq_mul_div _ _ _
      _ ≤ (Real.exp _ * η n) / _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (nearQ (c n) (CD.z k) r *
            nearD (c n) (CD.z k) r (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))]) hηn) hD0
      _ = η n * Real.exp _ / _ := by ring
  have he : Tendsto e atTop (𝓝 0) := squeeze_zero' he_nn he_le hnear
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(ν n (shrinkW (c n) (CD.z k) r)).toReal *
          spectralWeightSrc C.src (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) -
        ∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n)| ≤
        ε * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n)) +
          (ε + 1) * (C_r * e n + e n * (∫ t in shrinkW (c n) (CD.z k) r, spectralWeightSrc C.src (c n) t ∂(ν n))) := by
    intro ε hε
    obtain ⟨c₀, hc₀, H⟩ := sw_diff_le_window C (M := |CD.z k| + r) (by positivity) hε
    filter_upwards [hc.eventually_ge_atTop (max c₀ c₁), hcs, hloc, hfin, hTW, hae, hν, hη_nn, hBpos,
      hmomC] with n hcn hcs_n hl hfin_n hTW_n hae_n hν_n hηn hBn hm_n
    have := hl
    obtain ⟨meas, hνn, hcov⟩ := hν_n
    obtain ⟨hint_n, hle_n⟩ := hm_n meas hcov
    have hc0 : c₀ ≤ c n := le_trans (le_max_left _ _) hcn
    have hc1 : c₁ ≤ c n := le_trans (le_max_right _ _) hcn
    obtain ⟨_, _, hDm, hQm, hD0, hQ0, hQB⟩ := hfacts hc1 hTW_n
    set B := constrainedThresholdS C.src (c n) (hbPrescribedSet s n) with hBdef
    set W := shrinkW (c n) (CD.z k) r with hWdef
    set Dn := nearD (c n) (CD.z k) r B with hDdef
    set Qn := nearQ (c n) (CD.z k) r with hQdef
    set Kn := (Real.exp (Qn * Dn) - 1) / Dn with hKdef
    have hK0 : 0 ≤ Kn := by
      apply div_nonneg _ hD0
      have := Real.one_le_exp (mul_nonneg hQ0 hD0)
      linarith
    set A := ∫ t in W, spectralWeightSrc C.src (c n) t ∂(ν n) with hAdef
    have hsw_nn : ∀ t ∈ W, 0 ≤ spectralWeightSrc C.src (c n) t := fun t ht =>
      (spectralWeightSrc_pos hcs_n.1 hcs_n.2 ht.1).le
    have hIsw : IntegrableOn (spectralWeightSrc C.src (c n)) W (ν n) :=
      spectralWeight_integrableOn_shrinkW C hcs_n.1 hcs_n.2 (ν n) hr_pos
    -- pointwise comparison on the window
    have hpt : ∀ t ∈ W, |spectralWeightSrc C.src (c n) B - spectralWeightSrc C.src (c n) t| ≤
        (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc C.src (c n) t := fun t ht =>
      H hc0 ht.1 hBn (abs_uAiry_le_of_mem ht) (abs_uAiry_le_of_mem hTW_n) (hDm t ht) hQ0
        (hQm t ht) hQB
    have hconst : (ν n W).toReal * spectralWeightSrc C.src (c n) B =
        ∫ t in W, spectralWeightSrc C.src (c n) B ∂(ν n) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hdiff : (ν n W).toReal * spectralWeightSrc C.src (c n) B - A =
        ∫ t in W, (spectralWeightSrc C.src (c n) B - spectralWeightSrc C.src (c n) t) ∂(ν n) := by
      rw [hconst, integral_sub (integrableOn_const hfin_n.ne) hIsw]
    have hI2 : IntegrableOn (fun t => |t - B| * spectralWeightSrc C.src (c n) t) W (ν n) := by
      refine Integrable.mono' (hIsw.const_mul Dn)
        (((by fun_prop : Measurable fun t : ℝ => |t - B|)).mul
          (measurable_spectralWeightSrc C.src (c n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hsw_nn t ht))]
      exact mul_le_mul_of_nonneg_right (hDm t ht) (hsw_nn t ht)
    have hg_int : IntegrableOn (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc C.src (c n) t)
        W (ν n) := by
      refine Integrable.mono' (hIsw.const_mul (ε + (ε + 1) * Kn * Dn))
        ((((by fun_prop : Measurable fun t : ℝ => ε + (ε + 1) * Kn * |t - B|))).mul
          (measurable_spectralWeightSrc C.src (c n))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _)] with t ht
      have hnn : 0 ≤ ε + (ε + 1) * Kn * |t - B| := by
        have := abs_nonneg (t - B)
        have : 0 ≤ (ε + 1) * Kn := mul_nonneg (by linarith) hK0
        nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (hsw_nn t ht))]
      apply mul_le_mul_of_nonneg_right _ (hsw_nn t ht)
      have : |t - B| ≤ Dn := hDm t ht
      have : (ε + 1) * Kn * |t - B| ≤ (ε + 1) * Kn * Dn :=
        mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith) hK0)
      linarith
    have hbound1 : |∫ t in W, (spectralWeightSrc C.src (c n) B - spectralWeightSrc C.src (c n) t) ∂(ν n)| ≤
        ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc C.src (c n) t ∂(ν n) := by
      have := norm_integral_le_of_norm_le hg_int
        ((ae_restrict_mem (measurableSet_shrinkW _ _ _)).mono fun t ht => by
          rw [Real.norm_eq_abs]
          exact hpt t ht)
      simpa only [Real.norm_eq_abs] using this
    have hsplit : ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc C.src (c n) t ∂(ν n) =
        ε * A + (ε + 1) * Kn * ∫ t in W, |t - B| * spectralWeightSrc C.src (c n) t ∂(ν n) := by
      have hfun : (fun t => (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc C.src (c n) t) =
          fun t => ε * spectralWeightSrc C.src (c n) t +
            ((ε + 1) * Kn) * (|t - B| * spectralWeightSrc C.src (c n) t) :=
        funext fun t => by ring
      rw [hfun, integral_add (hIsw.const_mul ε) (hI2.const_mul _), integral_const_mul,
        integral_const_mul]
    -- the moment bound on the window
    have hWc_int : IntegrableOn (fun t => max (t - B) 0 * spectralWeightSrc C.src (c n) t)
        (shrinkWc (c n) (CD.z k) r) (ν n) := by
      rw [hνn, hWc_eq n]
      exact hint_n
    have hWmono : IntegrableOn (fun t => max (t - B) 0 * spectralWeightSrc C.src (c n) t) W (ν n) :=
      hWc_int.mono_set (shrinkW_subset_shrinkWc _ _ _)
    have hMle : ∫ t in W, |t - B| * spectralWeightSrc C.src (c n) t ∂(ν n) ≤ C_r * η n + η n * A := by
      have hle1 : ∫ t in W, |t - B| * spectralWeightSrc C.src (c n) t ∂(ν n) ≤
          ∫ t in W, (max (t - B) 0 * spectralWeightSrc C.src (c n) t + η n * spectralWeightSrc C.src (c n) t)
            ∂(ν n) := by
        refine integral_mono_ae hI2 (hWmono.add (hIsw.const_mul (η n))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_shrinkW _ _ _), ae_restrict_of_ae hae_n]
          with t ht hlow
        have hl' := hlow ht
        have hswt := hsw_nn t ht
        have hab : |t - B| ≤ max (t - B) 0 + η n := by
          rcases le_total B t with h | h
          · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h)]
            linarith
          · rw [abs_of_nonpos (sub_nonpos.2 h)]
            linarith [le_max_right (t - B) 0]
        calc |t - B| * spectralWeightSrc C.src (c n) t ≤ (max (t - B) 0 + η n) * spectralWeightSrc C.src (c n) t :=
              mul_le_mul_of_nonneg_right hab hswt
          _ = max (t - B) 0 * spectralWeightSrc C.src (c n) t + η n * spectralWeightSrc C.src (c n) t := by ring
      have hle2 : ∫ t in W, (max (t - B) 0 * spectralWeightSrc C.src (c n) t +
          η n * spectralWeightSrc C.src (c n) t) ∂(ν n) =
          ∫ t in W, max (t - B) 0 * spectralWeightSrc C.src (c n) t ∂(ν n) + η n * A := by
        rw [integral_add hWmono (hIsw.const_mul _), integral_const_mul]
      have hle3 : ∫ t in W, max (t - B) 0 * spectralWeightSrc C.src (c n) t ∂(ν n) ≤ C_r * η n := by
        have hnn : 0 ≤ᵐ[(ν n).restrict (shrinkWc (c n) (CD.z k) r)]
            fun t => max (t - B) 0 * spectralWeightSrc C.src (c n) t :=
          (ae_restrict_mem (measurableSet_shrinkWc _ _ _)).mono fun t ht =>
            mul_nonneg (le_max_right _ _) (spectralWeightSrc_pos hcs_n.1 hcs_n.2 ht.1).le
        have h1 := setIntegral_mono_set hWc_int hnn
          (ae_of_all _ fun t ht => shrinkW_subset_shrinkWc _ _ _ ht)
        have h2 : ∫ t in shrinkWc (c n) (CD.z k) r, max (t - B) 0 * spectralWeightSrc C.src (c n) t ∂(ν n)
            ≤ C_r * η n := by
          rw [hνn, hWc_eq n]
          exact hle_n
        exact h1.trans h2
      linarith
    -- assemble
    have hfinal : |(ν n W).toReal * spectralWeightSrc C.src (c n) B - A| ≤
        ε * A + (ε + 1) * (C_r * e n + e n * A) := by
      rw [hdiff]
      have he_eq : e n = Kn * η n := rfl
      have hcoef : 0 ≤ (ε + 1) * Kn := mul_nonneg (by linarith) hK0
      calc |∫ t in W, (spectralWeightSrc C.src (c n) B - spectralWeightSrc C.src (c n) t) ∂(ν n)|
          ≤ ∫ t in W, (ε + (ε + 1) * Kn * |t - B|) * spectralWeightSrc C.src (c n) t ∂(ν n) := hbound1
        _ = ε * A + (ε + 1) * Kn * ∫ t in W, |t - B| * spectralWeightSrc C.src (c n) t ∂(ν n) := hsplit
        _ ≤ ε * A + (ε + 1) * Kn * (C_r * η n + η n * A) := by
            have := mul_le_mul_of_nonneg_left hMle hcoef
            linarith
        _ = ε * A + (ε + 1) * (C_r * e n + e n * A) := by rw [he_eq]; ring
    exact hfinal
  have hmain := tendsto_of_ratio_bound (A := fun n => ∫ t in shrinkW (c n) (CD.z k) r,
      spectralWeightSrc C.src (c n) t ∂(ν n)) (B := fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal *
      spectralWeightSrc C.src (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
    (e := e) hA_tend he he_nn hCr.le hbound
  refine hmain.congr' (Eventually.of_forall fun n => ?_)
  unfold spectralWeightSrc
  rw [mul_one_div]

/-! ### Fixed-weight form (the `CommonSource.ofProblem` case) -/

/-- **`dsl:hb-near-raw`, terminal node, fixed weight**: the common-source headline
`gt_hb_near_raw_terminal_src` at `CommonSource.ofProblem prob`. -/
theorem gt_hb_near_raw_terminal_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes (shellHBToHermiteBiehlerData D) → ℕ → ℝ}
    (hs : ∀ i : HbNodes (shellHBToHermiteBiehlerData D), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |s i n - levelTime (-cStar * i.1) (c n)| ≤ ε * (c n) ^ ((1 : ℝ) / 3))
    (K : ℕ) (hK : D.S.card ≤ K) {a b : ℝ}
    (ha_lo : hbZeroEnum D K < a) (ha_hi : a < hbZeroEnum D (K - 1)) (hb : hbZeroEnum D 0 < b)
    (CD : HbClusterData (shellHBToHermiteBiehlerData D)) (hCD : CD = shellHbClusterData D K hK ha_lo ha_hi hb)
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (k : Fin CD.K) (hk : CD.z k = D.tm)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, CD.z j ≠ D.tm → r < |CD.z j - D.tm|)
    (ν : ℕ → Measure ℝ)
    (hν : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure prob (c n / 12), ν n = meas.ν ∧
      meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThreshold prob (c n) (hbPrescribedSet s n) - η n))ᶜ = 0)
    (hnear : Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n))) /
        nearD (c n) (CD.z k) r (constrainedThreshold prob (c n) (hbPrescribedSet s n))) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n (shrinkW (c n) (CD.z k) r)).toReal /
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
  have hnear' : Tendsto (fun n => η n * Real.exp (nearQ (c n) (CD.z k) r *
        nearD (c n) (CD.z k) r (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n))) /
        nearD (c n) (CD.z k) r (constrainedThresholdS (ShiftSource.ofProblem prob) (c n) (hbPrescribedSet s n)))
      atTop (𝓝 0) := by
    simp only [ofProblem_constrainedThresholdS]
    exact hnear
  simp only [← ofProblem_constrainedThresholdS]
  simpa only [CommonSource.ofProblem_src, ofProblem_cardyV] using
    gt_hb_near_raw_terminal_src (CommonSource.ofProblem prob) D hc hs K hK ha_lo ha_hi hb CD hCD hη_nn hη_o
      k hk hr_pos hr_a hr_b hr_sep ν hν' hnear'

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_fixedWeight

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_near_raw_terminal_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_near_raw_terminal_src

end FormalResearch.ModularBootstrap.Mixtures
