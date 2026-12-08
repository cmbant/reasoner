module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBClusters

/-!
# Theorem PM (`pmix:main`), clause (5): `dsl:hb-mass` moment and off-node bounds for mixtures

Source: `CFT/modular_bootstrap/paper/dual_spectrum_limit.tex`, Proposition E'-HB-M (`dsl:hb-mass`,
first half: moment and off-node mass bounds), and `positive_mixtures.tex`, Theorem PM (`pmix:main`)
clause (5) and Theorem PM.12 (`pmix:rigidity`) (c).  The shrinking-window (`dsl:hb-shrinking-raw`)
and fixed-window (`dsl:hb-near-raw`) raw-mass limits of `dsl:hb-mass` are in
`Mixtures/MixtureHBRawMass` and `Mixtures/MixtureHBRawMassGeneral`.

Transports `gt_hb_mass_first_moment_src`, `gt_hb_mass_second_moment_src`, and
`gt_hb_mass_off_node_src` (`Mixtures/HBClustersSrc`) from `M.rebase.commonSource` to any positive
finite mixture `M : MixtureData` in the **original parameter `c = n`** and original Airy chart
`u_n = uAiry c`:

1. `gt_hb_mass_first_moment_mixture`: `∫_{W_{m_0,n}} (t - B_n)_+ dμ_n ≤ C_r η_n` on any fixed
   isolating original-chart window `W_{m_0,n} = {t > 0 : |u_{c_n}(t) - t_m| ≤ r}`.
2. `gt_hb_mass_second_moment_mixture`: `∫_{W_{k,n}} (t - t*_{k,n})² dμ_n ≤ C_{k,r} c_n^{1/3} η_n`
   at every double node `z_k ∉ D.S`.
3. `gt_hb_mass_off_node_mixture`: `(μ_n K_off) ≤ C_K η_n / c_n^{1/3}` on every compact
   `K_off ⊆ [CD.a, CD.b]` disjoint from `{z_1, …, z_K}`.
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

/-- **`dsl:hb-mass`, first moment at the terminal node `t_m` for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), in the original parameter `c = n` and original
Airy chart `u_n = uAiry c`. -/
theorem gt_hb_mass_first_moment_mixture (M : MixtureData) (D : ShellHBData)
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
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < D.tm - r) (hr_b : D.tm + r < CD.b)
    (hr_sep : ∀ k : Fin CD.K, CD.z k ≠ D.tm → r < |CD.z k - D.tm|) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => max (t - constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) 0 *
            spectralWeightSrc M.toSource (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r},
            max (t - constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) 0 *
              spectralWeightSrc M.toSource (c n) t ∂meas.ν ≤ C_r * η n := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  obtain ⟨r', hrr', hr'_a, hr'_b, hr'_sep⟩ :=
    exists_larger_isolating_radius CD hr_a hr_b hr_sep
  obtain ⟨Cr', hCr', hsrc⟩ := gt_hb_mass_first_moment_src C D hc' (mix_hbSites_rebase M D hc hs)
    K hK ha_lo ha_hi hb CD hCD hη_nn (mix_eta_littleO_rebase M hc hη_o)
    (lt_trans hr_pos hrr') hr'_a hr'_b hr'_sep
  have hqinv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)).inv₀ one_ne_zero
  refine ⟨2 * Cr', by positivity, ?_⟩
  filter_upwards [hsrc, hη_nn, hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0,
    hc'.eventually_ge_atTop (12 * C.a₀),
    hqinv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    mix_uAiry_sub_eventually_lt M hc (by positivity : 0 ≤ |D.tm| + r)
      (by linarith : 0 < r' - r)] with n hmn hηn hc0 hc'0 ha₀ hq2 hsub meas hmeas
  have hB : constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) :=
    M.rebase_constrainedThresholdS (c n) _
  have hmeas' : (M.crossingRebaseAt meas).ν (hbPrescribedSet s n ∪
      Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    rw [hB]; exact hmeas
  obtain ⟨hint', hle'⟩ := hmn (M.crossingRebaseAt meas) hmeas'
  rw [hB] at hint' hle'
  set B_n := constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)
  set W_orig := {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - D.tm| ≤ r}
  set W_reb := {t ∈ Ioi (0 : ℝ) | |uAiry (c n - 12 * M.rmin) t - D.tm| ≤ r'}
  set qn := (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹
  have hqn_pos : 0 < qn := inv_pos.2 (Real.rpow_pos_of_pos (div_pos hc'0 hc0) _)
  have hW_sub : W_orig ⊆ W_reb := fun t ht => by
    refine ⟨ht.1, ?_⟩
    have huB : |uAiry (c n) t| ≤ |D.tm| + r := by
      have h1 := abs_add_le (uAiry (c n) t - D.tm) D.tm
      rw [sub_add_cancel] at h1; linarith [ht.2]
    have hd := hsub t (Or.inl huB)
    have htri := abs_sub_le (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t) D.tm
    rw [abs_sub_comm (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t)] at htri
    linarith [ht.2]
  have hW_orig_meas : MeasurableSet W_orig :=
    measurableSet_Ioi.inter
      (isClosed_le ((continuous_uAiry (c n)).sub continuous_const).abs continuous_const).measurableSet
  have hW_reb_meas : MeasurableSet W_reb :=
    measurableSet_Ioi.inter
      (isClosed_le ((continuous_uAiry (c n - 12 * M.rmin)).sub continuous_const).abs
        continuous_const).measurableSet
  have hfn_eq : ∀ t : ℝ, max (t - B_n) 0 * spectralWeightSrc M.toSource (c n) t =
      qn * (max (t - B_n) 0 * spectralWeightSrc C.src (c n - 12 * M.rmin) t) := fun t => by
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) t = M.toSource.cardyV (c n / 12) t := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) t = _
      rw [M.rebase_charge, M.rebase_cardyV]
    have hJ := jAiry_eq_mul_ratio hc'0 hc0 t
    unfold spectralWeightSrc
    rw [hV, hJ]
    simp only [qn, div_eq_mul_inv, mul_inv]
    ring
  have hint_orig : IntegrableOn
      (fun t => max (t - B_n) 0 * spectralWeightSrc M.toSource (c n) t) W_orig meas.ν :=
    IntegrableOn.congr_fun ((hint'.mono_set hW_sub).const_mul qn)
      (fun t _ => (hfn_eq t).symm) hW_orig_meas
  refine ⟨hint_orig, ?_⟩
  have hnn_reb : ∀ᵐ t ∂meas.ν.restrict W_reb,
      0 ≤ max (t - B_n) 0 * spectralWeightSrc C.src (c n - 12 * M.rmin) t :=
    ae_restrict_of_forall_mem hW_reb_meas fun t ht => by
      have hVp := (C.at_ (by linarith : C.a₀ ≤ (c n - 12 * M.rmin) / 12)).pos_V ht.1
      have hJp := jAiry_pos hc'0 ht.1
      unfold spectralWeightSrc
      exact mul_nonneg (le_max_right _ _) (by positivity)
  have hmono := setIntegral_mono_set hint' hnn_reb (Eventually.of_forall hW_sub)
  have hint_nn : 0 ≤ ∫ t in W_reb,
      max (t - B_n) 0 * spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂meas.ν :=
    integral_nonneg_of_ae hnn_reb
  calc ∫ t in W_orig, max (t - B_n) 0 * spectralWeightSrc M.toSource (c n) t ∂meas.ν
      = qn * ∫ t in W_orig,
          max (t - B_n) 0 * spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂meas.ν := by
          simp_rw [hfn_eq]; exact integral_const_mul _ _
    _ ≤ qn * ∫ t in W_reb,
          max (t - B_n) 0 * spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂meas.ν :=
        mul_le_mul_of_nonneg_left hmono hqn_pos.le
    _ ≤ 2 * (Cr' * η n) := mul_le_mul hq2.le hle' hint_nn (by norm_num)
    _ = (2 * Cr') * η n := by ring

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_mass_first_moment_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_mass_first_moment_mixture

/-- **`dsl:hb-mass`, second moment at a double node `z_k ∉ D.S` for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), in the original parameter `c = n` and original
Airy chart `u_n = uAiry c`. Note: the double-zero multiplicity `2` at `tStar n` is the analytic
order of `psiTildeSrc` in the rebased Langer chart `chartUT (c - 12 r_min)`, not of `gs` directly
on `ℝ`. -/
theorem gt_hb_mass_second_moment_mixture (M : MixtureData) (D : ShellHBData)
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
    (k : Fin CD.K) (hkS : CD.z k ∉ D.S)
    {tStar : ℕ → ℝ} (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn M.toSource (c n) (hbPrescribedSet s n)
        (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
        (chartUT (c n - 12 * M.rmin) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) :
    ∃ C_kr : ℝ, 0 < C_kr ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r},
            (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t ∂meas.ν ≤
          C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  obtain ⟨r', hrr', hr'_a, hr'_b, hr'_sep_ne⟩ :=
    exists_larger_isolating_radius CD hr_a hr_b
      (fun j hj => hr_sep j (fun hjk => hj (congrArg CD.z hjk)))
  have hr'_sep : ∀ j : Fin CD.K, j ≠ k → r' < |CD.z j - CD.z k| :=
    fun j hj => hr'_sep_ne j (fun hz => hj (CD.hz_anti.injective hz))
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
  obtain ⟨Ckr', hCkr', hsrc⟩ := gt_hb_mass_second_moment_src C D hc' (mix_hbSites_rebase M D hc hs)
    K hK ha_lo ha_hi hb CD hCD hη_nn (mix_eta_littleO_rebase M hc hη_o) k hkS
    ((mix_uAiry_rebase_tendsto_iff M hc (CD.z k)).2 htStar_tend) htStar_zero'
    (lt_trans hr_pos hrr') hr'_a hr'_b hr'_sep
  have hqinv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)).inv₀ one_ne_zero
  refine ⟨2 * Ckr', by positivity, ?_⟩
  filter_upwards [hsrc, hη_nn, hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0,
    hc'.eventually_ge_atTop (12 * C.a₀),
    hqinv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    mix_uAiry_sub_eventually_lt M hc (by positivity : 0 ≤ |CD.z k| + r)
      (by linarith : 0 < r' - r)] with n hmn hηn hc0 hc'0 ha₀ hq2 hsub meas hmeas
  have hB : constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) :=
    M.rebase_constrainedThresholdS (c n) _
  have hmeas' : (M.crossingRebaseAt meas).ν (hbPrescribedSet s n ∪
      Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    rw [hB]; exact hmeas
  obtain ⟨hint', hle'⟩ := hmn (M.crossingRebaseAt meas) hmeas'
  set W_orig := {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r}
  set W_reb := {t ∈ Ioi (0 : ℝ) | |uAiry (c n - 12 * M.rmin) t - CD.z k| ≤ r'}
  set qn := (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹
  have hqn_pos : 0 < qn := inv_pos.2 (Real.rpow_pos_of_pos (div_pos hc'0 hc0) _)
  have hW_sub : W_orig ⊆ W_reb := fun t ht => by
    refine ⟨ht.1, ?_⟩
    have huB : |uAiry (c n) t| ≤ |CD.z k| + r := by
      have h1 := abs_add_le (uAiry (c n) t - CD.z k) (CD.z k)
      rw [sub_add_cancel] at h1; linarith [ht.2]
    have hd := hsub t (Or.inl huB)
    have htri := abs_sub_le (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t) (CD.z k)
    rw [abs_sub_comm (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t)] at htri
    linarith [ht.2]
  have hW_orig_meas : MeasurableSet W_orig :=
    measurableSet_Ioi.inter
      (isClosed_le ((continuous_uAiry (c n)).sub continuous_const).abs continuous_const).measurableSet
  have hW_reb_meas : MeasurableSet W_reb :=
    measurableSet_Ioi.inter
      (isClosed_le ((continuous_uAiry (c n - 12 * M.rmin)).sub continuous_const).abs
        continuous_const).measurableSet
  have hfn_eq : ∀ t : ℝ, (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t =
      qn * ((t - tStar n) ^ 2 * spectralWeightSrc C.src (c n - 12 * M.rmin) t) := fun t => by
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) t = M.toSource.cardyV (c n / 12) t := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) t = _
      rw [M.rebase_charge, M.rebase_cardyV]
    have hJ := jAiry_eq_mul_ratio hc'0 hc0 t
    unfold spectralWeightSrc
    rw [hV, hJ]
    simp only [qn, div_eq_mul_inv, mul_inv]
    ring
  have hint_orig : IntegrableOn
      (fun t => (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t) W_orig meas.ν :=
    IntegrableOn.congr_fun ((hint'.mono_set hW_sub).const_mul qn)
      (fun t _ => (hfn_eq t).symm) hW_orig_meas
  refine ⟨hint_orig, ?_⟩
  have hnn_reb : ∀ᵐ t ∂meas.ν.restrict W_reb,
      0 ≤ (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n - 12 * M.rmin) t :=
    ae_restrict_of_forall_mem hW_reb_meas fun t ht => by
      have hVp := (C.at_ (by linarith : C.a₀ ≤ (c n - 12 * M.rmin) / 12)).pos_V ht.1
      have hJp := jAiry_pos hc'0 ht.1
      unfold spectralWeightSrc
      exact mul_nonneg (sq_nonneg _) (by positivity)
  have hmono := setIntegral_mono_set hint' hnn_reb (Eventually.of_forall hW_sub)
  have hint_nn : 0 ≤ ∫ t in W_reb,
      (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂meas.ν :=
    integral_nonneg_of_ae hnn_reb
  have hc'_le : (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) ≤ (c n) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hc'0.le (by linarith [M.rmin_nonneg]) (by norm_num)
  calc ∫ t in W_orig, (t - tStar n) ^ 2 * spectralWeightSrc M.toSource (c n) t ∂meas.ν
      = qn * ∫ t in W_orig,
          (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂meas.ν := by
          simp_rw [hfn_eq]; exact integral_const_mul _ _
    _ ≤ qn * ∫ t in W_reb,
          (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n - 12 * M.rmin) t ∂meas.ν :=
        mul_le_mul_of_nonneg_left hmono hqn_pos.le
    _ ≤ 2 * (Ckr' * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) * η n) :=
        mul_le_mul hq2.le hle' hint_nn (by norm_num)
    _ ≤ 2 * (Ckr' * (c n) ^ ((1 : ℝ) / 3) * η n) := by
        have h1 : Ckr' * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) * η n ≤
            Ckr' * (c n) ^ ((1 : ℝ) / 3) * η n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc'_le hCkr'.le) hηn
        linarith
    _ = (2 * Ckr') * (c n) ^ ((1 : ℝ) / 3) * η n := by ring

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_mass_second_moment_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_mass_second_moment_mixture

/-- **`dsl:hb-mass`, off-node compact mass bound for positive finite mixtures**
(`dual_spectrum_limit.tex`, Proposition E'-HB-M), in the original parameter `c = n` and original
Airy chart `u_n = uAiry c`. -/
theorem gt_hb_mass_off_node_mixture (M : MixtureData) (D : ShellHBData)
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
    {K_off : Set ℝ} (hK_comp : IsCompact K_off) (hK_sub : K_off ⊆ Icc CD.a CD.b)
    (hK_disj : ∀ k : Fin CD.K, CD.z k ∉ K_off) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure M.toSource (c n / 12),
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        spectralMeasureSrc M.toSource (c n) meas.ν K_off < ⊤ ∧
        (spectralMeasureSrc M.toSource (c n) meas.ν K_off).toReal ≤
          C_K * η n / (c n) ^ ((1 : ℝ) / 3) := by
  subst hCD
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  set a₁ : ℝ := (hbZeroEnum D K + a) / 2
  set b₁ : ℝ := b + 1
  have ha₁_lo : hbZeroEnum D K < a₁ := by dsimp [a₁]; linarith
  have ha₁_hi : a₁ < hbZeroEnum D (K - 1) := by dsimp [a₁]; linarith
  have hb₁ : hbZeroEnum D 0 < b₁ := by dsimp [b₁]; linarith
  set CD₁ := shellHbClusterData D K hK ha₁_lo ha₁_hi hb₁
  have hsep_k : ∀ k : Fin K, ∃ rk : ℝ, 0 < rk ∧ ball (hbZeroEnum D k.1) (2 * rk) ⊆ K_offᶜ := by
    intro k
    obtain ⟨ηk, hηk, hbk⟩ :=
      Metric.mem_nhds_iff.1 (hK_comp.isClosed.isOpen_compl.mem_nhds (hK_disj k))
    dsimp [shellHbClusterData] at hbk
    exact ⟨ηk / 2, half_pos hηk, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hbk⟩
  choose rk hrk_pos hrk_ball using hsep_k
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le (Finset.card_pos.mpr D.S_nonempty) hK
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  set δ₀ : ℝ := min (a - a₁) (min 1 ((Finset.univ : Finset (Fin K)).inf' huniv_ne rk))
  have hδ₀ : 0 < δ₀ := lt_min (by dsimp [a₁]; linarith)
    (lt_min one_pos ((Finset.lt_inf'_iff _).2 fun k _ => hrk_pos k))
  set K_off' : Set ℝ := Icc (a - δ₀) (b + δ₀) \
    ⋃ k : Fin K, Ioo (hbZeroEnum D k.1 - δ₀) (hbZeroEnum D k.1 + δ₀)
  have hK'_comp : IsCompact K_off' :=
    isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  have hK'_sub : K_off' ⊆ Icc CD₁.a CD₁.b := fun u hu => by
    have h1 : δ₀ ≤ a - a₁ := min_le_left _ _
    have h2 : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by dsimp [CD₁, shellHbClusterData, b₁]; linarith [hu.1.1],
      by dsimp [CD₁, shellHbClusterData, b₁]; linarith [hu.1.2]⟩
  have hK'_disj : ∀ k : Fin CD₁.K, CD₁.z k ∉ K_off' := fun k hk =>
    hk.2 (Set.mem_iUnion.2 ⟨k, by dsimp [CD₁, shellHbClusterData]; constructor <;> linarith⟩)
  obtain ⟨CK', hCK', hsrc⟩ := gt_hb_mass_off_node_src C D hc' (mix_hbSites_rebase M D hc hs)
    K hK ha₁_lo ha₁_hi hb₁ CD₁ rfl hη_nn (mix_eta_littleO_rebase M hc hη_o)
    hK'_comp hK'_sub hK'_disj
  set B_ab : ℝ := max |a| |b| + 1
  have hBab_pos : 0 < B_ab := lt_of_le_of_lt (le_max_of_le_left (abs_nonneg a)) (lt_add_one _)
  have hki_lim : Tendsto (fun n => ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)
  have hkn_lim : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using hki_lim.inv₀ one_ne_zero
  have hd_lim := mix_chartAffine_zero_tendsto hc M.rmin_nonneg
  have hk_ev : ∀ᶠ n in atTop,
      |((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) - 1| < δ₀ / (2 * B_ab) :=
    (Metric.tendsto_nhds.1 hki_lim (δ₀ / (2 * B_ab)) (by positivity)).mono fun n h => by
      rwa [Real.dist_eq] at h
  have hd_ev : ∀ᶠ n in atTop, |chartAffine (c n) (c n - 12 * M.rmin) 0| < δ₀ / (2 * 2) :=
    (Metric.tendsto_nhds.1 hd_lim (δ₀ / (2 * 2)) (by positivity)).mono fun n h => by
      rwa [Real.dist_eq, sub_zero] at h
  refine ⟨4 * CK', by positivity, ?_⟩
  filter_upwards [hsrc, hη_nn, hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0,
    hc.eventually_ge_atTop (2 * (12 * M.rmin)),
    hkn_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hk_ev, hd_ev] with n hmn hηn hc0 hc'0 hc2 hkn_lt hkn_err hdn_err meas hmeas
  have hB : constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) =
      constrainedThresholdS M.toSource (c n) (hbPrescribedSet s n) :=
    M.rebase_constrainedThresholdS (c n) _
  have hmeas' : (M.crossingRebaseAt meas).ν (hbPrescribedSet s n ∪
      Ici (constrainedThresholdS C.src (c n - 12 * M.rmin) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    rw [hB]; exact hmeas
  obtain ⟨hfin', hle'⟩ := hmn (M.crossingRebaseAt meas) hmeas'
  set kn := (c n) ^ ((1 : ℝ) / 6) / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 6)
  have hkn_eq : kn = (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
    rw [Real.div_rpow hc'0.le hc0.le, inv_div]
  have hkn_pos : 0 < kn := div_pos (Real.rpow_pos_of_pos hc0 _) (Real.rpow_pos_of_pos hc'0 _)
  have hμ_eq : spectralMeasureSrc M.toSource (c n) meas.ν =
      ENNReal.ofReal kn •
        (spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν).map
          (chartAffine (c n) (c n - 12 * M.rmin)) := by
    set W : ℝ → ℝ := fun t => 1 / (2 * π * M.toSource.cardyV (c n / 12) t)
    have hWm : Measurable W :=
      measurable_const.div (measurable_const.mul (M.toSource.continuous_cardyV _).measurable)
    rw [spectralMeasureSrc_eq_wpush]
    have hreb_eq : spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν =
        wpush (uAiry (c n - 12 * M.rmin)) (jAiry (c n - 12 * M.rmin)) W
          (meas.ν.restrict (Ioi 0)) := by
      change spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) meas.ν = _
      rw [spectralMeasureSrc_eq_wpush]
      congr 2; funext t; rw [M.rebase_charge, M.rebase_cardyV]
    rw [hreb_eq]
    exact wpush_eq_affine hc0 hc'0 W hWm _ (restrict_Ioi_Iic_null _)
  have hpre_sub : chartAffine (c n) (c n - 12 * M.rmin) ⁻¹' K_off ⊆ K_off' := by
    intro u hu
    set y := chartAffine (c n) (c n - 12 * M.rmin) u
    have hy_ab : y ∈ Icc a b := hK_sub hu
    have hy_abs : |y| < B_ab := by
      have h1 : |y| ≤ max |a| |b| := abs_le.2
        ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy_ab.1],
          by linarith [le_abs_self b, le_max_right |a| |b|, hy_ab.2]⟩
      dsimp [B_ab]; linarith
    have hu_eq : u = kn⁻¹ * (y - chartAffine (c n) (c n - 12 * M.rmin) 0) := by
      dsimp [y]; rw [chartAffine_eq]
      change u = kn⁻¹ * (kn * u + chartAffine (c n) (c n - 12 * M.rmin) 0 -
        chartAffine (c n) (c n - 12 * M.rmin) 0)
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hkn_pos.ne']
    have hki_eq : kn⁻¹ = ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) := by rw [hkn_eq, inv_inv]
    have hki_le : kn⁻¹ ≤ 2 := by
      rw [hki_eq]
      have hδ1 : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hB1 : 1 ≤ B_ab := by dsimp [B_ab]; linarith [abs_nonneg a, le_max_left |a| |b|]
      have h2 : δ₀ / (2 * B_ab) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [(abs_lt.1 (lt_of_lt_of_le hkn_err h2)).2]
    have hdist : |u - y| < δ₀ := by
      have eq1 : u - y = (kn⁻¹ - 1) * y - kn⁻¹ * chartAffine (c n) (c n - 12 * M.rmin) 0 := by
        conv_lhs => rw [hu_eq]
        ring
      rw [eq1]
      have h1 := abs_sub ((kn⁻¹ - 1) * y) (kn⁻¹ * chartAffine (c n) (c n - 12 * M.rmin) 0)
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hkn_pos)] at h1
      have hmul1 : |kn⁻¹ - 1| * |y| < δ₀ / 2 := by
        rw [hki_eq]
        calc |((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) - 1| * |y|
            ≤ (δ₀ / (2 * B_ab)) * |y| := mul_le_mul_of_nonneg_right hkn_err.le (abs_nonneg _)
          _ < (δ₀ / (2 * B_ab)) * B_ab := mul_lt_mul_of_pos_left hy_abs (by positivity)
          _ = δ₀ / 2 := by field_simp [hBab_pos.ne']
      have hmul2 : kn⁻¹ * |chartAffine (c n) (c n - 12 * M.rmin) 0| ≤ 2 * (δ₀ / (2 * 2)) :=
        mul_le_mul hki_le hdn_err.le (abs_nonneg _) (by norm_num)
      linarith
    have hd_lr := abs_lt.1 hdist
    refine ⟨⟨by linarith [hy_ab.1], by linarith [hy_ab.2]⟩, ?_⟩
    intro hmem
    obtain ⟨k, hk_in⟩ := Set.mem_iUnion.1 hmem
    have hδ_rk : δ₀ ≤ rk k := (min_le_right _ _).trans
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))
    have hy_ball : y ∈ ball (hbZeroEnum D k.1) (2 * rk k) := by
      rw [Metric.mem_ball, Real.dist_eq]
      have htri := abs_sub_le y u (hbZeroEnum D k.1)
      rw [abs_sub_comm y u] at htri
      have hu_zk : |u - hbZeroEnum D k.1| < δ₀ :=
        abs_lt.2 ⟨by linarith [hk_in.1], by linarith [hk_in.2]⟩
      linarith
    exact hrk_ball k hy_ball hu
  rw [hμ_eq, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_chartAffine _ _).measurable hK_comp.isClosed.measurableSet]
  have hle_meas : (spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν)
      (chartAffine (c n) (c n - 12 * M.rmin) ⁻¹' K_off) ≤
      spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν K_off' :=
    measure_mono hpre_sub
  have hfin_pre : (spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν)
      (chartAffine (c n) (c n - 12 * M.rmin) ⁻¹' K_off) < ⊤ :=
    lt_of_le_of_lt hle_meas hfin'
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_pre, ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hkn_pos.le]
  have htoReal_le : ((spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν)
      (chartAffine (c n) (c n - 12 * M.rmin) ⁻¹' K_off)).toReal ≤
      (spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν K_off').toReal :=
    ENNReal.toReal_mono hfin'.ne hle_meas
  have hkn_le2 : kn ≤ 2 := by rw [hkn_eq]; exact hkn_lt.le
  have hc_le2 : (c n) ^ ((1 : ℝ) / 3) ≤ 2 * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) :=
    rpow_third_le_two_mul hc0 hc2
  have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc0 _
  have hp' : 0 < (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc'0 _
  have hdiv_le : CK' * η n / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) ≤
      2 * (CK' * η n / (c n) ^ ((1 : ℝ) / 3)) := by
    rw [div_le_iff₀ hp', show 2 * (CK' * η n / (c n) ^ ((1 : ℝ) / 3)) *
        (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) =
      (CK' * η n / (c n) ^ ((1 : ℝ) / 3)) * (2 * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) by ring]
    calc CK' * η n = (CK' * η n / (c n) ^ ((1 : ℝ) / 3)) * (c n) ^ ((1 : ℝ) / 3) := by
          rw [div_mul_cancel₀ _ hp.ne']
      _ ≤ (CK' * η n / (c n) ^ ((1 : ℝ) / 3)) * (2 * (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hc_le2 (div_nonneg (mul_nonneg hCK'.le hηn) hp.le)
  calc kn * ((spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν)
        (chartAffine (c n) (c n - 12 * M.rmin) ⁻¹' K_off)).toReal
      ≤ 2 * (spectralMeasureSrc C.src (c n - 12 * M.rmin) meas.ν K_off').toReal :=
        mul_le_mul hkn_le2 htoReal_le ENNReal.toReal_nonneg (by norm_num)
    _ ≤ 2 * (CK' * η n / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hle' (by norm_num)
    _ ≤ 2 * (2 * (CK' * η n / (c n) ^ ((1 : ℝ) / 3))) :=
        mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    _ = (4 * CK') * η n / (c n) ^ ((1 : ℝ) / 3) := by ring

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_mass_off_node_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_mass_off_node_mixture

end FormalResearch.ModularBootstrap.Mixtures
