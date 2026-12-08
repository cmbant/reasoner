module

public import FormalResearch.ModularBootstrap.Mixtures.SingleLevelMixture
public import FormalResearch.ModularBootstrap.Mixtures.SourceOneLevelClusters
public import FormalResearch.ModularBootstrap.Mixtures.MixtureDualityExact
public import FormalResearch.ModularBootstrap.Mixtures.MixtureRigidityR

/-!
# Theorem PM (`pmix:main`), clause (3): canonical Airy rigidity, no-escape, and exact one-level clusters

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM (`pmix:main`) clause (3) and
Theorem PM.12 (`pmix:rigidity`) (a), together with `spectral_rigidity.tex` (`sr:Sigma`) and
`dual_spectrum_limit.tex` (`dsl:one-level-clusters`, `dsl:d1-asym`).

Together with `MixtureRigidityR` (re-exported via `public import`), closes all remaining
mixture-level gaps in `pmix:main` (3) for any positive finite mixture `M : MixtureData` in the
original parameter `c = n` and original chart `u_n = uAiry c`:

1. `mix_near_opt_gap_and_vague_orig`: along any sequence `c_j → ∞` of mixed crossing measures `ν_j` on
   `[τ_j, ∞)` with `τ_j ≥ T_*(c_j) - η_j`, `η_j = o(c_j^{1/3})`, one has `τ_j ≤ T_mix(c_j)` eventually,
   `τ_j = T_*(c_j) + o(c_j^{1/3})`, `u_{c_j}(τ_j) → a_1`, and `μ_{ν_j} → μ_A` vaguely in the original
   chart.
2. `mix_near_opt_sigma_orig`, `mix_near_opt_locallyBounded_orig`, `mix_near_opt_no_escape_orig`,
   `mix_attaining_vague_and_no_escape_orig`:
   on a tail `j + N₀`, `DesignPropertyP` for `designClass ∪ displacedClassX` (transported from the
   rebased mixed comb tests via `wpush_eq_affine`) and the full `SigmaConclusion`, yielding
   whole-sequence `LocallyBounded` and no escaping positive pairing mass in the original chart for
   every `DesignTest` on `μ_{ν_j}`, plus the unconditional attaining-sequence corollary
   (`τ_j = T_mix(c_j)`, lower bound discharged via `M.pmix_o1_mixture`).
3. `mix_one_level_clusters`: full Theorem E'-C (`dsl:one-level-clusters`) for positive finite mixtures
   in the original parameter `c = n` (all `K` node positions and `c^{1/3}` scalings, weak-extremal
   zeros with simple/double multiplicities `1` and `2` expressed as analytic orders of `psiTildeSrc`
   in the rebased Langer chart `chartUT (c - 12 r_min)` rather than of `g` directly on `ℝ`,
   single-atom support in `{t ≥ T_mix(c) : |u_c(t)| ≤ R}`, uniform normalised weights at all `K`
   nodes, uniform local density ratios, and uniform `dsl:d1-asym` with `A_orig(ξ_*)` and
   `b_n = T_mix(n) - T_*(n)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty
  FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Duality FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.TipFront FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Upper.Assembly

/-! ### 1. `τ_j = T_*(n_j) + o(n_j^{1/3})` and original-chart vague convergence -/

/-- **`pmix:main` (3), near-optimal gap asymptotic `τ_j = T_*(n_j) + o(n_j^{1/3})` and original-chart
vague limit**: along any sequence `c_j → ∞` of mixed crossing measures `ν_j` carried by `[τ_j, ∞)` with
`τ_j ≥ T_*(c_j) - η_j`, `η_j = o(c_j^{1/3})`, eventually `τ_j ≤ T_mix(c_j)`,
`(τ_j - T_*(c_j)) / c_j^{1/3} → 0`, `u_{c_j}(τ_j) → a_1`, and `μ_{ν_j} → μ_A` vaguely in the original
chart `u_{c_j}`. -/
theorem mix_near_opt_gap_and_vague_orig (M : MixtureData) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) :
    (∀ᶠ j in atTop, τ j ≤ M.toSource.T_V (c j)) ∧
    Tendsto (fun j => (τ j - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
    Tendsto (fun j => uAiry (c j) (τ j)) atTop (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) airyMeasure := by
  have hτ_pos : ∀ᶠ j in atTop, 0 < τ j := by
    filter_upwards [mix_gap_pos hc hη, hτ_ge] with j h1 h2
    linarith
  have hτ_le : ∀ᶠ j in atTop, τ j ≤ M.toSource.T_V (c j) := by
    filter_upwards [hν, hτ_pos,
      hc.eventually_gt_atTop (12 * max M.rebase.Smax 0 + 12 * M.rmin)] with j ⟨meas, _, hsupp⟩ hposj hcj
    have h1 : 0 < c j - 12 * M.rmin := by
      have : 0 ≤ max M.rebase.Smax 0 := le_max_right _ _
      linarith
    have h2 : 12 * M.rebase.Smax ≤ c j - 12 * M.rmin := by
      have : M.rebase.Smax ≤ max M.rebase.Smax 0 := le_max_left _ _
      linarith
    obtain ⟨-, -, -, hmax, -⟩ := pmix_main_2_duality M h1 h2
    exact hmax.2 ⟨hposj, meas, hsupp⟩
  obtain ⟨c₁, Dm, Dp, _, _, ho1⟩ := M.pmix_o1_mixture
  have hc13 : Tendsto (fun j => (c j) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hlo : Tendsto (fun j => -(η j / (c j) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
    simpa using hη.neg
  have hhi : Tendsto (fun j => Dp / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc13
  have hτ_o : Tendsto (fun j => (τ j - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hτ_ge, hc13.eventually_gt_atTop 0] with j hj hp
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    · filter_upwards [hτ_le, hc.eventually_ge_atTop c₁, hc13.eventually_gt_atTop 0] with j h1 h2 hp
      have h3 := (ho1 h2).2.2
      exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hpos_lim : Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (-cStar * airyZero 1)) := by
    have hA : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    rw [hA]
    have hadd := hτ_o.add (tendsto_const_nhds (x := Aopt))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hc13.eventually_gt_atTop 0] with j hp
    unfold TStar
    field_simp [hp.ne']
    ring
  have hu : Tendsto (fun j => uAiry (c j) (τ j)) atTop (𝓝 (airyZero 1)) :=
    (tendsto_uAiry_of_position hc hpos_lim).2
  have hν' : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (TStar (c j) - η j))ᶜ = 0 := by
    filter_upwards [hν, hτ_ge] with j ⟨meas, hm, hsupp⟩ hge
    exact ⟨meas, hm, measure_mono_null (compl_subset_compl.2 (Ici_subset_Ici.2 hge)) hsupp⟩
  exact ⟨hτ_le, hτ_o, hu, mix_near_opt_isVagueLimit_orig M hc hη hν'⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_near_opt_gap_and_vague_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_near_opt_gap_and_vague_orig

/-! ### 2. Original-chart `DesignPropertyP`, `SigmaConclusion`, local boundedness, and no-escape -/

private lemma spectralMeasureSrc_Ioi_uAiry_eq_zero {src : ShiftSource} {c τ : ℝ}
    (hc : 0 < c) (meas : SourceCrossingMeasure src (c / 12)) (hsupp : meas.ν (Ici τ)ᶜ = 0) :
    spectralMeasureSrc src c meas.ν (Ioi (uAiry c τ)) = 0 := by
  unfold spectralMeasureSrc
  rw [Measure.map_apply (continuous_uAiry c).measurable measurableSet_Ioi]
  refine withDensity_absolutelyContinuous _ _ ?_
  have hsub : uAiry c ⁻¹' Ioi (uAiry c τ) ⊆ Iio τ := fun t ht => by
    by_contra h
    exact absurd (uAiry_antitone hc (not_lt.1 h)) (not_le.2 ht)
  rw [compl_Ici] at hsupp
  exact le_antisymm
    ((Measure.restrict_le_self _).trans ((measure_mono hsub).trans (le_of_eq hsupp))) bot_le

/-- **`pmix:main` (3) / `sr:Sigma`, non-vacuity and full `SigmaConclusion` in the original chart**:
on a tail `j + N₀` of any near-optimal mixed crossing sequence, the original-chart spectral measures
`μ_j = spectralMeasureSrc M.toSource (c (j + N₀)) (ν (j + N₀))` satisfy `DesignPropertyP` for the
concrete Airy comb window class `designClass ∪ displacedClassX` (obtained by affine rebase transport
`wpush_eq_affine` of `src_designPropertyP` and `src_displacedPropertyP`), and therefore satisfy the
full `SigmaConclusion` (including `no_escape` for all design tests). -/
theorem mix_near_opt_sigma_orig (M : MixtureData) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) :
    ∃ N₀ : ℕ,
      let μ_tail := fun j => spectralMeasureSrc M.toSource (c (j + N₀)) (ν (j + N₀))
      DesignPropertyP μ_tail (designClass ∪ displacedClassX) ∧ SigmaConclusion μ_tail := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  obtain ⟨-, -, hu, -⟩ := mix_near_opt_gap_and_vague_orig M hc hη hν hτ_ge
  have hτ_pos : ∀ᶠ j in atTop, 0 < τ j := by
    filter_upwards [mix_gap_pos hc hη, hτ_ge] with j h1 h2; linarith
  have hν' : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (TStar (c j) - η j))ᶜ = 0 := by
    filter_upwards [hν, hτ_ge] with j ⟨meas, hm, hsupp⟩ hge
    exact ⟨meas, hm, measure_mono_null (compl_subset_compl.2 (Ici_subset_Ici.2 hge)) hsupp⟩
  obtain ⟨N₁, hlf⟩ := mix_near_opt_tail_lf M hc hη hν'
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hν.and ((hc.eventually_ge_atTop M.chargeBound).and hτ_pos))
  set N₀ := max N₁ N₂
  refine ⟨N₀, ?_⟩
  intro μ_tail
  have hex : ∀ j, ∃ meas : SourceCrossingMeasure M.toSource (c (j + N₀) / 12),
      ν (j + N₀) = meas.ν ∧ meas.ν (Ici (τ (j + N₀)))ᶜ = 0 := fun j =>
    (hN₂ (j + N₀) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))).1
  choose meas hmeas hsupp using hex
  have hcb : ∀ j, M.chargeBound ≤ c (j + N₀) := fun j =>
    (hN₂ (j + N₀) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))).2.1
  have hτp : ∀ j, 0 < τ (j + N₀) := fun j =>
    (hN₂ (j + N₀) (le_trans (le_max_right _ _) (Nat.le_add_left _ _))).2.2
  have hcN : Tendsto (fun j => c (j + N₀)) atTop atTop := hc.comp (tendsto_add_atTop_nat N₀)
  have hc'N : Tendsto (fun j => c (j + N₀) - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hcN
  let S_reb : SourceCrossingSequence C :=
    { c := fun j => c (j + N₀) - 12 * M.rmin
      τ := fun j => τ (j + N₀)
      meas := fun j => M.crossingRebaseAt (meas j)
      tendsto_c := hc'N
      c_pos := fun j => M.rebase_charge_pos (hcb j)
      shift_le := fun j => M.rebase_charge_ge hi₀ (hcb j)
      τ_pos := hτp
      gap := fun j => by have h := hsupp j; rwa [compl_Ici] at h }
  have hP_reb : DesignPropertyP S_reb.μS (designClass ∪ displacedClassX) :=
    designPropertyP_union (src_designPropertyP C S_reb) (src_displacedPropertyP C S_reb)
  set k : ℕ → ℝ := fun j =>
    (c (j + N₀)) ^ ((1 : ℝ) / 6) / (c (j + N₀) - 12 * M.rmin) ^ ((1 : ℝ) / 6)
  set δ : ℕ → ℝ := fun j => chartAffine (c (j + N₀)) (c (j + N₀) - 12 * M.rmin) 0
  have hk_pos : ∀ j, 0 < k j := fun j => by
    have hc'0 := M.rebase_charge_pos (hcb j)
    have hc0 : 0 < c (j + N₀) := by have := M.rmin_nonneg; linarith
    exact div_pos (Real.rpow_pos_of_pos hc0 _) (Real.rpow_pos_of_pos hc'0 _)
  have hk_lim : Tendsto k atTop (𝓝 1) := mix_sixth_ratio_tendsto_one hcN (12 * M.rmin)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := mix_chartAffine_zero_tendsto hcN M.rmin_nonneg
  have hμ_eq : ∀ j, μ_tail j =
      ENNReal.ofReal (k j) • (S_reb.μS j).map (chartAffine (c (j + N₀)) (c (j + N₀) - 12 * M.rmin)) := by
    intro j
    have hc'0 := M.rebase_charge_pos (hcb j)
    have hc0 : 0 < c (j + N₀) := by have := M.rmin_nonneg; linarith
    set W : ℝ → ℝ := fun t => 1 / (2 * π * M.toSource.cardyV (c (j + N₀) / 12) t)
    have hWm : Measurable W :=
      measurable_const.div (measurable_const.mul (M.toSource.continuous_cardyV _).measurable)
    dsimp [μ_tail]
    rw [hmeas j, spectralMeasureSrc_eq_wpush]
    have hreb_eq : S_reb.μS j =
        wpush (uAiry (c (j + N₀) - 12 * M.rmin)) (jAiry (c (j + N₀) - 12 * M.rmin)) W
          ((meas j).ν.restrict (Ioi 0)) := by
      change spectralMeasureSrc M.rebase.toSource (c (j + N₀) - 12 * M.rmin) (meas j).ν = _
      rw [spectralMeasureSrc_eq_wpush]
      congr 2; funext t; rw [M.rebase_charge, M.rebase_cardyV]
    rw [hreb_eq]
    exact wpush_eq_affine hc0 hc'0 W hWm _ (restrict_Ioi_Iic_null _)
  have hP_orig : DesignPropertyP μ_tail (designClass ∪ displacedClassX) := by
    intro D hD
    obtain ⟨T'⟩ := hP_reb D hD
    let l_inv : ℕ → ℝ → ℝ := fun j u => (k j)⁻¹ * (u - δ j)
    have hl_left : ∀ j s, l_inv j (chartAffine (c (j + N₀)) (c (j + N₀) - 12 * M.rmin) s) = s := by
      intro j s
      dsimp [l_inv]
      rw [chartAffine_eq]
      change (k j)⁻¹ * (k j * s + δ j - δ j) = s
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ (hk_pos j).ne']
    have hvol_eq : ∀ j, Integrable (fun u => (k j)⁻¹ * T'.Ψ j (l_inv j u)) ∧
        ∫ u, (k j)⁻¹ * T'.Ψ j (l_inv j u) = ∫ s, T'.Ψ j s := by
      intro j
      have hk0 := (hk_pos j).ne'
      have hki0 : (k j)⁻¹ ≠ 0 := inv_ne_zero hk0
      have hi1 : Integrable (fun v => (k j)⁻¹ * T'.Ψ j ((k j)⁻¹ * v)) :=
        ((T'.integrable_vol j).comp_mul_left' hki0).const_mul (k j)⁻¹
      have hi2 : Integrable (fun u => (k j)⁻¹ * T'.Ψ j (l_inv j u)) := by
        simpa only [l_inv] using hi1.comp_sub_right (δ j)
      refine ⟨hi2, ?_⟩
      have he1 : ∫ u, (k j)⁻¹ * T'.Ψ j (l_inv j u) =
          ∫ v, (k j)⁻¹ * T'.Ψ j ((k j)⁻¹ * v) := by
        simpa only [l_inv] using
          integral_sub_right_eq_self (fun v => (k j)⁻¹ * T'.Ψ j ((k j)⁻¹ * v)) (δ j)
      rw [he1, integral_const_mul, Measure.integral_comp_mul_left (T'.Ψ j) (a := (k j)⁻¹)]
      simp only [inv_inv, abs_of_pos (hk_pos j), smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
    have hmu_eq : ∀ j, Integrable (fun u => (k j)⁻¹ * T'.Ψ j (l_inv j u)) (μ_tail j) ∧
        ∫ u, (k j)⁻¹ * T'.Ψ j (l_inv j u) ∂(μ_tail j) = ∫ s, T'.Ψ j s ∂(S_reb.μS j) := by
      intro j
      have hcont : Continuous (fun u => (k j)⁻¹ * T'.Ψ j (l_inv j u)) :=
        continuous_const.mul ((T'.continuous j).comp (by dsimp [l_inv]; fun_prop))
      have hcomp : (fun u => (k j)⁻¹ * T'.Ψ j (l_inv j u)) ∘
          chartAffine (c (j + N₀)) (c (j + N₀) - 12 * M.rmin) =
          fun s => (k j)⁻¹ * T'.Ψ j s := by
        funext s; simp only [Function.comp_apply, hl_left]
      have himap : Integrable (fun u => (k j)⁻¹ * T'.Ψ j (l_inv j u))
          ((S_reb.μS j).map (chartAffine (c (j + N₀)) (c (j + N₀) - 12 * M.rmin))) := by
        rw [integrable_map_measure hcont.aestronglyMeasurable
          (continuous_chartAffine _ _).aemeasurable, hcomp]
        exact (T'.integrable_mu j).const_mul _
      rw [hμ_eq j]
      refine ⟨himap.smul_measure ENNReal.ofReal_ne_top, ?_⟩
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hk_pos j).le, smul_eq_mul,
        integral_map (continuous_chartAffine _ _).aemeasurable hcont.aestronglyMeasurable]
      simp only [hl_left, integral_const_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (hk_pos j).ne', one_mul]
    refine ⟨{
      Ψ := fun j u => (k j)⁻¹ * T'.Ψ j (l_inv j u)
      θ := fun j => chartAffine (c (j + N₀)) (c (j + N₀) - 12 * M.rmin) (T'.θ j)
      continuous := fun j =>
        continuous_const.mul ((T'.continuous j).comp (by dsimp [l_inv]; fun_prop))
      integrable_mu := fun j => (hmu_eq j).1
      integrable_vol := fun j => (hvol_eq j).1
      crossing := fun j => by rw [(hmu_eq j).2, (hvol_eq j).2, T'.crossing j]
      nonneg := fun j u hu => by
        refine mul_nonneg (inv_nonneg.2 (hk_pos j).le) (T'.nonneg j _ ?_)
        dsimp [l_inv]
        rw [chartAffine_eq] at hu
        change u ≤ k j * T'.θ j + δ j at hu
        rw [inv_mul_le_iff₀ (hk_pos j)]
        linarith
      theta_tendsto := by
        have h := (hk_lim.mul T'.theta_tendsto).add hδ_lim
        rw [one_mul, add_zero] at h
        refine h.congr fun j => ?_
        rw [chartAffine_eq]
      window_limit := by
        rw [Metric.tendstoLocallyUniformly_iff]
        intro ε hε x
        have hki_lim : Tendsto (fun j => (k j)⁻¹) atTop (𝓝 1) := by
          simpa using hk_lim.inv₀ one_ne_zero
        obtain ⟨η₁, hη₁, hWball⟩ :=
          Metric.continuousAt_iff.1 (D.continuous.continuousAt (x := x)) (ε / 6) (by positivity)
        set r := min (η₁ / 2) 1
        have hr : 0 < r := lt_min (half_pos hη₁) one_pos
        have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.1 T'.window_limit)
          (Icc (x - 2) (x + 2)) isCompact_Icc
        have hWu : ∀ᶠ j in atTop, ∀ s ∈ Icc (x - 2) (x + 2),
            |T'.Ψ j s - D.W s| < ε / 3 := by
          rw [Metric.tendstoUniformlyOn_iff] at hunif
          filter_upwards [hunif (ε / 3) (by positivity)] with j hj s hs
          simpa [Real.dist_eq, abs_sub_comm] using hj s hs
        obtain ⟨B, hB0, hWB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (x - 2) (x + 2), |D.W s| ≤ B := by
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn D.continuous.continuousOn
          exact ⟨max B 0, le_max_right _ _, fun s hs => by
            have := hB s hs; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩
        have hmin_k : 0 < min (1 / 2)
            (min (ε / (3 * (B + ε / 3 + 1))) (r / (2 * (|x| + 2)))) :=
          lt_min (by norm_num) (lt_min (by positivity) (by positivity))
        have hk_close : ∀ᶠ j in atTop, |(k j)⁻¹ - 1| < min (1 / 2)
            (min (ε / (3 * (B + ε / 3 + 1))) (r / (2 * (|x| + 2)))) :=
          (Metric.tendsto_nhds.1 hki_lim _ hmin_k).mono fun j h => by rwa [Real.dist_eq] at h
        have hδ_close : ∀ᶠ j in atTop, |δ j| < r / 3 :=
          (Metric.tendsto_nhds.1 hδ_lim (r / 3) (by positivity)).mono fun j h => by
            rwa [Real.dist_eq, sub_zero] at h
        refine ⟨Ioo (x - r) (x + r), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
        filter_upwards [hWu, hk_close, hδ_close] with j hWuj hkj hδj y hy
        have hy_abs : |y - x| < r := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hy_bound : |y| ≤ |x| + 1 := by
          have := abs_add_le (y - x) x
          rw [sub_add_cancel] at this
          have hr1 : r ≤ 1 := min_le_right _ _
          linarith
        have hki_le : (k j)⁻¹ ≤ 3 / 2 := by
          have h1 : |(k j)⁻¹ - 1| < 1 / 2 := lt_of_lt_of_le hkj (min_le_left _ _)
          linarith [(abs_lt.1 h1).2]
        have hki_x : |(k j)⁻¹ - 1| * |y| < r / 2 := by
          have h1 : |(k j)⁻¹ - 1| < r / (2 * (|x| + 2)) :=
            lt_of_lt_of_le hkj ((min_le_right _ _).trans (min_le_right _ _))
          calc |(k j)⁻¹ - 1| * |y| ≤ |(k j)⁻¹ - 1| * (|x| + 1) :=
                mul_le_mul_of_nonneg_left hy_bound (abs_nonneg _)
            _ < (r / (2 * (|x| + 2))) * (|x| + 2) :=
                mul_lt_mul' h1.le (by linarith) (by positivity) (by positivity)
            _ = r / 2 := by field_simp
        have hdist_linv : |l_inv j y - y| < r := by
          have eq1 : l_inv j y - y = ((k j)⁻¹ - 1) * y - (k j)⁻¹ * δ j := by dsimp [l_inv]; ring
          rw [eq1]
          have h1 := abs_sub (((k j)⁻¹ - 1) * y) ((k j)⁻¹ * δ j)
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hk_pos j))] at h1
          have h2 : (k j)⁻¹ * |δ j| ≤ (3 / 2) * (r / 3) :=
            mul_le_mul hki_le hδj.le (abs_nonneg _) (by norm_num)
          linarith
        have hlinv_Icc : l_inv j y ∈ Icc (x - 2) (x + 2) := by
          have h1 := abs_add_le (l_inv j y - y) (y - x)
          rw [sub_add_sub_cancel] at h1
          have hr1 : r ≤ 1 := min_le_right _ _
          have h2 : |l_inv j y - x| < 2 := by linarith
          exact ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
        have hr2 : r ≤ η₁ / 2 := min_le_left _ _
        have hlinv_x : dist (l_inv j y) x < η₁ := by
          rw [Real.dist_eq]
          have h1 := abs_add_le (l_inv j y - y) (y - x)
          rw [sub_add_sub_cancel] at h1
          linarith
        have hy_x : dist y x < η₁ := by rw [Real.dist_eq]; linarith
        have hΨ_near := hWuj (l_inv j y) hlinv_Icc
        have hΨ_bound : |T'.Ψ j (l_inv j y)| ≤ B + ε / 3 := by
          have := abs_add_le (T'.Ψ j (l_inv j y) - D.W (l_inv j y)) (D.W (l_inv j y))
          rw [sub_add_cancel] at this
          linarith [hWB (l_inv j y) hlinv_Icc]
        have hscale_err : |((k j)⁻¹ - 1) * T'.Ψ j (l_inv j y)| < ε / 3 := by
          rw [abs_mul]
          have h1 : |(k j)⁻¹ - 1| < ε / (3 * (B + ε / 3 + 1)) :=
            lt_of_lt_of_le hkj ((min_le_right _ _).trans (min_le_left _ _))
          calc |(k j)⁻¹ - 1| * |T'.Ψ j (l_inv j y)|
              ≤ |(k j)⁻¹ - 1| * (B + ε / 3) :=
                mul_le_mul_of_nonneg_left hΨ_bound (abs_nonneg _)
            _ < (ε / (3 * (B + ε / 3 + 1))) * (B + ε / 3 + 1) :=
                mul_lt_mul' h1.le (by linarith) (by positivity) (by positivity)
            _ = ε / 3 := by field_simp
        have hW1 : |D.W (l_inv j y) - D.W x| < ε / 6 := by
          simpa [Real.dist_eq] using hWball hlinv_x
        have hW2 : |D.W y - D.W x| < ε / 6 := by
          simpa [Real.dist_eq] using hWball hy_x
        have hW_err : |D.W (l_inv j y) - D.W y| < ε / 3 := by
          have := abs_sub_le (D.W (l_inv j y)) (D.W x) (D.W y)
          rw [abs_sub_comm (D.W x) (D.W y)] at this
          linarith
        rw [Real.dist_eq]
        have eq2 : D.W y - (k j)⁻¹ * T'.Ψ j (l_inv j y) =
            (D.W y - D.W (l_inv j y)) + (D.W (l_inv j y) - T'.Ψ j (l_inv j y)) -
              ((k j)⁻¹ - 1) * T'.Ψ j (l_inv j y) := by ring
        rw [eq2]
        have ht1 := abs_sub ((D.W y - D.W (l_inv j y)) + (D.W (l_inv j y) - T'.Ψ j (l_inv j y)))
          (((k j)⁻¹ - 1) * T'.Ψ j (l_inv j y))
        have ht2 := abs_add_le (D.W y - D.W (l_inv j y)) (D.W (l_inv j y) - T'.Ψ j (l_inv j y))
        rw [abs_sub_comm (D.W y) (D.W (l_inv j y)),
          abs_sub_comm (D.W (l_inv j y)) (T'.Ψ j (l_inv j y))] at ht2
        linarith
      limsup_le := fun ε hε => by
        filter_upwards [T'.limsup_le ε hε] with j hj
        rwa [(hvol_eq j).2] }⟩
  let S_orig : SpectralData :=
    { μ := μ_tail
      s := fun j => uAiry (c (j + N₀)) (τ (j + N₀))
      locFin := fun j => hlf (j + N₀) (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
      supp := fun j => by
        have hc0 : 0 < c (j + N₀) := by
          have := M.rebase_charge_pos (hcb j); have := M.rmin_nonneg; linarith
        dsimp [μ_tail]
        rw [hmeas j]
        exact spectralMeasureSrc_Ioi_uAiry_eq_zero hc0 (meas j) (hsupp j)
      gap := fun δ hδ =>
        (tendsto_add_atTop_nat N₀).eventually
          (hu.eventually (Iic_mem_nhds (by linarith : airyZero 1 < airyZero 1 + δ))) }
  exact ⟨hP_orig, theorem_Sigma S_orig hP_orig
    (SameSiteFamily.mono subset_union_left (sameSiteFamily_designClass designTailBounds).some)
    (DisplacedFamily.mono (displacedClass_subset.trans subset_union_right) displacedFamily)
    farFamily⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_near_opt_sigma_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_near_opt_sigma_orig

/-- **`pmix:main` (3), local boundedness of the original-chart spectral measures** along any
near-optimal mixed crossing sequence. -/
theorem mix_near_opt_locallyBounded_orig (M : MixtureData) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) :
    LocallyBounded (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) := by
  obtain ⟨N₀, -, hSig⟩ := mix_near_opt_sigma_orig M hc hη hν hτ_ge
  intro K hK
  obtain ⟨B, hB⟩ := hSig.1 K hK
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hB
  refine ⟨B, eventually_atTop.2 ⟨M₀ + N₀, fun m hm => ?_⟩⟩
  have h := hM₀ (m - N₀) (by omega)
  have hm_eq : m - N₀ + N₀ = m := by omega
  simpa only [hm_eq] using h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_near_opt_locallyBounded_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_near_opt_locallyBounded_orig

/-- **`pmix:main` (3), no escaping positive pairing mass in the original chart** (`sr:Sigma`, Step 7b):
for every near-optimal mixed crossing sequence (`τ_j ≥ T_*(c_j) - o(c_j^{1/3})`), every window `D`,
every `T : DesignTest μ D` on the original-chart spectral measures
`μ_j = spectralMeasureSrc M.toSource c_j ν_j`, and every `ε > 0`, there is `R₀` such that for all
`R ≥ R₀`, eventually `∫_{u < -R} T.Ψ_j(u) dμ_j(u) ≤ ε`. -/
theorem mix_near_opt_no_escape_orig (M : MixtureData) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j)
    {D : Window} (T : DesignTest (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
      ∫ u in Iio (-R), T.Ψ j u ∂(spectralMeasureSrc M.toSource (c j) (ν j)) ≤ ε := by
  obtain ⟨N₀, -, hSig⟩ := mix_near_opt_sigma_orig M hc hη hν hτ_ge
  let TS : DesignTest (fun j => spectralMeasureSrc M.toSource (c (j + N₀)) (ν (j + N₀))) D :=
    { Ψ := fun j => T.Ψ (j + N₀)
      θ := fun j => T.θ (j + N₀)
      continuous := fun j => T.continuous (j + N₀)
      integrable_mu := fun j => T.integrable_mu (j + N₀)
      integrable_vol := fun j => T.integrable_vol (j + N₀)
      crossing := fun j => T.crossing (j + N₀)
      nonneg := fun j => T.nonneg (j + N₀)
      theta_tendsto := T.theta_tendsto.comp (tendsto_add_atTop_nat N₀)
      window_limit := Metric.tendstoLocallyUniformly_iff.2 fun η' hη' x => by
        obtain ⟨t, ht, h⟩ := Metric.tendstoLocallyUniformly_iff.1 T.window_limit η' hη' x
        exact ⟨t, ht, (tendsto_add_atTop_nat N₀).eventually h⟩
      limsup_le := fun δ hδ => (tendsto_add_atTop_nat N₀).eventually (T.limsup_le δ hδ) }
  obtain ⟨R₀, hR₀⟩ := hSig.2.2.2.2 D TS ε hε
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hR₀ R hR)
  refine eventually_atTop.2 ⟨M₀ + N₀, fun m hm => ?_⟩
  have h := hM₀ (m - N₀) (by omega)
  have hm_eq : m - N₀ + N₀ = m := by omega
  dsimp only [TS] at h
  rwa [hm_eq] at h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_near_opt_no_escape_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_near_opt_no_escape_orig

/-- **`pmix:main` (3), attaining-sequence original-chart Airy vague limit and no-escape corollary**
(`τ_j = M.toSource.T_V (c_j)`): along any sequence `c_j → ∞` of mixed crossing measures `ν_j`
attaining `T_mix(c_j)` (carried by `[T_mix(c_j), ∞)`), the lower bound `T_*(c_j) - D_m ≤ T_mix(c_j)`
from `M.pmix_o1_mixture` discharges `τ_j ≥ T_*(c_j) - o(c_j^{1/3})` automatically, giving
`(T_mix(c_j) - T_*(c_j)) / c_j^{1/3} → 0`, `u_{c_j}(T_mix(c_j)) → a_1`, vague convergence
`μ_{ν_j} → μ_A` in the original chart, local boundedness, and no escaping positive pairing mass
for every `DesignTest`. -/
theorem mix_attaining_vague_and_no_escape_orig (M : MixtureData) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c j)))ᶜ = 0) :
    Tendsto (fun j => (M.toSource.T_V (c j) - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
    Tendsto (fun j => uAiry (c j) (M.toSource.T_V (c j))) atTop (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) airyMeasure ∧
    LocallyBounded (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) ∧
    ∀ {D : Window} (T : DesignTest (fun j => spectralMeasureSrc M.toSource (c j) (ν j)) D)
      {ε : ℝ}, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
        ∫ u in Iio (-R), T.Ψ j u ∂(spectralMeasureSrc M.toSource (c j) (ν j)) ≤ ε := by
  obtain ⟨c₁, Dm, _, _, _, ho1⟩ := M.pmix_o1_mixture
  have hc13 : Tendsto (fun j => (c j) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hη : Tendsto (fun j => Dm / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc13
  have hge : ∀ᶠ j in atTop, TStar (c j) - Dm ≤ M.toSource.T_V (c j) := by
    filter_upwards [hc.eventually_ge_atTop c₁] with j hj
    exact (ho1 hj).1.trans (ho1 hj).2.1
  obtain ⟨-, h1, h2, h3⟩ := mix_near_opt_gap_and_vague_orig M hc hη hν hge
  exact ⟨h1, h2, h3, mix_near_opt_locallyBounded_orig M hc hη hν hge,
    fun {_} T {_} hε => mix_near_opt_no_escape_orig M hc hη hν hge T hε⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_attaining_vague_and_no_escape_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_attaining_vague_and_no_escape_orig

/-! ### 3. Complete `dsl:one-level-clusters` for positive finite mixtures in the original parameter -/

private lemma rebase_isSourceWeakExtremal_iff (M : MixtureData) (c : ℝ) (g : ℝ → ℝ) :
    IsSourceWeakExtremal M.rebase.toSource (c - 12 * M.rmin) g ↔
      IsSourceWeakExtremal M.toSource c g := by
  unfold IsSourceWeakExtremal
  rw [M.rebase_charge c, M.rebase_testClass_iff, M.rebase_cardyNorm, M.rebase_gVac, M.rebase_T_V]

/-- **Complete Theorem E'-C (`dsl:one-level-clusters`) for every positive finite mixture `M`**
(`dual_spectrum_limit.tex` lines 419–438, `pmix:main` (3)), in the original parameter `c = n` and
original chart `u_n = uAiry c`, with un-rebased amplitude `A_orig(ξ_*) = M.toSource.ampl xiStar` and
bounded offset `b_n = T_mix(n) - T_*(n)`. Note: the simple/double zero multiplicities (`1` at
`t_1^*` and `2` at `t_2^*, ..., t_K^*`) are analytic orders of the holomorphic Langer-chart profile
`psiTildeSrc M.rebase.toSource (c_n - 12 r_min) g` at `chartUT (c_n - 12 r_min) (tStar k n)`
(`dual_spectrum.tex` line 190), not orders of `g` directly on `ℝ`. -/
theorem mix_one_level_clusters (M : MixtureData) (K : ℕ) (hK : 1 ≤ K) {R : ℝ}
    (hlo : |airyZero K| < R) (hhi : R < |airyZero (K + 1)|)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ k : Fin K, Tendsto (fun n => uAiry (c n) (tStar k n)) atTop (𝓝 (airyNode k.1)) ∧
        Tendsto (fun n => (tStar k n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
          (𝓝 ((|airyNode k.1| / |airyZero 1|) * Aopt))) ∧
      (∀ hK₂ : 2 ≤ K,
        Tendsto (fun n => (tStar ⟨1, hK₂⟩ n - tStar ⟨0, hK⟩ n) / (c n) ^ ((1 : ℝ) / 3))
          atTop (𝓝 ((|airyNode 1| / |airyZero 1| - 1) * Aopt))) ∧
      (∀ᶠ n in atTop, StrictMono (fun k => tStar k n) ∧ tStar ⟨0, hK⟩ n = M.toSource.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R)) ∧
      (∀ᶠ n in atTop, ∀ g : ℝ → ℝ, IsSourceWeakExtremal M.toSource (c n) g →
        ∀ k : Fin K, g (tStar k n) = 0 ∧
          analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) g)
            (chartUT (c n - 12 * M.rmin) (tStar k n) : ℂ) = if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
        m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n) t| ≤ R} =
          Set.range (fun k => tStar k n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 → ∀ k : Fin K,
          |spectralWeightSrc M.toSource (c n) (tStar k n) * (m.ν {tStar k n}).toReal -
            airyNodeWeight k.1| ≤ ε) ∧
      (∀ (k : Fin K) (hk₁ : 1 ≤ k.1) (hk₂ : k.1 + 1 < K),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
          m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
          |(m.ν {tStar k n}).toReal /
              (2 * Real.pi * M.toSource.cardyV (c n / 12) (tStar k n) *
                ((tStar ⟨k.1 + 1, hk₂⟩ n - tStar ⟨k.1 - 1, by omega⟩ n) / 2)) -
            airyNodeWeight k.1 / ((|airyNode (k.1 + 1)| - |airyNode (k.1 - 1)|) / 2)| ≤ ε) ∧
      (let amp := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
        M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)
      (∃ D : ℝ, ∀ᶠ n in atTop, |M.toSource.T_V (c n) - TStar (c n)| ≤ D) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        let b := M.toSource.T_V (c n) - TStar (c n)
        |(m.ν {tStar ⟨0, hK⟩ n}).toReal /
            (amp * airyNodeWeight 0 * (c n) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * b)) - 1| ≤ ε) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  set C := M.rebase.commonSource hi₀
  have hβ : 0 < betaTip := betaTip_pos
  have hΔ0 : 0 ≤ 12 * M.rmin := by linarith [M.rmin_nonneg]
  set Rm : ℝ := (|airyZero K| + R) / 2
  set Rp : ℝ := (R + |airyZero (K + 1)|) / 2
  have hRm1 : |airyZero K| < Rm := by dsimp [Rm]; linarith
  have hRm2 : Rm < R := by dsimp [Rm]; linarith
  have hRp1 : R < Rp := by dsimp [Rp]; linarith
  have hRp2 : Rp < |airyZero (K + 1)| := by dsimp [Rp]; linarith
  have hc' : Tendsto (fun n => c n - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  obtain ⟨tm, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8⟩ :=
    src_one_level_clusters C K hK hRm1 (hRm2.trans hhi) hc'
  obtain ⟨tp, -, -, hp3, -, hp5, -, -, -⟩ :=
    src_one_level_clusters C K hK (hRm1.trans (hRm2.trans hRp1)) hRp2 hc'
  have hcpow : Tendsto (fun n => c n ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hc'pow : Tendsto (fun n => (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc'
  have hεT : Tendsto (fun n => betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp hc)
  have hδ : 0 < min (R - Rm) (Rp - R) := lt_min (by linarith) (by linarith)
  have hev : ∀ᶠ n in atTop, 2 * (12 * M.rmin) ≤ c n ∧ 1 ≤ c n - 12 * M.rmin ∧
      Rp / betaTip ≤ (c n - 12 * M.rmin) ^ ((2 : ℝ) / 3) ∧ Rp / betaTip ≤ c n ^ ((2 : ℝ) / 3) ∧
      betaTip * (12 * M.rmin) * (8 * xiStar + 6) / c n ^ ((1 : ℝ) / 3) < min (R - Rm) (Rp - R) := by
    filter_upwards [hc.eventually_ge_atTop (2 * (12 * M.rmin)),
      hc'.eventually_ge_atTop 1, hc'pow.eventually_ge_atTop (Rp / betaTip),
      hcpow.eventually_ge_atTop (Rp / betaTip), hεT.eventually (gt_mem_nhds hδ)] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hT1 : ∀ᶠ n in atTop, ∀ t : ℝ, |uAiry (c n - 12 * M.rmin) t| ≤ Rm → |uAiry (c n) t| ≤ R := by
    filter_upwards [hev] with n hn t ht
    have hd := uAiry_sub_small hΔ0 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 t (Or.inr (ht.trans (by linarith)))
    have h2 := abs_sub_abs_le_abs_sub (uAiry (c n) t) (uAiry (c n - 12 * M.rmin) t)
    linarith [min_le_left (R - Rm) (Rp - R), hn.2.2.2.2]
  have hT2 : ∀ᶠ n in atTop, ∀ t : ℝ, |uAiry (c n) t| ≤ R → |uAiry (c n - 12 * M.rmin) t| ≤ Rp := by
    filter_upwards [hev] with n hn t ht
    have hd := uAiry_sub_small hΔ0 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 t (Or.inl (ht.trans (by linarith)))
    have h2 := abs_sub_abs_le_abs_sub (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t)
    rw [abs_sub_comm (uAiry (c n - 12 * M.rmin) t) (uAiry (c n) t)] at h2
    linarith [min_le_right (R - Rm) (Rp - R), hn.2.2.2.2]
  have hTc : ∀ n, C.src.T_V (c n - 12 * M.rmin) = M.toSource.T_V (c n) := fun n => M.rebase_T_V (c n)
  have hRmRp : Rm ≤ Rp := by linarith
  have hqinv : Tendsto (fun n => (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹) atTop (𝓝 1) := by
    simpa using (mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 6)).inv₀ one_ne_zero
  refine ⟨tm, fun k => ?_, fun hK₂ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(mix_uAiry_rebase_tendsto_iff M hc (airyNode k.1)).1 (hm1 k).1,
      (mix_rebase_position_tendsto_iff M hc _).1 (hm1 k).2⟩
  · have hrat := mix_scale_ratio_rpow_tendsto_one hc (12 * M.rmin) ((1 : ℝ) / 3)
    have h := (hm2 hK₂).mul hrat
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hc.eventually_gt_atTop 0, hc'.eventually_gt_atTop 0] with n h0 h0'
    rw [Real.div_rpow h0'.le h0.le]
    have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0 _
    have hp' : 0 < (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h0' _
    field_simp [hp.ne', hp'.ne']
  · filter_upwards [hm3, hT1] with n hn hT
    exact ⟨hn.1, hn.2.1.trans (hTc n), fun k => ⟨(hn.2.2 k).1, hT (tm k n) (hn.2.2 k).2⟩⟩
  · filter_upwards [hm4] with n hn g hg k
    exact hn g ((rebase_isSourceWeakExtremal_iff M (c n) g).2 hg) k
  · filter_upwards [hm5, hp5, hm3, hp3, hT1, hT2] with n Sl Sh hm3n hp3n hT1n hT2n m hm
    have hm' : (M.crossingRebaseAt m).ν (Ici (C.src.T_V (c n - 12 * M.rmin)))ᶜ = 0 := by
      rw [hTc n]; exact hm
    obtain ⟨hatoms, Al⟩ := Sl (M.crossingRebaseAt m) hm'
    obtain ⟨-, Ah⟩ := Sh (M.crossingRebaseAt m) hm'
    rw [hTc n] at Al Ah
    change m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n - 12 * M.rmin) t| ≤ Rm} =
      Set.range (fun k => tm k n) at Al
    change m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n - 12 * M.rmin) t| ≤ Rp} =
      Set.range (fun k => tp k n) at Ah
    have hsub : Set.range (fun k => tm k n) ⊆ Set.range (fun k => tp k n) := by
      rw [← Al, ← Ah]; exact fun x hx => ⟨hx.1, hx.2.1, le_trans hx.2.2 hRmRp⟩
    have hcard : (Set.range (fun k => tp k n)).ncard ≤ (Set.range (fun k => tm k n)).ncard := by
      rw [Set.ncard_range_of_injective hp3n.1.injective, Set.ncard_range_of_injective hm3n.1.injective]
    have hEq : Set.range (fun k => tm k n) = Set.range (fun k => tp k n) :=
      Set.eq_of_subset_of_ncard_le hsub hcard (Set.finite_range _)
    refine ⟨hatoms, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
    · have hx2 : x ∈ m.ν.support ∩
          {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n - 12 * M.rmin) t| ≤ Rp} :=
        ⟨hx.1, hx.2.1, hT2n x hx.2.2⟩
      rw [Ah, ← hEq] at hx2; exact hx2
    · rw [← Al] at hx; exact ⟨hx.1, hx.2.1, hT1n x hx.2.2⟩
  · intro ε hε
    have hq_all : ∀ᶠ n in atTop, ∀ k : Fin K,
        |(((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ - 1| ≤
          min 1 (ε / (4 * (|airyNodeWeight k.1| + 1))) := by
      rw [eventually_all]
      intro k
      have hηk : 0 < min 1 (ε / (4 * (|airyNodeWeight k.1| + 1))) :=
        lt_min one_pos (by positivity)
      exact (Metric.tendsto_nhds.1 hqinv _ hηk).mono fun n h => by
        rw [Real.dist_eq] at h; exact h.le
    filter_upwards [hm6 (ε / 4) (by positivity), hq_all, hev] with n h6 hq hvn m hm k
    have hm' : (M.crossingRebaseAt m).ν (Ici (C.src.T_V (c n - 12 * M.rmin)))ᶜ = 0 := by
      rw [hTc n]; exact hm
    have hx := h6 (M.crossingRebaseAt m) hm' k
    have hc'0 : 0 < c n - 12 * M.rmin := by linarith [hvn.2.1]
    have hc0 : 0 < c n := by linarith [hvn.2.1, hΔ0]
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) (tm k n) =
        M.toSource.cardyV (c n / 12) (tm k n) := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
      rw [M.rebase_charge, M.rebase_cardyV]
    have hJ : jAiry (c n) (tm k n) =
        jAiry (c n - 12 * M.rmin) (tm k n) * ((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6) :=
      jAiry_eq_mul_ratio hc'0 hc0 _
    have hprod : spectralWeightSrc M.toSource (c n) (tm k n) * (m.ν {tm k n}).toReal =
        (spectralWeightSrc C.src (c n - 12 * M.rmin) (tm k n) * (m.ν {tm k n}).toReal) *
          (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
      unfold spectralWeightSrc
      rw [hV, hJ]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hprod]
    exact ratio_uniform_bound hε hx (hq k)
  · intro k hk₁ hk₂ ε hε
    filter_upwards [hm7 k hk₁ hk₂ ε hε] with n h7 m hm
    have hm' : (M.crossingRebaseAt m).ν (Ici (C.src.T_V (c n - 12 * M.rmin)))ᶜ = 0 := by
      rw [hTc n]; exact hm
    have hx := h7 (M.crossingRebaseAt m) hm'
    have hV : C.src.cardyV ((c n - 12 * M.rmin) / 12) (tm k n) =
        M.toSource.cardyV (c n / 12) (tm k n) := by
      change M.rebase.toSource.cardyV ((c n - 12 * M.rmin) / 12) _ = _
      rw [M.rebase_charge, M.rebase_cardyV]
    rwa [hV] at hx
  · dsimp only
    obtain ⟨c₁, Dm, Dp, _, _, ho1⟩ := M.pmix_o1_mixture
    refine ⟨⟨max Dm Dp, (hc.eventually_ge_atTop c₁).mono fun n hn => ?_⟩, fun ε hε => ?_⟩
    · obtain ⟨_, h2, h3⟩ := ho1 hn
      rw [abs_le]
      constructor <;> linarith [le_max_left Dm Dp, le_max_right Dm Dp]
    · have hη1 : 0 < min 1 (ε / (4 * (|(1 : ℝ)| + 1))) := lt_min one_pos (by positivity)
      have hqev := (Metric.tendsto_nhds.1 hqinv _ hη1).mono fun n h => by
        rw [Real.dist_eq] at h; exact h.le
      filter_upwards [hm8.2 (ε / 4) (by positivity), hqev, hev] with n h8 hqn hvn m hm
      have hm' : (M.crossingRebaseAt m).ν (Ici (C.src.T_V (c n - 12 * M.rmin)))ᶜ = 0 := by
        rw [hTc n]; exact hm
      have hx := h8 (M.crossingRebaseAt m) hm'
      dsimp only at hx ⊢
      have hc'0 : 0 < c n - 12 * M.rmin := by linarith [hvn.2.1]
      have hc0 : 0 < c n := by linarith [hvn.2.1, hΔ0]
      set ao := (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.toSource.w - 1) *
        M.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * airyNodeWeight 0
      set ar := (2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) *
        C.src.ampl xiStar / (Real.sqrt 3 * betaTip)) * airyNodeWeight 0
      have hr_amp : ar = Real.exp (4 * π * M.rmin * xiStar) * ao := by
        dsimp [ao, ar]
        change (2 * Real.sqrt xiStar * (2 * xiStar) ^ (M.rebase.toSource.w - 1) *
          M.rebase.toSource.ampl xiStar / (Real.sqrt 3 * betaTip)) * airyNodeWeight 0 = _
        rw [M.rebase_toSource_w, MixtureData.rebase_ampl, show M.toSource.w = M.w from rfl]
        ring
      have hden := edAsym_den_eq M.rmin (c n) (M.toSource.T_V (c n)) ao ar hc0 hc'0 hr_amp
      rw [hTc n] at hx
      have hprod : (m.ν {tm ⟨0, hK⟩ n}).toReal /
          (ao * (c n) ^ (-(1 / 6 : ℝ)) *
            Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * c n +
              (2 * Real.pi * |airyZero 1| / (3 * betaTip)) * (c n) ^ ((1 : ℝ) / 3) +
              (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n)))) =
          ((m.ν {tm ⟨0, hK⟩ n}).toReal /
            (ar * (c n - 12 * M.rmin) ^ (-(1 / 6 : ℝ)) *
              Real.exp ((2 / 3 : ℝ) * Real.arsinh 1 * (c n - 12 * M.rmin) +
                (2 * Real.pi * |airyZero 1| / (3 * betaTip)) *
                  (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) +
                (Real.pi / xiStar) * (M.toSource.T_V (c n) - TStar (c n - 12 * M.rmin))))) *
            (((c n - 12 * M.rmin) / c n) ^ ((1 : ℝ) / 6))⁻¹ := by
        rw [hden]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      dsimp only [ao] at hprod
      rw [hprod]
      exact ratio_uniform_bound hε hx hqn

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_one_level_clusters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_one_level_clusters

end FormalResearch.ModularBootstrap.Mixtures
