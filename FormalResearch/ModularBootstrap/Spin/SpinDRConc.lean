module

public import FormalResearch.ModularBootstrap.Spin.SpinDAssembly
public import FormalResearch.ModularBootstrap.Duality.Primal.OneLevelMass
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedFinal

/-!
# Concentration clause of Corollary SD-R (`sd:R`, `spinning_dual.tex`)

`spinDR` (in `Spin/SpinDAssembly`) proves the Airy law of the dimension marginals. This module adds the
second half of `sd:R`: with `η_j = T_V(c'_j) - τ_j`, the normalised first Airy cluster of the marginal has
mean absolute displacement `O(η_j)` from `T_V(c'_j)`, and each later fixed cluster has mean squared
displacement `O(c'_j^{1/3} η_j)` from the common real thermal node `t^*_{k,c'_j}`.

## Dictionary with the TeX

* `c'_j = c_j - 1` is `S.c j - 1` (`SpinMarginalData.cp`); the marginal `ν_j^{rad}` is `S.rad j`
  (`SpinCrossingMeasureOn.toRadAdmissible`, a Virasoro `AdmissibleCrossingMeasure` carried by `[τ_j, ∞)`).
* `η_j = T_V(c'_j) - τ_j` is `SpinMarginalData.eta`. `eta_nonneg` (maximality of `T_V`, through
  `le_constrainedThreshold_of_crossingMeasure` at the empty prescribed set) and `eta_littleO`
  (`η_j = o(c_j'^{1/3})` from (Gap) and `virasoro_corollary_E1_unconditional`) are the first sentence of
  the TeX concentration proof.
* The measure `μ_j` of `dsl:hb-mass` is the weighted measure `spectralWeight · ν_j^{rad}` on `t > 0`
  (whose push-forward by `u` is `spectralMeasure`). The `k`-th Airy window is
  `W = {t > 0 : |u(t) - a_{k+1}| ≤ r}` (`clusterWindow`, with the node `airyNode k = a_{k+1}`,
  `airyNode 0 = a_1`), its normalised mass is `clusterMass` (the `spectralMeasure` of
  `[a_{k+1} - r, a_{k+1} + r]`), and `clusterMean f = ∫_W f dμ_j / μ_j(W)`.
  The window radius satisfies `2 r ≤ |a_i - a_{k+1}|` for all `i ≠ k` (the window contains one node, the
  endpoints avoid the nodes; this is the hypothesis of `vague_node_mass`).
* First cluster: `first_cluster`, `clusterMean |t - T_V| ≤ C η_j`, with the normalised mass
  `≥ m > 0` eventually (it tends to `Ai'(a_1)^{-2}`, `vague_node_mass`).
* Later clusters: `later_cluster`, for every `k ≥ 1`: there is a sequence `tStar` (depending only on `c`,
  not on the measures, the radius or `η`), which is the common node `t^*_{k,c'_j}` of
  `one_level_clusters` (`u(tStar) → a_{k+1}`; every weak extremal vanishes to order 2 there), with
  `clusterMean (t - tStar)^2 ≤ C c'^{1/3} η_j`. The centre cannot be replaced by the leading Airy
  position (the error is `o(c'^{1/3})`).
* Rates: `first_cluster_log`, `later_cluster_log` replace `η_j` by `log c'_j`, from the hypothesis
  `τ_j ≥ T_*(c'_j) - C_- log c'_j` (`LogGap`), which `Spin/SpinDRConcRates` obtains from Theorem S4 at
  the continuous-spin optimum. The root-mean-square displacement of a later cluster is the square root of
  the second-moment bound, `O(c'^{1/6} √(log c'))`.

The proofs use `hb_mass_second_moment` with `HermiteBiehlerData.airy` and the empty prescribed set directly,
as `one_level_near_opt_first_moment` does, so the hand-over from `ShellHBData.airy` is not needed.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Duality FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.ConcreteBootstrap FormalResearch.SignUncertainty
  FormalResearch.ArgPrinciple
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Upper.Assembly
  FormalResearch.ModularBootstrap.Upper.Ramped

/-! ### 1. Cluster windows, masses and means -/

/-- The window `{t > 0 : |u(t) - z| ≤ r}` around the Airy node `z`. -/
def clusterWindow (c z r : ℝ) : Set ℝ := {t ∈ Ioi (0 : ℝ) | |uAiry c t - z| ≤ r}

/-- The mass of the window: `μ_S([z - r, z + r])` for the Virasoro spectral measure of `ν`. -/
noncomputable def clusterMass (c : ℝ) (ν : Measure ℝ) (z r : ℝ) : ℝ :=
  (spectralMeasure virasoroProblem c ν (Icc (z - r) (z + r))).toReal

/-- `∫_W f dμ`, the `f`-moment of the weighted measure `spectralWeight · ν` on the window. -/
noncomputable def clusterMoment (c : ℝ) (ν : Measure ℝ) (z r : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in clusterWindow c z r, f t * spectralWeight virasoroProblem c t ∂ν

/-- The normalised `f`-mean over the window (`∫_W f dμ / μ(W)`). -/
noncomputable def clusterMean (c : ℝ) (ν : Measure ℝ) (z r : ℝ) (f : ℝ → ℝ) : ℝ :=
  clusterMoment c ν z r f / clusterMass c ν z r

lemma clusterWindow_eq (c z r : ℝ) :
    clusterWindow c z r = uAiry c ⁻¹' Icc (z - r) (z + r) ∩ Ioi 0 := by
  ext t
  simp only [clusterWindow, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, mem_Ioi, abs_le]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h0⟩
  · rintro ⟨⟨h1, h2⟩, h0⟩; exact ⟨h0, by linarith, by linarith⟩

lemma measurableSet_clusterWindow (c z r : ℝ) : MeasurableSet (clusterWindow c z r) := by
  rw [clusterWindow_eq]
  exact ((continuous_uAiry c).measurable measurableSet_Icc).inter measurableSet_Ioi

/-- If the window has finite spectral mass, the weight is integrable on it and its integral is
`clusterMass`. -/
lemma clusterWindow_weight {c : ℝ} (hc : 0 < c) (ha : virasoroProblem.totalShift ≤ c / 12)
    (ν : Measure ℝ) (z r : ℝ)
    (hfin : spectralMeasure virasoroProblem c ν (Icc (z - r) (z + r)) ≠ ⊤) :
    IntegrableOn (spectralWeight virasoroProblem c) (clusterWindow c z r) ν ∧
      ∫ t in clusterWindow c z r, spectralWeight virasoroProblem c t ∂ν = clusterMass c ν z r := by
  have hmeas := measurableSet_clusterWindow c z r
  have hnn : ∀ t ∈ clusterWindow c z r, 0 ≤ spectralWeight virasoroProblem c t :=
    fun t ht => (spectralWeight_pos hc ha ht.1).le
  have hnn' : 0 ≤ᵐ[ν.restrict (clusterWindow c z r)] spectralWeight virasoroProblem c :=
    (ae_restrict_iff' hmeas).2 (Eventually.of_forall hnn)
  have hl : ∫⁻ t in clusterWindow c z r, ENNReal.ofReal (spectralWeight virasoroProblem c t) ∂ν =
      spectralMeasure virasoroProblem c ν (Icc (z - r) (z + r)) := by
    rw [spectralMeasure_apply virasoroProblem c ν measurableSet_Icc, clusterWindow_eq]; rfl
  have hint : IntegrableOn (spectralWeight virasoroProblem c) (clusterWindow c z r) ν :=
    ⟨(measurable_spectralWeight virasoroProblem c).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn').2 (by rw [hl]; exact hfin.lt_top)⟩
  refine ⟨hint, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hint hnn'
  unfold clusterMass
  rw [← hl, ← h, ENNReal.toReal_ofReal (setIntegral_nonneg hmeas hnn)]

lemma abs_eq_max_add (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

lemma div_le_of_le_mul {F M m C η : ℝ} (hm : 0 < m) (hM : m ≤ M) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hF : F ≤ C * η) : F / M ≤ (C / m) * η := by
  have hM0 : 0 < M := lt_of_lt_of_le hm hM
  calc F / M ≤ (C * η) / M := div_le_div_of_nonneg_right hF hM0.le
    _ ≤ (C * η) / m := div_le_div_of_nonneg_left (mul_nonneg hC hη) hm hM
    _ = (C / m) * η := by ring

/-! ### 2. First cluster: scalar core -/

/-- Mass of the node window of a vague-Airy sequence is eventually bounded below. -/
lemma clusterMass_eventually_ge {c : ℕ → ℝ} {ν : ℕ → Measure ℝ}
    [hlf : ∀ n, IsLocallyFiniteMeasure (spectralMeasure virasoroProblem (c n) (ν n))]
    (hvag : IsVagueLimit atTop (fun n => spectralMeasure virasoroProblem (c n) (ν n)) airyMeasure)
    (i : ℕ) {r : ℝ} (hr : 0 < r) (hsep : ∀ k, k ≠ i → 2 * r ≤ |airyNode k - airyNode i|) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in atTop, m ≤ clusterMass (c n) (ν n) (airyNode i) r := by
  have h := vague_node_mass hvag i hr hsep
  refine ⟨airyNodeWeight i / 2, by linarith [airyNodeWeight_pos i], ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds (show airyNodeWeight i / 2 < airyNodeWeight i by
    linarith [airyNodeWeight_pos i]))] with n hn
  exact hn.le

/-- **First cluster, scalar form.** For virasoro crossing measures `ν_n` carried by `[T_V(c_n) - η_n, ∞)`
whose spectral measures converge vaguely to the Airy measure, with `0 ≤ η_n = o(c_n^{1/3})`, the normalised
first-window mean of `|t - T_V(c_n)|` is `O(η_n)`. -/
theorem first_cluster_core {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (meas : ∀ n, AdmissibleCrossingMeasure virasoroProblem (c n / 12))
    (hsupp : ∀ n, (meas n).ν (Ici (virasoroProblem.T_V (c n) - η n))ᶜ = 0)
    (hlf : ∀ n, IsLocallyFiniteMeasure (spectralMeasure virasoroProblem (c n) (meas n).ν))
    (hvag : IsVagueLimit atTop (fun n => spectralMeasure virasoroProblem (c n) (meas n).ν) airyMeasure)
    {r : ℝ} (hr : 0 < r) (hsep : ∀ k, k ≠ 0 → 2 * r ≤ |airyNode k - airyNode 0|) :
    ∃ C m : ℝ, 0 < C ∧ 0 < m ∧ ∀ᶠ n in atTop,
      m ≤ clusterMass (c n) (meas n).ν (airyNode 0) r ∧
      clusterMean (c n) (meas n).ν (airyNode 0) r (fun t => |t - virasoroProblem.T_V (c n)|) ≤
        C * η n := by
  have hr_sep : r < |airyZero 1 - airyZero 2| := by
    have h1 := hsep 1 one_ne_zero
    have : |airyNode 1 - airyNode 0| = |airyZero 1 - airyZero 2| := by
      rw [abs_sub_comm]; rfl
    linarith
  obtain ⟨C_r, hCr, hmom⟩ := one_level_near_opt_first_moment virasoroProblem hc hη_nn hη_o hr hr_sep
  obtain ⟨m, hm, hmass⟩ := clusterMass_eventually_ge (c := c) (ν := fun n => (meas n).ν) hvag 0 hr hsep
  refine ⟨C_r / m + 1, m, by positivity, hm, ?_⟩
  have hc24 : ∀ᶠ n in atTop, 24 ≤ c n := hc.eventually_ge_atTop 24
  filter_upwards [hη_nn, hmom, hmass, hc24] with n hη hmn hM h24
  refine ⟨hM, ?_⟩
  have hcpos : 0 < c n := by linarith
  have ha : virasoroProblem.totalShift ≤ c n / 12 := by
    rw [virasoroProblem_totalShift]; linarith
  obtain ⟨hint1, hle1⟩ := hmn (meas n) (hsupp n)
  have hfin : spectralMeasure virasoroProblem (c n) (meas n).ν
      (Icc (airyNode 0 - r) (airyNode 0 + r)) ≠ ⊤ :=
    (isCompact_Icc.measure_lt_top (μ := spectralMeasure virasoroProblem (c n) (meas n).ν)).ne
  have := hlf n
  obtain ⟨hintw, hw⟩ := clusterWindow_weight hcpos ha (meas n).ν (airyNode 0) r hfin
  set W := clusterWindow (c n) (airyNode 0) r with hW
  have hWmeas : MeasurableSet W := measurableSet_clusterWindow _ _ _
  have hint1' : IntegrableOn (fun t => max (t - virasoroProblem.T_V (c n)) 0 *
      spectralWeight virasoroProblem (c n) t) W (meas n).ν := by
    rw [hW, clusterWindow, airyNode_zero]; exact hint1
  have hle1' : ∫ t in W, max (t - virasoroProblem.T_V (c n)) 0 *
      spectralWeight virasoroProblem (c n) t ∂(meas n).ν ≤ C_r * η n := by
    rw [hW, clusterWindow, airyNode_zero]; exact hle1
  -- the negative part is at most `η`
  have hae : ∀ᵐ t ∂(meas n).ν, t ∈ Ici (virasoroProblem.T_V (c n) - η n) := by
    have := measure_eq_zero_iff_ae_notMem.1 (hsupp n)
    filter_upwards [this] with t ht using not_not.1 ht
  have hae' : ∀ᵐ t ∂((meas n).ν.restrict W), max (virasoroProblem.T_V (c n) - t) 0 ≤ η n := by
    filter_upwards [ae_restrict_of_ae hae] with t ht
    exact max_le (by linarith [mem_Ici.1 ht]) hη
  have hsw_nn : ∀ t ∈ W, 0 ≤ spectralWeight virasoroProblem (c n) t :=
    fun t ht => (spectralWeight_pos hcpos ha ht.1).le
  have hint2 : IntegrableOn (fun t => max (virasoroProblem.T_V (c n) - t) 0 *
      spectralWeight virasoroProblem (c n) t) W (meas n).ν := by
    refine Integrable.mono' (hintw.const_mul (η n)) ?_ ?_
    · exact ((measurable_const.sub measurable_id).max measurable_const |>.mul
        (measurable_spectralWeight virasoroProblem (c n))).aestronglyMeasurable
    · filter_upwards [hae', (ae_restrict_iff' hWmeas).2 (Eventually.of_forall hsw_nn)] with t h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h2)]
      exact mul_le_mul_of_nonneg_right h1 h2
  have hle2 : ∫ t in W, max (virasoroProblem.T_V (c n) - t) 0 *
      spectralWeight virasoroProblem (c n) t ∂(meas n).ν ≤ η n * clusterMass (c n) (meas n).ν
        (airyNode 0) r := by
    rw [← hw, ← integral_const_mul]
    refine integral_mono_ae hint2 (hintw.const_mul (η n)) ?_
    filter_upwards [hae', (ae_restrict_iff' hWmeas).2 (Eventually.of_forall hsw_nn)] with t h1 h2
    exact mul_le_mul_of_nonneg_right h1 h2
  have hsplit : clusterMoment (c n) (meas n).ν (airyNode 0) r
      (fun t => |t - virasoroProblem.T_V (c n)|) =
      ∫ t in W, max (t - virasoroProblem.T_V (c n)) 0 * spectralWeight virasoroProblem (c n) t
        ∂(meas n).ν +
      ∫ t in W, max (virasoroProblem.T_V (c n) - t) 0 * spectralWeight virasoroProblem (c n) t
        ∂(meas n).ν := by
    rw [← integral_add hint1' hint2]
    unfold clusterMoment
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [abs_eq_max_add (t - virasoroProblem.T_V (c n)), neg_sub]
    ring
  have hF : clusterMoment (c n) (meas n).ν (airyNode 0) r
      (fun t => |t - virasoroProblem.T_V (c n)|) ≤
      (C_r + clusterMass (c n) (meas n).ν (airyNode 0) r) * η n := by
    rw [hsplit]; nlinarith only [hle1', hle2]
  unfold clusterMean
  have hM0 : 0 < clusterMass (c n) (meas n).ν (airyNode 0) r := lt_of_lt_of_le hm hM
  rw [div_le_iff₀ hM0]
  have h2 : (C_r / m + 1) * η n * clusterMass (c n) (meas n).ν (airyNode 0) r ≥
      (C_r + clusterMass (c n) (meas n).ν (airyNode 0) r) * η n := by
    have h3 : C_r ≤ C_r / m * clusterMass (c n) (meas n).ν (airyNode 0) r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hM hCr.le
    nlinarith only [h3, hη]
  linarith only [hF, h2]

/-! ### 3. Later clusters: scalar core -/

/-- **Later clusters, scalar form** (`dsl:hb-mass`, second moment, at the empty prescribed set). For every
`k ≥ 1` there is a sequence `tStar` (the common real thermal node near `a_{k+1}`: `u(tStar) → a_{k+1}` and every
weak extremal vanishes to order `2` there) such that, for every `0 ≤ η_n = o(c_n^{1/3})` and window radius `r`
isolating the node, the weighted second moment about `tStar n` of every crossing measure carried by
`[T_V(c_n) - η_n, ∞)` over the `k`-th window is at most `C c_n^{1/3} η_n`, uniformly in the measure. -/
theorem later_cluster_core (k : ℕ) (hk : 1 ≤ k) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (airyNode k)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal virasoroProblem (c n) ∅ (virasoroProblem.T_V (c n)) gs →
        gs (tStar n) = 0 ∧
          analyticOrderNatAt (psiTilde virasoroProblem (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2) ∧
      ∀ {η : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ η n) →
        Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
        ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
          ∀ meas : AdmissibleCrossingMeasure virasoroProblem (c n / 12),
            meas.ν (Ici (virasoroProblem.T_V (c n) - η n))ᶜ = 0 →
            IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeight virasoroProblem (c n) t)
              (clusterWindow (c n) (airyNode k) r) meas.ν ∧
            clusterMoment (c n) meas.ν (airyNode k) r (fun t => (t - tStar n) ^ 2) ≤
              C * (c n) ^ ((1 : ℝ) / 3) * η n := by
  have hneg1 : airyZero (k + 2) < airyZero (k + 1) := airyZero_lt_of_lt (by omega) (by omega)
  have hR_lo : |airyZero (k + 1)| < (|airyZero (k + 1)| + |airyZero (k + 2)|) / 2 := by
    rw [abs_of_neg (airyZero_neg _), abs_of_neg (airyZero_neg _)]; linarith
  have hR_hi : (|airyZero (k + 1)| + |airyZero (k + 2)|) / 2 < |airyZero (k + 1 + 1)| := by
    rw [abs_of_neg (airyZero_neg _), abs_of_neg (airyZero_neg _)]; linarith
  obtain ⟨tS, ht1, -, -, ht5, -⟩ := one_level_clusters virasoroProblem (k + 1) (by omega) hR_lo hR_hi hc
  refine ⟨fun n => tS ⟨k, Nat.lt_succ_self k⟩ n, (ht1 ⟨k, Nat.lt_succ_self k⟩).1, ?_, ?_⟩
  · filter_upwards [ht5] with n hn gs hgs
    have := hn gs hgs ⟨k, Nat.lt_succ_self k⟩
    simpa [show k ≠ 0 by omega] using this
  intro η hη_nn hη_o r hr hsep
  have hkk1 : airyNode (k + 1) < airyNode k := airyNode_strictAnti (by omega)
  have hgap_k1 : 2 * r ≤ airyNode k - airyNode (k + 1) := by
    have := hsep (k + 1) (by omega)
    rw [abs_of_neg (by linarith)] at this
    linarith
  have h0k : airyNode k ≤ airyNode 0 := airyNode_strictAnti.antitone (by omega)
  let a : ℝ := (airyNode (k + 1) + (airyNode k - r)) / 2
  let b : ℝ := airyNode 0 + r + 1
  have ha_lo : airyNode (k + 1) < a := by dsimp [a]; linarith
  have ha_hi : a < airyNode (k + 1 - 1) := by
    rw [Nat.add_sub_cancel]; dsimp [a]; linarith
  have hb : airyNode 0 < b := by dsimp [b]; linarith
  let CD : HbClusterData HermiteBiehlerData.airy := airyHbClusterData (k + 1) (by omega) ha_lo ha_hi hb
  let s : HbNodes HermiteBiehlerData.airy → ℕ → ℝ := fun i => hbNodes_airy_isEmpty.elim i
  have hs_pos : ∀ i : HbNodes HermiteBiehlerData.airy, ∀ᶠ n in atTop, 0 < s i n :=
    fun i => hbNodes_airy_isEmpty.elim i
  have hs_tend : ∀ i : HbNodes HermiteBiehlerData.airy,
      Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1) :=
    fun i => hbNodes_airy_isEmpty.elim i
  have hB_eq : ∀ n, constrainedThreshold virasoroProblem (c n) (hbPrescribedSet s n) =
      virasoroProblem.T_V (c n) := by
    intro n; rw [hbPrescribedSet_airy_eq_empty, constrainedThreshold_empty]
  have hB_tend : Tendsto (fun n => uAiry (c n)
      (constrainedThreshold virasoroProblem (c n) (hbPrescribedSet s n))) atTop
      (𝓝 HermiteBiehlerData.airy.tm) := by
    simp only [hB_eq]; exact uAiry_T_V_tendsto virasoroProblem hc
  have hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure virasoroProblem (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪
          Ici (constrainedThreshold virasoroProblem (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasure virasoroProblem (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))) := by
    intro ν_seq hν g hg hcs hsupp
    have hν' : ∀ᶠ n in atTop, ∃ meas : AdmissibleCrossingMeasure virasoroProblem (c n / 12),
        ν_seq n = meas.ν ∧ meas.ν (Ici (virasoroProblem.T_V (c n) - η n))ᶜ = 0 := by
      filter_upwards [hν] with n ⟨meas, h1, h2⟩
      refine ⟨meas, h1, ?_⟩
      rwa [hbPrescribedSet_airy_eq_empty, Set.empty_union, constrainedThreshold_empty] at h2
    exact near_opt_window_vague virasoroProblem CD (fun _ => rfl) (fun _ => rfl) ha_lo hc hη_o
      ν_seq hν' hg hcs hsupp
  have hkS : CD.z ⟨k, Nat.lt_succ_self k⟩ ∉ HermiteBiehlerData.airy.S := by
    intro h
    have h1 : airyNode k = airyZero 1 := Finset.mem_singleton.mp h
    exact absurd (airyNode_strictAnti.injective (h1.trans airyNode_zero.symm)) (by omega)
  have htz : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsWeakExtremal virasoroProblem (c n) (hbPrescribedSet s n)
        (constrainedThreshold virasoroProblem (c n) (hbPrescribedSet s n)) gs →
      gs (tS ⟨k, Nat.lt_succ_self k⟩ n) = 0 ∧
        analyticOrderNatAt (psiTilde virasoroProblem (c n) gs)
          (chartUT (c n) (tS ⟨k, Nat.lt_succ_self k⟩ n) : ℂ) = 2 := by
    filter_upwards [ht5] with n hn gs hgs
    rw [hB_eq n, hbPrescribedSet_airy_eq_empty] at hgs
    have := hn gs hgs ⟨k, Nat.lt_succ_self k⟩
    simpa [show k ≠ 0 by omega] using this
  have hr_sep : ∀ j : Fin CD.K, j ≠ ⟨k, Nat.lt_succ_self k⟩ → r < |CD.z j - CD.z ⟨k, Nat.lt_succ_self k⟩| := by
    intro j hj
    have hjk : j.1 ≠ k := fun h => hj (Fin.ext h)
    have := hsep j.1 hjk
    show r < |airyNode j.1 - airyNode k|
    linarith
  obtain ⟨C, hC, h⟩ := hb_mass_second_moment virasoroProblem HermiteBiehlerData.airy CD hc hs_pos
    hs_tend hB_tend hη_nn hη_o hvag_near ⟨k, Nat.lt_succ_self k⟩ hkS (ht1 ⟨k, Nat.lt_succ_self k⟩).1 htz hr
    (by show a < airyNode k - r; dsimp [a]; linarith)
    (by show airyNode k + r < b; dsimp [b]; linarith) hr_sep
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn meas hν
  have hν' : meas.ν (hbPrescribedSet s n ∪
      Ici (constrainedThreshold virasoroProblem (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 := by
    simpa [hbPrescribedSet_airy_eq_empty, constrainedThreshold_empty, hB_eq n] using hν
  obtain ⟨hi, hle⟩ := hn meas hν'
  exact ⟨hi, hle⟩

/-! ### 4. The marginal of a spinning crossing sequence -/

/-- The data of `spinDR` (Corollary SD-R): `c_j → ∞` with `c_j ≥ 25`, gaps `τ_j > 0`, `B_j ≥ 0`, the scalar
gap condition `GapCondition (c_j - 1) τ_j`, and spinning crossing measures `ν_j` on
`E_{B_j} ∩ {t_L + t_R ≥ τ_j}`. -/
structure SpinMarginalData where
  c : ℕ → ℝ
  τ : ℕ → ℝ
  B : ℕ → ℝ
  tendsto_c : Tendsto c atTop atTop
  c_ge : ∀ j, 25 ≤ c j
  τ_pos : ∀ j, 0 < τ j
  B_nn : ∀ j, 0 ≤ B j
  gap : GapCondition (fun j => c j - 1) τ
  meas : ∀ j, SpinCrossingMeasureOn ((c j - 1) / 12)
    (spinConeB (B j) ∩ {p : ℝ × ℝ | τ j ≤ p.1 + p.2})

namespace SpinMarginalData

variable (S : SpinMarginalData)

/-- `c'_j = c_j - 1`. -/
abbrev cp (j : ℕ) : ℝ := S.c j - 1

lemma tendsto_cp : Tendsto S.cp atTop atTop := by
  have hsub : S.cp = fun j => S.c j + (-1) := by ext j; simp [cp, sub_eq_add_neg]
  rw [hsub]
  exact S.tendsto_c.atTop_add tendsto_const_nhds

lemma cp_pos (j : ℕ) : 0 < S.cp j := by have := S.c_ge j; show 0 < S.c j - 1; linarith

lemma shift_le (j : ℕ) : 12 * virasoroProblem.totalShift ≤ S.cp j := by
  rw [virasoroProblem_totalShift]; have := S.c_ge j; show _ ≤ S.c j - 1; linarith

/-- The dimension marginal `ν_j^{rad} = (t_L + t_R)_* ν_j`, a Virasoro crossing measure. -/
noncomputable def rad (j : ℕ) : AdmissibleCrossingMeasure virasoroProblem (S.cp j / 12) :=
  (S.meas j).toRadAdmissible
    (fun p (hp : p ∈ spinConeB (S.B j) ∩ {p : ℝ × ℝ | S.τ j ≤ p.1 + p.2}) => (S.τ_pos j).le.trans hp.2)

lemma rad_ν (j : ℕ) : (S.rad j).ν = spinRadMarginal (S.meas j).ν := rfl

/-- `η_j = T_V(c'_j) - τ_j`. -/
noncomputable def eta (j : ℕ) : ℝ := virasoroProblem.T_V (S.cp j) - S.τ j

lemma rad_supp_tau (j : ℕ) : (S.rad j).ν (Ici (S.τ j))ᶜ = 0 := by
  rw [rad_ν]
  unfold spinRadMarginal
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hmeas measurableSet_Ici.compl]
  exact measure_mono_null (t := (spinConeB (S.B j) ∩ {p : ℝ × ℝ | S.τ j ≤ p.1 + p.2})ᶜ)
    (fun p hp hpX => hp hpX.2) (S.meas j).supp

lemma rad_supp (j : ℕ) : (S.rad j).ν (Ici (virasoroProblem.T_V (S.cp j) - S.eta j))ᶜ = 0 := by
  have : virasoroProblem.T_V (S.cp j) - S.eta j = S.τ j := by unfold eta; ring
  rw [this]; exact S.rad_supp_tau j

/-- `η_j ≥ 0`: maximality of `T_V` (the marginal is a crossing measure carried by `[τ_j, ∞)`). -/
lemma eta_nonneg (j : ℕ) : 0 ≤ S.eta j := by
  have hne : (constrainedGaps virasoroProblem (S.cp j) ∅).Nonempty := by
    rw [constrainedGaps_empty]; exact virasoroProblem.feasible_nonempty (S.shift_le j)
  have h := le_constrainedThreshold_of_crossingMeasure virasoroProblem (S.cp_pos j) (S.shift_le j)
    hne (S.rad j) (τ := S.τ j) (by simpa using S.rad_supp_tau j)
  rw [constrainedThreshold_empty] at h
  unfold eta; linarith

/-- `η_j = o(c_j'^{1/3})`: from (Gap) and the scalar `O(1)` law `T_V = T_* + O(1)`. -/
lemma eta_littleO :
    Tendsto (fun j => S.eta j / (S.cp j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, -, hseq⟩ := virasoro_corollary_E1_unconditional
  have hE1 := hseq S.cp S.tendsto_cp
  have hpos : ∀ j, 0 < (S.cp j) ^ ((1 : ℝ) / 3) := fun j => Real.rpow_pos_of_pos (S.cp_pos j) _
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => ?_, fun a ha => ?_⟩
  · exact lt_of_lt_of_le ha (div_nonneg (S.eta_nonneg j) (hpos j).le)
  · filter_upwards [hE1.eventually (gt_mem_nhds (show (0 : ℝ) < a / 2 by linarith)),
      S.gap (a / 2) (by linarith)] with j h1 h2
    have h3 : (TStar (S.cp j) - S.τ j) / (S.cp j) ^ ((1 : ℝ) / 3) ≤ a / 2 := by
      rw [div_le_iff₀ (hpos j)]; linarith
    have h4 : S.eta j / (S.cp j) ^ ((1 : ℝ) / 3) =
        (virasoroProblem.T_V (S.cp j) - TStar (S.cp j)) / (S.cp j) ^ ((1 : ℝ) / 3) +
        (TStar (S.cp j) - S.τ j) / (S.cp j) ^ ((1 : ℝ) / 3) := by
      unfold eta; ring
    linarith

instance isLocallyFinite_mu (j : ℕ) :
    IsLocallyFiniteMeasure (spectralMeasure virasoroProblem (S.cp j) (S.rad j).ν) :=
  isLocallyFiniteMeasure_spectralMeasure virasoroProblem (S.cp_pos j)
    (by have := S.shift_le j; linarith [virasoroProblem.totalShift_nonneg]) (S.rad j) (S.τ_pos j)
    ((S.meas j).toRadAdmissible_atGap (S.τ_pos j).le
      (fun _ (hp : _ ∈ spinConeB (S.B j) ∩ {p : ℝ × ℝ | S.τ j ≤ p.1 + p.2}) => hp.2))

/-- The spectral measures of the marginals converge vaguely to the Airy measure (`spinDR`). -/
lemma vague :
    IsVagueLimit atTop (fun j => spectralMeasure virasoroProblem (S.cp j) (S.rad j).ν) airyMeasure :=
  (spinDR S.c S.τ S.B S.tendsto_c S.c_ge S.τ_pos S.B_nn S.gap S.meas).2.2.2.1

end SpinMarginalData

/-! ### 5. The concentration clauses of `sd:R` -/

namespace SpinMarginalData

variable (S : SpinMarginalData)

/-- **`sd:R`, concentration of the first cluster.** For a window radius `r > 0` with `2 r ≤ |a_i - a_1|`
for every other node: the normalised mass `μ_j(W)` of the first window is eventually `≥ m > 0` (it tends to
`Ai'(a_1)^{-2}`), and the normalised mean absolute displacement of the first cluster from `T_V(c'_j)` is at
most `C η_j`, with `η_j = T_V(c'_j) - τ_j ≥ 0` (`eta_nonneg`, `eta_littleO`). -/
theorem first_cluster {r : ℝ} (hr : 0 < r)
    (hsep : ∀ k, k ≠ 0 → 2 * r ≤ |airyNode k - airyNode 0|) :
    ∃ C m : ℝ, 0 < C ∧ 0 < m ∧ ∀ᶠ j in atTop,
      m ≤ clusterMass (S.cp j) (S.rad j).ν (airyNode 0) r ∧
      clusterMean (S.cp j) (S.rad j).ν (airyNode 0) r
        (fun t => |t - virasoroProblem.T_V (S.cp j)|) ≤ C * S.eta j :=
  first_cluster_core S.tendsto_cp (Eventually.of_forall S.eta_nonneg) S.eta_littleO S.rad S.rad_supp
    S.isLocallyFinite_mu S.vague hr hsep

/-- **`sd:R`, concentration of the later clusters.** For every `k ≥ 1` (the cluster at `a_{k+1}`) there is
a sequence `tStar`, the common real thermal node (`u(tStar) → a_{k+1}`; every weak extremal of `T_V(c'_j)`
vanishes to order `2` at `tStar j`), such that for every window radius `r > 0` with `2 r ≤ |a_i - a_{k+1}|`
for `i ≠ k`: the normalised window mass is eventually `≥ m > 0` and the normalised mean squared displacement
from `tStar j` is at most `C c_j'^{1/3} η_j`. -/
theorem later_cluster (k : ℕ) (hk : 1 ≤ k) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun j => uAiry (S.cp j) (tStar j)) atTop (𝓝 (airyNode k)) ∧
      (∀ᶠ j in atTop, ∀ gs : ℝ → ℝ,
        IsWeakExtremal virasoroProblem (S.cp j) ∅ (virasoroProblem.T_V (S.cp j)) gs →
        gs (tStar j) = 0 ∧
          analyticOrderNatAt (psiTilde virasoroProblem (S.cp j) gs) (chartUT (S.cp j) (tStar j) : ℂ) =
            2) ∧
      ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
        ∃ C m : ℝ, 0 < C ∧ 0 < m ∧ ∀ᶠ j in atTop,
          m ≤ clusterMass (S.cp j) (S.rad j).ν (airyNode k) r ∧
          clusterMean (S.cp j) (S.rad j).ν (airyNode k) r (fun t => (t - tStar j) ^ 2) ≤
            C * (S.cp j) ^ ((1 : ℝ) / 3) * S.eta j := by
  obtain ⟨tStar, h1, h2, h3⟩ := later_cluster_core k hk S.tendsto_cp
  refine ⟨tStar, h1, h2, fun {r} hr hsep => ?_⟩
  obtain ⟨C, hC, hmom⟩ := h3 (Eventually.of_forall S.eta_nonneg) S.eta_littleO hr hsep
  obtain ⟨m, hm, hmass⟩ := clusterMass_eventually_ge (c := S.cp) (ν := fun j => (S.rad j).ν)
    S.vague k hr hsep
  refine ⟨C / m, m, by positivity, hm, ?_⟩
  filter_upwards [hmom, hmass] with j hj hM
  refine ⟨hM, ?_⟩
  have hM0 : 0 < clusterMass (S.cp j) (S.rad j).ν (airyNode k) r := lt_of_lt_of_le hm hM
  have hp : 0 ≤ (S.cp j) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos (S.cp_pos j) _).le
  have hF := (hj (S.rad j) (S.rad_supp j)).2
  unfold clusterMean
  rw [div_le_iff₀ hM0]
  have h3 : C ≤ C / m * clusterMass (S.cp j) (S.rad j).ν (airyNode k) r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hM hC.le
  have h4 : C * (S.cp j) ^ ((1 : ℝ) / 3) * S.eta j ≤
      C / m * clusterMass (S.cp j) (S.rad j).ν (airyNode k) r * (S.cp j) ^ ((1 : ℝ) / 3) * S.eta j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hp) (S.eta_nonneg j)
  nlinarith only [hF, h4]

/-- The gap hypothesis of the continuous-spin optimum: `τ_j ≥ T_*(c'_j) - C_- log c'_j` eventually (Theorem
S4 gives it at the optimum, `Spin/SpinDRConcRates`). -/
def LogGap (Cm : ℝ) : Prop :=
  ∀ᶠ j in atTop, TStar (S.cp j) - Cm * Real.log (S.cp j) ≤ S.τ j

/-- Under `LogGap`, `η_j ≤ C log c'_j` eventually (`T_V(c') ≤ T_*(c') + O(1)`). -/
lemma eta_le_log {Cm : ℝ} (hCm : 0 ≤ Cm) (hlog : S.LogGap Cm) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ᶠ j in atTop, S.eta j ≤ Ce * Real.log (S.cp j) := by
  obtain ⟨c₀, C, -, hC, hmain, -⟩ := virasoro_corollary_E1_unconditional
  refine ⟨C + Cm + 1, by positivity, ?_⟩
  have hlog1 : ∀ᶠ j in atTop, 1 ≤ Real.log (S.cp j) :=
    (Real.tendsto_log_atTop.comp S.tendsto_cp).eventually_ge_atTop 1
  filter_upwards [hlog, hlog1, S.tendsto_cp.eventually_ge_atTop c₀] with j hj hl1 hc₀
  have h1 := (hmain hc₀).2.1
  have h2 := (abs_le.1 h1).2
  unfold eta
  nlinarith only [hj, hl1, h2, hC, hCm]

/-- **`sd:R`, rate for the first cluster at the continuous-spin optimum.** Under `LogGap`, the normalised
mean absolute displacement of the first cluster from `T_V(c'_j)` is `O(log c'_j)`. -/
theorem first_cluster_log {Cm : ℝ} (hCm : 0 ≤ Cm) (hlog : S.LogGap Cm) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ k, k ≠ 0 → 2 * r ≤ |airyNode k - airyNode 0|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      clusterMean (S.cp j) (S.rad j).ν (airyNode 0) r
        (fun t => |t - virasoroProblem.T_V (S.cp j)|) ≤ C * Real.log (S.cp j) := by
  obtain ⟨C, m, hC, -, h⟩ := S.first_cluster hr hsep
  obtain ⟨Ce, hCe, he⟩ := S.eta_le_log hCm hlog
  refine ⟨C * Ce, by positivity, ?_⟩
  filter_upwards [h, he] with j hj hej
  calc _ ≤ C * S.eta j := hj.2
    _ ≤ C * (Ce * Real.log (S.cp j)) := mul_le_mul_of_nonneg_left hej hC.le
    _ = C * Ce * Real.log (S.cp j) := by ring

/-- **`sd:R`, rate for the later clusters at the continuous-spin optimum.** Under `LogGap`, for every `k ≥ 1`
the normalised mean squared displacement from the common node `tStar` is `O(c_j'^{1/3} log c'_j)`, so the
root-mean-square displacement is `O(c_j'^{1/6} √(log c'_j))`. -/
theorem later_cluster_log {Cm : ℝ} (hCm : 0 ≤ Cm) (hlog : S.LogGap Cm) (k : ℕ) (hk : 1 ≤ k) :
    ∃ tStar : ℕ → ℝ,
      Tendsto (fun j => uAiry (S.cp j) (tStar j)) atTop (𝓝 (airyNode k)) ∧
      ∀ {r : ℝ}, 0 < r → (∀ i, i ≠ k → 2 * r ≤ |airyNode i - airyNode k|) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
          clusterMean (S.cp j) (S.rad j).ν (airyNode k) r (fun t => (t - tStar j) ^ 2) ≤
            C * (S.cp j) ^ ((1 : ℝ) / 3) * Real.log (S.cp j) := by
  obtain ⟨tStar, h1, -, h3⟩ := S.later_cluster k hk
  refine ⟨tStar, h1, fun {r} hr hsep => ?_⟩
  obtain ⟨C, m, hC, -, h⟩ := h3 hr hsep
  obtain ⟨Ce, hCe, he⟩ := S.eta_le_log hCm hlog
  refine ⟨C * Ce, by positivity, ?_⟩
  filter_upwards [h, he] with j hj hej
  have hp : 0 ≤ (S.cp j) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos (S.cp_pos j) _).le
  calc _ ≤ C * (S.cp j) ^ ((1 : ℝ) / 3) * S.eta j := hj.2
    _ ≤ C * (S.cp j) ^ ((1 : ℝ) / 3) * (Ce * Real.log (S.cp j)) :=
        mul_le_mul_of_nonneg_left hej (mul_nonneg hC.le hp)
    _ = C * Ce * (S.cp j) ^ ((1 : ℝ) / 3) * Real.log (S.cp j) := by ring

end SpinMarginalData

/-! ### 6. Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinMarginalData.eta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpinMarginalData.eta_nonneg

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinMarginalData.eta_littleO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpinMarginalData.eta_littleO

/-- info: 'FormalResearch.ModularBootstrap.Spin.first_cluster_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_cluster_core

/-- info: 'FormalResearch.ModularBootstrap.Spin.later_cluster_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms later_cluster_core

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinMarginalData.first_cluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpinMarginalData.first_cluster

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinMarginalData.later_cluster' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpinMarginalData.later_cluster

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinMarginalData.first_cluster_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpinMarginalData.first_cluster_log

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinMarginalData.later_cluster_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpinMarginalData.later_cluster_log

end FormalResearch.ModularBootstrap.Spin
