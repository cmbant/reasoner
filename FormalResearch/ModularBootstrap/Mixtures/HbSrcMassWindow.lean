module

public import FormalResearch.ModularBootstrap.Mixtures.HbSrcMassMoments
public import FormalResearch.ModularBootstrap.Duality.Primal.HbMassPairing

/-!
# First and second moment mass bounds for common sources (`dsl:hb-mass`)

Source analogue of the first two theorems of `Duality/Primal/HbMassWindowMoments`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.Blowup
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Bessel
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.Special FormalResearch.SignUncertainty
  FormalResearch.Hadamard FormalResearch.ArgPrinciple

private instance (H : HermiteBiehlerData) : Finite (HbNodes H) :=
  Finite.of_injective (fun i : HbNodes H => (⟨i.1, i.2.1⟩ : H.S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

lemma canonical_psiTilde_converges_all_src (C : CommonSource) (H : HermiteBiehlerData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    :
    ∃ gs0 : ℕ → ℝ → ℝ,
      (∀ᶠ n in atTop, IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) (gs0 n)) ∧
      (∀ᶠ n in atTop, gs0 n (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) = 0) ∧
      ∀ R ≥ (0 : ℝ),
      (∀ᶠ n in atTop, DifferentiableOn ℂ (psiTildeSrc C.src (c n) (gs0 n)) (ball (0 : ℂ) (R + 2))) ∧
      TendstoUniformlyOn (fun n => psiTildeSrc C.src (c n) (gs0 n)) (normProfile H.G) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (psiTildeSrc C.src (c n) (gs0 n))) (deriv (normProfile H.G)) atTop
        (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => iteratedDeriv 2 (psiTildeSrc C.src (c n) (gs0 n)))
        (iteratedDeriv 2 (normProfile H.G)) atTop (closedBall (0 : ℂ) R) := by
  let B : ℕ → ℝ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n)
  let F : ℕ → Set ℝ := hbPrescribedSet s
  obtain ⟨gs0, ν0, hgs0, hν0⟩ := hb_canonical_primal_src C H hc hs_pos
  have hgs0_we : ∀ᶠ n in atTop, IsSourceWeakExtremalOn C.src (c n) (F n) (B n) (gs0 n) :=
    hgs0.mono fun _ h => h.1
  have hgs0_B : ∀ᶠ n in atTop, gs0 n (B n) = 0 := by
    filter_upwards [hgs0, hν0] with n hgn ⟨meas0, _, hsupp0⟩
    have hpos_atom := (hgn.2.2 meas0 hsupp0).2.1
    have hae := (hgn.2.2 meas0 hsupp0).2.2
    have hne : ({B n} ∩ {t | t ∈ F n ∪ Ici (B n) ∧ gs0 n t = 0}).Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      have hsub : ({B n} : Set ℝ) ⊆ {t | ¬(t ∈ F n ∪ Ici (B n) ∧ gs0 n t = 0)} := fun t ht hbad =>
        Set.notMem_empty t (h_emp ▸ ⟨ht, hbad⟩)
      exact hpos_atom.ne' (measure_mono_null hsub hae)
    obtain ⟨t, ht1, _, ht2⟩ := hne
    rw [mem_singleton_iff.mp ht1] at ht2
    exact ht2
  refine ⟨gs0, hgs0_we, hgs0_B, ?_⟩
  intro R _hR
  let m_r : ℕ := Nat.ceil (R + 2)
  let R_m : ℝ := (m_r : ℝ) + 3
  have hm_ge : R + 2 ≤ (m_r : ℝ) + 1 := by
    have := Nat.le_ceil (R + 2); linarith
  obtain ⟨_, hbl⟩ := weakExtremalOn_blnorm_src C H hc hs_tend hB_tend hgs0_we
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hDiff_ball : ∀ᶠ n in atTop, DifferentiableOn ℂ (psiTildeSrc C.src (c n) (gs0 n)) (ball (0 : ℂ) R_m) := by
    filter_upwards [hc.eventually_ge_atTop Q.cQ, chartAC_sq_eventually_ge Q.hr1_pos hc R_m, hgs0_we]
      with n hcn hAc hwe
    have hcpos : 0 < c n := lt_of_lt_of_le (by norm_num) (Q.hcQ_10000.trans hcn)
    have hsub : ball (0 : ℂ) R_m ⊆ psiDom (c n) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hAc)).trans
        (Q.closedBall_subset_psiDom hcpos)
    exact ((Q.analytic hcn hwe.1).mono hsub).differentiableOn
  have hDiff_out : ∀ᶠ n in atTop, DifferentiableOn ℂ (psiTildeSrc C.src (c n) (gs0 n)) (ball (0 : ℂ) (R + 2)) :=
    hDiff_ball.mono fun n hn => hn.mono (ball_subset_ball (by dsimp [R_m]; linarith))
  obtain ⟨n_d, hn_d⟩ := eventually_atTop.mp hDiff_ball
  let Fn : ℕ → ℂ → ℂ := fun n => psiTildeSrc C.src (c (n + n_d)) (gs0 (n + n_d))
  have hFn_diff : ∀ n, DifferentiableOn ℂ (Fn n) (ball (0 : ℂ) R_m) := fun n => hn_d (n + n_d) (Nat.le_add_left n_d n)
  have hFn_loc : TendstoLocallyUniformlyOn Fn (normProfile H.G) atTop (ball (0 : ℂ) R_m) := by
    have hbl_shift : TendstoUniformlyOn Fn (normProfile H.G) atTop (closedBall (0 : ℂ) ((m_r + 2 : ℕ) + 1)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h0 := (Metric.tendstoUniformlyOn_iff.mp (hbl (m_r + 2))) ε hε
      rw [eventually_atTop] at h0 ⊢
      obtain ⟨N, hN⟩ := h0
      exact ⟨N, fun n hn => hN (n + n_d) (by omega)⟩
    exact hbl_shift.tendstoLocallyUniformlyOn.mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [R_m]; push_cast; linarith)))
  have hsub_cb : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) R_m := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; dsimp [R_m]; linarith
  have hcb_comp : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  have unshift_unif : ∀ (F0 : ℕ → ℂ → ℂ) (G0 : ℂ → ℂ),
      TendstoUniformlyOn (fun n => F0 (n + n_d)) G0 atTop (closedBall (0 : ℂ) R) →
      TendstoUniformlyOn F0 G0 atTop (closedBall (0 : ℂ) R) := by
    intro F0 G0 hF0
    rw [Metric.tendstoUniformlyOn_iff] at hF0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hF0 ε hε)
    rw [eventually_atTop]
    refine ⟨N + n_d, fun n hn x hx => ?_⟩
    have := hN (n - n_d) (by omega) x hx
    rwa [show n - n_d + n_d = n by omega] at this
  have hFn_0 : TendstoUniformlyOn Fn (normProfile H.G) atTop (closedBall (0 : ℂ) R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hFn_loc _ hsub_cb hcb_comp
  have hFn_1 : TendstoUniformlyOn (fun n => deriv (Fn n)) (deriv (normProfile H.G)) atTop (closedBall (0 : ℂ) R) := by
    have h1 := tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball 1 Fn (normProfile H.G) hFn_diff hFn_loc
    simpa only [iteratedDeriv_one] using (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp h1 _ hsub_cb hcb_comp
  have hFn_2 : TendstoUniformlyOn (fun n => iteratedDeriv 2 (Fn n)) (iteratedDeriv 2 (normProfile H.G)) atTop
      (closedBall (0 : ℂ) R) := by
    have h2 := tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball 2 Fn (normProfile H.G) hFn_diff hFn_loc
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp h2 _ hsub_cb hcb_comp
  exact ⟨hDiff_out, unshift_unif _ _ hFn_0, unshift_unif _ _ hFn_1, unshift_unif _ _ hFn_2⟩

lemma canonical_psiTilde_converges_src (C : CommonSource) (H : HermiteBiehlerData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {R : ℝ} (_hR : 0 ≤ R) :
    ∃ gs0 : ℕ → ℝ → ℝ,
      (∀ᶠ n in atTop, IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) (gs0 n)) ∧
      (∀ᶠ n in atTop, gs0 n (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) = 0) ∧
      (∀ᶠ n in atTop, DifferentiableOn ℂ (psiTildeSrc C.src (c n) (gs0 n)) (ball (0 : ℂ) (R + 2))) ∧
      TendstoUniformlyOn (fun n => psiTildeSrc C.src (c n) (gs0 n)) (normProfile H.G) atTop (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => deriv (psiTildeSrc C.src (c n) (gs0 n))) (deriv (normProfile H.G)) atTop
        (closedBall (0 : ℂ) R) ∧
      TendstoUniformlyOn (fun n => iteratedDeriv 2 (psiTildeSrc C.src (c n) (gs0 n)))
        (iteratedDeriv 2 (normProfile H.G)) atTop (closedBall (0 : ℂ) R) := by
  obtain ⟨g, hg, hzero, hlim⟩ := canonical_psiTilde_converges_all_src C H hc hs_pos hs_tend hB_tend
  exact ⟨g, hg, hzero, hlim R _hR⟩

/-- First-moment bound at the simple node `H.tm` (`dsl:hb-mass`, `(t - B_n)_+` moment):
for every isolating radius `r > 0` around `H.tm`, near-optimal crossing measures `ν_n`
supported on `F_n ∪ [B_n - η_n, ∞)` satisfy
`∫_{W_{m0,n}(r)} max (t - B_n) 0 * spectralWeightSrc C.src c_n t ∂ν_n ≤ C_r η_n`. Scope: every `C : CommonSource` (the fixed-weight form is the case `CommonSource.ofProblem prob`, `Mixtures/HbSrcBridge`); any strict Hermite-Biehler datum `H`, prescribed sites `s`, window datum `CD`; hypotheses `hs_pos`, `hs_tend`, `hB_tend`, `hvag` are supplied by `hbSites_pos`, `hbSites_tend`, `hbSitesSrc_B_tend`, `hbSitesSrc_vague` (`Mixtures/HBClustersInputs`, `HBClustersVague`) for `H = shellHBToHermiteBiehlerData D`. -/
theorem hb_mass_first_moment_src (C : CommonSource) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasureSrc C.src (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))))
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < H.tm - r) (hr_b : H.tm + r < CD.b)
    (hr_sep : ∀ k : Fin CD.K, CD.z k ≠ H.tm → r < |CD.z k - H.tm|) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
            spectralWeightSrc C.src (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r},
            max (t - constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) 0 *
              spectralWeightSrc C.src (c n) t ∂meas.ν ≤ C_r * η n := by
  classical
  let B n := constrainedThresholdS C.src (c n) (hbPrescribedSet s n)
  let adm (n : ℕ) (ν : Measure ℝ) := ∃ m : SourceCrossingMeasure C.src (c n / 12),
    ν = m.ν ∧ m.ν (hbPrescribedSet s n ∪ Ici (B n - η n))ᶜ = 0
  let weight n := spectralWeightSrc C.src (c n)
  obtain ⟨g, hwe, hzero, hbl⟩ := canonical_psiTilde_converges_all_src C H hc hs_pos hs_tend hB_tend
  obtain ⟨C_pos, hCpos_pos, hpair⟩ :=
    near_opt_extremal_le_src C H CD hc hs_pos hs_tend hB_tend hη_nn hη_o hvag_near hwe hzero
  have hcharge : ∀ᶠ n in atTop, 0 < c n ∧ C.a₀ ≤ c n / 12 := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀)] with n h₀ h₁
    exact ⟨h₀, by linarith only [h₁]⟩
  have hsign : ∀ᶠ n in atTop, ∀ t ≥ B n, 0 ≤ g n t :=
    hwe.mono fun _ hg t ht => hg.2.2.2 t (Or.inr ht)
  have hweight : ∀ᶠ n in atTop, ∀ t > 0, 0 < weight n t :=
    hcharge.mono fun _ h _ ht => spectralWeightSrc_pos h.1 (by linarith only [h.2]) ht
  have hrepr : ∀ᶠ n in atTop, ∀ t > 0, |chartUT (c n) t| ≤ virasoroAC (c n) ^ 2 →
      virasoroDeltaChart (c n) (chartUT (c n) t) = t →
      g n t / (2 * Real.pi) = jacRatio (c n) t * weight n t * (psiTildeSrc C.src (c n) (g n) (chartUT (c n) t : ℂ)).re := by
    filter_upwards [hwe, hcharge] with n hg hc t ht hu heq
    exact gs_div_two_pi_eq_jacRatio_src C hc.1 hc.2 ht hg.1 hg.2.1 hu heq
  let M := |H.tm| + r
  obtain ⟨c₀, _, hbds⟩ := uAiry_window_t_bounds (show 0 ≤ M by positivity)
  have hbound : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ ν, adm n ν →
      IntegrableOn (g n) (Ici (B n)) ν ∧
      (∫ t in Ici (B n), g n t / (2 * Real.pi) ∂ν) ≤ C * η n / (c n) ^ ((1 : ℝ) / 3) ∧
      IntegrableOn (fun t => max (t - B n) 0 * weight n t)
        {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r} ν := by
    refine ⟨C_pos, hCpos_pos, ?_⟩
    filter_upwards [hpair, hcharge, hc.eventually_ge_atTop c₀] with n hp hcn h₀ ν hν
    obtain ⟨m, heq, hm⟩ := hν
    rw [heq]
    obtain ⟨hint, _, hle⟩ := hp m hm
    refine ⟨hint, hle, ?_⟩
    let W := {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - H.tm| ≤ r}
    have hmeas : MeasurableSet W := measurableSet_Ioi.inter
      ((continuous_abs.comp ((continuous_uAiry (c n)).sub continuous_const)).measurable measurableSet_Iic)
    have hsub : W ⊆ Icc (c n * (xiStar / 2) ^ 2 / 3) (c n * (3 * xiStar / 2) ^ 2 / 3) := by
      intro t ht
      apply hbds h₀ ht.1
      have h := abs_add_le (uAiry (c n) t - H.tm) H.tm
      rw [sub_add_cancel] at h
      exact h.trans (by dsimp only [M]; linarith only [ht.2])
    have htlo : 0 < c n * (xiStar / 2) ^ 2 / 3 := by have := xiStar_pos; have := hcn.1; positivity
    have hthi : c n * (xiStar / 2) ^ 2 / 3 ≤ c n * (3 * xiStar / 2) ^ 2 / 3 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith only [xiStar_pos]) (by linarith only [xiStar_pos])) hcn.1.le) (by norm_num)
    exact integrableOn_spectralWeightSrc_mul_of_continuousOn C hcn.1 hcn.2 htlo hthi m hmeas hsub
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  obtain ⟨C_r, hCr, hres⟩ := hb_mass_first_moment_of_pairing H CD hc hB_tend hη_nn hr_pos hr_a hr_b hr_sep
    adm g weight (fun n => psiTildeSrc C.src (c n) (g n)) hsign hzero hweight hrepr
    (fun R hR => let ⟨hD, h₀, h₁, _⟩ := hbl R hR.le; ⟨hD, h₀, h₁⟩) hbound
  exact ⟨C_r, hCr, hres.mono fun _ h m hm => h m.ν ⟨m, rfl, hm⟩⟩

/-- Second-moment bound at a double node `CD.z k ∉ H.S` (`dsl:hb-mass`, `|t - t^*_{k,n}|^2` moment):
for any sequence `tStar` pinning the double zero of weak extremals near `CD.z k` and any isolating
radius `r > 0`, near-optimal crossing measures `ν_n` satisfy
`∫_{W_{k,n}(r)} (t - tStar n)^2 * spectralWeightSrc C.src c_n t ∂ν_n ≤ C_{k,r} c_n^{1/3} η_n`. Scope: every `C : CommonSource` (the fixed-weight form is the case `CommonSource.ofProblem prob`, `Mixtures/HbSrcBridge`); any strict Hermite-Biehler datum `H`, prescribed sites `s`, window datum `CD`; hypotheses `hs_pos`, `hs_tend`, `hB_tend`, `hvag` are supplied by `hbSites_pos`, `hbSites_tend`, `hbSitesSrc_B_tend`, `hbSitesSrc_vague` (`Mixtures/HBClustersInputs`, `HBClustersVague`) for `H = shellHBToHermiteBiehlerData D`. -/
theorem hb_mass_second_moment_src (C : CommonSource) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {η : ℕ → ℝ} (hη_nn : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    (hvag_near : ∀ (ν_seq : ℕ → Measure ℝ),
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
        ν_seq n = meas.ν ∧
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0) →
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo CD.a CD.b →
        Tendsto (fun n => ∫ u, g u ∂(spectralMeasureSrc C.src (c n) (ν_seq n))) atTop
          (𝓝 (∑ k : Fin CD.K, CD.ω k * g (CD.z k))))
    (k : Fin CD.K) (hkS : CD.z k ∉ H.S)
    {tStar : ℕ → ℝ} (htStar_tend : Tendsto (fun n => uAiry (c n) (tStar n)) atTop (𝓝 (CD.z k)))
    (htStar_zero : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) gs →
      gs (tStar n) = 0 ∧
      analyticOrderNatAt (psiTildeSrc C.src (c n) gs) (chartUT (c n) (tStar n) : ℂ) = 2)
    {r : ℝ} (hr_pos : 0 < r) (hr_a : CD.a < CD.z k - r) (hr_b : CD.z k + r < CD.b)
    (hr_sep : ∀ j : Fin CD.K, j ≠ k → r < |CD.z j - CD.z k|) :
    ∃ C_kr : ℝ, 0 < C_kr ∧ ∀ᶠ n in atTop,
      ∀ meas : SourceCrossingMeasure C.src (c n / 12),
        meas.ν (hbPrescribedSet s n ∪ Ici (constrainedThresholdS C.src (c n) (hbPrescribedSet s n) - η n))ᶜ = 0 →
        IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t)
          {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r} meas.ν ∧
        ∫ t in {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r},
            (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂meas.ν ≤
          C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
  classical
  let B : ℕ → ℝ := fun n => constrainedThresholdS C.src (c n) (hbPrescribedSet s n)
  let W : ℕ → Set ℝ := fun n => {t ∈ Ioi (0 : ℝ) | |uAiry (c n) t - CD.z k| ≤ r}
  have hr_sep' : ∀ j : Fin CD.K, CD.z j ≠ CD.z k → r < |CD.z j - CD.z k| := fun j hj =>
    hr_sep j (fun h => hj (congrArg CD.z h))
  obtain ⟨pad, hpad_pos, _, hpad_a, hpad_b, hpad_sep⟩ :=
    exists_pad_isolating CD.z hr_a hr_b hr_sep'
  obtain ⟨m_tm, hm_tm⟩ := CD.hS_sub H.tm H.tm_mem
  have hzk_lt : CD.z k < H.tm := lt_of_not_ge fun h => hkS ((CD.hS_top k).mpr h)
  have hzk_pad_lt : CD.z k + r + pad < H.tm := by
    have hne : CD.z m_tm ≠ CD.z k := by rw [← hm_tm]; exact hzk_lt.ne'
    have hsp := hpad_sep m_tm hne
    rw [← hm_tm, abs_of_pos (sub_pos.mpr hzk_lt)] at hsp
    linarith
  let M_win : ℝ := |CD.z k| + r + pad + 1
  let R_c : ℝ := M_win + 1
  obtain ⟨gs0, hgs0_we, hgs0_B, hDiff, hUnif0, _, hUnif2⟩ :=
    canonical_psiTilde_converges_src C H hc hs_pos hs_tend hB_tend (R := R_c) (by positivity)
  obtain ⟨C_pos, hCpos_pos, h_near⟩ :=
    near_opt_extremal_le_src C H CD hc hs_pos hs_tend hB_tend hη_nn hη_o hvag_near hgs0_we hgs0_B
  let m0 : ℝ := (iteratedDeriv 2 (normProfile H.G) (CD.z k : ℂ)).re / 2
  have hm0_pos : 0 < m0 := by dsimp [m0]; linarith [iteratedDeriv2_normProfile_pos H CD hkS]
  have hGd2_cont : Continuous (fun u : ℝ => (iteratedDeriv 2 (normProfile H.G) (u : ℂ)).re) := by
    have han1 : AnalyticOnNhd ℂ (deriv (normProfile H.G)) univ :=
      (normProfile_deriv_differentiable H).differentiableOn.analyticOnNhd isOpen_univ
    have h2_diff : Differentiable ℂ (iteratedDeriv 2 (normProfile H.G)) := by
      have heq : iteratedDeriv 2 (normProfile H.G) = deriv (deriv (normProfile H.G)) := by
        ext z; rw [iteratedDeriv_succ', iteratedDeriv_one]
      rw [heq]; exact differentiableOn_univ.mp han1.deriv.differentiableOn
    exact Complex.continuous_re.comp (h2_diff.continuous.comp Complex.continuous_ofReal)
  have hGd2_nhds : ∀ᶠ (u : ℝ) in 𝓝 (CD.z k), (3 / 2 : ℝ) * m0 < (iteratedDeriv 2 (normProfile H.G) (u : ℂ)).re := by
    refine hGd2_cont.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
    dsimp [m0]; linarith [iteratedDeriv2_normProfile_pos H CD hkS]
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.eventually_nhds_iff.mp hGd2_nhds
  let r_loc : ℝ := min (r1 / 2) (min (r / 2) (pad / 2))
  have hr_loc_pos : 0 < r_loc := by positivity
  let K_ann : Set ℝ := Icc (CD.z k - r - pad) (CD.z k + r + pad) \ Ioo (CD.z k - r_loc) (CD.z k + r_loc)
  have hK_comp : IsCompact K_ann := isCompact_Icc.diff isOpen_Ioo
  have hK_pos : ∀ u ∈ K_ann, 0 < (normProfile H.G (u : ℂ)).re := fun u hu => by
    refine normProfile_re_pos_of_mem_Icc H CD ⟨by linarith [hu.1.1, hpad_a], by linarith [hu.1.2, hpad_b]⟩
      (by linarith [hu.1.2, hzk_pad_lt]) fun j => ?_
    by_cases hjk : CD.z j = CD.z k
    · intro heq
      rw [heq, hjk] at hu
      exact hu.2 ⟨by linarith, by linarith⟩
    · have hk_sep := hpad_sep j hjk
      have hub : |u - CD.z k| ≤ r + pad := abs_le.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
      intro heq; rw [heq] at hub; linarith
  obtain ⟨δ_K, hδK_pos, hδK_lb⟩ := compact_pos_lower_bound H hK_comp hK_pos
  let m_low : ℝ := min (m0 / 2) (δ_K / (2 * (2 * (r + pad)) ^ 2))
  have hmlow_pos : 0 < m_low := by positivity
  obtain ⟨C_d, hCd, hmv_bds⟩ := virasoroDeltaChart_mvt_bounds
  have hCd_pos : 0 < C_d := lt_of_lt_of_le (half_pos cStar_pos) hCd
  obtain ⟨jac_c0, jac_lo, _, _, hjac_lo_pos, _, hjac_bds⟩ := jacRatio_bounds (show 0 ≤ M_win by positivity)
  obtain ⟨C_ut, c_ut, _, _, hC_ut⟩ := chartUT_sub_uAiry_err (show 0 ≤ M_win by positivity)
  obtain ⟨t_c0, _, ht_bds⟩ := uAiry_window_t_bounds (show 0 ≤ M_win by positivity)
  let C_kr : ℝ := (C_d ^ 2 / (jac_lo * m_low)) * C_pos + 1
  refine ⟨C_kr, by positivity, ?_⟩
  have htStar_pos := eventually_pos_of_uAiry_tendsto hc htStar_tend
  have huStar_tend := chartUT_tendsto_of_uAiry hc htStar_pos htStar_tend
  have hCerr : ∀ᶠ n in atTop, C_ut * (c n) ^ (-(2 / 3 : ℝ)) < pad / 2 := by
    have h0 : Tendsto (fun n => C_ut * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul C_ut
    exact h0.eventually (gt_mem_nhds (by positivity))
  have htm_gap : 0 < H.tm - (CD.z k + r) := by linarith
  rw [Metric.tendstoUniformlyOn_iff] at hUnif0 hUnif2
  filter_upwards [h_near, hgs0_we, hDiff, htStar_zero, hUnif0 (δ_K / 2) (half_pos hδK_pos),
    hUnif2 (m0 / 2) (half_pos hm0_pos), htStar_pos,
    huStar_tend.eventually (Metric.ball_mem_nhds (CD.z k) (lt_min (half_pos hr_loc_pos) (half_pos hpad_pos))),
    htStar_tend.eventually (Metric.ball_mem_nhds (CD.z k) (half_pos hpad_pos)),
    hB_tend.eventually (Metric.ball_mem_nhds H.tm (half_pos htm_gap)),
    eventually_pos_of_uAiry_tendsto hc hB_tend,
    hCerr, hc.eventually_ge_atTop (max jac_c0 (max c_ut (max t_c0 (max 1 (12 * C.a₀))))),
    virasoroAC_sq_eventually_ge hc R_c, hη_nn]
    with n hnear hwe hDiffn htz hU0 hU2 htS_pos huS_ball htuS_ball hBu hB_pos hCut hc_ge hVac hnn meas hν
  have hc_pos : 0 < c n := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))))
  have hsh12 : C.a₀ ≤ c n / 12 := by
    have := (le_max_right 1 _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))); linarith
  have hjac_c : jac_c0 ≤ c n := (le_max_left _ _).trans hc_ge
  have hcut : c_ut ≤ c n := (le_max_left _ _).trans ((le_max_right _ _).trans hc_ge)
  have htc : t_c0 ≤ c n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc_ge))
  obtain ⟨hint_IciB, _, h_gs_int⟩ := hnear meas hν
  let t_lo := c n * (xiStar / 2) ^ 2 / 3
  let t_hi := c n * (3 * xiStar / 2) ^ 2 / 3
  have ht_lo_pos : 0 < t_lo := by have := xiStar_pos; positivity
  have hW_sub : W n ⊆ Icc t_lo t_hi := fun t ht => by
    have hu_win : |uAiry (c n) t| ≤ M_win := by
      have := abs_le.mp ht.2
      dsimp [M_win]; exact abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩
    exact ht_bds htc ht.1 hu_win
  have ht_le : t_lo ≤ t_hi := by
    have hxi := xiStar_pos
    dsimp [t_lo, t_hi]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith) (by linarith)) hc_pos.le) (by norm_num)
  have hW_meas : MeasurableSet (W n) :=
    measurableSet_Ioi.inter ((continuous_abs.comp ((continuous_uAiry (c n)).sub continuous_const)).measurable measurableSet_Iic)
  have hint_W : IntegrableOn (fun t => (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t) (W n) meas.ν :=
    integrableOn_spectralWeightSrc_mul_of_continuousOn C hc_pos hsh12 ht_lo_pos ht_le meas hW_meas hW_sub
      (((continuous_id.sub continuous_const).pow 2)).continuousOn
  refine ⟨hint_W, ?_⟩
  let uS := chartUT (c n) (tStar n)
  have huS_loc : |uS - CD.z k| < r_loc / 2 := by
    have h := abs_lt.mp (by simpa [uS, Metric.mem_ball, Real.dist_eq] using huS_ball : |uS - CD.z k| < min (r_loc / 2) (pad / 2))
    exact abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) h.1, lt_of_lt_of_le h.2 (min_le_left _ _)⟩
  have huS_pad : |uS - CD.z k| < pad / 2 := by
    have h := abs_lt.mp (by simpa [uS, Metric.mem_ball, Real.dist_eq] using huS_ball : |uS - CD.z k| < min (r_loc / 2) (pad / 2))
    exact abs_lt.mpr ⟨by linarith [min_le_right (r_loc / 2) (pad / 2)], by linarith [min_le_right (r_loc / 2) (pad / 2)]⟩
  have htuS_win : |uAiry (c n) (tStar n)| ≤ M_win := by
    have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using htuS_ball : |uAiry (c n) (tStar n) - CD.z k| < pad / 2)
    dsimp [M_win]; exact abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩
  obtain ⟨_, hΔS, _⟩ := hC_ut hcut htS_pos htuS_win
  have huS_vac : |uS| ≤ virasoroAC (c n) ^ 2 := by
    have := abs_lt.mp huS_pad
    exact (abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩).trans
      ((show |CD.z k| + pad / 2 ≤ R_c by dsimp [R_c, M_win]; linarith).trans hVac)
  have huS_ball_c : (uS : ℂ) ∈ ball (0 : ℂ) (R_c + 2) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have := abs_lt.mp huS_pad
    have : |uS| ≤ R_c := abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩
    linarith
  have han_uS : AnalyticAt ℂ (psiTildeSrc C.src (c n) (gs0 n)) (uS : ℂ) :=
    (hDiffn.analyticOnNhd isOpen_ball) (uS : ℂ) huS_ball_c
  have hord2_uS : analyticOrderNatAt (psiTildeSrc C.src (c n) (gs0 n)) (uS : ℂ) = 2 := (htz (gs0 n) hwe).2
  obtain ⟨hψ0, hψ1⟩ := eq_zero_and_deriv_eq_zero_of_analyticOrderNatAt_two han_uS hord2_uS
  have hquad_loc : ∀ u ∈ Icc (CD.z k - r_loc) (CD.z k + r_loc),
      (m0 / 2) * (u - uS) ^ 2 ≤ (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re := by
    have hr_loc_le : r_loc ≤ r :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hr_pos.le))
    have huS_mem : uS ∈ Icc (CD.z k - r_loc) (CD.z k + r_loc) := by
      have := abs_lt.mp huS_loc; exact ⟨by linarith, by linarith⟩
    refine quad_lower_bound_of_holo hDiffn huS_mem (fun u hu => ?_) (by rw [hψ0, Complex.zero_re])
      (by rw [hψ1, Complex.zero_re]) (fun u hu => ?_)
    · simp only [Metric.mem_ball, Complex.dist_eq, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      have : |u| ≤ R_c := by
        dsimp [R_c, M_win]
        exact abs_le.mpr
          ⟨by linarith [neg_abs_le (CD.z k), hu.1, hpad_pos, hr_loc_le],
           by linarith [le_abs_self (CD.z k), hu.2, hpad_pos, hr_loc_le]⟩
      linarith
    · have hu_cb : (u : ℂ) ∈ closedBall (0 : ℂ) R_c := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        dsimp [R_c, M_win]
        exact abs_le.mpr
          ⟨by linarith [neg_abs_le (CD.z k), hu.1, hpad_pos, hr_loc_le],
           by linarith [le_abs_self (CD.z k), hu.2, hpad_pos, hr_loc_le]⟩
      have hu_ball : u ∈ ball (CD.z k) r1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h2 : r_loc ≤ r1 / 2 := min_le_left _ _
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hG2 := hr1_sub hu_ball
      have hdist : dist (iteratedDeriv 2 (normProfile H.G) (u : ℂ))
          (iteratedDeriv 2 (psiTildeSrc C.src (c n) (gs0 n)) (u : ℂ)) < m0 / 2 := hU2 (u : ℂ) hu_cb
      rw [dist_eq_norm] at hdist
      have hre := (Complex.abs_re_le_norm _).trans hdist.le
      rw [Complex.sub_re] at hre
      linarith [(abs_le.mp hre).2]
  have hW_sub_B : W n ⊆ Ici (B n) := fun t htW => by
    have hBu_gt : CD.z k + r < uAiry (c n) (B n) := by
      have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hBu :
        |uAiry (c n) (B n) - H.tm| < (H.tm - (CD.z k + r)) / 2)
      linarith
    have hu_le : uAiry (c n) t ≤ CD.z k + r := by linarith [(abs_le.mp htW.2).2]
    by_contra hlt
    rw [mem_Ici, not_le] at hlt
    have := uAiry_antitoneOn hc_pos htW.1.le hB_pos.le hlt.le
    linarith
  have h_pt : ∀ t ∈ W n,
      (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ≤
        (C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3) * (gs0 n t / (2 * Real.pi)) := by
    intro t htW
    have ht_pos : 0 < t := htW.1
    have hu_win : |uAiry (c n) t| ≤ M_win := by
      have := abs_le.mp htW.2
      dsimp [M_win]; exact abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩
    obtain ⟨_, hΔt, herrt⟩ := hC_ut hcut ht_pos hu_win
    let u := chartUT (c n) t
    have hu_close : |u - CD.z k| ≤ r + pad / 2 := by
      have h1 := abs_le.mp htW.2
      have h2 := abs_lt.mp (herrt.trans_lt hCut)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu_vac : |u| ≤ virasoroAC (c n) ^ 2 := by
      have h1 := abs_le.mp hu_close
      exact (abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩).trans
        ((show |CD.z k| + (r + pad / 2) ≤ R_c by dsimp [R_c, M_win]; linarith).trans hVac)
    have ht_diff_sq : (t - tStar n) ^ 2 ≤ (C_d * (c n) ^ ((1 : ℝ) / 3)) ^ 2 * (u - uS) ^ 2 := by
      have h_abs : |t - tStar n| ≤ C_d * (c n) ^ ((1 : ℝ) / 3) * |u - uS| := by
        rcases le_total u uS with hle | hge
        · have hm := (hmv_bds hc_pos hu_vac huS_vac hle).2
          rw [hΔt, hΔS] at hm
          rw [abs_of_nonneg (sub_nonneg.mpr (by
            by_contra hlt; push Not at hlt
            have := (hmv_bds hc_pos hu_vac huS_vac hle).1
            rw [hΔt, hΔS] at this
            have hc13_nn : 0 ≤ (cStar / 2) * (c n) ^ ((1 : ℝ) / 3) := by have := cStar_pos; positivity
            linarith [mul_nonneg hc13_nn (sub_nonneg.mpr hle)])),
            abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith
        · have hm := (hmv_bds hc_pos huS_vac hu_vac hge).2
          rw [hΔS, hΔt] at hm
          rw [abs_of_nonpos (sub_nonpos.mpr (by
            have h1 := (hmv_bds hc_pos huS_vac hu_vac hge).1
            rw [hΔS, hΔt] at h1
            have hc13_nn : 0 ≤ (cStar / 2) * (c n) ^ ((1 : ℝ) / 3) := by have := cStar_pos; positivity
            linarith [mul_nonneg hc13_nn (sub_nonneg.mpr hge)])),
            abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith
      calc (t - tStar n) ^ 2 = |t - tStar n| ^ 2 := (sq_abs _).symm
        _ ≤ (C_d * (c n) ^ ((1 : ℝ) / 3) * |u - uS|) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (t - tStar n), (by positivity : 0 ≤ C_d * (c n) ^ ((1 : ℝ) / 3) * |u - uS|)]) h_abs
        _ = (C_d * (c n) ^ ((1 : ℝ) / 3)) ^ 2 * (u - uS) ^ 2 := by rw [mul_pow, sq_abs]
    have hψ_lb : m_low * (u - uS) ^ 2 ≤ (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re := by
      by_cases hloc : u ∈ Ioo (CD.z k - r_loc) (CD.z k + r_loc)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
          (hquad_loc u ⟨hloc.1.le, hloc.2.le⟩)
      · have hu_K : u ∈ K_ann := ⟨⟨by linarith [(abs_le.mp hu_close).1], by linarith [(abs_le.mp hu_close).2]⟩, hloc⟩
        have hG_lb := hδK_lb u hu_K
        have hu_cb : (u : ℂ) ∈ closedBall (0 : ℂ) R_c := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          have h1 := abs_le.mp hu_close
          exact abs_le.mpr ⟨by linarith [neg_abs_le (CD.z k)], by linarith [le_abs_self (CD.z k)]⟩
        have hdist : dist (normProfile H.G (u : ℂ)) (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)) < δ_K / 2 :=
          hU0 (u : ℂ) hu_cb
        rw [dist_eq_norm] at hdist
        have hre := (Complex.abs_re_le_norm _).trans hdist.le
        rw [Complex.sub_re] at hre
        have hψ_ge : δ_K / 2 ≤ (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re := by linarith [(abs_le.mp hre).2]
        have hu_diff_bd : (u - uS) ^ 2 ≤ (2 * (r + pad)) ^ 2 := by
          have h1 := abs_le.mp hu_close
          have h2 := abs_lt.mp huS_pad
          exact sq_le_sq' (by linarith) (by linarith)
        have hmul_le : (δ_K / (2 * (2 * (r + pad)) ^ 2)) * (u - uS) ^ 2 ≤ δ_K / 2 := by
          have hden : 0 < 2 * (r + pad) := by positivity
          calc (δ_K / (2 * (2 * (r + pad)) ^ 2)) * (u - uS) ^ 2
              ≤ (δ_K / (2 * (2 * (r + pad)) ^ 2)) * (2 * (r + pad)) ^ 2 :=
                mul_le_mul_of_nonneg_left hu_diff_bd (by positivity)
            _ = δ_K / 2 := by field_simp [hden.ne']
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hmul_le.trans hψ_ge)
    have hgs_eq := gs_div_two_pi_eq_jacRatio_src C hc_pos hsh12 ht_pos hwe.1 hwe.2.1 hu_vac hΔt
    have hjac := (hjac_bds hjac_c ht_pos hu_win hu_vac).1
    have hsw_pos : 0 < spectralWeightSrc C.src (c n) t := spectralWeightSrc_pos hc_pos (by linarith only [hsh12]) ht_pos
    have hrpow_sq : ((c n) ^ ((1 : ℝ) / 3)) ^ 2 = (c n) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((c n) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hc_pos.le]
      norm_num
    rw [hgs_eq]
    have h1 : (u - uS) ^ 2 ≤ (1 / (jac_lo * m_low)) * (jacRatio (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re) := by
      have hψ_nn : 0 ≤ (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re :=
        (mul_nonneg hmlow_pos.le (sq_nonneg _)).trans hψ_lb
      have hs1 := mul_le_mul hψ_lb hjac hjac_lo_pos.le hψ_nn
      calc (u - uS) ^ 2 = (m_low * (u - uS) ^ 2 * jac_lo) / (jac_lo * m_low) := by
            field_simp [hjac_lo_pos.ne', hmlow_pos.ne']
        _ ≤ ((psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re * jacRatio (c n) t) / (jac_lo * m_low) :=
            div_le_div_of_nonneg_right hs1 (mul_pos hjac_lo_pos hmlow_pos).le
        _ = (1 / (jac_lo * m_low)) * (jacRatio (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re) := by ring
    calc (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t
        ≤ ((C_d * (c n) ^ ((1 : ℝ) / 3)) ^ 2 * (u - uS) ^ 2) * spectralWeightSrc C.src (c n) t :=
          mul_le_mul_of_nonneg_right ht_diff_sq hsw_pos.le
      _ = C_d ^ 2 * (c n) ^ ((2 : ℝ) / 3) * spectralWeightSrc C.src (c n) t * (u - uS) ^ 2 := by
          rw [mul_pow, hrpow_sq]; ring
      _ ≤ C_d ^ 2 * (c n) ^ ((2 : ℝ) / 3) * spectralWeightSrc C.src (c n) t *
            ((1 / (jac_lo * m_low)) * (jacRatio (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3) *
            (jacRatio (c n) t * spectralWeightSrc C.src (c n) t * (psiTildeSrc C.src (c n) (gs0 n) (u : ℂ)).re) := by ring
  have hint_gs_div : IntegrableOn (fun t => gs0 n t / (2 * Real.pi)) (Ici (B n)) meas.ν :=
    hint_IciB.div_const _
  have hc13_pos : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
  have hc23_div : (c n) ^ ((2 : ℝ) / 3) / (c n) ^ ((1 : ℝ) / 3) = (c n) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_sub hc_pos]; norm_num
  calc ∫ t in W n, (t - tStar n) ^ 2 * spectralWeightSrc C.src (c n) t ∂meas.ν
      ≤ ∫ t in W n, ((C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3)) * (gs0 n t / (2 * Real.pi)) ∂meas.ν := by
        refine setIntegral_mono_on hint_W ((hint_gs_div.mono_set hW_sub_B).const_mul _) hW_meas
          (fun t ht => by simpa [mul_assoc] using h_pt t ht)
    _ = ((C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3)) *
          ∫ t in W n, gs0 n t / (2 * Real.pi) ∂meas.ν := integral_const_mul _ _
    _ ≤ ((C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3)) *
          ∫ t in Ici (B n), gs0 n t / (2 * Real.pi) ∂meas.ν := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_gs_div ?_
          (Eventually.of_forall hW_sub_B)) (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact div_nonneg (hwe.2.2.2 t (Or.inr ht)) Real.two_pi_pos.le
    _ ≤ ((C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3)) * (C_pos * η n / (c n) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left h_gs_int (by positivity)
    _ = ((C_d ^ 2 / (jac_lo * m_low)) * C_pos) * (c n) ^ ((1 : ℝ) / 3) * η n := by
        calc ((C_d ^ 2 / (jac_lo * m_low)) * (c n) ^ ((2 : ℝ) / 3)) * (C_pos * η n / (c n) ^ ((1 : ℝ) / 3))
            = ((C_d ^ 2 / (jac_lo * m_low)) * C_pos) * ((c n) ^ ((2 : ℝ) / 3) / (c n) ^ ((1 : ℝ) / 3)) * η n := by ring
          _ = ((C_d ^ 2 / (jac_lo * m_low)) * C_pos) * (c n) ^ ((1 : ℝ) / 3) * η n := by rw [hc23_div]
    _ ≤ C_kr * (c n) ^ ((1 : ℝ) / 3) * η n := by
        rw [mul_assoc, mul_assoc C_kr]
        exact mul_le_mul_of_nonneg_right (by dsimp [C_kr]; linarith) (mul_nonneg hc13_pos.le hnn)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_mass_first_moment_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_mass_first_moment_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_mass_second_moment_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_mass_second_moment_src

end FormalResearch.ModularBootstrap.Mixtures
