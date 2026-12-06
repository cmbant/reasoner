module

public import FormalResearch.ModularBootstrap.Mixtures.SourceWeakExtremal
public import FormalResearch.ModularBootstrap.Duality.Primal.HbClusters

/-!
# Common-source weak extremals on prescribed sites (`dsl:hb-clusters`, setup)

Source analogues of the weak-extremal dictionary, the `bl:norm` limit and the Hurwitz window isolation of `Duality/Primal/HbClusters`.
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

/-- Normalised source weak extremal at charge `c` on `F ∪ [B, ∞)`: the common-source form of the
fixed-weight `FixedWeight.IsWeakExtremal` (`ds:primal`). -/
def IsSourceWeakExtremalOn (src : ShiftSource) (c : ℝ) (F : Set ℝ) (B : ℝ) (gs : ℝ → ℝ) : Prop :=
  TestClass src (c / 12) gs ∧ src.cardyNorm (c / 12) gs = 1 ∧
    src.gVac (c / 12) gs = 0 ∧ ∀ t ∈ F ∪ Ici B, 0 ≤ gs t

lemma IsSourceWeakExtremalOn.slackFeasible {C : CommonSource} {c : ℝ} {F : Set ℝ} {B : ℝ}
    {gs : ℝ → ℝ} (h : IsSourceWeakExtremalOn C.src c F B gs) :
    C.src.IsSlackFeasible (c / 12) B 0 gs := by
  have hgV0 : ∫ t in Ioi (0 : ℝ), gs t * C.src.cardyV (c / 12) t = 0 := by
    have hvac : C.src.gVac (c / 12) gs = -2 * Real.pi * ∫ t in Ioi (0 : ℝ), gs t * C.src.cardyV (c / 12) t := rfl
    rw [h.2.2.1] at hvac
    nlinarith [Real.pi_pos]
  exact ⟨h.1, by rw [h.2.1]; exact zero_lt_one, by simp [hgV0], fun t ht => h.2.2.2 t (Or.inr ht)⟩

lemma weightSrc_eq_jAiry_mul {C : CommonSource} {c : ℝ} (hc : 0 < c) (ha : C.a₀ ≤ c / 12) {t : ℝ}
    (ht : 0 < t) :
    1 / (2 * π * C.src.cardyV (c / 12) t) = jAiry c t * spectralWeightSrc C.src c t := by
  have hJ := (jAiry_pos hc ht).ne'
  have hV := ((C.at_ ha).pos_V ht).ne'
  unfold spectralWeightSrc
  field_simp

lemma psiTildeSrc_pref_pos (C : CommonSource) {c' : ℝ} (hc' : 0 < c')
    (hsh : C.a₀ ≤ c' / 12) {g : ℝ → ℝ} (hM : 0 < C.src.cardyNorm (c' / 12) g)
    {u : ℝ} (hu : |u| ≤ virasoroAC c' ^ 2) :
    0 < (C.src.cardyNorm (c' / 12) g)⁻¹ * (-(deriv (virasoroDeltaChart c') u)) *
      C.src.cardyV (c' / 12) (virasoroDeltaChart c' u) := by
  obtain ⟨_, _, hderiv⟩ := virasoroDeltaChart_deriv_abs_bounds
  have hd_pos : 0 < -deriv (virasoroDeltaChart c') u :=
    lt_of_lt_of_le (mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc' _)) (hderiv hc' hu).1
  have ht_pos : 0 < virasoroDeltaChart c' u := virasoroDeltaChart_pos hc' hu
  have hV_pos : 0 < C.src.cardyV (c' / 12) (virasoroDeltaChart c' u) := (C.at_ hsh).pos_V ht_pos
  positivity

lemma psiTildeSrc_re_pos_iff (C : CommonSource) {c' : ℝ} (hc' : 0 < c')
    (hsh : C.a₀ ≤ c' / 12) {g : ℝ → ℝ} (hg : TestClass C.src (c' / 12) g)
    (hM : 0 < C.src.cardyNorm (c' / 12) g) {u : ℝ} (hu : |u| ≤ virasoroAC c' ^ 2) :
    0 < (psiTildeSrc C.src c' g (u : ℂ)).re ↔ 0 < g (virasoroDeltaChart c' u) := by
  have hre := psiTildeSrc_re_ofReal C.src hc' hg hu
  have hpf := psiTildeSrc_pref_pos C hc' hsh hM hu
  have hre_eq : (psiTildeSrc C.src c' g (u : ℂ)).re =
      ((C.src.cardyNorm (c' / 12) g)⁻¹ * (-(deriv (virasoroDeltaChart c') u)) *
        C.src.cardyV (c' / 12) (virasoroDeltaChart c' u)) * g (virasoroDeltaChart c' u) := by
    rw [hre]; ring
  rw [hre_eq]
  exact mul_pos_iff_of_pos_left hpf

lemma weakExtremalOn_blnorm_src (C : CommonSource) (H : HermiteBiehlerData)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ}
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    {B : ℕ → ℝ} (hB_tend : Tendsto (fun n => uAiry (c n) (B n)) atTop (𝓝 H.tm))
    {gs : ℕ → ℝ → ℝ} (hgs : ∀ᶠ n in atTop, IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n) (B n) (gs n)) :
    Tendsto (fun n => chartUT (c n) (B n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c n) (gs n))
        (normProfile H.G) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) := by
  have hB_pos := eventually_pos_of_uAiry_tendsto hc hB_tend
  obtain ⟨CB, cB, _, hcB1, hCB⟩ := chartUT_sub_uAiry_err (show 0 ≤ |H.tm| + 1 by positivity)
  have hB_chart : Tendsto (fun n => chartUT (c n) (B n)) atTop (𝓝 H.tm) := by
    have hev : ∀ᶠ n in atTop, |uAiry (c n) (B n) - chartUT (c n) (B n)| ≤ CB * (c n) ^ (-(2 / 3 : ℝ)) := by
      have hbd := hB_tend.eventually (Metric.ball_mem_nhds H.tm zero_lt_one)
      filter_upwards [hc.eventually_ge_atTop cB, hB_pos, hbd] with n hcn hBn hball
      have huM : |uAiry (c n) (B n)| ≤ |H.tm| + 1 := by
        rw [Real.dist_eq] at hball
        calc |uAiry (c n) (B n)| = |(uAiry (c n) (B n) - H.tm) + H.tm| := by ring_nf
          _ ≤ |uAiry (c n) (B n) - H.tm| + |H.tm| := abs_add_le _ _
          _ ≤ 1 + |H.tm| := by linarith
          _ = |H.tm| + 1 := by ring
      exact (hCB hcn hBn huM).2.2
    have hzero : Tendsto (fun n => uAiry (c n) (B n) - chartUT (c n) (B n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => CB * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul CB
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0 ?_ ?_
      · filter_upwards [hev] with n hn; linarith [(abs_le.mp hn).1]
      · filter_upwards [hev] with n hn; linarith [(abs_le.mp hn).2]
    simpa using hB_tend.sub hzero
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, B n ≤ virasoroDeltaChart (c n) (-K) := by
    refine ⟨|H.tm| + 1, by positivity, ?_⟩
    have hball_u := hB_tend.eventually (Metric.ball_mem_nhds H.tm zero_lt_one)
    filter_upwards [hc.eventually_ge_atTop cB, hB_pos, hball_u,
      virasoroAC_sq_eventually_ge hc (|H.tm| + 1),
      hB_chart.eventually (Metric.ball_mem_nhds H.tm zero_lt_one)] with n hcn hBn hbu hac hbc
    have hc_pos : 0 < c n := lt_of_lt_of_le zero_lt_one (hcB1.trans hcn)
    have huM : |uAiry (c n) (B n)| ≤ |H.tm| + 1 := by
      rw [Real.dist_eq, abs_lt] at hbu
      rw [abs_le]; constructor <;> linarith [neg_abs_le H.tm, le_abs_self H.tm]
    have hΔB := (hCB hcn hBn huM).2.1
    have h_ge : -(|H.tm| + 1) ≤ chartUT (c n) (B n) := by
      rw [Real.dist_eq, abs_lt] at hbc
      linarith [neg_abs_le H.tm]
    have h_le : chartUT (c n) (B n) ≤ |H.tm| + 1 := by
      rw [Real.dist_eq, abs_lt] at hbc
      linarith [le_abs_self H.tm]
    have hanti := (virasoroDeltaChart_strictAnti hc_pos).antitoneOn
    rw [← hΔB]
    exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith [h_ge], h_le.trans hac⟩ h_ge
  have hnode : ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ gs n (virasoroDeltaChart (c n) (ũ n)) :=
    exists_nodes_of_sites H hc hs_tend fun i => by
      filter_upwards [hgs] with n hwe
      exact hwe.2.2.2 _ (Or.inl ⟨i, rfl⟩)
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (B n) 0 (gs n) :=
    hgs.mono fun _ hn => hn.slackFeasible
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hbl := (hb_blnorm_src C Q H hc tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl) hsf hK hnode).2
    (fun x hx => hB_chart.eventually (le_mem_nhds hx))
  exact ⟨hB_chart, hbl.2.1⟩

lemma spectralMeasureSrc_bump_pos (C : CommonSource) {c : ℝ} (hc : 0 < c)
    (hsh : C.a₀ ≤ c / 12) (ν : Measure ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {U : Set ℝ} (hU_supp : ∀ u ∉ U, f u = 0)
    (hpos : 0 < ∫ u, f u ∂(spectralMeasureSrc C.src c ν)) :
    0 < ν (Ioi (0 : ℝ) ∩ uAiry c ⁻¹' U) := by
  rw [integral_spectralMeasureSrc C hc (by linarith only [hsh]) ν hf] at hpos
  by_contra h0
  have hnull : ν (Ioi (0 : ℝ) ∩ uAiry c ⁻¹' U) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
  have hae : ∀ᵐ t ∂(ν.restrict (Ioi (0 : ℝ))), spectralWeightSrc C.src c t * f (uAiry c t) = 0 := by
    have h1 := ae_restrict_of_ae (μ := ν) (s := Ioi (0 : ℝ))
      (measure_eq_zero_iff_ae_notMem.1 hnull)
    have h2 := ae_restrict_mem (μ := ν) (measurableSet_Ioi (a := (0 : ℝ)))
    filter_upwards [h1, h2] with t ht1 ht2
    have hnot : uAiry c t ∉ U := fun hu => ht1 ⟨ht2, hu⟩
    rw [hU_supp _ hnot, mul_zero]
  have hzero : ∫ t in Ioi (0 : ℝ), spectralWeightSrc C.src c t * f (uAiry c t) ∂ν = 0 :=
    integral_eq_zero_of_ae hae
  linarith

lemma hurwitz_window_isolation_src (C : CommonSource) (H : HermiteBiehlerData)
    (CD : HbClusterData H) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {s : HbNodes H → ℕ → ℝ} (_hs_pos : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 < s i n)
    (hs_tend : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c n) (s i n)) atTop (𝓝 i.1))
    (hB_tend : Tendsto (fun n => uAiry (c n) (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)))
      atTop (𝓝 H.tm))
    {gs : ℕ → ℝ → ℝ} (hgs : ∀ᶠ n in atTop,
      IsSourceWeakExtremalOn C.src (c n) (hbPrescribedSet s n)
        (constrainedThresholdS C.src (c n) (hbPrescribedSet s n)) (gs n))
    {r : ℝ} (hr0 : 0 < r)
    (hr_win : ∀ k : Fin CD.K, CD.a < CD.z k - 2 * r ∧ CD.z k + 2 * r < CD.b)
    (hr_sep : ∀ j k : Fin CD.K, j ≠ k → 4 * r ≤ |CD.z j - CD.z k|) :
    ∀ᶠ n in atTop,
      let R_m : ℝ := ↑(Nat.ceil (max |CD.a| |CD.b| + 2 * r + 2)) + 1
      DifferentiableOn ℂ (psiTildeSrc C.src (c n) (gs n)) (ball (0 : ℂ) R_m) ∧
      (∀ u : ℝ, u ∈ Icc CD.a CD.b → (∀ k : Fin CD.K, (u : ℂ) ∉ ball (CD.z k : ℂ) r) →
        psiTildeSrc C.src (c n) (gs n) (u : ℂ) ≠ 0) ∧
      (∀ k : Fin CD.K,
        (∀ w ∈ sphere (CD.z k : ℂ) r, psiTildeSrc C.src (c n) (gs n) w ≠ 0) ∧
        zeroCount (psiTildeSrc C.src (c n) (gs n)) (CD.z k : ℂ) r =
          if CD.z k ∈ H.S then 1 else 2) := by
  let m : ℕ := Nat.ceil (max |CD.a| |CD.b| + 2 * r + 2)
  let R_m : ℝ := (m : ℝ) + 1
  have hm_ge : max |CD.a| |CD.b| + 2 * r + 2 ≤ R_m := by
    have := Nat.le_ceil (max |CD.a| |CD.b| + 2 * r + 2)
    dsimp [R_m]; linarith
  have hRm_pos : 0 < R_m := by positivity
  let U : Set ℂ := ball (0 : ℂ) R_m
  have hU_open : IsOpen U := isOpen_ball
  obtain ⟨hB_chart, hbl⟩ := weakExtremalOn_blnorm_src C H hc hs_tend hB_tend hgs
  have hloc : TendstoLocallyUniformlyOn (fun n => psiTildeSrc C.src (c n) (gs n))
      (normProfile H.G) atTop U :=
    (hbl m).tendstoLocallyUniformlyOn.mono ball_subset_closedBall
  have hDiff_ev : ∀ᶠ n in atTop, DifferentiableOn ℂ (psiTildeSrc C.src (c n)  (gs n)) U := by
    obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
    have hD := Q.hr1_pos
    filter_upwards [hc.eventually_ge_atTop Q.cQ,
      chartAC_sq_eventually_ge hD hc R_m, hgs] with n hcn hAc hwe
    have hcpos : 0 < c n := lt_of_lt_of_le (by norm_num) (Q.hcQ_10000.trans hcn)
    have hsub : U ⊆ psiDom (c n) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hAc)).trans
        (Q.closedBall_subset_psiDom hcpos)
    exact ((Q.analytic hcn hwe.1).mono hsub).differentiableOn
  have hCont_ev : ∀ᶠ n in atTop, ContinuousOn (psiTildeSrc C.src (c n) (gs n)) U :=
    hDiff_ev.mono fun _ hd => hd.continuousOn
  have hG_diff : DifferentiableOn ℂ (normProfile H.G) U :=
    (normProfile_differentiable (hbExtremalProfile H)).differentiableOn
  let K_seg : Set ℂ := Complex.ofReal '' Icc CD.a CD.b
  have hK_seg : IsCompact K_seg := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K_seg ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hab : |u| ≤ max |CD.a| |CD.b| :=
      abs_le.mpr ⟨by linarith [neg_abs_le CD.a, le_max_left |CD.a| |CD.b|, hu.1],
        by linarith [le_abs_self CD.b, le_max_right |CD.a| |CD.b|, hu.2]⟩
    linarith
  let W : Set ℂ := ⋃ k : Fin CD.K, ball (CD.z k : ℂ) r
  have hW_open : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have hK_zeros : ∀ w ∈ K_seg, normProfile H.G w = 0 → w ∈ W := by
    rintro _ ⟨u, hu, rfl⟩ hw0
    obtain ⟨k, hk⟩ := (CD.hzero_win (u : ℂ) (by simpa using hu)).mp hw0
    exact mem_iUnion.mpr ⟨k, hk ▸ mem_ball_self hr0⟩
  have hOff := hurwitz_no_zeros_off hU_open hloc hCont_ev hK_seg hK_sub hW_open hK_zeros
  have hDiscs : ∀ k : Fin CD.K, ∀ᶠ n in atTop,
      (∀ w ∈ sphere (CD.z k : ℂ) r, psiTildeSrc C.src (c n) (gs n) w ≠ 0) ∧
      zeroCount (psiTildeSrc C.src (c n) (gs n)) (CD.z k : ℂ) r =
        if CD.z k ∈ H.S then 1 else 2 := by
    intro k
    let R' : ℝ := r + r / 2
    have hrR' : r < R' := by dsimp [R']; linarith
    have hballR' : ball (CD.z k : ℂ) R' ⊆ U := by
      intro w hw
      rw [mem_ball] at hw
      rw [mem_ball_zero_iff]
      have hzk : ‖(CD.z k : ℂ)‖ ≤ max |CD.a| |CD.b| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hz_in : CD.z k ∈ Icc CD.a CD.b :=
          ⟨by linarith [(hr_win k).1], by linarith [(hr_win k).2]⟩
        exact abs_le.mpr ⟨by linarith [neg_abs_le CD.a, le_max_left |CD.a| |CD.b|, hz_in.1],
          by linarith [le_abs_self CD.b, le_max_right |CD.a| |CD.b|, hz_in.2]⟩
      calc ‖w‖ ≤ ‖w - (CD.z k : ℂ)‖ + ‖(CD.z k : ℂ)‖ := norm_le_norm_sub_add w (CD.z k : ℂ)
        _ < R' + max |CD.a| |CD.b| := by
            linarith [show dist w (CD.z k : ℂ) = ‖w - (CD.z k : ℂ)‖ from dist_eq_norm w _]
        _ ≤ R_m := by dsimp [R']; linarith
    have hne_sph : ∀ w ∈ sphere (CD.z k : ℂ) r, normProfile H.G w ≠ 0 := by
      intro w hw hw0
      rw [mem_sphere, dist_eq_norm] at hw
      have hre : w.re ∈ Icc CD.a CD.b := by
        have h1 : |w.re - CD.z k| ≤ r := by
          calc |w.re - CD.z k| = |(w - (CD.z k : ℂ)).re| := by simp
            _ ≤ ‖w - (CD.z k : ℂ)‖ := Complex.abs_re_le_norm _
            _ = r := hw
        have := abs_le.mp h1
        exact ⟨by linarith [(hr_win k).1], by linarith [(hr_win k).2]⟩
      obtain ⟨j, hj⟩ := (CD.hzero_win w hre).mp hw0
      by_cases hjk : j = k
      · rw [hj, hjk, sub_self, norm_zero] at hw; linarith
      · have hdist : 4 * r ≤ ‖(CD.z j : ℂ) - (CD.z k : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hr_sep j k hjk
        rw [hj] at hw; linarith
    have hne_off : ∀ w ∈ ball (CD.z k : ℂ) R', w ≠ (CD.z k : ℂ) → normProfile H.G w ≠ 0 := by
      intro w hw hne hw0
      rw [mem_ball, dist_eq_norm] at hw
      have hre : w.re ∈ Icc CD.a CD.b := by
        have h1 : |w.re - CD.z k| ≤ R' := by
          calc |w.re - CD.z k| = |(w - (CD.z k : ℂ)).re| := by simp
            _ ≤ ‖w - (CD.z k : ℂ)‖ := Complex.abs_re_le_norm _
            _ ≤ R' := hw.le
        have h12 := abs_le.mp h1
        dsimp [R'] at h12
        exact ⟨by linarith [h12.1, (hr_win k).1], by linarith [h12.2, (hr_win k).2]⟩
      obtain ⟨j, hj⟩ := (CD.hzero_win w hre).mp hw0
      by_cases hjk : j = k
      · exact hne (hj.trans (by rw [hjk]))
      · have hdist : 4 * r ≤ ‖(CD.z j : ℂ) - (CD.z k : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hr_sep j k hjk
        rw [hj] at hw; dsimp [R'] at hw; linarith
    have hzc_G : zeroCount (normProfile H.G) (CD.z k : ℂ) r =
        if CD.z k ∈ H.S then 1 else 2 := by
      rw [zeroCount_eq_orderNat (hG_diff.mono hballR') hr0 hrR' hrR'
        (fun w hw0 hwR => hne_off w (mem_ball.mpr hwR) (dist_pos.mp hw0)), CD.hord k]
    filter_upwards [hurwitz_zeroCount hU_open hloc hDiff_ev hG_diff hr0 hrR' hballR' hne_sph]
      with n ⟨hsph, hzc⟩
    exact ⟨hsph, hzc.trans hzc_G⟩
  filter_upwards [hDiff_ev, hOff, eventually_all.2 hDiscs] with n hD hO hDi
  dsimp only
  refine ⟨hD, fun u hu hnot => ?_, hDi⟩
  exact hO (u : ℂ) ⟨⟨u, hu, rfl⟩, fun hw => by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    exact hnot k hk⟩

end FormalResearch.ModularBootstrap.Mixtures
