module

public import FormalResearch.SignUncertainty.HankelAttainment

/-!
# Attainment of the site-constrained Hankel threshold for arbitrary sets of positive sites (`gt:7.9a` (3))

`general_theorems.tex`, Proposition 7.9a (3): "Attainment also holds with additional nonnegative sign constraints on any
fixed set of positive sites, whenever the feasible class is nonempty." `HankelAttainment` (`HbMultilevelDefs.lean`) takes
a `Finset ℝ`. This leaf states and proves it for every `sites : Set ℝ` of positive points (no closedness or
boundedness is needed: the constraint passes to the locally uniform limit pointwise). The proof is that of
`hankelAttainment_proved` with membership in `sites` read in `Set ℝ` (the private lemmas of `HankelAttainment.lean` are
re-stated here). The Finset form is recovered by `isHankelSetMinimizer_coe_iff` and `hankelAttainment_of_set`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-- `IsHankelSiteMinimizer` for an arbitrary set of sites. -/
structure IsHankelSetMinimizer (c ε : ℝ) (sites : Set ℝ) (T : ℝ) (f : ℝ → ℝ) : Prop where
  feasible : IsHankelFeasible c ε T f
  sites_nonneg : ∀ s ∈ sites, 0 ≤ f s
  least : ∀ (T' : ℝ) (f' : ℝ → ℝ), IsHankelFeasible c ε T' f' → (∀ s ∈ sites, 0 ≤ f' s) → T ≤ T'

/-- For a finite set of sites the two minimizer notions agree. -/
theorem isHankelSetMinimizer_coe_iff {c ε : ℝ} {sites : Finset ℝ} {T : ℝ} {f : ℝ → ℝ} :
    IsHankelSetMinimizer c ε (sites : Set ℝ) T f ↔ IsHankelSiteMinimizer c ε sites T f :=
  ⟨fun h => ⟨h.feasible, h.sites_nonneg, h.least⟩, fun h => ⟨h.feasible, h.sites_nonneg, h.least⟩⟩

private lemma hankelRho0_integrableOn_Ioc' {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    IntegrableOn (hankelRho0 c) (Ioc 0 R) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (by linarith : -1 < c - 1))
  exact hint.const_mul ((2 * π) ^ c / Real.Gamma c)


lemma hankel_feasible_pos_set {c ε T : ℝ} (hc : 1 / 2 < c) (hε : ε = 1 ∨ ε = -1)
    {f : ℝ → ℝ} (hf : IsHankelFeasible c ε T f) : 0 < T := by
  have hc0 : 0 < c := by linarith
  by_contra hT
  push Not at hT
  have hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ f s := fun s hs => hf.tail_nonneg s (by linarith)
  have hint0 : ∫ s in Ioi (0 : ℝ), f s * hankelRho0 c s ≤ 0 := by
    have h0 := hf.eigen 0 self_mem_Ici
    rw [besselHankelTransform_zero hc0] at h0
    linarith [hf.origin_sign]
  have hint_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), f s * hankelRho0 c s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (hnonneg s hs) (hankelRho0_nonneg hc0 hs.le)
  have hint_eq : ∫ s in Ioi (0 : ℝ), f s * hankelRho0 c s = 0 := le_antisymm hint0 hint_nn
  have hcont_on : ContinuousOn (fun s => f s * hankelRho0 c s) (Ioi 0) :=
    (hf.cont.mono Ioi_subset_Ici_self).mul (continuousOn_hankelRho0 c)
  have h_ae : (fun s => f s * hankelRho0 c s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
        mul_nonneg (hnonneg s hs) (hankelRho0_nonneg hc0 hs.le)) hf.int).mp hint_eq
  have hf_pos_zero : ∀ s : ℝ, 0 < s → f s = 0 := fun s hs => by
    have hmul0 : f s * hankelRho0 c s = 0 := by
      by_contra hnz
      have hpos : 0 < f s * hankelRho0 c s :=
        lt_of_le_of_ne (mul_nonneg (hnonneg s hs) (hankelRho0_nonneg hc0 hs.le)) (Ne.symm hnz)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_on s hs)
        (f s * hankelRho0 c s / 2) (by linarith)
      let a : ℝ := max (s / 2) (s - δ / 2)
      let b' : ℝ := s + δ / 2
      have ha_pos : 0 < a := lt_max_of_lt_left (by linarith)
      have hab : a < b' := by dsimp [a, b']; exact max_lt (by linarith) (by linarith)
      have hsub : Ioo a b' ⊆ {x : ℝ | f x * hankelRho0 c x ≠ 0} := fun x hx => by
        have hx0 : 0 < x := lt_trans ha_pos hx.1
        dsimp [a, b'] at hx
        have hdist : dist x s < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> [linarith [le_max_right (s / 2) (s - δ / 2), hx.1]; linarith [hx.2]]
        have hb := (abs_lt.mp (by simpa [Real.dist_eq] using hball hx0 hdist)).1
        exact ne_of_gt (by linarith)
      have hsub_pos : Ioo a b' ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans ha_pos hx.1
      have hvol0 : (volume.restrict (Ioi (0 : ℝ))) (Ioo a b') = 0 :=
        measure_mono_null hsub (ae_iff.mp h_ae)
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_pos, Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at hvol0
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_right (hankelRho0_pos hc0 hs).ne'
  have hf_zero : ∀ Δ : ℝ, 0 ≤ Δ → f Δ = 0 := fun Δ hΔ => by
    rcases eq_or_lt_of_le hΔ with rfl | hpos
    · have h0 := hf.eigen 0 self_mem_Ici
      rw [besselHankelTransform_zero hc0] at h0
      have hi0 : ∫ s in Ioi (0 : ℝ), f s * hankelRho0 c s = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [hf_pos_zero s hs, zero_mul]
      rw [hi0] at h0
      have hεnz : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp h0.symm).resolve_left hεnz
    · exact hf_pos_zero Δ hpos
  obtain ⟨Δ, hΔ, hne⟩ := hf.nonzero
  exact hne (hf_zero Δ hΔ)


/-- **Proposition 7.9a (3)** (`gt:7.9a`, unconditional), arbitrary set of positive sites: for every real `c > 1/2`, sign
`ε = ±1`, and every set `sites ⊆ (0, ∞)`, if the feasible class with the nonnegativity constraints on `sites` is nonempty
then the threshold is attained at some `IsHankelSetMinimizer c ε sites T f`. -/
theorem hankelAttainment_set {c : ℝ} (hc : 1 / 2 < c) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {sites : Set ℝ}
    (hsites_pos : ∀ s ∈ sites, 0 < s)
    (hfeas_ex : ∃ (T : ℝ) (f : ℝ → ℝ), IsHankelFeasible c ε T f ∧ ∀ s ∈ sites, 0 ≤ f s) :
    ∃ (T : ℝ) (f : ℝ → ℝ), IsHankelSetMinimizer c ε sites T f := by
  have hc0 : 0 < c := by linarith
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  let S_T : Set ℝ := {T : ℝ | ∃ f, IsHankelFeasible c ε T f ∧ ∀ s ∈ sites, 0 ≤ f s}
  have hne : S_T.Nonempty := by obtain ⟨T, f, hf, hs⟩ := hfeas_ex; exact ⟨T, f, hf, hs⟩
  have hbdd : BddBelow S_T := ⟨0, fun T ⟨f, hf, _⟩ => (hankel_feasible_pos_set hc hε hf).le⟩
  let Tstar : ℝ := sInf S_T
  have hT_nonneg : 0 ≤ Tstar := le_csInf hne fun T ⟨f, hf, _⟩ => (hankel_feasible_pos_set hc hε hf).le
  have hseq_ex : ∀ n : ℕ, ∃ (T : ℝ) (g : ℝ → ℝ),
      IsHankelFeasible c ε T g ∧ (∀ s ∈ sites, 0 ≤ g s) ∧ hankelMass c g = 1 ∧
        T ≤ Tstar + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨T, hTm, hTlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    obtain ⟨f, hf, hsites⟩ := hTm
    obtain ⟨Δ0, hΔ0, hne0⟩ := hf.nonzero
    have hm : 0 < hankelMass c f :=
      hankelMass_pos_of_continuousOn hc0 hf.cont hf.int ⟨Δ0, hΔ0, hne0⟩
    set m := hankelMass c f
    have hmi : 0 < m⁻¹ := inv_pos.2 hm
    refine ⟨T, fun s => m⁻¹ * f s, ?_, fun s hs => mul_nonneg hmi.le (hsites s hs), ?_, hTlt.le⟩
    · refine ⟨hf.toIsHankelEigenfn.smul m⁻¹, ⟨Δ0, hΔ0, mul_ne_zero hmi.ne' hne0⟩, ?_, ?_⟩
      · have := hf.origin_sign
        show ε * (m⁻¹ * f 0) ≤ 0
        nlinarith [mul_nonneg hmi.le (neg_nonneg.2 this)]
      · intro Δ hΔ
        exact mul_nonneg hmi.le (hf.tail_nonneg Δ hΔ)
    · rw [hankelMass_smul, abs_of_pos hmi, inv_mul_cancel₀ hm.ne']
  choose Tseq gseq hseq using hseq_ex
  have hg_feas : ∀ n, IsHankelFeasible c ε (Tseq n) (gseq n) := fun n => (hseq n).1
  have hg_sites : ∀ n, ∀ s ∈ sites, 0 ≤ gseq n s := fun n => (hseq n).2.1
  have hg_mass : ∀ n, hankelMass c (gseq n) = 1 := fun n => (hseq n).2.2.1
  have hT_le : ∀ n, Tseq n ≤ Tstar + 1 / ((n : ℝ) + 1) := fun n => (hseq n).2.2.2
  obtain ⟨φ, gstar, hφ_mono, hgstar_eig, _, hgstar_unif⟩ := finite_hankel_compactness hc hε zero_le_one
    (fun n => (hg_feas n).toIsHankelEigenfn) (fun n => (hg_mass n).le)
  have hgstar_pt : ∀ s : ℝ, 0 < s → Tendsto (fun k => gseq (φ k) s) atTop (𝓝 (gstar s)) :=
    fun s hs => (hgstar_unif s s hs le_rfl).tendsto_at ⟨le_rfl, le_rfl⟩
  have hsites_lim : ∀ s ∈ sites, 0 ≤ gstar s := fun s hs =>
    ge_of_tendsto (hgstar_pt s (hsites_pos s hs)) (Eventually.of_forall fun k => hg_sites (φ k) s hs)
  have htail_strict : ∀ Δ : ℝ, Tstar < Δ → 0 ≤ gstar Δ := fun Δ hΔ => by
    have hΔ0 : 0 < Δ := lt_of_le_of_lt hT_nonneg hΔ
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hinv.eventually (Iic_mem_nhds (sub_pos.mpr hΔ)))
    refine ge_of_tendsto (hgstar_pt Δ hΔ0) (Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
    have hTk : Tseq (φ k) ≤ Δ := le_trans (hT_le (φ k)) (by linarith [hN k hk])
    exact (hg_feas (φ k)).tail_nonneg Δ hTk
  have htail_lim : ∀ Δ ≥ Tstar, 0 ≤ gstar Δ := fun Δ hΔ => by
    rcases eq_or_lt_of_le hΔ with rfl | hgt
    · have htend_pt : Tendsto (fun n : ℕ => Tstar + 1 / ((n : ℝ) + 1)) atTop (𝓝[Ici (0 : ℝ)] Tstar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (Eventually.of_forall fun n => add_nonneg hT_nonneg (by positivity))
      exact ge_of_tendsto ((hgstar_eig.cont Tstar hT_nonneg).tendsto.comp htend_pt)
        (Eventually.of_forall fun n => htail_strict _ (by linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]))
    · exact htail_strict Δ hgt
  -- Split `(0, ∞)` at `R := Tstar + 1`
  let R : ℝ := Tstar + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hg_tail_nn : ∀ k s, R < s → 0 ≤ gseq (φ k) s := fun k s hs => by
    have hT1 : Tseq (φ k) ≤ R := (hT_le (φ k)).trans (by
      have h1 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 := div_le_one (by positivity) |>.mpr (by linarith)
      dsimp [R]; linarith)
    exact (hg_feas (φ k)).tail_nonneg s (hT1.trans hs.le)
  have hg_abs_bd : ∀ k s, 0 < s → |gseq (φ k) s| ≤ 1 := fun k s hs => by
    calc |gseq (φ k) s| = |ε * gseq (φ k) s| := by rw [abs_mul, hεabs, one_mul]
      _ = |besselHankelTransform c (gseq (φ k)) s| := by rw [(hg_feas (φ k)).eigen s hs.le]
      _ ≤ hankelMass c (gseq (φ k)) := abs_besselHankelTransform_le hc (hg_feas (φ k)).int s
      _ = 1 := hg_mass (φ k)
  -- `Ioc 0 R` convergence of `∫ g_k ρ₀`
  let A : ℕ → ℝ := fun k => ∫ s in Ioc 0 R, gseq (φ k) s * hankelRho0 c s
  let Astar : ℝ := ∫ s in Ioc 0 R, gstar s * hankelRho0 c s
  have hA_tend : Tendsto A atTop (𝓝 Astar) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun s => hankelRho0 c s)
      (fun k => ((hg_feas (φ k)).int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable)
      (hankelRho0_integrableOn_Ioc' hc0 hR_pos.le) (fun k => ?_) ?_
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s ⟨hs0, _⟩ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hankelRho0_nonneg hc0 hs0.le)]
      exact mul_le_of_le_one_left (hankelRho0_nonneg hc0 hs0.le) (hg_abs_bd k s hs0)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s ⟨hs0, _⟩ => ?_
      exact (hgstar_pt s hs0).mul_const _
  -- `origin_sign` via Fatou on `Ioi R` + DCT on `Ioc 0 R`
  let B : ℕ → ℝ := fun k => ∫ s in Ioi R, gseq (φ k) s * hankelRho0 c s
  let Bstar : ℝ := ∫ s in Ioi R, gstar s * hankelRho0 c s
  have hAB_k : ∀ k, A k + B k ≤ 0 := fun k => by
    have hI := (hg_feas (φ k)).int
    have heq : A k + B k = ∫ s in Ioi (0 : ℝ), gseq (φ k) s * hankelRho0 c s := by
      dsimp [A, B]
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hR_pos.le)),
        Ioc_union_Ioi_eq_Ioi hR_pos.le]
    rw [heq, ← besselHankelTransform_zero hc0, (hg_feas (φ k)).eigen 0 self_mem_Ici]
    exact (hg_feas (φ k)).origin_sign
  have hAB_star : Astar + Bstar = ε * gstar 0 := by
    dsimp [Astar, Bstar]
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgstar_eig.int.mono_set Ioc_subset_Ioi_self)
      (hgstar_eig.int.mono_set (Ioi_subset_Ioi hR_pos.le)),
      Ioc_union_Ioi_eq_Ioi hR_pos.le, ← besselHankelTransform_zero hc0,
      hgstar_eig.eigen 0 self_mem_Ici]
  have hBstar_le : Bstar ≤ -Astar := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hFatou : ∫⁻ s in Ioi R, ENNReal.ofReal (gstar s * hankelRho0 c s) ∂volume ≤
        liminf (fun k => ∫⁻ s in Ioi R, ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s) ∂volume) atTop := by
      have hmeas : ∀ k, AEMeasurable (fun s => ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s))
          (volume.restrict (Ioi R)) := fun k =>
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (((hg_feas (φ k)).int.mono_set (Ioi_subset_Ioi hR_pos.le)).aestronglyMeasurable.aemeasurable)
      have hlim_ae : ∀ᵐ s ∂(volume.restrict (Ioi R)),
          Filter.liminf (fun k => ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s)) atTop =
            ENNReal.ofReal (gstar s * hankelRho0 c s) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : R < s) =>
          ((ENNReal.continuous_ofReal.tendsto _).comp
            ((hgstar_pt s (hR_pos.trans hs)).mul_const _)).liminf_eq
      calc ∫⁻ s in Ioi R, ENNReal.ofReal (gstar s * hankelRho0 c s) ∂volume
          = ∫⁻ s in Ioi R,
              Filter.liminf (fun k => ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s)) atTop ∂volume :=
            (lintegral_congr_ae hlim_ae).symm
        _ ≤ Filter.liminf (fun k =>
              ∫⁻ s in Ioi R, ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s) ∂volume) atTop :=
            lintegral_liminf_le' (μ := volume.restrict (Ioi R)) (u := (atTop : Filter ℕ)) hmeas
    have hlhs : ∫⁻ s in Ioi R, ENNReal.ofReal (gstar s * hankelRho0 c s) ∂volume = ENNReal.ofReal Bstar := by
      refine (ofReal_integral_eq_lintegral_ofReal (hgstar_eig.int.mono_set (Ioi_subset_Ioi hR_pos.le)) ?_).symm
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : R < s) => ?_
      exact mul_nonneg (htail_lim s (by dsimp [R] at hs; linarith)) (hankelRho0_nonneg hc0 (hR_pos.trans hs).le)
    have hrhs_ev : ∀ᶠ k in atTop,
        ∫⁻ s in Ioi R, ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s) ∂volume ≤
          ENNReal.ofReal (-Astar + δ / 2) := by
      filter_upwards [hA_tend.neg.eventually (gt_mem_nhds (by linarith : -Astar < -Astar + δ / 2))] with k hk
      have heq_k : ∫⁻ s in Ioi R, ENNReal.ofReal (gseq (φ k) s * hankelRho0 c s) ∂volume =
          ENNReal.ofReal (B k) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          ((hg_feas (φ k)).int.mono_set (Ioi_subset_Ioi hR_pos.le)) ?_).symm
        refine (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : R < s) => ?_
        exact mul_nonneg (hg_tail_nn k s hs) (hankelRho0_nonneg hc0 (hR_pos.trans hs).le)
      rw [heq_k]
      exact ENNReal.ofReal_le_ofReal (by linarith [hAB_k k])
    have hlim_le : ENNReal.ofReal Bstar ≤ ENNReal.ofReal (-Astar + δ / 2) := by
      rw [← hlhs]
      exact hFatou.trans (liminf_le_of_frequently_le' hrhs_ev.frequently)
    have hAstar_le : Astar ≤ 0 := le_of_tendsto hA_tend (Eventually.of_forall fun k => by
      have hBk : 0 ≤ B k := setIntegral_nonneg measurableSet_Ioi fun s (hs : R < s) =>
        mul_nonneg (hg_tail_nn k s hs) (hankelRho0_nonneg hc0 (hR_pos.trans hs).le)
      linarith [hAB_k k])
    have h1 : Bstar ≤ -Astar + δ / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ -Astar + δ / 2)).mp hlim_le
    linarith
  have horigin : ε * gstar 0 ≤ 0 := by linarith
  -- Nonvanishing: negative part mass on `Ioc 0 R` is `≥ 1`
  let D : ℕ → ℝ := fun k => ∫ s in Ioc 0 R, (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s
  let Dstar : ℝ := ∫ s in Ioc 0 R, (|gstar s| - gstar s) * hankelRho0 c s
  have hD_ge : ∀ k, 1 ≤ D k := fun k => by
    have hIabs := abs_mul_rho0_integrableOn hc0 (hg_feas (φ k)).int
    have hI := (hg_feas (φ k)).int
    have hIdiff : IntegrableOn (fun s => (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s) (Ioi 0) :=
      (hIabs.sub hI).congr_fun (fun s _ => by dsimp; ring) measurableSet_Ioi
    have hI0 : ∫ s in Ioi R, (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s (hs : R < s) => by
        rw [abs_of_nonneg (hg_tail_nn k s hs), sub_self, zero_mul]
    have hD_full : D k = ∫ s in Ioi (0 : ℝ), (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s := by
      calc D k = D k + 0 := (add_zero _).symm
        _ = D k + ∫ s in Ioi R, (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s := by rw [hI0]
        _ = ∫ s in Ioi (0 : ℝ), (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s := by
            dsimp [D]
            rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hIdiff.mono_set Ioc_subset_Ioi_self) (hIdiff.mono_set (Ioi_subset_Ioi hR_pos.le)),
              Ioc_union_Ioi_eq_Ioi hR_pos.le]
    have hsub : ∫ s in Ioi (0 : ℝ), (|gseq (φ k) s| - gseq (φ k) s) * hankelRho0 c s =
        hankelMass c (gseq (φ k)) - ∫ s in Ioi (0 : ℝ), gseq (φ k) s * hankelRho0 c s := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_).trans (integral_sub hIabs hI)
      ring
    rw [hD_full, hsub, hg_mass (φ k), ← besselHankelTransform_zero hc0,
      (hg_feas (φ k)).eigen 0 self_mem_Ici]
    linarith [(hg_feas (φ k)).origin_sign]
  have hD_tend : Tendsto D atTop (𝓝 Dstar) := by
    have hIabs_star := abs_mul_rho0_integrableOn hc0 hgstar_eig.int
    refine tendsto_integral_of_dominated_convergence (bound := fun s => 2 * hankelRho0 c s)
      (fun k => (((abs_mul_rho0_integrableOn hc0 (hg_feas (φ k)).int).sub (hg_feas (φ k)).int).congr_fun
        (fun s _ => by dsimp; ring) measurableSet_Ioi |>.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable)
      ((hankelRho0_integrableOn_Ioc' hc0 hR_pos.le).const_mul 2) (fun k => ?_) ?_
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s ⟨hs0, _⟩ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hankelRho0_nonneg hc0 hs0.le)]
      have hdiff_bd : |(|gseq (φ k) s| - gseq (φ k) s)| ≤ 2 := by
        calc |(|gseq (φ k) s| - gseq (φ k) s)| ≤ |(|gseq (φ k) s|)| + |gseq (φ k) s| := abs_sub _ _
          _ = |gseq (φ k) s| + |gseq (φ k) s| := by rw [abs_abs]
          _ ≤ 1 + 1 := add_le_add (hg_abs_bd k s hs0) (hg_abs_bd k s hs0)
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hdiff_bd (hankelRho0_nonneg hc0 hs0.le)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s ⟨hs0, _⟩ => ?_
      exact (((hgstar_pt s hs0).abs.sub (hgstar_pt s hs0)).mul_const _)
  have hDstar_ge : 1 ≤ Dstar := ge_of_tendsto hD_tend (Eventually.of_forall hD_ge)
  have hnz : ∃ Δ ∈ Ici (0 : ℝ), gstar Δ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hD0 : Dstar = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s ⟨hs0, _⟩ => by
      rw [hzero s hs0.le, abs_zero, sub_self, zero_mul]
    linarith
  exact ⟨Tstar, gstar, {
    feasible := { hgstar_eig with nonzero := hnz, origin_sign := horigin, tail_nonneg := htail_lim }
    sites_nonneg := hsites_lim
    least := fun T' f' hf' hs' => csInf_le hbdd ⟨f', hf', hs'⟩ }⟩

/-- The Finset form `HankelAttainment` (`gt:7.9a` (3)) re-derived from the `Set` form. -/
theorem hankelAttainment_of_set : HankelAttainment := by
  intro c hc ε hε sites hsites hfeas
  obtain ⟨T, f, h⟩ := hankelAttainment_set hc hε (sites := (sites : Set ℝ)) hsites
    (by simpa using hfeas)
  exact ⟨T, f, isHankelSetMinimizer_coe_iff.1 h⟩

/-- info: 'FormalResearch.SignUncertainty.hankelAttainment_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelAttainment_set

/-- info: 'FormalResearch.SignUncertainty.hankelAttainment_of_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelAttainment_of_set

end FormalResearch.SignUncertainty
