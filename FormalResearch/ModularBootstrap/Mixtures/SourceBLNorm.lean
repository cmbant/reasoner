module

public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQ
public import FormalResearch.ModularBootstrap.Blowup.NormLimitConcrete

/-!
# BL-N for finite signed common sources

The source floor supplies the holomorphic envelope and the deep-lobe estimate. The real
transport uses positivity of the weight, the two chart integral identities, and the
relative vacuum slack. The Hermite–Biehler limit is then obtained from `DensitySeq`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open Blowup ConcreteBootstrap Crossing FixedWeightTip FormalResearch.Special FormalResearch.SignUncertainty

/-- Source test with relative vacuum slack, in the normalization of `bl:norm`. -/
def IsSourceSlackFeasible (src : ShiftSource) (a T η : ℝ) (g : ℝ → ℝ) : Prop :=
  TestClass src a g ∧ 0 < src.cardyNorm a g ∧
    (∫ t in Ioi (0 : ℝ), g t * src.cardyV a t) ≤ η * src.cardyNorm a g ∧
    ∀ t ≥ T, 0 ≤ g t

private lemma source_lobe_bound {C : CommonSource} (Q : LemmaQSrcData C) :
    ∃ c₀ B κ : ℝ, Q.cQ ≤ c₀ ∧ 0 < B ∧ 0 < κ ∧
      ∀ {c' : ℝ} {g : ℝ → ℝ}, c₀ ≤ c' → TestClass C.src (c' / 12) g →
        0 < C.src.cardyNorm (c' / 12) g →
        0 ≤ deltaLobeSrc C.src Q.r_1 c' g ∧
          deltaLobeSrc C.src Q.r_1 c' g ≤ B * Real.exp (-κ * c') := by
  let x := (virasoroBChart 1 (2 * Q.bV ^ 2 : ℝ)).re
  have hr : 2 * Q.bV ^ 2 = Q.AC 1 ^ 2 := by
    rw [Q.AC_sq 1 zero_le_one, Real.one_rpow, mul_one]
  have hu : |2 * Q.bV ^ 2| ≤ virasoroAC 1 ^ 2 := by
    rw [hr, abs_of_nonneg (sq_nonneg _)]
    exact Q.AC_sq_le_virasoro zero_le_one
  have hb := virasoroBChart_ofReal one_pos hu
  have hx : 0 < x := hb.2.1
  have hb_eq : virasoroBChart 1 (2 * Q.bV ^ 2 : ℝ) = (x : ℂ) := Complex.ext rfl hb.1
  have hx_sq : x ^ 2 / 3 = virasoroDeltaChart 1 (Q.AC 1 ^ 2) := by
    have h := hb.2.2.2
    rw [hb_eq, Complex.ofReal_one, one_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div] at h
    have hre := Complex.ofReal_injective h
    rw [← hr]
    exact hre
  have hΔ : virasoroDeltaChart 1 (Q.AC 1 ^ 2) < xiBar * 1 := by
    rw [← virasoroDeltaChart_zero]
    exact Q.deltaChart_strictAnti one_pos
      ⟨neg_nonpos.mpr (sq_nonneg _), sq_nonneg _⟩
      ⟨neg_nonpos.mpr (sq_nonneg _) |>.trans (sq_nonneg _), le_rfl⟩
      (sq_pos_of_pos (Q.AC_pos one_pos))
  have hx_lt : x < xiStar := by
    have h := hx_sq.trans_lt hΔ
    unfold xiBar at h
    by_contra! hge
    nlinarith only [h, mul_self_le_mul_self xiStar_pos.le hge]
  obtain ⟨c_deep, B, κ, _, _, _, _, hB, hκ, hdeep⟩ :=
    lemmaG_src_of_common C Q.D (sub_pos.mpr hx_lt)
      (sub_lt_self _ hx)
  refine ⟨max Q.cQ c_deep, B, κ, le_max_left _ _, hB, hκ, ?_⟩
  intro c' g hc' hg hM
  have hQ := (le_max_left Q.cQ c_deep).trans hc'
  have hcpos : 0 < c' := lt_of_lt_of_le (by norm_num) (Q.c'_ge_10000 hQ)
  have ha : C.a₀ ≤ c' / 12 := by
    linarith only [Q.hcQ_src_shift.trans hQ, Q.c'_ge_10000 hQ]
  have hscale : Q.AC c' ^ 2 * c' ^ (-(2 / 3 : ℝ)) = Q.AC 1 ^ 2 := by
    rw [Q.AC_sq c' hcpos.le, mul_assoc, ← Real.rpow_add hcpos, add_neg_cancel,
      Real.rpow_zero, mul_one, hr]
  have hΔ_eq : virasoroDeltaChart c' (Q.AC c' ^ 2) = c' * x ^ 2 / 3 := by
    unfold virasoroDeltaChart virasoroXiChartC
    rw [← Complex.ofReal_mul, hscale]
    have h1 : (virasoroXiInf ((Q.AC 1 ^ 2 : ℝ) : ℂ)).re =
        virasoroDeltaChart 1 (Q.AC 1 ^ 2) := by
      simp [virasoroDeltaChart, virasoroXiChartC]
    rw [h1, ← hx_sq]
    ring
  have h := hdeep ((le_max_right Q.cQ c_deep).trans hc') hg
  rw [show xiStar - (xiStar - x) = x by ring, ← hΔ_eq] at h
  unfold deltaLobeSrc
  refine ⟨mul_nonneg (inv_nonneg.mpr hM.le) ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg
      (Q.deltaChart_pos hcpos (by rw [abs_of_nonneg (sq_nonneg _)])).le
      fun t ht => mul_nonneg (abs_nonneg _) ((C.at_ ha).nonneg_V ht.1)
  · exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hM.le)).trans_eq (by field_simp [hM.ne'])

/-- The outside of an energy window has at most twice its low-energy absolute mass
as a contribution to `M - ∫ g V`. The signed integral on the window is bounded above
by the total signed integral plus the low-energy absolute mass. -/
private lemma source_window_transport {src : ShiftSource} {a : ℝ} {g : ℝ → ℝ}
    (hg : TestClass src a g) (hV : ∀ t ≥ 0, 0 ≤ src.cardyV a t)
    {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hU : ∀ t ≥ U, 0 ≤ g t) :
    let S := ∫ t in Ioi (0 : ℝ), g t * src.cardyV a t
    let F := ∫ t in (0 : ℝ)..L, |g t| * src.cardyV a t
    let A := ∫ t in L..U, |g t| * src.cardyV a t
    let B := ∫ t in L..U, g t * src.cardyV a t
    A ≤ src.cardyNorm a g ∧ src.cardyNorm a g ≤ S + A - B + 2 * F ∧ B ≤ S + F := by
  dsimp only
  let f : ℝ → ℝ := fun t => |g t| * src.cardyV a t
  let p : ℝ → ℝ := fun t => g t * src.cardyV a t
  have hf : IntegrableOn f (Ioi 0) := hg.int_cardy
  have hp : IntegrableOn p (Ioi 0) :=
    hf.norm.mono' (((hg.cont.mul (src.continuous_cardyV a).continuousOn).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun t => by simp only [p, f, norm_mul, Real.norm_eq_abs, abs_abs]; exact le_rfl)
  have split (q : ℝ → ℝ) (hq : IntegrableOn q (Ioi 0)) :
      ∫ t in Ioi (0 : ℝ), q t =
        (∫ t in (0 : ℝ)..L, q t) + (∫ t in L..U, q t) + ∫ t in Ioi U, q t := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hLU,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hq.mono_set Ioc_subset_Ioi_self)
        (hq.mono_set (fun _ ht => hL.trans_lt ht.1)),
      Ioc_union_Ioc_eq_Ioc hL hLU,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hq.mono_set Ioc_subset_Ioi_self) (hq.mono_set (Ioi_subset_Ioi (hL.trans hLU))),
      Ioc_union_Ioi_eq_Ioi (hL.trans hLU)]
  have htail : ∫ t in Ioi U, p t = ∫ t in Ioi U, f t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      dsimp only [p, f]
      rw [abs_of_nonneg (hU t ht.le)]
  have htail_nn : 0 ≤ ∫ t in Ioi U, f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (abs_nonneg _) (hV t ((hL.trans hLU).trans ht.le))
  have hlow_nn : 0 ≤ ∫ t in (0 : ℝ)..L, f t :=
    intervalIntegral.integral_nonneg hL fun t ht => mul_nonneg (abs_nonneg _) (hV t ht.1)
  have hlow : -(∫ t in (0 : ℝ)..L, f t) ≤ ∫ t in (0 : ℝ)..L, p t := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL, ← integral_neg]
    exact setIntegral_mono_on (hf.mono_set Ioc_subset_Ioi_self).neg
      (hp.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => by
        change -(|g t| * _) ≤ g t * _
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) (hV t ht.1.le)
  change (∫ t in L..U, f t) ≤ ∫ t in Ioi (0 : ℝ), f t ∧
    (∫ t in Ioi (0 : ℝ), f t) ≤ (∫ t in Ioi (0 : ℝ), p t) +
      (∫ t in L..U, f t) - (∫ t in L..U, p t) + 2 * (∫ t in (0 : ℝ)..L, f t) ∧
    (∫ t in L..U, p t) ≤ (∫ t in Ioi (0 : ℝ), p t) + (∫ t in (0 : ℝ)..L, f t)
  rw [split f hf, split p hp, htail]
  exact ⟨by linarith only [hlow_nn, htail_nn], by linarith only [hlow],
    by linarith only [hlow, htail_nn]⟩

private theorem source_densityHyp_of_slack {C : CommonSource} (Q : LemmaQSrcData C)
    {c' T η : ℝ} {g : ℝ → ℝ} (hc' : Q.cQ ≤ c')
    (hη0 : 0 ≤ η) (hsf : IsSourceSlackFeasible C.src (c' / 12) T η g)
    (hsmall : deltaLobeSrc C.src Q.r_1 c' g + η < 1 / 2)
    (hhi : T < virasoroDeltaChart c' (-(Q.AC c' ^ 2))) :
    DensityHyp Q.C0 (Q.AC c' ^ 2) (Q.sigma c') (deltaLobeSrc C.src Q.r_1 c' g + η)
      (psiTildeSrc C.src c' g) (chartUT c' T) ∧
    virasoroDeltaChart c' (Q.AC c' ^ 2) < T ∧
    (∀ u : ℝ, |u| ≤ Q.AC c' ^ 2 →
      (0 ≤ g (virasoroDeltaChart c' u) ↔ 0 ≤ (psiTildeSrc C.src c' g (u : ℂ)).re)) ∧
    let S := (C.src.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t
    (∫ x in (-(Q.AC c' ^ 2))..(Q.AC c' ^ 2), (psiTildeSrc C.src c' g (x : ℂ)).re) -
      deltaLobeSrc C.src Q.r_1 c' g ≤ S ∧ S ≤ η := by
  obtain ⟨hg, hM, hs, htail⟩ := hsf
  have hcpos : 0 < c' := lt_of_lt_of_le (by norm_num) (Q.c'_ge_10000 hc')
  have ha : C.a₀ ≤ c' / 12 := by
    linarith only [Q.hcQ_src_shift.trans hc', Q.c'_ge_10000 hc']
  have hV : ∀ t ≥ 0, 0 ≤ C.src.cardyV (c' / 12) t := fun _ ht => (C.at_ ha).nonneg_V ht
  set R := Q.AC c' ^ 2
  set L := virasoroDeltaChart c' R
  set M := C.src.cardyNorm (c' / 12) g
  set F := ∫ t in (0 : ℝ)..L, |g t| * C.src.cardyV (c' / 12) t
  have hδ : deltaLobeSrc C.src Q.r_1 c' g = M⁻¹ * F := rfl
  have hR0 : 0 ≤ R := sq_nonneg _
  have hL : 0 ≤ L := (Q.deltaChart_pos hcpos (show |R| ≤ R by rw [abs_of_nonneg hR0])).le
  have hsmall' : F + η * M < M / 2 := by
    have h := mul_lt_mul_of_pos_right hsmall hM
    rw [hδ, add_mul, mul_right_comm M⁻¹ F M, inv_mul_cancel₀ hM.ne', one_mul] at h
    linarith only [h]
  have hlo : L < T := by
    by_contra! hTL
    have h := (source_window_transport hg hV hL le_rfl
      (fun t ht => htail t (hTL.trans ht))).2.1
    simp only [intervalIntegral.integral_same, add_zero, sub_zero] at h
    change M ≤ (∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t) + 2 * F at h
    have hηM := mul_nonneg hη0 hM.le
    linarith only [h, hs, hsmall', hηM]
  obtain ⟨huT, hΔT⟩ := chartUT_mem_Icc_of_between' Q.hr1_pos hcpos hlo.le hhi.le
  obtain ⟨han, hsign, henv⟩ := Q.part2 hc' hg hM
  have hreal : ∀ x ∈ Icc (-R) R, (psiTildeSrc C.src c' g (x : ℂ)).im = 0 :=
    fun x hx => (hsign x (abs_le.mpr hx)).1
  have hanR := han.mono (fun z hz => Q.closedBall_subset_psiDom hcpos hz)
  let S := M⁻¹ * ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t
  have hi := inv_nonneg.mpr hM.le
  have h1 := inv_mul_cancel₀ hM.ne'
  have hη : S ≤ η := by
    dsimp only [S]
    have h := mul_le_mul_of_nonneg_left hs hi
    rwa [← mul_assoc, mul_comm M⁻¹ η, mul_assoc, h1, mul_one] at h
  have htransport (u : ℝ) (hu : u ∈ Icc (-R) R) (hTu : u ≤ chartUT c' T) :
      let A := ∫ x in u..R, ‖psiTildeSrc C.src c' g (x : ℂ)‖
      let B := ∫ x in u..R, (psiTildeSrc C.src c' g (x : ℂ)).re
      A ≤ 1 ∧ 1 ≤ S + A - B + 2 * deltaLobeSrc C.src Q.r_1 c' g ∧
        B ≤ S + deltaLobeSrc C.src Q.r_1 c' g := by
    dsimp only
    have hLU := (Q.deltaChart_strictAnti hcpos).antitoneOn hu
      ⟨neg_nonpos.mpr hR0 |>.trans hR0, le_rfl⟩ hu.2
    have hTU := (Q.deltaChart_strictAnti hcpos).antitoneOn hu huT hTu
    rw [hΔT] at hTU
    have h := source_window_transport hg hV hL hLU (fun t ht => htail t (hTU.trans ht))
    have hb := Q.AC_sq_le_virasoro hcpos.le
    have ha' : -(virasoroAC c' ^ 2) ≤ u := (neg_le_neg hb).trans hu.1
    rw [psiTildeSrc_norm_integral_eq C.src hcpos (fun ht => hV _ ht) hg hM ha' hb hu.2,
      psiTildeSrc_re_integral_eq C.src hcpos hg ha' hb hu.2, hδ]
    change M⁻¹ * (∫ t in L..virasoroDeltaChart c' u, |g t| * C.src.cardyV (c' / 12) t) ≤ 1 ∧
      1 ≤ S + M⁻¹ * (∫ t in L..virasoroDeltaChart c' u, |g t| * C.src.cardyV (c' / 12) t) -
        M⁻¹ * (∫ t in L..virasoroDeltaChart c' u, g t * C.src.cardyV (c' / 12) t) + 2 * (M⁻¹ * F) ∧
      M⁻¹ * (∫ t in L..virasoroDeltaChart c' u, g t * C.src.cardyV (c' / 12) t) ≤ S + M⁻¹ * F
    refine ⟨(mul_le_mul_of_nonneg_left h.1 hi).trans_eq h1, ?_, ?_⟩
    · dsimp only [S]
      have h' : M⁻¹ * M ≤ _ := mul_le_mul_of_nonneg_left h.2.1 hi
      simpa only [h1, mul_add, mul_sub, mul_left_comm M⁻¹ 2] using h'
    · dsimp only [S]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h.2.2 hi
  have hloR : -R ∈ Icc (-R) R := ⟨le_rfl, (neg_nonpos.mpr hR0).trans hR0⟩
  obtain ⟨hl1, hdefect, htop⟩ := htransport (-R) hloR huT.1
  refine ⟨⟨hanR, hreal, henv, ?_, hl1, ?_, ?_⟩, hlo,
    fun u hu => (hsign u hu).2, ?_, hη⟩
  · intro x hx hxt
    have htx := (Q.deltaChart_strictAnti hcpos).antitoneOn hx huT hxt
    rw [hΔT] at htx
    exact (hsign x (abs_le.mpr hx)).2.mp (htail _ htx)
  · have hcont : ContinuousOn (fun x : ℝ => psiTildeSrc C.src c' g (x : ℂ)) (Icc (-R) R) :=
      hanR.continuousOn.comp continuous_ofReal.continuousOn (fun x hx => DensityHyp.mem_ball_of_real hx)
    have hcontR : ContinuousOn (fun x : ℝ => (psiTildeSrc C.src c' g (x : ℂ)).re)
        (Icc (-R) R) := Complex.continuous_re.comp_continuousOn hcont
    have hid : (∫ x in (-R)..R, max 0 (-(psiTildeSrc C.src c' g (x : ℂ)).re)) =
        ((∫ x in (-R)..R, ‖psiTildeSrc C.src c' g (x : ℂ)‖) -
        ∫ x in (-R)..R, (psiTildeSrc C.src c' g (x : ℂ)).re) / 2 := by
      rw [← intervalIntegral.integral_sub
        (hcont.norm.intervalIntegrable_of_Icc hloR.2) (hcontR.intervalIntegrable_of_Icc hloR.2),
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hloR.2] at hx
      have heq : psiTildeSrc C.src c' g (x : ℂ) =
          ((psiTildeSrc C.src c' g (x : ℂ)).re : ℂ) := Complex.ext rfl (by simpa using hreal x hx)
      have hnorm : ‖psiTildeSrc C.src c' g (x : ℂ)‖ =
          |(psiTildeSrc C.src c' g (x : ℂ)).re| := by
        conv_lhs => rw [heq, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      rcases le_total (psiTildeSrc C.src c' g (x : ℂ)).re 0 with h | h
      · rw [max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]; ring
      · rw [max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    rw [hid]
    linarith only [hdefect, hη, hη0]
  · intro R' hR' hR'T
    have h := (htransport (-R') ⟨neg_le_neg hR'.2, (neg_nonpos.mpr hR'.1).trans hR0⟩ hR'T).2.2
    linarith only [h, hη]
  · change _ - _ ≤ S
    linarith only [htop]

/-- **Lemma BL-N (`bl:norm`), in the Langer coordinate for every `CommonSource`.**
The chart data `Q` exist for every source by `LemmaQSrcData.nonempty`. The thresholds
have the paper's upper bound in chart form. Prescribed sites are given in Langer
coordinates, and the Hermite–Biehler profile and its nodes are supplied by `H`.
At the limiting threshold the densities converge locally uniformly and in `L¹`
on the expanding chart, and the normalized signed integral on the full physical
half-line tends to zero. -/
theorem hb_blnorm_src {C : CommonSource} (Q : LemmaQSrcData C) (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSourceSlackFeasible C.src (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hnode : ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ H.tm + ε) ∧
    ((∀ x < H.tm, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
      Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeSrc C.src (c' n) (g n))
        (normProfile H.G) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(Q.AC (c' n) ^ 2)) (Q.AC (c' n) ^ 2)).indicator
        (fun x : ℝ => psiTildeSrc C.src (c' n) (g n) (x : ℂ)) x - normProfile H.G (x : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x in (-(Q.AC (c' n) ^ 2))..(Q.AC (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0) ∧
      Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0)) := by
  classical
  have : Finite (HbNodes H) :=
    Finite.of_injective (fun t : HbNodes H => (⟨t.1, t.2.1⟩ : H.S))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  choose ũ hũ hũg using hnode
  obtain ⟨K, hK0, hKT⟩ := hK
  obtain ⟨c₀, B, κ, hc₀, _, hκ, hlobe⟩ := source_lobe_bound Q
  have hR := (tendsto_chartAC_sq Q.hr1_pos).comp hc'
  have hũR : ∀ᶠ n in atTop, ∀ i, |ũ i n| ≤ Q.AC (c' n) ^ 2 := by
    rw [Filter.eventually_all]
    intro i
    have hb := (hũ i).abs.eventually (eventually_le_nhds (lt_add_one |i.1|))
    filter_upwards [hb, hR.eventually_ge_atTop (|i.1| + 1)] with n h1 h2 using h1.trans h2
  have hcb : ∀ᶠ n in atTop, c₀ ≤ c' n := hc'.eventually_ge_atTop c₀
  have hE : Tendsto (fun n => B * Real.exp (-κ * c' n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hc'.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul B
  have hdl_ev : ∀ᶠ n in atTop, 0 ≤ deltaLobeSrc C.src Q.r_1 (c' n) (g n) ∧
      deltaLobeSrc C.src Q.r_1 (c' n) (g n) ≤ B * Real.exp (-κ * c' n) := by
    filter_upwards [hcb, hsf] with n hn hg using hlobe hn hg.1 hg.2.1
  have hδ : Tendsto (fun n => deltaLobeSrc C.src Q.r_1 (c' n) (g n)) atTop (𝓝 0) :=
    squeeze_zero' (hdl_ev.mono fun n hn => hn.1) (hdl_ev.mono fun n hn => hn.2) hE
  have hδη := hδ.add hη
  rw [zero_add] at hδη
  have hsmall := hδη.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hev := hcb.and <| hη0.and <| hsf.and <| hsmall.and <| hKT.and <|
    (hR.eventually_gt_atTop K).and <| hũR.and (Filter.eventually_all.2 hũg)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hmax := tendsto_max_atTop N
  have hpack (n : ℕ) := hN (max n N) (le_max_right n N)
  have hpos (n : ℕ) : 0 < c' (max n N) :=
    lt_of_lt_of_le (by norm_num) (Q.c'_ge_10000 (hc₀.trans (hpack n).1))
  have hkey (n : ℕ) :=
    source_densityHyp_of_slack Q (hc₀.trans (hpack n).1) (hpack n).2.1 (hpack n).2.2.1
      (hpack n).2.2.2.1 (interior_of_le_neg Q.hr1_pos (hpos n) hK0
        (hpack n).2.2.2.2.2.1 (hpack n).2.2.2.2.1)
  have D : DensitySeq Q.C0 (fun n => Q.AC (c' (max n N)) ^ 2)
      (fun n => Q.sigma (c' (max n N)))
      (fun n => deltaLobeSrc C.src Q.r_1 (c' (max n N)) (g (max n N)) + η (max n N))
      (fun n => psiTildeSrc C.src (c' (max n N)) (g (max n N)))
      (fun n => chartUT (c' (max n N)) (T (max n N))) :=
    ⟨Q.hC0, hR.comp hmax, by
      filter_upwards [(hc'.comp hmax).eventually_ge_atTop 1] with n hn using Q.sigma_nonneg hn,
      Q.sigma_tendsto_zero.comp (hc'.comp hmax), hδη.comp hmax, fun n => (hkey n).1⟩
  have hbound : ∃ x₀ : ℝ, ∀ n, x₀ ≤ chartUT (c' (max n N)) (T (max n N)) :=
    ⟨-K, fun n => neg_le_chartUT Q.hr1_pos (hpos n) hK0 (hpack n).2.2.2.2.2.1
      (hkey n).2.1.le (hpack n).2.2.2.2.1⟩
  have hn (i : HbNodes H) : ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 i.1) ∧ ∀ n,
      0 ≤ (psiTildeSrc C.src (c' (max n N)) (g (max n N)) (v n : ℂ)).re :=
    ⟨fun n => ũ i (max n N), (hũ i).comp hmax, fun n =>
      ((hkey n).2.2.1 _ ((hpack n).2.2.2.2.2.2.1 i)).mp ((hpack n).2.2.2.2.2.2.2 i)⟩
  refine ⟨fun ε hε => eventually_unmax N (hb_threshold_le H D hbound hn ε hε), fun hlow => ?_⟩
  have hlow' (x : ℝ) (hx : x < H.tm) :
      ∀ᶠ n in atTop, x ≤ chartUT (c' (max n N)) (T (max n N)) :=
    hmax.eventually (hlow x hx)
  have hI : Tendsto (fun n => ∫ x in (-(Q.AC (c' n) ^ 2))..(Q.AC (c' n) ^ 2),
      (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0) :=
    tendsto_unmax N (hb_norm_limit_integral H D hbound hlow' hn)
  refine ⟨tendsto_unmax N (hb_threshold_tendsto H D hbound hlow' hn),
    fun m => tendstoUniformlyOn_unmax N (hb_norm_limit H D hbound hlow' hn m),
    tendsto_unmax N (hb_norm_limit_l1 H D hbound hlow' hn), hI, ?_⟩
  let S (n : ℕ) := (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
    ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t
  have hvac : ∀ᶠ n in atTop,
      (∫ x in (-(Q.AC (c' n) ^ 2))..(Q.AC (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) -
        deltaLobeSrc C.src Q.r_1 (c' n) (g n) ≤ S n ∧ S n ≤ η n :=
    eventually_unmax N (Eventually.of_forall fun n => (hkey n).2.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hI.sub hδ) hη (hvac.mono fun n hn => hn.1)
    (hvac.mono fun n hn => hn.2)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_blnorm_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm_src

end FormalResearch.ModularBootstrap.Mixtures
