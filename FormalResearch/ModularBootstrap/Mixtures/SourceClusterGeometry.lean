module

public import FormalResearch.ModularBootstrap.Mixtures.SourceWeakExtremal
public import FormalResearch.ModularBootstrap.Duality.Primal.HbMassProfile

/-!
# Real zero geometry for common-source Airy clusters

On the allowed ray, the simple terminal zero is isolated by a negative derivative.
Each later root is a local minimum, and the derivative is strictly increasing
throughout its window. The compact complement of the windows contains no zeros.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open Blowup ConcreteBootstrap FixedWeight FixedWeightTip Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ArgPrinciple

local notation "H₁" => HermiteBiehlerData.airy

private lemma deriv_eq_zero_of_real_min {F : ℂ → ℂ} {u : ℝ}
    (hF : DifferentiableAt ℂ F (u : ℂ)) (hmin : IsLocalMin (fun t : ℝ => (F (t : ℂ)).re) u)
    (hreal : ∀ᶠ t : ℝ in 𝓝 u, (F (t : ℂ)).im = 0) : deriv F ↑u = 0 := by
  have hre := hasDerivAt_re_of_complex hF.hasDerivAt
  have hder := hre.deriv.symm.trans hmin.deriv_eq_zero
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hre
  have hEq : (fun t : ℝ => ((F (t : ℂ)).re : ℂ)) =ᶠ[𝓝 u] fun t => F (t : ℂ) :=
    hreal.mono fun t ht => Complex.ext rfl (Complex.ofReal_im _ |>.trans ht.symm)
  have h := (hF.hasDerivAt.comp_ofReal).unique (hcomp.congr_of_eventuallyEq hEq.symm)
  exact h.trans (by rw [hder, map_zero])

private lemma analyticOrderNatAt_two_of_derivatives {F : ℂ → ℂ} {u : ℂ}
    (hF : AnalyticAt ℂ F u) (h0 : F u = 0) (h1 : deriv F u = 0)
    (h2 : deriv (deriv F) u ≠ 0) : analyticOrderNatAt F u = 2 := by
  have h : analyticOrderAt F u = (2 : ℕ∞) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF (n := 2)).2
    refine ⟨fun k hk => ?_, ?_⟩
    · interval_cases k
      · simpa only [iteratedDeriv_zero] using h0
      · simpa only [iteratedDeriv_one] using h1
    · simpa only [iteratedDeriv_succ', iteratedDeriv_zero, iteratedDeriv_one] using h2
  rw [analyticOrderNatAt, h]
  rfl

private lemma airycluster_deriv_neighborhoods (CD : HbClusterData H₁) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ k : Fin CD.K, CD.a < CD.z k - 2 * r₀ ∧ CD.z k + 2 * r₀ < CD.b) ∧
      (∀ j k : Fin CD.K, j ≠ k → 4 * r₀ ≤ |CD.z j - CD.z k|) ∧
      (∀ k : Fin CD.K, CD.z k ≠ (H₁).tm → 2 * r₀ ≤ |CD.z k - (H₁).tm|) ∧
      ∀ k : Fin CD.K, ∃ d > (0 : ℝ), ∀ x ∈ Icc (CD.z k - r₀) (CD.z k + r₀),
        if CD.z k = (H₁).tm then (deriv airyProfile (x : ℂ)).re < -d
        else d < (deriv (deriv airyProfile) (x : ℂ)).re := by
  obtain ⟨ρ, hρ, hwin, hsep, htm⟩ := exists_window_radius CD
  have hder := normProfile_deriv_differentiable H₁
  have hder2 : Differentiable ℂ (deriv (deriv airyProfile)) :=
    differentiableOn_univ.mp (hder.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
  let p (k : Fin CD.K) (x : ℝ) :=
    if CD.z k = (H₁).tm then -(deriv airyProfile (x : ℂ)).re
    else (deriv (deriv airyProfile) (x : ℂ)).re
  have hpos (k : Fin CD.K) : 0 < p k (CD.z k) := by
    dsimp only [p]
    split_ifs with h
    · rw [h]
      exact neg_pos.mpr (deriv_normProfile_tm_neg H₁)
    · have hk : CD.z k ∉ (H₁).S := fun hS => h (Finset.mem_singleton.mp hS)
      change 0 < (deriv (deriv (normProfile (H₁).G)) (CD.z k : ℂ)).re
      simpa only [iteratedDeriv_succ', iteratedDeriv_zero, iteratedDeriv_one] using
        iteratedDeriv2_normProfile_pos H₁ CD hk
  have hp (k : Fin CD.K) : Continuous (p k) := by
    dsimp only [p]
    split_ifs
    · exact (Complex.continuous_re.comp (hder.continuous.comp continuous_ofReal)).neg
    · exact Complex.continuous_re.comp (hder2.continuous.comp continuous_ofReal)
  have hloc (k : Fin CD.K) :
      ∃ s > (0 : ℝ), ∀ x ∈ ball (CD.z k) s, p k (CD.z k) / 2 < p k x := by
    have h : ∀ᶠ x in 𝓝 (CD.z k), p k (CD.z k) / 2 < p k x :=
      (hp k).continuousAt.tendsto.eventually (lt_mem_nhds (half_lt_self (hpos k)))
    exact Metric.eventually_nhds_iff.mp h
  choose s hs hball using hloc
  let S := Finset.univ.image s
  have hS : S.Nonempty := ⟨s ⟨0, CD.hK⟩, Finset.mem_image_of_mem s (Finset.mem_univ _)⟩
  let r₀ := min ρ (S.min' hS / 2)
  have hmin : 0 < S.min' hS := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (S.min'_mem hS)
    rw [← hk]
    exact hs k
  have hle : r₀ ≤ ρ := min_le_left _ _
  refine ⟨r₀, lt_min hρ (half_pos hmin), fun k => ?_, fun j k h => ?_, fun k h => ?_, ?_⟩
  · constructor
    · linarith only [hle, (hwin k).1]
    · linarith only [hle, (hwin k).2]
  · linarith only [hle, hsep j k h]
  · linarith only [hle, htm k h]
  · intro k
    refine ⟨p k (CD.z k) / 2, half_pos (hpos k), fun x hx => ?_⟩
    have hsmin : S.min' hS ≤ s k := S.min'_le _ (Finset.mem_image_of_mem s (Finset.mem_univ _))
    have hxball : x ∈ ball (CD.z k) (s k) := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hr : r₀ ≤ S.min' hS / 2 := min_le_right _ _
      exact ⟨by linarith only [hx.1, hr, hsmin, hs k], by linarith only [hx.2, hr, hsmin, hs k]⟩
    have h := hball k x hxball
    by_cases hk : CD.z k = (H₁).tm
    · rw [ite_eq_left hk]
      have h' : p k (CD.z k) / 2 < -(deriv airyProfile (x : ℂ)).re := by
        simpa only [p, ite_eq_left hk] using h
      linarith only [h']
    · rw [ite_eq_right hk]
      simpa only [p, ite_eq_right hk] using h

/-- Chart conversion uniformly on a fixed, positive-energy Airy window. -/
lemma source_chartUT_window {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ {t : ℝ}, 0 < t → |uAiry (c n) t| ≤ M →
      virasoroDeltaChart (c n) (chartUT (c n) t) = t ∧
      |chartUT (c n) t| ≤ virasoroAC (c n) ^ 2 ∧
      |chartUT (c n) t - uAiry (c n) t| < δ := by
  obtain ⟨C, c₀, _, _, h⟩ := chartUT_sub_uAiry_err hM
  have hlim : Tendsto (fun n => C * (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul C
  filter_upwards [hc.eventually_ge_atTop c₀, hlim.eventually (gt_mem_nhds hδ),
    virasoroAC_sq_eventually_ge hc (M + 1)] with n hn hD hAc t ht hu
  obtain ⟨hR, hΔ, hdist⟩ := h hn ht hu
  exact ⟨hΔ, hR.trans hAc, (by rw [abs_sub_comm]; exact hdist.trans_lt hD)⟩

/-- The zeros in a fixed Airy strip are confined to the node windows. On the
allowed ray each window has at most one real zero, with the Airy multiplicity. -/
theorem source_airy_window_zero_data (C : CommonSource) (CD : HbClusterData H₁)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ k : Fin CD.K, CD.a < CD.z k - 2 * r₀ ∧ CD.z k + 2 * r₀ < CD.b) ∧
      (∀ j k : Fin CD.K, j ≠ k → 4 * r₀ ≤ |CD.z j - CD.z k|) ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ g : ℕ → ℝ → ℝ, (∀ᶠ n in atTop, IsSourceWeakExtremal C.src (c n) (g n)) →
      ∀ᶠ n in atTop,
        let F := psiTildeSrc C.src (c n) (g n)
        let uT := chartUT (c n) (C.src.T_V (c n))
        (∀ u ∈ Icc CD.a CD.b, F (u : ℂ) = 0 → ∃ k : Fin CD.K, |u - CD.z k| < r) ∧
        (∀ (k : Fin CD.K) (u v : ℝ), |u - CD.z k| < r → |v - CD.z k| < r →
          u ≤ uT → v ≤ uT → F (u : ℂ) = 0 → F (v : ℂ) = 0 → u = v) ∧
        (∀ (k : Fin CD.K) (u : ℝ), |u - CD.z k| < r → u ≤ uT → F (u : ℂ) = 0 →
          analyticOrderNatAt F (u : ℂ) = if CD.z k = (H₁).tm then 1 else 2) := by
  obtain ⟨r₀, hr₀, hwin, hsep, htm, hd⟩ := airycluster_deriv_neighborhoods CD
  refine ⟨r₀, hr₀, hwin, hsep, ?_⟩
  intro r hr hrle g hg
  let F := fun n => psiTildeSrc C.src (c n) (g n)
  let uT := fun n => chartUT (c n) (C.src.T_V (c n))
  let m := Nat.ceil (max |CD.a| |CD.b| + 2)
  let U := ball (0 : ℂ) ((m : ℝ) + 1)
  have hm : max |CD.a| |CD.b| + 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hseg (x : ℝ) (hx : x ∈ Icc CD.a CD.b) : (x : ℂ) ∈ U := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [hx.1, neg_abs_le CD.a, le_max_left |CD.a| |CD.b|, hm],
      by linarith only [hx.2, le_abs_self CD.b, le_max_right |CD.a| |CD.b|, hm]⟩
  have hball (k : Fin CD.K) {x : ℝ} (hx : x ∈ Icc (CD.z k - r₀) (CD.z k + r₀)) :
      x ∈ Icc CD.a CD.b :=
    ⟨by linarith only [hx.1, (hwin k).1, hr₀], by linarith only [hx.2, (hwin k).2, hr₀]⟩
  obtain ⟨huT, hbl⟩ := src_weakExtremal_blnorm C hc hg
  obtain ⟨han, hunif, hD, hD2⟩ := hbl m
  let W := ⋃ k : Fin CD.K, ball (CD.z k : ℂ) r
  have hOff := hurwitz_no_zeros_off (U := U) isOpen_ball
    (hunif.tendstoLocallyUniformlyOn.mono ball_subset_closedBall)
    (han.mono fun _ h => h.continuousOn.mono ball_subset_closedBall)
    (isCompact_Icc.image Complex.continuous_ofReal)
    (show Complex.ofReal '' Icc CD.a CD.b ⊆ U from fun _ ⟨x, hx, heq⟩ => heq ▸ hseg x hx)
    (show IsOpen W from isOpen_iUnion fun _ => isOpen_ball)
    (by
      rintro _ ⟨x, hx, rfl⟩ h0
      obtain ⟨k, hk⟩ := (CD.hzero_win (x : ℂ) (by simpa only [Complex.ofReal_re] using hx)).mp h0
      exact mem_iUnion.mpr ⟨k, hk ▸ mem_ball_self hr⟩)
  have hsign : ∀ᶠ n in atTop, ∀ (k : Fin CD.K) (x : ℝ),
      x ∈ Icc (CD.z k - r₀) (CD.z k + r₀) →
      if CD.z k = (H₁).tm then (deriv (F n) (x : ℂ)).re < 0
      else 0 < (deriv (deriv (F n)) (x : ℂ)).re := by
    rw [Filter.eventually_all]
    intro k
    obtain ⟨d, hdpos, hdp⟩ := hd k
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD d hdpos,
      Metric.tendstoUniformlyOn_iff.mp hD2 d hdpos] with n hn hn2 x hx
    have hxU := ball_subset_closedBall (hseg x (hball k hx))
    have h₁ := hn _ hxU
    have h₂ := hn2 _ hxU
    rw [dist_eq_norm] at h₁ h₂
    have hb₁ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h₁)
    have hb₂ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h₂)
    simp only [Complex.sub_re] at hb₁ hb₂
    have hlim := hdp x hx
    dsimp only [F]
    by_cases hk : CD.z k = (H₁).tm
    · rw [ite_eq_left hk] at hlim ⊢
      linarith only [hlim, hb₁.1]
    · rw [ite_eq_right hk] at hlim ⊢
      linarith only [hlim, hb₂.2]
  have hTc := src_uAiry_T_V_tendsto C hc
  have hTpos := eventually_pos_of_uAiry_tendsto hc hTc
  have hMt : 0 ≤ |airyZero 1| + 1 := by positivity
  have hA : ∀ᶠ n in atTop, |airyZero 1| + 1 ≥ |uAiry (c n) (C.src.T_V (c n))| :=
    hTc.abs.eventually (eventually_le_nhds (lt_add_one _))
  have hclose := huT.eventually (ball_mem_nhds (airyZero 1) hr₀)
  have hchart := source_chartUT_window hc hMt hr₀
  filter_upwards [hOff, hsign, han, hg, hc.eventually_gt_atTop 0, hc.eventually_ge_atTop (12 * C.a₀),
    virasoroAC_sq_eventually_ge hc (max (|airyZero 1| + 1) ((m : ℝ) + 1)), hclose, hchart, hA, hTpos]
    with n hoff hs han hg hcpos hcA hR hcl hct hA hTpos
  have hfloor : C.a₀ ≤ c n / 12 := by linarith only [hcA]
  have hM : 0 < C.src.cardyNorm (c n / 12) (g n) := hg.2.1 ▸ zero_lt_one
  obtain ⟨hΔT, hRT, _⟩ := hct hTpos hA
  have hVac (x : ℝ) (hx : (x : ℂ) ∈ U) : |x| ≤ virasoroAC (c n) ^ 2 := by
    have hx' := mem_ball_zero_iff.mp hx
    rw [Complex.norm_real, Real.norm_eq_abs] at hx'
    exact hx'.le.trans ((le_max_right _ _).trans hR)
  have hAt (x : ℝ) (hx : x ∈ Icc CD.a CD.b) : AnalyticAt ℂ (F n) (x : ℂ) :=
    han _ (ball_subset_closedBall (hseg x hx))
  have hposF (x : ℝ) (hx : (x : ℂ) ∈ U) (ht : x < uT n) : 0 ≤ (F n (x : ℂ)).re := by
    have hv := hVac x hx
    have hΔ := (virasoroDeltaChart_strictAnti hcpos).antitoneOn (abs_le.mp hv) (abs_le.mp hRT) ht.le
    rw [hΔT] at hΔ
    have hV := (C.at_ hfloor).pos_V (virasoroDeltaChart_pos hcpos hv)
    have hD := virasoroDeltaChart_deriv_le hcpos (abs_le.mp hv)
    have hD₀ := mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hcpos (1 / 3 : ℝ))
    have hJ : 0 ≤ -deriv (virasoroDeltaChart (c n)) x := by
      linarith only [hD, hD₀]
    rw [show (F n (x : ℂ)).re = _ from psiTildeSrc_re_ofReal C.src hcpos hg.1 hv]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM.le) hJ) (mul_nonneg (hg.2.2.2 _ hΔ) hV.le)
  have hbelow (k : Fin CD.K) (hk : CD.z k ≠ (H₁).tm) {x : ℝ}
      (hx : |x - CD.z k| < r) : x < uT n := by
    have hlt : CD.z k < (H₁).tm :=
      lt_of_not_ge fun h => hk (Finset.mem_singleton.mp ((CD.hS_top k).2 h))
    have hsep := htm k hk
    rw [abs_of_neg (sub_neg.mpr hlt)] at hsep
    have ht : |uT n - (H₁).tm| < r₀ := by
      change |chartUT (c n) (C.src.T_V (c n)) - airyZero 1| < r₀
      simpa only [mem_ball, Real.dist_eq] using hcl
    linarith only [(abs_lt.mp hx).2, (abs_lt.mp ht).1, hrle, hsep]
  have hmem {k : Fin CD.K} {x : ℝ} (hx : |x - CD.z k| < r) :
      x ∈ Icc (CD.z k - r₀) (CD.z k + r₀) :=
    ⟨by linarith only [(abs_lt.mp hx).1, hrle], by linarith only [(abs_lt.mp hx).2, hrle]⟩
  have hstationary (k : Fin CD.K) {x : ℝ} (hx : |x - CD.z k| < r) (hxt : x < uT n)
      (h0 : F n (x : ℂ) = 0) : deriv (F n) (x : ℂ) = 0 := by
    have hxU := hseg x (hball k (hmem hx))
    have hU : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ U :=
      continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hxU)
    apply deriv_eq_zero_of_real_min (hAt x (hball k (hmem hx))).differentiableAt
    · filter_upwards [hU, Iio_mem_nhds hxt] with y hy hyT
      rw [h0, Complex.zero_re]
      exact hposF y hy hyT
    · exact hU.mono fun y hy => psiTildeSrc_im_ofReal C.src hcpos hg.1 (hVac y hy)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro u hu h0
    have hw : (u : ℂ) ∈ W := by
      by_contra hn
      exact hoff _ ⟨⟨u, hu, rfl⟩, hn⟩ h0
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    refine ⟨k, ?_⟩
    simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hk
  · intro k u v hu hv _ _ h0u h0v
    let I := Icc (CD.z k - r₀) (CD.z k + r₀)
    by_cases hk : CD.z k = (H₁).tm
    · have hanti : StrictAntiOn (fun x : ℝ => (F n (x : ℂ)).re) I := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        · exact (continuousOn_of_forall_continuousAt fun x hx =>
            (hasDerivAt_re_of_complex (hAt x (hball k hx)).differentiableAt.hasDerivAt).continuousAt)
        · intro x hx
          have hxi : x ∈ I := interior_subset hx
          rw [(hasDerivAt_re_of_complex (hAt x (hball k hxi)).differentiableAt.hasDerivAt).deriv]
          simpa only [ite_eq_left hk] using hs k x hxi
      exact hanti.injOn (hmem hu) (hmem hv) (congrArg Complex.re (h0u.trans h0v.symm))
    · have hmono : StrictMonoOn (fun x : ℝ => (deriv (F n) (x : ℂ)).re) I := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · exact (continuousOn_of_forall_continuousAt fun x hx =>
            (hasDerivAt_re_of_complex (hAt x (hball k hx)).deriv.differentiableAt.hasDerivAt).continuousAt)
        · intro x hx
          have hxi : x ∈ I := interior_subset hx
          rw [(hasDerivAt_re_of_complex (hAt x (hball k hxi)).deriv.differentiableAt.hasDerivAt).deriv]
          simpa only [ite_eq_right hk] using hs k x hxi
      exact hmono.injOn (hmem hu) (hmem hv)
        (by rw [hstationary k hu (hbelow k hk hu) h0u, hstationary k hv (hbelow k hk hv) h0v])
  · intro k u hu _ h0
    have hau := hAt u (hball k (hmem hu))
    by_cases hk : CD.z k = (H₁).tm
    · have hneg : (deriv (F n) (u : ℂ)).re < 0 := by
        simpa only [ite_eq_left hk] using hs k u (hmem hu)
      have hne : deriv (F n) (u : ℂ) ≠ 0 := fun h => hneg.ne (by rw [h, Complex.zero_re])
      rw [ite_eq_left hk, analyticOrderNatAt, hau.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hne]
      rfl
    · have hpos : 0 < (deriv (deriv (F n)) (u : ℂ)).re := by
        simpa only [ite_eq_right hk] using hs k u (hmem hu)
      have hne : deriv (deriv (F n)) (u : ℂ) ≠ 0 := fun h => hpos.ne' (by rw [h, Complex.zero_re])
      rw [ite_eq_right hk]
      exact analyticOrderNatAt_two_of_derivatives hau h0 (hstationary k hu (hbelow k hk hu) h0) hne

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.source_airy_window_zero_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_airy_window_zero_data

end FormalResearch.ModularBootstrap.Mixtures
