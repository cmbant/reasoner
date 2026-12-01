module

public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaZ

/-!
# Unconditional Band-Moment Bounds (`B_1 ≤ 1`, `B_2 ≤ 2`) for Signed Common Sources at a General Cutoff Radius

Source: `CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `FT-L.FW` (`wone:ftlfw`), Step 1, for `C : CommonSource`.

* `band_sums_le_src_thr`: `B₁ ≤ 1`, `B₂ ≤ 2` for every weakly feasible `g` and every cutoff radius `A_thr > 0`, the analogue
  for `C.src` of `band_sums_leW_thr`; `band_sums_le_src` (in `SourceNodes`) is the case `A_thr = virasoroAThr`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open Crossing PoissonJensen TipFront ConcreteBootstrap FixedWeightTip FixedWeightBand WeightAxioms
open FormalResearch.ModularBootstrap.Chart

/-- **Band bounds with vacuum slack** (`wone:slack`, Step 1 of `wone:ftlfw`): `B₁ ≤ 1` and `B₂ ≤ 2 + η` for a test with normalised vacuum slack `η`. Zero slack is `band_sums_le_src_thr`. -/
lemma band_sums_le_src_thr_slack {C : CommonSource} (Q : LemmaQSrcData C) {A_thr c' R T η : ℝ} (hA : 0 < A_thr)
    (hc' : Q.cQ ≤ c') (hR_thr : A_thr ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsSlackFeasible (c' / 12) T η g)
    (hdl : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_lo : virasoroDeltaChart c' 0 ≤ T)
    (hT_hi : T ≤ virasoroDeltaChart c' (-A_thr)) :
    bandB1Src C.src c' R T g ≤ 1 ∧ bandB2Src C.src c' R g ≤ 2 + η := by
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by have := Q.hcQ_10000; linarith) hc'
  have ha : C.a₀ ≤ c' / 12 := Q.a0_le hc'
  have hM_pos : 0 < C.src.cardyNorm (c' / 12) g := hg.2.1
  have hM_nn : 0 ≤ (C.src.cardyNorm (c' / 12) g)⁻¹ := inv_nonneg.mpr hM_pos.le
  have hR_pos : 0 < R := lt_of_lt_of_le hA hR_thr
  have hA2_nn : 0 ≤ Q.AC c' ^ 2 := sq_nonneg _
  have hu_mem := Q.UT_between hc'_pos
    (by linarith : -(Q.AC c' ^ 2) ≤ -R) hA2_nn (by linarith : -R ≤ 0) hT_lo
    (hT_hi.trans ((Q.deltaChart_strictAnti hc'_pos).antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [hA]⟩
      (by linarith)))
  set u_T := virasoroUT c' T
  have hΔ_uT : virasoroDeltaChart c' u_T = T := hu_mem.2
  have hRm : -R ∈ Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2) := ⟨by linarith, by linarith⟩
  have hΔ_T_le : T ≤ virasoroDeltaChart c' (-R) := by
    rw [← hΔ_uT]
    exact (Q.deltaChart_strictAnti hc'_pos).antitoneOn hRm
      ⟨by linarith [hu_mem.1.1], by linarith [hu_mem.1.2]⟩ hu_mem.1.1
  have hΨ_cont_all : ContinuousOn (fun v : ℝ => (psiTildeSrc C.src c' g (v : ℂ)).re)
      (Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2)) :=
    Complex.continuous_re.comp_continuousOn
      ((Q.analytic hc' hg.1).continuousOn.comp continuous_ofReal.continuousOn fun v hv =>
        Q.closedBall_subset_psiDom hc'_pos (by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hv))
  have hL1_A2 : ∫ u in (-(Q.AC c' ^ 2))..(Q.AC c' ^ 2),
      ‖psiTildeSrc C.src c' g (u : ℂ)‖ ≤ 1 := (Q.part3 hc' hg).2.1
  have h_abs_int_le : ∀ {a b : ℝ}, -(Q.AC c' ^ 2) ≤ a → a ≤ b → b ≤ Q.AC c' ^ 2 →
      |∫ u in a..b, (psiTildeSrc C.src c' g (u : ℂ)).re| ≤ 1 := by
    intro a b ha0 hab hb0
    have hnorm_cont : ContinuousOn (fun u : ℝ => ‖psiTildeSrc C.src c' g (u : ℂ)‖)
        (Icc (-(Q.AC c' ^ 2)) (Q.AC c' ^ 2)) :=
      continuous_norm.comp_continuousOn
        ((Q.analytic hc' hg.1).continuousOn.comp continuous_ofReal.continuousOn fun v hv =>
          Q.closedBall_subset_psiDom hc'_pos (by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hv))
    have h1 : |∫ u in a..b, (psiTildeSrc C.src c' g (u : ℂ)).re| ≤
        ∫ u in a..b, ‖psiTildeSrc C.src c' g (u : ℂ)‖ := by
      calc |∫ u in a..b, (psiTildeSrc C.src c' g (u : ℂ)).re|
          ≤ ∫ u in a..b, |(psiTildeSrc C.src c' g (u : ℂ)).re| := by
            simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
              (f := fun u : ℝ => (psiTildeSrc C.src c' g (u : ℂ)).re) (μ := volume) hab
        _ ≤ ∫ u in a..b, ‖psiTildeSrc C.src c' g (u : ℂ)‖ :=
            intervalIntegral.integral_mono_on hab
              ((continuous_abs.comp_continuousOn (hΨ_cont_all.mono (Icc_subset_Icc ha0 hb0))).intervalIntegrable_of_Icc hab)
              ((hnorm_cont.mono (Icc_subset_Icc ha0 hb0)).intervalIntegrable_of_Icc hab)
              fun u _ => Complex.abs_re_le_norm _
    have hsub1 : ∫ u in a..b, ‖psiTildeSrc C.src c' g (u : ℂ)‖ ≤
        ∫ u in (-(Q.AC c' ^ 2))..(Q.AC c' ^ 2), ‖psiTildeSrc C.src c' g (u : ℂ)‖ := by
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        ((hnorm_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (μ := volume) ha0)
        ((hnorm_cont.mono (Icc_subset_Icc ha0 le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        ((hnorm_cont.mono (Icc_subset_Icc ha0 hb0)).intervalIntegrable_of_Icc (μ := volume) hab)
        ((hnorm_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hb0)
      have hnn1 : 0 ≤ ∫ u in (-(Q.AC c' ^ 2))..a, ‖psiTildeSrc C.src c' g (u : ℂ)‖ :=
        intervalIntegral.integral_nonneg ha0 fun _ _ => norm_nonneg _
      have hnn2 : 0 ≤ ∫ u in b..(Q.AC c' ^ 2), ‖psiTildeSrc C.src c' g (u : ℂ)‖ :=
        intervalIntegral.integral_nonneg hb0 fun _ _ => norm_nonneg _
      linarith
    exact h1.trans (hsub1.trans hL1_A2)
  have hB1 : bandB1Src C.src c' R T g ≤ 1 := by
    have hcont_t : ContinuousOn (fun t : ℝ => g t * C.src.cardyV (c' / 12) t)
        (Icc T (virasoroDeltaChart c' (-R))) := by
      have hT_nn : 0 ≤ T := (Q.deltaChart_pos hc'_pos (by rw [abs_zero]; exact hA2_nn)).le.trans hT_lo
      exact (hg.1.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_nn))
    have hi_num : IntervalIntegrable
        (fun t : ℝ => (-virasoroUT c' t) * (g t * C.src.cardyV (c' / 12) t))
        volume T (virasoroDeltaChart c' (-R)) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hΔ_T_le ?_
      refine ContinuousOn.mul ?_ hcont_t
      have hcont_u : ContinuousOn (virasoroUT c') (Icc T (virasoroDeltaChart c' (-R))) := by
        intro t ht
        have hΔ0 : virasoroDeltaChart c' 0 ≤ t := hT_lo.trans ht.1
        have hu_t := Q.UT_between hc'_pos (by linarith : -(Q.AC c' ^ 2) ≤ -R)
          hA2_nn (by linarith : -R ≤ 0) hΔ0 ht.2
        have ht_open : ((t / c' : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hmem := virasoroDeltaChart_div_mem hc'_pos
            (Q.abs_le_virasoro hc'_pos.le (abs_le.mpr ⟨hu_t.1.1.trans' (by linarith), hu_t.1.2.trans (by linarith)⟩))
          rw [hu_t.2] at hmem
          have hmem' : t / c' ∈ Icc (xiBar - chartParams.r_xi0) (xiBar + chartParams.r_xi0) := hmem
          exact (abs_le.mpr ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩).trans_lt
            (chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
        have hc_div : ContinuousAt (fun s : ℝ => ((s / c' : ℝ) : ℂ)) t :=
          (Complex.continuous_ofReal.comp (continuous_id.div_const c')).continuousAt
        have huinf_cont : ContinuousAt virasoroUInf ((t / c' : ℝ) : ℂ) :=
          (virasoroUInf_an _ ht_open).continuousAt
        have hcomp : ContinuousAt (fun s : ℝ => c' ^ (2 / 3 : ℝ) * (virasoroUInf ((s / c' : ℝ) : ℂ)).re) t :=
          continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (huinf_cont.comp_of_eq hc_div rfl))
        exact hcomp.continuousWithinAt
      exact hcont_u.neg
    have h_int_mono : ∫ t in T..(virasoroDeltaChart c' (-R)),
        (-virasoroUT c' t) * (g t * C.src.cardyV (c' / 12) t) ≤
        ∫ t in T..(virasoroDeltaChart c' (-R)),
          R * (g t * C.src.cardyV (c' / 12) t) := by
      refine intervalIntegral.integral_mono_on hΔ_T_le hi_num
        (hcont_t.const_mul R |>.intervalIntegrable_of_Icc hΔ_T_le) fun t ht => ?_
      have hΔ0 : virasoroDeltaChart c' 0 ≤ t := hT_lo.trans ht.1
      have hu_t := Q.UT_between hc'_pos (by linarith : -(Q.AC c' ^ 2) ≤ -R)
        hA2_nn (by linarith : -R ≤ 0) hΔ0 ht.2
      have ht_nn : 0 ≤ t := (Q.deltaChart_pos hc'_pos (by rw [abs_zero]; exact hA2_nn)).le.trans hΔ0
      have hgv_nn : 0 ≤ g t * C.src.cardyV (c' / 12) t :=
        mul_nonneg (hg.2.2.2 t ht.1) ((C.at_ ha).nonneg_V ht_nn)
      exact mul_le_mul_of_nonneg_right (by linarith [hu_t.1.1]) hgv_nn
    have h_cov := psiTildeSrc_re_integral_eq C.src hc'_pos hg.1 (a := -R) (b := u_T)
      (by linarith [Q.AC_sq_le_virasoro hc'_pos.le])
      (by linarith [hu_mem.1.2, Q.AC_sq_le_virasoro hc'_pos.le]) hu_mem.1.1
    rw [hΔ_uT] at h_cov
    have h_abs := (abs_le.mp (h_abs_int_le (by linarith) hu_mem.1.1 (by linarith [hu_mem.1.2]))).2
    unfold bandB1Src
    calc R⁻¹ * (C.src.cardyNorm (c' / 12) g)⁻¹ *
          ∫ t in T..(virasoroDeltaChart c' (-R)),
            (-virasoroUT c' t) * (g t * C.src.cardyV (c' / 12) t)
        ≤ R⁻¹ * (C.src.cardyNorm (c' / 12) g)⁻¹ *
            ∫ t in T..(virasoroDeltaChart c' (-R)),
              R * (g t * C.src.cardyV (c' / 12) t) :=
          mul_le_mul_of_nonneg_left h_int_mono (mul_nonneg (inv_nonneg.mpr hR_pos.le) hM_nn)
      _ = (C.src.cardyNorm (c' / 12) g)⁻¹ *
            ∫ t in T..(virasoroDeltaChart c' (-R)),
              g t * C.src.cardyV (c' / 12) t := by
          rw [intervalIntegral.integral_const_mul]; field_simp [hR_pos.ne']
      _ = ∫ u in (-R)..u_T, (psiTildeSrc C.src c' g (u : ℂ)).re := h_cov.symm
      _ ≤ 1 := h_abs
  have hB2 : bandB2Src C.src c' R g ≤ 2 + η := by
    have hgv_int : IntegrableOn (fun t => g t * C.src.cardyV (c' / 12) t) (Ioi 0) :=
      hg.1.int_cardy.norm.mono'
        (((hg.1.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs])
    have h_vac_le : ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t ≤
        η * C.src.cardyNorm (c' / 12) g := hg.2.2.1
    set t_lo := virasoroDeltaChart c' (Q.AC c' ^ 2)
    set t_hi := virasoroDeltaChart c' (-R)
    have ht_lo_pos : 0 < t_lo := Q.deltaChart_pos hc'_pos (abs_of_nonneg hA2_nn).le
    have ht_lo_hi : t_lo ≤ t_hi :=
      (Q.deltaChart_strictAnti hc'_pos).antitoneOn hRm ⟨by linarith, le_rfl⟩ (by linarith)
    have hsp1 : ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t =
        (∫ t in Ioc 0 t_lo, g t * C.src.cardyV (c' / 12) t) +
          (∫ t in Ioc t_lo t_hi, g t * C.src.cardyV (c' / 12) t) +
          ∫ t in Ioi t_hi, g t * C.src.cardyV (c' / 12) t := by
      have h1 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hgv_int.mono_set Ioc_subset_Ioi_self) (hgv_int.mono_set (Ioi_subset_Ioi ht_lo_pos.le))
      rw [Ioc_union_Ioi_eq_Ioi ht_lo_pos.le] at h1
      have h2 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hgv_int.mono_set (Ioi_subset_Ioi ht_lo_pos.le)).mono_set Ioc_subset_Ioi_self)
        (hgv_int.mono_set (Ioi_subset_Ioi (ht_lo_pos.le.trans ht_lo_hi)))
      rw [Ioc_union_Ioi_eq_Ioi ht_lo_hi] at h2
      linarith [h1, h2]
    have h_lobe_eq : -(∫ t in Ioc 0 t_lo, g t * C.src.cardyV (c' / 12) t) ≤
        ∫ t in (0 : ℝ)..t_lo, |g t| * C.src.cardyV (c' / 12) t := by
      rw [← intervalIntegral.integral_of_le ht_lo_pos.le, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on ht_lo_pos.le
        (((hg.1.cont.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono
          Icc_subset_Ici_self).neg.intervalIntegrable_of_Icc ht_lo_pos.le)
        (((hg.1.cont.abs.mul (C.src.continuous_cardyV (c' / 12)).continuousOn).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_lo_pos.le)
        fun t ht => ?_
      have hV := (C.at_ ha).nonneg_V ht.1
      calc -(g t * C.src.cardyV (c' / 12) t) = (-g t) * C.src.cardyV (c' / 12) t := by ring
        _ ≤ |g t| * C.src.cardyV (c' / 12) t := mul_le_mul_of_nonneg_right (neg_le_abs _) hV
    have hIci_Ioi : ∫ t in Ici t_hi, g t * C.src.cardyV (c' / 12) t =
        ∫ t in Ioi t_hi, g t * C.src.cardyV (c' / 12) t :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    have h_sum_t : ∫ t in Ici t_hi, g t * C.src.cardyV (c' / 12) t ≤
        -(∫ t in t_lo..t_hi, g t * C.src.cardyV (c' / 12) t) +
          (∫ t in (0 : ℝ)..t_lo, |g t| * C.src.cardyV (c' / 12) t) + η * C.src.cardyNorm (c' / 12) g := by
      rw [intervalIntegral.integral_of_le ht_lo_hi, hIci_Ioi]
      linarith only [h_vac_le, hsp1, h_lobe_eq]
    have hmul := mul_le_mul_of_nonneg_left h_sum_t hM_nn
    have h_cov := psiTildeSrc_re_integral_eq C.src hc'_pos hg.1 (a := -R) (b := Q.AC c' ^ 2)
      (by linarith [Q.AC_sq_le_virasoro hc'_pos.le])
      (Q.AC_sq_le_virasoro hc'_pos.le) (by linarith)
    have h_abs := (abs_le.mp (h_abs_int_le (a := -R) (b := Q.AC c' ^ 2)
      (by linarith) (by linarith) le_rfl)).1
    have hηM : (C.src.cardyNorm (c' / 12) g)⁻¹ * (η * C.src.cardyNorm (c' / 12) g) = η := by
      field_simp [hM_pos.ne']
    unfold bandB2Src
    simp only [mul_add, mul_neg] at hmul
    have hdl_eq : (C.src.cardyNorm (c' / 12) g)⁻¹ *
        ∫ t in (0 : ℝ)..t_lo, |g t| * C.src.cardyV (c' / 12) t =
        deltaLobeSrc C.src Q.r_1 c' g := rfl
    linarith [hmul, h_cov, h_abs, hdl_eq, hdl, hηM]
  exact ⟨hB1, hB2⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.band_sums_le_src_thr_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_sums_le_src_thr_slack

/-- Unconditional band bounds `B₁ ≤ 1` and `B₂ ≤ 2` (hence `B₁ + B₂ ≤ 3`) for a weakly feasible `g` of `C.src` and every
cutoff radius `A_thr > 0` (`band_sums_le_src` is the case `A_thr = virasoroAThr`), for `T ∈ [Δ(-R), Δ(-A_thr)]` and
`deltaLobeSrc C.src Q.r_1 c' g < 1 / 2` (from Lemma `Q(3)`). -/
lemma band_sums_le_src_thr {C : CommonSource} (Q : LemmaQSrcData C) {A_thr c' R T : ℝ} (hA : 0 < A_thr)
    (hc' : Q.cQ ≤ c') (hR_thr : A_thr ≤ R) (hR_ub : R + 1 ≤ Q.AC c' ^ 2)
    {g : ℝ → ℝ} (hg : C.src.IsWeaklyFeasible (c' / 12) T g)
    (hdl : deltaLobeSrc C.src Q.r_1 c' g < 1 / 2)
    (hT_lo : virasoroDeltaChart c' 0 ≤ T)
    (hT_hi : T ≤ virasoroDeltaChart c' (-A_thr)) :
    bandB1Src C.src c' R T g ≤ 1 ∧ bandB2Src C.src c' R g ≤ 2 := by
  obtain ⟨h1, h2⟩ := band_sums_le_src_thr_slack Q hA hc' hR_thr hR_ub (Q.isSlackZero hc' hg) hdl hT_lo hT_hi
  exact ⟨h1, by linarith [h2]⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.band_sums_le_src_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_sums_le_src_thr

end FormalResearch.ModularBootstrap.Mixtures
