module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin

/-! # A5 defect: the `gfin` shift lemma with local data

`gfin_shift'` needs `Φ`, `v` globally `C¹` and bounded on `[-1/2, W+1]`.  Here `Φ`, `v` are only `C¹` on `(-a, ∞)` (`a > 1/2`) and bounded on `[-1/2, W]`
(the physical data `C_pre` is controlled only up to `x_split`): `ext_C1` extends them by a smooth cutoff, `gfin_shift_loc` applies `gfin_shift'` on `[-1/2, W-1]`
and bounds the tail `[W-1, W]` of the difference by `4 P0 k e0 W^{-3/2}` (the mean value bound `|a^{-1/2} - b^{-1/2}| ≤ (1/2) m^{-3/2}|a - b|`).
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfinLoc

open UpperA5FPGfin UpperA5HatAssembly

theorem ext_C1 {f : ℝ → ℝ} {a : ℝ} (ha : 1 / 2 < a) (hf : ContDiffOn ℝ 1 f (Ioi (-a))) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ w : ℝ, -((1 / 2 + a) / 2) ≤ w → g w = f w := by
  set b : ℝ := (1 / 2 + a) / 2 with hb
  set a1 : ℝ := (b + a) / 2 with ha1
  have hba : b < a := by rw [hb]; linarith only [ha]
  have hb1 : 1 / 2 < b := by rw [hb]; linarith only [ha]
  have ha1b : b < a1 := by rw [ha1]; linarith only [hba]
  have ha1a : a1 < a := by rw [ha1]; linarith only [hba]
  set χ : ℝ → ℝ := fun w => Real.smoothTransition ((w + a1) / (a1 - b)) with hχ
  have hχc : ContDiff ℝ 1 χ := by
    have : ContDiff ℝ 1 (fun w : ℝ => (w + a1) / (a1 - b)) := by fun_prop
    exact (Real.smoothTransition.contDiff (n := 1)).comp this
  have hden : 0 < a1 - b := by linarith only [ha1b]
  refine ⟨fun w => χ w * f w, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : -a < w
    · exact hχc.contDiffAt.mul (hf.contDiffAt (Ioi_mem_nhds hw))
    · have hw' : w < -a1 := by linarith only [not_lt.mp hw, ha1a]
      have : (fun w => χ w * f w) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hw'] with y hy
        have : χ y = 0 := by
          rw [hχ]
          apply Real.smoothTransition.zero_of_nonpos
          rw [div_nonpos_iff]; right; exact ⟨by have hy' : y < -a1 := hy; linarith only [hy'], hden.le⟩
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · intro w hw
    have : χ w = 1 := by
      rw [hχ]
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div hden]; linarith only [hw, ha1b]
    simp [this]

theorem rpow_diff_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ (-(1 / 2) : ℝ) - b ^ (-(1 / 2) : ℝ)| ≤ 1 / 2 * m ^ (-(3 / 2) : ℝ) * |a - b| := by
  have hd : ∀ t ∈ Ici m, HasDerivAt (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (-(1 / 2) * t ^ (-(3 / 2) : ℝ)) t := by
    intro t ht
    have := Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2)) (Or.inl (hm.trans_le ht).ne')
    convert this using 2
    norm_num
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => t ^ (-(1 / 2) : ℝ))
    (f' := fun t => -(1 / 2) * t ^ (-(3 / 2) : ℝ)) (s := Ici m) (C := 1 / 2 * m ^ (-(3 / 2) : ℝ))
    (fun t ht => (hd t ht).hasDerivWithinAt) ?_ (convex_Ici m) ha hb
  · simp only [Real.norm_eq_abs] at this
    rw [abs_sub_comm, abs_sub_comm a b]
    exact this
  · intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0),
      abs_of_pos (Real.rpow_pos_of_pos (hm.trans_le ht) _)]
    have : t ^ (-(3 / 2) : ℝ) ≤ m ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hm ht (by norm_num)
    linarith only [this]


/-- `Φ · kern k ∘ v` is interval integrable on `[-1/2, W]` for a `C¹` chart `v ≈ id` with `v' ≥ 3/4` and bounded continuous `Φ`. -/
theorem integ_comp {Φ v : ℝ → ℝ} {W P0 e0 k : ℝ} (hΦ : ContinuousOn Φ (Icc (-(1 / 2) : ℝ) W))
    (hv : ContinuousOn v (Icc (-(1 / 2) : ℝ) W)) (hvd : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, HasDerivAt v (deriv v w) w)
    (hP0 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |Φ w| ≤ P0) (he : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |v w - w| ≤ e0)
    (hd : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, 3 / 4 ≤ deriv v w) (he1 : e0 ≤ 1 / 4) (hW : 1 ≤ W) (hk : 0 ≤ k) :
    IntervalIntegrable (fun w => Φ w * UpperA5FPGfin.kern k (v w)) MeasureTheory.volume (-(1 / 2)) W := by
  have hP0' : 0 ≤ P0 := (abs_nonneg _).trans (hP0 0 ⟨by norm_num, by linarith⟩)
  have he0 : 0 ≤ e0 := (abs_nonneg _).trans (he 0 ⟨by norm_num, by linarith⟩)
  have hmu : MonotoneOn (fun w => v w - 3 / 4 * w) (Icc (-(1 / 2) : ℝ) W) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hv.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (((hvd x ⟨hx.1.le, hx.2.le⟩).sub ((hasDerivAt_id' x).const_mul (3 / 4))).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd2 : HasDerivAt (fun w => v w - 3 / 4 * w) (deriv v x - 3 / 4 * 1) x :=
        (hvd x ⟨hx.1.le, hx.2.le⟩).sub ((hasDerivAt_id' x).const_mul (3 / 4))
      rw [hd2.deriv]
      have := hd x ⟨hx.1.le, hx.2.le⟩
      linarith
  have hmono : MonotoneOn v (Icc (-(1 / 2) : ℝ) W) := by
    intro x hx y hy hxy
    have := hmu hx hy hxy
    linarith
  have hcrossI : ∀ w ∈ Icc (-e0) e0, w ∈ Icc (-(1 / 2) : ℝ) W := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨w0, hw0, hvw0⟩ : ∃ w0 ∈ Icc (-e0) e0, v w0 = 0 := by
    have hcont : ContinuousOn v (Icc (-e0) e0) := hv.mono hcrossI
    have h1 := (abs_le.mp (he (-e0) (hcrossI _ ⟨le_rfl, by linarith⟩))).2
    have h2 := (abs_le.mp (he e0 (hcrossI _ ⟨by linarith, le_rfl⟩))).1
    exact intermediate_value_Icc (show -e0 ≤ e0 by linarith) hcont ⟨by linarith, by linarith⟩
  have hw0I : w0 ∈ Icc (-(1 / 2) : ℝ) W := hcrossI w0 hw0
  have hw0W : w0 < W := by linarith [hw0.2]
  have hz : ∀ w ∈ Icc (-(1 / 2) : ℝ) w0, Φ w * UpperA5FPGfin.kern k (v w) = 0 := fun w hw => by
    have h1 : v w ≤ v w0 := hmono ⟨hw.1, by linarith [hw.2, hw0I.2]⟩ hw0I hw.2
    rw [kern_of_nonpos (by rw [hvw0] at h1; exact h1), mul_zero]
  have hint1 : IntervalIntegrable (fun w => Φ w * UpperA5FPGfin.kern k (v w)) MeasureTheory.volume (-(1 / 2)) w0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hw0.1] : (-(1 / 2) : ℝ) ≤ w0)).2
      (integrableOn_zero.congr_fun (fun w hw => (hz w ⟨hw.1.le, hw.2⟩).symm) measurableSet_Ioc)
  set s : Set ℝ := Ioc w0 W with hs
  have hsI : s ⊆ Icc (-(1 / 2) : ℝ) W := fun w hw => ⟨by linarith [hw.1, hw0I.1], hw.2⟩
  have hlow : ∀ w ∈ s, 3 / 4 * (w - w0) ≤ v w := by
    intro w hw
    have h2 := hmu hw0I (hsI hw) hw.1.le
    simp only [hvw0] at h2
    linarith
  have hvpos : ∀ w ∈ s, 0 < v w := fun w hw => by
    have := hlow w hw
    have : 0 < 3 / 4 * (w - w0) := by have := hw.1; nlinarith
    linarith
  have hFint : IntegrableOn (fun w => Φ w * UpperA5FPGfin.kern k (v w)) s := by
    have hcont : ContinuousOn (fun w => Φ w * UpperA5FPGfin.kern k (v w)) s := by
      have h1 : ContinuousOn (fun w => Φ w * (k * (v w) ^ (-(1 / 2) : ℝ))) s :=
        (hΦ.mono hsI).mul (continuousOn_const.mul
          ((hv.mono hsI).rpow_const (fun w hw => Or.inl (hvpos w hw).ne')))
      exact h1.congr (fun w hw => by rw [kern_of_pos (hvpos w hw)])
    have hint : IntegrableOn (fun w : ℝ => (w - w0) ^ (-(1 / 2) : ℝ)) s := by
      have := (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (a := 0) (b := W - w0)
        (by norm_num)).comp_sub_right w0
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : w0 ≤ W)).1
        (by simpa using this)
      simpa [one_div] using h2
    refine MeasureTheory.Integrable.mono' ((hint.const_mul (P0 * k * (3 / 4 : ℝ) ^ (-(1 / 2) : ℝ))))
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with w hw
    have hpos := hvpos w hw
    have hwp : 0 < w - w0 := sub_pos.2 hw.1
    rw [Real.norm_eq_abs, abs_mul, kern_of_pos hpos, abs_of_nonneg (mul_nonneg hk (Real.rpow_nonneg hpos.le _))]
    have h3 : (v w) ^ (-(1 / 2) : ℝ) ≤ (3 / 4 * (w - w0)) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hlow w hw) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hwp.le] at h3
    have h4 := hP0 w (hsI hw)
    have h5 : 0 ≤ (3 / 4 : ℝ) ^ (-(1 / 2) : ℝ) * (w - w0) ^ (-(1 / 2) : ℝ) := by positivity
    calc |Φ w| * (k * (v w) ^ (-(1 / 2) : ℝ)) ≤ P0 * (k * ((3 / 4 : ℝ) ^ (-(1 / 2) : ℝ) * (w - w0) ^ (-(1 / 2) : ℝ))) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 hk) (mul_nonneg hk (Real.rpow_nonneg hpos.le _)) hP0'
      _ = _ := by ring
  have hint2 : IntervalIntegrable (fun w => Φ w * UpperA5FPGfin.kern k (v w)) MeasureTheory.volume w0 W :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw0W.le).2 hFint
  exact hint1.trans hint2


theorem gfin_shift_loc {Φ v : ℝ → ℝ} {W P0 P1 e0 d1 a : ℝ} (ha : 1 / 2 < a)
    (hΦ : ContDiffOn ℝ 1 Φ (Ioi (-a))) (hv : ContDiffOn ℝ 1 v (Ioi (-a)))
    (hP0 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |Φ w| ≤ P0) (hP1 : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv Φ w| ≤ P1)
    (he : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |v w - w| ≤ e0) (hd : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |deriv v w - 1| ≤ d1)
    (he0 : 0 ≤ e0) (he1 : e0 ≤ 1 / 4) (hd0 : 0 ≤ d1) (hd1 : d1 ≤ 1 / 4) (hW : 3 ≤ W) :
    |(∫ w in (-(1 / 2) : ℝ)..W, Φ w * gfin (v w)) - ∫ w in (0 : ℝ)..W, Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))| ≤
      kGfin * (3 * (2 * P0 * d1 + P1 * e0) * √(W - 1) + 2 * P0 * e0 / √(W - 1)) +
        4 * P0 * kGfin * e0 * W ^ (-(3 / 2) : ℝ) := by
  obtain ⟨gΦ, hgΦ, hΦe⟩ := ext_C1 ha hΦ
  obtain ⟨gv, hgv, hve⟩ := ext_C1 ha hv
  set b : ℝ := (1 / 2 + a) / 2 with hb
  have hb1 : (-(1 / 2) : ℝ) > -b := by rw [hb]; linarith only [ha]
  have hderΦ : ∀ w : ℝ, -(1 / 2) ≤ w → deriv gΦ w = deriv Φ w := fun w hw =>
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds (show -b < w by linarith only [hb1, hw])] with y hy
      exact hΦe y (le_of_lt hy))
  have hderv : ∀ w : ℝ, -(1 / 2) ≤ w → deriv gv w = deriv v w := fun w hw =>
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds (show -b < w by linarith only [hb1, hw])] with y hy
      exact hve y (le_of_lt hy))
  have hge : ∀ w : ℝ, -(1 / 2) ≤ w → -b ≤ w := fun w hw => by linarith only [hb1, hw]
  have hW1 : 1 ≤ W - 1 := by linarith only [hW]
  have hmain := gfin_shift' (Φ := gΦ) (v := gv) (W := W - 1) (P0 := P0) (P1 := P1) (e0 := e0) (d1 := d1) hgΦ hgv
    (fun w hw => by
      rw [hΦe w (hge w hw.1)]; exact hP0 w ⟨hw.1, by linarith only [hw.2]⟩)
    (fun w hw => by
      rw [hderΦ w hw.1]; exact hP1 w ⟨hw.1, by linarith only [hw.2]⟩)
    (fun w hw => by
      rw [hve w (hge w hw.1)]; exact he w ⟨hw.1, by linarith only [hw.2]⟩)
    (fun w hw => by
      rw [hderv w hw.1]; exact hd w ⟨hw.1, by linarith only [hw.2]⟩)
    he0 he1 hd0 hd1 hW1
  -- replace the extensions by the originals on `[-1/2, W-1]`
  have hI1 : (∫ w in (-(1 / 2) : ℝ)..(W - 1), gΦ w * gfin (gv w)) =
      ∫ w in (-(1 / 2) : ℝ)..(W - 1), Φ w * gfin (v w) := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le (by linarith only [hW])] at hw
    rw [hΦe w (hge w hw.1), hve w (hge w hw.1)]
  have hI2 : (∫ w in (0 : ℝ)..(W - 1), gΦ w * (kGfin * w ^ (-(1 / 2) : ℝ))) =
      ∫ w in (0 : ℝ)..(W - 1), Φ w * (kGfin * w ^ (-(1 / 2) : ℝ)) := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le (by linarith only [hW])] at hw
    rw [hΦe w (hge w (by linarith only [hw.1]))]
  rw [hI1, hI2] at hmain
  -- integrability on the whole interval
  have hmem : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, w ∈ Ioi (-a) := fun w hw => by
    show -a < w; linarith only [hw.1, ha]
  have hΦc : ContinuousOn Φ (Icc (-(1 / 2) : ℝ) W) := hΦ.continuousOn.mono hmem
  have hvc : ContinuousOn v (Icc (-(1 / 2) : ℝ) W) := hv.continuousOn.mono hmem
  have hvd : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, HasDerivAt v (deriv v w) w := fun w hw =>
    (((hv.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds (hmem w hw)))).hasDerivAt
  have hdge : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, 3 / 4 ≤ deriv v w := fun w hw => by
    have := (abs_le.mp (hd w hw)).1; linarith only [this, hd1]
  have hint := integ_comp hΦc hvc hvd hP0 he hdge he1 (by linarith only [hW]) kGfin_nonneg
  have hint' : IntervalIntegrable (fun w => Φ w * gfin (v w)) MeasureTheory.volume (-(1 / 2)) W := by
    simpa only [gfin_eq_kern] using hint
  have hr : IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2) : ℝ)) MeasureTheory.volume 0 W :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmodel : IntervalIntegrable (fun w => Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))) MeasureTheory.volume 0 W := by
    refine (hr.const_mul kGfin).continuousOn_mul ?_
    rw [uIcc_of_le (by linarith only [hW])]
    exact hΦc.mono (fun w hw => ⟨by linarith only [hw.1], hw.2⟩)
  have hmemU : ∀ t ∈ Icc (-(1 / 2) : ℝ) W, t ∈ uIcc (-(1 / 2) : ℝ) W := fun t ht => by
    rw [uIcc_of_le (by linarith only [hW])]; exact ht
  have hmemU0 : ∀ t ∈ Icc (0 : ℝ) W, t ∈ uIcc (0 : ℝ) W := fun t ht => by
    rw [uIcc_of_le (by linarith only [hW])]; exact ht
  have hle1 : (-(1 / 2) : ℝ) ≤ W - 1 := by linarith only [hW]
  have hsplit1 : (∫ w in (-(1 / 2) : ℝ)..W, Φ w * gfin (v w)) =
      (∫ w in (-(1 / 2) : ℝ)..(W - 1), Φ w * gfin (v w)) + ∫ w in (W - 1)..W, Φ w * gfin (v w) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint'.mono_set (uIcc_subset_uIcc (hmemU _ ⟨le_rfl, by linarith only [hW]⟩) (hmemU _ ⟨hle1, by linarith only [hW]⟩)))
      (hint'.mono_set (uIcc_subset_uIcc (hmemU _ ⟨hle1, by linarith only [hW]⟩) (hmemU _ ⟨by linarith only [hW], le_rfl⟩)))).symm
  have hsplit2 : (∫ w in (0 : ℝ)..W, Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))) =
      (∫ w in (0 : ℝ)..(W - 1), Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))) +
        ∫ w in (W - 1)..W, Φ w * (kGfin * w ^ (-(1 / 2) : ℝ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hmodel.mono_set (uIcc_subset_uIcc (hmemU0 _ ⟨le_rfl, by linarith only [hW]⟩) (hmemU0 _ ⟨by linarith only [hW], by linarith only [hW]⟩)))
      (hmodel.mono_set (uIcc_subset_uIcc (hmemU0 _ ⟨by linarith only [hW], by linarith only [hW]⟩) (hmemU0 _ ⟨by linarith only [hW], le_rfl⟩)))).symm
  have hi1 : IntervalIntegrable (fun w => Φ w * gfin (v w)) MeasureTheory.volume (W - 1) W :=
    hint'.mono_set (uIcc_subset_uIcc (hmemU _ ⟨hle1, by linarith only [hW]⟩) (hmemU _ ⟨by linarith only [hW], le_rfl⟩))
  have hi2 : IntervalIntegrable (fun w => Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))) MeasureTheory.volume (W - 1) W :=
    hmodel.mono_set (uIcc_subset_uIcc (hmemU0 _ ⟨by linarith only [hW], by linarith only [hW]⟩) (hmemU0 _ ⟨by linarith only [hW], le_rfl⟩))
  have htail : |∫ w in (W - 1)..W, (Φ w * gfin (v w) - Φ w * (kGfin * w ^ (-(1 / 2) : ℝ)))| ≤
      4 * P0 * kGfin * e0 * W ^ (-(3 / 2) : ℝ) := by
    have hm : (0 : ℝ) < W - 5 / 4 := by linarith only [hW]
    have hmW : W / 4 ≤ W - 5 / 4 := by linarith only [hW]
    have hm32 : (W - 5 / 4) ^ (-(3 / 2) : ℝ) ≤ 8 * W ^ (-(3 / 2) : ℝ) := by
      have h1 : (W - 5 / 4) ^ (-(3 / 2) : ℝ) ≤ (W / 4) ^ (-(3 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith only [hW]) hmW (by norm_num)
      have h2 : (W / 4) ^ (-(3 / 2) : ℝ) = 8 * W ^ (-(3 / 2) : ℝ) := by
        rw [Real.div_rpow (by linarith only [hW]) (by norm_num)]
        have h4 : (4 : ℝ) ^ (-(3 / 2) : ℝ) = 1 / 8 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          rw [show (2 : ℝ) * (-(3 / 2)) = -3 by norm_num, Real.rpow_neg (by norm_num)]
          norm_num
        have h5 : (4 : ℝ) ^ (-(3 / 2) : ℝ) ≠ 0 := by rw [h4]; norm_num
        field_simp
        rw [h4]; norm_num
      linarith only [h1, h2]
    have hP00 : 0 ≤ P0 := (abs_nonneg _).trans (hP0 0 ⟨by norm_num, by linarith only [hW]⟩)
    have hk := kGfin_nonneg
    have hbd : ∀ w ∈ uIoc (W - 1) W, ‖Φ w * gfin (v w) - Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))‖ ≤
        4 * P0 * kGfin * e0 * W ^ (-(3 / 2) : ℝ) := by
      intro w hw
      rw [uIoc_of_le (by linarith only [hW])] at hw
      have hwI : w ∈ Icc (-(1 / 2) : ℝ) W := ⟨by linarith only [hw.1, hW], hw.2⟩
      have hve' := abs_le.mp (he w hwI)
      have hvm : W - 5 / 4 ≤ v w := by linarith only [hve'.1, hw.1, he1]
      have hwm : W - 5 / 4 ≤ w := by linarith only [hw.1]
      have hvpos : 0 < v w := lt_of_lt_of_le hm hvm
      rw [gfin_eq_kern, kern_of_pos hvpos, Real.norm_eq_abs,
        show Φ w * (kGfin * v w ^ (-(1 / 2) : ℝ)) - Φ w * (kGfin * w ^ (-(1 / 2) : ℝ)) =
          Φ w * kGfin * (v w ^ (-(1 / 2) : ℝ) - w ^ (-(1 / 2) : ℝ)) by ring, abs_mul, abs_mul,
        abs_of_nonneg hk]
      have hdiff := rpow_diff_le hm hvm hwm
      have hvw : |v w - w| ≤ e0 := he w hwI
      calc |Φ w| * kGfin * |v w ^ (-(1 / 2) : ℝ) - w ^ (-(1 / 2) : ℝ)|
          ≤ P0 * kGfin * (1 / 2 * (W - 5 / 4) ^ (-(3 / 2) : ℝ) * e0) := by
            have h1 := hdiff.trans (mul_le_mul_of_nonneg_left hvw
              (by positivity : 0 ≤ 1 / 2 * (W - 5 / 4) ^ (-(3 / 2) : ℝ)))
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hP0 w hwI) hk) h1 (abs_nonneg _) (by positivity)
        _ ≤ P0 * kGfin * (1 / 2 * (8 * W ^ (-(3 / 2) : ℝ)) * e0) := by gcongr
        _ = _ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by rw [show |W - (W - 1)| = 1 by rw [show W - (W - 1) = 1 by ring]; norm_num]; ring
  have hsub : (∫ w in (-(1 / 2) : ℝ)..W, Φ w * gfin (v w)) - ∫ w in (0 : ℝ)..W, Φ w * (kGfin * w ^ (-(1 / 2) : ℝ)) =
      ((∫ w in (-(1 / 2) : ℝ)..(W - 1), Φ w * gfin (v w)) - ∫ w in (0 : ℝ)..(W - 1), Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))) +
        ∫ w in (W - 1)..W, (Φ w * gfin (v w) - Φ w * (kGfin * w ^ (-(1 / 2) : ℝ))) := by
    rw [intervalIntegral.integral_sub hi1 hi2, hsplit1, hsplit2]; ring
  rw [hsub]
  exact (abs_add_le _ _).trans (add_le_add hmain htail)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfinLoc.gfin_shift_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gfin_shift_loc

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfinLoc
