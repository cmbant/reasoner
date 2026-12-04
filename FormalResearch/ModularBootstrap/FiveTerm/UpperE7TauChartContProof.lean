module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContRegular
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartContGlue
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartHol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartPieceReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartWindow

/-!
# Continuum chart regularity for E7

The finite version of the lobe and continuum comparison in `ctu:tip-kernel`
(1), used in `cts:shifted-langer` (1), proves the remaining chart input to
E7 for the reference vacuum. The contour representative agrees with the
original continuum expression on the entire window, including the old
and new tips. Its value and first derivative are bounded at order `1/c`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped

private theorem chart_real_ball {R x : ℝ} (hx : |x| < R) : (x : ℂ) ∈ ball 0 R := by
  simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hx

private theorem chart_real_hasDerivAt {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hr : ∀ x : ℝ, |x| < R → f (x : ℂ) = ((f (x : ℂ)).re : ℂ)) {x : ℝ} (hx : |x| < R) :
    HasDerivAt (fun y : ℝ => (f (y : ℂ)).re) (deriv f (x : ℂ)).re x ∧
      ((deriv f (x : ℂ)).re : ℂ) = deriv f (x : ℂ) := by
  have h := (hf.differentiableAt (isOpen_ball.mem_nhds (chart_real_ball hx))).hasDerivAt
  refine ⟨h.real_of_complex, ?_⟩
  have hev : (fun y : ℝ => f (y : ℂ)) =ᶠ[𝓝 x] fun y : ℝ => ((f (y : ℂ)).re : ℂ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy using hr y hy
  exact (h.real_of_complex.ofReal_comp.congr_of_eventuallyEq hev).unique h.comp_ofReal

private theorem chart_rep_comp_bound {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {F g S : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F U) (hg : ContDiffOn ℝ 1 g V)
    (hS : ContDiffOn ℝ 1 S V) {x D T c : ℝ}
    (hx : x ∈ V) (hxg : g x ∈ U) (hT : 0 ≤ T) (hgB : |deriv g x| ≤ T)
    (hFB : |F (g x)| + |deriv F (g x)| ≤ D / c)
    (hSB : |S x| + |deriv S x| ≤ T / c) :
    |F (g x) - S x| + |deriv (fun y => F (g y) - S y) x| ≤ ((1 + T) * D + T) / c := by
  have hDg := ((hg.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have hDF := ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxg)).hasDerivAt
  have hDS := ((hS.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have hder : deriv (fun y => F (g y) - S y) x =
      deriv F (g x) * deriv g x - deriv S x := ((hDF.comp x hDg).sub hDS).deriv
  rw [hder]
  have hv : |F (g x) - S x| ≤ |F (g x)| + |S x| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (F (g x)) (-S x)
  have hd : |deriv F (g x) * deriv g x - deriv S x| ≤
      |deriv F (g x) * deriv g x| + |deriv S x| := by
    simpa only [← sub_eq_add_neg, abs_neg] using
      abs_add_le (deriv F (g x) * deriv g x) (-deriv S x)
  rw [abs_mul] at hd
  have hp := mul_le_mul_of_nonneg_left hgB (abs_nonneg (deriv F (g x)))
  calc
    _ ≤ (1 + T) * (|F (g x)| + |deriv F (g x)|) + (|S x| + |deriv S x|) := by
      nlinarith only [hv, hd, hp, mul_nonneg hT (abs_nonneg (F (g x))), abs_nonneg (deriv F (g x))]
    _ ≤ (1 + T) * (D / c) + T / c :=
      add_le_add (mul_le_mul_of_nonneg_left hFB (by linarith only [hT])) hSB
    _ = _ := by ring

/-- **E7 continuum input, `ctu:tip-kernel` (1).** The finite exact continuum
and lobe comparison with the shifted Airy model satisfies the full
`TauChartCont` window contract. The proof uses the bounded holomorphic
chart from E0 and the exact finite cut appearing in the Lean potential. -/
theorem tauChartCont_reg : TauChartCont := by
  obtain ⟨R, C, hR, hC, hHol⟩ := exists_chartShift
  obtain ⟨w₀, hw₀, _, hOld⟩ := tauChart_langer_window (R := R / 8) (by positivity)
  obtain ⟨rG, hrG, _, hGeo⟩ := window_geo_unif
  obtain ⟨w, T, hw, hwsmall, hwξ, hT, hSub⟩ := tauChart_subtractions_reg (lt_min hw₀ hrG)
  have hww : w ≤ w₀ := hwsmall.trans (min_le_left _ _)
  have hwG : w ≤ rG := hwsmall.trans (min_le_right _ _)
  obtain ⟨ν, hν, hνk, hWin⟩ := tauChart_window hw hwξ
  refine ⟨w, hw, ν, hν, fun ρ₂ hρ₂ P hP Ce Cs _ => ?_⟩
  let Q := P.toCutoffParams
  obtain ⟨B, cG, _, _, hG⟩ := hGeo P (hP.trans hνk)
  obtain ⟨e, cW, he, hcW, hW⟩ := hWin P hP
  obtain ⟨cS, _, hS⟩ := hSub P
  let m := min (R / 64) (e / 8)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hmR : m ≤ R / 64 := min_le_left _ _
  have hme : m ≤ e / 8 := min_le_right _ _
  obtain ⟨D, cD, hD, _, hRep⟩ := chartContourRepresentative_reg hR hC hm hmR
  let cδ := (16 * Q.Kδ) ^ 2 + 1
  let c₀ := max cW (max cS (max cD (max cδ (max (2 * C) (C / m)))))
  refine pieceReg_of_contDiffOn_window (hρ₂.trans hwG) hG
    ⟨(1 + T) * D + T, c₀, by positivity, hcW.trans (le_max_left _ _), ?_⟩
  intro c d hc lo hlo _
  have hcAll : cW ≤ c ∧ cS ≤ c ∧ cD ≤ c ∧ cδ ≤ c ∧ 2 * C ≤ c ∧ C / m ≤ c := by
    simpa only [c₀, max_le_iff] using hc
  obtain ⟨hcW', hcS', hcD', hcδ', hcHol, hcSmall⟩ := hcAll
  have hc1 : 1 < c := by
    have hq := Q.Kδ_pos
    have hn : 0 < (16 * Q.Kδ) ^ 2 := by positivity
    dsimp [cδ] at hcδ'
    linarith only [hn, hcδ']
  have hc0 := zero_lt_one.trans hc1
  have hδ0 := delta_pos Q hc1
  have hδ1 := delta_lt_quarter Q hcδ'
  have hcm : C / c ≤ m := (div_le_iff₀ hc0).2 (by
    have hh := (div_le_iff₀ hm).1 hcSmall
    linarith only [hh])
  have hchalf : C / c ≤ 1 / 2 := (div_le_iff₀ hc0).2 (by linarith only [hcHol])
  obtain ⟨f, hf, hftrace, hfb, hLip⟩ := hHol (delta Q c) hδ0 hδ1 c hc0 hcHol
  obtain ⟨_, hX, hY, hGap⟩ := hW c hcW'
  obtain ⟨hKer, hHat, hSubC, hSubB⟩ := hS c hcS'
  let Y := pieceYc Q c
  let r := langerTau Y
  let a := -R / 4
  let H := R / 4
  let A := lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)
  let U := Ioo (a + 4 * m) (r - 4 * m)
  let V := Ioo (xiStar - 2 * w) (xiStar + 2 * w)
  let W := Icc (xiStar - w) (xiStar + w)
  let J := Icc lo (xsplit Q c)
  let g : ℝ → ℝ := fun x => (f (x : ℂ)).re
  let g' : ℝ → ℝ := fun x => (deriv f (x : ℂ)).re
  let tHat := tauHat Q c
  let F := chartContourRepresentative R r c A f
  let G : ℝ → ℝ := fun x => F (tHat x) - tauChartSubtractions P c x
  have hWold : ∀ x ∈ W, |langerTau x| < R / 8 := by
    intro x hx
    exact hOld x ⟨by linarith only [hx.1, hww], by linarith only [hx.2, hww]⟩
  have hWV : W ⊆ V := fun x hx => ⟨by linarith only [hx.1, hw], by linarith only [hx.2, hw]⟩
  have hJ : J ⊆ W := by
    intro x hx
    exact ⟨by linarith only [hlo, hρ₂, hx.1], hx.2.trans hX.2⟩
  have hYW : Y ∈ W := ⟨by linarith only [hw, hY.1], hY.2⟩
  have hrOld := hWold Y hYW
  have hrE : e ≤ r := by
    have hh := hGap xiStar ⟨by linarith only [hw], hX.1.le⟩
    rw [langerTau_xiStar, sub_zero] at hh
    exact hh
  have hr : r ∈ Icc (8 * m) (R / 8) := ⟨by linarith only [hrE, hme], (abs_lt.mp hrOld).2.le⟩
  have ha0 : a < 0 := by dsimp [a]; linarith only [hR]
  have hr0 : 0 < r := he.trans_le hrE
  have hH : 0 < H := by dsimp [H]; positivity
  have hab := ha0.le.trans hr0.le
  obtain ⟨hrect, _, _⟩ := chartLogRectangle_geometry hm hmR hr
  have hrealRect : ∀ x ∈ Icc a r, (x : ℂ) ∈ ball 0 R := by
    intro x hx
    apply hrect
    rw [Complex.mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx, left_mem_Icc.mpr hH.le⟩
  have hrCast : ∀ x : ℝ, |x| < R → f (x : ℂ) = (g x : ℂ) := by
    intro x hx
    rw [hftrace x hx]
    simp only [g, hftrace x hx, Complex.ofReal_re]
  have htrace : ∀ x ∈ Icc a r, g x = x + c⁻¹ * psiDelta (delta Q c) x := by
    intro x hx
    have h := mem_ball_zero_iff.mp (hrealRect x hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact (congrArg Complex.re (hftrace x h)).trans (Complex.ofReal_re _)
  have hDeriv : ∀ x ∈ Icc a r, HasDerivAt g (g' x) x ∧ (g' x : ℂ) = deriv f (x : ℂ) := by
    intro x hx
    have h := mem_ball_zero_iff.mp (hrealRect x hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact chart_real_hasDerivAt hf hrCast h
  have hgC : ContinuousOn g (Icc a r) := fun x hx => (hDeriv x hx).1.continuousAt.continuousWithinAt
  have hg' : ∀ x ∈ Icc a r, 0 < g' x := by
    intro x hx
    have h := (Complex.abs_re_le_norm (deriv f (x : ℂ) - 1)).trans
      ((hfb (x : ℂ) (hrealRect x hx)).2.1.trans hchalf)
    rw [Complex.sub_re, Complex.one_re] at h
    change 0 < (deriv f (x : ℂ)).re
    linarith only [(abs_le.mp h).1]
  have hgM : StrictMonoOn g (Icc a r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a r) hgC ?_
    rw [interior_Icc]
    intro x hx
    rw [(hDeriv x (Ioo_subset_Icc_self hx)).1.deriv]
    exact hg' x (Ioo_subset_Icc_self hx)
  have hshift : ∀ x ∈ Icc a r, |g x - x| ≤ m := by
    intro x hx
    have h := (Complex.abs_re_le_norm (f (x : ℂ) - (x : ℂ))).trans
      ((hfb (x : ℂ) (hrealRect x hx)).1.trans hcm)
    simpa only [g, Complex.sub_re, Complex.ofReal_re] using h
  have hga : g a ≤ 0 := by
    have h := (abs_le.mp (hshift a (left_mem_Icc.mpr hab))).2
    dsimp [a] at h
    linarith only [h, hmR, hR]
  have hgr : 0 ≤ g r := by
    have h := (abs_le.mp (hshift r (right_mem_Icc.mpr hab))).1
    linarith only [h, hr.1, hm]
  have hgt : ∀ x ∈ W, g (langerTau x) = tHat x := by
    intro x hx
    have hh := hftrace (langerTau x) ((hWold x hx).trans (by linarith only [hR]))
    exact (congrArg Complex.re hh).trans (Complex.ofReal_re _)
  have hA : 0 ≤ A := by
    have hl := lam_pos7 hc0
    have hn : 0 ≤ tauChartCut Q c := by unfold tauChartCut; positivity
    exact mul_nonneg hl.le (Real.rpow_nonneg hn _)
  have hfs : f (r : ℂ) = (tHat Y : ℂ) :=
    (hrCast r (hrOld.trans (by linarith only [hR]))).trans (congrArg Complex.ofReal (hgt Y hYW))
  have hMass : (chartPhase (c * kTip) (r : ℂ) (f (r : ℂ))).re =
      2 * tauChartModelCount c A - 2 * tauChartModelCount c (f (r : ℂ)).re := by
    rw [hfs, Complex.ofReal_re]
    exact chartPhase_re_at_pieceYc Q hc0 hY.1
  obtain ⟨hBelow, hFC, hFB⟩ := hRep c hcD' r hr f hf (fun z hz => ⟨(hfb z hz).1, (hfb z hz).2.1⟩)
    (fun z hz hzIm => (div_nonneg hzIm (by norm_num)).trans ((hfb z hz).2.2 hzIm)) A hA hMass
  change (∀ t ∈ U, t < min (g r) A) at hBelow
  have huJ : ∀ x ∈ J, langerTau x ∈ Ioo a r := by
    intro x hx
    have h₁ := (abs_lt.mp (hWold x (hJ hx))).1
    have h₂ := hGap x ⟨by linarith only [hlo, hρ₂, hx.1], hx.2⟩
    exact ⟨by dsimp [a]; linarith only [h₁, hR], by linarith only [h₂, he]⟩
  have htJ : ∀ x ∈ J, tHat x ∈ U := by
    intro x hx
    have h₁ := (abs_lt.mp (hWold x (hJ hx))).1
    have h₂ := hGap x ⟨by linarith only [hlo, hρ₂, hx.1], hx.2⟩
    have h₃ := abs_le.mp (hshift (langerTau x) (Ioo_subset_Icc_self (huJ x hx)))
    rw [hgt x (hJ hx)] at h₃
    change e ≤ r - langerTau x at h₂
    exact ⟨by dsimp [a]; linarith only [h₁, h₃.1, hmR, hR],
      by linarith only [h₂, h₃.2, hme, hm]⟩
  let V' := V ∩ tHat ⁻¹' U
  have hV' : IsOpen V' := hHat.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  refine ⟨G, V', hV', fun x hx => ⟨hWV (hJ hx), htJ x hx⟩,
    (hFC.comp (hHat.mono inter_subset_left) (fun x hx => hx.2)).sub (hSubC.mono inter_subset_left),
    ?_, ?_⟩
  · intro x hx _
    let u := langerTau x
    let t := tHat x
    have hxu := huJ x hx
    have hgu : g u = t := hgt x (hJ hx)
    have hPos : 0 < x := by have h := (hJ hx).1; linarith only [h, hwξ]
    have hyW : ∀ y ∈ Icc xiStar Y, y ∈ W := fun y hy =>
      ⟨by linarith only [hy.1, hw], hy.2.trans hY.2⟩
    have hcont : ContinuousOn (chartKer Q c x) (Icc xiStar Y) :=
      hKer.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨hWV (hJ hx), hWV (hyW y hy)⟩)
    have hhat : ∀ y ∈ Ioc xiStar Y, y ≠ x → tHat x ≠ tHat y := by
      intro y hy hyx ht
      have hyw := hyW y (Ioc_subset_Icc_self hy)
      have hyr : langerTau y ∈ Icc a r := by
        have hh := (abs_lt.mp (hWold y hyw)).1
        exact ⟨by dsimp [a]; linarith only [hh, hR],
          langerTau_strictMonoOn.monotoneOn (xiStar_pos.trans hy.1)
            (xiStar_pos.trans hY.1) hy.2⟩
      have hτ := hgM.injOn (Ioo_subset_Icc_self hxu) hyr
        ((hgt x (hJ hx)).trans (ht.trans (hgt y hyw).symm))
      exact hyx (langerTau_strictMonoOn.injOn hPos (xiStar_pos.trans hy.1) hτ).symm
    have hcut : t < A := (hBelow t (htJ x hx)).trans_le (min_le_right _ _)
    have hRectReal : ∀ v ∈ Icc a r, f (v : ℂ) = (g v : ℂ) := by
      intro v hv
      apply hrCast
      simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hrealRect v hv
    obtain ⟨hI, hContour⟩ := chartPhaseLog_contour (K := c * kTip) ha0 hr0 hH hxu hrect hf
      hRectReal hgM (fun z hz => (hfb z (hrect hz)).2.2 hz.2.1) hLip
      (div_nonneg hC.le hc0.le) (fun z hz => ⟨(hfb z hz).1, (hfb z hz).2.1⟩)
    change IntervalIntegrable
      (fun v : ℝ => (chartSlope (c * kTip) f v).re * Real.log (g v - g u)) volume a r at hI
    change (-(∫ v in a..r, (chartSlope (c * kTip) f v).re * Real.log (g v - g u)) +
      π * (chartPhase (c * kTip) u (g u)).im =
      chartLogArc a r H (chartSlope (c * kTip) f) f (g u) +
        π * (chartPhase (c * kTip) a (g a)).im) at hContour
    rw [hgu] at hI hContour
    let bottom : ℝ → ℝ := fun v => (chartPhaseSlope (c * kTip) v (g v) (g' v)).re * Real.log (g v - t)
    have hbottomEq : ∀ v ∈ Icc a r,
        (chartSlope (c * kTip) f v).re * Real.log (g v - t) = bottom v := by
      intro v hv
      rw [chartSlope, hRectReal v hv, ← (hDeriv v hv).2]
    have hI' : IntervalIntegrable bottom volume a r := hI.congr_uIoo (by
      rw [uIoo, min_eq_left hab, max_eq_right hab]
      exact fun v hv => hbottomEq v (Ioo_subset_Icc_self hv))
    have hBtm : (∫ v in a..r, (chartSlope (c * kTip) f v).re * Real.log (g v - t)) =
        ∫ v in a..r, bottom v := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      exact hbottomEq
    rw [hBtm] at hContour
    have heq := tauChartCont_eq_arc_add_cut P hc0 hδ0 hδ1 d hPos hY.1.le hcont hhat hcut
      (a := a) (g := g) (g' := g') ha0.le hga hgr hgC hgM htrace
      (fun v hv => (hDeriv v (Ioo_subset_Icc_self hv)).1)
      (fun v hv => (hg' v (Ioo_subset_Icc_self hv)).le) hI' hContour
    rw [heq]
    change F t - _ = _
    unfold F chartContourRepresentative
    rw [hRectReal a (left_mem_Icc.mpr hab)]
  · intro x hx
    exact chart_rep_comp_bound isOpen_Ioo isOpen_Ioo hFC hHat hSubC (hWV (hJ hx)) (htJ x hx)
      hT (hSubB x (hJ hx)).1 (hFB _ (htJ x hx)) (hSubB x (hJ hx)).2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_reg

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **E7 continuum input, `ctu:tip-kernel` (1).** The finite exact continuum
and lobe comparison with the shifted Airy model satisfies the full
`TauChartCont` window contract. The proof uses the bounded holomorphic
chart from E0 and the exact finite cut appearing in the Lean potential. -/
theorem tauChartCont_regOf (D : UpperDatum) : TauChartContOf D := by
  obtain ⟨R, C, hR, hC, hHol⟩ := exists_chartShiftOf D.toOuterTipDatum
  obtain ⟨w₀, hw₀, _, hOld⟩ := tauChart_langer_window (R := R / 8) (by positivity)
  obtain ⟨rG, hrG, _, hGeo⟩ := window_geo_unifOf D.toOuterTipDatum
  obtain ⟨w, T, hw, hwsmall, hwξ, hT, hSub⟩ := tauChart_subtractions_regOf D.toOuterTipDatum (lt_min hw₀ hrG)
  have hww : w ≤ w₀ := hwsmall.trans (min_le_left _ _)
  have hwG : w ≤ rG := hwsmall.trans (min_le_right _ _)
  obtain ⟨ν, hν, hνk, hWin⟩ := tauChart_windowOf D.toOuterTipDatum hw hwξ
  refine ⟨w, hw, ν, hν, fun ρ₂ hρ₂ P hP Ce Cs _ => ?_⟩
  let Q := P.toCutoffParams
  obtain ⟨B, cG, _, _, hG⟩ := hGeo P (hP.trans hνk)
  obtain ⟨e, cW, he, hcW, hW⟩ := hWin P hP
  obtain ⟨cS, _, hS⟩ := hSub P
  let m := min (R / 64) (e / 8)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hmR : m ≤ R / 64 := min_le_left _ _
  have hme : m ≤ e / 8 := min_le_right _ _
  obtain ⟨Dd, cD, hD, _, hRep⟩ := chartContourRepresentative_reg hR hC hm hmR
  let cδ := (16 * Q.Kδ) ^ 2 + 1
  let c₀ := max cW (max cS (max cD (max cδ (max (2 * C) (C / m)))))
  refine pieceReg_of_contDiffOn_windowOf D (hρ₂.trans hwG) hG
    ⟨(1 + T) * Dd + T, c₀, by positivity, hcW.trans (le_max_left _ _), ?_⟩
  intro c d hc lo hlo _
  have hcAll : cW ≤ c ∧ cS ≤ c ∧ cD ≤ c ∧ cδ ≤ c ∧ 2 * C ≤ c ∧ C / m ≤ c := by
    simpa only [c₀, max_le_iff] using hc
  obtain ⟨hcW', hcS', hcD', hcδ', hcHol, hcSmall⟩ := hcAll
  have hc1 : 1 < c := by
    have hq := Q.Kδ_pos
    have hn : 0 < (16 * Q.Kδ) ^ 2 := by positivity
    dsimp [cδ] at hcδ'
    linarith only [hn, hcδ']
  have hc0 := zero_lt_one.trans hc1
  have hδ0 := delta_pos Q hc1
  have hδ1 := delta_lt_quarter Q hcδ'
  have hcm : C / c ≤ m := (div_le_iff₀ hc0).2 (by
    have hh := (div_le_iff₀ hm).1 hcSmall
    linarith only [hh])
  have hchalf : C / c ≤ 1 / 2 := (div_le_iff₀ hc0).2 (by linarith only [hcHol])
  obtain ⟨f, hf, hftrace, hfb, hLip⟩ := hHol (delta Q c) hδ0 hδ1 c hc0 hcHol
  obtain ⟨_, hX, hY, hGap⟩ := hW c hcW'
  obtain ⟨hKer, hHat, hSubC, hSubB⟩ := hS c hcS'
  let Y := pieceYcOf D.toOuterTipDatum Q c
  let r := langerTau Y
  let a := -R / 4
  let H := R / 4
  let A := lam c * (tauChartCut Q c) ^ (2 / 3 : ℝ)
  let U := Ioo (a + 4 * m) (r - 4 * m)
  let V := Ioo (xiStar - 2 * w) (xiStar + 2 * w)
  let W := Icc (xiStar - w) (xiStar + w)
  let J := Icc lo (xsplitOf D.toOuterTipDatum Q c)
  let g : ℝ → ℝ := fun x => (f (x : ℂ)).re
  let g' : ℝ → ℝ := fun x => (deriv f (x : ℂ)).re
  let tHat := tauHatOf D.toOuterTipDatum Q c
  let F := chartContourRepresentative R r c A f
  let G : ℝ → ℝ := fun x => F (tHat x) - tauChartSubtractionsOf D.toOuterTipDatum P c x
  have hWold : ∀ x ∈ W, |langerTau x| < R / 8 := by
    intro x hx
    exact hOld x ⟨by linarith only [hx.1, hww], by linarith only [hx.2, hww]⟩
  have hWV : W ⊆ V := fun x hx => ⟨by linarith only [hx.1, hw], by linarith only [hx.2, hw]⟩
  have hJ : J ⊆ W := by
    intro x hx
    exact ⟨by linarith only [hlo, hρ₂, hx.1], hx.2.trans hX.2⟩
  have hYW : Y ∈ W := ⟨by linarith only [hw, hY.1], hY.2⟩
  have hrOld := hWold Y hYW
  have hrE : e ≤ r := by
    have hh := hGap xiStar ⟨by linarith only [hw], hX.1.le⟩
    rw [langerTau_xiStar, sub_zero] at hh
    exact hh
  have hr : r ∈ Icc (8 * m) (R / 8) := ⟨by linarith only [hrE, hme], (abs_lt.mp hrOld).2.le⟩
  have ha0 : a < 0 := by dsimp [a]; linarith only [hR]
  have hr0 : 0 < r := he.trans_le hrE
  have hH : 0 < H := by dsimp [H]; positivity
  have hab := ha0.le.trans hr0.le
  obtain ⟨hrect, _, _⟩ := chartLogRectangle_geometry hm hmR hr
  have hrealRect : ∀ x ∈ Icc a r, (x : ℂ) ∈ ball 0 R := by
    intro x hx
    apply hrect
    rw [Complex.mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx, left_mem_Icc.mpr hH.le⟩
  have hrCast : ∀ x : ℝ, |x| < R → f (x : ℂ) = (g x : ℂ) := by
    intro x hx
    rw [hftrace x hx]
    simp only [g, hftrace x hx, Complex.ofReal_re]
  have htrace : ∀ x ∈ Icc a r, g x = x + c⁻¹ * UpperE0.psiDeltaOf D.toOuterTipDatum (delta Q c) x := by
    intro x hx
    have h := mem_ball_zero_iff.mp (hrealRect x hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact (congrArg Complex.re (hftrace x h)).trans (Complex.ofReal_re _)
  have hDeriv : ∀ x ∈ Icc a r, HasDerivAt g (g' x) x ∧ (g' x : ℂ) = deriv f (x : ℂ) := by
    intro x hx
    have h := mem_ball_zero_iff.mp (hrealRect x hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact chart_real_hasDerivAt hf hrCast h
  have hgC : ContinuousOn g (Icc a r) := fun x hx => (hDeriv x hx).1.continuousAt.continuousWithinAt
  have hg' : ∀ x ∈ Icc a r, 0 < g' x := by
    intro x hx
    have h := (Complex.abs_re_le_norm (deriv f (x : ℂ) - 1)).trans
      ((hfb (x : ℂ) (hrealRect x hx)).2.1.trans hchalf)
    rw [Complex.sub_re, Complex.one_re] at h
    change 0 < (deriv f (x : ℂ)).re
    linarith only [(abs_le.mp h).1]
  have hgM : StrictMonoOn g (Icc a r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a r) hgC ?_
    rw [interior_Icc]
    intro x hx
    rw [(hDeriv x (Ioo_subset_Icc_self hx)).1.deriv]
    exact hg' x (Ioo_subset_Icc_self hx)
  have hshift : ∀ x ∈ Icc a r, |g x - x| ≤ m := by
    intro x hx
    have h := (Complex.abs_re_le_norm (f (x : ℂ) - (x : ℂ))).trans
      ((hfb (x : ℂ) (hrealRect x hx)).1.trans hcm)
    simpa only [g, Complex.sub_re, Complex.ofReal_re] using h
  have hga : g a ≤ 0 := by
    have h := (abs_le.mp (hshift a (left_mem_Icc.mpr hab))).2
    dsimp [a] at h
    linarith only [h, hmR, hR]
  have hgr : 0 ≤ g r := by
    have h := (abs_le.mp (hshift r (right_mem_Icc.mpr hab))).1
    linarith only [h, hr.1, hm]
  have hgt : ∀ x ∈ W, g (langerTau x) = tHat x := by
    intro x hx
    have hh := hftrace (langerTau x) ((hWold x hx).trans (by linarith only [hR]))
    exact (congrArg Complex.re hh).trans (Complex.ofReal_re _)
  have hA : 0 ≤ A := by
    have hl := lam_pos7 hc0
    have hn : 0 ≤ tauChartCut Q c := by unfold tauChartCut; positivity
    exact mul_nonneg hl.le (Real.rpow_nonneg hn _)
  have hfs : f (r : ℂ) = (tHat Y : ℂ) :=
    (hrCast r (hrOld.trans (by linarith only [hR]))).trans (congrArg Complex.ofReal (hgt Y hYW))
  have hMass : (chartPhase (c * kTip) (r : ℂ) (f (r : ℂ))).re =
      2 * tauChartModelCount c A - 2 * tauChartModelCount c (f (r : ℂ)).re := by
    rw [hfs, Complex.ofReal_re]
    exact chartPhase_re_at_pieceYcOf D.toOuterTipDatum Q hc0 hY.1
  obtain ⟨hBelow, hFC, hFB⟩ := hRep c hcD' r hr f hf (fun z hz => ⟨(hfb z hz).1, (hfb z hz).2.1⟩)
    (fun z hz hzIm => (div_nonneg hzIm (by norm_num)).trans ((hfb z hz).2.2 hzIm)) A hA hMass
  change (∀ t ∈ U, t < min (g r) A) at hBelow
  have huJ : ∀ x ∈ J, langerTau x ∈ Ioo a r := by
    intro x hx
    have h₁ := (abs_lt.mp (hWold x (hJ hx))).1
    have h₂ := hGap x ⟨by linarith only [hlo, hρ₂, hx.1], hx.2⟩
    exact ⟨by dsimp [a]; linarith only [h₁, hR], by linarith only [h₂, he]⟩
  have htJ : ∀ x ∈ J, tHat x ∈ U := by
    intro x hx
    have h₁ := (abs_lt.mp (hWold x (hJ hx))).1
    have h₂ := hGap x ⟨by linarith only [hlo, hρ₂, hx.1], hx.2⟩
    have h₃ := abs_le.mp (hshift (langerTau x) (Ioo_subset_Icc_self (huJ x hx)))
    rw [hgt x (hJ hx)] at h₃
    change e ≤ r - langerTau x at h₂
    exact ⟨by dsimp [a]; linarith only [h₁, h₃.1, hmR, hR],
      by linarith only [h₂, h₃.2, hme, hm]⟩
  let V' := V ∩ tHat ⁻¹' U
  have hV' : IsOpen V' := hHat.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  refine ⟨G, V', hV', fun x hx => ⟨hWV (hJ hx), htJ x hx⟩,
    (hFC.comp (hHat.mono inter_subset_left) (fun x hx => hx.2)).sub (hSubC.mono inter_subset_left),
    ?_, ?_⟩
  · intro x hx _
    let u := langerTau x
    let t := tHat x
    have hxu := huJ x hx
    have hgu : g u = t := hgt x (hJ hx)
    have hPos : 0 < x := by have h := (hJ hx).1; linarith only [h, hwξ]
    have hyW : ∀ y ∈ Icc xiStar Y, y ∈ W := fun y hy =>
      ⟨by linarith only [hy.1, hw], hy.2.trans hY.2⟩
    have hcont : ContinuousOn (chartKerOf D.toOuterTipDatum Q c x) (Icc xiStar Y) :=
      hKer.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨hWV (hJ hx), hWV (hyW y hy)⟩)
    have hhat : ∀ y ∈ Ioc xiStar Y, y ≠ x → tHat x ≠ tHat y := by
      intro y hy hyx ht
      have hyw := hyW y (Ioc_subset_Icc_self hy)
      have hyr : langerTau y ∈ Icc a r := by
        have hh := (abs_lt.mp (hWold y hyw)).1
        exact ⟨by dsimp [a]; linarith only [hh, hR],
          langerTau_strictMonoOn.monotoneOn (xiStar_pos.trans hy.1)
            (xiStar_pos.trans hY.1) hy.2⟩
      have hτ := hgM.injOn (Ioo_subset_Icc_self hxu) hyr
        ((hgt x (hJ hx)).trans (ht.trans (hgt y hyw).symm))
      exact hyx (langerTau_strictMonoOn.injOn hPos (xiStar_pos.trans hy.1) hτ).symm
    have hcut : t < A := (hBelow t (htJ x hx)).trans_le (min_le_right _ _)
    have hRectReal : ∀ v ∈ Icc a r, f (v : ℂ) = (g v : ℂ) := by
      intro v hv
      apply hrCast
      simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hrealRect v hv
    obtain ⟨hI, hContour⟩ := chartPhaseLog_contour (K := c * kTip) ha0 hr0 hH hxu hrect hf
      hRectReal hgM (fun z hz => (hfb z (hrect hz)).2.2 hz.2.1) hLip
      (div_nonneg hC.le hc0.le) (fun z hz => ⟨(hfb z hz).1, (hfb z hz).2.1⟩)
    change IntervalIntegrable
      (fun v : ℝ => (chartSlope (c * kTip) f v).re * Real.log (g v - g u)) volume a r at hI
    change (-(∫ v in a..r, (chartSlope (c * kTip) f v).re * Real.log (g v - g u)) +
      π * (chartPhase (c * kTip) u (g u)).im =
      chartLogArc a r H (chartSlope (c * kTip) f) f (g u) +
        π * (chartPhase (c * kTip) a (g a)).im) at hContour
    rw [hgu] at hI hContour
    let bottom : ℝ → ℝ := fun v => (chartPhaseSlope (c * kTip) v (g v) (g' v)).re * Real.log (g v - t)
    have hbottomEq : ∀ v ∈ Icc a r,
        (chartSlope (c * kTip) f v).re * Real.log (g v - t) = bottom v := by
      intro v hv
      rw [chartSlope, hRectReal v hv, ← (hDeriv v hv).2]
    have hI' : IntervalIntegrable bottom volume a r := hI.congr_uIoo (by
      rw [uIoo, min_eq_left hab, max_eq_right hab]
      exact fun v hv => hbottomEq v (Ioo_subset_Icc_self hv))
    have hBtm : (∫ v in a..r, (chartSlope (c * kTip) f v).re * Real.log (g v - t)) =
        ∫ v in a..r, bottom v := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      exact hbottomEq
    rw [hBtm] at hContour
    have heq := tauChartCont_eq_arc_add_cutOf D.toOuterTipDatum P hc0 hδ0 hδ1 d hPos hY.1.le hcont hhat hcut
      (a := a) (g := g) (g' := g') ha0.le hga hgr hgC hgM htrace
      (fun v hv => (hDeriv v (Ioo_subset_Icc_self hv)).1)
      (fun v hv => (hg' v (Ioo_subset_Icc_self hv)).le) hI' hContour
    rw [heq]
    change F t - _ = _
    unfold F chartContourRepresentative
    rw [hRectReal a (left_mem_Icc.mpr hab)]
  · intro x hx
    exact chart_rep_comp_bound isOpen_Ioo isOpen_Ioo hFC hHat hSubC (hWV (hJ hx)) (htJ x hx)
      hT (hSubB x (hJ hx)).1 (hFB _ (htJ x hx)) (hSubB x (hJ hx)).2


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChartCont_regOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChartCont_regOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
