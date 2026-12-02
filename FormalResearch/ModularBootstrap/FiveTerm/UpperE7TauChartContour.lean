module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartPhase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartRectangle
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartBoundary
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartBottomMajorant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartArc

/-!
# Rectangular logarithmic contour for the Langer phase defect

This is the finite contour form of the comparison in `ctu:tip-kernel` (1).
The real integral and the lobe phase combine into the integral over the
three separated sides and the lobe phase at the left corner.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open _root_.Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- The phase slope considered as a function of the old complex coordinate. -/
noncomputable def chartSlope (K : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  chartPhaseSlope K z (f z) (deriv f z)

private theorem norm_f_le {f : ℂ → ℂ} {R E : ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) (h : ‖f z - z‖ ≤ E) : ‖f z‖ ≤ R + E := by
  have hsum := norm_add_le (f z - z) z
  rw [sub_add_cancel] at hsum
  linarith only [hsum, h, mem_ball_zero_iff.mp hz]

/-- The principal-branch phase comparison in `ctu:tip-kernel` (1).
The shifted chart is holomorphic in a neighbourhood of the closed rectangle
and has a strictly increasing real trace. The bounds allow the evaluation
point to be either tip, including coincident tips. -/
theorem chartPhaseLog_contour {R E K a b H u : ℝ} {f : ℂ → ℂ}
    (ha : a < 0) (hb : 0 < b) (hH : 0 < H) (hu : u ∈ Ioo a b)
    (hrect : Icc a b ×ℂ Icc 0 H ⊆ ball 0 R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hreal : ∀ x ∈ Icc a b, f (x : ℂ) = ((f (x : ℂ)).re : ℂ))
    (hmon : StrictMonoOn (fun x : ℝ => (f (x : ℂ)).re) (Icc a b))
    (hhalf : ∀ z ∈ Icc a b ×ℂ Icc 0 H, z.im / 2 ≤ (f z).im)
    (hLip : ∀ z ∈ ball 0 R, ∀ w ∈ ball 0 R, ‖z - w‖ / 2 ≤ ‖f z - f w‖)
    (hE : 0 ≤ E)
    (hbd : ∀ z ∈ ball 0 R, ‖f z - z‖ ≤ E ∧ ‖deriv f z - 1‖ ≤ E) :
    let g := fun x : ℝ => (f (x : ℂ)).re
    let t := g u
    let P := fun x : ℝ => chartPhase K x (g x)
    let L := fun x : ℝ => (chartSlope K f x).re * Real.log (g x - t)
    IntervalIntegrable L volume a b ∧
      -(∫ x in a..b, L x) + π * (P u).im =
        chartLogArc a b H (chartSlope K f) f t + π * (P a).im := by
  let g := fun x : ℝ => (f (x : ℂ)).re
  let t := g u
  let P := fun x : ℝ => chartPhase K x (g x)
  let S := chartSlope K f
  let B := fun z : ℂ => S z * Complex.log (f z - (t : ℂ))
  let rect := Icc a b ×ℂ Icc 0 H
  let T₀ : Set ℝ := {0, u}
  let V := rect \ (Complex.ofReal '' T₀)
  let M := √(R + E)
  let C := 3 * |K| * ((1 + E) * (2 * M) + E / 2)
  have hab := ha.le.trans hb.le
  have hT₀ : T₀.Finite := (finite_singleton u).insert 0
  have htoRect {x ε : ℝ} (hx : x ∈ Icc a b) (hε : ε ∈ Icc 0 H) :
      (x : ℂ) + ε * I ∈ rect := by
    simpa [rect, mem_reProdIm] using And.intro hx hε
  have hrealRect {x : ℝ} (hx : x ∈ Icc a b) : (x : ℂ) ∈ rect := by
    simpa only [ofReal_zero, zero_mul, add_zero] using htoRect hx (left_mem_Icc.mpr hH.le)
  have huR := hrect (hrealRect (Ioo_subset_Icc_self hu))
  have hR : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp huR)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htu : f (u : ℂ) = (t : ℂ) := hreal _ (Ioo_subset_Icc_self hu)
  have hDF := hf.deriv isOpen_ball
  have hF : ContinuousOn f rect := hf.continuousOn.mono hrect
  have hS : ContinuousOn S V := by
    refine continuousOn_chartPhaseSlope (hF.mono sdiff_subset)
      (hDF.continuousOn.mono (sdiff_subset.trans hrect)) ?_ ?_ ?_
    · exact fun _ hz => hz.1.2.1
    · exact fun z hz => (div_nonneg hz.1.2.1 (by norm_num)).trans (hhalf z hz.1)
    · intro z hz hz0
      exact hz.2 ⟨0, by simp [T₀], by simpa using hz0.symm⟩
  have hB : ContinuousOn B V := by
    refine hS.mul (log_continuousOn_upper.comp ((hF.mono sdiff_subset).sub continuousOn_const) ?_)
    intro z hz
    refine ⟨?_, ?_⟩
    · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (div_nonneg hz.1.2.1 (by norm_num)).trans (hhalf z hz.1)
    · intro he
      rw [sub_eq_zero, ← htu] at he
      have hn := hLip z (hrect hz.1) (u : ℂ) huR
      rw [he, sub_self, norm_zero, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul,
        norm_le_zero_iff, sub_eq_zero] at hn
      exact hz.2 ⟨u, by simp [T₀], hn.symm⟩
  have hD : DifferentiableOn ℂ B (Ioo a b ×ℂ Ioo 0 H) := by
    intro z hz
    have hzR := hrect ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hzsl : z ∈ slitPlane := Or.inr hz.2.1.ne'
    have himf : 0 < (f z).im := (half_pos hz.2.1).trans_le
      (hhalf z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
    have hfsl : f z ∈ slitPlane := Or.inr himf.ne'
    have hlogsl : f z - (t : ℂ) ∈ slitPlane := Or.inr (by simpa only [sub_im, ofReal_im, sub_zero] using himf.ne')
    have hfd := hf.differentiableAt (isOpen_ball.mem_nhds hzR)
    have hfdd := hDF.differentiableAt (isOpen_ball.mem_nhds hzR)
    have hp := Complex.differentiableAt_sqrt hzsl
    have hq := (Complex.differentiableAt_sqrt hfsl).comp z hfd
    have hden : (2 : ℂ) * z.sqrt ≠ 0 := mul_ne_zero (by norm_num)
      (fun h => (slitPlane_ne_zero hzsl) (by
        have hh := congrArg (fun v : ℂ => v ^ 2) h
        simpa only [sqrt_sq_upper, zero_pow (by decide : 2 ≠ 0)] using hh))
    have hs : DifferentiableAt ℂ S z :=
      (((hfdd.mul (hp.sub hq)).add ((hfd.sub differentiableAt_id).div (hp.const_mul 2) hden)).const_mul _)
    have hl := (Complex.hasDerivAt_log hlogsl).differentiableAt.comp z (hfd.sub_const (t : ℂ))
    exact (hs.mul hl).differentiableWithinAt
  have hSbound {x ε : ℝ} (hx : x ∈ Icc a b) (hx0 : x ≠ 0) (hε : ε ∈ Icc 0 H) :
      ‖S ((x : ℂ) + ε * I)‖ ≤ C * (1 + |x| ^ (-(1 / 2) : ℝ)) := by
    let z : ℂ := (x : ℂ) + ε * I
    have hz := hrect (htoRect hx hε)
    have hd : ‖deriv f z‖ ≤ 1 + E := by
      have h := norm_add_le (deriv f z - 1) 1
      rw [sub_add_cancel, norm_one] at h
      linarith only [h, (hbd z hz).2]
    exact chartPhaseSlope_bottom_bound hx0 (Real.sqrt_le_sqrt (by
      linarith only [mem_ball_zero_iff.mp hz, hE])) (Real.sqrt_le_sqrt (norm_f_le hz (hbd z hz).1))
      hd (hbd z hz).1
  have hBbound {x ε : ℝ} (hx : x ∈ Icc a b) (hxT : x ∉ T₀) (hε : ε ∈ Icc 0 H) :
      ‖B ((x : ℂ) + ε * I)‖ ≤ chartBottomMajorant C (2 * (R + E)) u x := by
    let z : ℂ := (x : ℂ) + ε * I
    have hz := hrect (htoRect hx hε)
    have hx0 : x ≠ 0 := fun he => hxT (by simp [T₀, he])
    have hxu : x ≠ u := fun he => hxT (by simp [T₀, he])
    have hl : |x - u| ≤ ‖z - (u : ℂ)‖ := by
      simpa [z] using abs_re_le_norm (z - (u : ℂ))
    have hh : ‖f z - (t : ℂ)‖ ≤ 2 * (R + E) := by
      rw [← htu]
      exact (norm_sub_le _ _).trans (by
        linarith only [norm_f_le hz (hbd z hz).1, norm_f_le huR (hbd (u : ℂ) huR).1])
    exact norm_mul_log_le_chartBottomMajorant hC hxu
      ((div_le_div_of_nonneg_right hl (by norm_num)).trans (htu ▸ hLip z hz (u : ℂ) huR))
      hh
      (hSbound hx hx0 hε)
  have hGint := intervalIntegrable_chartBottomMajorant C (2 * (R + E)) u a b
  have hrectEq := integral_boundary_rect_eq_zero_of_bottom_majorant hab hH B T₀ hT₀
    (by simp [T₀, ha.ne, hu.1.ne]) (by simp [T₀, hb.ne', hu.2.ne']) hB hD
    _ hGint (fun x hx hxT ε hε => hBbound hx hxT (Ioo_subset_Icc_self hε))
  have hbottomMap : MapsTo (fun x : ℝ => (x : ℂ)) (Icc a b \ T₀) V := by
    intro x hx
    refine ⟨hrealRect hx.1, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hx.2 ((ofReal_inj.mp he) ▸ hy)
  have hBi : IntervalIntegrable (fun x : ℝ => B (x : ℂ)) volume a b :=
    intervalIntegrable_of_continuousOn_off_finite hT₀ hab
      (hB.comp continuous_ofReal.continuousOn hbottomMap) hGint (fun x hx => by
        simpa only [ofReal_zero, zero_mul, add_zero] using hBbound hx.1 hx.2 (left_mem_Icc.mpr hH.le))
  have hWint : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume a b := by
    simpa only [sub_zero] using
      (intervalIntegrable_abs_sub_rpow (p := -(1 / 2)) (by norm_num) 0 a b)
  have hSi : IntervalIntegrable (fun x : ℝ => S (x : ℂ)) volume a b :=
    intervalIntegrable_of_continuousOn_off_finite hT₀ hab
      (hS.comp continuous_ofReal.continuousOn hbottomMap)
      ((intervalIntegrable_const (c := (1 : ℝ))).add hWint |>.const_mul C)
      (fun x hx => by
        have hx0 : x ≠ 0 := fun he => hx.2 (by simp [T₀, he])
        simpa only [ofReal_zero, zero_mul, add_zero] using hSbound hx.1 hx0 (left_mem_Icc.mpr hH.le))
  have hg : ContinuousOn g (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (hF.comp continuous_ofReal.continuousOn (fun x hx => hrealRect hx))
  have hP : ContinuousOn P (Icc a b) := by
    have hp : ContinuousOn (fun x : ℝ => Complex.sqrt (x : ℂ)) (Icc a b) :=
      continuousOn_upper_sqrt.comp continuous_ofReal.continuousOn (fun x _ => by simp)
    have hq : ContinuousOn (fun x : ℝ => Complex.sqrt (g x : ℂ)) (Icc a b) :=
      continuousOn_upper_sqrt.comp (continuous_ofReal.comp_continuousOn hg) (fun x _ => by simp)
    exact continuousOn_const.mul (((hp.pow 3).const_mul 2).add
      (((continuous_ofReal.comp_continuousOn hg).sub continuous_ofReal.continuousOn).mul hp |>.const_mul 3)
        |>.sub ((hq.pow 3).const_mul 2))
  let T₁ := ({0} : Set ℝ) ∪ {x ∈ Icc a b | g x = 0}
  have hT₁ : T₁.Finite := by
    refine (finite_singleton 0).union ?_
    apply Finite.of_injOn (f := g) (t := {0})
    · exact fun x hx => hx.2
    · exact hmon.injOn.mono (fun x hx => hx.1)
    · exact finite_singleton _
  have hPder : ∀ x ∈ Ioo a u, x ∉ T₁ → HasDerivAt P (S (x : ℂ)) x := by
    intro x hx hxT
    have hxb : x ∈ Ioo a b := ⟨hx.1, hx.2.trans hu.2⟩
    have hxi := Ioo_subset_Icc_self hxb
    have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds (hrect (hrealRect hxi)))).hasDerivAt
    have hgD : HasDerivAt g (deriv f (x : ℂ)).re x := hfd.real_of_complex
    have hdf : (↑(deriv f (x : ℂ)).re : ℂ) = deriv f (x : ℂ) := by
      have he : (fun y : ℝ => f (y : ℂ)) =ᶠ[𝓝 x] fun y : ℝ => (g y : ℂ) := by
        filter_upwards [Icc_mem_nhds hxb.1 hxb.2] with y hy using hreal y hy
      exact (hgD.ofReal_comp.congr_of_eventuallyEq he).unique hfd.comp_ofReal
    have hx0 : x ≠ 0 := fun he => hxT (Or.inl he)
    have hfx0 : g x ≠ 0 := fun he => hxT (Or.inr ⟨hxi, he⟩)
    have hh := hasDerivAt_chartPhase_real (K := K) hx0 hfx0 hgD
    rw [hdf, ← hreal x hxi] at hh
    exact hh
  have hBi' : IntervalIntegrable (fun x : ℝ => S (x : ℂ) * Complex.log ((g x - t : ℝ) : ℂ)) volume a b := by
    refine hBi.congr_uIoo ?_
    intro x hx
    rw [uIoo, min_eq_left hab, max_eq_right hab] at hx
    simp only [B, Complex.ofReal_sub]
    rw [show f (x : ℂ) = (g x : ℂ) from hreal x (Ioo_subset_Icc_self hx)]
  obtain ⟨hL, hbottom⟩ := re_integral_chartLog_bottom hT₁ hu.1.le hu.2.le
    (hP.mono (Icc_subset_Icc_right hu.2.le)) hPder
    (hSi.mono_set (by rw [uIcc_of_le hu.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hu.2.le)) hBi'
    (fun x hx => hmon ⟨hx.1.le, hx.2.le.trans hu.2.le⟩ (Ioo_subset_Icc_self hu) hx.2)
    (fun x hx => (hmon (Ioo_subset_Icc_self hu) ⟨hu.1.le.trans hx.1.le, hx.2⟩ hx.1).le)
  have hI : (∫ x : ℝ in a..b, B x) = ∫ x : ℝ in a..b, S x * Complex.log ((g x - t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hab] at hx
    simp only [B, Complex.ofReal_sub]
    rw [show f (x : ℂ) = (g x : ℂ) from hreal x hx]
  have he := congrArg Complex.re hrectEq
  rw [hI, Complex.sub_re, Complex.add_re, Complex.sub_re, hbottom, Complex.zero_re] at he
  refine ⟨hL, ?_⟩
  unfold chartLogArc
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re]
  linarith only [he]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chartPhaseLog_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartPhaseLog_contour

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
