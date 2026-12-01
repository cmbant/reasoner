module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Chart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5
public import FormalResearch.ModularBootstrap.Upper.Ramped.RampedFarBand

/-!
# The two holomorphic kernel factors for FIVE-U E10

Writing the signed squared slit coordinate as `z * Y₀ z` removes the
diagonal from the kernel value. The derivative in the second kernel
variable is a divided difference of `1 - slitY / Y₀ z` plus a regular term.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- The normalized kernel in the complex tip chart. -/
noncomputable def tipKs (z : ℂ) : ℂ :=
  Complex.log (psiBase.Y0 z) - Complex.log (slitY : ℂ)

/-- The continuation of the second-variable kernel derivative in the tip chart. -/
noncomputable def tipKernelDerivative (z : ℂ) : ℂ :=
  dslope (fun w : ℂ => 1 - (slitY : ℂ) / psiBase.Y0 w) 0 z + (slitY : ℂ) * (z * psiBase.Y0 z)

private lemma tipRealCoshGap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.cosh (π * x) - Real.cosh (π * y) ≠ 0 := by
  refine sub_ne_zero.mpr fun h => hxy (mul_left_cancel₀ Real.pi_pos.ne' ?_)
  exact Real.cosh_strictMonoOn.injOn (mul_nonneg Real.pi_pos.le hx.le)
    (mul_nonneg Real.pi_pos.le hy.le) h

private lemma tipKernelOffDiagonal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    langerK x y = Real.log (Real.cosh (π * x) - Real.cosh (π * y)) -
      Real.log (Real.cosh (π * x) + Real.cosh (π * y)) - Real.log (langerTau x - langerTau y) := by
  have hτ := sub_ne_zero.mpr (fun h => hxy
    (langerTau_strictMonoOn.injOn (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) h))
  have hsum : 0 < Real.cosh (π * x) + Real.cosh (π * y) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have ht : 0 < Real.tanh (π * (x + y) / 2) := tanh_pos_of_pos (by positivity)
  unfold langerK
  rw [← Real.log_mul (langerQ2_pos hx hy).ne' ht.ne', langerQ2_of_ne hx hy hxy.symm]
  rw [div_mul_eq_mul_div, tanhProd_eq, Real.log_div (div_ne_zero (tipRealCoshGap hx hy hxy) hsum.ne') hτ,
    Real.log_div (tipRealCoshGap hx hy hxy) hsum.ne']

private lemma tipKernelSymmetry {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    langerK x y = langerK y x := by
  by_cases he : x = y
  · rw [he]
  rw [tipKernelOffDiagonal hx hy he, tipKernelOffDiagonal hy hx (Ne.symm he), add_comm (Real.cosh (π * y)),
    ← neg_sub (Real.cosh (π * x)) (Real.cosh (π * y)), Real.log_neg_eq_log,
    ← neg_sub (langerTau x) (langerTau y), Real.log_neg_eq_log]

lemma tipSlitSquareReal {x : ℝ}
    (hX : tipChartX (langerTau x : ℂ) = (x : ℂ))
    (hQ : (Complex.cosh ((π : ℂ) * tipChartX (langerTau x : ℂ)) - (√2 : ℝ)) /
      (Complex.cosh ((π : ℂ) * tipChartX (langerTau x : ℂ)) + (√2 : ℝ)) =
        (langerTau x : ℂ) * psiBase.Y0 (langerTau x : ℂ))
    (ht : |langerTau x| < psiBase.rY) :
    (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = langerTau x * Yr (langerTau x) := by
  rw [hX, ofReal_cosh_pi, Y0_real ht] at hQ
  exact_mod_cast hQ

private lemma tipKernelValueReal {x : ℝ} (hx : 0 < x) (ht : |langerTau x| < psiBase.rY)
    (hQ : (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) = langerTau x * Yr (langerTau x)) :
    tipKs (langerTau x : ℂ) = (Ks x : ℂ) := by
  have hY : 0 < slitY := by unfold slitY; positivity
  have hYr := Yr_pos ht
  unfold tipKs Ks
  rw [Y0_real ht, ← Complex.ofReal_log hYr.le, ← Complex.ofReal_log hY.le, ← Complex.ofReal_sub]
  congr 1
  change Real.log (Yr (langerTau x)) - Real.log slitY = langerK x xiStar - Real.log slitY
  suffices h : langerK x xiStar = Real.log (Yr (langerTau x)) by rw [h]
  by_cases he : x = xiStar
  · subst x
    have hth : Real.tanh (π * (xiStar + xiStar) / 2) = 1 / √2 := by
      rw [show π * (xiStar + xiStar) / 2 = π * xiStar by ring, Real.tanh_eq_sinh_div_cosh,
        sinh_pi_mul_xiStar, cosh_pi_xiStar]
    rw [langerK, langerQ2_diag, deriv_langerTau_xiStar, mul_one, hth,
      ← Real.log_mul (by positivity) (by positivity), langerTau_xiStar]
    congr 1
    simp only [Yr, Complex.ofReal_zero, psiBase.hY0_0, Complex.ofReal_re]
    unfold slitY
    ring
  · have hτ := sub_ne_zero.mpr (fun h => he
      (langerTau_strictMonoOn.injOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos) h))
    rw [langerTau_xiStar, sub_zero] at hτ
    have hgap := tipRealCoshGap hx xiStar_pos he
    have hsum : 0 < Real.cosh (π * x) + √2 := add_pos (Real.cosh_pos _) (by positivity)
    rw [tipKernelOffDiagonal hx xiStar_pos he, cosh_pi_xiStar, langerTau_xiStar, sub_zero,
      ← Real.log_div (cosh_pi_xiStar ▸ hgap) hsum.ne', hQ,
      Real.log_mul hτ hYr.ne']
    ring

private lemma tipKernelReal {x : ℝ} (hx : 0 < x) (hxs : x ≠ xiStar) :
    deriv (fun y => langerK x y) xiStar =
      (langerTau x)⁻¹ - slitY *
        (((Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2))⁻¹ -
          (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2)) := by
  have hτ : langerTau x - langerTau xiStar ≠ 0 := sub_ne_zero.mpr (fun h => hxs
    (langerTau_strictMonoOn.injOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos) h))
  have hgap := tipRealCoshGap hx xiStar_pos hxs
  have hsum : 0 < Real.cosh (π * x) + Real.cosh (π * xiStar) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hcosh : HasDerivAt (fun y : ℝ => Real.cosh (π * y)) π xiStar := by
    simpa only [sinh_pi_mul_xiStar, one_mul, mul_one, Function.comp_def] using
      ((Real.hasDerivAt_cosh (π * xiStar)).comp xiStar ((hasDerivAt_id xiStar).const_mul π))
  have hD := (((hcosh.const_sub _).log hgap).sub
    ((hcosh.const_add _).log hsum.ne')).sub ((hasDerivAt_langerTau_xiStar.const_sub _).log hτ)
  have heq : (fun y => Real.log (Real.cosh (π * x) - Real.cosh (π * y)) -
      Real.log (Real.cosh (π * x) + Real.cosh (π * y)) - Real.log (langerTau x - langerTau y))
      =ᶠ[𝓝 xiStar] fun y => langerK x y := by
    have hn : {x}ᶜ ∈ 𝓝 xiStar := isClosed_singleton.isOpen_compl.mem_nhds hxs.symm
    filter_upwards [Ioi_mem_nhds xiStar_pos, hn] with y hy hne
    exact (tipKernelOffDiagonal hx hy (Ne.symm hne)).symm
  rw [(hD.congr_of_eventuallyEq heq.symm).deriv, langerTau_xiStar, sub_zero, cosh_pi_xiStar]
  rw [langerTau_xiStar, sub_zero] at hτ
  rw [cosh_pi_xiStar] at hgap hsum
  unfold slitY
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  field_simp [hτ, hgap, hsum.ne', hs]
  ring

/-- Both removable kernel factors, including the value of the tip exponent at zero. -/
theorem tipKernel :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ tipKs (ball 0 r) ∧
      DifferentiableOn ℂ tipKernelDerivative (ball 0 r) ∧ tipKs 0 = 0 ∧
      deriv tipKs 0 = (slitB : ℂ) ∧ tipKernelDerivative 0 = (slitB : ℂ) ∧
      ∀ x : ℝ, 0 < x → |langerTau x| < r →
        tipKs (langerTau x : ℂ) = (Ks x : ℂ) ∧
        tipKernelDerivative (langerTau x : ℂ) = ((deriv (fun y => langerK x y) xiStar : ℝ) : ℂ) := by
  obtain ⟨r, hr, hrY, -, -, hX, hQ⟩ := tipChart
  have hY : 0 < slitY := by unfold slitY; positivity
  have hYne : (slitY : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hYa : ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ psiBase.Y0 z := fun z hz =>
    psiBase.hY0_diff.analyticAt (isOpen_ball.mem_nhds (ball_subset_ball hrY hz))
  have hYsp : ∀ z ∈ ball (0 : ℂ) r, psiBase.Y0 z ∈ Complex.slitPlane := fun z hz =>
    (psiBase.hY0_pos z (ball_subset_ball hrY hz)).2
  have hKdiff : DifferentiableOn ℂ tipKs (ball 0 r) := by
    intro z hz
    have hd := (((Complex.hasDerivAt_log (hYsp z hz)).comp z
      (hYa z hz).differentiableAt.hasDerivAt).sub_const (Complex.log (slitY : ℂ)))
    exact hd.differentiableAt.differentiableWithinAt
  have hFdiff : AnalyticOnNhd ℂ (fun z : ℂ => 1 - (slitY : ℂ) / psiBase.Y0 z) (ball 0 r) :=
    fun z hz => analyticAt_const.sub (analyticAt_const.div (hYa z hz) (slitPlane_ne_zero (hYsp z hz)))
  have hDdiff : DifferentiableOn ℂ tipKernelDerivative (ball 0 r) :=
    ((hFdiff.dslope 0).add (analyticOnNhd_const.mul (analyticOnNhd_id.mul hYa))).differentiableOn
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hKd : HasDerivAt tipKs (slitB : ℂ) 0 := by
    have h := ((Complex.hasDerivAt_log (hYsp 0 h0)).comp 0 (hYa 0 h0).differentiableAt.hasDerivAt).sub_const
      (Complex.log (slitY : ℂ))
    rw [psiBase.hY0_0, psiBase.hd_Y0, Complex.ofReal_mul, inv_mul_cancel_left₀ hYne] at h
    exact h
  have hD0 : tipKernelDerivative 0 = (slitB : ℂ) := by
    have h : HasDerivAt (fun w : ℂ => 1 - (slitY : ℂ) / psiBase.Y0 w) _ 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((hasDerivAt_const (0 : ℂ) (slitY : ℂ)).div
        (hYa 0 h0).differentiableAt.hasDerivAt (slitPlane_ne_zero (hYsp 0 h0)))
    rw [tipKernelDerivative, dslope_same, zero_mul, mul_zero, add_zero, h.deriv,
      psiBase.hY0_0, psiBase.hd_Y0, Complex.ofReal_mul]
    field_simp [hYne]
    ring
  have hKtrace : ∀ x : ℝ, 0 < x → |langerTau x| < r → tipKs (langerTau x : ℂ) = (Ks x : ℂ) := by
    intro x hx ht
    have hz : (langerTau x : ℂ) ∈ ball (0 : ℂ) r := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact tipKernelValueReal hx (ht.trans_le hrY)
      (tipSlitSquareReal (hX x hx ht).1 (hQ _ hz) (ht.trans_le hrY))
  refine ⟨r, hr, hKdiff, hDdiff, by simp only [tipKs, psiBase.hY0_0, sub_self],
    hKd.deriv, hD0, fun x hx ht => ⟨hKtrace x hx ht, ?_⟩⟩
  by_cases he : x = xiStar
  · subst x
    rw [langerTau_xiStar, Complex.ofReal_zero, hD0]
    have hc := hasDerivAt_langerTau_xiStar
    have hKr : HasDerivAt (fun t : ℝ => (tipKs (t : ℂ)).re) slitB (langerTau xiStar) := by
      simpa only [langerTau_xiStar, Complex.ofReal_re] using hKd.real_of_complex
    have hcomp := hKr.comp xiStar hc
    have hreal : HasDerivAt (fun y : ℝ => (tipKs (langerTau y : ℂ)).re) slitB xiStar := by
      simpa only [Complex.ofReal_re, mul_one, Function.comp_def] using hcomp
    have hev : (fun y : ℝ => (tipKs (langerTau y : ℂ)).re + Real.log slitY)
        =ᶠ[𝓝 xiStar] fun y => langerK xiStar y := by
      have hr0 : |langerTau xiStar| < r := by simpa only [langerTau_xiStar, abs_zero] using hr
      filter_upwards [Ioi_mem_nhds xiStar_pos, hc.continuousAt.abs.eventually (gt_mem_nhds hr0)] with y hy hyt
      rw [hKtrace y hy hyt, Complex.ofReal_re, Ks]
      change langerK y xiStar - Real.log slitY + Real.log slitY = langerK xiStar y
      rw [sub_add_cancel, tipKernelSymmetry hy xiStar_pos]
    have hd := ((hreal.add_const (Real.log slitY)).congr_of_eventuallyEq hev.symm).deriv
    exact_mod_cast hd.symm
  · have ht0 : langerTau x ≠ 0 := by
      intro h
      exact he (langerTau_strictMonoOn.injOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos)
        (h.trans langerTau_xiStar.symm))
    have hYx := Y0_real (ht.trans_le hrY)
    have hz : (langerTau x : ℂ) ∈ ball (0 : ℂ) r := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hQreal := tipSlitSquareReal (hX x hx ht).1 (hQ _ hz) (ht.trans_le hrY)
    have hn : (langerTau x : ℂ) ≠ 0 := by exact_mod_cast ht0
    rw [tipKernelDerivative, dslope_of_ne _ hn, slope_def_field, sub_zero,
      psiBase.hY0_0, div_self hYne, sub_self, sub_zero, hYx, tipKernelReal hx he, hQreal]
    push_cast
    have hYn : (Yr (langerTau x) : ℂ) ≠ 0 := by exact_mod_cast (Yr_pos (ht.trans_le hrY)).ne'
    field_simp [hn, hYn]
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipKernel

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
