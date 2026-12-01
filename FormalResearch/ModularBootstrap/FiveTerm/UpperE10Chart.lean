module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Neg
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerKernelAux
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The unshifted complex Langer chart for FIVE-U E10

The existing CFU saddle frequency gives the inverse chart on both sides of
the tip. Its signed slit square and inverse Jacobian provide the coordinates
for the analytic factors of the tip amplitude.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.SignUncertainty.CtChart

/-- Complex saddle frequency in the unshifted Langer coordinate. -/
noncomputable def tipChartX (z : ℂ) : ℂ := virXPrime (-(Kt : ℂ) * z)

private lemma tipChartReal :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → ∃ x : ℝ, 0 < x ∧
      tipChartX (t : ℂ) = (x : ℂ) ∧ langerTau x = t := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp
    (virV_saddle_real.and (langerTau_virXPrime_pos.and virXPrime_real_eventually))
  refine ⟨ε / Kt, div_pos hε Kt_pos, fun t ht => ?_⟩
  let a := -(Kt * t)
  have ha : dist a 0 < ε := by
    rw [Real.dist_eq, sub_zero, show a = -(Kt * t) from rfl, abs_neg, abs_mul,
      abs_of_pos Kt_pos, mul_comm]
    exact (lt_div_iff₀ Kt_pos).mp ht
  obtain ⟨hτb, hτl, him⟩ := H ha
  have hX : tipChartX (t : ℂ) = virXPrime (a : ℂ) := by
    unfold tipChartX
    congr 1
    push_cast [a]
    exact neg_mul _ _
  have htau : -a / Kt = t := by
    dsimp only [a]
    rw [neg_neg, mul_comm, mul_div_cancel_right₀ _ Kt_pos.ne']
  let x := (virXPrime (a : ℂ)).re
  have hx : tipChartX (t : ℂ) = (x : ℂ) := by
    rw [hX]
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using him)
  rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
  · obtain ⟨hβ, -, hfreq, hτ⟩ := hτb ha0
    have hxξ : xiStar < x := by
      change xiStar < (virXPrime (a : ℂ)).re
      rw [← hfreq, virEdgeFC_ofReal, Complex.ofReal_re, ← edgeF_zero]
      exact edgeF_strictMonoOn le_rfl (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hβ)
    refine ⟨x, xiStar_pos.trans hxξ, hx, ?_⟩
    rw [langerTau_eq_tauPhase hxξ.le, hτ]
    exact htau
  · have ht0 : t = 0 := by simpa only [ha0, neg_zero, zero_div] using htau.symm
    rw [ht0]
    refine ⟨xiStar, xiStar_pos, ?_, langerTau_xiStar⟩
    simpa only [tipChartX, mul_zero, Complex.ofReal_zero] using virXPrime_zero
  · obtain ⟨hx0, -, hτ⟩ := hτl ha0
    exact ⟨x, hx0, hx, hτ.trans htau⟩

/-- The complex inverse chart, its real Jacobian, and the signed slit square. -/
theorem tipChart :
    ∃ r : ℝ, 0 < r ∧ r ≤ psiBase.rY ∧
      DifferentiableOn ℂ tipChartX (ball 0 r) ∧ tipChartX 0 = (xiStar : ℂ) ∧
      (∀ x : ℝ, 0 < x → |langerTau x| < r →
        tipChartX (langerTau x : ℂ) = (x : ℂ) ∧
        deriv tipChartX (langerTau x : ℂ) = (((deriv langerTau x)⁻¹ : ℝ) : ℂ)) ∧
      (∀ z ∈ ball 0 r, (Complex.cosh ((π : ℂ) * tipChartX z) - (√2 : ℝ)) /
        (Complex.cosh ((π : ℂ) * tipChartX z) + (√2 : ℝ)) = z * psiBase.Y0 z) := by
  obtain ⟨rR, hrR, hreal⟩ := tipChartReal
  obtain ⟨ε, hε, hslit⟩ := yy_eq_zC_ball
  have hX0 : tipChartX 0 = (xiStar : ℂ) := by
    simpa only [tipChartX, mul_zero] using virXPrime_zero
  have hXan : AnalyticAt ℂ tipChartX 0 := by
    have h := analyticAt_of_cd contDiffAt_virXPrime
    have hlin : AnalyticAt ℂ (fun z : ℂ => -(Kt : ℂ) * z) 0 :=
      analyticAt_const.mul analyticAt_id
    exact h.comp_of_eq hlin (mul_zero _)
  obtain ⟨rA, hrA, hA⟩ := hXan.exists_ball_analyticOnNhd
  let r := min (min rR rA) (min (ε / Kt) psiBase.rY)
  have hr : 0 < r := lt_min (lt_min hrR hrA) (lt_min (div_pos hε Kt_pos) psiBase.hrY_pos)
  have hrreal : r ≤ rR := (min_le_left _ _).trans (min_le_left _ _)
  have hran : r ≤ rA := (min_le_left _ _).trans (min_le_right _ _)
  have hrslit : r ≤ ε / Kt := (min_le_right _ _).trans (min_le_left _ _)
  have hrY : r ≤ psiBase.rY := (min_le_right _ _).trans (min_le_right _ _)
  have hdiff : DifferentiableOn ℂ tipChartX (ball 0 r) :=
    hA.differentiableOn.mono (ball_subset_ball hran)
  have htrace : ∀ x : ℝ, 0 < x → |langerTau x| < r → tipChartX (langerTau x : ℂ) = (x : ℂ) := by
    intro x hx ht
    obtain ⟨y, hy, hX, hτ⟩ := hreal (langerTau x) (ht.trans_le hrreal)
    have hyx := langerTau_strictMonoOn.injOn (mem_Ioi.mpr hy) (mem_Ioi.mpr hx) hτ
    rwa [hyx] at hX
  refine ⟨r, hr, hrY, hdiff, hX0, fun x hx ht => ⟨htrace x hx ht, ?_⟩, ?_⟩
  · have ht' : (langerTau x : ℂ) ∈ ball (0 : ℂ) r := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hτ := hasDerivAt_langerTau_pos hx
    have hXd := (hdiff.differentiableAt (isOpen_ball.mem_nhds ht')).hasDerivAt
    have hcomp := hXd.complexToReal_fderiv.comp_hasDerivAt x hτ.ofReal_comp
    have heq : (fun y : ℝ => tipChartX (langerTau y : ℂ)) =ᶠ[𝓝 x] fun y : ℝ => (y : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx, hτ.continuousAt.abs.eventually (gt_mem_nhds ht)] with y hy htY
      exact htrace y hy htY
    have hprod : deriv tipChartX (langerTau x : ℂ) * ((deriv langerTau x : ℝ) : ℂ) = 1 := by
      have hId : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
        simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
      simpa only [smul_apply, one_apply_eq_self, smul_eq_mul] using
        (hcomp.congr_of_eventuallyEq heq.symm).unique hId
    have hne : ((deriv langerTau x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (deriv_langerTau_pos hx).ne'
    rw [Complex.ofReal_inv, ← one_div, eq_div_iff hne]
    exact hprod
  · intro z hz
    have hKtabs : ‖-(Kt : ℂ)‖ = Kt := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Kt_pos]
    have hnorm : ‖-(Kt : ℂ) * z‖ < ε := by
      rw [norm_mul, hKtabs, mul_comm, ← lt_div_iff₀ Kt_pos]
      exact (mem_ball_zero_iff.mp hz).trans_le hrslit
    have heq : -(-(Kt : ℂ) * z) / (Kt : ℂ) = z := by
      have hne : (Kt : ℂ) ≠ 0 := by exact_mod_cast Kt_pos.ne'
      rw [neg_mul, neg_neg, mul_comm, mul_div_cancel_right₀ _ hne]
    have key := hslit (-(Kt : ℂ) * z) hnorm
    unfold yyC zC at key
    rw [heq] at key
    exact key

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipChart

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
