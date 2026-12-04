module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperXsplitNear
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Bdry

/-!
# FIVE-U package E1, regularity and size of `δφ_δ` (inputs of Lemma C11 (1), `cts:upper-design`)

`δφ_δ = dphi δ` is continuous on `[ξ_*, ∞)`, vanishes at `ξ_*`, is twice differentiable on `(ξ_*, ∞)`, and
`|δφ_δ(x)| ≤ C (x - ξ_*)^{1/2}` for all `x > ξ_*`, uniformly in `δ ∈ (0, 1/4)` (the TeX's "`δφ_δ = O(√r)`" near the
tip combined with the global bound of `UpperXsplitNear.dphi_abs_le`).  These are the two facts about the phase that
the `M_c`/`σ̂` bookkeeping of `E1` uses besides `OuterS4a`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip

lemma dphiOf_xiStar (D : OuterStripDatum) (δ : ℝ) : D.dphi δ xiStar = 0 := by
  unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX
  rw [tauOfX_xiStar, D.thetaOutT_zero, yOfX_xiStar, mul_zero, Real.arctan_zero, sub_self, mul_zero, neg_zero, add_zero]

lemma continuousOn_dphiOf (D : OuterStripDatum) (δ : ℝ) : ContinuousOn (D.dphi δ) (Ici xiStar) := by
  unfold OuterStripDatum.dphi OuterStripDatum.thetaOutX yOfX tauOfX
  have hc_theta : Continuous D.thetaOutT := D.continuous_thetaOutT
  have hc_arcosh : ContinuousOn (fun x : ℝ => (2 / π) * Real.arcosh (Real.cosh (π * x) / √2)) (Ici xiStar) := by
    refine ContinuousOn.mul continuousOn_const ?_
    have h_eq : EqOn (fun x : ℝ => Real.arcosh (Real.cosh (π * x) / √2))
        (fun x : ℝ => Real.log (Real.cosh (π * x) / √2 + √((Real.cosh (π * x) / √2) ^ 2 - 1))) (Ici xiStar) := by
      intro x _
      rfl
    refine ContinuousOn.congr ?_ h_eq
    refine ContinuousOn.log (by fun_prop) (fun x hx => ?_)
    have hge : 1 ≤ Real.cosh (π * x) / √2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul, ← cosh_pi_xiStar, Real.cosh_le_cosh]
      have hpi := Real.pi_pos
      rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (lt_of_lt_of_le xiStar_pos hx))]
      exact mul_le_mul_of_nonneg_left hx hpi.le
    have hsq : 0 ≤ √((Real.cosh (π * x) / √2) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hc_y : Continuous (fun x : ℝ => √((Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2))) := by
    refine Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_))
    have := Real.cosh_pos (π * x); have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); positivity
  exact (hc_theta.comp_continuousOn hc_arcosh).neg.add
    (continuousOn_const.mul ((Real.continuous_arctan.comp (continuous_const.mul hc_y)).sub
      (Real.continuous_arctan.comp hc_y)).continuousOn)

lemma continuousOn_dphi (δ : ℝ) : ContinuousOn (dphi δ) (Ici xiStar) :=
  continuousOn_dphiOf virasoroOuterStripDatum δ

lemma hasDerivAt_dphiOf (D : OuterStripDatum) {δ y : ℝ} (hy : xiStar < y) :
    HasDerivAt (D.dphi δ) (deriv (D.dphi δ) y) y := by
  obtain ⟨_, -, Θ1, _, hd1, -, -⟩ := D.thetaOutT_data
  have h1 : HasDerivAt (fun τ => -D.thetaOutT τ + gfun (1 - δ) τ) (-Θ1 (tauOfX y) + g1 (1 - δ) (tauOfX y)) (tauOfX y) :=
    (hd1 (tauOfX y)).neg.add (hasDerivAt_gfun _ (tauOfX y))
  have hth : HasDerivAt (fun w => -D.thetaOutT (tauOfX w) + gfun (1 - δ) (tauOfX w))
      ((-Θ1 (tauOfX y) + g1 (1 - δ) (tauOfX y)) * tx y) y :=
    h1.scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
  have hF : D.dphi δ =ᶠ[𝓝 y] fun w => -D.thetaOutT (tauOfX w) + gfun (1 - δ) (tauOfX w) :=
    hev.mono fun w hw => dphiOf_eq D hw
  exact (hth.congr_of_eventuallyEq hF).differentiableAt.hasDerivAt

lemma hasDerivAt_dphi {δ y : ℝ} (hy : xiStar < y) :
    HasDerivAt (dphi δ) (deriv (dphi δ) y) y :=
  hasDerivAt_dphiOf virasoroOuterStripDatum hy

lemma differentiableAt_deriv_dphiOf (D : OuterStripDatum) {δ y : ℝ} (hy : xiStar < y) :
    DifferentiableAt ℝ (deriv (D.dphi δ)) y := by
  obtain ⟨_, -, Θ1, Θ2, hd1, hd2, -, -, -, -⟩ := D.thetaOutT_data
  have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
  have hFd : ∀ w, xiStar < w →
      deriv (D.dphi δ) w = (-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) * tx w := by
    intro w hw
    have h1 : HasDerivAt (fun τ => -D.thetaOutT τ + gfun (1 - δ) τ)
        (-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) (tauOfX w) :=
      (hd1 (tauOfX w)).neg.add (hasDerivAt_gfun _ (tauOfX w))
    have hth : HasDerivAt (fun v => -D.thetaOutT (tauOfX v) + gfun (1 - δ) (tauOfX v))
        ((-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) * tx w) w :=
      h1.scomp w (hasDerivAt_tauOfX hw) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hF : D.dphi δ =ᶠ[𝓝 w] fun v => -D.thetaOutT (tauOfX v) + gfun (1 - δ) (tauOfX v) :=
      (show ∀ᶠ v in 𝓝 w, xiStar < v from Ioi_mem_nhds hw).mono fun v hv => dphiOf_eq D hv
    exact (hF.deriv_eq).trans hth.deriv
  have heq : deriv (D.dphi δ) =ᶠ[𝓝 y] fun w => (-Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w)) * tx w :=
    hev.mono fun w hw => hFd w hw
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have h3 : HasDerivAt (fun w => -Θ1 (tauOfX w) + g1 (1 - δ) (tauOfX w))
      ((-Θ2 (tauOfX y) + g2 (1 - δ) (tauOfX y)) * tx y) y := by
    have h2 : HasDerivAt (fun τ => -Θ1 τ + g1 (1 - δ) τ) (-Θ2 (tauOfX y) + g2 (1 - δ) (tauOfX y)) (tauOfX y) :=
      (hd2 (tauOfX y)).neg.add (hasDerivAt_g1 _ (tauOfX y))
    exact h2.scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  exact (h3.mul (hasDerivAt_tx hy)).differentiableAt

lemma differentiableAt_deriv_dphi {δ y : ℝ} (hy : xiStar < y) :
    DifferentiableAt ℝ (deriv (dphi δ)) y :=
  differentiableAt_deriv_dphiOf virasoroOuterStripDatum hy

/-- `y(x)² ≤ D(x)²/8`. -/
lemma yOfX_sq_le {x : ℝ} (hx : xiStar < x) : yOfX x ^ 2 ≤ Dx x ^ 2 / 8 := by
  have hc : √2 ≤ Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar, Real.cosh_le_cosh]
    have hpi := Real.pi_pos
    rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (xiStar_pos.trans hx))]
    exact mul_le_mul_of_nonneg_left hx.le hpi.le
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hDsq := Dx_sq hx
  have hcs := Real.cosh_sq (π * x)
  have hnum : Real.cosh (π * x) - √2 ≥ 0 := by linarith
  unfold yOfX
  rw [Real.sq_sqrt (div_nonneg hnum (by linarith))]
  have hden : 0 < Real.cosh (π * x) + √2 := by linarith
  rw [div_le_iff₀ hden]
  have hprod : (Real.cosh (π * x) - √2) * (Real.cosh (π * x) + √2) = Dx x ^ 2 := by
    rw [hDsq]; nlinarith [hcs, hs22]
  nlinarith [hprod, mul_nonneg hnum hnum, hc, hs2, Dx_sq hx]

/-- `y(x) ≤ K √r` on `r ≤ 1`. -/
lemma yOfX_le_sqrt : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, xiStar < x → x - xiStar ≤ 1 → yOfX x ≤ K * √(x - xiStar) := by
  have hpi := Real.pi_pos
  have h1 := one_lt_S1c
  have hC1 : 0 < C1c := Real.cosh_pos _
  refine ⟨√(C1c * π * (S1c + 1)), by positivity, fun x hx hr => ?_⟩
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hsq := yOfX_sq_le hx
  have hDsq := Dx_sq hx
  have hs := sinh_sub_one_le hx hr
  have hsin : Real.sinh (π * x) ≤ S1c := sinh_le_S1 hr
  have hy0 : 0 ≤ yOfX x := Real.sqrt_nonneg _
  have hD2 : Dx x ^ 2 ≤ C1c * π * (S1c + 1) * (x - xiStar) := by
    rw [hDsq]
    have : Real.sinh (π * x) ^ 2 - 1 = (Real.sinh (π * x) - 1) * (Real.sinh (π * x) + 1) := by ring
    rw [this]
    have h3 : 0 ≤ Real.sinh (π * x) - 1 := by linarith [one_lt_sinh_of_gt hx]
    calc (Real.sinh (π * x) - 1) * (Real.sinh (π * x) + 1)
        ≤ (C1c * π * (x - xiStar)) * (S1c + 1) :=
          mul_le_mul hs (by linarith) (by linarith [one_lt_sinh_of_gt hx]) (by positivity)
      _ = _ := by ring
  rw [← Real.sqrt_sq hy0, show C1c * π * (S1c + 1) = (C1c * π * (S1c + 1)) from rfl,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [hsq, hD2]

lemma arctan_sub_le {u v : ℝ} (h : u ≤ v) : Real.arctan v - Real.arctan u ≤ v - u := by
  have hd : ∀ t : ℝ, deriv Real.arctan t ≤ 1 := by
    intro t
    rw [Real.deriv_arctan]
    have : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    simpa using (inv_le_one_of_one_le₀ this)
  have := image_sub_le_mul_sub_of_deriv_le (f := Real.arctan) Real.differentiable_arctan hd h
  linarith

/-- **`|D.dphi δ x| ≤ C √(x-ξ_*)`** (`cts:upper-design` (1), `ctu:tip-window`), uniformly in
`δ ∈ [0, 1]` and in `x > ξ_*`, for any `D : OuterStripDatum`. -/
theorem dphiOf_abs_le_sqrt (D : OuterStripDatum) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x →
      |D.dphi δ x| ≤ C * √(x - xiStar) := by
  obtain ⟨C0, hC0, hd⟩ := dphiOf_abs_le D
  obtain ⟨C2, hC2, hθ, -⟩ := outerS2Of D
  obtain ⟨K, hK, hyK⟩ := yOfX_le_sqrt
  refine ⟨C0 + C2 + K, by positivity, fun δ x hδ0 hδ1 hx => ?_⟩
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hs0 : 0 ≤ √(x - xiStar) := Real.sqrt_nonneg _
  by_cases hr : x - xiStar ≤ 1
  · have h1 := hθ x hx (by linarith)
    rw [← Real.sqrt_eq_rpow] at h1
    have hy := hyK x hx hr
    have hy0 : 0 ≤ yOfX x := Real.sqrt_nonneg _
    have ha : Real.arctan ((1 - δ) * yOfX x) ≤ Real.arctan (yOfX x) :=
      Real.arctan_strictMono.monotone (by nlinarith)
    have hb := arctan_sub_le (u := (1 - δ) * yOfX x) (v := yOfX x) (by nlinarith)
    have hc : 0 ≤ Real.arctan (yOfX x) - Real.arctan ((1 - δ) * yOfX x) := by linarith
    have hδy : δ * yOfX x ≤ yOfX x := by nlinarith
    unfold OuterStripDatum.dphi
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2, hb, hc, hy, hδy, mul_nonneg hC0.le hs0]
  · push Not at hr
    have h1 : (1 : ℝ) ≤ √(x - xiStar) := by
      rw [Real.one_le_sqrt]; linarith
    have := hd δ x hx
    have : C0 ≤ C0 * √(x - xiStar) := by nlinarith
    nlinarith [mul_nonneg hC2.le hs0, mul_nonneg hK.le hs0]

/-- **`|δφ_δ(x)| ≤ C √(x-ξ_*)`**, uniformly in `δ ∈ [0, 1]` and in `x > ξ_*`. -/
theorem dphi_abs_le_sqrt : ∃ C : ℝ, 0 < C ∧ ∀ δ x : ℝ, 0 ≤ δ → δ ≤ 1 → xiStar < x →
    |dphi δ x| ≤ C * √(x - xiStar) :=
  dphiOf_abs_le_sqrt virasoroOuterStripDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.dphiOf_abs_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dphiOf_abs_le_sqrt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.dphi_abs_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dphi_abs_le_sqrt

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
