module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuLaplace

/-!
# Contour deformation for a square-root branch point

C11 (2), `cts:regI-vdC`: rotate the slit downwards and remove the inverse
square root by a quadratic change of variable. This gives a primitive on
the entire slit disc centred at the branch point. Contour integrals are
therefore invariant under replacement of a finite piece by any other
piecewise smooth path in that disc with the same endpoints.
-/

@[expose] public section

open Complex MeasureTheory Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

/-- The part of the disc around `z₀` off the downward vertical cut. -/
noncomputable def downwardSlitDisc (z₀ : ℂ) (R : ℝ) : Set ℂ :=
  ball z₀ R ∩ {s | -I * (s - z₀) ∈ Complex.slitPlane}

/-- The inverse square root of `s - z₀` continued from above the branch
point with a downward cut, as used in C11 (2), `cts:regI-vdC`. -/
noncomputable def downwardInvSqrt (z₀ s : ℂ) : ℂ :=
  Complex.exp (-(π : ℂ) * I / 4) * (-I * (s - z₀)) ^ (-(1 / 2 : ℂ))

/-- C11 (2), `cts:regI-vdC`: above the branch point the downward-cut
extension agrees with the principal power used in the Laplace identity. -/
theorem downwardInvSqrt_eq_cpow {z₀ s : ℂ} (hs : z₀.im < s.im) :
    downwardInvSqrt z₀ s = (s - z₀) ^ (-(1 / 2 : ℂ)) := by
  have hw : 0 < (-I * (s - z₀)).re := by
    simpa only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg, sub_im]
      using sub_pos.mpr hs
  have he : I * (-I * (s - z₀)) = s - z₀ := by
    linear_combination -(s - z₀) * I_mul_I
  rw [← he, upperCfu_rotated_cpow hw]
  unfold downwardInvSqrt
  congr 1
  congr 1
  ring

/-- C11 (2), `cts:regI-vdC`: a holomorphic amplitude times the inverse
square root has a primitive on the downward-slit disc. The amplitude
must extend holomorphically to the full disc. -/
theorem downwardInvSqrt_exists_primitive {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball z₀ R)) :
    ∃ F : ℂ → ℂ, ∀ s ∈ downwardSlitDisc z₀ R,
      HasDerivAt F (downwardInvSqrt z₀ s * A s) s := by
  let C := Complex.exp (-(π : ℂ) * I / 4)
  let g (z : ℂ) := z₀ + I * z ^ 2
  have hg (z : ℂ) (hz : z ∈ ball (0 : ℂ) (Real.sqrt R)) : g z ∈ ball z₀ R := by
    have hz' := mem_ball_zero_iff.mp hz
    have hsq := pow_lt_pow_left₀ hz' (norm_nonneg z) (by norm_num : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt hR.le] at hsq
    rw [mem_ball, Complex.dist_eq, show g z - z₀ = I * z ^ 2 by simp [g],
      norm_mul, norm_I, one_mul, norm_pow]
    exact hsq
  let W (z : ℂ) := (C * (2 * I)) * A (g z)
  have hW : DifferentiableOn ℂ W (ball 0 (Real.sqrt R)) := by
    have hgd : Differentiable ℂ g := by dsimp [g]; fun_prop
    exact (hA.comp hgd.differentiableOn hg).const_mul _
  obtain ⟨G, hG⟩ := (convex_ball (0 : ℂ) (Real.sqrt R)).exists_forall_hasDerivWithinAt hW
  let w (s : ℂ) := -I * (s - z₀)
  let q (s : ℂ) := w s ^ (1 / 2 : ℂ)
  refine ⟨G ∘ q, fun s hs => ?_⟩
  have hnorm : ‖w s‖ = ‖s - z₀‖ := by simp [w]
  have hq_norm : ‖q s‖ = Real.sqrt ‖w s‖ := by
    dsimp [q]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
      Real.sqrt_eq_rpow]
  have hq : q s ∈ ball (0 : ℂ) (Real.sqrt R) := by
    rw [mem_ball_zero_iff, hq_norm, hnorm]
    apply Real.sqrt_lt_sqrt (norm_nonneg _)
    simpa only [mem_ball, Complex.dist_eq] using hs.1
  have hgs : g (q s) = s := by
    have hq_sq : q s ^ 2 = w s := by
      simpa only [q, one_div] using Complex.cpow_ofNat_inv_pow (w s) 2
    dsimp [g]
    rw [hq_sq]
    dsimp [w]
    linear_combination -(s - z₀) * I_mul_I
  have hw : HasDerivAt w (-I) s := by
    have h := ((hasDerivAt_id s).sub_const z₀).const_mul (-I)
    rw [mul_one] at h
    exact h
  have hdq := hw.cpow_const (c := (1 / 2 : ℂ)) (show w s ∈ Complex.slitPlane from hs.2)
  have hdG := (hG _ hq).hasDerivAt (isOpen_ball.mem_nhds hq)
  refine (hdG.comp s hdq).congr_deriv ?_
  dsimp only [W, q, downwardInvSqrt, C]
  rw [hgs, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num]
  linear_combination -(Complex.exp (-(π : ℂ) * I / 4)) * A s *
    (w s ^ (-(1 / 2 : ℂ))) * I_mul_I

/-- C11 (2), `cts:regI-vdC`: the finite contour identity for any two
differentiable paths above or alongside the downward cut. It applies
piecewise to arcs and straight segments. Bounds on the pieces and comparison
with the full Airy contour are separate estimates. -/
theorem downwardInvSqrt_integral_eq {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball z₀ R))
    {γ₁ γ₂ γ₁' γ₂' : ℝ → ℂ}
    (hγ₁ : ∀ t ∈ uIcc (0 : ℝ) 1, γ₁ t ∈ downwardSlitDisc z₀ R)
    (hγ₂ : ∀ t ∈ uIcc (0 : ℝ) 1, γ₂ t ∈ downwardSlitDisc z₀ R)
    (hd₁ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ₁ (γ₁' t) t)
    (hd₂ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ₂ (γ₂' t) t)
    (hc₁ : ContinuousOn γ₁' (uIcc (0 : ℝ) 1)) (hc₂ : ContinuousOn γ₂' (uIcc (0 : ℝ) 1))
    (h₀ : γ₁ 0 = γ₂ 0) (h₁ : γ₁ 1 = γ₂ 1) :
    (∫ t in (0 : ℝ)..1, downwardInvSqrt z₀ (γ₁ t) * A (γ₁ t) * γ₁' t) =
      ∫ t in (0 : ℝ)..1, downwardInvSqrt z₀ (γ₂ t) * A (γ₂ t) * γ₂' t := by
  obtain ⟨F, hF⟩ := downwardInvSqrt_exists_primitive hR hA
  have hpath {γ γ' : ℝ → ℂ}
      (hγ : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ downwardSlitDisc z₀ R)
      (hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
      (hc : ContinuousOn γ' (uIcc (0 : ℝ) 1)) :
      (∫ t in (0 : ℝ)..1, downwardInvSqrt z₀ (γ t) * A (γ t) * γ' t) =
        F (γ 1) - F (γ 0) := by
    have hcont : ContinuousOn γ (uIcc (0 : ℝ) 1) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ) (fun t ht => ?_) ?_
    · have h := (hF _ (hγ t ht)).complexToReal_fderiv.comp_hasDerivAt t (hd t ht)
      simpa only [smul_apply, one_apply_eq_self, smul_eq_mul] using h
    · apply ContinuousOn.intervalIntegrable
      refine ((?_: ContinuousOn (downwardInvSqrt z₀ ∘ γ) (uIcc (0 : ℝ) 1)).mul
        (hA.continuousOn.comp hcont (fun t ht => (hγ t ht).1))).mul hc
      intro t ht
      have hw : ContinuousAt (fun s : ℂ => -I * (s - z₀)) (γ t) := by fun_prop
      have hroot := (hw.cpow continuousAt_const (hγ t ht).2 :
        ContinuousAt (fun s : ℂ => (-I * (s - z₀)) ^ (-(1 / 2 : ℂ))) (γ t))
      exact ((continuousAt_const.mul hroot).comp (hd t ht).continuousAt).continuousWithinAt
  rw [hpath hγ₁ hd₁ hc₁, hpath hγ₂ hd₂ hc₂, h₀, h₁]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.downwardInvSqrt_exists_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms downwardInvSqrt_exists_primitive

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.downwardInvSqrt_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms downwardInvSqrt_integral_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.downwardInvSqrt_eq_cpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms downwardInvSqrt_eq_cpow

end FormalResearch.ModularBootstrap.FiveTerm
