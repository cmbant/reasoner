/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Quadratic Taylor bounds for holomorphic functions with vanishing first derivative (`fct:ce-band`, half-disc extension of `A`)

`quad_of_second_bound`: if `f` is holomorphic near the closed ball `B(a, r)`, `f'(a) = 0` and `‖f''‖ ≤ M` on the ball, then
`‖f(w) - f(a)‖ ≤ M‖w - a‖²` on the ball.  Used for the factors `Φ̂_c^{CE}` (at `ζ = 1`), `cosh⁻²` and the square-root profile of the
combined amplitude `A`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric

namespace FormalResearch.SignUncertainty

/-- Quadratic bound along a segment from a first-derivative bound `‖f'(a + s(w-a))‖ ≤ M ‖w - a‖`. -/
lemma quad_of_deriv_bound {f : ℂ → ℂ} {a w : ℂ} {M : ℝ}
    (hf : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℂ f (a + (s : ℂ) * (w - a)))
    (hd : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ‖deriv f (a + (s : ℂ) * (w - a))‖ ≤ M * ‖w - a‖) :
    ‖f w - f a‖ ≤ M * ‖w - a‖ ^ 2 := by
  let φ : ℝ → ℂ := fun s => f (a + (s : ℂ) * (w - a))
  have hφ : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt φ (deriv f (a + (s : ℂ) * (w - a)) * (w - a)) (Icc (0 : ℝ) 1) s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℂ => a + u * (w - a)) (w - a) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (w - a)).const_add a
    have h2 := (hf s hs).hasDerivAt.comp (s : ℂ) h1
    exact (h2.comp_ofReal).hasDerivWithinAt
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := 1)
    (f' := fun s => deriv f (a + (s : ℂ) * (w - a)) * (w - a)) (C := M * ‖w - a‖ * ‖w - a‖) hφ
    (fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hd s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)) 1 ⟨zero_le_one, le_rfl⟩
  simp only [φ, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel] at key
  calc ‖f w - f a‖ ≤ M * ‖w - a‖ * ‖w - a‖ * (1 - 0) := key
    _ = M * ‖w - a‖ ^ 2 := by ring

/-- `‖f(w) - f(a)‖ ≤ M‖w - a‖²` on `closedBall a r` for `f` holomorphic on an open `U ⊇ closedBall a r` with `f'(a) = 0` and `‖f''‖ ≤ M`. -/
lemma quad_of_second_bound {f : ℂ → ℂ} {a : ℂ} {r M : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall a r ⊆ U) (hf : DifferentiableOn ℂ f U) (hd0 : deriv f a = 0)
    (hM : ∀ z ∈ closedBall a r, ‖deriv (deriv f) z‖ ≤ M) :
    ∀ w ∈ closedBall a r, ‖f w - f a‖ ≤ M * ‖w - a‖ ^ 2 := by
  intro w hw
  have hr : 0 ≤ r := by
    have := mem_closedBall.mp hw
    exact (dist_nonneg).trans this
  have ha : a ∈ closedBall a r := mem_closedBall_self hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ha)
  have hdf : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hstep : ∀ z ∈ closedBall a r, ‖deriv f z‖ ≤ M * ‖z - a‖ := by
    intro z hz
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := closedBall a r) (C := M)
      (fun x hx => (hdf x (hsub hx)).differentiableAt (hU.mem_nhds (hsub hx))) hM (convex_closedBall a r) ha hz
    rwa [hd0, sub_zero] at this
  refine quad_of_deriv_bound (fun s hs => ?_) (fun s hs => ?_)
  · have hmem : a + (s : ℂ) * (w - a) ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      have : ‖w - a‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hw
      calc s * ‖w - a‖ ≤ 1 * ‖w - a‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ r := by linarith
    exact (hf _ (hsub hmem)).differentiableAt (hU.mem_nhds (hsub hmem))
  · have hmem : a + (s : ℂ) * (w - a) ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      have : ‖w - a‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hw
      calc s * ‖w - a‖ ≤ 1 * ‖w - a‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ r := by linarith
    refine (hstep _ hmem).trans ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc M * (s * ‖w - a‖) ≤ M * (1 * ‖w - a‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) hM0
      _ = M * ‖w - a‖ := by ring

/-- An even holomorphic function has vanishing derivative at `0`. -/
lemma deriv_eq_zero_of_even {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) (hev : ∀ z ∈ U, -z ∈ U ∧ f (-z) = f z) : deriv f 0 = 0 := by
  have hd : HasDerivAt f (deriv f 0) 0 := (hf 0 h0).differentiableAt (hU.mem_nhds h0) |>.hasDerivAt
  have hcomp : HasDerivAt (fun u => f (-u)) (-deriv f 0) 0 := by
    have h := (show HasDerivAt f (deriv f (-0)) (-0) by simpa using hd).comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    simpa [Function.comp_def] using h
  have heq : (fun u => f (-u)) =ᶠ[𝓝 0] f := by
    filter_upwards [hU.mem_nhds h0] with z hz using (hev z hz).2
  have := hcomp.unique (hd.congr_of_eventuallyEq heq)
  linear_combination (-1 / 2 : ℂ) * this

end FormalResearch.SignUncertainty
