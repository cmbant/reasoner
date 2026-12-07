module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `ctu:tip-kernel` (3): Cauchy bounds for the amplitude (piece 2)

For `f` holomorphic on `|z| ≤ R` with `|f| ≤ M`, the real function `x ↦ Re f(x)` satisfies, for real `|x| ≤ R/2`:
`|(Re f)'| ≤ 2M/R`, `|Re f(x) - Re f(0) - (Re f)'(0) x| ≤ (16 M/R²) x²` and `|(Re f)'(x) - (Re f)'(0)| ≤ (16 M/R²)|x|`
(`cauchy_jet`; two Cauchy estimates for `f'` and `f''`).  This is the bound `|r| ≤ C λ² σ²`, `|r'| ≤ C λ² |σ|` of `ctu:tip-kernel` (3) in
the normalisation `A(σ) = 𝒜(λσ)`, and (with `f = Ψ_δ`) the bounds `|s_0'| ≤ C c̃⁻¹`, `|s_0(σ) - s_0(0)| ≤ C c̃⁻¹ |σ|`.  Class: proved.
-/

@[expose] public section

open Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Cauchy

/-- Cauchy estimate for the first derivative inside the disc. -/
lemma deriv_norm_le {f : ℂ → ℂ} {R M r : ℝ} {z : ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ w ∈ closedBall 0 R, ‖f w‖ ≤ M) (hr : 0 < r) (hz : ‖z‖ + r ≤ R) : ‖deriv f z‖ ≤ M / r := by
  have hsub : closedBall z r ⊆ closedBall 0 R := fun w hw => by
    rw [mem_closedBall, dist_zero_right]
    have := mem_closedBall.mp hw
    rw [dist_eq_norm] at this
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball hsub) (fun w hw => hM w (hsub (sphere_subset_closedBall hw)))

/-- **The real jet of `Re f` from a bounded holomorphic `f`** (see the module docstring). -/
theorem cauchy_jet {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ w ∈ closedBall 0 R, ‖f w‖ ≤ M) :
    (∀ x : ℝ, |x| ≤ R / 2 → HasDerivAt (fun y : ℝ => (f y).re) (deriv f x).re x) ∧
    ContinuousOn (fun x : ℝ => (deriv f x).re) (Icc (-(R / 2)) (R / 2)) ∧
    (∀ x : ℝ, |x| ≤ R / 2 → |(deriv f x).re| ≤ 2 * M / R) ∧
    (∀ x : ℝ, |x| ≤ R / 2 → |(deriv f x).re - (deriv f 0).re| ≤ 16 * M / R ^ 2 * |x|) ∧
    (∀ x : ℝ, |x| ≤ R / 2 → |(f x).re - (f 0).re - (deriv f 0).re * x| ≤ 16 * M / R ^ 2 * x ^ 2) := by
  have hball : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  have han : AnalyticOnNhd ℂ f (ball 0 R) := (hf.mono hball).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ (deriv f) (ball 0 R) := han.deriv
  have hnorm : ∀ x : ℝ, |x| ≤ R / 2 → ‖(x : ℂ)‖ ≤ R / 2 := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hmem : ∀ x : ℝ, |x| ≤ R / 2 → (x : ℂ) ∈ ball (0 : ℂ) R := fun x hx => by
    rw [mem_ball, dist_zero_right]; linarith [hnorm x hx]
  -- first derivative bound on `|z| ≤ 3R/4`
  have h1 : ∀ z : ℂ, ‖z‖ ≤ 3 * R / 4 → ‖deriv f z‖ ≤ 4 * M / R := fun z hz => by
    have := deriv_norm_le hf hM (z := z) (r := R / 4) (by positivity) (by linarith)
    calc ‖deriv f z‖ ≤ M / (R / 4) := this
      _ = 4 * M / R := by field_simp
  have hgd : DifferentiableOn ℂ (deriv f) (closedBall 0 (3 * R / 4)) := fun z hz =>
    (hg z (by rw [mem_ball, dist_zero_right]; have := mem_closedBall_zero_iff.mp hz; linarith)).differentiableAt.differentiableWithinAt
  have h2 : ∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖deriv (deriv f) z‖ ≤ 16 * M / R ^ 2 := fun z hz => by
    have := deriv_norm_le (f := deriv f) (R := 3 * R / 4) (M := 4 * M / R) (r := R / 4) (z := z) hgd
      (fun w hw => h1 w (mem_closedBall_zero_iff.mp hw)) (by positivity) (by linarith)
    calc ‖deriv (deriv f) z‖ ≤ 4 * M / R / (R / 4) := this
      _ = 16 * M / R ^ 2 := by field_simp; ring
  have hdf : ∀ x : ℝ, |x| ≤ R / 2 → HasDerivAt (fun y : ℝ => (f y).re) (deriv f x).re x := fun x hx =>
    HasDerivAt.real_of_complex (((han _ (hmem x hx)).differentiableAt).hasDerivAt)
  have hdg : ∀ x : ℝ, |x| ≤ R / 2 → HasDerivAt (fun y : ℝ => (deriv f y).re) (deriv (deriv f) x).re x := fun x hx =>
    HasDerivAt.real_of_complex (((hg _ (hmem x hx)).differentiableAt).hasDerivAt)
  have hs : Convex ℝ (Icc (-(R / 2)) (R / 2)) := convex_Icc _ _
  have hin : ∀ x : ℝ, |x| ≤ R / 2 → x ∈ Icc (-(R / 2)) (R / 2) := fun x hx => by
    have := abs_le.mp hx; exact ⟨this.1, this.2⟩
  have hin' : ∀ x ∈ Icc (-(R / 2)) (R / 2), |x| ≤ R / 2 := fun x hx => abs_le.mpr ⟨hx.1, hx.2⟩
  have hre : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
  have hC0 : 0 ≤ 16 * M / R ^ 2 := by
    have := (norm_nonneg (deriv (deriv f) 0)).trans (h2 0 (by simp; positivity))
    exact this
  have hlip : ∀ x : ℝ, |x| ≤ R / 2 → |(deriv f x).re - (deriv f 0).re| ≤ 16 * M / R ^ 2 * |x| := fun x hx => by
    have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ => (deriv f y).re)
      (f' := fun y => (deriv (deriv f) y).re) (C := 16 * M / R ^ 2)
      (fun y hy => (hdg y (hin' y hy)).hasDerivWithinAt)
      (fun y hy => by
        rw [Real.norm_eq_abs]
        exact (hre _).trans (h2 y (hnorm y (hin' y hy)))) (hin 0 (by simp; positivity)) (hin x hx)
    simpa [Real.norm_eq_abs] using this
  refine ⟨hdf, ?_, fun x hx => ?_, hlip, fun x hx => ?_⟩
  · exact fun x hx => (hdg x (hin' x hx)).continuousAt.continuousWithinAt
  · have := deriv_norm_le hf hM (z := (x : ℂ)) (r := R / 2) (by positivity) (by linarith [hnorm x hx])
    calc |(deriv f x).re| ≤ ‖deriv f x‖ := hre _
      _ ≤ M / (R / 2) := this
      _ = 2 * M / R := by field_simp
  · have hsx : Convex ℝ (Icc (-|x|) |x|) := convex_Icc _ _
    have hxm : ∀ y ∈ Icc (-|x|) |x|, |y| ≤ |x| := fun y hy => abs_le.mpr ⟨hy.1, hy.2⟩
    have := hsx.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => (f y).re - (f 0).re - (deriv f 0).re * y)
      (f' := fun y => (deriv f y).re - (deriv f 0).re) (C := 16 * M / R ^ 2 * |x|)
      (fun y hy => by
        have hy' : |y| ≤ R / 2 := (hxm y hy).trans hx
        have h3 := ((hdf y hy').sub_const ((f 0).re)).sub (((hasDerivAt_id y).const_mul (deriv f 0).re))
        have h4 : HasDerivAt (fun y : ℝ => (f y).re - (f 0).re - (deriv f 0).re * y)
            ((deriv f y).re - (deriv f 0).re) y := by
          convert h3 using 1
          · funext z; rfl
          · simp
        exact h4.hasDerivWithinAt)
      (fun y hy => by
        have hy' : |y| ≤ R / 2 := (hxm y hy).trans hx
        rw [Real.norm_eq_abs]
        exact (hlip y hy').trans (mul_le_mul_of_nonneg_left (hxm y hy) hC0))
      (show (0 : ℝ) ∈ Icc (-|x|) |x| from ⟨by simp, by simp⟩)
      (show x ∈ Icc (-|x|) |x| from ⟨neg_abs_le x, le_abs_self x⟩)
    simp only [Real.norm_eq_abs, sub_zero, mul_zero, sub_self, Complex.ofReal_zero] at this
    calc _ = |(f x).re - (f 0).re - (deriv f 0).re * x| := rfl
      _ ≤ 16 * M / R ^ 2 * |x| * |x| := this
      _ = 16 * M / R ^ 2 * x ^ 2 := by rw [mul_assoc, ← sq_abs x, sq]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Cauchy.cauchy_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_jet

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Cauchy
