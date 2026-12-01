module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPJet
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A5 step (4a-ii): global smooth extension and the real trace of a holomorphic amplitude

`smooth_ext`: a real function that is `C^2` on `(-R, R)` agrees on `(-r1, r1)` (`r1 < R`) with a globally `C^2` function (bump cutoff).
`realTrace_contDiffOn`: the real trace `Re A(-v)` of `A` holomorphic on `ball 0 R` is `C^n` on `(-R, R)`.
Together they let `UpperA5FPShift.Hyp` (global `ContDiff ℝ 2`) apply to the window amplitude.
Class: proved. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt

theorem smooth_ext {f : ℝ → ℝ} {R r1 : ℝ} (hr1 : 0 < r1) (hrR : r1 < R)
    (hf : ContDiffOn ℝ 2 f (Ioo (-R) R)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ x, |x| < r1 → g x = f x := by
  obtain ⟨r2, hr12, hr2R⟩ := exists_between hrR
  let b : ContDiffBump (0 : ℝ) := ⟨r1, r2, hr1, hr12⟩
  refine ⟨fun x => b x * f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |x| < R
    · have hxo : x ∈ Ioo (-R) R := ⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2⟩
      have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (Ioo_mem_nhds hxo.1 hxo.2)
      exact (b.contDiff (n := 2)).contDiffAt.mul hfx
    · have hx' : r2 < |x| := by linarith only [not_lt.mp hx, hr2R]
      have : (fun y => b y * f y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ | r2 < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hx'] with y hy
        have : b y = 0 := by
          by_contra hne
          have hs : y ∈ Function.support b := hne
          rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          exact absurd hs (not_lt.mpr (le_of_lt hy))
        simp [this]
      exact (contDiffAt_const).congr_of_eventuallyEq this
  · intro x hx
    have : b x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx.le)
    simp [this]

theorem realTrace_contDiffOn {A : ℂ → ℂ} {R : ℝ} (hA : DifferentiableOn ℂ A (ball 0 R)) (n : ℕ) :
    ContDiffOn ℝ n (fun v : ℝ => (A ((-v : ℝ) : ℂ)).re) (Ioo (-R) R) := by
  have h1 : ContDiffOn ℂ n A (ball 0 R) := hA.contDiffOn isOpen_ball
  have h2 : ContDiffOn ℝ n A (ball 0 R) := h1.restrict_scalars ℝ
  have h3 : ContDiffOn ℝ n (fun v : ℝ => A ((-v : ℝ) : ℂ)) (Ioo (-R) R) := by
    refine h2.comp (Complex.ofRealCLM.contDiff.comp contDiff_neg).contDiffOn ?_
    intro v hv
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact abs_lt.mpr ⟨hv.1, hv.2⟩
  exact Complex.reCLM.contDiff.comp_contDiffOn h3

/-- Derivatives of an extension agree with those of `f` on `(-r1, r1)`. -/
theorem ext_deriv {f g : ℝ → ℝ} {r1 : ℝ} (h : ∀ x, |x| < r1 → g x = f x) {x : ℝ} (hx : |x| < r1) :
    deriv g x = deriv f x ∧ deriv (deriv g) x = deriv (deriv f) x := by
  have hopen : IsOpen {y : ℝ | |y| < r1} := isOpen_lt continuous_abs continuous_const
  have h1 : ∀ y, |y| < r1 → deriv g y = deriv f y := fun y hy =>
    Filter.EventuallyEq.deriv_eq (by filter_upwards [hopen.mem_nhds hy] with z hz using h z hz)
  refine ⟨h1 x hx, Filter.EventuallyEq.deriv_eq ?_⟩
  filter_upwards [hopen.mem_nhds hx] with z hz using h1 z hz

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt.smooth_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smooth_ext

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt.realTrace_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realTrace_contDiffOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt.ext_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ext_deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt
