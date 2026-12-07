module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Image

/-!
# `ctu:tip-kernel` (3): the shifted chart `ŵ(w) = w + e(w)` on `[a, b]` (piece 1)

For `e` differentiable on `[a, b]` with `|e'| ≤ 1/2` the chart `ŵ = id + e` is strictly increasing with derivative in `[1/2, 3/2]`
(`chart_strictMonoOn`), has an inverse `ω` on `[a, b]` (`chart_inverse_exists`), and changes variables in integrals
(`chart_subst`: `∫_{ŵ a}^{ŵ b} g = ∫_a^b g(ŵ w) ŵ'(w) dw`, for every `g`).  In the paper `e(w) = κ s_0(w/κ)`, `ŵ = κ σ̂`.
Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Chart

variable {e e' : ℝ → ℝ} {a b : ℝ}

lemma chart_hasDerivAt {w : ℝ} (h : HasDerivAt e (e' w) w) :
    HasDerivAt (fun w => w + e w) (1 + e' w) w := (hasDerivAt_id w).add h

lemma chart_strictMonoOn (hd : ∀ w ∈ Icc a b, HasDerivAt e (e' w) w) (h1 : ∀ w ∈ Icc a b, |e' w| ≤ 1 / 2) :
    StrictMonoOn (fun w => w + e w) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ (fun w hw => ?_)
  · exact fun w hw => ((chart_hasDerivAt (hd w hw)).continuousAt).continuousWithinAt
  · have hw' := interior_subset hw
    rw [(chart_hasDerivAt (hd w hw')).deriv]
    have := abs_le.mp (h1 w hw')
    linarith

lemma chart_image (hab : a ≤ b) (hd : ∀ w ∈ Icc a b, HasDerivAt e (e' w) w) (h1 : ∀ w ∈ Icc a b, |e' w| ≤ 1 / 2) :
    (fun w => w + e w) '' Icc a b = Icc (a + e a) (b + e b) := by
  have hmono := chart_strictMonoOn hd h1
  have hcont : ContinuousOn (fun w => w + e w) (Icc a b) :=
    fun w hw => ((chart_hasDerivAt (hd w hw)).continuousAt).continuousWithinAt
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨hmono.monotoneOn ⟨le_rfl, hab⟩ hw hw.1, hmono.monotoneOn hw ⟨hab, le_rfl⟩ hw.2⟩
  · exact intermediate_value_Icc hab hcont

/-- Change of variables `v = ŵ(w)`. -/
lemma chart_subst (hab : a ≤ b) (hd : ∀ w ∈ Icc a b, HasDerivAt e (e' w) w) (h1 : ∀ w ∈ Icc a b, |e' w| ≤ 1 / 2)
    (g : ℝ → ℝ) :
    (∫ v in (a + e a)..(b + e b), g v) = ∫ w in a..b, g (w + e w) * (1 + e' w) := by
  have hmono := chart_strictMonoOn hd h1
  have hle : a + e a ≤ b + e b := hmono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have key := integral_image_eq_integral_abs_deriv_smul (s := Icc a b) (f := fun w => w + e w)
    (f' := fun w => 1 + e' w) measurableSet_Icc
    (fun w hw => (chart_hasDerivAt (hd w hw)).hasDerivWithinAt) hmono.injOn g
  rw [chart_image hab hd h1] at key
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, key]
  refine setIntegral_congr_fun measurableSet_Icc (fun w hw => ?_)
  have := abs_le.mp (h1 w hw)
  rw [abs_of_pos (by linarith), smul_eq_mul, mul_comm]

/-- The chart has an inverse on `[a, b]`. -/
lemma chart_inverse_exists (hd : ∀ w ∈ Icc a b, HasDerivAt e (e' w) w)
    (h1 : ∀ w ∈ Icc a b, |e' w| ≤ 1 / 2) :
    ∃ ω : ℝ → ℝ, ∀ w ∈ Icc a b, ω (w + e w) = w := by
  have hinj := (chart_strictMonoOn hd h1).injOn
  have : Nonempty ℝ := ⟨0⟩
  exact ⟨Function.invFunOn (fun w => w + e w) (Icc a b), fun w hw =>
    hinj.leftInvOn_invFunOn hw⟩

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Chart
