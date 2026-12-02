module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A5 step (4a-iii): change of variables with no regularity of the integrand

`subst_Icc`: for `x` with `x' > 0` on `[a, b]`, `∫_{x a}^{x b} f = ∫_a^b f(x w) x'(w) dw` for **every** `f : ℝ → ℝ` (Bochner integrals; no continuity,
so the integrable `v^{-1/2}` singularity of `gfin` at the tip is allowed).  Used to move the `x`-integrals of the window to the `w = κ τ/λ` variable.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSubst

theorem subst_Icc {x x' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ∀ w ∈ Icc a b, HasDerivAt x (x' w) w)
    (hpos : ∀ w ∈ Icc a b, 0 < x' w) (f : ℝ → ℝ) :
    ∫ u in x a..x b, f u = ∫ w in a..b, f (x w) * x' w := by
  have hcont : ContinuousOn x (Icc a b) := fun w hw => (hx w hw).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn x (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    intro w hw
    rw [interior_Icc] at hw
    rw [(hx w (Ioo_subset_Icc_self hw)).deriv]
    exact hpos w (Ioo_subset_Icc_self hw)
  have hxab : x a ≤ x b := hmono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have himg : x '' Icc a b = Icc (x a) (x b) := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨hmono.monotoneOn ⟨le_rfl, hab⟩ hw hw.1, hmono.monotoneOn hw ⟨hab, le_rfl⟩ hw.2⟩
    · exact intermediate_value_Icc hab hcont
  have hder : ∀ w ∈ Icc a b, HasDerivWithinAt x (x' w) (Icc a b) w := fun w hw => (hx w hw).hasDerivWithinAt
  have key := integral_image_eq_integral_abs_deriv_smul (measurableSet_Icc) hder hmono.injOn f
  rw [himg] at key
  rw [intervalIntegral.integral_of_le hxab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, key]
  refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
  simp only [smul_eq_mul, abs_of_pos (hpos w hw)]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSubst.subst_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subst_Icc

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSubst
