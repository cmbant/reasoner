module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSubst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPGfin

/-! # A5 defect: the `gfin` integral in `x` is the one in `w`

`subst_integrable` (integrability transfers along the chart `x(w)`) and **`i2_x_eq_w`**: if the chart `x : [-1/2, W] → [x(-1/2), hi]` has `x' > 0`, the weight `F gfin(V ·)` vanishes on `[lo, x(-1/2)]`
(`V ≤ 0` there, `gfin = 0`) and `w ↦ F(x w) gfin(V(x w)) x'(w)` is integrable on `[-1/2, W]`, then
`∫_{lo}^{hi} F gfin(V ·) = ∫_{-1/2}^{W} F(x w) gfin(V(x w)) x'(w) dw`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2X

open UpperA5FPGfin UpperA5HatAssembly

theorem subst_integrable {x x' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ w ∈ Icc a b, HasDerivAt x (x' w) w) (hpos : ∀ w ∈ Icc a b, 0 < x' w) (f : ℝ → ℝ)
    (hf : IntervalIntegrable (fun w => f (x w) * x' w) volume a b) : IntervalIntegrable f volume (x a) (x b) := by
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
  have hI : IntegrableOn (fun w => |x' w| • f (x w)) (Icc a b) := by
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hf
    refine this.congr_fun (fun w hw => ?_) measurableSet_Icc
    simp only [smul_eq_mul, abs_of_pos (hpos w hw)]
    ring
  have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hder hmono.injOn f).2 hI
  rw [himg] at this
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxab).2 this

theorem i2_x_eq_w {F V xf x' : ℝ → ℝ} {lo hi W : ℝ} (hW : (-(1 / 2) : ℝ) ≤ W)
    (hxd : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, HasDerivAt xf (x' w) w) (hpos : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, 0 < x' w)
    (hlo : lo ≤ xf (-(1 / 2))) (hhi : xf W = hi)
    (hzero : ∀ x ∈ Icc lo (xf (-(1 / 2))), V x ≤ 0)
    (hint : IntervalIntegrable (fun w => F (xf w) * gfin (V (xf w)) * x' w) volume (-(1 / 2)) W) :
    ∫ u in lo..hi, F u * gfin (V u) = ∫ w in (-(1 / 2) : ℝ)..W, F (xf w) * gfin (V (xf w)) * x' w := by
  set f : ℝ → ℝ := fun u => F u * gfin (V u) with hf
  have hI2 : IntervalIntegrable f volume (xf (-(1 / 2))) hi := by
    rw [← hhi]
    exact subst_integrable hW hxd hpos f hint
  have hz : ∀ u ∈ Icc lo (xf (-(1 / 2))), f u = 0 := fun u hu => by
    simp only [hf]
    rw [gfin_eq_kern, kern_of_nonpos (hzero u hu), mul_zero]
  have hI1 : IntervalIntegrable f volume lo (xf (-(1 / 2))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).2
      (integrableOn_zero.congr_fun (fun u hu => (hz u ⟨hu.1.le, hu.2⟩).symm) measurableSet_Ioc)
  have h1 : ∫ u in lo..(xf (-(1 / 2))), f u = 0 := by
    rw [intervalIntegral.integral_of_le hlo,
      setIntegral_congr_fun measurableSet_Ioc (fun u hu => hz u ⟨hu.1.le, hu.2⟩)]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, h1, zero_add, ← hhi]
  exact UpperA5FPSubst.subst_Icc hW hxd hpos f

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2X.i2_x_eq_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i2_x_eq_w

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2X
