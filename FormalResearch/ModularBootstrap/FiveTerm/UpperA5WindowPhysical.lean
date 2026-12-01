module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The physical C14 window in the real saddle coordinate. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical

open UpperDesign UpperA4Pref UpperA5WindowDensity UpperA5WindowCardy UpperA5WindowCombQuad
open FormalResearch.Special FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The scaled Cardy density multiplying the profiles from E4 and E7. -/
noncomputable def windowPhysicalWeight (c x : ℝ) : ℝ :=
  windowCardyDensity c x * (1 + windowCardyRelative c x)

/-- The exact substitution `t = c * x² / 3` on the bounded positive window. -/
theorem window_physical_pairing (P : UpperParams) {a b c d : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Ioc (c / 3 * a ^ 2) (c / 3 * b ^ 2),
      (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c =
      ∫ x in a..b, windowPhysicalWeight c x *
        ((uProf P c d x - hhatProf P c d x) * Real.exp (c * Lfun x)) := by
  let f (x : ℝ) := c * x ^ 2 / 3
  let f' (x : ℝ) := 2 * c * x / 3
  let g (t : ℝ) := (envProfile c (h0Vir P c d) t -
    hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t / FcVir c
  have hmono : StrictMonoOn f (Icc a b) := by
    intro x hx y _ hxy
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hxy (ha.le.trans hx.1) (by norm_num)) hc) (by norm_num)
  have hfd (x : ℝ) : HasDerivAt f (f' x) x := by
    exact (((hasDerivAt_id x).pow 2).const_mul c |>.div_const 3).congr_deriv (by
      simp only [f', id_eq, Nat.cast_ofNat]
      ring)
  have himage : f '' Ioc a b = Ioc (f a) (f b) :=
    (show Continuous f by fun_prop).continuousOn.image_Ioc_of_strictMonoOn hab hmono
  have hjac := integral_image_eq_integral_deriv_smul_of_monotoneOn (f := f) (f' := f')
    measurableSet_Ioc (fun x _ => (hfd x).hasDerivWithinAt)
    (hmono.monotoneOn.mono Ioc_subset_Icc_self) g
  rw [himage] at hjac
  rw [← MeasureTheory.integral_div, show c / 3 * a ^ 2 = f a by dsimp only [f]; ring,
    show c / 3 * b ^ 2 = f b by dsimp only [f]; ring, hjac,
    intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 := ha.trans hx.1
  have henv : envProfile c (h0Vir P c d) (f x) = uProf P c d x := by
    unfold envProfile uProf f
    rw [xOf_comp hc hx0.le]
  have hCardy := window_cardy_relative_eq hc hx0
  change Vker c (f x) * Real.exp (-(c * Lfun x)) * f' x / FcVir c =
    windowPhysicalWeight c x at hCardy
  change f' x * ((envProfile c (h0Vir P c d) (f x) - hhatProf P c d x) *
    Vker c (f x) / FcVir c) = windowPhysicalWeight c x *
    ((uProf P c d x - hhatProf P c d x) * Real.exp (c * Lfun x))
  rw [henv, ← hCardy, Real.exp_neg]
  field_simp [Real.exp_ne_zero _, (FcVir_pos hc).ne']

/-- The E7 comb contribution with the shifted Jacobian and the exact
relative Cardy multiplier made explicit. -/
theorem window_e7_physical_pointwise (P : UpperParams) {c d x E : ℝ}
    (hc : 0 < c) (hx : 0 < x)
    (hψ : DifferentiableAt ℝ (psiDelta (delta P.toCutoffParams c)) (langerTau x))
    (hden : 1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x) ≠ 0)
    (hτ : DifferentiableAt ℝ langerTau x)
    (hE : uProf P c d x * Real.exp (c * Lfun x) = PrefA4 P.toCutoffParams c x *
      (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re * Real.exp E) :
    windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x)) =
      (windowCombWeight P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) *
      ((1 + windowCardyRelative c x) /
        (1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x)) * Real.exp E) := by
  let q := 1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x)
  have hq : q ≠ 0 := hden
  have hd : deriv (sigmaHat P.toCutoffParams c) x = q * deriv langerTau x / lam c := by
    unfold sigmaHat tauHat
    refine ((hτ.hasDerivAt.add ((hψ.hasDerivAt.comp x hτ.hasDerivAt).const_mul c⁻¹)).div_const
      (lam c)).deriv.trans ?_
    dsimp only [q]
    ring
  rw [hE, windowPhysicalWeight, show ∀ a b p w e : ℝ, a * b * (p * w * e) =
    (a * p) * (b * w * e) by intros; ring, window_comb_normalization _ hc hx, hd]
  unfold windowCombWeight
  rw [show 1 + c⁻¹ * deriv (psiDelta (delta P.toCutoffParams c)) (langerTau x) = q from rfl]
  field_simp [hq, (UpperE7.lam_pos' hc).ne']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.window_physical_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_physical_pairing

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical.window_e7_physical_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_e7_physical_pointwise

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical
