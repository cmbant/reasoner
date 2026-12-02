module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad

/-! # A5 defect, structural route (Run 22): the exact macro identity and the defect algebra

The window weight `A = wCW = G_geo e^{E}` and the slit macro density of `T = slitVacuumMain c (y ·)` are the *same* object, up to the
detuning factor `U = |m_δ(i y)|` (`1 ≤ U`, `|U - 1| ≤ 2 δ y²`), by two exact identities:

* `macro_identity`: `G_geo (κ τ'/λ) / (2π (κ τ/λ)^{3/2}) = p1 ((1 - y²)/y²) y' U` (`window_density_unshifted` + `combAmp = 2/y³ (1-y²)/W_slit U`
  + `bandAmplitude_cardy`).  In the unshifted chart `w = κ τ(x)/λ` (`dw = κ τ'/λ dx`) this says `G_geo a w^{-3/2} = (regular slit density) U`.
* `tip_exponent_eq` (existing): `e^{E} = exp(ε_tip - |a1|/w)`.

`defect_algebra` (pure algebra): with `ρ = a w^{-3/2} + b w^{-5/2}`, `b = a |a1|`, `X = ε - |a1|/w`, `Au = Gg e^X`,
`Treg = Gg a w^{-3/2}/U`, `Ttip = Treg ε`:
`Au ρ - Treg - Ttip = a w^{-5/2} Gg ((w + |a1|)(e^X - 1/U) - w X / U)`.
So the I1 part of the defect is an explicit smooth function `Q(w) = a Gg (...)` times `w^{-5/2}`; the `O(λ)` cancellations `c1, c2` are the
`w^0, w^1` Taylor coefficients of `Q`, and the Laurent remainder of `T` plays no role (numerics, Run 22 notes: `eps w^{3/2} / λ² ≲ 0.02`).
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacro

open UpperDesign UpperA5Slit UpperA5Density UpperA5Detuning UpperA5BandMean UpperA5WindowDensity OuterStrip
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-- The detuning factor `U = |m_δ(i y)|` on the slit. -/
noncomputable def Udet (δ y : ℝ) : ℝ := ‖mEps δ (Complex.I * (y : ℂ))‖

theorem macro_identity (P : CutoffParams) {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    Ggeo P c x * (kappaComb * deriv langerTau x / lam c) /
        (2 * π * (kappaComb * (langerTau x / lam c)) ^ (3 / 2 : ℝ)) =
      slitBandScale c * ((1 - yOfX x ^ 2) / yOfX x ^ 2 * slitJacobian (yOfX x)) * Udet (delta P c) (yOfX x) := by
  have hdens := window_density_unshifted P hc hx
  rw [← hdens]
  have hy : yOfX x ∈ Ioo (0 : ℝ) 1 := UpperE1.yOfX_mem hx
  have hW := Wslit_pos' hy
  have hy0 := hy.1
  have hwidth := slit_modulus_product (δ := delta P c) hy
  have hcG : ‖fDelta Gout (delta P c) (Complex.I * ((yOfX x : ℝ) : ℂ))‖ =
      (1 - yOfX x ^ 2) / Wslit (yOfX x) * Udet (delta P c) (yOfX x) := by
    unfold Udet
    field_simp [hW.ne']
    nlinarith only [hwidth]
  have hamp : UpperDesign.combAmp (delta P c) x =
      2 / yOfX x ^ 3 * ((1 - yOfX x ^ 2) / Wslit (yOfX x) * Udet (delta P c) (yOfX x)) := by
    unfold UpperDesign.combAmp
    rw [TXi_eq hx, hcG, rpow_neg_three_half_eq_inv_sqrt_cube (pow_pos hy0 2), Real.sqrt_sq hy0.le]
    ring
  have hd := bandAmplitude_cardy hc hx
  have hcd : windowCardyDensity c x * (2 / yOfX x ^ 3) =
      slitBandScale c * (Wslit (yOfX x) / yOfX x ^ 2 * slitJacobian (yOfX x)) := by
    unfold slitBandScale
    rw [← hd]
    unfold windowCardyDensity
    ring
  rw [hamp]
  calc windowCardyDensity c x * (2 / yOfX x ^ 3 * ((1 - yOfX x ^ 2) / Wslit (yOfX x) * Udet (delta P c) (yOfX x)))
      = (windowCardyDensity c x * (2 / yOfX x ^ 3)) *
          ((1 - yOfX x ^ 2) / Wslit (yOfX x) * Udet (delta P c) (yOfX x)) := by ring
    _ = _ := by
      rw [hcd]
      field_simp [hW.ne', hy0.ne']

/-- Pure algebra of the I1 + slit-macro defect.  `X` is the smooth exponent, `ε = X + |a1|/w` the slit tip factor. -/
theorem defect_algebra {a z w Gg X U ε : ℝ} (hw : 0 < w) (hU : U ≠ 0) (hε : ε = X + z / w) :
    Gg * Real.exp X * (a * w ^ (-(3 / 2) : ℝ) + a * z * w ^ (-(5 / 2) : ℝ)) -
        Gg * a * w ^ (-(3 / 2) : ℝ) / U - (Gg * a * w ^ (-(3 / 2) : ℝ) / U) * ε =
      a * w ^ (-(5 / 2) : ℝ) * (Gg * ((w + z) * (Real.exp X - 1 / U) - w * X / U)) := by
  have h : w ^ (-(3 / 2) : ℝ) = w ^ (-(5 / 2) : ℝ) * w := by
    rw [show (-(3 / 2) : ℝ) = -(5 / 2) + 1 by norm_num, Real.rpow_add hw, Real.rpow_one]
  rw [h, hε]
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacro.macro_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macro_identity

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacro.defect_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_algebra

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacro
