module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacro
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent

/-! # A5 defect: exact decomposition of the slit vacuum density

For `x(w)` with `x(w) > ξ_*`, `T(w) = slitVacuumMain c (y(x(w)))` has `T' = T_reg + T_reg ε_tip + T'_q`, with `T_reg = p₁ ((1-y²)/y²) y' x'`
(`p₁ = slitBandScale c`), `T_reg ε_tip = p₂ (1-y²)(1/y⁴ - 1) y' x'` (`slit_tip_coefficient`), `T'_q = p₁ (1-y²) q/y² y' x'`, and
`T_reg = G_geo a w^{-3/2}/U` in the unshifted chart (`macro_identity`).
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTDecomp

open FiveTerm.UpperDesign UpperA5Slit UpperA5Density UpperA5BandMean UpperA5FPMacro FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip FormalResearch.ModularBootstrap.Upper.Comb

/-- The three pieces of `T'`. -/
noncomputable def Treg (c : ℝ) (y x' : ℝ) : ℝ := slitBandScale c * ((1 - y ^ 2) / y ^ 2 * slitJacobian y) * x'
noncomputable def Tq (c : ℝ) (y x' : ℝ) : ℝ := slitBandScale c * ((1 - y ^ 2) * qSlit y / y ^ 2 * slitJacobian y) * x'

theorem T_hasDerivAt {c : ℝ} (hc : 0 < c) {xf : ℝ → ℝ} {w x' : ℝ} (hxf : HasDerivAt xf x' w) (hx : xiStar < xf w) :
    HasDerivAt (fun w => slitVacuumMain c (yOfX (xf w)))
      (Treg c (yOfX (xf w)) x' + Treg c (yOfX (xf w)) x' * epsTip c (xf w) + Tq c (yOfX (xf w)) x') w := by
  have hy := UpperE1.yOfX_mem hx
  have hy0 := hy.1
  have hyd : HasDerivAt (fun w => yOfX (xf w)) (slitJacobian (yOfX (xf w)) * x') w :=
    (hasDerivAt_yOfX_a5 hx).comp w hxf
  have h1 := (hasDerivAt_bandRegularPrimitive hy0).comp w hyd
  have h2 := (hasDerivAt_bandTipPrimitive hy0).comp w hyd
  have h3 := (h1.const_mul (slitBandScale c)).add (h2.const_mul (3 * |airyZero 1| / (16 * c)))
  refine h3.congr_deriv ?_
  have hp2 : 3 * |airyZero 1| / (16 * c) =
      slitBandScale c * (|airyZero 1| / (betaTip * c ^ (2 / 3 : ℝ)) * (π / (2 * √2))) := by
    rw [← slit_tip_coefficient hc]; rfl
  rw [hp2]
  unfold Treg Tq epsTip
  rw [zpow_neg, zpow_ofNat]
  have hyne := hy0.ne'
  field_simp
  ring

/-- `T_reg = G_geo a w^{-3/2}/U` in the unshifted chart (`τ(x) = (λ/κ) w`, `x' = (λ/κ)/τ'(x)`). -/
theorem Treg_eq (P : CutoffParams) {c x w : ℝ} (hc : 0 < c) (hx : xiStar < x) (hw : 0 < w)
    (hτ : langerTau x = lam c / kappaComb * w) (hU : Udet (delta P c) (yOfX x) ≠ 0) :
    Treg c (yOfX x) (lam c / kappaComb * (deriv langerTau x)⁻¹) =
      Ggeo P c x * (1 / (2 * π)) * w ^ (-(3 / 2) : ℝ) / Udet (delta P c) (yOfX x) := by
  have hmac := macro_identity P hc hx
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  have hT' : 0 < deriv langerTau x := deriv_langerTau_pos (xiStar_pos.trans hx)
  have hκτ : kappaComb * (langerTau x / lam c) = w := by
    rw [hτ]; field_simp
  rw [hκτ] at hmac
  have hw32 : w ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  have hneg : w ^ (-(3 / 2) : ℝ) = (w ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hw.le _
  unfold Treg
  rw [hneg]
  have hπ := Real.pi_pos.ne'
  have h1 : slitBandScale c * ((1 - yOfX x ^ 2) / yOfX x ^ 2 * slitJacobian (yOfX x)) =
      Ggeo P c x * (kappaComb * deriv langerTau x / lam c) / (2 * π * w ^ (3 / 2 : ℝ)) /
        Udet (delta P c) (yOfX x) := by
    rw [eq_div_iff hU, ← hmac]
  rw [h1]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTDecomp.T_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms T_hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTDecomp.Treg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Treg_eq

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTDecomp
