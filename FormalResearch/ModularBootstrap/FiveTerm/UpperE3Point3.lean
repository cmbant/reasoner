module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Point
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst

/-!
# Complex form of the pointwise Region-II descent (`E3`, third clause)

`-ĥ e^{c'L} = (2/√(x F'(v_x))) (Re (A(b_x) e^{iΩ_x}) + ‖A(b_x)‖ err)` with `Ω_x = 2π c' N(x) - π/2`, and the comparison of the
amplitude `A = A_k` with the `k`-frozen continuation `A₀ = A_c`: `A_k = A_c (1+ε_k)/(1+ε_c)`, `‖A_k - A_c‖ ≤ 2‖A_c‖/c'`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

/-- The descent in complex form. -/
lemma pt_main {δ c x err H r : ℝ} {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hx : xiStar < x) (hc : 0 < c)
    (hH : -H = Real.sqrt (2 * c / (3 * x)) * r)
    (hr : r = 2 * ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
      (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
        Complex.arg (Aamp δ F (4 * π * c * x / 3) (bX x))) + err)) :
    -H = 2 / √(x * edgeF' (edgeV x)) *
      ((Aamp δ F (4 * π * c * x / 3) (bX x) *
          Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re +
        ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * err) := by
  set A := Aamp δ F (4 * π * c * x / 3) (bX x) with hA
  have hsat := saddle_phase (c := c) hΦ hx
  have hpref := prefactor_eq (a := ‖A‖) hx hc
  have hΩ : c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 =
      2 * π * c * cumulN x - π / 2 := by rw [hsat]
  rw [hΩ] at hr
  have hRe : (A * Complex.exp (Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ))).re =
      ‖A‖ * Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A]
    rw [mul_assoc, ← Complex.exp_add]
    have : (Complex.arg A : ℂ) * Complex.I + Complex.I * ((2 * π * c * cumulN x - π / 2 : ℝ) : ℂ) =
        ((Complex.arg A + (2 * π * c * cumulN x - π / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [add_comm (Complex.arg A)]
  rw [hRe, hH, hr]
  calc Real.sqrt (2 * c / (3 * x)) * (2 * ‖A‖ * √(2 * π / (c * alphaX x)) *
        (Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) + err))
      = (Real.sqrt (2 * c / (3 * x)) * (2 * ‖A‖ * √(2 * π / (c * alphaX x)))) *
        (Real.cos (2 * π * c * cumulN x - π / 2 + Complex.arg A) + err) := by ring
    _ = _ := by rw [hpref]; ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
