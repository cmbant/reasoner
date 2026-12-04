module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4SaddleLowerOf

/-!
# FIVE-U assembly A4, step (δ): the lower bound `C_pre ≥ c_0` near the tip

From the `E4` closeness clause at `x ∈ [ξ_*, ξ_* + X]`,
`|C_pre(x) - 2√(2/(3x)) R(x)| ≤ λ · 2√(2/(3x)) |R(x)|` with `R(x) = Re B_{0,ev}(-a(x); a(x))` and `λ = C(δ + c⁻¹) ≤ 1/2`,
one gets `C_pre(x) ≥ (1/2) · 2√(2/(3x)) R(x)`. The real part of the saddle value is bounded below,
`R(x) ≥ L/2` for `a(x) ≤ 0` small (`B0ev_saddle_re_lower`, from `B0raw → L > 0` at the saddle, as in
`B0ev_saddle_norm_lower`), and `a(x)` is small and `≤ 0` on `[ξ_*, ξ_* + X]` by the tip chart (`upperTip_chart`).
The constants `X`, `e0 = 1/2`, `c_0 = (1/2)(L/2) 2√(2/(3(ξ_*+1)))` are absolute (independent of `c`, `δ`, `C`, `Cpre`).
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower

open UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip (virasoroUpperDatum)

/-- **Real part at the saddle**: the Virasoro instance of `B0ev_saddle_re_lowerOf` (`UpperE4SaddleLowerOf`, `cts:regI-vdC`):
there are `L > 0`, `ε > 0` with `Re B_{0,ev}(-a; a) ≥ L/2` for every `a ≤ 0` with `|a| < ε` (`L = B_0(0;0)`).  Class: proved. -/
lemma B0ev_saddle_re_lower : ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
    ∀ a : ℝ, a ≤ 0 → |a| < ε → L / 2 ≤ (B0ev (-(a : ℂ)) (a : ℂ)).re :=
  B0ev_saddle_re_lowerOf virasoroUpperDatum

/-- **Lower bound for `C_pre` near the tip** (`E4` closeness clause, `λ = C(δ+c⁻¹) ≤ 1/2`): the Virasoro instance of
`cpre_lowerOf` (`UpperE4SaddleLowerOf`, the datum-level proof over `D : UpperDatum`); there are absolute
`X, e0 = 1/2, c0 > 0` with `c0 ≤ C_pre(x)` for `x ∈ [ξ_*, ξ_* + X]`. -/
theorem cpre_lower : ∃ X e0 c0 : ℝ, 0 < X ∧ 0 < e0 ∧ 0 < c0 ∧
    ∀ (Cpre : ℝ → ℝ) (C δ c x : ℝ), C * (δ + c⁻¹) ≤ e0 → xiStar ≤ x → x ≤ xiStar + X →
      |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
        C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|) →
      c0 ≤ Cpre x :=
  cpre_lowerOf virasoroUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower.cpre_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower.B0ev_saddle_re_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_saddle_re_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower
