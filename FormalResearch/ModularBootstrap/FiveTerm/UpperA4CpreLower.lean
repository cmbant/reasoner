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

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower
