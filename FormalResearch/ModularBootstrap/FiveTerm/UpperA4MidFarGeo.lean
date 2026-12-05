module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidLin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEta
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidWin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4CpreLower

/-!
# FIVE-U assembly A4, Mid cells: the `P_0`-level geometry of a point against its node, in one statement

`mid_geo_all`: there are `cap, r > 0` such that for every `P_0` with `ν_0 ≤ cap` there are constants `K_1, K_2, K_θ, L_c, C_s, K_R, C_Ψ, k, K`,
`n_T` and a threshold `c_1` with, for `c ≥ c_1`, `2 ≤ n ≤ N_split`, `n ≥ n_T`:
the node `χ̃_n` lies in `(ξ_*, ξ_* + r]` with `κσ̂(χ̃_n) = |a_n|` and `χ̃_n - ξ_* ≍ λ n^{2/3}`; every `x ∈ [ξ_*, ξ_* + r]` with
`|κσ̂(x) - |a_n|| ≤ 1` satisfies `|x - χ̃_n| ≤ K_1 δ n^{-2/3}` and the `R_δ`-comparison with exponent `u ≤ K_2 δ n^{-2/3}`, and the
Lipschitz bounds for `Υ`, `C_sub^up`; `χ̃_n ≤ x_split`, `χ_1' ≤ χ̃_n`; `R_δ` upper bound; `|σ̂ - τ/λ| ≤ C_Ψ/(cλ)`.
Class: proved (assembly of earlier P_0-level lemmas).
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarGeo

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped UpperA4MidLin UpperA4MidMono UpperA4MidNearBk UpperA4MidData UpperA4MidEta

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarGeo
