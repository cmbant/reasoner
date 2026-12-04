module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5A3E9GW

/-!
# General-weight `E9`, unconditional (`cts:upper-vac`, `ctu:upper-transfer`)

`E2Of D` (the general-weight `E2`, `UpperE2Final`) contains the band logarithm bound `E2BandLogOf D`
that `UpperE9Final.e9Of` consumes, so `gw_e9` holds with no hypothesis: `gw_e9_uncond`.
-/

@[expose] public section

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9GW

/-- `E2Of D` implies the band-log bound `E2BandLogOf D` (same `UniformEst` shell; the first bound
`‖Φ₁ b‖ ≤ C` of `E2Of` on `|Im b - 1/2| ≤ 1/16`). -/
theorem e2BandLogOf_of_e2Of (D : OuterStrip.UpperDatum) (h : UpperE2.E2Of D) :
    UpperE9.E2BandLogOf D := by
  obtain ⟨r0, hr0, hE⟩ := h
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hE rs hrs hsr
  refine ⟨R, hR, fun P0 hP0 => ?_⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0
  refine ⟨C, hC, fun P hPP hok Dd hDd => ?_⟩
  obtain ⟨c0, hc0⟩ := hP P hPP hok Dd hDd
  refine ⟨c0, fun c hc d hd => ?_⟩
  obtain ⟨L, -, hexp, -, -, hb, -⟩ := hc0 c hc d hd
  exact ⟨L, hexp, fun b hb' => (hb b hb').1⟩

/-- **General-weight `E9`, unconditional**: the fixed-gap lobe bound `E9Of (gwUpperDatum prob)` for every
`prob : FixedWeightProblem` (`cts:upper-vac`, `ctu:upper-transfer` Step 3), from `OuterStrip.gw_e2`. -/
theorem gw_e9_uncond (prob : FixedWeightProblem) : UpperE9.E9Of (OuterStrip.gwUpperDatum prob) :=
  OuterStrip.gw_e9 prob (e2BandLogOf_of_e2Of _ (OuterStrip.gw_e2 prob))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9GW.gw_e9_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e9_uncond

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9GW
