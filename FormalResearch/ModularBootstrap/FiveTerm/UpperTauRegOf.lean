module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperTauReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# `ETauRegOf D` from `E1Of D` (FIVE-W, package U9-B0; `cts:regI-vdC`, C14 (d))

`UpperTauReg.etauRegFor_of_split` proves `ETauReg` for any split-point function from the two `E1` clauses at `χ^sh_N`, `χ̃_N`.  Over a datum
`D : UpperDatum` the split point is `xsplitOf D.toOuterTipDatum` and the clauses are those of `E1Of D`.  Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **`ETauRegOf D`: two-sided bound and regularity of `τ_reg(a(x))` on the window over `D : UpperDatum`** (`cts:regI-vdC`, C14 (d)).
Exactly `ETauReg` (`UpperEstimatesA5`) with the window `[x_-, x_split]` taken to the split point `xsplitOf D.toOuterTipDatum` of `D`:
for `x ∈ [ξ_* - r_*, x_split^{(D)}]`, `δ/C ≤ σ_δ(a(x)) ≤ Cδ`, `x ↦ τ_reg(a(x))` is `C²` on the window and
`|∂_x^j τ_reg| ≤ C c'^{-2/3} log c'`, `j = 1, 2` (`derivWithin`/`iteratedDerivWithin` on the closed window).  The geometry `σ_δ`, `a(x)`,
`τ_reg` is `(w, Q)`-free, so `D` enters only through the split point. -/
def ETauRegOf (D : OuterStrip.UpperDatum) : Prop := ETauRegFor (UpperE1.xsplitOf D.toOuterTipDatum)

/-- **`E1Of D` gives the split clauses** for `xsplitOf D.toOuterTipDatum`. -/
theorem e1split_of_E1Of (D : OuterStrip.UpperDatum) (h : UpperE1.E1Of D) :
    UniformEst fun _ C P c _d => E1SplitS D.toOuterStripDatum (UpperE1.xsplitOf D.toOuterTipDatum) C P c :=
  UniformEst.imp h ⟨0, fun _ C P c d _ hS => by
    obtain ⟨hA, -, -, -, hE, -, -, -, -, -, -, -⟩ := hS
    intro hN
    exact ⟨(hA _ hN).1, (hE _ hN (by
      have : (Nsplit P.toCutoffParams c : ℝ) ≤ 2 * (Nsplit P.toCutoffParams c : ℝ) := by linarith
      exact this)).1⟩⟩

/-- **`ETauRegOf D` from `E1Of D`.**  Class: proved (input: `E1Of D`). -/
theorem etauRegOf_of_E1Of (D : OuterStrip.UpperDatum) (h1 : UpperE1.E1Of D) : ETauRegOf D :=
  etauRegFor_of_split D.toOuterStripDatum _ (e1split_of_E1Of D h1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.etauRegOf_of_E1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etauRegOf_of_E1Of

end FormalResearch.ModularBootstrap.FiveTerm
