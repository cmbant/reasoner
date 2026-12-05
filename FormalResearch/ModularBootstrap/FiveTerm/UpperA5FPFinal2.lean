module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowOf

/-! # A5 step (6): `c14_window` and `c14_vacuum` with the finite-part statement discharged

`UpperA5FPFinal.finitePartWindow` proves `FinitePartWindow τ0 a0` for all `τ0 > 0`, `a0 ≥ 1`, so the conditional theorems `c14_window_of` and `c14_vacuum_of`
hold with `hfp` removed; the remaining hypotheses are the Virasoro E-contracts. The general-weight counterparts are `UpperA5WindowGW.gw_c14_window` and
`gw_c14_vacuum`, which have no hypotheses.  Class: proved given the E-contracts. -/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal2

open UpperDesign UpperA5WinFP UpperA5WindowSiteModel UpperA5WindowPhysical UpperA5HatAssembly UpperA5Reduce OuterStrip
  FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.Upper.Comb

theorem c14_window (h : E4cAll) (h4b : E4b) (h4bL : E4bLobe) (h4 : E4) (h5 : E5) (hτ : ETauReg) (hcs : ECsubReg)
    (h7 : E7) (h8 : E8) (h8vi : E8vi) (h10 : E10) :
    UniformEstBuf fun rs _ C P c d => C14Window rs C P c d :=
  UpperA5WindowOf.c14_window_of h h4b h4bL h4 h5 hτ hcs h7 h8 h8vi h10
    (fun τ0 a0 h0 h1 => UpperA5FPFinal.finitePartWindow τ0 a0 h0 h1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal2.c14_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_window

theorem c14_vacuum (h1 : E1) (h3 : E3) (h4 : E4) (h4b : E4b) (h4bL : E4bLobe) (h4cA : E4cAll) (h5 : E5)
    (h6 : E6) (h7 : E7) (h8 : E8) (h8vi : E8vi) (h9 : E9) (h10 : E10) (hτ : ETauReg) (hcs : ECsubReg) :
    UniformEstBuf fun _ _ CV P c d => UpperA5Assemble.C14Vacuum CV P c d :=
  UpperA5WindowOf.c14_vacuum_of h1 h3 h4 h4b h4bL h4cA h5 h6 h7 h8 h8vi h9 h10 hτ hcs
    (fun τ0 a0 h0 h1 => UpperA5FPFinal.finitePartWindow τ0 a0 h0 h1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal2.c14_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_vacuum

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal2
