module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Complete

/-!
# General-weight FIVE-U package E7: the shifted Langer identity (`cts:shifted-langer`, `ctu:tip-kernel`)

Instantiates `UpperE7.e7Of` (Lemma C13 (1): the reference-vacuum expansion `E7Of D` on the shifted Langer window, from the tip-kernel chart
`TauCoreChartOf D`) at `gwUpperDatum prob` for every `prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`,
`μ_l > 0`):

* `gw_e7`: unconditional `UpperE7.E7Of (gwUpperDatum prob)` (`cts:shifted-langer`, `ctu:tip-kernel` (1), `ctu:upper-transfer`).

Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `p = 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW

/-! ### 1. General-weight headline (`gw_e7`) -/

/-- **Unconditional `E7` at general fixed weight** (Lemma C13 (1), `constant_term_slit_strip.tex` `cts:shifted-langer`;
`constant_term_universality.tex` `ctu:tip-kernel` (1), `ctu:upper-transfer`): the reference-vacuum expansion of the shifted Langer window,
`UpperE7.E7Of (gwUpperDatum prob)`, for every `prob : FixedWeightProblem`.  The statement `E7Of D` is stated over the datum alone (no thermal
datum `T`). -/
theorem gw_e7 (prob : FixedWeightProblem) : UpperE7.E7Of (gwUpperDatum prob) :=
  UpperE7.e7Of (gwUpperDatum prob)

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E7`. -/
theorem probW2Q1_e7 : UpperE7.E7Of (gwUpperDatum probW2Q1) :=
  gw_e7 probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E7`. -/
theorem probFracMu_e7 : UpperE7.E7Of (gwUpperDatum probFracMu) :=
  gw_e7 probFracMu

/-! ### 3. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW.gw_e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e7

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW.probW2Q1_e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e7

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW.probFracMu_e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e7

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7GW
