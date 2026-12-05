module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4

/-!
# General-weight FIVE-U package A4: Region I positivity with the lower bound `nmin` (`cts:shifted-langer`, `ctu:main`)

Instantiates `UpperFinalA4.a4NOf` (Lemma C13 (3): the `t`-window of `c13_regionI` with the lower bound `nmin` for `n_0^*`,
the shape `A4ConclN` of the Virasoro top statement, over the datum) at `gwUpperDatum prob` for every
`prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`):

* `gw_a4`: unconditional `UpperFinalA4.A4ConclNOf (gwUpperDatum prob)` (`cts:shifted-langer`, `ctu:main`).

Its inputs are unconditional on the datum: `E7` is `UpperE7.e7Of` (`gw_e7`), `E4`, `E1`, `E8` enter through their `Of` forms.
Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `p = 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4GW

/-! ### 1. General-weight headline (`gw_a4`) -/

/-- **Region I positivity with a lower bound on `n_0`, at general fixed weight** (Lemma C13 (3), `constant_term_slit_strip.tex`
`cts:shifted-langer`; `constant_term_universality.tex` `ctu:main`): the `c13_regionI` shape `A4ConclNOf (gwUpperDatum prob)` for every
`prob : FixedWeightProblem`, with no hypotheses. -/
theorem gw_a4 (prob : FixedWeightProblem) : UpperFinalA4.A4ConclNOf (gwUpperDatum prob) :=
  UpperFinalA4.a4NOf (gwUpperDatum prob)

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): Region I positivity with the lower bound `nmin`. -/
theorem probW2Q1_a4 : UpperFinalA4.A4ConclNOf (gwUpperDatum probW2Q1) :=
  gw_a4 probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: Region I positivity with the lower bound `nmin`. -/
theorem probFracMu_a4 : UpperFinalA4.A4ConclNOf (gwUpperDatum probFracMu) :=
  gw_a4 probFracMu

/-! ### 3. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4GW.gw_a4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_a4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4GW.probW2Q1_a4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_a4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4GW.probFracMu_a4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_a4

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4GW
