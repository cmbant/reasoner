module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubRegOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8vi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Final

/-!
# General-weight FIVE-U packages `ECsubReg`, `E8vi`, and `E8` (`ctu:upper-transfer`, `ctu:Csub-wQ`, `ctu:tip-window`)

Instantiates the general-weight `C²` regularity of `C_sub^{up,(w,Q)}` near `ξ_*` (`ecsubRegOf`),
the tapered Airy product first-sample estimate (`UpperE8.e8viOf`), and the full seven-clause
tapered Airy product theorem (`UpperE8.e8Of`) at `gwUpperDatum prob` for every
`prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`):

* `gw_ecsubreg`: unconditional `ECsubRegOf (gwUpperDatum prob)` (`ctu:Csub`, `ctu:Csub-wQ`,
  `cts:regI-vdC`);
* `gw_e8vi`: unconditional `UpperE8.E8viOf (gwUpperDatum prob)` (`ctu:upper-transfer`,
  `cts:Wtip-vac`, `cts:upper-vac`);
* `gw_e8`: unconditional `UpperE8.E8Of (gwUpperDatum prob)` (`ctu:upper-transfer`,
  `ctu:tip-window`, Lemma C11 (4) / C11₀ `cts:tip-shared`, Lemma C13 (2) `cts:shifted-langer`).

Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `p = 1`) and `probFracMu`
(`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW

/-! ### 1. General-weight headlines (`gw_ecsubreg`, `gw_e8vi`, `gw_e8`) -/

/-- **Unconditional `ECsubReg` at general fixed weight** (`constant_term_universality.tex`,
`ctu:Csub`, `ctu:Csub-wQ`; `constant_term_slit_strip.tex`, `cts:regI-vdC`): `C²` regularity of
`(gwUpperDatum prob).CsubUp` on `[ξ_* - r₀, ξ_* + r₀]` with bounded zeroth, first, and second
derivatives, for every `prob : FixedWeightProblem`. -/
theorem gw_ecsubreg (prob : FixedWeightProblem) : ECsubRegOf (gwUpperDatum prob) :=
  ecsubRegOf (gwUpperDatum prob)

/-- **Unconditional `E8vi` at general fixed weight** (`constant_term_universality.tex`,
`ctu:upper-transfer`; `constant_term_slit_strip.tex`, `cts:Wtip-vac`, `cts:upper-vac`):
first-sample bound `|Re W_D^{tip,(w,Q)}(a_1; d)/Ai'(a_1)² + d| ≤ C |d| (λ + c⁻¹ log c)` for
every `prob : FixedWeightProblem`. -/
theorem gw_e8vi (prob : FixedWeightProblem) : UpperE8.E8viOf (gwUpperDatum prob) :=
  UpperE8.e8viOf (gwUpperDatum prob)

/-- **Unconditional `E8` at general fixed weight** (`constant_term_universality.tex`,
`ctu:upper-transfer`, `ctu:tip-window`; `constant_term_slit_strip.tex`, Lemma C11 (4),
Lemma C11₀ `cts:tip-shared`, Lemma C13 (2) `cts:shifted-langer`): all seven tapered Airy product
clauses (including the `C_5` pair-drift / `Π_n(0)` asymptotic, localized quadrature, and two-term
tail) for every `prob : FixedWeightProblem`. -/
theorem gw_e8 (prob : FixedWeightProblem) : UpperE8.E8Of (gwUpperDatum prob) :=
  UpperE8.e8Of (gwUpperDatum prob)

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `ECsubRegOf`. -/
theorem probW2Q1_ecsubreg : ECsubRegOf (gwUpperDatum probW2Q1) :=
  gw_ecsubreg probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E8viOf`. -/
theorem probW2Q1_e8vi : UpperE8.E8viOf (gwUpperDatum probW2Q1) :=
  gw_e8vi probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E8Of`. -/
theorem probW2Q1_e8 : UpperE8.E8Of (gwUpperDatum probW2Q1) :=
  gw_e8 probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `ECsubRegOf`. -/
theorem probFracMu_ecsubreg : ECsubRegOf (gwUpperDatum probFracMu) :=
  gw_ecsubreg probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E8viOf`. -/
theorem probFracMu_e8vi : UpperE8.E8viOf (gwUpperDatum probFracMu) :=
  gw_e8vi probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E8Of`. -/
theorem probFracMu_e8 : UpperE8.E8Of (gwUpperDatum probFracMu) :=
  gw_e8 probFracMu

/-! ### 3. Dependency checks on all headlines and concrete instances -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.gw_ecsubreg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_ecsubreg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.gw_e8vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e8vi

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.gw_e8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e8

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.probW2Q1_ecsubreg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_ecsubreg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.probW2Q1_e8vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e8vi

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.probW2Q1_e8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e8

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.probFracMu_ecsubreg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_ecsubreg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.probFracMu_e8vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e8vi

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW.probFracMu_e8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e8

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8GW
