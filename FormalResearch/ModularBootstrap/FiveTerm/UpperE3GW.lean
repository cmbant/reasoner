module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Final

/-!
# General-weight FIVE-U package E3 and E5-from-E6 reduction (`cts:SDV-upper`, `ctu:upper-transfer`)

Instantiates the unconditional general-weight Region-II descent `UpperE3.e3Of` at
`gwUpperDatum prob` for every `prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`,
`μ_l > 0`), and discharges the Hankel Region-II tail `E5HatTailOf (gwUpperDatum prob)` so that
`gw_e5_of_tail` and `gw_membership_of_tail` depend only on the real-axis tail `E5TailOf` (`E6`):

* `gw_e3`: unconditional `UpperE3.E3Of (gwUpperDatum prob)`;
* `gw_e5HatTail`: unconditional `UpperDesign.E5HatTailOf (gwUpperDatum prob)` via `e5HatTailOf_of_e3Of`;
* `gw_e5_of_tail`: `E5Of (gwUpperDatum prob)` from `E5TailOf (gwUpperDatum prob)` alone;
* `gw_membership_of_tail`: `TestClass (ShiftSource.ofProblem prob) (c/12) (upperTest ...)` from
  `E5TailOf (gwUpperDatum prob)` alone.

Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `p = 1`) and `probFracMu`
(`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. General-weight `E3`, `E5HatTailOf`, and `E5`/`A3` from `E5TailOf` alone -/

/-- **Full `E3` at general fixed weight** (`cts:SDV-upper`, `ctu:upper-transfer`, Lemma C11 (2)):
`UpperE3.E3Of (gwUpperDatum prob)` holds unconditionally for every `prob : FixedWeightProblem`. -/
theorem gw_e3 (prob : FixedWeightProblem) : UpperE3.E3Of (gwUpperDatum prob) :=
  UpperE3.e3Of (gwUpperDatum prob)

/-- **Unconditional Hankel Region-II tail `E5HatTailOf`** at general fixed weight
(`cts:SDV-upper`, `cts:upper-design` (3), `ctu:upper-transfer`), discharged from `gw_e3 prob`. -/
theorem gw_e5HatTail (prob : FixedWeightProblem) : E5HatTailOf (gwUpperDatum prob) :=
  e5HatTailOf_of_e3Of (gwUpperDatum prob) (gw_e3 prob)

/-- **General-weight `E5` from `E5TailOf` alone** (`cts:upper-design` (3), `ctu:upper-transfer`):
with `E5HatTailOf` discharged by `gw_e3`, `gw_e5_of_tail` needs only the real-axis tail `E5TailOf` (`E6`). -/
theorem gw_e5_of_tail (prob : FixedWeightProblem) (ht : E5TailOf (gwUpperDatum prob)) :
    E5Of (gwUpperDatum prob) :=
  e5Of_of_tail (gwUpperDatum prob) ht

/-- **General-weight `A3` membership from `E5TailOf` alone** (`cts:upper-design` (3), `ctu:upper-transfer`,
`pmix_crossing_b`): `TestClass (ShiftSource.ofProblem prob) (c/12) (upperTest ...)` needs only `E5TailOf` (`E6`). -/
theorem gw_membership_of_tail (prob : FixedWeightProblem) (ht : E5TailOf (gwUpperDatum prob)) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem prob) (c / 12)
        (upperTest (ShiftSource.ofProblem prob) (h0Of (gwUpperDatum prob) P c d) c) :=
  membershipOf_of_tail (gwUpperDatum prob) ht

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E3`. -/
theorem probW2Q1_e3 : UpperE3.E3Of (gwUpperDatum probW2Q1) :=
  gw_e3 probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E3`. -/
theorem probFracMu_e3 : UpperE3.E3Of (gwUpperDatum probFracMu) :=
  gw_e3 probFracMu

/-- Concrete check at `w = 2, Q ≡ 1`: `E5` from `E5TailOf` (`E6`) alone. -/
theorem probW2Q1_e5_of_tail (ht : E5TailOf (gwUpperDatum probW2Q1)) :
    E5Of (gwUpperDatum probW2Q1) :=
  gw_e5_of_tail probW2Q1 ht

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: `E5` from `E5TailOf` (`E6`) alone. -/
theorem probFracMu_e5_of_tail (ht : E5TailOf (gwUpperDatum probFracMu)) :
    E5Of (gwUpperDatum probFracMu) :=
  gw_e5_of_tail probFracMu ht

/-! ### 3. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e5HatTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e5HatTail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e5_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e5_of_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_membership_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_membership_of_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_e3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e5_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e5_of_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_e5_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e5_of_tail

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
