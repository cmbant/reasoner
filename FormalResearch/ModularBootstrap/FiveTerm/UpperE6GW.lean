module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Tail

/-!
# General-weight FIVE-U package E6, unconditional E5, and A3 membership (`cts:regII-2side`, `ctu:upper-transfer`)

Instantiates the general-weight Region-II floor and two-sided asymptotic `UpperE6.e6Of` at
`gwUpperDatum prob` for every `prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`,
`μ_l > 0`), discharges the real-axis Region-II tail `E5TailOf (gwUpperDatum prob)` via
`e5TailOf_of_e6Of`, and closes `E5` and `A3` (`TestClass`) unconditionally at general weight:

* `gw_e6`: unconditional `UpperE6.E6Of (gwUpperDatum prob)` (`cts:regII-fl`, `cts:regII-2side`,
  `ctu:upper-transfer` Region II);
* `gw_e5Tail`: unconditional `UpperDesign.E5TailOf (gwUpperDatum prob)` via `e5TailOf_of_e6Of`;
* `gw_e5`: unconditional `OuterStrip.E5Of (gwUpperDatum prob)` (`cts:upper-design` (3),
  `ctu:upper-transfer`);
* `gw_membership`: unconditional `A3` class membership
  `TestClass (ShiftSource.ofProblem prob) (c / 12) (upperTest ...)` (`cts:upper-design` (3),
  `ctu:upper-transfer`, `pmix_crossing_b`).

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

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW

/-! ### 1. General-weight headlines (`gw_e6`, `gw_e5Tail`, `gw_e5`, `gw_membership`) -/

/-- **Full `E6` at general fixed weight** (Lemma C12 (1), `cts:regII-fl`, `cts:regII-2side`,
`ctu:upper-transfer` Region II): `UpperE6.E6Of (gwUpperDatum prob)` holds unconditionally for
every `prob : FixedWeightProblem`. -/
theorem gw_e6 (prob : FixedWeightProblem) : UpperE6.E6Of (gwUpperDatum prob) :=
  UpperE6.e6Of (gwUpperDatum prob)

/-- **Unconditional real-axis Region-II tail `E5TailOf`** at general fixed weight
(`cts:regII-2side`, `cts:upper-design` (3), `ctu:upper-transfer`), discharged from `gw_e6 prob`. -/
theorem gw_e5Tail (prob : FixedWeightProblem) : E5TailOf (gwUpperDatum prob) :=
  e5TailOf_of_e6Of (gwUpperDatum prob) (gw_e6 prob)

/-- **Unconditional `E5` at general fixed weight** (Lemma C11 (3), `cts:upper-design` (3),
`ctu:upper-transfer`): decay, continuity, and strip continuation of `h_0` and `ĥ_0 = 𝓗_w h_0`
for every `prob : FixedWeightProblem`, combining `gw_e1`, `gw_e3`, and `gw_e6`. -/
theorem gw_e5 (prob : FixedWeightProblem) : E5Of (gwUpperDatum prob) :=
  e5Of_of_e6Of (gwUpperDatum prob) (gw_e6 prob)

/-- **Unconditional `A3` class membership at general fixed weight** (Lemma C11 (3),
`cts:upper-design` (3), `ctu:upper-transfer`, `pmix_crossing_b`):
`TestClass (ShiftSource.ofProblem prob) (c / 12) (upperTest ...)` for every
`prob : FixedWeightProblem`. -/
theorem gw_membership (prob : FixedWeightProblem) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem prob) (c / 12)
        (upperTest (ShiftSource.ofProblem prob) (h0Of (gwUpperDatum prob) P c d) c) :=
  membershipOf_of_e6Of (gwUpperDatum prob) (gw_e6 prob)

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E6`. -/
theorem probW2Q1_e6 : UpperE6.E6Of (gwUpperDatum probW2Q1) :=
  gw_e6 probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E5`. -/
theorem probW2Q1_e5 : E5Of (gwUpperDatum probW2Q1) :=
  gw_e5 probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `A3` membership. -/
theorem probW2Q1_membership :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem probW2Q1) (c / 12)
        (upperTest (ShiftSource.ofProblem probW2Q1) (h0Of (gwUpperDatum probW2Q1) P c d) c) :=
  gw_membership probW2Q1

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E6`. -/
theorem probFracMu_e6 : UpperE6.E6Of (gwUpperDatum probFracMu) :=
  gw_e6 probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E5`. -/
theorem probFracMu_e5 : E5Of (gwUpperDatum probFracMu) :=
  gw_e5 probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `A3` membership. -/
theorem probFracMu_membership :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem probFracMu) (c / 12)
        (upperTest (ShiftSource.ofProblem probFracMu) (h0Of (gwUpperDatum probFracMu) P c d) c) :=
  gw_membership probFracMu

/-! ### 3. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.gw_e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.gw_e5Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e5Tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.gw_e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.gw_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_membership

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.probW2Q1_e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.probW2Q1_e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.probW2Q1_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_membership

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.probFracMu_e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.probFracMu_e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW.probFracMu_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_membership

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW
