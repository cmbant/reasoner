module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Final

/-!
# General-weight FIVE-U packages E5, A3, and E9 (`cts:upper-design` (3), `cts:upper-vac`, `ctu:upper-transfer`)

Assembles the general-weight E5, A3, and E9 theorems for every `prob : FixedWeightProblem` (`w ≥ 1`,
`Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`) over `gwUpperDatum prob`, supplying `gw_e1 prob`
automatically:

* `gw_h0_edgeHankelHyp`: unconditional `EdgeHankelHyp` (`SD_H`, rate `2π`, constant `C δ^{-1/2}`) for
  `h0Of (gwUpperDatum prob)`;
* `gw_hhat_short_lobe_le`: unconditional radial `L¹` short-lobe exponential decay on all `t ≥ 0`
  (`|ĥ_0(t)| ≤ A c^w δ^{-1/2} e^{-κ_3 c}`);
* `gw_e5`: `E5Of (gwUpperDatum prob)` from the real-axis and Hankel Region-II tails (`E5TailOf`,
  `E5HatTailOf`);
* `gw_a3`: `TestClass (srcOf (gwUpperDatum prob)) (c/12) (upperTest ...)` from `E5Of (gwUpperDatum prob)`
  alone (`UpperA3.a3_membershipOf`);
* `gw_membership_of_tails`: direct composition `gw_a3 ∘ gw_e5`;
* `gw_e9`: `E9Of (gwUpperDatum prob)` (the fixed-gap lobe integral `∫_0^{t(ξ_*-r_*)} (|u| + |ĥ_0|) |V| dt ≤ C e^{-c/C}`)
  from `E2BandLogOf (gwUpperDatum prob)`, via the order-`(w - 1)` lowered-edge bound on `[c⁻¹, ξ_* - r_*]`
  and the radial `L¹` short-lobe bound on `[0, c⁻¹]` (TeX Step 3 `x_0 = c⁻¹` split, WP-U1(c)–(d)).

Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `p = 1`), `probW3Q1` (`w = 3, Q ≡ 1`, `p = 2`),
and `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.UpperE5
open FormalResearch.ModularBootstrap.FiveTerm.UpperE9

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. General-weight headlines (`gw_e5`, `gw_a3`, `gw_membership_of_tails`, `gw_e9`) -/

/-- Unconditional `EdgeHankelHyp` (`SD_H`, rate `2π`) for `h0Of (gwUpperDatum prob)`. -/
theorem gw_h0_edgeHankelHyp (prob : FixedWeightProblem) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 10 ∧ 0 < C ∧
      ∀ (P : UpperParams) (c d : ℝ), 0 < c →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
        (∀ k : ℕ, 2 ≤ k → |epsPrimeOf (gwUpperDatum prob) P c k| ≤ 1 / 8) →
        EdgeHankelHyp (h0Of (gwUpperDatum prob) P c d) (2 * π)
          (C * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2)) :=
  h0Of_edgeHankelHyp (gwUpperDatum prob)

/-- Unconditional radial `L¹` short-lobe exponential bound for `ĥ_0` at every fixed weight `w ≥ 1`
(`ctu:upper-transfer`, WP-U1(d)). -/
theorem gw_hhat_short_lobe_le (prob : FixedWeightProblem) :
    ∃ A κ3 δ0 : ℝ, 0 < A ∧ 0 < κ3 ∧ 0 < δ0 ∧
      ∀ (P : UpperParams) (c d : ℝ), 1 ≤ c →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ0 →
        |chi1Of (gwUpperDatum prob).toOuterTipDatum P.toCutoffParams c d -
            chiShOf (gwUpperDatum prob).toOuterStripDatum P.toCutoffParams c 1| +
          ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
            |chiTildeOf (gwUpperDatum prob).toOuterTipDatum P.toCutoffParams c (k : ℝ) -
              chiShOf (gwUpperDatum prob).toOuterStripDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 4 →
        (∀ k : ℕ, 2 ≤ k → |epsPrimeOf (gwUpperDatum prob) P c k| ≤ 1 / 8) →
        ∀ t : ℝ, 0 ≤ t →
          |hankelTransform prob.w (envProfile c (h0Of (gwUpperDatum prob) P c d)) t| ≤
            A * c ^ prob.w * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) * Real.exp (-(κ3 * c)) :=
  hhatOf_short_lobe_le (gwUpperDatum prob)

/-- **General-weight `E5`** (`cts:upper-design` (3), `ctu:upper-transfer`): decay, continuity, and
strip continuation of `h_0` and `ĥ_0 = 𝓗_w h_0` for every `prob : FixedWeightProblem`, given the
Region-II real and Hankel tails `E5TailOf` and `E5HatTailOf`. -/
theorem gw_e5 (prob : FixedWeightProblem)
    (ht : E5TailOf (gwUpperDatum prob)) (hh : E5HatTailOf (gwUpperDatum prob)) :
    E5Of (gwUpperDatum prob) :=
  e5Of (gwUpperDatum prob) (gw_e1 prob) ht hh

/-- **General-weight `A3`** (`cts:upper-design` (3), `ctu:upper-transfer`, `pmix_crossing_b`):
membership `g ∈ Ā` of the upper test from `E5Of (gwUpperDatum prob)` alone, for every
`prob : FixedWeightProblem`. -/
theorem gw_a3 (prob : FixedWeightProblem) (h5 : E5Of (gwUpperDatum prob)) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem prob) (c / 12)
        (upperTest (ShiftSource.ofProblem prob) (h0Of (gwUpperDatum prob) P c d) c) :=
  a3_membershipOf (gwUpperDatum prob) h5

/-- **General-weight `A3` from tails**: membership `g ∈ Ā` from `E5TailOf` and `E5HatTailOf`. -/
theorem gw_membership_of_tails (prob : FixedWeightProblem)
    (ht : E5TailOf (gwUpperDatum prob)) (hh : E5HatTailOf (gwUpperDatum prob)) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem prob) (c / 12)
        (upperTest (ShiftSource.ofProblem prob) (h0Of (gwUpperDatum prob) P c d) c) :=
  gw_a3 prob (gw_e5 prob ht hh)

/-- **General-weight `E9`** (`cts:upper-vac`, `ctu:upper-transfer`, WP-U1(c)–(d)):
fixed-gap lobe exponential bound `∫_0^{t(ξ_* - r_*)} (|u| + |ĥ_0|) |V| dt ≤ C e^{-c / C}` for every
`prob : FixedWeightProblem`, from `E2BandLogOf (gwUpperDatum prob)` (with `gw_e1 prob` supplied
automatically), using the order-`(w - 1)` lowered-edge bound on `[c⁻¹, ξ_* - r_*]` and the radial
`L¹` short-lobe bound on `[0, c⁻¹]`. -/
theorem gw_e9 (prob : FixedWeightProblem) (h2 : E2BandLogOf (gwUpperDatum prob)) :
    E9Of (gwUpperDatum prob) :=
  e9Of (gwUpperDatum prob) (gw_e1 prob) h2

/-! ### 2. Concrete exercises: `w = 2, Q ≡ 1` (`p = 1`), `w = 3, Q ≡ 1` (`p = 2`), and `μ = 1/8 < 1/4` -/

/-- Test problem `w = 3, Q ≡ 1` (`m = 0`, order `p = w - 1 = 2`). -/
def probW3Q1 : FixedWeightProblem where
  w := 3
  hw := by omega
  m := 0
  μ := Fin.elim0
  hμ := fun l => Fin.elim0 l

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): `E5`. -/
theorem probW2Q1_e5 (ht : E5TailOf (gwUpperDatum probW2Q1))
    (hh : E5HatTailOf (gwUpperDatum probW2Q1)) : E5Of (gwUpperDatum probW2Q1) :=
  gw_e5 probW2Q1 ht hh

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): `A3` membership from `E5`. -/
theorem probW2Q1_a3 (h5 : E5Of (gwUpperDatum probW2Q1)) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem probW2Q1) (c / 12)
        (upperTest (ShiftSource.ofProblem probW2Q1) (h0Of (gwUpperDatum probW2Q1) P c d) c) :=
  gw_a3 probW2Q1 h5

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): `E9` fixed-gap lobe with `x_0 = c⁻¹` split. -/
theorem probW2Q1_e9 (h2 : E2BandLogOf (gwUpperDatum probW2Q1)) :
    E9Of (gwUpperDatum probW2Q1) :=
  gw_e9 probW2Q1 h2

/-- Concrete check at `w = 2, Q ≡ 1`: unconditional `EdgeHankelHyp`. -/
theorem probW2Q1_edgeHankelHyp :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 10 ∧ 0 < C ∧
      ∀ (P : UpperParams) (c d : ℝ), 0 < c →
        0 < delta P.toCutoffParams c → delta P.toCutoffParams c < δ₀ →
        (∀ k : ℕ, 2 ≤ k → |epsPrimeOf (gwUpperDatum probW2Q1) P c k| ≤ 1 / 8) →
        EdgeHankelHyp (h0Of (gwUpperDatum probW2Q1) P c d) (2 * π)
          (C * (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2)) :=
  gw_h0_edgeHankelHyp probW2Q1

/-- Concrete check at `w = 3, Q ≡ 1` (`p = 2`): `E5`, `A3`, `E9`. -/
theorem probW3Q1_e5 (ht : E5TailOf (gwUpperDatum probW3Q1))
    (hh : E5HatTailOf (gwUpperDatum probW3Q1)) : E5Of (gwUpperDatum probW3Q1) :=
  gw_e5 probW3Q1 ht hh

theorem probW3Q1_a3 (h5 : E5Of (gwUpperDatum probW3Q1)) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem probW3Q1) (c / 12)
        (upperTest (ShiftSource.ofProblem probW3Q1) (h0Of (gwUpperDatum probW3Q1) P c d) c) :=
  gw_a3 probW3Q1 h5

theorem probW3Q1_e9 (h2 : E2BandLogOf (gwUpperDatum probW3Q1)) :
    E9Of (gwUpperDatum probW3Q1) :=
  gw_e9 probW3Q1 h2

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: `E5`, `A3`, `E9`. -/
theorem probFracMu_e5 (ht : E5TailOf (gwUpperDatum probFracMu))
    (hh : E5HatTailOf (gwUpperDatum probFracMu)) : E5Of (gwUpperDatum probFracMu) :=
  gw_e5 probFracMu ht hh

theorem probFracMu_a3 (h5 : E5Of (gwUpperDatum probFracMu)) :
    UniformEst fun _ _ P c d =>
      TestClass (ShiftSource.ofProblem probFracMu) (c / 12)
        (upperTest (ShiftSource.ofProblem probFracMu) (h0Of (gwUpperDatum probFracMu) P c d) c) :=
  gw_a3 probFracMu h5

theorem probFracMu_e9 (h2 : E2BandLogOf (gwUpperDatum probFracMu)) :
    E9Of (gwUpperDatum probFracMu) :=
  gw_e9 probFracMu h2

/-! ### 3. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_h0_edgeHankelHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_h0_edgeHankelHyp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_hhat_short_lobe_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_hhat_short_lobe_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_a3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_a3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_membership_of_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_membership_of_tails

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e9

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e5

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_a3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_a3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e9

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW3Q1_e9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW3Q1_e9

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_e9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e9

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
