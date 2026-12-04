module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA2

/-!
# General-weight FIVE-U packages E4, A1, and A2 (`ctu:upper-transfer`, `cts:upper-design`, C11–C13)

Instantiates the general-weight Region-I secant Laplace-Airy representation `e4Of`, Region-II positivity
`UpperA1.c12_regionIIOf`, and first-site Taylor relation `UpperA2.c11_first_siteOf` at `gwUpperDatum prob`
for every `prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`):

* `gw_e4`: unconditional `E4Of (gwUpperDatum prob)` (`ctu:upper-transfer` Region I, Lemma C11 (2),
  `cts:regI-vdC`);
* `gw_a1`: unconditional Region-II positivity `0 ≤ upperTest (ShiftSource.ofProblem prob) (h0Of ...) c t`
  for `t ≥ (c / 3) * x_split^2` (`ctu:upper-transfer` Region II, Lemma C12 (2), `cts:regionII-floor`);
* `gw_a2`: unconditional first-site relation `τ(χ'_1) = (|a_1| + d)/β_tip c^{-2/3} - 3(-g_1 - δ/2)/(8√2) c^{-1}
  - (|a_1|/β_tip) γ_0 c^{-5/3} + O(c^{-2})` (`ctu:upper-transfer`, Lemma C11 (1), `cts:upper-design`,
  Lemma C10 (3), `eq:gp-first-site`).

Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `p = 1`) and `probFracMu`
(`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW

/-! ### 1. General-weight headlines (`gw_e4`, `gw_a1`, `gw_a2`) -/

/-- **Unconditional `E4` at general fixed weight** (`constant_term_universality.tex`, `ctu:upper-transfer`
Region I; `constant_term_slit_strip.tex`, Lemma C11 (2), `cts:regI-vdC`): Region-I secant Laplace-Airy
representation for every `prob : FixedWeightProblem`. -/
theorem gw_e4 (prob : FixedWeightProblem) : E4Of (gwUpperDatum prob) :=
  e4Of (gwUpperDatum prob)

/-- **Unconditional `A1` (Region-II positivity) at general fixed weight** (`constant_term_universality.tex`,
`ctu:upper-transfer` Region II; `constant_term_slit_strip.tex`, Lemma C12 (2), `cts:regionII-floor`):
`0 ≤ upperTest (ShiftSource.ofProblem prob) (h0Of (gwUpperDatum prob) P c d) c t` on
`t ≥ (c / 3) * (xsplitOf (gwUpperDatum prob).toOuterTipDatum P0 c) ^ 2` for every
`prob : FixedWeightProblem`. -/
theorem gw_a1 (prob : FixedWeightProblem) :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplitOf (gwUpperDatum prob).toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (ShiftSource.ofProblem prob) (h0Of (gwUpperDatum prob) P c d) c t :=
  UpperA1.c12_regionIIOf (gwUpperDatum prob)

/-- **Unconditional `A2` (first-site relation) at general fixed weight** (`constant_term_universality.tex`,
`ctu:upper-transfer`; `constant_term_slit_strip.tex`, Lemma C11 (1), `cts:upper-design`; Lemma C10 (3),
`eq:gp-first-site`): `τ(χ'_1)` expansion up to `O(c^{-2})` for every `prob : FixedWeightProblem`. -/
theorem gw_a2 (prob : FixedWeightProblem) (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
      ∀ d : ℝ, |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < chi1Of (gwUpperDatum prob).toOuterTipDatum P c d ∧
        |tauPhase (chi1Of (gwUpperDatum prob).toOuterTipDatum P c d) -
            ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
              3 * (-(gwUpperDatum prob).g1 - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
              |airyZero 1| / betaTip * (gwUpperDatum prob).gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ) :=
  UpperA2.c11_first_siteOf (gwUpperDatum prob).toOuterTipDatum P

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `E4`. -/
theorem probW2Q1_e4 : E4Of (gwUpperDatum probW2Q1) :=
  gw_e4 probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `A1` Region-II positivity. -/
theorem probW2Q1_a1 :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplitOf (gwUpperDatum probW2Q1).toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (ShiftSource.ofProblem probW2Q1) (h0Of (gwUpperDatum probW2Q1) P c d) c t :=
  gw_a1 probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`p = 1`): unconditional `A2` first-site relation. -/
theorem probW2Q1_a2 (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
      ∀ d : ℝ, |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < chi1Of (gwUpperDatum probW2Q1).toOuterTipDatum P c d ∧
        |tauPhase (chi1Of (gwUpperDatum probW2Q1).toOuterTipDatum P c d) -
            ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
              3 * (-(gwUpperDatum probW2Q1).g1 - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
              |airyZero 1| / betaTip * (gwUpperDatum probW2Q1).gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ) :=
  gw_a2 probW2Q1 P

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `E4`. -/
theorem probFracMu_e4 : E4Of (gwUpperDatum probFracMu) :=
  gw_e4 probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `A1` Region-II positivity. -/
theorem probFracMu_a1 :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplitOf (gwUpperDatum probFracMu).toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (ShiftSource.ofProblem probFracMu) (h0Of (gwUpperDatum probFracMu) P c d) c t :=
  gw_a1 probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional `A2` first-site relation. -/
theorem probFracMu_a2 (P : CutoffParams) :
    ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c →
      ∀ d : ℝ, |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < chi1Of (gwUpperDatum probFracMu).toOuterTipDatum P c d ∧
        |tauPhase (chi1Of (gwUpperDatum probFracMu).toOuterTipDatum P c d) -
            ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
              3 * (-(gwUpperDatum probFracMu).g1 - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
              |airyZero 1| / betaTip * (gwUpperDatum probFracMu).gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ) :=
  gw_a2 probFracMu P

/-! ### 3. Dependency checks on all headlines and concrete instances -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.gw_e4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.gw_a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_a1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.gw_a2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_a2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.probW2Q1_e4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.probW2Q1_a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_a1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.probW2Q1_a2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_a2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.probFracMu_e4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.probFracMu_a1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_a1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW.probFracMu_a2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_a2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE4A1A2GW
