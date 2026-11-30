module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingSeries
public import FormalResearch.ModularBootstrap.TwoLevel.IdealApprox

/-!
# PM-3A on a vague limit of design-carrying measures

`cardinal_series_pairing_of_vague`: the exact pairing of real cardinal series (`cardinal_series_pairing`) for a vague
limit `ν` of measures `μ_j` that carry the two-zero design tests (`DesignPropertyP μ twoZeroClass`), with
`twoZeroIdealApprox` and `idealIneq_of_approx` supplying the ideal inequality for every admissible datum.
No physical sequence enters: `μ` is any sequence of locally finite measures.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

/-- **PM-3A, first milestone** (`pmix:rigidity`(c), Steps 1-3 of the proof): `ν` a vague limit along `𝒰 ≤ atTop`
of locally bounded measures `μ_j` carrying the two-zero design tests, supported eventually in `(-∞, B]`
(hence `ν (Ioi B) = 0`). Then for all real `c, d ∈ ℓ²`: `f_c f_d ∈ L¹(ν)` and
`∫ f_c f_d dν = ⟪c, d⟫`, `f_c = Σ c_i k_i` the signed Airy cardinal series. -/
theorem cardinal_series_pairing_of_vague {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hbd : LocallyBounded μ) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {ν : Measure ℝ}
    [IsLocallyFiniteMeasure ν] (hν : IsVagueLimit 𝒰 μ ν) (hP : DesignPropertyP μ twoZeroClass) {B : ℝ}
    (hB : ∀ᶠ j in atTop, ∀ᵐ u ∂(μ j), u ≤ B) (hνB : ν (Ioi B) = 0)
    (c d : lp (fun _ : ℕ => ℝ) 2) :
    Integrable (fun u => airyCardinalSeriesR c u * airyCardinalSeriesR d u) ν ∧
      ∫ u, airyCardinalSeriesR c u * airyCardinalSeriesR d u ∂ν = inner ℝ c d :=
  cardinal_series_pairing hνB
    (fun δ hδ => idealIneq_of_approx hbd h𝒰 hν hP hB (twoZeroIdealApprox δ hδ).some) c d

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.cardinal_series_pairing_of_vague' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cardinal_series_pairing_of_vague

end FormalResearch.ModularBootstrap.Rigidity
