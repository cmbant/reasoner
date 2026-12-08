module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.Mixtures.CrossingB
public import FormalResearch.ModularBootstrap.Mixtures.RampedUpper

/-!
# FIVE-U assembly A3: `c11_membership` from `E5` (`cts:upper-design` (3), `pmix_crossing_b`)

`E5` supplies, for each parameter set in the range of the shell, large `c'` and admissible `d`, the hypotheses of
`pmix_crossing_b` for the comb `h_0 = ℰ_δ B_D` and its Hankel transform: continuity, the decay `DecayBound c' C`
(weaker than `E5`'s `e^{-c'L-2πx}`, since `e^{-2πx} ≤ e^{-πx}`), and the strip continuation.  The Fourier-pair identity is
automatic (`fourier_radialLift_eq_hankelTransform`), and the floor of the Virasoro source is the trivial one
(`Q_0 = (1-q)^2`, `d_λ = 1`, as in `Mixtures/O1.lean`), valid at every charge `a ≥ max(S_0, 1)`.

* `virasoroFloorAt`: `FloorData srcVir` with `At (c/12)` for `c ≥ 12 max(2, 1)`;
* `a3_membership`: `E5 → UniformEst (fun _ _ P c d => g ∈ Ā)`, `g = upperTest srcVir (h0Vir P c d) c`;
* `c11_membership_of_e5`: the `c11_membership` field for a parameter set `P` in the range of `E5`.
-/

@[expose] public section

open Real Filter Topology Set Complex MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Upper.Membership

/-- Trivial floor `Q_0 = Q`, `d_λ = 1` for any fixed-weight crossing problem `prob : FixedWeightProblem`. -/
noncomputable def problemFloor (prob : FixedWeightProblem) : FloorData (ShiftSource.ofProblem prob) :=
  ⟨prob.m, prob.μ, prob.hμ, 1, one_pos⟩

/-- The trivial floor for `prob` holds at every charge `a ≥ max prob.totalShift 1`. -/
theorem problemFloor_at (prob : FixedWeightProblem) {a : ℝ} (ha : max prob.totalShift 1 ≤ a) :
    (problemFloor prob).At a :=
  { pos := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ha)
    shift := (ofProblem_shiftLE_iff prob).2 ((le_max_left _ _).trans ha)
    prob_shift := (le_max_left _ _).trans ha
    floor := fun _ _ => le_of_eq (by
      rw [show (problemFloor prob).d = 1 from rfl, one_mul, ofProblem_cardyV]; rfl) }

/-- **General-weight A3**: `E5Of D` gives membership `g ∈ Ā` of the upper test for `D.prob`,
uniformly in the shell of `E5Of D` (`cts:upper-design` (3), `ctu:upper-transfer`, `pmix_crossing_b`). -/
theorem a3_membershipOf (D : OuterStrip.UpperDatum) (h : OuterStrip.E5Of D) :
    UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12) (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c) := by
  refine UniformEst.imp h ⟨12 * max D.prob.totalShift 1, fun rs C P c d hc hS => ?_⟩
  obtain ⟨C0, -, -, hcont, hcont', hd, hd', H0, hH⟩ := hS
  have h1 : (1 : ℝ) ≤ max D.prob.totalShift 1 := le_max_right _ _
  have hc0 : 0 < c := by linarith
  have ha : max D.prob.totalShift 1 ≤ c / 12 := by linarith
  have hF := fourier_radialLift_eq_hankelTransform D.prob.hw (envProfile c (OuterStrip.h0Of D P c d))
  exact (pmix_crossing_b hc0 (problemFloor_at D.prob ha) hcont hcont' hd hd' hF hH).1

/-- The `c11_membership` field (`UpperMainInputs`) at general weight over `D : UpperDatum`. -/
theorem c11_membershipOf_of_shell (D : OuterStrip.UpperDatum)
    (hU : UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12) (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c)) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r0 → ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
        ∀ D0 : ℝ, 0 < D0 → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D0 * c ^ (-(4 / 3) : ℝ) * Real.log c →
            TestClass (OuterStrip.srcOf D) (c / 12) (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c) := by
  obtain ⟨r0, hr0, h⟩ := hU
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P0 hP0 P hP hPR D0 hD0 => ?_⟩
  obtain ⟨C, -, h⟩ := h P0 hP0
  exact h P hP hPR D0 hD0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.a3_membershipOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a3_membershipOf

/-- The floor of the Virasoro source: `Q_0 = (1 - q)^2`, `d_λ = 1`. -/
noncomputable def virasoroFloor : FloorData srcVir :=
  problemFloor virasoroProblem

/-- The floor holds at every charge `a ≥ 2`. -/
theorem virasoroFloor_at {a : ℝ} (ha : 2 ≤ a) : virasoroFloor.At a :=
  problemFloor_at virasoroProblem (by rw [virasoroProblem_totalShift]; exact max_le ha (by linarith))

/-- **A3**: `E5` gives membership `g ∈ Ā` of the upper test, uniformly in the shell of `E5`. -/
theorem a3_membership (h : E5) :
    UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c) := by
  refine UniformEst.imp h ⟨24, fun rs C P c d hc hS => ?_⟩
  obtain ⟨C0, -, -, hcont, hcont', hd, hd', H0, hH⟩ := hS
  have hc0 : 0 < c := by linarith
  have hF := fourier_radialLift_eq_hankelTransform srcVir.hw (envProfile c (h0Vir P c d))
  exact (pmix_crossing_b hc0 (virasoroFloor_at (by linarith)) hcont hcont' hd hd' hF hH).1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.a3_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a3_membership

/-- The `c11_membership` field (`UpperMainInputs`) at a parameter set `P` in the range of `E5`: unfolding the shell of
`a3_membership`.  (The shell's `∃ R` ranges are those of `E5`; the assembly chooses `P` once for all fields.) -/
theorem c11_membership_of_shell
    (hU : UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c)) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r0 → ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 →
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c) := by
  obtain ⟨r0, hr0, h⟩ := hU
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, h⟩ := h rs hrs hsr
  refine ⟨R, hR, fun P0 hP0 P hP hPR D hD => ?_⟩
  obtain ⟨C, -, h⟩ := h P0 hP0
  exact h P hP hPR D hD

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
