module

public import FormalResearch.ModularBootstrap.FoldTip.InstancesAllWeightsUnconditional
public import FormalResearch.ModularBootstrap.Duality.Primal.Attainment

/-!
# Corollary E1 with atomicity (`dual_spectrum.tex`, `ds:E1`)

`ds:E1` states, for every fixed `(w, Q)`, a locally finite atomic crossing measure `ν_*(c̃)` with
gap exactly `T_V(c̃) = T_*(c̃) + O(1)`, i.e. `Δ_1 = Δ_best`. The gap part is
`FoldTip.corollary_E1_all`; the atomicity is the `F = ∅` case of `FixedWeight.theorem_primal`
(`ds:primal`(c): every crossing measure on `X_{T_F} = [T_V, ∞)` is carried by a locally finite set
and has an atom at `T_F = T_V`).

* `ds_E1`: both clauses together, unconditionally, at every fixed weight `(w, Q)`.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight

/-- **Corollary E1 (`ds:E1`) with atomicity, at every fixed weight `(w, Q)`, unconditionally.**
For all sufficiently large `c̃`: `0 < T_V(c̃)`, `|T_V(c̃) - T_*(c̃)| ≤ C`,
`|Δ_best(c̃) - (c̃/Λ_V + A_opt c̃^{1/3})| ≤ C`, and there is a crossing measure `ν_*` with gap
`min supp ν_* = T_V(c̃)`, attaining `Δ_best(c̃)`, which is locally finite atomic with a strictly
positive atom at `T_V(c̃)`. The sequence clause is that of `corollary_E1_all`. -/
theorem ds_E1 (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (12 * prob.totalShift) ≤ c₀ ∧ 0 ≤ C ∧
      (∀ {cTilde : ℝ}, c₀ ≤ cTilde →
        0 < prob.T_V cTilde ∧
        |prob.T_V cTilde - TStar cTilde| ≤ C ∧
        |prob.Delta_best cTilde - (cTilde / lambdaV + Aopt * cTilde ^ ((1 : ℝ) / 3))| ≤ C ∧
        ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
          meas.ν (Set.Iio (prob.T_V cTilde)) = 0 ∧
          (∀ ε : ℝ, 0 < ε → 0 < meas.ν (Set.Iio (prob.T_V cTilde + ε))) ∧
          prob.Delta_best cTilde = cTilde / 12 + prob.T_V cTilde ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Set.Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {prob.T_V cTilde}) ∧
      (∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop →
        Tendsto (fun j => (prob.T_V (cSeq j) - TStar (cSeq j)) / (cSeq j) ^ ((1 : ℝ) / 3))
          atTop (𝓝 0)) := by
  obtain ⟨c₀, C, hc₀, hC, hmain, hseq⟩ := FoldTip.corollary_E1_all prob
  refine ⟨c₀, C, hc₀, hC, fun {cTilde} hc => ?_, hseq⟩
  have hc_pos : 0 < cTilde := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hc₀.trans hc))
  have hshift : 12 * prob.totalShift ≤ cTilde := (le_max_right _ _).trans (hc₀.trans hc)
  obtain ⟨h1, h2, h3, meas, h4, h5, h6⟩ := hmain hc
  obtain ⟨-, -, -, hatom, -⟩ :=
    (theorem_primal (prob := prob) hc_pos hshift (F := ∅) isCompact_empty (empty_subset _)).2
  have hT : constrainedThreshold prob cTilde ∅ = prob.T_V cTilde :=
    constrainedThreshold_empty prob cTilde
  have hν : meas.ν (∅ ∪ Ici (constrainedThreshold prob cTilde ∅))ᶜ = 0 := by
    rw [hT, empty_union, compl_Ici]
    exact h4
  obtain ⟨⟨Z, hZ, hZν⟩, hpos⟩ := hatom meas hν
  rw [hT] at hpos
  exact ⟨h1, h2, h3, meas, h4, h5, h6, ⟨Z, hZ, hZν⟩, hpos⟩

/-- info: 'FormalResearch.ModularBootstrap.Duality.ds_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ds_E1

end FormalResearch.ModularBootstrap.Duality
