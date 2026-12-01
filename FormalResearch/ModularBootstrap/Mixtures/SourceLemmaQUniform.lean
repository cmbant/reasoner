module

public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQGap
public import FormalResearch.ModularBootstrap.Mixtures.SourceLemmaQ

/-!
# Lemma Q parts (1) and (3) for `CommonSource` at the full scale, uniform in the first level

Source port of `lemmaQ_general_part1At` / `lemmaQ_general_part3At` (`FixedWeightBand/LemmaQScale.lean`) for the
Clark-instance uniform proof (`genlower_two_src`).  For `CommonSource` the Lemma Q data at the full scale `r_1` already
does not depend on the first level `u₁` of the Clark pair, so no `b`-scale is needed:

* `lemmaQSrc_part1_uniform`: `δ_lobe ≤ C_gap e^{-κ c'}`, `δ_lobe < 1/2` and `Δ(A_{c'}(r_1)²) < T` for every weakly
  feasible test at `c' ≥ c_gap`, with constants depending on `C` and `Q` only (`deltaLobeSrc_gap_of_common`).
* Part (3) is the field `LemmaQSrcData.part3` (already stated at `chartAC r_1`, with no first-level dependence).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap FormalResearch.ModularBootstrap.Chart
  FormalResearch.ModularBootstrap.ConcreteBootstrap

/-- **Lemma Q part (1) for `CommonSource` at the full scale**, with constants independent of the Clark first level. -/
theorem lemmaQSrc_part1_uniform {C : CommonSource} (Q : LemmaQSrcData C) :
    ∃ c_gap C_gap κ_gap : ℝ, 0 < C_gap ∧ 0 < κ_gap ∧
      ∀ {c' T : ℝ} {g : ℝ → ℝ}, c_gap ≤ c' →
        C.src.IsWeaklyFeasible (c' / 12) T g →
          0 < C.src.cardyNorm (c' / 12) g ∧
          deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c') ∧
          deltaLobeSrc C.src Q.r_1 c' g < 1 / 2 ∧
          virasoroDeltaChart c' (Q.AC c' ^ 2) < T := by
  obtain ⟨c_gap, C_gap, κ_gap, -, -, -, -, hC, hκ, h⟩ :=
    deltaLobeSrc_gap_of_common C Q.D Q.hr1_pos Q.hr1_le
  exact ⟨c_gap, C_gap, κ_gap, hC, hκ, fun {c' T g} hc' hwf => h hc' hwf⟩


/-- **Lemma Q part (1) with vacuum slack**: for `c' ≥ c_gap` and slack tests with `η ≤ 1/4`, the same bounds as
`lemmaQSrc_part1_uniform` (`δ_lobe ≤ C_gap e^{-κ c'}`, `δ_lobe < 1/2`, `Δ(A_{c'}²) < T`). -/
theorem lemmaQSrc_part1_slack {C : CommonSource} (Q : LemmaQSrcData C) :
    ∃ c_gap C_gap κ_gap : ℝ, 0 < C_gap ∧ 0 < κ_gap ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ}, c_gap ≤ c' → η ≤ 1 / 4 →
        C.src.IsSlackFeasible (c' / 12) T η g →
          0 < C.src.cardyNorm (c' / 12) g ∧
          deltaLobeSrc C.src Q.r_1 c' g ≤ C_gap * Real.exp (-κ_gap * c') ∧
          deltaLobeSrc C.src Q.r_1 c' g < 1 / 2 ∧
          virasoroDeltaChart c' (Q.AC c' ^ 2) < T := by
  obtain ⟨c_gap, C_gap, κ_gap, -, -, -, -, hC, hκ, h⟩ :=
    deltaLobeSrc_gap_of_common_slack C Q.D Q.hr1_pos Q.hr1_le
  exact ⟨c_gap, C_gap, κ_gap, hC, hκ, fun {c' T η g} hc' hη hwf => h hc' hη hwf⟩

set_option maxHeartbeats 400000 in

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.lemmaQSrc_part1_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.lemmaQSrc_part1_uniform

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.lemmaQSrc_part1_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.lemmaQSrc_part1_slack


end FormalResearch.ModularBootstrap.Mixtures
