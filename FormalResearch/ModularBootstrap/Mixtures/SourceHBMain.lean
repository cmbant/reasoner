module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBSlackMain

/-!
# Theorem `FT-L.FW` (`wone:ftlfw`) at a general strict Hermite--Biehler level, for `CommonSource`, zero vacuum slack

`ftlfw_hb_commonSource` is the `C_vac = 0` case of `ftlfw_hb_commonSource_slack` (`Mixtures/SourceHBSlackMain`): a
weakly feasible test is slack-feasible with `η = 0` (`IsWeaklyFeasible.toSlackZero`), and `0 · c'^{-1/3} = 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.Special FormalResearch.TwoEdgeBootstrap
open FormalResearch.ModularBootstrap.Chart FormalResearch.SignUncertainty

/-- **Theorem `FT-L.FW` (`wone:ftlfw`) at every strict Hermite--Biehler level `D : ShellHBData` for a common source
`C.src`, bounded offsets, zero vacuum slack** (the `CommonSource` analogue of `FoldTip.ftlfw_hb`): for `R_off ≥ 0`
there are `C_*`, `D_-` such that for `c' ≥ C_*` every weakly feasible test `g` of `C.src` at `(c'/12, T)` that is
nonnegative at points `t s`, `|t s - (ξ̄ c' - c_* c'^{1/3} s)| ≤ R_off`, of every prescribed site `s ∈ D.S.erase D.tm`,
satisfies `T ≥ ξ̄ c' + c_* |t_{m₀}| c'^{1/3} - D_-`.  For the slack form see `ftlfw_hb_commonSource_slack`. -/
theorem ftlfw_hb_commonSource (C : CommonSource) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c' : ℝ, C_star ≤ c' → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c' - cStar * c' ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      C.src.IsWeaklyFeasible (c' / 12) T g →
      xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) - D_minus ≤ T := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  obtain ⟨C_star, D_minus, h⟩ := ftlfw_hb_commonSource_slack C D (C_vac := 0) le_rfl hR_off
  refine ⟨max C_star Q.cQ, D_minus, fun c' hc' T g t ht hg => ?_⟩
  have ha : C.a₀ ≤ c' / 12 := Q.a0_le ((le_max_right _ _).trans hc')
  have hM : 0 < C.src.cardyNorm (c' / 12) g := cardyNorm_pos_of_nonzero_src C ha hg.1 hg.2.1
  exact h c' ((le_max_left _ _).trans hc') T g t ht (by rw [zero_mul]; exact hg.toSlackZero hM)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ftlfw_hb_commonSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ftlfw_hb_commonSource

end FormalResearch.ModularBootstrap.Mixtures
