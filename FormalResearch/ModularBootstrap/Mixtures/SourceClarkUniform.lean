module

public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkUniformSlack

/-!
# The uniform two-edge bound for `CommonSource`, zero vacuum slack (item (d) of `genlower_two_src`)

`genlower_two_src` is the `C_vac = 0` case of `genlower_two_src_slack` (`Mixtures/SourceClarkUniformSlack`): a weakly
feasible test is slack-feasible with `η = 0` (`IsWeaklyFeasible.toSlackZero`), and `0 · c'^{-1/3} = 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing PoissonJensen TipFront
  ConcreteBootstrap FixedWeightTip FormalResearch.SignUncertainty TwoLevel FixedWeightBand FoldTip
  FormalResearch.ModularBootstrap.Chart FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Chart

/-- **`wone:genlower`(2)` for a `CommonSource`, uniform for `A₁` in a compact `J ⊂ (-∞, A_opt)`, zero vacuum slack**
(`genlower_two_src`): there are `c₂, D₂` such that for `A₁ ∈ J`, `c' ≥ c₂`, every `t₁` with
`|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off`, `g(t₁) ≥ 0`, and every weakly feasible `g` of `C.src` at `(c'/12, T₂)`:
`T₂ ≥ ξ̄ c' + A_2^*(A₁) c'^{1/3} - D₂`. -/
theorem genlower_two_src (C : CommonSource) {R_off : ℝ} (hR_off : 0 ≤ R_off)
    {J : Set ℝ} (hJ : IsCompact J) (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c' : ℝ, c₂ ≤ c' → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      C.src.IsWeaklyFeasible (c' / 12) T₂ g →
      xiBar * c' + A2star A₁ * c' ^ (1 / 3 : ℝ) - D₂ ≤ T₂ := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  obtain ⟨c₂, D₂, h⟩ := genlower_two_src_slack C (C_vac := 0) le_rfl hR_off hJ hJsub
  refine ⟨max c₂ Q.cQ, D₂, fun A₁ hA₁ c' hc' T₂ g t₁ ht₁ hgt₁ hg => ?_⟩
  have hc₂ : c₂ ≤ c' := (le_max_left _ _).trans hc'
  have ha : C.a₀ ≤ c' / 12 := Q.a0_le ((le_max_right _ _).trans hc')
  have hM : 0 < C.src.cardyNorm (c' / 12) g := cardyNorm_pos_of_nonzero_src C ha hg.1 hg.2.1
  exact h A₁ hA₁ c' hc₂ T₂ g t₁ ht₁ hgt₁ (by rw [zero_mul]; exact hg.toSlackZero hM)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.genlower_two_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.genlower_two_src

end FormalResearch.ModularBootstrap.Mixtures
