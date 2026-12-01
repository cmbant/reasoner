module

public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapClarkMain
public import FormalResearch.ModularBootstrap.TwoLevel.A2StarCurve
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkTwoLevel
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem
public import FormalResearch.ModularBootstrap.Mixtures.SourceClarkUniform

/-!
# Theorem `W1'(2)`: the Two-Level Lower `O(1)` Bound at Every Fixed-Weight Problem

Source: `CFT/modular_bootstrap/paper/lower_o1_two_edge.tex`, Theorem `W1'` part (2) (`wone:genlower`), the case
`(P, Q) = (cos α, -sin α)`, `m₀ = 2`, of Theorem `FT-L.FW` (`wone:ftlfw`) with the prescribed level
`t₁ = ξ̄ c' + A₁ c'^{1/3} + r`, `|r| ≤ R_off`, and `virasoro_two_level.tex`, Theorem 2.1 (`gt:2.1`) for `A_2^*`.

* `theorem_W1prime_two`: for every fixed-weight problem `prob` (`(H_w)`, hence Virasoro, `N = 1`, `W_N`, ...),
  `R_off ≥ 0` and compact `J ⊂ (-∞, A_opt)` there are `c₂, D₂` such that for every `A₁ ∈ J`, `c' ≥ c₂`, and
  every weakly feasible `g` at `(c'/12, T₂)` (`g ≥ 0` on `[T₂, ∞)`) with `g(t₁) ≥ 0` at some
  `|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off` (`t₁` depends on `g`): `T₂ ≥ ξ̄ c' + A_2^*(A₁) c'^{1/3} - D₂`;
* `theorem_W1prime_two_fixed`: the fixed-`A₁` form.

Proof: Theorem FT-2E with fixed Hermite--Biehler data (`ft_twoEdge_lower_hb_explicit`) over the instance
`twoEdgeInstance_of_YVForClark` for `K = {-A/c_* : A ∈ J}`; the constants are uniform because the instance
parameters `P`, `W_top`, `C₁` are common to `K` and the remainder of FT-2E depends on `u_* = z₂(α(u₁))` only through
`|u_*| ≤ |a₂|`.
-/

@[expose] public section

open Filter Topology Set

namespace FormalResearch.ModularBootstrap.TwoLevel

open FormalResearch.Special FormalResearch.TwoEdgeBootstrap Crossing FormalResearch.ModularBootstrap.FoldTip
  FormalResearch.ModularBootstrap.FixedWeightBand FormalResearch.SignUncertainty

/-- **Theorem `W1'(2)`** (`wone:genlower`(2)), uniform for `A₁` in a compact subset of `(-∞, A_opt)`: the two-level
lower bound `T₂ ≥ ξ̄ c' + A_2^*(A₁) c'^{1/3} - D₂` for every weakly feasible `g` at `(c'/12, T₂)` that is nonnegative
at some `t₁` with `|t₁ - (ξ̄ c' + A₁ c'^{1/3})| ≤ R_off`. -/
theorem theorem_W1prime_two (prob : FixedWeightProblem) {R_off : ℝ} (hR_off : 0 ≤ R_off)
    {J : Set ℝ} (hJ : IsCompact J) (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c' : ℝ, c₂ ≤ c' → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      prob.IsWeaklyFeasible (c' / 12) T₂ g →
      xiBar * c' + A2star A₁ * c' ^ (1 / 3 : ℝ) - D₂ ≤ T₂ := by
  -- Re-derived from the `CommonSource` form (`genlower_two_src`) through the bridge
  -- `ofProblem_isWeaklyFeasible_iff`: `(CommonSource.ofProblem prob).src = ShiftSource.ofProblem prob`.
  obtain ⟨c₂, D₂, h⟩ := FormalResearch.ModularBootstrap.Mixtures.genlower_two_src
    (FormalResearch.ModularBootstrap.Mixtures.CommonSource.ofProblem prob) hR_off hJ hJsub
  refine ⟨c₂, D₂, fun A₁ hA₁ c' hc' T₂ g t₁ ht₁ hgt₁ hg => h A₁ hA₁ c' hc' T₂ g t₁ ht₁ hgt₁ ?_⟩
  exact (FormalResearch.ModularBootstrap.Mixtures.ofProblem_isWeaklyFeasible_iff prob).mpr hg

/-- The fixed-`A₁` form of `theorem_W1prime_two` (`wone:genlower`(2) as stated: constants depending on `A₁` and
`R_off`). -/
theorem theorem_W1prime_two_fixed (prob : FixedWeightProblem) {A₁ R_off : ℝ} (hA₁ : A₁ < Aopt)
    (hR_off : 0 ≤ R_off) :
    ∃ c₂ D₂ : ℝ, ∀ c' : ℝ, c₂ ≤ c' → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c' + A₁ * c' ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      prob.IsWeaklyFeasible (c' / 12) T₂ g →
      xiBar * c' + A2star A₁ * c' ^ (1 / 3 : ℝ) - D₂ ≤ T₂ := by
  -- Re-derived from the `CommonSource` form (`theorem_W1prime_two_fixed_src`) through the bridge
  -- `ofProblem_isWeaklyFeasible_iff`: `(CommonSource.ofProblem prob).src = ShiftSource.ofProblem prob`.
  obtain ⟨c₂, D₂, h⟩ := FormalResearch.ModularBootstrap.Mixtures.theorem_W1prime_two_fixed_src
    (FormalResearch.ModularBootstrap.Mixtures.CommonSource.ofProblem prob) hA₁ hR_off
  refine ⟨c₂, D₂, fun c' hc' T₂ g t₁ ht₁ hgt₁ hg => h c' hc' T₂ g t₁ ht₁ hgt₁ ?_⟩
  exact (FormalResearch.ModularBootstrap.Mixtures.ofProblem_isWeaklyFeasible_iff prob).mpr hg

end FormalResearch.ModularBootstrap.TwoLevel

/--
info: 'FormalResearch.ModularBootstrap.TwoLevel.theorem_W1prime_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.TwoLevel.theorem_W1prime_two

/--
info: 'FormalResearch.ModularBootstrap.TwoLevel.theorem_W1prime_two_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.TwoLevel.theorem_W1prime_two_fixed
