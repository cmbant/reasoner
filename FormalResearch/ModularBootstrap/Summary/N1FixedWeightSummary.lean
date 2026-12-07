module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperGWUncond
public import FormalResearch.ModularBootstrap.FiveTerm.IntMainFiveTerm
public import FormalResearch.ModularBootstrap.Crossing.MehlerOddMoment
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction
public import FormalResearch.ModularBootstrap.Duality.Primal.Attainment
public import FormalResearch.ModularBootstrap.LP.DerivLimit
public import FormalResearch.ModularBootstrap.Mixtures.HBTheorem
public import FormalResearch.ModularBootstrap.TwoLevel.TheoremTwoOne
public import FormalResearch.ModularBootstrap.TwoLevel.TwoLevelLower
public import FormalResearch.ModularBootstrap.TwoLevel.CorollaryTwoFourAllWeights
public import FormalResearch.ModularBootstrap.TwoLevel.WOneFiveClarkAll
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWInterface
public import FormalResearch.ModularBootstrap.Crossing.Setup

/-!
# `n1:T5` and `n1:T3`: the fixed-weight summary theorem, assembled from the existing declarations

Source: `CFT/modular_bootstrap/paper/n1_super_virasoro.tex`, Theorem 5 (`n1:T5`, summary for every fixed weight
`(w, Q)`) and Theorem 3 (`n1:T3`, the `𝒩 = 1` NS case, which is `n1:T5` at `(w, Q) = (1, (1 - q^{1/2})²)`).

`FixedWeightProblem` is the setting `(H_w)`: its fields are the axioms `vlo:W1`-`vlo:W4`, and `n1:L4`
(`n1SuperVirasoroProblem`, `virasoroProblem`, `WeightAxioms`) says every `(w, Q)` is such a problem.  The structure
`N1T5 prob` is the conjunction of the clauses of `n1:T5` as already-proved declarations; each field's type is
`type_of%` of the declaration named in the docstring, so the statement is that declaration's statement and cannot
drift from it.  `n1_T5 prob : N1T5 prob` holds for every `prob`, with no hypothesis, and `n1_T3` is `n1_T5` at
`n1SuperVirasoroProblem`.

Clauses.  Item (1), five-term gap and certification: `thm:fixed-weight-expansion` (`ctu_main_gw_uncond`),
`fw:FWC` (`theorem_fwC_unconditional`), `int:main` (`int_main_gap`, `int_main_five_term`), `int:obstr` (a)
(`int_obstr_a`).  Item (2), duality, Hermite-Biehler thresholds, Clark boundary: `ds:E` (`theorem_E_a`,
`theorem_E_b_compact`, `theorem_E_c_reserve`), `ds:primal` (`theorem_primal`), `ds:LP` (`ds_LP_i`, `ds_LP_ii`,
`ds_LP_iii`), `gt:hb` (`gt_hb_levels_fixedWeight`), `gt:2.1` (`concrete_two_level_theorem`), `gt:2.4`
(`corollary_two_four_all`), the Clark boundary (`wone_clark_two_level_boundary_all`), `se:3.2`
(`theorem_W1prime_two`), and the lower bound of `wone:genlower` (1) (`fixedWeightLowerBoundInput_of_problem`).

Not in `N1T5` (the label stays partial, see PLAN.md): the paper's `gt:hb` (1) also cites `rig:R` (the tip rates,
formalised only for the Airy level with `Att` a hypothesis), `sr:Sigma` for non-extremal measures and the exact first
atom of `sr:single-level`; `int:obstr` (b) is partial.  `gt_hb_levels_fixedWeight` is the clause of `gt:hb` that is
proved at every `FixedWeightProblem`.

Class: proved (a repackaging; every clause is proved elsewhere without hypotheses beyond its own arguments).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Summary

open FormalResearch.ModularBootstrap

/-- **`n1:T5`** (Theorem 5 of `n1_super_virasoro.tex`) as the conjunction of its clauses at one fixed-weight
problem; see the module docstring for the label of each field. -/
structure N1T5.{u, v} (prob : Crossing.FixedWeightProblem) : Prop where
  /-- `thm:fixed-weight-expansion`: the two-sided five-term expansion of `Δ_best`. -/
  five_term : type_of% (@FiveTerm.UpperGWUncond.ctu_main_gw_uncond prob)
  /-- `fw:FWC`: the crossing sum rule / admissible-spectrum bound. -/
  fwC : type_of% (@Crossing.theorem_fwC_unconditional.{u} prob)
  /-- `wone:genlower` (1), `vlo:J`: the lower bound `T_V ≥ T_* - C`. -/
  lower : type_of% (@FixedWeightBand.fixedWeightLowerBoundInput_of_problem prob)
  /-- `int:main`: the integer-degeneracy gap bound. -/
  int_gap : type_of% (@Integrality.int_main_gap prob)
  /-- `int:main`, `ctu:main`: the integer optimum has the same five-term expansion. -/
  int_five_term : type_of% (@FiveTerm.IntMainFiveTerm.int_main_five_term prob)
  /-- `int:obstr` (a). -/
  int_obstr : type_of% (@Integrality.int_obstr_a prob)
  /-- `ds:E` (a). -/
  duality_a : type_of% (@FixedWeight.theorem_E_a prob)
  /-- `ds:E` (b), compact `F`. -/
  duality_b : type_of% (@FixedWeight.theorem_E_b_compact prob)
  /-- `ds:E` (c), reserve. -/
  duality_c : type_of% (@FixedWeight.theorem_E_c_reserve prob)
  /-- `ds:primal`. -/
  primal : type_of% (@FixedWeight.theorem_primal prob)
  /-- `ds:LP` (i). -/
  lp_i : type_of% (@LP.ds_LP_i prob)
  /-- `ds:LP` (ii). -/
  lp_ii : type_of% (@LP.ds_LP_ii prob)
  /-- `ds:LP` (iii). -/
  lp_iii : type_of% (@LP.ds_LP_iii prob)
  /-- `gt:hb` at every strict Hermite-Biehler level (the clause proved at `FixedWeightProblem`). -/
  hb : type_of% (@Mixtures.gt_hb_levels_fixedWeight prob)
  /-- `gt:2.1`, the sharp Clark two-level boundary. -/
  clark_two_one : type_of% (@TwoLevel.concrete_two_level_theorem.{v} prob)
  /-- `gt:2.4` (aliases `gt:2.5`, `gt:2.6` are `theorem_two_five_all`, `theorem_two_six_all`). -/
  clark_two_four : type_of% (@TwoLevel.corollary_two_four_all prob)
  /-- The Clark two-level boundary and rigidity at every weight (`wone:clark`). -/
  clark_boundary : type_of% (@TwoLevel.wone_clark_two_level_boundary_all prob)
  /-- `se:3.2`, the moving-site lower bound. -/
  moving_site : type_of% (@TwoLevel.theorem_W1prime_two prob)

/-- **`n1:T5`**: every clause of `N1T5` holds at every fixed-weight problem `(w, Q)`, no hypothesis. -/
theorem n1_T5.{u, v} (prob : Crossing.FixedWeightProblem) : N1T5.{u, v} prob :=
  { five_term := FiveTerm.UpperGWUncond.ctu_main_gw_uncond prob
    fwC := Crossing.theorem_fwC_unconditional.{u} prob
    lower := FixedWeightBand.fixedWeightLowerBoundInput_of_problem prob
    int_gap := Integrality.int_main_gap prob
    int_five_term := FiveTerm.IntMainFiveTerm.int_main_five_term prob
    int_obstr := @Integrality.int_obstr_a prob
    duality_a := @FixedWeight.theorem_E_a prob
    duality_b := @FixedWeight.theorem_E_b_compact prob
    duality_c := @FixedWeight.theorem_E_c_reserve prob
    primal := @FixedWeight.theorem_primal prob
    lp_i := @LP.ds_LP_i prob
    lp_ii := @LP.ds_LP_ii prob
    lp_iii := @LP.ds_LP_iii prob
    hb := @Mixtures.gt_hb_levels_fixedWeight prob
    clark_two_one := @TwoLevel.concrete_two_level_theorem.{v} prob
    clark_two_four := @TwoLevel.corollary_two_four_all prob
    clark_boundary := @TwoLevel.wone_clark_two_level_boundary_all prob
    moving_site := @TwoLevel.theorem_W1prime_two prob }

/-- **`n1:T3`**: `n1:T5` at the `𝒩 = 1` NS problem, `(w, Q) = (1, (1 - q^{1/2})²)`. -/
theorem n1_T3.{u, v} : N1T5.{u, v} Crossing.n1SuperVirasoroProblem :=
  n1_T5.{u, v} Crossing.n1SuperVirasoroProblem

/-- info: 'FormalResearch.ModularBootstrap.Summary.n1_T5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms n1_T5

/-- info: 'FormalResearch.ModularBootstrap.Summary.n1_T3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms n1_T3

end FormalResearch.ModularBootstrap.Summary
