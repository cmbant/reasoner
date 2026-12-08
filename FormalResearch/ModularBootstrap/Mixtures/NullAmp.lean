module

public import FormalResearch.ModularBootstrap.Crossing.SumRule

/-!
# The product amplitude `x ↦ Q(e^{-4πx})` of a fixed-weight problem

Split from `Mixtures/PmixJets` so that `GeneralWeight/LeadingCardyHankel` (and hence the `FiveTerm`
Cardy expansions `ctu_weight_signed`) no longer import the `Mixtures` source chain.
-/

@[expose] public section

open Real
open FormalResearch.ModularBootstrap.Crossing

namespace FormalResearch.ModularBootstrap.Mixtures

/-- The product amplitude `x ↦ Q(e^{-4πx})` attached to a `FixedWeightProblem`. -/
noncomputable def nullAmp (prob : FixedWeightProblem) (x : ℝ) : ℝ :=
  prob.nullPoly (Real.exp (-4 * π * x))

lemma nullAmp_eq_prod (prob : FixedWeightProblem) (x : ℝ) :
    nullAmp prob x = ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) := by
  unfold nullAmp FixedWeightProblem.nullPoly
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Real.exp_mul]
  congr 2; ring

end FormalResearch.ModularBootstrap.Mixtures
