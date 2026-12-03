module

public import FormalResearch.ModularBootstrap.GeneralWeight.AssemblyChart
public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicCombined
public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicBoas

/-!
# Unconditional general-weight constant-term lower bound (`ctu:c0`, `pmix:liminf`)

Final wire-up feeding `generalWeight_mesoscopicCombined` (Step A7) and
`generalWeight_mesoscopicBoas` (Step A8) into `AssemblyChart` (`GeneralWeight/AssemblyChart.lean`)
to obtain the unconditional weak LP constant-term lower bound `generalWeight_T_weak_c0_lower`
for every `prob : FixedWeightProblem` with `1 ≤ prob.w`, and the unconditional mixture liminf
lower bound `pmix_liminf_unconditional` for every `M : MixtureData`.
-/

@[expose] public section

open Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- **Unconditional general-weight constant-term lower bound (`ctu:c0`, lower half)**:
for every `prob : FixedWeightProblem` with `1 ≤ prob.w`,
`∀ ε > 0, ∀ᶠ c in atTop, TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c`. -/
theorem generalWeight_T_weak_c0_lower (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c :=
  generalWeight_T_weak_c0_lower_of_combined_boas prob hw
    (generalWeight_mesoscopicCombined prob hw)
    (generalWeight_mesoscopicBoas prob hw)

/-- **Unconditional mixture constant-term lower bound (`pmix:liminf`)**:
for every `M : MixtureData`, letting `c0 i := c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)` and
`m0 := inf_i (c0 i - 12 * xiBar * M.r i)`, we have eventually `m0 - ε ≤ T_weak - TStar ≤ T_V - TStar`
and `m0 ≤ liminf (T_weak - TStar) ≤ liminf (T_V - TStar)`. -/
theorem pmix_liminf_unconditional (M : MixtureData) :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧ M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop) :=
  pmix_liminf_of_combined_boas M
    (fun i => generalWeight_mesoscopicCombined (M.Q i) (M.Q i).hw)
    (fun i => generalWeight_mesoscopicBoas (M.Q i) (M.Q i).hw)

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_T_weak_c0_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_T_weak_c0_lower

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pmix_liminf_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pmix_liminf_unconditional
