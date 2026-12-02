module

public import FormalResearch.ModularBootstrap.GeneralWeight.Assembly
public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart

/-!
# General-weight constant-term lower bound with chart discharged (`ctu:c0`, `pmix:liminf`, Steps A2 + A9)

Discharges the `LowerChart` hypothesis of `generalWeight_T_weak_c0_lower_of_inputs` and
`pmix_liminf_of_mesoscopic_inputs` (`GeneralWeight/Assembly.lean`) using `generalWeight_lowerChart_WA`
(`GeneralWeight/OuterPhaseChart.lean`), leaving only the two mesoscopic inputs
`MesoscopicCombinedInput` (Steps A4–A7) and `MesoscopicBoasInput` (Step A8) for the canonical
outer function `GoutWA prob.w (nullAmp prob)` and shifted Airy chart `(gwPhi, gwUhat)`.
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

/-- **Steps A1 + A2 + A3 + A9 (`generalWeight_T_weak_c0_lower_of_combined_boas`, `ctu:c0`)**:
with `hchart` discharged by `generalWeight_lowerChart_WA`, the weak LP constant-term lower bound
`∀ ε > 0, ∀ᶠ c in atTop, TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c` follows from
`MesoscopicCombinedInput` and `MesoscopicBoasInput` for `GoutWA prob.w (nullAmp prob)` and
`(gwPhi, gwUhat)`. -/
theorem generalWeight_T_weak_c0_lower_of_combined_boas (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    (hcomb : MesoscopicCombinedInput prob (GoutWA prob.w (nullAmp prob))
      (gwPhi prob.w hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w hw (jetAmplitude_nullAmp prob)))
    (hboas : MesoscopicBoasInput prob (GoutWA prob.w (nullAmp prob))
      (gwPhi prob.w hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w hw (jetAmplitude_nullAmp prob))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      TStar c + c0StarOf prob.w hw prob - ε ≤ prob.T_weak c :=
  generalWeight_T_weak_c0_lower_of_inputs prob hw (GoutWA prob.w (nullAmp prob))
    (gwC1_pos prob.w hw (jetAmplitude_nullAmp prob))
    (generalWeight_lowerChart_WA prob.w hw (jetAmplitude_nullAmp prob))
    hcomb hboas

/-- **`pmix:liminf` with per-component charts discharged**: discharges `hchart` in
`pmix_liminf_of_mesoscopic_inputs` via `generalWeight_lowerChart_WA`. -/
theorem pmix_liminf_of_combined_boas (M : MixtureData)
    (hcomb : ∀ i, MesoscopicCombinedInput (M.Q i) (GoutWA (M.Q i).w (nullAmp (M.Q i)))
      (gwPhi (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
      (gwUhat (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i))))
    (hboas : ∀ i, MesoscopicBoasInput (M.Q i) (GoutWA (M.Q i).w (nullAmp (M.Q i)))
      (gwPhi (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
      (gwUhat (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))) :
    let c0 : Fin M.s → ℝ := fun i => c0StarOf (M.Q i).w (M.Q i).hw (M.Q i)
    let m0 := Finset.univ.inf' ⟨⟨0, M.hs⟩, Finset.mem_univ _⟩ (fun i => c0 i - 12 * xiBar * M.r i)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      m0 - ε ≤ M.toSource.T_weak c - TStar c ∧ M.toSource.T_weak c - TStar c ≤ M.toSource.T_V c - TStar c) ∧
    (m0 ≤ Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ∧
      Filter.liminf (fun c : ℝ => M.toSource.T_weak c - TStar c) atTop ≤
        Filter.liminf (fun c : ℝ => M.toSource.T_V c - TStar c) atTop) :=
  pmix_liminf_of_mesoscopic_inputs M
    (fun i => GoutWA (M.Q i).w (nullAmp (M.Q i)))
    (fun i => gamma0WA (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
    (fun i => gwC1 (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
    (fun i => gwC1_pos (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
    (fun i => gwPhi (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
    (fun i => gwUhat (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
    (fun i => generalWeight_lowerChart_WA (M.Q i).w (M.Q i).hw (jetAmplitude_nullAmp (M.Q i)))
    hcomb hboas

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_T_weak_c0_lower_of_combined_boas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_T_weak_c0_lower_of_combined_boas

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.pmix_liminf_of_combined_boas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.pmix_liminf_of_combined_boas
