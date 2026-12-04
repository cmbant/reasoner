module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatumGW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6GW
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9GWUncond

/-!
# General-weight A5 band clause and vacuum-from-window reduction (`cts:upper-vac`, `ctu:main`)

Instantiates the A5 macroscopic comb band estimate (`UpperA5Band.c14_comb_band_ofOf`) and the
vacuum-from-window reduction (`UpperA5Assemble.c14_vacuum_of_windowOf`) at `gwUpperDatum prob` for
every fixed-weight problem `prob : FixedWeightProblem`, discharging `E1Of`, `E3Of`, `E5Of`, `E6Of`,
`E9Of`, and the outer datum `goutWA_outerDatum_g1OutWA`:

* `gw_c14_comb_band`: unconditional `C14BandOf (gwUpperDatum prob)` (`cts:upper-vac`,
  `ctu:upper-transfer`);
* `gw_c14_vacuum_of_window`: `C14VacuumOf (gwUpperDatum prob)` from `C14WindowOf (gwUpperDatum prob)`
  alone (`cts:upper-vac`, `ctu:main` Step 3).

Concretely exercised at `probW2Q1` (`w = 2, Q ≡ 1`, `c₀* > 0`) and `probFracMu`
(`w = 1, m = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce
open FormalResearch.ModularBootstrap.FiveTerm.UpperA5Band
open FormalResearch.ModularBootstrap.FiveTerm.UpperA5Assemble

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW

/-! ### 1. General-weight band clause and vacuum-from-window reduction -/

/-- **Unconditional general-weight C14 macroscopic comb band estimate** (`cts:upper-vac`,
`ctu:upper-transfer`): for every `prob : FixedWeightProblem`, `C14BandOf (gwUpperDatum prob)` holds
uniformly in the `UniformEstBuf` shell, discharging `E1Of`, `E5Of`, and `E6Of`. -/
theorem gw_c14_comb_band (prob : FixedWeightProblem) :
    UniformEstBuf fun rs _ C P c d => C14BandOf (gwUpperDatum prob) rs C P c d :=
  c14_comb_band_ofOf (gwUpperDatum prob) (gw_e1 prob) (UpperE6GW.gw_e5 prob) (UpperE6GW.gw_e6 prob)

/-- **General-weight C14 vacuum expansion from the signed window estimate** (`cts:upper-vac`,
`ctu:main` Step 3): for every `prob : FixedWeightProblem`, `C14VacuumOf (gwUpperDatum prob)`
follows from `C14WindowOf (gwUpperDatum prob)` alone, discharging `E1Of`, `E3Of`, `E5Of`, `E6Of`,
`E9Of`, and `goutWA_outerDatum_g1OutWA`. -/
theorem gw_c14_vacuum_of_window (prob : FixedWeightProblem)
    (hwin : UniformEstBuf fun rs _ C P c d => C14WindowOf (gwUpperDatum prob) rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf (gwUpperDatum prob) CV P c d :=
  c14_vacuum_of_windowOf (gwUpperDatum prob)
    (goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob))
    (gw_e1 prob) (gw_e3 prob) (UpperE6GW.gw_e5 prob) (UpperE6GW.gw_e6 prob)
    (UpperE9GW.gw_e9_uncond prob) hwin

/-! ### 2. Concrete exercises at `probW2Q1` (`w = 2, Q ≡ 1`) and `probFracMu` (`w = 1, m = 1, μ = 1/8`) -/

/-- Concrete check at `w = 2, Q ≡ 1` (`c₀* > 0`): unconditional C14 comb band estimate. -/
theorem probW2Q1_c14_comb_band :
    UniformEstBuf fun rs _ C P c d => C14BandOf (gwUpperDatum probW2Q1) rs C P c d :=
  gw_c14_comb_band probW2Q1

/-- Concrete check at `w = 2, Q ≡ 1` (`c₀* > 0`): C14 vacuum expansion from window estimate. -/
theorem probW2Q1_c14_vacuum_of_window
    (hwin : UniformEstBuf fun rs _ C P c d => C14WindowOf (gwUpperDatum probW2Q1) rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf (gwUpperDatum probW2Q1) CV P c d :=
  gw_c14_vacuum_of_window probW2Q1 hwin

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: unconditional C14 comb band estimate. -/
theorem probFracMu_c14_comb_band :
    UniformEstBuf fun rs _ C P c d => C14BandOf (gwUpperDatum probFracMu) rs C P c d :=
  gw_c14_comb_band probFracMu

/-- Concrete check at `w = 1, m = 1, μ = 1/8 < 1/4`: C14 vacuum expansion from window estimate. -/
theorem probFracMu_c14_vacuum_of_window
    (hwin : UniformEstBuf fun rs _ C P c d => C14WindowOf (gwUpperDatum probFracMu) rs C P c d) :
    UniformEstBuf fun _ _ CV P c d => C14VacuumOf (gwUpperDatum probFracMu) CV P c d :=
  gw_c14_vacuum_of_window probFracMu hwin

/-! ### 3. Dependency checks on all headlines -/

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW.gw_c14_comb_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_c14_comb_band

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW.gw_c14_vacuum_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_c14_vacuum_of_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW.probW2Q1_c14_comb_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_c14_comb_band

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW.probW2Q1_c14_vacuum_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_c14_vacuum_of_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW.probFracMu_c14_comb_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_c14_comb_band

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW.probFracMu_c14_vacuum_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_c14_vacuum_of_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5BandGW
