module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Sign
public import FormalResearch.ModularBootstrap.Spin.SpinZL6RangeII
public import FormalResearch.ModularBootstrap.Spin.SpinZL6LowUncovered

/-!
# SPIN-Z Part L: Theorem L.8 from the enclosure inputs

`spinnotes:L8` (`spinning_integer_liouville.tex`): `SpinZSlackL8` from `SpinZAuxEnclosure` and
`SpinZEnclosures` only. It composes Lemma L.6 (`spinZL6Localisation_of_lowE`, with the low-energy
input `L6LowE_holds`) with the L.8 sign facts (`spinZSlackL8_of_localisation`).
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Integrality.Lattice

/-- **Lemma L.6 (`spinnotes:L6`)**, the box localisation used by L.8, from `SpinZEnclosures`. -/
theorem spinZL6Localisation_holds (E' : SpinZEnclosures) : SpinZL6Localisation := by
  obtain ⟨K0, hK0, hLow⟩ := L6LowE_holds E'
  exact spinZL6Localisation_of_lowE E' ⟨K0, hK0, hLow K0 le_rfl⟩

/-- **Theorem L.8 (`spinnotes:L8`)**: the slack assertion `SpinZSlackL8` from the enclosure inputs. -/
theorem spinZSlackL8_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    SpinZSlackL8 :=
  spinZSlackL8_of_localisation E E' (spinZL6Localisation_holds E')

/-- The SPIN-Z lower bound `SpinZLowerBound` from the enclosure inputs (via `spinZLowerBound_of_slackL8`). -/
theorem spinZLowerBound_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    SpinZLowerBound :=
  spinZLowerBound_of_slackL8 (spinZSlackL8_of_enclosures E E')

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZLowerBound_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZLowerBound_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZL6Localisation_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZL6Localisation_holds

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZSlackL8_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZSlackL8_of_enclosures

end FormalResearch.ModularBootstrap.Spin.SpinZ
