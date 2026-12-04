module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Cl7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final

/-!
# FIVE-U package E8, part 32: positivity of the heights on the cell range of clause (iii) (step C5.0)

`e8cl5pos : UniformEstBuf (fun _ _ _ P c _ => E8Cl5Pos P c)`: for `c` large (uniformly as in `E1`), `0 ≤ cosh(2π η_n) - 1`
for `n_0 < n ≤ 2 N_split`.  This is the clause `0 < coshm1 P c k` (`k ≥ 2`, the clip is inactive) of `E1` (`e1`; the middle band
by `e1MiddleBand`, the high band by `heights_high`), which makes `E8Cl5` monotone in `C` (`E8Cl5P_mono`).

Class: proved.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- **Height positivity on the cell range over `D : UpperDatum`.** -/
theorem e8cl5posOf (D : OuterStrip.UpperDatum) : UniformEstBuf fun _ _ _ P c _ => E8Cl5PosOf D P c := by
  obtain ⟨r0, hr0, hE⟩ := UpperE1.e1Of D
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hE rs hrs hrs'
  refine ⟨{ R with n0min := max R.n0min 2 }, hR, fun P0 hP0 => ?_⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0
  refine ⟨C, hC, fun P hPP hPR => ⟨0, le_rfl, fun D' hD => ?_⟩⟩
  have hn0 : 2 ≤ P.n0 := (le_max_right _ _).trans hPR.2.2
  have hPR' : R.ok P := ⟨hPR.1, hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  obtain ⟨c0, h⟩ := hP P hPP hPR' D' hD
  refine ⟨c0, fun c hc d hd n hn hn2 => ?_⟩
  have h9 := (h c hc d hd).2.2.2.2.2.2.2.2.1 n (by omega)
  exact h9.1.le

/-- **Height positivity on the cell range.** -/
theorem e8cl5pos : UniformEstBuf fun _ _ _ P c _ => E8Cl5Pos P c := by
  obtain ⟨r0, hr0, hE⟩ := UpperE1.e1
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hE rs hrs hrs'
  refine ⟨{ R with n0min := max R.n0min 2 }, hR, fun P0 hP0 => ?_⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0
  refine ⟨C, hC, fun P hPP hPR => ⟨0, le_rfl, fun D hD => ?_⟩⟩
  have hn0 : 2 ≤ P.n0 := (le_max_right _ _).trans hPR.2.2
  have hPR' : R.ok P := ⟨hPR.1, hPR.2.1, (le_max_left _ _).trans hPR.2.2⟩
  obtain ⟨c0, h⟩ := hP P hPP hPR' D hD
  refine ⟨c0, fun c hc d hd n hn hn2 => ?_⟩
  have h9 := (h c hc d hd).2.2.2.2.2.2.2.2.1 n (by omega)
  exact h9.1.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.e8cl5pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e8cl5pos

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
