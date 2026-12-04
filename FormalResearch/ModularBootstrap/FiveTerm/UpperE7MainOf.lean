module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceL2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceTail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauCoreChart

/-!
# FIVE-W package U9, B3: `E7Of D` modulo the chart comparison `TauCoreChartOf D`

Over a datum `D : UpperDatum`, `Esm2Of D = pieceFKOf + pieceFTauOf + pieceFTailOf` (`pieceSplitOf`).  Three of the four inputs are proved
for every `D`: `pieceReg_FK_unconditionalOf` (Euler-Maclaurin for the smooth kernel), `pieceReg_tailOf` (window-product tail) and
`tauTailRegOf` (site and pair tails of `pieceFTauOf`).  The remaining input is the chart comparison `TauCoreChartOf D`
(`UpperE7TauCoreChart`: `pieceTauCoreOf - airyCoreEOf` is a `PieceRegOf`; the Airy half `pieceReg_airyCoreOf` is proved).  So
`e7Of_of_tauCoreChartOf D : TauCoreChartOf D → E7Of D`, the datum form of `e7_of_tauCoreChart`; the tip-kernel chart (B4) proves
`TauCoreChartOf D`.  Class: proved modulo `TauCoreChartOf D`.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **`E7Of D` modulo `TauCoreRegOf D`** (the datum form of `e7_of_tauCore`). -/
theorem e7Of_of_tauCoreOf (D : UpperDatum) (hC : TauCoreRegOf D) : E7Of D := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := pieceReg_FK_unconditionalOf D
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := pieceReg_tauOf D (tauTailRegOf D) hC
  obtain ⟨r₃, hr₃, ν₃, hν₃, H₃⟩ := pieceReg_tailOf D
  have hk : 0 < kTip / 10 := by have := kTip_pos; positivity
  refine e7Of_of_win D (min r₁ (min r₂ r₃)) (lt_min hr₁ (lt_min hr₂ hr₃))
    ⟨min ν₁ (min ν₂ (min ν₃ (kTip / 10))), lt_min hν₁ (lt_min hν₂ (lt_min hν₃ hk)), fun _ => 0,
      fun P hP _ _ Ce Cs hCs => ?_⟩
  have hP₁ : P.ν0 ≤ ν₁ := hP.trans (min_le_left _ _)
  have hP₂ : P.ν0 ≤ ν₂ := hP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP₃ : P.ν0 ≤ ν₃ := hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hPk : P.ν0 ≤ kTip / 10 := hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact esm2Win_of_regOf D hPk (esm2Reg_of_concreteOf D
    (H₁ _ (min_le_left _ _) P hP₁ Ce Cs hCs)
    (H₂ _ ((min_le_right _ _).trans (min_le_left _ _)) P hP₂ Ce Cs hCs)
    (H₃ _ ((min_le_right _ _).trans (min_le_right _ _)) P hP₃ Ce Cs hCs))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Of_of_tauCoreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Of_of_tauCoreOf

/-- **`E7Of D` modulo the chart comparison `TauCoreChartOf D`** (the datum form of `e7_of_tauCoreChart`).  This is the interface from the
tip-kernel chart (B4): `TauCoreChartOf D` is its only open input. -/
theorem e7Of_of_tauCoreChartOf (D : UpperDatum) (h : TauCoreChartOf D) : E7Of D :=
  e7Of_of_tauCoreOf D (tauCoreReg_of_chartOf D h)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7Of_of_tauCoreChartOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7Of_of_tauCoreChartOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
