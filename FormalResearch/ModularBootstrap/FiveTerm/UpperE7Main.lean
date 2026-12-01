module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceL2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceTail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauCoreChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartNodeLoc

/-!
# FIVE-U package E7: `E7` modulo the comparison core `TauCoreReg`

E7.6 is the regularity of `Esm2 = pieceFK + pieceFTau + pieceFTail` (`UpperE7PieceDefs.pieceSplit`).  Three of the four
inputs are proved: `pieceReg_FK_unconditional`, `pieceReg_tail`, and `tauTailReg` (the tail half of `pieceFTau`); the
remaining input is `TauCoreReg` (`UpperE7PieceTau`, the lobe/continuum versus Airy comparison, `ctu:tip-kernel` (1)).
`e7_of_tauCore` chains them through `esm2Reg_of_concrete`, `esm2Win_of_reg` and `e7_of_win`; `a4_of_tauCore` then gives
the Region I conclusion of A4.  `TauCoreReg` itself reduces to the chart comparison `TauCoreChart`
(`UpperE7TauCoreChart.tauCoreReg_of_chart`; the Airy half is proved), giving `e7_of_tauCoreChart`.
`TauCoreChart` in turn follows from `TauChartKernel` and `TauChartCont` (`e7_of_kernel_cont`).
`TauChartKernel` is proved (`tauChartKernel_reg`), so `e7_of_cont`, `a4_of_cont` need only `TauChartCont`.
Class: proved modulo `TauChartCont`; `TauChartCont` is proved in `UpperE7TauChartContProof`, and `UpperE7Complete` gives `e7`, `a4` unconditionally.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- **`E7` modulo `TauCoreReg`.** -/
theorem e7_of_tauCore (hC : TauCoreReg) : E7 := by
  obtain ⟨r₁, hr₁, ν₁, hν₁, H₁⟩ := pieceReg_FK_unconditional
  obtain ⟨r₂, hr₂, ν₂, hν₂, H₂⟩ := pieceReg_tau tauTailReg hC
  obtain ⟨r₃, hr₃, ν₃, hν₃, H₃⟩ := pieceReg_tail
  have hk : 0 < kTip / 10 := by have := kTip_pos; positivity
  refine e7_of_win (min r₁ (min r₂ r₃)) (lt_min hr₁ (lt_min hr₂ hr₃))
    ⟨min ν₁ (min ν₂ (min ν₃ (kTip / 10))), lt_min hν₁ (lt_min hν₂ (lt_min hν₃ hk)), fun _ => 0,
      fun P hP _ _ Ce Cs hCs => ?_⟩
  have hP₁ : P.ν0 ≤ ν₁ := hP.trans (min_le_left _ _)
  have hP₂ : P.ν0 ≤ ν₂ := hP.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP₃ : P.ν0 ≤ ν₃ := hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hPk : P.ν0 ≤ kTip / 10 := hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact esm2Win_of_reg hPk (esm2Reg_of_concrete
    (H₁ _ (min_le_left _ _) P hP₁ Ce Cs hCs)
    (H₂ _ ((min_le_right _ _).trans (min_le_left _ _)) P hP₂ Ce Cs hCs)
    (H₃ _ ((min_le_right _ _).trans (min_le_right _ _)) P hP₃ Ce Cs hCs))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_of_tauCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_of_tauCore

/-- **A4 (Region I) modulo `TauCoreReg`.** -/
theorem a4_of_tauCore (hC : TauCoreReg) : UpperA4.A4Concl :=
  UpperA4MidFinal.a4_of_e7 (e7_of_tauCore hC)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.a4_of_tauCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_of_tauCore

/-- **`E7` modulo the chart comparison `TauCoreChart`.** -/
theorem e7_of_tauCoreChart (h : TauCoreChart) : E7 := e7_of_tauCore (tauCoreReg_of_chart h)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_of_tauCoreChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_of_tauCoreChart

/-- **`E7` modulo `TauChartKernel` and `TauChartCont`** (`tauChartFirst_reg` is proved). -/
theorem e7_of_kernel_cont (hK : TauChartKernel) (hC : TauChartCont) : E7 :=
  e7_of_tauCoreChart (tauCoreChart_of_kernel_cont hK hC)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_of_kernel_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_of_kernel_cont

/-- **`E7` modulo `TauChartCont`** alone (`tauChartKernel_reg` is proved). -/
theorem e7_of_cont (hC : TauChartCont) : E7 := e7_of_kernel_cont tauChartKernel_reg hC

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.e7_of_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_of_cont

/-- **A4 (Region I) modulo `TauChartCont`.** -/
theorem a4_of_cont (hC : TauChartCont) : UpperA4.A4Concl := UpperA4MidFinal.a4_of_e7 (e7_of_cont hC)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.a4_of_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms a4_of_cont

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
