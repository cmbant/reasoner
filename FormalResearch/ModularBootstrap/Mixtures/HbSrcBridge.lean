module

public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcSetup

/-!
# Bridge between the fixed-weight and common-source HB cluster statements

`ShiftSource.ofProblem prob` embeds a `FixedWeightProblem` as a source (`Mixtures/Source`), and
`CommonSource.ofProblem prob` as a `CommonSource` (`Mixtures/CommonSourceProblem`).  Here the objects of the
`dsl:hb-clusters` / `dsl:hb-mass` statements are identified: the rescaled test density `psiTilde`, the weak-extremal
predicate `IsWeakExtremal` (`FixedWeight`) against `IsSourceWeakExtremalOn`, the spectral weight and measure, and crossing measures (`SourceCrossingMeasure.ofAdmissible`, `.toAdmissible`).  Together with
`ofProblem_constrainedThresholdS` they let each fixed-weight theorem of `Duality/Primal/HbClusters*`, `HbMass*` be
derived from its common-source form (`Mixtures/HbSrc*`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.FixedWeightTip
  FormalResearch.ModularBootstrap.Upper.Rigidity

/-- The source rescaled test density of `ShiftSource.ofProblem prob` is the fixed-weight one. -/
lemma psiTildeSrc_ofProblem (prob : FixedWeightProblem) :
    psiTildeSrc (ShiftSource.ofProblem prob) = psiTilde prob := by
  funext c' g u
  unfold psiTildeSrc psiTilde
  rw [ofProblem_cardyNorm, ofProblem_cardyVC]
  rfl

/-- The source weak-extremal predicate of `ShiftSource.ofProblem prob` is the fixed-weight one. -/
lemma isSourceWeakExtremalOn_ofProblem (prob : FixedWeightProblem) :
    IsSourceWeakExtremalOn (ShiftSource.ofProblem prob) = IsWeakExtremal prob := by
  funext c F B g
  apply propext
  unfold IsSourceWeakExtremalOn IsWeakExtremal
  rw [ofProblem_testClass_iff, ofProblem_cardyNorm, ofProblem_gVac]

lemma spectralWeightSrc_ofProblem (prob : FixedWeightProblem) :
    spectralWeightSrc (ShiftSource.ofProblem prob) = spectralWeight prob := by
  funext c t
  unfold spectralWeightSrc spectralWeight
  rw [ofProblem_cardyV]

lemma spectralMeasureSrc_ofProblem (prob : FixedWeightProblem) :
    spectralMeasureSrc (ShiftSource.ofProblem prob) = spectralMeasure prob := by
  funext c ν
  unfold spectralMeasureSrc spectralMeasure spectralDensitySrc spectralDensity
  rw [spectralWeightSrc_ofProblem]

lemma ofProblem_ampl_xiStar (prob : FixedWeightProblem) :
    (ShiftSource.ofProblem prob).ampl xiStar = prob.nullPoly (Real.exp (-4 * Real.pi * xiStar)) :=
  ofProblem_ampl prob xiStar

/-- Quantifying over fixed-weight crossing measures is quantifying over crossing measures of the embedded source. -/
lemma forall_admissible_iff (prob : FixedWeightProblem) (a : ℝ) (P : Measure ℝ → Prop) :
    (∀ m : AdmissibleCrossingMeasure prob a, P m.ν) ↔
      ∀ m : SourceCrossingMeasure (ShiftSource.ofProblem prob) a, P m.ν :=
  ⟨fun h m => h m.toAdmissible, fun h m => h (SourceCrossingMeasure.ofAdmissible m)⟩

lemma exists_admissible_iff (prob : FixedWeightProblem) (a : ℝ) (P : Measure ℝ → Prop) :
    (∃ m : AdmissibleCrossingMeasure prob a, P m.ν) ↔
      ∃ m : SourceCrossingMeasure (ShiftSource.ofProblem prob) a, P m.ν :=
  ⟨fun ⟨m, h⟩ => ⟨SourceCrossingMeasure.ofAdmissible m, h⟩, fun ⟨m, h⟩ => ⟨m.toAdmissible, h⟩⟩

end FormalResearch.ModularBootstrap.Mixtures
