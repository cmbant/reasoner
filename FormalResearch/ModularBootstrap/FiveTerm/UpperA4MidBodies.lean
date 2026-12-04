module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidFarS
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma

/-!
# FIVE-U assembly A4, Mid cells: the bodies of `E4` and `ETauReg` as named predicates

`E4Body rs C P c d` and `ETauBody rs C P c d` are the statements inside the `UniformEst` shell of `E4` and `ETauReg` (copied
verbatim); `e4_eq`, `etau_eq` (`rfl`) check this.  They let the pointwise Mid theorems take the evaluated clauses as hypotheses.
Class: proved (definitional).
-/

@[expose] public section

open Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

def E4Body (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  ∃ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ ContDiff ℝ 1 B1 ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ xsplit P0 c →
        0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
        |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ) ∧
        (xiStar ≤ x →
          |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
            C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
        (chi1 P0 c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                (kappaComb * sigmaHat P0 c x) ^ (-(1 / 2) : ℝ)) -
              combAmp δ x * Rdel δ x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P0 c x)⁻¹) * (combAmp δ x * Rdel δ x)) ∧
        (let v := kappaComb * sigmaHat P0 c x
         let τr := tauReg P0 c (aOfX x)
         let Etilde := -hhatProf P c d x * Real.exp (c * Lfun x) - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-v) τr -
             CsubUp x * c ^ (-(1 / 3) : ℝ) * J32 v τr -
             4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) * airyAi (-v) * airyAi' (-v) *
               (if 1 ≤ v then 1 else 0)
         (-1 < v → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
              c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
                Real.exp (-(2 ^ (2 / 3 : ℝ) * τr * max v 0)))) ∧
         (v ≤ -1 → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) +
              c ^ (-(3 / 2) : ℝ)))))

def ETauBody (rs C : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  let I : Set ℝ := Icc (xiStar - rs) (xsplit P0 c)
  let f : ℝ → ℝ := fun x => tauReg P0 c (aOfX x)
  (∀ x ∈ I, δ / C ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ C * δ) ∧
  ContDiffOn ℝ 2 f I ∧
  ∀ x ∈ I, |derivWithin f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c ∧
    |iteratedDerivWithin 2 f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c

/-- The body of `E4Of D` as a named predicate over `D : UpperDatum` (copied verbatim from the `UniformEst` shell of
`UpperE4Of.E4Of`, so `E4Of D = UniformEst (E4BodyOf D)` holds by `rfl`).  The datum form of `E4Body`. -/
def E4BodyOf (D : OuterStrip.UpperDatum) (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  ∃ Cpre B1 : ℝ → ℝ, ContDiff ℝ 1 Cpre ∧ ContDiff ℝ 1 B1 ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ UpperE1.xsplitOf D.toOuterTipDatum P0 c →
        0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
        |B1 (aOfX x)| + |deriv B1 (aOfX x)| ≤ C * c ^ (-(2 / 3) : ℝ) ∧
        (xiStar ≤ x →
          |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
            C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
        (UpperE1.chi1Of D.toOuterTipDatum P0 c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x) ^ (-(1 / 2) : ℝ)) -
              combAmpOf D.toOuterStripDatum δ x * Rdel δ x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x)⁻¹) *
              (combAmpOf D.toOuterStripDatum δ x * Rdel δ x)) ∧
        (let v := kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x
         let τr := tauReg P0 c (aOfX x)
         let Etilde := -hhatProfOf D P c d x * Real.exp (c * Lfun x) - Cpre x * c ^ (1 / 3 : ℝ) * Ihalf (-v) τr -
             D.CsubUp x * c ^ (-(1 / 3) : ℝ) * J32 v τr -
             4 * π * Real.sqrt (2 * π / (3 * x)) * B1 (aOfX x) * Special.airyAi (-v) * Special.airyAi' (-v) *
               (if 1 ≤ v then 1 else 0)
         (-1 < v → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
              c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
                Real.exp (-(2 ^ (2 / 3 : ℝ) * τr * max v 0)))) ∧
         (v ≤ -1 → |Etilde| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) +
              c ^ (-(3 / 2) : ℝ)))))

/-- The body of `ETauReg` over `D : OuterTipDatum`: `ETauBody` with the window split `xsplitOf D P0 c` (the datum form). -/
def ETauBodyOf (D : OuterStrip.OuterTipDatum) (rs C : ℝ) (P : UpperParams) (c _d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let δ := delta P0 c
  let I : Set ℝ := Icc (xiStar - rs) (UpperE1.xsplitOf D P0 c)
  let f : ℝ → ℝ := fun x => tauReg P0 c (aOfX x)
  (∀ x ∈ I, δ / C ≤ sigmaDelta δ (aOfX x) ∧ sigmaDelta δ (aOfX x) ≤ C * δ) ∧
  ContDiffOn ℝ 2 f I ∧
  ∀ x ∈ I, |derivWithin f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c ∧
    |iteratedDerivWithin 2 f I x| ≤ C * c ^ (-(2 / 3) : ℝ) * Real.log c

theorem e4_eq : E4 = UniformEst E4Body := rfl

theorem etau_eq : ETauReg = UniformEst ETauBody := rfl

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
