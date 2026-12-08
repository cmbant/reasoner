module

public import FormalResearch.ModularBootstrap.Mixtures.CommonSource
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBThreshold

/-!
# A fixed-weight problem is a common source (HB1)

`ShiftSource.ofProblem prob` (`Mixtures/Source`) embeds a fixed-weight problem `(w, Q)` of setting `(H_w)` as an atomic
source; its floor is the problem itself (`d = 1`, `Q_0 = Q`).  This file packages that as a `CommonSource`
(`CommonSource.ofProblem`), identifies the crossing measures and the maximal terminal threshold of the two settings,
so that every `CommonSource` result on prescribed Hermite-Biehler sites (`src_hb_*`, `int_hb_reserve_*`,
`ftlfw_hb_commonSource`) is a fixed-weight result.

* `CommonSource.ofProblem`: `src = ShiftSource.ofProblem prob`, floor `(prob.m, prob.μ, d = 1)`, `a₀ = max S 1`.
* `SourceCrossingMeasure.ofAdmissible`, `.toAdmissible`: the crossing measures coincide (same `ν`).
* `HBSiteFamily.B_ofProblem`: `F.B (CommonSource.ofProblem prob) c = constrainedThreshold prob c (hbSiteSet D (F.s c))`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.SignUncertainty FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight

/-- A fixed-weight problem `(H_w)` as a `CommonSource`: `src = ShiftSource.ofProblem prob`, comparison product `Q_0 = Q`
and floor constant `d = 1`, valid for `a ≥ max S 1`. -/
noncomputable def CommonSource.ofProblem (prob : FixedWeightProblem) : CommonSource :=
  let F : FloorData (ShiftSource.ofProblem prob) := ⟨prob.m, prob.μ, prob.hμ, 1, one_pos⟩
  { src := ShiftSource.ofProblem prob
    F := F
    a₀ := max prob.totalShift 1
    at_ := fun {a} ha =>
      { pos := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ha)
        shift := (ofProblem_shiftLE_iff prob).2 ((le_max_left _ _).trans ha)
        prob_shift := (le_max_left _ _).trans ha
        floor := fun _ _ => le_of_eq (by dsimp [F]; rw [one_mul, ofProblem_cardyV]; rfl) } }

@[simp] lemma CommonSource.ofProblem_src (prob : FixedWeightProblem) :
    (CommonSource.ofProblem prob).src = ShiftSource.ofProblem prob := rfl

/-- A fixed-weight crossing measure is a crossing measure of the embedded source. -/
def SourceCrossingMeasure.ofAdmissible {prob : FixedWeightProblem} {a : ℝ}
    (m : AdmissibleCrossingMeasure prob a) : SourceCrossingMeasure (ShiftSource.ofProblem prob) a where
  ν := m.ν
  supp_nonneg := m.supp_nonneg
  finite_laplace := m.finite_laplace
  crossing := fun hβ => by simpa only [ofProblem_w, ofProblem_cardyDensity] using m.crossing hβ

/-- A crossing measure of the embedded source is a fixed-weight crossing measure. -/
def SourceCrossingMeasure.toAdmissible {prob : FixedWeightProblem} {a : ℝ}
    (m : SourceCrossingMeasure (ShiftSource.ofProblem prob) a) : AdmissibleCrossingMeasure prob a where
  ν := m.ν
  supp_nonneg := m.supp_nonneg
  finite_laplace := m.finite_laplace
  crossing := fun hβ => by simpa only [ofProblem_w, ofProblem_cardyDensity] using m.crossing hβ

@[simp] lemma SourceCrossingMeasure.ofAdmissible_ν {prob : FixedWeightProblem} {a : ℝ}
    (m : AdmissibleCrossingMeasure prob a) : (SourceCrossingMeasure.ofAdmissible m).ν = m.ν := rfl

@[simp] lemma SourceCrossingMeasure.toAdmissible_ν {prob : FixedWeightProblem} {a : ℝ}
    (m : SourceCrossingMeasure (ShiftSource.ofProblem prob) a) : m.toAdmissible.ν = m.ν := rfl

lemma ofProblem_isFeasibleOn_iff (prob : FixedWeightProblem) {a : ℝ} {X : Set ℝ} {g : ℝ → ℝ} :
    (ShiftSource.ofProblem prob).IsFeasibleOn a X g ↔ prob.IsFeasibleOn a X g := by
  unfold ShiftSource.IsFeasibleOn FixedWeightProblem.IsFeasibleOn
  rw [ofProblem_testClass_iff, ofProblem_gVac]

lemma ofProblem_constrainedThresholdS (prob : FixedWeightProblem) (cTilde : ℝ) (F : Set ℝ) :
    constrainedThresholdS (ShiftSource.ofProblem prob) cTilde F = constrainedThreshold prob cTilde F := by
  unfold constrainedThresholdS constrainedThreshold constrainedGapsS constrainedGaps
  simp only [ofProblem_isFeasibleOn_iff]

/-- `B(c) = T(c; s_1,…,s_{m_0-1})` of the common source of a fixed-weight problem is the constrained threshold of the
problem on the prescribed sites. -/
lemma HBSiteFamily.B_ofProblem {D : ShellHBData} (F : HBSiteFamily D) (prob : FixedWeightProblem) (c : ℝ) :
    F.B (CommonSource.ofProblem prob) c = constrainedThreshold prob c (hbSiteSet D (F.s c)) :=
  ofProblem_constrainedThresholdS prob c _

end FormalResearch.ModularBootstrap.Mixtures
