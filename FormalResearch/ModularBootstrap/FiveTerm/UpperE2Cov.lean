module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.Upper.Comb.EdgePhase
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# FIVE-U package E2, part 3: the shifted quantile curve as a change of variables

For `c` large, `a ↦ χ^sh_a` is `C¹`, strictly increasing on `[1, ∞)` and unbounded (`chiSh_strictMonoOn`,
`chiSh_tendsto_atTop`); it maps `(1, ∞)` onto `(χ^sh_1, ∞)` (`chiSh_image`), and for `g ≥ 0` integrable
`∫_{a > a_0} g(χ^sh_a) (χ^sh)'(a) da ≤ ∫ g` (`integral_comp_chiSh_le`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

/-- Clauses on the quantile curve over `D : OuterStripDatum` for `c ≥ c_*`. -/
theorem chiShOf_calculus (D : OuterStripDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a ∧
      HasDerivAt (xj1Of D P c) (xj2Of D P c a) a ∧
      HasDerivAt (xj2Of D P c) (xj3Of D P c a) a) ∧
    (∀ a : ℝ, 1 ≤ a → 0 < xj1Of D P c a) := by
  obtain ⟨c1, hc1, hj⟩ := chiShOf_jet D P
  obtain ⟨c2, hc2, hi⟩ := invMcOf_le D P
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun c hc => ⟨fun a ha => hj c ((le_max_left _ _).trans hc) a ha,
    fun a ha => ?_⟩⟩
  unfold xj1Of
  exact inv_pos.mpr (hi c ((le_max_right _ _).trans hc) a ha).1

/-- Clauses on the quantile curve for `c ≥ c_*`. -/
theorem chiSh_calculus (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a ∧ HasDerivAt (xj1 P c) (xj2 P c a) a ∧
      HasDerivAt (xj2 P c) (xj3 P c a) a) ∧
    (∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a) :=
  chiShOf_calculus virasoroOuterStripDatum P

variable {P : CutoffParams} {c : ℝ}

lemma chiShOf_strictMonoOn {D : OuterStripDatum}
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < xj1Of D P c a) : StrictMonoOn (chiShOf D P c) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro a ha
    exact (hjet a (by have := ha.out; linarith)).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    have ha1 : (1 : ℝ) < a := ha
    rw [(hjet a (by linarith)).deriv]
    exact hpos a ha1.le

lemma chiSh_strictMonoOn
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a) : StrictMonoOn (chiSh P c) (Ici 1) :=
  chiShOf_strictMonoOn (D := virasoroOuterStripDatum) hjet hpos

lemma chiShOf_tendsto_atTop {D : OuterStripDatum} (hc : 0 < c) :
    Tendsto (chiShOf D P c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := xiStar) (b := B)).bddAbove_image
    ((UpperE1.continuousOn_McOf D P c).mono (fun x hx => hx.1))
  refine ⟨max 1 (K + 2), fun a ha => ?_⟩
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hK2 : K + 2 ≤ a := (le_max_right _ _).trans ha
  obtain ⟨hlt, hM, -⟩ := chiShOf_spec D P hc ha1
  by_contra hcon
  push Not at hcon
  have := hK ⟨chiShOf D P c a, ⟨hlt.le, hcon.le⟩, rfl⟩
  linarith

lemma chiSh_tendsto_atTop (hc : 0 < c) :
    Tendsto (chiSh P c) atTop atTop :=
  chiShOf_tendsto_atTop (D := virasoroOuterStripDatum) hc

lemma chiShOf_image {D : OuterStripDatum} (hmono : StrictMonoOn (chiShOf D P c) (Ici 1))
    (hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiShOf D P c) a)
    (htend : Tendsto (chiShOf D P c) atTop atTop) : chiShOf D P c '' Ioi 1 = Ioi (chiShOf D P c 1) := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) (show a ∈ Ici 1 from ha.le) ha
  · intro hy
    obtain ⟨A, hA⟩ := (tendsto_atTop_atTop.1 htend) (y + 1)
    set A' := max A 1 with hA'
    have hA1 : 1 ≤ A' := le_max_right _ _
    have hyA : y < chiShOf D P c A' := by
      have := hA A' (le_max_left _ _)
      linarith
    have hcon : ContinuousOn (chiShOf D P c) (Icc 1 A') := fun a ha =>
      (hcont a ha.1).continuousWithinAt
    obtain ⟨a, ha, hay⟩ := intermediate_value_Icc hA1 hcon ⟨hy.le, hyA.le⟩
    refine ⟨a, ?_, hay⟩
    rcases ha.1.eq_or_lt with h | h
    · exfalso
      rw [← h] at hay
      linarith
    · exact h

lemma chiSh_image (hmono : StrictMonoOn (chiSh P c) (Ici 1))
    (hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a)
    (htend : Tendsto (chiSh P c) atTop atTop) : chiSh P c '' Ioi 1 = Ioi (chiSh P c 1) :=
  chiShOf_image (D := virasoroOuterStripDatum) hmono hcont htend

/-- The change of variables `y = χ^sh_a` over `D : OuterStripDatum`: for `g ≥ 0` integrable on `ℝ` and `a_0 ≥ 1`,
`∫_{a > a_0} g(χ^sh_a) (χ^sh)'(a) da ≤ ∫ g`, and the integrand is integrable. -/
lemma integral_comp_chiShOf_le {D : OuterStripDatum}
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiShOf D P c) (xj1Of D P c a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < xj1Of D P c a) (hmono : StrictMonoOn (chiShOf D P c) (Ici 1))
    {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g) {a0 : ℝ} (ha0 : 1 ≤ a0) :
    IntegrableOn (fun a => g (chiShOf D P c a) * xj1Of D P c a) (Ioi a0) ∧
      ∫ a in Ioi a0, g (chiShOf D P c a) * xj1Of D P c a ≤ ∫ y, g y := by
  have hder : ∀ a ∈ Ioi a0, HasDerivWithinAt (chiShOf D P c) (xj1Of D P c a) (Ioi a0) a := fun a ha =>
    (hjet a (by have := ha.out; linarith)).hasDerivWithinAt
  have hinj : InjOn (chiShOf D P c) (Ioi a0) := hmono.injOn.mono (fun a ha => le_trans ha0 (le_of_lt ha))
  have hint : IntegrableOn g (chiShOf D P c '' Ioi a0) := hg.integrableOn
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj g).mp hint
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj g
  have heq : ∀ a ∈ Ioi a0, |xj1Of D P c a| • g (chiShOf D P c a) = g (chiShOf D P c a) * xj1Of D P c a := by
    intro a ha
    rw [abs_of_pos (hpos a (le_trans ha0 (le_of_lt ha))), smul_eq_mul, mul_comm]
  refine ⟨(h1.congr_fun heq measurableSet_Ioi), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← h2]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

/-- The change of variables `y = χ^sh_a`: for `g ≥ 0` integrable on `ℝ` and `a_0 ≥ 1`,
`∫_{a > a_0} g(χ^sh_a) (χ^sh)'(a) da ≤ ∫ g`, and the integrand is integrable. -/
lemma integral_comp_chiSh_le
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a) (hmono : StrictMonoOn (chiSh P c) (Ici 1))
    {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g) {a0 : ℝ} (ha0 : 1 ≤ a0) :
    IntegrableOn (fun a => g (chiSh P c a) * xj1 P c a) (Ioi a0) ∧
      ∫ a in Ioi a0, g (chiSh P c a) * xj1 P c a ≤ ∫ y, g y :=
  integral_comp_chiShOf_le (D := virasoroOuterStripDatum) hjet hpos hmono hg0 hg ha0

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
