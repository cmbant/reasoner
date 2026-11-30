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

/-- Clauses on the quantile curve for `c ≥ c_*`. -/
theorem chiSh_calculus (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a ∧ HasDerivAt (xj1 P c) (xj2 P c a) a ∧
      HasDerivAt (xj2 P c) (xj3 P c a) a) ∧
    (∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a) := by
  obtain ⟨c1, hc1, hj⟩ := chiSh_jet P
  obtain ⟨c2, hc2, hi⟩ := invMc_le P
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun c hc => ⟨fun a ha => hj c ((le_max_left _ _).trans hc) a ha,
    fun a ha => ?_⟩⟩
  unfold xj1
  exact inv_pos.mpr (hi c ((le_max_right _ _).trans hc) a ha).1

variable {P : CutoffParams} {c : ℝ}

lemma chiSh_strictMonoOn
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a) : StrictMonoOn (chiSh P c) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro a ha
    exact (hjet a (by have := ha.out; linarith)).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    have ha1 : (1 : ℝ) < a := ha
    rw [(hjet a (by linarith)).deriv]
    exact hpos a ha1.le

lemma chiSh_tendsto_atTop (hc : 0 < c) :
    Tendsto (chiSh P c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := xiStar) (b := B)).bddAbove_image
    ((UpperE1.continuousOn_Mc P c).mono (fun x hx => hx.1))
  refine ⟨max 1 (K + 2), fun a ha => ?_⟩
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hK2 : K + 2 ≤ a := (le_max_right _ _).trans ha
  obtain ⟨hlt, hM, -⟩ := chiSh_spec P hc ha1
  by_contra hcon
  push Not at hcon
  have := hK ⟨chiSh P c a, ⟨hlt.le, hcon.le⟩, rfl⟩
  linarith

lemma chiSh_image (hmono : StrictMonoOn (chiSh P c) (Ici 1))
    (hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a)
    (htend : Tendsto (chiSh P c) atTop atTop) : chiSh P c '' Ioi 1 = Ioi (chiSh P c 1) := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) (show a ∈ Ici 1 from ha.le) ha
  · intro hy
    obtain ⟨A, hA⟩ := (tendsto_atTop_atTop.1 htend) (y + 1)
    set A' := max A 1 with hA'
    have hA1 : 1 ≤ A' := le_max_right _ _
    have hyA : y < chiSh P c A' := by
      have := hA A' (le_max_left _ _)
      linarith
    have hcon : ContinuousOn (chiSh P c) (Icc 1 A') := fun a ha =>
      (hcont a ha.1).continuousWithinAt
    obtain ⟨a, ha, hay⟩ := intermediate_value_Icc hA1 hcon ⟨hy.le, hyA.le⟩
    refine ⟨a, ?_, hay⟩
    rcases ha.1.eq_or_lt with h | h
    · exfalso
      rw [← h] at hay
      linarith
    · exact h

/-- The change of variables `y = χ^sh_a`: for `g ≥ 0` integrable on `ℝ` and `a_0 ≥ 1`,
`∫_{a > a_0} g(χ^sh_a) (χ^sh)'(a) da ≤ ∫ g`, and the integrand is integrable. -/
lemma integral_comp_chiSh_le
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < xj1 P c a) (hmono : StrictMonoOn (chiSh P c) (Ici 1))
    {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g) {a0 : ℝ} (ha0 : 1 ≤ a0) :
    IntegrableOn (fun a => g (chiSh P c a) * xj1 P c a) (Ioi a0) ∧
      ∫ a in Ioi a0, g (chiSh P c a) * xj1 P c a ≤ ∫ y, g y := by
  have hder : ∀ a ∈ Ioi a0, HasDerivWithinAt (chiSh P c) (xj1 P c a) (Ioi a0) a := fun a ha =>
    (hjet a (by have := ha.out; linarith)).hasDerivWithinAt
  have hinj : InjOn (chiSh P c) (Ioi a0) := hmono.injOn.mono (fun a ha => le_trans ha0 (le_of_lt ha))
  have hint : IntegrableOn g (chiSh P c '' Ioi a0) := hg.integrableOn
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj g).mp hint
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj g
  have heq : ∀ a ∈ Ioi a0, |xj1 P c a| • g (chiSh P c a) = g (chiSh P c a) * xj1 P c a := by
    intro a ha
    rw [abs_of_pos (hpos a (le_trans ha0 (le_of_lt ha))), smul_eq_mul, mul_comm]
  refine ⟨(h1.congr_fun heq measurableSet_Ioi), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← h2]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
