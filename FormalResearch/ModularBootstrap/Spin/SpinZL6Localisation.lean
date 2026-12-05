module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Box
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Inputs

/-!
# SPIN-Z Part L (L11): the bridge from the Lemma L.6 outside-box estimate to the L.8 input

`L6OutsideBox CT` (`SpinZL6Box`, the outside-box estimate of `spinnotes:L6`, part (a)) for every
`CT` gives the named Prop `SpinZL6Localisation` (`SpinZL8Inputs`, the L.8 input). The two regions
agree: `airyJMax C₁ a = l6Jmax C₁ a` and the low cut `κ_* a - K₁ a^{1/3} (log a)^{2/3}` is `l6Low K₁ a`
definitionally. The only difference is that the L.8 region uses the real `|t_L - t_R|`, while
`L6OutsideBox` uses `natAbs (round (t_L - t_R))`; these agree off the null set
`{ natAbs (round d) ≠ |d| }`, which `nuTildeV` does not charge. The L.8 input has more
hypotheses (feasibility, `Φ_vac`, `M[Φ] = 1`), which are not needed, so the implication is one-way.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma airyJMax_eq_l6Jmax (C1 a : ℝ) : airyJMax C1 a = l6Jmax C1 a := rfl

/-- The set where the integer-spin rounding disagrees with `|t_L - t_R|`. -/
def l6RoundBad : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) ≠ |p.1 - p.2|}

lemma measurableSet_l6RoundBad : MeasurableSet l6RoundBad := by
  have h1 : Measurable (fun p : ℝ × ℝ => (((round (p.1 - p.2)).natAbs : ℕ) : ℝ)) :=
    measurable_natAbs_round_sub
  have h2 : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) :=
    (measurable_fst.sub measurable_snd).abs
  exact (measurableSet_eq_fun h1 h2).compl

/-- `ν̃_V` does not charge the rounding-disagreement set: `nuTildeV` lives on integer spins. -/
lemma nuTildeV_l6RoundBad (a : ℝ) : nuTildeV a l6RoundBad = 0 := by
  have hmeas : Measurable (l6RoundBad.indicator (1 : ℝ × ℝ → ENNReal)) :=
    measurable_one.indicator measurableSet_l6RoundBad
  rw [← lintegral_indicator_one measurableSet_l6RoundBad, lintegral_nuTildeV a hmeas]
  refine ENNReal.tsum_eq_zero.2 fun J => ?_
  refine (setLIntegral_congr_fun measurableSet_Ioi (fun E _ => ?_)).trans lintegral_zero
  have hdiff : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
    simp only [sliceMap]; ring
  have hnot : sliceMap J E ∉ l6RoundBad := by
    intro h
    apply h
    show (((round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs : ℕ) : ℝ) =
      |(sliceMap J E).1 - (sliceMap J E).2|
    rw [hdiff, round_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [Set.indicator_of_notMem hnot, zero_mul]

/-- **The bridge (`spinnotes:L6` to the L.8 input).** From the outside-box estimate for every
window `CT`, the named L.8 input `SpinZL6Localisation` holds: the two boxes agree up to a
`ν̃_V`-null set, and the L.8 input's extra hypotheses are not needed. -/
theorem spinZL6Localisation_of_outsideBox (hO : ∀ CT : ℝ, L6OutsideBox CT) :
    SpinZL6Localisation := by
  intro U₀ hU₀
  obtain ⟨K1, C1, hK1, hC1, a0, C, hC, hb⟩ := hO U₀
  refine ⟨K1, C1, C, max a0 100, hK1, hC1, hC, le_max_right _ _, ?_⟩
  intro a ha T hTw Φ hΦ _ _ hM
  have ha0 : a0 ≤ a := le_trans (le_max_left _ _) ha
  have hbnd := hb a ha0 T hTw hΦ
  rw [hM, mul_one] at hbnd
  have hsub : {p : ℝ × ℝ | p.1 + p.2 < T ∧
      ¬ (|p.1 - p.2| ≤ (airyJMax C1 a : ℝ) ∧
          kappaStar * a - K1 * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)} ⊆
      ({p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a) ∪ l6RoundBad := by
    intro p hp
    obtain ⟨hpS, hnot⟩ := hp
    by_cases hN : p ∈ l6RoundBad
    · exact Or.inr hN
    · left
      refine ⟨hpS, ?_⟩
      rintro ⟨hlow, hJ⟩
      apply hnot
      have hcast : (((round (p.1 - p.2)).natAbs : ℕ) : ℝ) = |p.1 - p.2| := by
        by_contra h
        exact hN h
      refine ⟨?_, hlow⟩
      rw [← hcast, airyJMax_eq_l6Jmax]
      exact Nat.cast_le.2 hJ
  calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
          ¬ (|p.1 - p.2| ≤ (airyJMax C1 a : ℝ) ∧
              kappaStar * a - K1 * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a)
      ≤ ∫⁻ p in ({p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a) ∪ l6RoundBad,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) := lintegral_mono_set hsub
    _ ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) + ∫⁻ p in l6RoundBad,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) := by apply lintegral_union_le
    _ = ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T} \ l6Box K1 C1 a,
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) := by
        rw [setLIntegral_measure_zero _ _ (nuTildeV_l6RoundBad a), add_zero]
    _ ≤ ENNReal.ofReal (C * (a ^ 20)⁻¹) := hbnd

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZL6Localisation_of_outsideBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZL6Localisation_of_outsideBox

end FormalResearch.ModularBootstrap.Spin.SpinZ
