module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.LowerEdgeHankel
public import FormalResearch.ModularBootstrap.Bessel.VSeries

/-!
# FIVE-U package E9, part 1: the Cardy weight is at most `2 e^{c' L(x)}`

For `c' ≥ 24` and `t = c' x²/3` (`x ≥ 0`): `0 ≤ V(t) ≤ 2 K_a(t) ≤ 2 e^{c' L(x)}`, `L(x) = 2πx/3` (`Lfun`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

open UpperDesign

/-- `0 ≤ V(c' x²/3) ≤ 2 e^{c' L(x)}`. -/
lemma Vker_bounds {c x : ℝ} (hc : 24 ≤ c) (hx : 0 ≤ x) :
    0 ≤ Vker c (c * x ^ 2 / 3) ∧ Vker c (c * x ^ 2 / 3) ≤ 2 * Real.exp (c * Lfun x) := by
  have hc0 : 0 < c := by linarith
  have ha : (2 : ℝ) ≤ c / 12 := by linarith
  have ht0 : 0 ≤ c * x ^ 2 / 3 := by positivity
  have hV : Vker c (c * x ^ 2 / 3) = Bessel.besselV (c / 12) (c * x ^ 2 / 3) := by
    unfold Vker
    exact Integration.virasoro_cardyV_eq_besselV ha ht0
  have hge := Bessel.besselV_ge ha ht0
  have hle := Bessel.besselV_le_two_mul (a := c / 12) ht0
  have hK : Bessel.besselK (c / 12) (c * x ^ 2 / 3) ≤ Real.exp (c * (2 * π / 3) * x) := by
    have := kernelK_le_exp_slit hc0 hx
    rwa [Integration.kernelK_one_eq_besselK (by positivity)] at this
  refine ⟨?_, ?_⟩
  · rw [hV]
    refine le_trans (by positivity) hge
  · rw [hV]
    have hL : c * Lfun x = c * (2 * π / 3) * x := by unfold Lfun; ring
    rw [hL]
    linarith only [hle, hK]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.Vker_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vker_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
