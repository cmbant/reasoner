module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.LowerEdgeHankel
public import FormalResearch.ModularBootstrap.Bessel.VSeries
public import FormalResearch.ModularBootstrap.WeightAxioms.KernelAndPositivity

/-!
# FIVE-U package E9, part 1: the Cardy weight is at most `2 e^{c' L(x)}`

For `c' ≥ 24` and `t = c' x²/3` (`x ≥ 0`): `0 ≤ V(t) ≤ 2 K_a(t) ≤ 2 e^{c' L(x)}`, `L(x) = 2πx/3` (`Lfun`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

open UpperDesign

/-- General-weight Cardy weight bound (`n1:L4` (b), (d), `ctu:upper-transfer`):
for every `prob : FixedWeightProblem`, `c ≥ max 1 (12 * prob.totalShift)`, and `x ≥ 0`,
`0 ≤ V_{c/12}^{(w,Q)}(c x²/3) ≤ (2 x)^{w - 1} e^{c L(x)}`. -/
theorem VkerOf_bounds (prob : Crossing.FixedWeightProblem) {c x : ℝ}
    (hc : max 1 (12 * prob.totalShift) ≤ c) (hx : 0 ≤ x) :
    0 ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) ∧
      prob.cardyV (c / 12) (c * x ^ 2 / 3) ≤ (2 * x) ^ (prob.w - 1) * Real.exp (c * Lfun x) := by
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hcS : prob.totalShift ≤ c / 12 := by
    have : 12 * prob.totalShift ≤ c := (le_max_right _ _).trans hc
    linarith
  have ht : 0 ≤ c * x ^ 2 / 3 := by positivity
  constructor
  · rcases hx.eq_or_lt with rfl | hxpos
    · have h0 : c * (0 : ℝ) ^ 2 / 3 = 0 := by ring
      rw [h0, WeightAxioms.cardyV_at_zero]
      split_ifs <;> norm_num
    · exact (prob.cardyV_pos hcS (by positivity)).le
  · have h1 := WeightAxioms.cardyV_le_kernelK prob hcS ht
    have h2 := WeightAxioms.kernelK_le_pow_mul_exp (w := prob.w) prob.hw
      (a := c / 12) (t := c * x ^ 2 / 3) (by positivity) ht
    refine h1.trans (h2.trans (le_of_eq ?_))
    have e1 : (c * x ^ 2 / 3) / (c / 12) = (2 * x) ^ 2 := by field_simp; ring
    have e2 : c / 12 * (c * x ^ 2 / 3) = (c * x / 6) ^ 2 := by ring
    rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    unfold Lfun
    ring_nf

/-- `0 ≤ V(c' x²/3) ≤ 2 e^{c' L(x)}` (Virasoro, re-derived from `VkerOf_bounds`). -/
lemma Vker_bounds {c x : ℝ} (hc : 24 ≤ c) (hx : 0 ≤ x) :
    0 ≤ Vker c (c * x ^ 2 / 3) ∧ Vker c (c * x ^ 2 / 3) ≤ 2 * Real.exp (c * Lfun x) := by
  have hmax : max 1 (12 * Crossing.virasoroProblem.totalShift) ≤ c := by
    rw [Crossing.virasoroProblem_totalShift]
    exact max_le (by linarith) (by linarith)
  obtain ⟨h0, h1⟩ := VkerOf_bounds Crossing.virasoroProblem hmax hx
  have hV : Vker c (c * x ^ 2 / 3) = Crossing.virasoroProblem.cardyV (c / 12) (c * x ^ 2 / 3) :=
    Mixtures.ofProblem_cardyV Crossing.virasoroProblem _ _
  rw [hV]
  refine ⟨h0, h1.trans ?_⟩
  have hw : Crossing.virasoroProblem.w - 1 = 0 := rfl
  rw [hw, pow_zero, one_mul]
  linarith [Real.exp_pos (c * Lfun x)]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.VkerOf_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VkerOf_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.Vker_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vker_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
