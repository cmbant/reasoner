module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4cAllWindow
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4cAllDeriv

/-!
# `E4cAll`: the variable-`τ` primitive on all of `ℝ` (assembly)

The four clauses of `E4cAll` (`UpperEstimatesA5`), with one constant `C = max C_i C_l`:
* (i) the bounded-window clause, `pprim_clause_i` (`UpperE4cAllWindow`);
* (ii) the lobe clause, `pprim_lobe_bound` (`UpperEstimatesA5`); the constant enters the exponent, and
  `C_l ≤ C` with `exp(-x/C_l) ≤ exp(-x/C)` for `x ≥ 0` gives the bound with `C`;
* (iii) continuity in `v` and the `v`-derivative form, `continuous_pprim_v` and `hasDerivAt_pprim_v`
  (`UpperE4cAllDeriv`).

Class: proved.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-- **`E4cAll` holds.**  The last open estimate contract of the FIVE-U A5 package. -/
theorem e4cAll : E4cAll := by
  obtain ⟨Ci, hCi, hi⟩ := FiveTerm.pprim_clause_i
  obtain ⟨Cl, hCl, hl⟩ := pprim_lobe_bound
  refine ⟨max Ci Cl, lt_of_lt_of_le hCi (le_max_left _ _), fun τ hτ hτ1 => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v
    obtain ⟨h1, h2⟩ := hi τ hτ hτ1 v
    have hn1 : 0 ≤ (1 + max v 0)⁻¹ := by
      have : (0 : ℝ) ≤ 1 + max v 0 := by linarith only [le_max_right v 0]
      positivity
    have hn2 : 0 ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_nonneg (by linarith only [le_max_right v 0]) _
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn1),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn2)⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := hl τ hτ hτ1 v hv
    have hx : 0 ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg v) _
    have hCC : Cl ≤ max Ci Cl := le_max_right _ _
    have hexp : Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cl)) ≤
        Real.exp (-(|v| ^ (3 / 2 : ℝ) / max Ci Cl)) := by
      refine Real.exp_le_exp.mpr ?_
      have : |v| ^ (3 / 2 : ℝ) / max Ci Cl ≤ |v| ^ (3 / 2 : ℝ) / Cl :=
        div_le_div_of_nonneg_left hx hCl hCC
      linarith only [this]
    have hE : 0 ≤ Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cl)) := (Real.exp_pos _).le
    have hmul : Cl * Real.exp (-(|v| ^ (3 / 2 : ℝ) / Cl)) ≤
        max Ci Cl * Real.exp (-(|v| ^ (3 / 2 : ℝ) / max Ci Cl)) :=
      mul_le_mul hCC hexp (Real.exp_pos _).le (le_trans hCl.le hCC)
    exact ⟨h1.trans hmul, h2.trans hmul⟩
  · exact continuous_pprim_v hτ
  · intro v hv
    exact hasDerivAt_pprim_v hτ hv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e4cAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4cAll

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
