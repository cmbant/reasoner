module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimitiveBounds

/-!
# The integrated Laplace–Airy kernel

The last clause of `cts:Ihalf-bnds`: the integral of `Ihalf` over `(-S, ∞)` equals the main integral up to a constant
multiple of the primitive `Pprim S τ`, which is `O(S⁻¹)` by `e4c`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open UpperDesign

/-- **C11, `cts:Ihalf-bnds`, last line.** For `τ ∈ (0,1]` and `S ≥ 2`, `Ihalf(·, τ)` is integrable on `(-S, ∞)` and
`∫_{-S}^∞ Ihalf = ∫_0^S 2^{-1/3} √π v^{-1/2} e^{-2^{2/3} τ v} dv + O(S⁻¹)`. -/
theorem ihalf_integral_clause : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ S : ℝ, 2 ≤ S →
    IntegrableOn (fun u => Ihalf u τ) (Ioi (-S)) ∧
      |(∫ u in Ioi (-S), Ihalf u τ) -
        ∫ v in Ioo (0 : ℝ) S, 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C / S := by
  obtain ⟨C, hC, h⟩ := e4c
  have hk : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  refine ⟨Real.sqrt π / 2 ^ (2 / 3 : ℝ) * C, by positivity, fun τ hτ hτ1 S hS => ⟨?_, ?_⟩⟩
  · exact (ihalf_integral_eq_tail (by linarith only [hτ]) S).1
  · have hS0 : 0 < S := by linarith only [hS]
    rw [ihalf_integral_sub_main_eq_pprim hτ hS0.le, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt π / 2 ^ (2 / 3 : ℝ))]
    calc _ ≤ Real.sqrt π / 2 ^ (2 / 3 : ℝ) * (C / S) :=
          mul_le_mul_of_nonneg_left (h S τ hS hτ hτ1).1 (by positivity)
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ihalf_integral_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ihalf_integral_clause

end FormalResearch.ModularBootstrap.FiveTerm
