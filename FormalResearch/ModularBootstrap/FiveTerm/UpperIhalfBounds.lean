module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryBCBounds

/-!
# A Laplace–Airy kernel estimate

The large-`v` estimate for `J32` in `cts:Ihalf-bnds` follows directly from the
boundary-cancellation estimate `airyBC_bnd_W2`. The other clauses of `E4b`
and the primitive estimates of `E4c` are not established here.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

/-- **`cts:Ihalf-bnds`, third line, large-`v` clause**: the `J32` estimate,
uniform for `0 < τ ≤ 1` and `v ≥ 1`. This is one clause of `E4b`. -/
theorem j32_large_bound : ∃ C : ℝ, 0 < C ∧ ∀ τ v : ℝ, 0 < τ → τ ≤ 1 → 1 ≤ v →
    |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C / v := by
  obtain ⟨C, hC⟩ := airyBC_bnd_W2
  refine ⟨max C 1, lt_of_lt_of_le (by norm_num) (le_max_right C 1), ?_⟩
  intro τ v hτ hτ1 hv
  have h := hC τ v hτ hτ1 hv
  have heq : stepV0 τ (2 ^ (2 / 3 : ℝ) * v) =
      (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
        Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) := by
    unfold stepV0
    congr 2; ring
  change |J32 v τ - stepV0 τ (2 ^ (2 / 3 : ℝ) * v)| ≤ C / v at h
  rw [heq] at h
  exact h.trans (div_le_div_of_nonneg_right (le_max_left C 1) (by linarith only [hv]))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.j32_large_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j32_large_bound

end FormalResearch.ModularBootstrap.FiveTerm
