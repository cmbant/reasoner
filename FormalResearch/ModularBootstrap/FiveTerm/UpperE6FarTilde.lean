module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Far
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Reg

/-!
# FIVE-U package E6, S3 far cells: the tip-growth hypothesis for the taper `χ̃`

`tailHyp_chiTilde`: for `ν_0 ≤ k_tip/10` there are `B`, `c_1` such that for `c ≥ c_1` the taper `χ̃` satisfies
`TailHyp` (`χ̃ > ξ_*`, `χ̃'(a) ≤ B (χ̃(a) - ξ_*)/a` on `a ≥ 1`), by `tilde_log_deriv`.  Class: proved.

Remaining input of `s3_far` for `χ̃`: `LowerHyp` (`χ̃' ≥ b (χ̃ - ξ_*)/a` for `a ≥ a_min`); see `E6_WORKING_NOTES.md`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 OuterStrip FormalResearch.ModularBootstrap.Upper.Comb

theorem tailHyp_chiTildeOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ B c1 : ℝ, 0 ≤ B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    TailHyp (chiTildeOf D P c) (deriv (chiTildeOf D P c)) B := by
  obtain ⟨Cx, c1, hCx, hc1, h⟩ := tilde_log_derivOf D P hν
  exact ⟨Cx, c1, hCx, hc1, fun c hc => ⟨fun a ha => (h c hc a ha).1, fun a ha => (h c hc a ha).2⟩⟩

theorem tailHyp_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ B c1 : ℝ, 0 ≤ B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    TailHyp (chiTilde P c) (deriv (chiTilde P c)) B := by
  obtain ⟨B, c1, hB, hc1, h⟩ := tailHyp_chiTildeOf virasoroOuterTipDatum P hν
  refine ⟨B, c1, hB, hc1, fun c hc => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  simpa only [hfun] using h c hc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.tailHyp_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tailHyp_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
