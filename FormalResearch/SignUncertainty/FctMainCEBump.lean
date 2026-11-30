/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctMainHankel

/-!
# `fct:main-ce`, leaf: the physical bump of the Cohn--Elkies construction

Paper I, `constant_terms_five.tex`, Section 5 (proof of `fct:main-ce`, `Theorem FCT.2`). The Cohn--Elkies pair is built from the
strip kernel `H₀ = H_CE` (`StripKernelChoice.ce`, `fct:comp-D`), with `ε = -1` and the same physical bump `(fct:B-physical)` as
`fct:main-hankel`, with `H₀` replaced by `H_CE` in `physOscDatum` (the origin and floor data of `fct:ce-band`).

This module is the macroscopic-independent part of the bump: the two bump fields of the Hankel skeleton
(`FctBumpProfileStmt`, `fct:bump-5` (1), and `FctPhysicalBudgetStmt`, `fct:physical-budget`) are proved for the Cohn--Elkies datum by the
kind-generic lemma `fctMainHankel_bump_fields_concrete_of_factors` (`FctRSymbol`) instantiated at `StripKernelChoice.ce`.

**Named inputs (not discharged here).** The two size statements of the zero pair and the normalisation, exactly as in the Hankel case:
* `hwarp : FctWarpZeroStmt T1 alpha`: `fct:warp-asymp` (1) for the Cohn--Elkies zero solve (`T₁ = Δ₅^ε(c) + O(c⁻¹)`, `|α| ≤ C c^{-2/3}`);
  no Lean statement of the CE zero solve exists yet (the star one is `fctWarpSolve_uncond`, `FctWarpSolve`);
* `hNc : FctSplittingNormStmt Nc`: `fct:splitting` (2), `N_c = 1 + O(c⁻¹)`.

Class: proved under the explicit hypotheses `hwarp`, `hNc` (leaf of `fct:main-ce`; no macroscopic input).
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **The physical bump of the Cohn--Elkies pair** (`(fct:B-physical)` with `H₀ = H_CE`, `physOscDatum` of the strip kernel `StripKernelChoice.ce`).
The argument order is `(ε, c, K₁)`, as in `fctBphys`. -/
noncomputable def fctBphysCE (χ : ℝ → ℝ) (K4 : ℝ) (T1 alpha Nc : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun ε c K1 => physBump χ (1 / Nc ε c) c (physDelta c) (physShift ε c) K1 K4
    (physOscDatum StripKernelChoice.ce K4 T1 alpha ε c) (physF (physShift ε c) (physL1 T1 ε c))
    (fun L => tau0 L ^ 4 * uctIfl L)

/-- **Leaf of `fct:main-ce`: the bump fields for the Cohn--Elkies datum.** `FctBumpProfileStmt` (`fct:bump-5` (1)) and
`FctPhysicalBudgetStmt` (`fct:physical-budget`) hold for `fctBphysCE`, from the two size inputs `hwarp` and `hNc` only. -/
theorem fctBphysCE_bump_fields {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4) {T1 alpha Nc : ℝ → ℝ → ℝ}
    (hwarp : FctWarpZeroStmt T1 alpha) (hNc : FctSplittingNormStmt Nc) :
    FctBumpProfileStmt (fctBphysCE χ K4 T1 alpha Nc) ∧ FctPhysicalBudgetStmt (fctBphysCE χ K4 T1 alpha Nc) :=
  fctMainHankel_bump_fields_concrete_of_factors hχ StripKernelChoice.ce hK4 T1 alpha Nc _ hwarp hNc (fun _ _ _ => rfl)

/-- info: 'FormalResearch.SignUncertainty.fctBphysCE_bump_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctBphysCE_bump_fields

end FormalResearch.SignUncertainty
