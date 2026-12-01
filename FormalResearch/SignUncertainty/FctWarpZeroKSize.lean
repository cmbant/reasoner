/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpSolveK
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctMainHankelDefs

/-!
# Size statement of the zero pair, kind-indexed (`fct:warp-asymp` (1), `fct:main-ce`)

For a kind `kind` and a solve `h : FctWarpSolveStmtK kind K4`, the chosen zero pair
`(L₁, α)(ε, c)` of the kernel `kind` gives the size statement `FctWarpZeroStmtK kind (T₁) (α)`:
`|T₁ − Δ₅^ε(c)| ≤ C c⁻¹` and `|α| ≤ C c^{-2/3}` for every sign `ε` admitted by `kindEps kind`.

* `FctWarpZeroStmtK .star` is `FctWarpZeroStmt` (both signs).
* For `.ce` the admitted sign is `ε = -1` only (the paper's Cohn--Elkies datum, `fct:main-ce`);
  `fctWarpZeroStmtK_ce` is the CE size statement, proved from `fctWarpSolveStmtK_ce`.

Class: proved, no hypotheses.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The zero pair `(L₁, α)(ε, c)` chosen from `FctWarpSolveStmtK` (junk value outside `c ≥ c₀`, never used). -/
noncomputable def fctWarpPairK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) :
    ℝ × ℝ :=
  Classical.epsilon fun p : ℝ × ℝ => FctWarpClass h.choose ε c p.1 p.2 ∧ FctWarpZeroK kind K4 ε c p.1 p.2

/-- `T₁ = (c/π²) e^{L₁}` of the zero pair of the kernel `kind`. -/
noncomputable def fctWarpT1K (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) : ℝ :=
  c / π ^ 2 * Real.exp (fctWarpPairK kind h ε c).1

/-- `L₁(c)` of the zero pair of the kernel `kind` (`T₁ = (c/π²) e^{L₁}`). -/
noncomputable def fctWarpL1K (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) : ℝ :=
  (fctWarpPairK kind h ε c).1

/-- `α(c)` of the zero pair of the kernel `kind`. -/
noncomputable def fctWarpAlphaK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c : ℝ) : ℝ :=
  (fctWarpPairK kind h ε c).2

/-- For an admitted sign and `c ≥ c₀` the chosen pair is in the class and is a zero. -/
theorem fctWarpPairK_spec (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) {ε c : ℝ}
    (hε : kindEps kind ε) (hc : h.choose_spec.choose ≤ c) :
    FctWarpClass h.choose ε c (fctWarpPairK kind h ε c).1 (fctWarpPairK kind h ε c).2 ∧
      FctWarpZeroK kind K4 ε c (fctWarpPairK kind h ε c).1 (fctWarpPairK kind h ε c).2 := by
  obtain ⟨p, hp, -⟩ := h.choose_spec.choose_spec ε c hε hc
  exact Classical.epsilon_spec (p := fun p : ℝ × ℝ => FctWarpClass h.choose ε c p.1 p.2 ∧
    FctWarpZeroK kind K4 ε c p.1 p.2) ⟨p, hp⟩

/-- The size statement for the chosen zero pair of any kind (the kind-indexed `fctWarpZero_of_solve`). -/
theorem fctWarpZeroK_of_solve (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) :
    FctWarpZeroStmtK kind (fctWarpT1K kind h) (fctWarpAlphaK kind h) :=
  ⟨h.choose, h.choose_spec.choose, fun _ _ hε hc =>
    ⟨(fctWarpPairK_spec kind h hε hc).1.2.1, (fctWarpPairK_spec kind h hε hc).1.2.2⟩⟩

/-- The kind-indexed zero functional vanishes at the chosen zero pair (`fct:warp-asymp` (1)); the star
case is `fctWarpI_pair`. -/
theorem fctWarpI_pairK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) {ε c : ℝ}
    (hε : kindEps kind ε) (hc : h.choose_spec.choose ≤ c) :
    fctWarpIK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) = 0 :=
  (fctWarpPairK_spec kind h hε hc).2.2

/-- **The Cohn--Elkies zero size** (`fct:warp-asymp` (1), `ε = -1`): `T₁^{CE}` and `α^{CE}` of the
Cohn--Elkies zero pair satisfy `|T₁ − Δ₅| ≤ C c⁻¹`, `|α| ≤ C c^{-2/3}` for `ε = -1`, `c ≥ c₀`. -/
theorem fctWarpZeroStmtK_ce {K4 : ℝ} (hK4 : 1 ≤ K4) :
    FctWarpZeroStmtK .ce (fctWarpT1K .ce (fctWarpSolveStmtK_ce hK4)) (fctWarpAlphaK .ce (fctWarpSolveStmtK_ce hK4)) :=
  fctWarpZeroK_of_solve .ce (fctWarpSolveStmtK_ce hK4)

/-- info: 'FormalResearch.SignUncertainty.fctWarpZeroStmtK_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpZeroStmtK_ce

/-- The kind-indexed zero-pair size data `ZeroPairBounds kind` of a solve (the input of the ray estimates for `kind`); the star
case is `zeroPairBounds_of_solve`. -/
theorem zeroPairBoundsK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) :
    ZeroPairBounds kind (fctWarpL1K kind h) (fctWarpAlphaK kind h) := by
  obtain ⟨C, c₀, hz⟩ := fctWarpZeroK_of_solve kind h
  refine ⟨?_, ⟨C, c₀, fun ε c hε hc => (hz ε c hε hc).2⟩⟩
  exact abs_L1_of_T1 kind (fctWarpT1K kind h) (fctWarpL1K kind h) (fun _ _ => rfl)
    ⟨C, c₀, fun ε c hε hc => (hz ε c hε hc).1⟩

end FormalResearch.SignUncertainty
