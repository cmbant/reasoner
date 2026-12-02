/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctDcomp
public import FormalResearch.SignUncertainty.FctPhiKillCore
public import FormalResearch.SignUncertainty.FctMainHankelDefs
public import FormalResearch.CohnElkies.MellinKernel
public import FormalResearch.SignUncertainty.FctKernelCE
public import FormalResearch.SignUncertainty.FctKindEps

/-!
# Kind-indexed zero-solve definitions (kind-free leaf below `FctWarpZero`)

`fctXi1`, `FctWarpClass`, the kind-indexed amplitude, integrand and `I`, `FctWarpZeroK`, `FctWarpSolveStmtK`, and the chosen
zero pair `fctWarpPairK`, `fctWarpT1K`, `fctWarpL1K`, `fctWarpAlphaK`.  Moved here from `FctWarpZero`, `FctWarpZeroK` and
`FctWarpPairKDefs` so that the star zero solve (`FctWarpZero`) can state its kind-indexed form in the same tree.
The star bridges stay in their modules.  Class: definitions only.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `ξ₁ = e^{L₁}/π²` (`fct:s3-warp`). -/
noncomputable def fctXi1 (L1 : ℝ) : ℝ := Real.exp L1 / π ^ 2

/-- The uniqueness class of `fct:warp-asymp` (1): `L₁ > 0` (the domain of `I_ε`), `|T₁ − Δ₅^ε(c)| ≤ C c⁻¹` with `T₁ = (c/π²) e^{L₁}`,
`|α| ≤ C c^{-2/3}`. -/
def FctWarpClass (C ε c L1 α : ℝ) : Prop :=
  0 < L1 ∧ |c / π ^ 2 * Real.exp L1 - ctDelta5 ε c| ≤ C * c⁻¹ ∧ |α| ≤ C * c ^ (-(2 / 3 : ℝ))

/-- `A^{(H_0)}_ε(t) = (g_tan(t) + L₁ φ_kill(t; a)) D^{(H_0)}_{τ₁}(t) H_0(t)/G_ε(t)` (`(fct:A-Psi-def)`), `.star` case `fctWarpA`. -/
noncomputable def fctWarpAK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) (t : ℂ) : ℂ :=
  (stripG t + (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) t) * fctDcompAtK kind K4 c α t * ctHGk kind ε t

/-- The integrand `τ ↦ K₀(iτ, ξ₁) A^{(H_0)}_ε(iτ)`, `.star` case `fctWarpIntegrand`. -/
noncomputable def fctWarpIntegrandK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) (τ : ℝ) : ℂ :=
  mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I)

/-- `I^{(H_0)}_ε(L₁, α) = i ∫₀^∞ K₀(iτ, ξ₁) A^{(H_0)}_ε(iτ) dτ`, `.star` case `fctWarpI`. -/
noncomputable def fctWarpIK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) : ℂ :=
  Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandK kind K4 ε c L1 α τ

/-- `I^{(H_0)}_ε(L₁, α) = 0` with the integral convergent, `.star` case `FctWarpZero`. -/
def FctWarpZeroK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) : Prop :=
  IntegrableOn (fctWarpIntegrandK kind K4 ε c L1 α) (Ioi (0 : ℝ)) ∧ fctWarpIK kind K4 ε c L1 α = 0

/-- `fct:warp-asymp` (1) for the kernel `kind`: exactly one zero pair in the class `FctWarpClass` for `kindEps` signs and `c ≥ c₀`.
`.star` case `FctWarpSolveStmt`. -/
def FctWarpSolveStmtK (kind : StripKernelChoice) (K4 : ℝ) : Prop :=
  ∃ C c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
    ∃! p : ℝ × ℝ, FctWarpClass C ε c p.1 p.2 ∧ FctWarpZeroK kind K4 ε c p.1 p.2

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

end FormalResearch.SignUncertainty
