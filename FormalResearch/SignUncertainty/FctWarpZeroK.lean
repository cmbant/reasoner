/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctKernelCE

/-!
# Kind-indexed warp zero functional `I^{(H_0)}_ε(L₁, α)` (`fct:s3-warp`, `fct:warp-asymp` (1))

Paper I, `constant_terms_five.tex`, Section 3: `A_ε` and `I_ε(L₁, α)` are defined for `H_0 ∈ {H_*, H_CE}`, with `ε = ±1` for
`H_0 = H_*` and `ε = -1` for `H_0 = H_CE`.  The Lean declarations of `FctWarpZero` are the `H_*` case.

This file adds the kind-indexed versions (suffix `K`, `kind` first), built on `ctHGk` (`FctKernelCE`):
* `fctWarpAK kind K4 ε c L1 α t`, `fctWarpIntegrandK`, `fctWarpIK`, `FctWarpZeroK`, `FctWarpSolveStmtK`;
* `kindEps kind ε`: the sign convention (`ε = ±1` for `.star`, `ε = -1` for `.ce`).

**Proved here.** The star instances are definitional: `fctWarpAK_star`, `fctWarpIntegrandK_star`, `fctWarpIK_star`, `FctWarpZeroK_star`,
`FctWarpSolveStmtK_star` (all `rfl`/`Iff.rfl`), so every existing `H_*` statement is the `.star` instance.

**Not proved here.** `FctWarpSolveStmtK .ce K4` (the CE zero solve, `fct:warp-asymp` (1) for `H_CE`) is not proved; see
`haiku_maince_report.md`, Addendum, the classes (c) of the inventory. The `H_*` zero solve `fctWarpSolve_uncond` is unchanged.

Class: definitional layer; no analytic claim is made for `.ce`.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The sign convention of each kernel: `ε = ±1` for `H_*`, `ε = -1` for `H_CE` (`fct:s3-warp`). -/
def kindEps : StripKernelChoice → ℝ → Prop
  | .star, ε => ε = 1 ∨ ε = -1
  | .ce, ε => ε = -1

/-- The compensator `D^{(H_0)}_{τ₁}` of `fct:comp-D` for the kernel `H_0` (`v = vTotal kind`, `τ₁ = c^{-1/4}`; for `H_CE` the leading
density uses `v₀ = -log r_CE - K₄τ⁴`, through `f0Base .ce`). The `.star` case is `fctDcompAt`. -/
noncomputable def fctDcompAtK (kind : StripKernelChoice) (K4 c α : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (stripCompGExt (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) ζ)

/-- The star compensator is `fctDcompAt`. -/
theorem fctDcompAtK_star (K4 c α : ℝ) (ζ : ℂ) : fctDcompAtK .star K4 c α ζ = fctDcompAt K4 c α ζ := rfl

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

/-- The star instance of the kernel-indexed amplitude is `fctWarpA`. -/
theorem fctWarpAK_star (K4 ε c L1 α : ℝ) (t : ℂ) : fctWarpAK .star K4 ε c L1 α t = fctWarpA K4 ε c L1 α t := rfl

/-- The star instance of the kernel-indexed integrand is `fctWarpIntegrand`. -/
theorem fctWarpIntegrandK_star (K4 ε c L1 α : ℝ) (τ : ℝ) :
    fctWarpIntegrandK .star K4 ε c L1 α τ = fctWarpIntegrand K4 ε c L1 α τ := rfl

/-- The star instance of the kernel-indexed zero functional is `fctWarpI`. -/
theorem fctWarpIK_star (K4 ε c L1 α : ℝ) : fctWarpIK .star K4 ε c L1 α = fctWarpI K4 ε c L1 α := rfl

/-- The star instance of `FctWarpZeroK` is `FctWarpZero`. -/
theorem FctWarpZeroK_star (K4 ε c L1 α : ℝ) : FctWarpZeroK .star K4 ε c L1 α ↔ FctWarpZero K4 ε c L1 α := Iff.rfl

/-- The star instance of `FctWarpSolveStmtK` is `FctWarpSolveStmt`. -/
theorem FctWarpSolveStmtK_star (K4 : ℝ) : FctWarpSolveStmtK .star K4 ↔ FctWarpSolveStmt K4 := Iff.rfl

/-- `kindEps` for the star kernel is the paper's `ε ∈ {±1}`. -/
theorem kindEps_star (ε : ℝ) : kindEps .star ε ↔ (ε = 1 ∨ ε = -1) := Iff.rfl

/-- `kindEps` for the CE kernel is the paper's `ε = -1`. -/
theorem kindEps_ce (ε : ℝ) : kindEps .ce ε ↔ ε = -1 := Iff.rfl

/-- info: 'FormalResearch.SignUncertainty.fctDcompAtK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctDcompAtK_star

/-- info: 'FormalResearch.SignUncertainty.fctWarpAK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpAK_star

/-- info: 'FormalResearch.SignUncertainty.fctWarpIntegrandK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpIntegrandK_star

/-- info: 'FormalResearch.SignUncertainty.fctWarpIK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpIK_star

/-- info: 'FormalResearch.SignUncertainty.FctWarpZeroK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FctWarpZeroK_star

/-- info: 'FormalResearch.SignUncertainty.kindEps_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kindEps_star

/-- info: 'FormalResearch.SignUncertainty.kindEps_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kindEps_ce

/-- info: 'FormalResearch.SignUncertainty.FctWarpSolveStmtK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FctWarpSolveStmtK_star

end FormalResearch.SignUncertainty
