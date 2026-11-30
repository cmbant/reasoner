/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelCEBounds
public import FormalResearch.SignUncertainty.FctLeftEdgeBound

/-!
# The H-factor interface of the warp integrand, for both strip kernels

Paper I, `constant_terms_five.tex`, Section 3 (`(fct:A-Psi-def)`): the integrand of `I_ε(L₁, α)` is `K₀ · (g_tan + L₁φ_kill) · D · H_0/G_ε`
with `H_0 ∈ {H_*, H_CE}`. The analytic facts used by the integrability and continuity proofs of `FctWarpIntegrand` concern only the
factor `ctHGk kind ε` (`FctKernelCE`); they are collected in the class `KernelHBounds kind ε`:

* `cont`: continuity on the closed strip away from `0, 1`;
* `imag_near`: the bound `‖ctHGk kind ε (τ i)‖ ≤ Cn τ^{-5/2}` for `0 < τ ≤ 2`;
* `far`: the decay `‖ctHGk kind ε ζ‖ ≤ K (1+|Im ζ|)⁶ e^{-π|Im ζ|}` on the closed strip for `|Im ζ| ≥ 1/2`.

**Instances.** `kernelHBounds_star ε` (the `H_*` facts of `FctWarpAdmiss` and `FctLeftEdgeBound`, for `ctHGk .star = ctHG`) and
`kernelHBounds_ce ε` (`FctKernelCEBounds`). Both are proved, unconditional; the CE instance holds for every `ε` because `ctHGk .ce ε` does
not depend on `ε` (the paper uses `ε = -1` only). The integrability lemmas take `[KernelHBounds kind ε]`, so star statements are instances.

Class: proved, unconditional.
-/
@[expose] public section

open Set
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The analytic facts about the strip-kernel factor `ctHGk kind ε` used by the warp integrand (`fct:A-Psi-def`). -/
class KernelHBounds (kind : StripKernelChoice) (ε : ℝ) : Prop where
  cont : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}
  imag_near : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 2 →
    ‖ctHGk kind ε ((τ : ℂ) * Complex.I)‖ ≤ Cn * τ ^ (-(5 / 2 : ℝ))
  far : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ closedStrip, 1 / 2 ≤ |ζ.im| →
    ‖ctHGk kind ε ζ‖ ≤ K * ((1 + |ζ.im|) ^ 6 * Real.exp (-(π * |ζ.im|)))

/-- The `H_*` instance: `ctHGk .star ε = ctHG ε`. -/
instance kernelHBounds_star (ε : ℝ) : KernelHBounds .star ε where
  cont := ctHG_continuousOn ε
  imag_near := by
    obtain ⟨Cn, C_inv, hCn, -, h⟩ := ctHG_imag_near_bounds ε
    exact ⟨Cn, hCn, fun τ h1 h2 => (h τ h1 h2).1⟩
  far := ctHG_far ε

/-- The CE instance: `ctHGk .ce ε` (the paper's `H_CE/G_-`, `ε = -1`), for every `ε` since the CE factor does not depend on `ε`. -/
instance kernelHBounds_ce (ε : ℝ) : KernelHBounds .ce ε where
  cont := ctHGk_ce_continuousOn
  imag_near := ctHGk_ce_imag_near
  far := ctHGk_ce_far

end FormalResearch.SignUncertainty
