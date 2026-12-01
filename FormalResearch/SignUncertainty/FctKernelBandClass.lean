/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelCE

/-!
# The kernel-factor facts of the splitting layer (a bundle, for every kernel)

The splitting layer (`fct:splitting`, `fct:F-38-bnd`, the ray estimates of `fct:splitting` (1)) uses the kernel factor
`ctHGk kind ε = H_0/G_ε` only through finitely many facts: continuity, holomorphy on the strip, conjugation symmetry, the norm
formula, nonvanishing on the band, the near and far bounds, the two-sided band bound and the inverse near-zero bound.

`KernelBandFacts kind` bundles them, for all `ε` (`ctZK .ce` does not depend on `ε`; for `.star` the facts hold for all `ε`).
The star instance is built from the star lemmas (`ctHG_*`) and the CE instance from `FctKernelCEBand`; a kind-generic lemma takes
the bundle as an explicit argument, so the star names are wrappers that pass the star bundle.

Class: definitions (no mathematical content).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The facts about the strip kernel factor `ctHGk kind ε = H_0/G_ε` used by the splitting layer, for every `ε`. -/
structure KernelBandFacts (kind : StripKernelChoice) : Prop where
  /-- Continuity on `closedStrip ∖ {0, 1}`. -/
  cont : ∀ ε : ℝ, ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}
  /-- Holomorphy on the open strip. -/
  diff : ∀ ε : ℝ, DifferentiableOn ℂ (ctHGk kind ε) strip
  /-- Conjugation symmetry on the closed strip. -/
  conj : ∀ ε : ℝ, ∀ {ζ : ℂ}, ζ ∈ closedStrip → ctHGk kind ε (starRingEnd ℂ ζ) = starRingEnd ℂ (ctHGk kind ε ζ)
  /-- The norm formula through the regularised factor `ctZK`. -/
  norm_eq : ∀ ε : ℝ, ∀ {ζ : ℂ}, ζ ≠ 0 → 1 - ζ ≠ 0 →
    ‖ctHGk kind ε ζ‖ = ‖ctZK kind ε ζ * Complex.exp (-outerHbar ζ)‖ / (‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ))
  /-- Nonvanishing on the open band `0 < Re ζ < 1/2`. -/
  ne_band : ∀ ε : ℝ, ∀ {ζ : ℂ}, 0 < ζ.re → ζ.re < 1 / 2 → ctHGk kind ε ζ ≠ 0
  /-- Nonvanishing on `0 ≤ Re ζ < 1/2`, `ζ ≠ 0`. -/
  ne_closed : ∀ ε : ℝ, ∀ {ζ : ℂ}, 0 ≤ ζ.re → ζ.re < 1 / 2 → ζ ≠ 0 → ctHGk kind ε ζ ≠ 0
  /-- The near bound at `0`. -/
  near : ∀ ε : ℝ, ∃ MH : ℝ, 0 ≤ MH ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 2 →
    ‖ctHGk kind ε ζ‖ ≤ MH * ‖ζ‖ ^ (-(5 / 2 : ℝ))
  /-- The far bound. -/
  far : ∀ ε : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ closedStrip, 1 / 2 ≤ |ζ.im| →
    ‖ctHGk kind ε ζ‖ ≤ K * ((1 + |ζ.im|) ^ 6 * Real.exp (-(π * |ζ.im|)))
  /-- The two-sided band bound (the two clauses of `ctHG_band_two_sided`), with constants uniform in `ε`. -/
  band : ∃ cHG CHG : ℝ, 0 < cHG ∧ 0 < CHG ∧
    (∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → 1 / 4 ≤ t.re → t.re ≤ 15 / 32 →
      cHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk kind ε t‖ ∧
        ‖ctHGk kind ε t‖ ≤ CHG * (1 + |t.im|) * Real.exp (-(π * |t.im|))) ∧
    (∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → t.re ≤ 15 / 32 → 1 ≤ |t.im| →
      cHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk kind ε t‖ ∧
        ‖ctHGk kind ε t‖ ≤ CHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)))
  /-- The inverse near-zero bound. -/
  inv_near : ∀ ε : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 4 →
    ‖(ctHGk kind ε ζ)⁻¹‖ ≤ M * ‖ζ‖ ^ (5 / 2 : ℝ)

end FormalResearch.SignUncertainty
