/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctNcBoundsK
public import FormalResearch.SignUncertainty.FctWarpSplitErrors

/-!
# Kind-indexed window multipliers and tail densities (`fct:Wtot-hankel`, `fct:split`)

The kind-indexed forms of the objects of the window and tail splitting: `ctWwarpK`, `ctWg1K`, `ctWtotK` (the multiplier
`W̃^{(H_0),ε}_c`, with `ctHG` replaced by `ctHGk kind`), `fctRightTailK`, `warpMainNoRightDensityK`, `warpMainDensityK`,
`warpLeftTailDensityK`, `warpRightTailDensityK`. Each is a definition: the star case is the star object (the `.star` case is
`rfl`: `ctWwarpK_star`, `ctWg1K_star`, `ctWtotK_star`, ...), and the kind-free objects (`ctWfl`, `ctWbump`, `normDensity`) are used directly.

Class: definitions only.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The value of the CE warp multiplier at the corner `ζ = 1`, where the literal product `Φ̂(ζ) q_λ(1-ζ) D(ζ) (H_CE/G_-)(ζ)` is `0 · ∞`: the continuous
extension `C Φ̂(1) D(0) H_CE(1) e^{-h(0)} λ^{-1/2}` (`(fct:Wce-warp)`: "extended by continuity to the corners"; `ζ^{-1/2}H_CE(ζ)e^{-h(ζ)}(λ+1-ζ)^{-1/2}`
at `ζ = 1`, written as the reflection `-W̃_ĥ^{warp}(0)` of the regularised Fourier-side form `whatMul`, `ctWceCorner_eq`). -/
noncomputable def ctWceCorner (Φ D : ℂ → ℂ) (c : ℝ) : ℂ :=
  ((uctCAi * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * Φ 1 * D 0 *
    (uctHCE 1 * Complex.exp (-outerHbar 0) * (1 - 0 : ℂ) ^ (-(1 / 2 : ℂ)) * (((1 / c : ℝ) : ℂ) + 0) ^ (-(1 / 2 : ℂ)))

/-- `W̃_c^{warp,(kind),ε}` for the splitting function `PhiHat` and the compensator `D`: `-|C_Ai| c^{-5/6} Φ̂(ζ) R(1-ζ) D(ζ) H_0(ζ)/G_-(ζ)`
with the right factor `R = Φ̂` for `.star` (`(fct:Wwarp-hankel)`, the star case is `ctWwarp`) and `R = q_λ` for `.ce`
(`(fct:Wce-warp)`; `ctWwarpK_ce` identifies it with `ceWwarpNegh`). -/
noncomputable def ctWwarpK (kind : StripKernelChoice) (PhiHat D : ℝ → ℝ → ℂ → ℂ) (ε c : ℝ) (ζ : ℂ) : ℂ :=
  match kind with
  | .star =>
    ((uctCAi * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * (PhiHat ε c ζ * ctRightK kind PhiHat ε c (1 - ζ) * D ε c ζ * ctHGk kind ε ζ)
  | .ce =>
    if ζ = 1 then ctWceCorner (PhiHat ε c) (D ε c) c else
    ((uctCAi * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * (PhiHat ε c ζ * ctRightK kind PhiHat ε c (1 - ζ) * D ε c ζ * ctHGk kind ε ζ)

/-- Off the corner `ζ = 1` the value of `ctWwarpK` is the literal product. -/
lemma ctWwarpK_of_ne_one (kind : StripKernelChoice) (PhiHat D : ℝ → ℝ → ℂ → ℂ) (ε c : ℝ) {ζ : ℂ} (hζ : ζ ≠ 1) :
    ctWwarpK kind PhiHat D ε c ζ =
      ((uctCAi * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * (PhiHat ε c ζ * ctRightK kind PhiHat ε c (1 - ζ) * D ε c ζ * ctHGk kind ε ζ) := by
  cases kind <;> simp [ctWwarpK, hζ]

/-- The value of the CE `g_1` seed `ctWg1K .ce` at the corner `ζ = 0`, where `ζ² H_CE(ζ) = π²ζ²/(4 sin²(πζ/2))` is `0/0` (Lean value `0`): the continuous
extension `g̃_1(0) · 1 · e^{-h(0)} (λ+1)^{-1/2} = k (1+1/c)^{-1/2}` of `(fct:Wce-g1)`, since `ζ² H_CE(ζ) → 1`. -/
noncomputable def ctWg1Corner (c : ℝ) : ℂ :=
  ctTg1 0 / (Complex.exp (outerHbar 0) * (((1 / c : ℝ) : ℂ) + 1 - 0) ^ (1 / 2 : ℂ))

/-- The `g̃_1` correction of `(fct:Wtot-hankel)` for the kernel `kind`. `.star`: the symmetric two-profile `(fct:Wg1-exact)` (`ctWg1`,
`ctZK .star ε = uctSeedZ ε`). `.ce`: the single-profile `(fct:Wce-g1)`,
`g̃_1(i c_s c^{1/3} ζ) ζ² H_CE(ζ)/(e^{h(ζ)}(λ+1-ζ)^{1/2})` with `λ = 1/c`, extended by continuity to the corner `ζ = 0` (`ctWg1Corner`). -/
noncomputable def ctWg1K (kind : StripKernelChoice) (ε c : ℝ) (ζ : ℂ) : ℂ :=
  match kind with
  | .star =>
    (seedT 0 (seedScale c : ℂ))⁻¹ *
      (ctZK kind ε ζ * Complex.exp (-outerHbar ζ) *
        (ctTg1 ((seedScale c : ℂ) * ζ) * seedT 0 ((seedScale c : ℂ) * (1 - ζ)) +
          seedT 0 ((seedScale c : ℂ) * ζ) * ctTg1 ((seedScale c : ℂ) * (1 - ζ))))
  | .ce =>
    if ζ = 0 then ctWg1Corner c else
    ctTg1 ((seedScale c : ℂ) * ζ) * (ζ ^ 2 * uctHCE ζ) /
      (Complex.exp (outerHbar ζ) * (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (1 / 2 : ℂ))

/-- Off the corner `ζ = 0` the value of `ctWg1K .ce` is the literal formula `(fct:Wce-g1)`. -/
lemma ctWg1K_ce_of_ne_zero (ε c : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ctWg1K .ce ε c ζ = ctTg1 ((seedScale c : ℂ) * ζ) * (ζ ^ 2 * uctHCE ζ) /
      (Complex.exp (outerHbar ζ) * (((1 / c : ℝ) : ℂ) + 1 - ζ) ^ (1 / 2 : ℂ)) := by
  simp [ctWg1K, hζ]

/-- The total multiplier `W̃_c^{(kind),ε}` of `(fct:Wtot-hankel)` (`warp - d g₁ + η₀ fl + bump`); the star case is `ctWtot`. -/
noncomputable def ctWtotK (kind : StripKernelChoice) (PhiHat D : ℝ → ℝ → ℂ → ℂ) (B : ℝ → ℝ → ℝ → ℝ → ℝ)
    (ε c Kfl K0 K1 Kd : ℝ) (ζ : ℂ) : ℂ :=
  ctWwarpK kind PhiHat D ε c ζ - ((Kd * c ^ (-(13 / 12 : ℝ)) : ℝ) : ℂ) * ctWg1K kind ε c ζ +
    ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWfl Kfl ε c ζ + ctWbump (B ε c K1) ε c ζ

/-- The kind-indexed `warpMainDensity` (star: `warpMainDensity`). -/
noncomputable def warpMainDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      ((c : ℂ) * fctPsiK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) /
        (fctNcK kind h ε c : ℂ) * fctRightK kind h ε c (1 - (τ : ℂ) * Complex.I))).re

/-- The kind-indexed `warpLeftTailDensity` (star: `warpLeftTailDensity`). -/
noncomputable def warpLeftTailDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      (fctLeftTailK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) τ *
        fctRightK kind h ε c (1 - (τ : ℂ) * Complex.I) *
        fctDcompAtK kind K4 c (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) *
        ctHGk kind ε ((τ : ℂ) * Complex.I))).re

/-- The kind-indexed `warpRightTailDensity` (star: `warpRightTailDensity`). -/
noncomputable def warpRightTailDensityK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) (ε c ξ : ℝ) : ℝ :=
  (uctCAi * c ^ (-(1 / 2 : ℝ)) / (2 * π)) *
    (∫ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) ξ *
      ((c : ℂ) * fctPsiK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) ((τ : ℂ) * Complex.I) /
        (fctNcK kind h ε c : ℂ) * ((fctRightConstK kind c : ℂ) * fctRightTailK kind h ε c τ))).re

/-- The star case of `warpMainNoRightDensityK` is `warpMainNoRightDensity` (`R(1) = 1`). -/
lemma warpMainNoRightDensityK_star {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c ξ : ℝ) :
    warpMainNoRightDensityK StripKernelChoice.star h ε c ξ = warpMainNoRightDensity h ε c ξ := by
  unfold warpMainNoRightDensityK warpMainNoRightDensity
  simp only [fctRightConstK, Complex.ofReal_one, mul_one]
  rfl

/-- The star case of `warpRightTailDensityK` is `warpRightTailDensity` (`R(1) = 1`). -/
lemma warpRightTailDensityK_star {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c ξ : ℝ) :
    warpRightTailDensityK StripKernelChoice.star h ε c ξ = warpRightTailDensity h ε c ξ := by
  unfold warpRightTailDensityK warpRightTailDensity
  simp only [fctRightConstK, Complex.ofReal_one, one_mul]
  rfl

end FormalResearch.SignUncertainty
