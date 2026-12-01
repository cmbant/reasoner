/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctMainCEBump
public import FormalResearch.SignUncertainty.UctCeBand

/-!
# The Fourier-side warp datum of the Cohn--Elkies pair (`fct:ce-band`, component (D) of `main_ce`): definitions

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, `fct:sec5`, proof of `fct:ce-band`, paragraph
"Band and Airy-window positivity of `ĥ_c`".

* `fctNcCK`, `fctBetaCK`, `fctPhiHatAtK`: the kind-generic splitting function `Φ̂_c = Φ^warp_c/N_c + β_c q₁`
  (`(fct:Phihat-def)`), the exact analogue of `fctPhiHatAt` for the kernel `kind` (`fctPhiHatAtK .star = fctPhiHatAt`).
* `hhatSqrtProfile τ = √(|τ| / (6/π² · m'(|τ|)))` (value `1` at `τ = 0`, the limit).
* `hhatAmp K4 c L1 α`: the combined amplitude `A(τ) = e^{B_c(iτ)} D^{CE}_{τ₁}(iτ) Φ̂_c^{CE}(1 - iτ) cosh⁻²(πτ/2) √(τ/(6/π² m'(τ)))`
  of the factorization `(uct:KW-hhat-edge)` for `W̃_ĥ^{warp}`, with `Φ̂_c^{CE}` at the sign `ε = -1`.
* `hhatWarpC h c L = h_norm^{ĥ,warp}(L)` (`uctHnormCE c L (hhatAmpCE h c)`), for the CE zero pair of `h : FctWarpSolveStmtK .ce K4`.
* `hhatIoscD h c u = I_osc^{ĥ,D^{CE}}(u) = e^{v(τ₀(u))} I_osc^{ĥ}(u)` (`I_osc^{ĥ} = uctIoscH`).

Class: definitions only.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `N_c = Φ^warp_c(1)` (complex form) for the kernel `kind` (`fctNcC` is the star case). -/
noncomputable def fctNcCK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) : ℂ :=
  fctPhiWarpK kind K4 ε c L1 α 1

/-- `β_c = Φ^warp_c'(1)/N_c` for the kernel `kind` (`fctBetaC` is the star case). -/
noncomputable def fctBetaCK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) : ℂ :=
  deriv (fctPhiWarpK kind K4 ε c L1 α) 1 / fctNcCK kind K4 ε c L1 α

/-- `Φ̂_c = Φ^warp_c/N_c + β_c q₁` (`(fct:Phihat-def)`) for the kernel `kind`; `fctPhiHatAt` is the case `kind = .star`. -/
noncomputable def fctPhiHatAtK (kind : StripKernelChoice) (K4 ε c L1 α : ℝ) (ζ : ℂ) : ℂ :=
  fctPhiWarpK kind K4 ε c L1 α ζ / fctNcCK kind K4 ε c L1 α + fctBetaCK kind K4 ε c L1 α * fctQ1 ζ

/-- The star case of `fctNcCK` is `fctNcC` (definitional). -/
theorem fctNcCK_star (K4 ε c L1 α : ℝ) : fctNcCK .star K4 ε c L1 α = fctNcC K4 ε c L1 α := rfl

/-- The star case of `fctBetaCK` is `fctBetaC` (definitional). -/
theorem fctBetaCK_star (K4 ε c L1 α : ℝ) : fctBetaCK .star K4 ε c L1 α = fctBetaC K4 ε c L1 α := rfl

/-- The star case of `fctPhiHatAtK` is `fctPhiHatAt` (definitional). -/
theorem fctPhiHatAtK_star (K4 ε c L1 α : ℝ) (ζ : ℂ) :
    fctPhiHatAtK .star K4 ε c L1 α ζ = fctPhiHatAt K4 ε c L1 α ζ := rfl


/-- **`Φ̂_c`** of `fct:splitting` for the chosen zero pair of the kernel `kind` (`fctPhiHat h` is the star case). -/
noncomputable def fctPhiHatK (kind : StripKernelChoice) {K4 : ℝ} (h : FctWarpSolveStmtK kind K4) : ℝ → ℝ → ℂ → ℂ :=
  fun ε c => fctPhiHatAtK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)

/-- `√(|τ| / (6/π² · m'(|τ|)))`, the square-root profile of the combined amplitude `A`, with the value `1` at `τ = 0`
(the limit: `m'(τ) = π² τ/6 · (1 + O(τ²))`).  Positive and even; smooth on `ℝ` (not asserted here). -/
noncomputable def hhatSqrtProfile (τ : ℝ) : ℝ :=
  if τ = 0 then 1 else Real.sqrt (|τ| / (6 / π ^ 2 * uctMderiv |τ|))

/-- **The combined amplitude** `A(τ) = M_c^{ĥ,D}(τ) e^{iϑ_D(τ)}
 = e^{B_c(iτ)} D_{τ₁}^{CE}(iτ) Φ̂_c^{CE}(1 - iτ) cosh⁻²(πτ/2) √(τ/(6/π² m'(τ)))` of `(uct:KW-hhat-edge)` for `W̃_ĥ^{warp}`
(`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`"), for the zero pair `(L₁, α)`, the sign `ε = -1` and `H_0 = H_CE`.
`B_c(iτ)` is `binetDiff c (iτ)` (as in `concreteEdgeAmpK`). -/
noncomputable def hhatAmp (K4 c L1 α : ℝ) (τ : ℝ) : ℂ :=
  Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
    fctDcompAtK .ce K4 c α ((τ : ℂ) * Complex.I) *
    fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
    (((Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ : ℝ) : ℂ)

/-- `hhatAmp` for the CE zero pair `(L₁, α) = (fctWarpL1K .ce h (-1) c, fctWarpAlphaK .ce h (-1) c)` of `h : FctWarpSolveStmtK .ce K4`. -/
noncomputable def hhatAmpCE {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) : ℝ → ℂ :=
  hhatAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)

/-- **`h_norm^{ĥ,warp}(L)`**: the normalised density `uctHnormCE c L A` of the warped Fourier-side seed `W̃_ĥ^{warp}`,
`A = hhatAmpCE h c` (complex; it is real in the Airy window, see `FctHhatWinStmt`). -/
noncomputable def hhatWarpC {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c L : ℝ) : ℂ :=
  uctHnormCE c L (hhatAmpCE h c)

/-- **`I_osc^{ĥ,D^{CE}}(u) = e^{v(τ₀(u))} I_osc^{ĥ}(u)`** (`I_osc^{ĥ,D^{CE}}(m(t)) := e^{v(t)} I_osc^{ĥ}(m(t))`,
`(fct:Bh-def)`), `v = vTotal .ce` at the CE zero value `α`, `τ₁ = c^{-1/4}`; `I_osc^{ĥ} = uctIoscH`. -/
noncomputable def hhatIoscD {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c u : ℝ) : ℝ :=
  Real.exp (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) (tau0 u)) * uctIoscH u

end FormalResearch.SignUncertainty
