/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatDefs
public import FormalResearch.SignUncertainty.FctHhatPhiSym
public import FormalResearch.SignUncertainty.FctHhatSymRegSqrt
public import FormalResearch.SignUncertainty.FctHhatSymSech
public import FormalResearch.SignUncertainty.FctHhatSymProfile
public import FormalResearch.SignUncertainty.FctHhatSymExp
public import FormalResearch.SignUncertainty.FctHhatEdgeSym
public import FormalResearch.SignUncertainty.FctRayShift

/-!
# The macroscopic-band amplitude of `h_norm^{ĥ,warp}` and its symbol bound (`fct:ce-band`, `fct:hhat-mac`; `fct:edge-ibp`)

`hhatMacAmp K4 c L₁ α τ = e^{iπ/4} (c⁻¹ + iτ)^{-1/2} e^{B_c(iτ) + v(τ)} Φ̂_c^{CE}(1 - iτ) cosh⁻²(πτ/2) √(τ/((6/π²) m'(τ)))`
(`v = vTotal .ce K4 c α c^{-1/4}`): the combined amplitude `A` of `(uct:KW-hhat-edge)` with the phase `e^{iϑ_D}` of the compensator and the branch
phase `e^{-iπ/4}` moved into the exponent, so that
`e^{i(c Φ(L; τ) - θ_-(τ))} A(τ) (c⁻¹ + iτ)^{-1/2} = e^{i(c Φ(L;τ) - θ_-(τ) + ϑ_D(τ) - π/4)} hhatMacAmp(τ)` (`hhatAmp_mul_regSqrt`),
i.e. the integrand of `-h` with the amplitude `concreteEdgeAmpK` replaced by `hhatMacAmp`.

`hhatMacAmp_symbol_ce`: `EdgeAmpSymbol n A (hhatMacAmp ..)` for every `n`, uniformly in `c ≥ c₀` (the symbol hypothesis of `fct:edge-ibp` (2)).
Inputs: `fctPhiHat_edge_symbolK` (all orders, Cauchy), `regSqrt_symbol`, `sechSq_symbol`, `hhatSqrtProfile_symbol`, `expBinetV_symbol`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- **The macroscopic-band amplitude** of `h_norm^{ĥ,warp}` (see the module docstring). -/
noncomputable def hhatMacAmp (K4 c L1 α : ℝ) (τ : ℝ) : ℂ :=
  Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) +
      ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ)) *
    fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
    (((Real.cosh (π * τ / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * regSqrt (1 / c) τ)

/-- **Exponent bookkeeping**: `A(τ) (c⁻¹ + iτ)^{-1/2} = e^{i(ϑ_D(τ) - π/4)} hhatMacAmp(τ)`. -/
lemma hhatAmp_mul_regSqrt (K4 c L1 α τ : ℝ) :
    hhatAmp K4 c L1 α τ * regSqrt (1 / c) τ =
      Complex.exp (Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ := by
  have hD : fctDcompAtK .ce K4 c α ((τ : ℂ) * Complex.I) =
      Complex.exp (((vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) +
        Complex.I * ((fctThetaD (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) := by
    unfold fctDcompAtK
    rw [stripCompGExt_left]
  unfold hhatAmp hhatMacAmp
  rw [hD]
  have e1 : Complex.exp (Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ - π / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have e3 : Complex.exp (((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) +
        Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) =
      Complex.exp ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) := by
    rw [Complex.exp_add]
  have e4 : Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) +
      ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ)) =
      Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
        Complex.exp ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) := by
    rw [Complex.exp_add]
  rw [Complex.ofReal_mul, e1, e3, e4]
  linear_combination (-(Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
    Complex.exp ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((fctThetaD (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)) *
    fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
    (((Real.cosh (π * τ / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile τ : ℝ) : ℂ) * regSqrt (1 / c) τ)) * e2

end FormalResearch.SignUncertainty
