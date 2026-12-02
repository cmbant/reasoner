/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdAlg
public import FormalResearch.SignUncertainty.FctWarpMacRSharp
public import FormalResearch.SignUncertainty.FctWarpMacThetaRest
public import FormalResearch.SignUncertainty.FctWarpMidTau0

/-!
# Macroscopic band `fct:warp-asymp` (3): exact relations at the saddle

`sad_rel`: at `s > 0`, `R̃(s) = m(s) + c⁻¹ (θ_ε'(s) - ϑ_D'(s) - B'(s))` and
`R̃'(s) = m'(s) + c⁻¹ (θ_ε''(s) - ϑ_D''(s) - B''(s))` (`ϑ_D = fctThetaD vTotal`, `B = binetPhase`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

lemma sad_rel (kind : StripKernelChoice) : ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {K4 ε c α s : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 0 < s →
    farRt kind K4 ε c α s = uctM s + c⁻¹ * (deriv (outerTheta ε) s -
        deriv (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))))) s -
        deriv (binetPhase c) s) ∧
    deriv (farRt kind K4 ε c α) s = uctMderiv s + c⁻¹ * (iteratedDeriv 2 (outerTheta ε) s -
        iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))))) s -
        iteratedDeriv 2 (binetPhase c) s) := by
  obtain ⟨K, c₀, hK0, hc₀, hfar⟩ := farR_boundsK kind 0
  refine ⟨c₀, hc₀, fun {K4 ε c α s} hK4 hε hc hτD hK4τ hα hs => ?_⟩
  have hα2 : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have := sq_nonneg (c ^ (-(1 / 4 : ℝ))); linarith only [hα, this]
  have hc16 : 16 ≤ c := hc₀.trans hc
  have hc1 : 1 ≤ c := by linarith only [hc16]
  obtain ⟨hcd, -, -⟩ := hfar hK4 hε hc hτD hK4τ hα2
  have hfd : HasDerivAt (farRK kind K4 ε c α) (iteratedDeriv 1 (farRK kind K4 ε c α) s) s := by
    rw [iteratedDeriv_one]
    exact ((hcd.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hbp := binetPhase_contDiff kind hc1
  have hdbp : ContDiff ℝ ∞ (deriv (binetPhase c)) := (contDiff_infty_iff_deriv.mp hbp).2
  have hbd : HasDerivAt (fun t => c⁻¹ * deriv (binetPhase c) t) (c⁻¹ * iteratedDeriv 2 (binetPhase c) s) s := by
    have h := ((hdbp.differentiable (by simp)) s).hasDerivAt.const_mul c⁻¹
    rwa [show iteratedDeriv 2 (binetPhase c) s = deriv (deriv (binetPhase c)) s by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hR := iteratedDeriv_farR_eq kind hK4 hε hc16 hτD hK4τ (by simpa using hα2) 0 hs
  have hR1 := iteratedDeriv_farR_eq kind hK4 hε hc16 hτD hK4τ (by simpa using hα2) 1 hs
  refine ⟨?_, ?_⟩
  · unfold farRt
    have h0 : farRK kind K4 ε c α s = uctM s + c⁻¹ * deriv (outerTheta ε) s -
        c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))))) s := rfl
    rw [h0]; ring
  · have : deriv (farRt kind K4 ε c α) s = iteratedDeriv 1 (farRK kind K4 ε c α) s -
        c⁻¹ * iteratedDeriv 2 (binetPhase c) s := (hfd.sub hbd).deriv
    rw [this, hR1]
    have hm : iteratedDeriv 1 uctM s = uctMderiv s := by
      rw [iteratedDeriv_one]; exact (hasDerivAt_uctM hs).deriv
    rw [hm]; ring

end FormalResearch.SignUncertainty
