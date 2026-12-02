/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpInnerDerivs
public import FormalResearch.SignUncertainty.FctWarpFJClass
public import FormalResearch.SignUncertainty.FctWarpContraction
public import FormalResearch.SignUncertainty.FctWarpZero

/-!
# Unconditional zero solve `fct:warp-asymp` (1) (`FctWarpSolveStmt`)

Proves `fctWarpSolve_uncond {K4 : ℝ} (hK4 : 1 ≤ K4) : FctWarpSolveStmt K4` (Paper I,
Proposition `fct:warp-asymp` (1)) via:
* Total differentiability of `fctWarpI K4 ε c` from continuous partial derivatives
  (`hasDerivAt_fctWarpI_L`, `hasDerivAt_fctWarpI_alpha` + `continuousAt_of_dominated`).
* Local inverse derivative of the chart `Ψ = fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ)))` on
  `W.I ×ˢ W.J` (`FctWarpFJCenter`, `FctPhaseBox.fctChart_injOn`, `ContDiffAt.localInverse`).
* Constant invertible leading Jacobian `M` in `(Re, Im)` matching
  `(I * deriv fctG0 (airyZero 1), -I * warpC2Star * iteratedDeriv 2 fctG0 (airyZero 1))`,
  and contraction via `fctWarpI_zero_residual`, `fctWarpI_derivL_at_a1_err`,
  `fctWarpI_derivAlpha_at_a1_err`, and `fct_zero_of_chart`.
* Classification via `fctWarpClass_of_chart` and `fctWarpFJ_of_class`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real ContDiff Interval
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment

public import FormalResearch.SignUncertainty.FctWarpSolveK

namespace FormalResearch.SignUncertainty


/-! ### 1. Linear maps, complex-to-pair equivalence, and `C¹` from continuous partials -/

private lemma hasFDerivAt_of_continuousAt_partials {f : ℝ × ℝ → ℂ} {dL dA : ℝ × ℝ → ℂ} {p₀ : ℝ × ℝ}
    (hL : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => f (s, y)) (dL (x, y)) x)
    (hA : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => f (x, t)) (dA (x, y)) y)
    (hcL : ContinuousAt dL p₀) (hcA : ContinuousAt dA p₀) :
    HasFDerivAt f (clmFromCols (dL p₀) (dA p₀)) p₀ :=
  hasFDerivAt_of_continuousAt_partialsK .star hL hA hcL hcA

private lemma fctWarpIntegrand_continuous_param {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    {τ : ℝ} (_hτ : 0 < τ) :
    Continuous (fun p : ℝ × ℝ => fctWarpIntegrand K4 ε c p.1 p.2 τ) :=
  fctWarpIntegrand_continuous_paramK .star hK4 hc hτ₁ _hτ

private lemma hasFDerivAt_fctWarpI {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (p₀ : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => fctWarpI K4 ε c p.1 p.2)
      (clmFromCols
        (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivL K4 ε c p₀.1 p₀.2 τ)
        (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivAlpha K4 ε c p₀.1 p₀.2 τ)) p₀ :=
  hasFDerivAt_fctWarpIK .star hK4 hε hc1 hτ₁ p₀

private lemma fctChart_inv_hasFDerivAt {K4 ε c : ℝ} (W : FctWarpChartData K4 ε c)
    (hc0 : 0 < c) {y : ℝ × ℝ}
    (hy : (airyZero 1, (0 : ℝ)) + y ∈
      fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ))) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) ''
        (Ioo (W.L_ctr / 2) (2 * W.L_ctr) ×ˢ
          Ioo (-(3 / 2 * c ^ (-(1 / 2 : ℝ)))) (3 / 2 * c ^ (-(1 / 2 : ℝ))))) :
    let I := Ioo (W.L_ctr / 2) (2 * W.L_ctr)
    let J := Ioo (-(3 / 2 * c ^ (-(1 / 2 : ℝ)))) (3 / 2 * c ^ (-(1 / 2 : ℝ)))
    let Ψ := fctChart (fctKappa c) (c ^ (-(2 / 3 : ℝ))) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S)
    let q := (airyZero 1, (0 : ℝ)) + y
    let p := Function.invFunOn Ψ (I ×ˢ J) q
    let uL := FctPhaseBox.uL (fctKappa c) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) p
    let uA := FctPhaseBox.uAlpha (fctKappa c) (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) p
    let lam := c ^ (-(2 / 3 : ℝ))
    p ∈ I ×ˢ J ∧ Ψ p = q ∧
      ∀ (huL : uL ≠ 0) (hlam : lam ≠ 0),
        HasFDerivAt (Function.invFunOn Ψ (I ×ˢ J))
          ((invChartDerivEquiv uL uA lam huL hlam).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
  fctChart_inv_hasFDerivAtK .star W hc0 hy

private lemma concrete_uAlpha_bound {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C_uA : ℝ, 0 ≤ C_uA ∧
      ∀ {c : ℝ} {W : FctWarpChartData K4 ε c} {p : ℝ × ℝ},
        100 ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        W.S = concreteBoxS K4 ε c →
        p ∈ concretePhaseDom W.ellMin ε c →
        |-fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) p - airyZero 1| ≤
          c ^ (-(7 / 6 : ℝ)) →
        |c ^ (2 / 3 : ℝ) * FctPhaseBox.uAlpha (fctKappa c) (concretePhiTilde K4 ε c)
            (concreteTau0 ε c W.S) p| ≤ C_uA * c ^ (-(3 / 4 : ℝ)) :=
  concrete_uAlpha_boundK .star hK4

private noncomputable def warpG (K4 ε c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  warpGK .star K4 ε c p

private noncomputable def warpN (K4 ε c : ℝ) (W : FctWarpChartData K4 ε c) (y : ℝ × ℝ) : ℝ × ℝ :=
  warpNK .star K4 ε c W y

private lemma warpN_deriv_bound {K4 ε c : ℝ} (C_DL C_DA C_uA : ℝ)
    (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc100 : 100 ≤ c)
    (hc_tauLim : c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hK4t : K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1)
    (hCDL0 : 0 ≤ C_DL) (hCuA0 : 0 ≤ C_uA)
    (hdL_spec : ∀ {c' L1 α : ℝ}, (concreteInnerFamily K4 ε).adm c' L1 α → c' = c →
      ‖((warpN0 c / (-fctKappa c * (concreteBoxS K4 ε c).V
        ((concreteEll1 ε c L1, 1, α), (concreteBoxS K4 ε c).A (concreteEll1 ε c L1, 1, α))) : ℝ) : ℂ) *
        (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivL K4 ε c L1 α τ) -
        Complex.I * deriv fctG0 (airyZero 1)‖ ≤ C_DL * c ^ (-(1 / 2 : ℝ)))
    (hdA_spec : ∀ {L1 α : ℝ}, (concreteInnerFamily K4 ε).adm c L1 α →
      ‖((c ^ (2 / 3 : ℝ) * warpN0 c : ℝ) : ℂ) *
        (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivAlpha K4 ε c L1 α τ) -
        (-Complex.I * ((warpC2Star : ℝ) : ℂ) * iteratedDeriv 2 fctG0 (airyZero 1))‖ ≤
        C_DA * c ^ (-(1 / 2 : ℝ)))
    (huA_spec : ∀ {W : FctWarpChartData K4 ε c} {p : ℝ × ℝ},
      W.S = concreteBoxS K4 ε c → p ∈ concretePhaseDom W.ellMin ε c →
      |-fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c W.S) p - airyZero 1| ≤
        c ^ (-(7 / 6 : ℝ)) →
      |c ^ (2 / 3 : ℝ) * FctPhaseBox.uAlpha (fctKappa c) (concretePhiTilde K4 ε c)
          (concreteTau0 ε c W.S) p| ≤ C_uA * c ^ (-(3 / 4 : ℝ)))
    (W : FctWarpChartData K4 ε c) (hWS : W.S = concreteBoxS K4 ε c) (hWell : W.ellMin = pbellMin)
    {y : ℝ × ℝ} (hy : y ∈ closedBall (0 : ℝ × ℝ) (c ^ (-(7 / 6 : ℝ)))) :
    ∃ D_N : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivWithinAt (warpN K4 ε c W) D_N (closedBall (0 : ℝ × ℝ) (c ^ (-(7 / 6 : ℝ)))) y ∧
      ‖D_N‖ ≤ (C_DL + C_DA + C_uA * (‖Complex.I * deriv fctG0 (airyZero 1)‖ + C_DL)) * c ^ (-(1 / 2 : ℝ)) :=
  warpN_deriv_boundK .star C_DL C_DA C_uA hK4 hε hc100 hc_tauLim hτD hK4t hCDL0 hCuA0 hdL_spec hdA_spec huA_spec W hWS hWell hy

/-- **Unconditional `fct:warp-asymp` (1)** (Paper I, Proposition `fct:warp-asymp` (1)). -/
theorem fctWarpSolve_uncond {K4 : ℝ} (hK4 : 1 ≤ K4) : FctWarpSolveStmt K4 :=
  fctWarpSolve_uncondK .star hK4


/-- info: 'FormalResearch.SignUncertainty.fctWarpSolve_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpSolve_uncond

end FormalResearch.SignUncertainty

