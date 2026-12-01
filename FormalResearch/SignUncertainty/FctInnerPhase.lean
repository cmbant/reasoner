/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctConcreteCfu
public import FormalResearch.SignUncertainty.FctInnerEdgeK
public import FormalResearch.SignUncertainty.FctPhaseBoxK
public import FormalResearch.SignUncertainty.FctInnerCoord
public import FormalResearch.SignUncertainty.FctInnerB1
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.CtBoasFreeze
public import FormalResearch.SignUncertainty.UctSeedEdgeKW

/-!
# Concrete edge reduction and `FctPhaseBox` for `concretePhiTilde` (`fct:warp-asymp`, `fct:inner-symbols` (b1))

Paper I (`constant_terms_five.tex`):
* `fctWarpIntegrand_eq_edge`: exact imaginary-axis factorization
  `K₀(iτ, ξ₁) A_ε(iτ) = exp(i(c Φ̃(τ; L₁, α) - π/4)) · a(τ)` on `τ > 0` (`(fct:K0A-edge)` / `(fct:inner-symbols)` (b));
* `fctWarpIntegrand_eq_inner_edge`: on `0 < τ ≤ 2 τ₁`, substituting `v = -log r₀ - K₄ τ⁴ + v₁ + α τ²` from
  `fct_comp_D_part1` simplifies `a(τ)` to `(π²/12) √(m'(τ)/(2 m(τ))) exp(B_c(iτ) - K₄ τ⁴ + v₁(τ) + α τ²) (1 - L₁ φ_kill / m)`
  (matching `(fct:inner-symbols)` (b3));
* `concretePhaseDom`, `concreteTau0`, `concretePhaseBox_exist`: instantiates `FctPhaseBox (concretePhiTilde K4 ε c)`
  together with `τ̃₀ < 2 τ₁`, the exact envelope derivatives `∂_{L₁} ã = S.V (A)` and `∂_α ã = c⁻¹ ϑ^{(1)}(τ̃₀)/√ã`,
  and the `(b1)` quantitative bounds.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### 1. Exact edge factorization of `fctWarpIntegrand` -/

/-- Exact edge amplitude `a(τ)` on `τ > 0` (the `.star` instance of `concreteEdgeAmpK`). -/
noncomputable def concreteEdgeAmp (K4 c L1 α τ : ℝ) : ℂ := concreteEdgeAmpK .star K4 c L1 α τ

/-- **`(fct:K0A-edge)` / `(fct:inner-symbols)` (b)**: exact imaginary-axis factorization of `fctWarpIntegrand`
for every `τ > 0` (`ε = ±1`, `0 < c`); the `.star` instance of `fctWarpIntegrandK_eq_edge`. -/
theorem fctWarpIntegrand_eq_edge {K4 ε c L1 α τ : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hτ : 0 < τ) :
    fctWarpIntegrand K4 ε c L1 α τ =
      Complex.exp (Complex.I * ((c * concretePhiTilde K4 ε c τ (L1, α) - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmp K4 c L1 α τ :=
  fctWarpIntegrandK_eq_edge .star hε hc hτ


/-- Inner simplification of `concreteEdgeAmp` on `0 < τ ≤ 2 τ₁` (the `.star` instance of `concreteEdgeAmpK_inner`). -/
theorem concreteEdgeAmp_inner {K4 c L1 α τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hα : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ)
    (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    concreteEdgeAmp K4 c L1 α τ =
      (((π ^ 2 / 12) * Real.sqrt (uctMderiv τ / (2 * uctM τ)) : ℝ) : ℂ) *
        Complex.exp (-((K4 * τ ^ 4 : ℝ) : ℂ) + (v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) τ : ℂ) +
          ((α * τ ^ 2 : ℝ) : ℂ) + FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
        ((1 : ℂ) - (L1 : ℂ) * phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))  :=
  concreteEdgeAmpK_inner .star hK4 hc hτ₁ hα hτ0 hτ2

set_option maxHeartbeats 400000 in
/-- **Instantiation of `FctPhaseBox` and `(b1)` data** for `concretePhiTilde K4 ε c`,
with all structural constants `(ellMin, τ_lim_box)` independent of `(K4, ε, c)` for `K4 τ₁² ≤ 1`. -/
theorem concretePhaseBox_exist :
    ∃ (M_cfu cV C0 ellMin τ_lim_box : ℝ),
      0 ≤ M_cfu ∧ 0 ≤ cV ∧ 0 ≤ C0 ∧ 0 < ellMin ∧ 0 < τ_lim_box ∧ τ_lim_box ≤ 1 / 20 ∧
      ∀ {K4 ε c : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → 0 < c →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        τ₁ ≤ τ_lim_box → K4 * τ₁ ^ 2 ≤ 1 →
        ∃ (T : CfuTheta) (B d : ℝ × ℝ × ℝ → ℝ) (R Z : (ℝ × ℝ × ℝ) × ℝ → ℝ) (S : ChartSetup (ℝ × ℝ × ℝ)),
          T.M = M_cfu ∧ T.mt = concreteMt ∧ T.θt = concreteThetaT ε ∧
          S.Ω = OmT τ₁ ∧ S.ℓ = (fun p : ℝ × ℝ × ℝ => p.1) ∧ S.r = T.r τ₁ K4 ∧
          S.ε = C0 * τ₁ ^ 2 ∧ S.cV = cV ∧
          S.B = B ∧ S.d = d ∧ S.R = R ∧ S.Z = Z ∧
          (∀ {lam L1 α x : ℝ}, 0 ≤ x → x ≤ 2.4 →
            τ₁ ^ 3 * (x * ((L1 - ctTheta1 ε / c) / τ₁ ^ 2 - π ^ 2 / 36 * x ^ 2 +
              T.r τ₁ K4 (((L1 - ctTheta1 ε / c) / τ₁ ^ 2, lam, α), x ^ 2))) =
              concretePhiLambda K4 ε c lam (τ₁ * x) L1 α) ∧
          FctPhaseBox (concretePhiTilde K4 ε c) (concretePhaseDom ellMin ε c) (concreteTau0 ε c S) ∧
          (∀ p ∈ concretePhaseDom ellMin ε c,
            let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
            concreteTau0 ε c S p < 2 * τ₁ ∧
            S.A q ∈ Ioo (0 : ℝ) 2.9 ∧
            fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p = τ₁ ^ 2 * S.A q ∧
            fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p (1, 0) =
              S.V (q, S.A q) ∧
            fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p (0, 1) =
              c⁻¹ * fctThetaD (vAlpha 1 τ₁) (concreteTau0 ε c S p) /
                Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p)) :=
  concretePhaseBoxK_exist .star


/-- info: 'FormalResearch.SignUncertainty.fctWarpIntegrand_eq_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpIntegrand_eq_edge

/-- info: 'FormalResearch.SignUncertainty.concreteEdgeAmp_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEdgeAmp_inner

/-- info: 'FormalResearch.SignUncertainty.concretePhaseBox_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePhaseBox_exist

end FormalResearch.SignUncertainty
