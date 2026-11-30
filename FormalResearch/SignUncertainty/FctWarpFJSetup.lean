/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFJSetupK

public import FormalResearch.SignUncertainty.FctWarpFJ
public import FormalResearch.SignUncertainty.FctInnerPhase
public import FormalResearch.SignUncertainty.FctInnerCoord
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctInnerB1

/-!
# Chart centering helper package (`FctWarpFJSetup`)

Shared compensator bounds (`r = 0, 1, 2` at `α = 0` and `r = 0` for `vAlpha 1`),
`Φ₀` / `Φ₁` comparison helpers, log/exp Lipchitz bridges, and `FctWarpChartData`
for `FctWarpFJCenter` (`fct:warp-asymp` (1)).

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff
open FormalResearch.CohnElkies
open FormalResearch.Special
open FormalResearch.SignUncertainty.CtCfu
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-! Star wrappers of `FctWarpFJSetupK.lean` (the kind-generic proofs and the kind-free declarations live there). -/

private lemma thetaD_center_decomp {K4 c τ₁ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c) (hτ₁ : 0 < τ₁)
    (hτ₁_le : τ₁ ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (hcτ : τ₁ ^ 4 * c = 1)
    (hcd_v : ContDiff ℝ (⊤ : ℕ∞) (v0Base StripKernelChoice.star τ₁) ∧ ContDiff ℝ (⊤ : ℕ∞) (v0Marg τ₁) ∧
      ContDiff ℝ (⊤ : ℕ∞) (vAlpha 0 τ₁) ∧ ContDiff ℝ (⊤ : ℕ∞) (v1Base StripKernelChoice.star c τ₁) ∧
      ContDiff ℝ (⊤ : ℕ∞) (v1Marg c τ₁) ∧ ContDiff ℝ (⊤ : ℕ∞) (vTotal StripKernelChoice.star K4 c 0 τ₁))
    (hcs_v : HasCompactSupport (v0Base StripKernelChoice.star τ₁) ∧ HasCompactSupport (v0Marg τ₁) ∧
      HasCompactSupport (vAlpha 0 τ₁) ∧
      HasCompactSupport (v1Base StripKernelChoice.star c τ₁) ∧ HasCompactSupport (v1Marg c τ₁) ∧
      HasCompactSupport (v0 StripKernelChoice.star K4 τ₁) ∧ HasCompactSupport (v1 StripKernelChoice.star K4 c τ₁)) :
    ContDiff ℝ (⊤ : ℕ∞) (fctThetaD (vTotal StripKernelChoice.star K4 c 0 τ₁)) ∧
    ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c 0 τ₁)) t =
      iteratedDeriv r (fctThetaD (v0Base StripKernelChoice.star τ₁)) t +
        K4 * iteratedDeriv r (fctThetaD (v0Marg τ₁)) t +
        iteratedDeriv r (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t +
        K4 * iteratedDeriv r (fctThetaD (v1Marg c τ₁)) t :=
  thetaD_center_decompK .star hK4 hc hτ₁ hτ₁_le hcτ hcd_v hcs_v

private lemma thetaD_center_step
    {C_th0b C_th0m C_tha C_th1b C_th1m : ℕ → ℝ}
    (h0n : 0 ≤ C_th0b 0 ∧ 0 ≤ C_th0m 0 ∧ 0 ≤ C_tha 0 ∧ 0 ≤ C_th1b 0 ∧ 0 ≤ C_th1m 0)
    (h1n : 0 ≤ C_th0b 1 ∧ 0 ≤ C_th0m 1 ∧ 0 ≤ C_tha 1 ∧ 0 ≤ C_th1b 1 ∧ 0 ≤ C_th1m 1)
    (h2n : 0 ≤ C_th0b 2 ∧ 0 ≤ C_th0m 2 ∧ 0 ≤ C_tha 2 ∧ 0 ≤ C_th1b 2 ∧ 0 ≤ C_th1m 2)
    {K4 c τ₁ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c) (hτ₁ : 0 < τ₁) (hτ₁_1 : τ₁ ≤ 1)
    (hcτ : τ₁ ^ 4 * c = 1) (hiter_eq : ∀ (r : ℕ) (t : ℝ),
      iteratedDeriv r (fctThetaD (vTotal StripKernelChoice.star K4 c 0 τ₁)) t =
        iteratedDeriv r (fctThetaD (v0Base StripKernelChoice.star τ₁)) t +
          K4 * iteratedDeriv r (fctThetaD (v0Marg τ₁)) t +
          iteratedDeriv r (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t +
          K4 * iteratedDeriv r (fctThetaD (v1Marg c τ₁)) t)
    (hth_in : ∀ (r : ℕ) (t : ℝ), |t| ≤ 12 * τ₁ →
      |iteratedDeriv r (fctThetaD (v0Base StripKernelChoice.star τ₁)) t| ≤ C_th0b r * τ₁ ^ ((2 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v0Marg τ₁)) t| ≤ C_th0m r * τ₁ ^ ((4 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (vAlpha 0 τ₁)) t| ≤ C_tha r * |0| * τ₁ ^ ((2 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t| ≤ C_th1b r * c⁻¹ * τ₁ ^ ((-1 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v1Marg c τ₁)) t| ≤ C_th1m r * c⁻¹ * τ₁ ^ ((1 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)))
    (hth_inA : ∀ (r : ℕ) (t : ℝ), |t| ≤ 12 * τ₁ →
      |iteratedDeriv r (fctThetaD (v0Base StripKernelChoice.star τ₁)) t| ≤ C_th0b r * τ₁ ^ ((2 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v0Marg τ₁)) t| ≤ C_th0m r * τ₁ ^ ((4 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (vAlpha (τ₁ ^ 2) τ₁)) t| ≤ C_tha r * |τ₁ ^ 2| * τ₁ ^ ((2 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t| ≤ C_th1b r * c⁻¹ * τ₁ ^ ((-1 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)) ∧
      |iteratedDeriv r (fctThetaD (v1Marg c τ₁)) t| ≤ C_th1m r * c⁻¹ * τ₁ ^ ((1 : ℤ) - r) * min 1 ((|t| / τ₁) ^ (11 - r)))
    (hAe_fn : ∀ τ, fctThetaD (vAlpha (τ₁ ^ 2) τ₁) τ = τ₁ ^ 2 * fctThetaD (vAlpha 1 τ₁) τ) :
    ∀ τ : ℝ, |τ| ≤ 12 * τ₁ →
      |fctThetaD (vTotal StripKernelChoice.star K4 c 0 τ₁) τ| ≤
        (C_th0b 0 + C_th0m 0 + C_th1b 0 + C_th1m 0 + 1) * K4 * τ₁ ^ 2 * (|τ| / τ₁) ^ 11 ∧
      |deriv (fctThetaD (vTotal StripKernelChoice.star K4 c 0 τ₁)) τ| ≤
        (C_th0b 1 + C_th0m 1 + C_th1b 1 + C_th1m 1 + 1) * K4 * τ₁ ∧
      |iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c 0 τ₁)) τ| ≤
        (C_th0b 2 + C_th0m 2 + C_th1b 2 + C_th1m 2 + 1) * K4 * (|τ| / τ₁) ^ 9 ∧
      |fctThetaD (vAlpha 1 τ₁) τ| ≤ (C_tha 0 + 1) * τ₁ ^ 2 * (|τ| / τ₁) ^ 11 :=
  thetaD_center_stepK .star h0n h1n h2n hK4 hc hτ₁ hτ₁_1 hcτ hiter_eq hth_in hth_inA hAe_fn

/-- Uniform compensator derivative bounds (`r = 0, 1, 2` at `α = 0` and `r = 0` for `vAlpha 1`). -/
lemma thetaD_center_bounds :
    ∃ (Cv0 Cv1 Cv2 Cα0 : ℝ), 0 ≤ Cv0 ∧ 0 ≤ Cv1 ∧ 0 ≤ Cv2 ∧ 0 ≤ Cα0 ∧
      ∀ {K4 c : ℝ}, 1 ≤ K4 → 0 < c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        (∀ τ : ℝ, |τ| ≤ 12 * c ^ (-(1 / 4 : ℝ)) →
          |fctThetaD (vTotal StripKernelChoice.star K4 c 0 (c ^ (-(1 / 4 : ℝ)))) τ| ≤
            Cv0 * K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 * (|τ| / c ^ (-(1 / 4 : ℝ))) ^ 11 ∧
          |deriv (fctThetaD (vTotal StripKernelChoice.star K4 c 0 (c ^ (-(1 / 4 : ℝ))))) τ| ≤
            Cv1 * K4 * c ^ (-(1 / 4 : ℝ)) ∧
          |iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c 0 (c ^ (-(1 / 4 : ℝ))))) τ| ≤
            Cv2 * K4 * (|τ| / c ^ (-(1 / 4 : ℝ))) ^ 9 ∧
          |fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ| ≤
            Cα0 * (c ^ (-(1 / 4 : ℝ))) ^ 2 * (|τ| / c ^ (-(1 / 4 : ℝ))) ^ 11) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fctThetaD (vTotal StripKernelChoice.star K4 c 0 (c ^ (-(1 / 4 : ℝ))))) :=
  thetaD_center_boundsK .star

lemma concretePhi0_eq {K4 ε c τ L1 : ℝ} (hε : ε = 1 ∨ ε = -1) (hτ0 : 0 ≤ τ) (hτ2 : τ ^ 2 < rr) :
    concretePhiLambda K4 ε c 0 τ L1 0 =
      τ ^ 3 * fjQ fF (concreteThetaT ε) c⁻¹ (τ ^ 2) +
        ((L1 - c⁻¹ * ctTheta1 ε) - fjFcrit nfun (concreteThetaT ε) c⁻¹ (τ ^ 2)) * τ :=
  concretePhi0_eqK .star hε hτ0 hτ2

lemma concretePhi0_hasDerivAt {K4 ε c τ L1 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hτ0 : 0 < τ) (hτ2 : τ ^ 2 < rr) (hτ_le : τ ≤ 2) :
    HasDerivAt (fun t => concretePhiLambda K4 ε c 0 t L1 0)
      ((L1 - c⁻¹ * ctTheta1 ε) - fjFcrit nfun (concreteThetaT ε) c⁻¹ (τ ^ 2)) τ :=
  concretePhi0_hasDerivAtK .star hε hτ0 hτ2 hτ_le

/-- Uniform `uAlpha` bound on `concretePhaseDom ellMin ε c` via `S.V = τ₀ / √ã` cancellation. -/
lemma fctChart_uAlpha_bound :
    ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ {K4 ε c ellMin : ℝ} {S : ChartSetup (ℝ × ℝ × ℝ)},
      1 ≤ K4 → 100 ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      (∀ p ∈ concretePhaseDom ellMin ε c, concreteTau0 ε c S p < 2 * c ^ (-(1 / 4 : ℝ))) →
      (∀ p ∈ concretePhaseDom ellMin ε c,
        fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p (0, 1) =
          c⁻¹ * fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) (concreteTau0 ε c S p) /
            Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p)) →
      (∀ p ∈ concretePhaseDom ellMin ε c,
        100 / 95 ≤ S.V ((concreteEll1 ε c p.1, 1, p.2), S.A (concreteEll1 ε c p.1, 1, p.2)) ∧
        S.V ((concreteEll1 ε c p.1, 1, p.2), S.A (concreteEll1 ε c p.1, 1, p.2)) ≤ 100 / 92) →
      (∀ p ∈ concretePhaseDom ellMin ε c,
        concreteTau0 ε c S p =
          Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p) *
            S.V ((concreteEll1 ε c p.1, 1, p.2), S.A (concreteEll1 ε c p.1, 1, p.2))) →
      (∀ p ∈ concretePhaseDom ellMin ε c,
        0 < fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p) →
      ∀ p ∈ concretePhaseDom ellMin ε c,
        |fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p (0, 1)| ≤
          Cα * c ^ (-(5 / 4 : ℝ)) :=
  fctChart_uAlpha_boundK .star

lemma fctWarp_V_eq {K4 ε c ellMin : ℝ} {S : ChartSetup (ℝ × ℝ × ℝ)}
    (hc0 : 0 < c) (hellMin_nn : 0 ≤ ellMin) (hSΩ : S.Ω = OmT (c ^ (-(1 / 4 : ℝ))))
    {p : ℝ × ℝ} (hp : p ∈ concretePhaseDom ellMin ε c)
    (hA_pos : 0 < S.A (concreteEll1 ε c p.1, 1, p.2))
    (hã_eq : fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p =
      c ^ (-(1 / 2 : ℝ)) * S.A (concreteEll1 ε c p.1, 1, p.2)) :
    concreteTau0 ε c S p = Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p) *
      S.V ((concreteEll1 ε c p.1, 1, p.2), S.A (concreteEll1 ε c p.1, 1, p.2)) :=
  fctWarp_V_eqK .star hc0 hellMin_nn hSΩ hp hA_pos hã_eq

end FormalResearch.SignUncertainty
