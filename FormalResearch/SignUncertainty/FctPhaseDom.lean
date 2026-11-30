/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctConcreteCfu
public import FormalResearch.SignUncertainty.FctInnerCoord
public import FormalResearch.SignUncertainty.FctInnerB1
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.CtBoasFreeze
public import FormalResearch.SignUncertainty.UctSeedEdgeKW

/-!
# FctPhaseDom: Kind-free phase domain and critical point for the concrete box (`fct:warp-asymp`, `FctPhaseBox`)

Kind-free definitions used by `FctPhaseDerivK` and `FctPhaseBoxK`: `concreteEll1`, `concretePhaseDom`, `concreteTau0`, `mQ_ge_point8`. Moved from `FctInnerPhase` without change of statement (`mQ_ge_point8` is now public).
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### 2. `FctPhaseBox` instantiation for `concretePhiTilde` -/

/-- Scaled parameter `ℓ₁(L₁) = (L₁ - θ₁^ε / c) / τ₁²`, `τ₁ = c^{-1/4}`. -/
noncomputable def concreteEll1 (ε c L1 : ℝ) : ℝ :=
  (L1 - ctTheta1 ε / c) / (c ^ (-(1 / 4 : ℝ))) ^ 2

/-- Open parameter box `Ω` in `(L₁, α)` for `concretePhiTilde K4 ε c`:
`ℓ₁ ∈ (ellMin · c^{-1/2}, 2.55)` and `|α| < 2 c^{-1/2}`. -/
def concretePhaseDom (ellMin ε c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ellMin * c ^ (-(1 / 2 : ℝ)) < concreteEll1 ε c p.1 ∧
    concreteEll1 ε c p.1 < 2.55 ∧ |p.2| < 2 * c ^ (-(1 / 2 : ℝ))}

lemma isOpen_concretePhaseDom (ellMin ε c : ℝ) : IsOpen (concretePhaseDom ellMin ε c) := by
  have hc1 : Continuous (fun p : ℝ × ℝ => concreteEll1 ε c p.1) :=
    ((continuous_fst.sub continuous_const).div_const _)
  have h1 : IsOpen {p : ℝ × ℝ | ellMin * c ^ (-(1 / 2 : ℝ)) < concreteEll1 ε c p.1} :=
    isOpen_lt continuous_const hc1
  have h2 : IsOpen {p : ℝ × ℝ | concreteEll1 ε c p.1 < 2.55} :=
    isOpen_lt hc1 continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | |p.2| < 2 * c ^ (-(1 / 2 : ℝ))} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  simpa [concretePhaseDom, Set.inter_def, and_assoc] using (h1.inter h2).inter h3

lemma concreteEll1_mem_OmT {ellMin ε c : ℝ} (hc : 0 < c) (hell : 0 ≤ ellMin)
    {p : ℝ × ℝ} (hp : p ∈ concretePhaseDom ellMin ε c) :
    (concreteEll1 ε c p.1, (1 : ℝ), p.2) ∈ OmT (c ^ (-(1 / 4 : ℝ))) := by
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hsq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hp1 : 0 < concreteEll1 ε c p.1 := by
    have : 0 ≤ ellMin * c ^ (-(1 / 2 : ℝ)) := mul_nonneg hell (Real.rpow_nonneg hc.le _)
    linarith [hp.1]
  refine ⟨⟨by linarith, by linarith [hp.2.1]⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hsq]
  exact abs_lt.mp hp.2.2

/-- Critical point `τ̃₀(L₁, α) = τ₁ √(S.Z ((ℓ₁, 1, α), S.A (ℓ₁, 1, α)))` from a `ChartSetup`. -/

lemma mQ_ge_point8 : ∃ δQ : ℝ, 0 < δQ ∧ δQ < 1 / 4 ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ δQ → (0.8 : ℝ) ≤ mQ τ := by
  have hmQ_cont : ContinuousAt mQ 0 :=
    contDiffOn_mQ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 4) (1 / 4)))
  have hmQ_08 : (0.8 : ℝ) < mQ 0 := by
    rw [mQ_zero]
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hpi2 : (9.8 : ℝ) < π ^ 2 := by nlinarith only [hpi]
    linarith only [hpi2]
  obtain ⟨δQ, hδQ0, hδQ⟩ := Metric.continuousAt_iff.mp hmQ_cont (mQ 0 - 0.8) (by linarith only [hmQ_08])
  refine ⟨min (δQ / 2) (1 / 8), by positivity, by linarith only [min_le_right (δQ / 2) (1 / 8)], fun τ hτ0 hτ => ?_⟩
  have hd : dist τ 0 < δQ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ0]
    linarith only [hτ, min_le_left (δQ / 2) (1 / 8), hδQ0]
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hδQ hd)
  linarith only [h1.1]



/-- Critical point `τ̃₀(L₁, α) = τ₁ √(S.Z ((ℓ₁, 1, α), S.A (ℓ₁, 1, α)))` from a `ChartSetup`. -/
noncomputable def concreteTau0 (ε c : ℝ) (S : ChartSetup (ℝ × ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  c ^ (-(1 / 4 : ℝ)) * Real.sqrt (S.Z ((concreteEll1 ε c p.1, (1 : ℝ), p.2), S.A (concreteEll1 ε c p.1, (1 : ℝ), p.2)))

end FormalResearch.SignUncertainty
