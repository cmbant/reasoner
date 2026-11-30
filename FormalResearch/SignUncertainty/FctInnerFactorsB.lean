/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctInnerFactorsBK

public import FormalResearch.SignUncertainty.FctInnerFactorsA
public import FormalResearch.SignUncertainty.FctInnerPhase

/-!
# Inner symbol bounds Part B (`v₁` and `ϑ^{(1)}`)

For `FctVJets K c V` on `[0, U_c]` (`U_c = 2.96 c^{1/12}`):
* `fctInnerT_le_two_tau1`: `0 ≤ T(u) ≤ 2 τ₁`;
* `fctInner_v1_sym`: `v₁(T(u)) ∈ S⁸(C c^{-17/12})`;
* `fctInner_theta1_sym`: `i c^{2/3} ϑ^{(1)}(T(u)) ∈ S^{11}(C c^{-3/4})`;

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff BigOperators
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment


namespace FormalResearch.SignUncertainty


local notation "τs" => (12 / π ^ 2) ^ (1 / 3 : ℝ)

lemma fctInner_v1_sym {K : ℝ} (hK : 0 ≤ K) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
      K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 → K * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 → |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      ∀ {V : ℝ → ℝ}, FctVJets K c V →
        FctSymClsOn (Icc 0 (fctUc c)) 8 8 (C * c ^ (-(17 / 12 : ℝ)))
          (fun u => ((v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V u) : ℝ) : ℂ)) :=
  fctInner_v1_symK .star hK

lemma fctInner_theta1_sym {K : ℝ} (hK : 0 ≤ K) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      K * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
      ∀ {V : ℝ → ℝ}, FctVJets K c V →
        FctSymClsOn (Icc 0 (fctUc c)) 8 11 (C * c ^ (-(3 / 4 : ℝ)))
          (fun u => Complex.I * ((c ^ ((2 : ℝ) / 3) * fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ))))
            (fctInnerT c V u) : ℝ) : ℂ)) :=
  fctInner_theta1_symK .star hK


/-- info: 'FormalResearch.SignUncertainty.fctInner_v1_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctInner_v1_sym
/-- info: 'FormalResearch.SignUncertainty.fctInner_theta1_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctInner_theta1_sym

end FormalResearch.SignUncertainty

