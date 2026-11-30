/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctInnerConcreteK

public import FormalResearch.SignUncertainty.FctInnerConcreteSetup
public import FormalResearch.SignUncertainty.FctInnerJ0Scale
public import FormalResearch.SignUncertainty.FctInnerFactorsA
public import FormalResearch.SignUncertainty.FctInnerFactorsB

/-!
# Instantiation of `fct:inner-symbols` (b3) and (b4) for the concrete family (`FctInnerB3`, `FctInnerB4`)

Paper I (`constant_terms_five.tex`), Lemma `fct:inner-symbols` (b3)–(b4):
uses `concreteInnerFamily K4 ε` (`FctInnerConcreteSetup`) and proves:
* `concreteInnerB3`: `FctInnerB3 (concreteInnerFamily K4 ε)` (`δμ ∈ 𝒮^{10}(C c^{-4/3})`);
* `concreteInnerB4`: `FctInnerB4 (concreteInnerFamily K4 ε)` (`e_B ∈ 𝒮^{11}(C c^{-1/2})`, `e_A ∈ 𝒮^3(C c^{-2/3})`).

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctMoment


namespace FormalResearch.SignUncertainty


local notation "τs" => ((12 / π ^ 2) ^ (1 / 3 : ℝ))

/-! ### 4. Exponential & Jacobian symbol pieces for `FctInnerB3` -/

private lemma concrete_exp_in_sym {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 100 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ∀ {L1 α : ℝ}, (concreteInnerFamily K4 ε).adm c L1 α →
        FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C * c ^ (-(4 / 3 : ℝ)))
          (fun u => Complex.exp (-((K4 * (fctInnerT c (concreteInnerV K4 ε c L1 α) u) ^ 4 : ℝ) : ℂ) +
            ((v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c (concreteInnerV K4 ε c L1 α) u) : ℝ) : ℂ) +
            FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c (concreteInnerV K4 ε c L1 α) u : ℝ) : ℂ))) - 1) :=
  concrete_exp_in_symK .star hK4

private lemma concrete_exp_alpha_sym {K4 ε : ℝ} :
    ∃ C_rem C_lin c₀ : ℝ, 0 ≤ C_rem ∧ 0 ≤ C_lin ∧ 100 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ∀ {L1 α : ℝ}, (concreteInnerFamily K4 ε).adm c L1 α →
        let V := concreteInnerV K4 ε c L1 α
        let T := fctInnerT c V
        let L_α : ℝ → ℂ := fun u =>
          ((c ^ (-(2 / 3 : ℝ)) * α * ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * V 0 ^ 2) * u ^ 2 : ℝ) : ℂ)
        FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C_rem * c ^ (-(4 / 3 : ℝ)))
          (fun u => Complex.exp (((α * (T u) ^ 2 : ℝ) : ℂ)) - 1 - L_α u) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 8 2 (C_lin * c ^ (-(7 / 6 : ℝ))) L_α :=
  concrete_exp_alpha_symK .star

theorem concreteInnerB3 {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    FctInnerB3 (concreteInnerFamily K4 ε) :=
  concreteInnerB3K .star hK4

theorem concreteInnerB4 {K4 ε : ℝ} :
    FctInnerB4 (concreteInnerFamily K4 ε) :=
  concreteInnerB4K .star


/-- info: 'FormalResearch.SignUncertainty.concreteInnerB3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteInnerB3
/-- info: 'FormalResearch.SignUncertainty.concreteInnerB4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteInnerB4

end FormalResearch.SignUncertainty

