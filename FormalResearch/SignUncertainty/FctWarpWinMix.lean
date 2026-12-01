/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinDiff
public import FormalResearch.SignUncertainty.FctWarpWinEK

/-!
# Window `E`, `K`, and `chi` symbol & difference bounds (`fct:warp-win`)

Leaf module establishing the exact symbol bounds on `[0, fctUc c]` for `L_lo ≤ L_hi` in the
Airy window `0 ≤ concreteEll1 ε c L_lo`, `concreteEll1 ε c L_hi ≤ Sw_ell * c^{-1/6}`:
* `win_chi_deriv_jc`: `JC 8 (-3, 3)` bound on `(outerChiIn)'`;
* `win_E_diff_and_bounds`: `exp(E_2) - exp(E_1) ∈ 𝒮^8_4 (C c^{-5/6} (L_hi - L_lo))` and
  `exp(E) ∈ 𝒮^8_0 C`;
* `win_K_diff_and_bounds`: `K_2 - K_1 ∈ 𝒮^8_7 (C c^{-4/3} (L_hi - L_lo))` and `K ∈ 𝒮^8_0 C`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Finset
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.CtCfu FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

/-! ### 1. General `JC 8` helper and local smoothness helpers -/

lemma win_chi_deriv_jc :
    ∃ B_χ : ℝ, 0 ≤ B_χ ∧ JC 8 (Ioo (-3 : ℝ) 3) (deriv (fun y : ℝ => ((outerChiIn y : ℝ) : ℂ))) B_χ := by
  have hcd : ContDiffOn ℝ 10 (fun y : ℝ => ((outerChiIn y : ℝ) : ℂ)) (Ioo (-4 : ℝ) 4) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (outerChiIn_cutoff.smooth.of_le (by simp)).contDiffOn)
  exact win_jc_deriv_of_contDiffOn (by norm_num) (by norm_num) hcd

/-! ### 2. `exp(E)` window difference and `𝒮^8_0` / `𝒮^8_8` bounds -/

set_option maxHeartbeats 1600000 in

theorem win_E_diff_and_bounds {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ (C_E C_d c₀ : ℝ), 0 ≤ C_E ∧ 0 ≤ C_d ∧ 10000 ≤ c₀ ∧ ∀ {ε c α L_lo L_hi : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let T1 := fctInnerT c (concreteInnerV K4 ε c L_lo α)
      let T2 := fctInnerT c (concreteInnerV K4 ε c L_hi α)
      let E := fun T : ℝ → ℝ => fun u : ℝ =>
        -((K4 * (T u) ^ 4 : ℝ) : ℂ) +
          ((v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) (T u) : ℝ) : ℂ) +
          ((α * (T u) ^ 2 : ℝ) : ℂ) +
          FormalResearch.Asymptotics.binetDiff c (Complex.I * ((T u : ℝ) : ℂ))
      FctSymClsOn (Icc 0 (fctUc c)) 8 4 (C_d * c ^ (-(5 / 6 : ℝ)) * (L_hi - L_lo))
        (fun u => Complex.exp (E T2 u) - Complex.exp (E T1 u)) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_E (fun u => Complex.exp (E T1 u)) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_E (fun u => Complex.exp (E T2 u)) :=
  win_E_diff_and_boundsK .star hK4 hSw

lemma win_K_diff_and_bounds {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ (C_K C_d c₀ : ℝ), 0 ≤ C_K ∧ 0 ≤ C_d ∧ 10000 ≤ c₀ ∧ ∀ {ε c α L1 L_lo L_hi : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let T1 := fctInnerT c (concreteInnerV K4 ε c L_lo α)
      let T2 := fctInnerT c (concreteInnerV K4 ε c L_hi α)
      let a := c ^ (-(1 / 12 : ℝ))
      FctSymClsOn (Icc 0 (fctUc c)) 8 7 (C_d * c ^ (-(4 / 3 : ℝ)) * (L_hi - L_lo))
        (fun u => (1 - (L1 : ℂ) * phiKillDivM a (T2 u)) - (1 - (L1 : ℂ) * phiKillDivM a (T1 u))) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_K (fun u => 1 - (L1 : ℂ) * phiKillDivM a (T1 u)) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_K (fun u => 1 - (L1 : ℂ) * phiKillDivM a (T2 u)) :=
  win_K_diff_and_boundsK .star hK4 hSw

/-- info: 'FormalResearch.SignUncertainty.win_E_diff_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_E_diff_and_bounds
/-- info: 'FormalResearch.SignUncertainty.win_K_diff_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_K_diff_and_bounds

end FormalResearch.SignUncertainty
