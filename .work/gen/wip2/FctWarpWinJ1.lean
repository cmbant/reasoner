/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinJ0
public import FormalResearch.SignUncertainty.FctWarpWinJ1K

/-!
# Window `J₁ - J₀` and `L`-difference symbol bounds (`fct:warp-win`)

Leaf module establishing `win_J1_sub_J0_and_diff` for `0 ≤ ell1 ≤ ell2 ≤ Sw_ell * c^{-1/6}`:
* `J₁(ell₂, Y(u)) - J₀(ell₂, Y(u)) ∈ 𝒮^8(C c^{-17/12})` (`ChartSetup.dJ_jets` + `win_dJ_comp_Y_sym (m := 4)`);
* `(J₁(ell₂, Y(u)) - J₀(ell₂, Y(u))) - (J₁(ell₁, Y(u)) - J₀(ell₁, Y(u))) ∈ 𝒮^8(C c^{-5/4} (ell₂ - ell₁))`
  via `hasDerivAt_iteratedDeriv_path`, `ChartSetup.dJ_jets_u` (`v = (0, 1, 0)`, `u = (1, 0, 0)`), and
  `win_dJ_comp_Y_sym (m := 3)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

noncomputable def winDJBeta (C_H : ℝ) : ℝ :=
  max 4 (max ((4 + 2 ^ 16) * ((Nat.factorial 16 : ℝ) * pbM)) C_H)


abbrev WinDJProps (Sw_ell c α : ℝ) (S : ChartSetup (ℝ × ℝ × ℝ))
    (τ₁ β δH : ℝ) (θ : (ℝ × ℝ × ℝ) × ℝ → ℝ) : Prop :=
  WinDJPropsK .star Sw_ell c α S τ₁ β δH θ

private lemma rho_bound_of_15 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : ChartSetup P} (h15 : 15 * S.ε ≤ 1 / 2) (hr0 : ∀ p ∈ S.Ω, S.r (p, 0) = 0)
    {p : P} (hp : p ∈ S.Ω) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 6) :
    |rhoF S.r (p, z)| ≤ 1 / 2 * |z| :=
  rho_bound_of_15K .star h15 hr0 hp hz

lemma win_dj_props {K4 Sw_ell ε c α : ℝ} (hK4 : 1 ≤ K4)
    (hε : ε = 1 ∨ ε = -1) (hc160000 : (160000 : ℝ) ≤ c) (hcC0 : (30 * pbC0 + 1) ^ 2 ≤ c)
    (hSw_lt : Sw_ell * c ^ (-(1 / 6 : ℝ)) < 27 / 10)
    (hτ_lim : c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim) (hK4t : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1)
    {δH C_H : ℝ} (hH_jc : JC 16 (Ioo (-δH) δH) fctH C_H) (hτ1_δH : (c ^ (-(1 / 4 : ℝ))) ^ 2 < δH / 6)
    (hα : |α| ≤ c ^ (-(1 / 2 : ℝ))) :
    WinDJProps Sw_ell c α (concreteBoxS K4 ε c) (c ^ (-(1 / 4 : ℝ))) (winDJBeta C_H) δH
      (fun q => (concreteBoxT K4 ε c).Th (c ^ (-(1 / 4 : ℝ))) K4 q.1.2.2 q.2) :=
  win_dj_propsK .star hK4 hε hc160000 hcC0 hSw_lt hτ_lim hK4t hH_jc hτ1_δH hα

theorem win_J1_sub_J0_and_diff_unif {Sw_ell : ℝ} (_hSw : 1 ≤ Sw_ell) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ {ε c α ell1 ell2 : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ ell1 → ell1 ≤ ell2 → ell2 ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let S := concreteBoxS K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      FctSymClsOn (Icc 0 (fctUc c)) 8 8 (C * c ^ (-(17 / 12 : ℝ)))
        (fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell2, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell2, 0, α), fctInnerY c u) : ℝ) : ℂ)) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 8 (C * c ^ (-(5 / 4 : ℝ)) * (ell2 - ell1))
        (fun u => (((Jfun S.V fctH (τ₁ ^ 2) ((ell2, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell2, 0, α), fctInnerY c u)) -
          (Jfun S.V fctH (τ₁ ^ 2) ((ell1, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell1, 0, α), fctInnerY c u)) : ℝ) : ℂ)) :=
  win_J1_sub_J0_and_diff_unifK .star _hSw

/-- `win_J1_sub_J0_and_diff_unif` for a fixed `K₄`. -/
theorem win_J1_sub_J0_and_diff {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (_hSw : 1 ≤ Sw_ell) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c α ell1 ell2 : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ ell1 → ell1 ≤ ell2 → ell2 ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let S := concreteBoxS K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      FctSymClsOn (Icc 0 (fctUc c)) 8 8 (C * c ^ (-(17 / 12 : ℝ)))
        (fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell2, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell2, 0, α), fctInnerY c u) : ℝ) : ℂ)) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 8 (C * c ^ (-(5 / 4 : ℝ)) * (ell2 - ell1))
        (fun u => (((Jfun S.V fctH (τ₁ ^ 2) ((ell2, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell2, 0, α), fctInnerY c u)) -
          (Jfun S.V fctH (τ₁ ^ 2) ((ell1, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell1, 0, α), fctInnerY c u)) : ℝ) : ℂ)) :=
  win_J1_sub_J0_and_diffK .star hK4 _hSw

/-- info: 'FormalResearch.SignUncertainty.win_J1_sub_J0_and_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_J1_sub_J0_and_diff

end FormalResearch.SignUncertainty
