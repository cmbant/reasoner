/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpInnerBridgeK

public import FormalResearch.SignUncertainty.FctWarpOuterIbp
public import FormalResearch.SignUncertainty.FctInnerConcrete
public import FormalResearch.SignUncertainty.FctInnerB2
public import FormalResearch.SignUncertainty.FctInnerJ0
public import FormalResearch.SignUncertainty.FctWarpFJClass

/-!
# Inner change-of-variables bridge for `fct:warp-asymp` (1)

Paper I (`constant_terms_five.tex`), Proposition FCT.5 (1), Step 2:
extends symbols supported inside `[0, 2.95 c^{1/12}] ⊂ [0, U_c]` by zero to `[0, ∞)`,
identifies their Abel limit `fctS` with the `Ioo 0 (fctUc c)` integral, proves the
diffeomorphism and CFU cubic normal form `c Φ̃(T(u); L₁, α) = -(û u + u³ / 12)`,
and bridges `fctWarpIntegrand`, `fctWarpIntegrandDerivAlpha`, `fctWarpIntegrandDerivL`
on the inner zone `(0, T(U_c))` to `fctS`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctPhiKill


namespace FormalResearch.SignUncertainty


noncomputable def warpNu (K4 ε c L1 α : ℝ) : ℝ :=
  warpNuK .star K4 ε c L1 α

/-- `warpNu` is the square root of the inner `V` at `τ₀` (the star definition). -/
lemma warpNu_eq_sqrt (K4 ε c L1 α : ℝ) :
    warpNu K4 ε c L1 α = Real.sqrt (concreteInnerV K4 ε c L1 α 0 / warpTauStar) := rfl

noncomputable def warpC2 (K4 ε c L1 α : ℝ) : ℝ :=
  warpC2K .star K4 ε c L1 α

lemma fctInnerT_deriv_and_image {K4 ε c L1 α : ℝ}
    (hc0 : 0 < c) (hcKV : pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hVjets : FctVJets pbKV c (concreteInnerV K4 ε c L1 α))
    (hqΩ : (concreteEll1 ε c L1, (1 : ℝ), α) ∈ (concreteBoxS K4 ε c).Ω)
    (hVeq : ∀ Y ∈ Icc (0 : ℝ) 3.5, concreteInnerV K4 ε c L1 α Y =
      (concreteBoxS K4 ε c).V ((concreteEll1 ε c L1, (1 : ℝ), α), Y)) :
    let V := concreteInnerV K4 ε c L1 α
    let T := fctInnerT c V
    let S := concreteBoxS K4 ε c
    let q := (concreteEll1 ε c L1, (1 : ℝ), α)
    StrictMonoOn T (Icc 0 (fctUc c)) ∧
    T '' Ioo 0 (fctUc c) = Ioo 0 (T (fctUc c)) ∧
    (1.98 * c ^ (-(1 / 4 : ℝ)) ≤ T (fctUc c) ∧ T (fctUc c) < 2 * c ^ (-(1 / 4 : ℝ))) ∧
    ∀ u ∈ Ioo 0 (fctUc c),
      HasDerivAt T ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
        (V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1))) u ∧
      0 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
        (V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1)) :=
  fctInnerT_deriv_and_imageK .star hc0 hcKV hVjets hqΩ hVeq

lemma fctInnerT_phase_eq {K4 ε c L1 α u : ℝ}
    (hvalid : concreteBoxValid K4 ε c)
    (hp_dom : (L1, α) ∈ concretePhaseDom pbellMin ε c)
    (hKV : pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hVjets : FctVJets pbKV c (concreteInnerV K4 ε c L1 α))
    (hVeq : ∀ Y ∈ Icc (0 : ℝ) 3.5, concreteInnerV K4 ε c L1 α Y =
      (concreteBoxS K4 ε c).V ((concreteEll1 ε c L1, (1 : ℝ), α), Y))
    (hu : u ∈ Icc 0 (fctUc c))
    (hT_le : fctInnerT c (concreteInnerV K4 ε c L1 α) u ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    let S := concreteBoxS K4 ε c
    let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, α)
    c * concretePhiTilde K4 ε c (fctInnerT c (concreteInnerV K4 ε c L1 α) u) (L1, α) =
      -(û * u + u ^ 3 / 12) :=
  fctInnerT_phase_eqK .star hvalid hp_dom hKV hVjets hVeq hu hT_le

lemma fctInner_edge_jac_eq {K4 ε c L1 α u : ℝ}
    (hc0 : 0 < c) (hτ1_14 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 8)
    (hKV : pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001)
    (hVjets : FctVJets pbKV c (concreteInnerV K4 ε c L1 α))
    (hVeq : ∀ Y ∈ Icc (0 : ℝ) 3.5, concreteInnerV K4 ε c L1 α Y =
      (concreteBoxS K4 ε c).V ((concreteEll1 ε c L1, (1 : ℝ), α), Y))
    (hu : u ∈ Ioo 0 (fctUc c))
    (hT_lt : fctInnerT c (concreteInnerV K4 ε c L1 α) u < 2 * c ^ (-(1 / 4 : ℝ))) :
    let V := concreteInnerV K4 ε c L1 α
    let T := fctInnerT c V
    let S := concreteBoxS K4 ε c
    let q := (concreteEll1 ε c L1, (1 : ℝ), α)
    let T' := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
      (V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V (q, fctInnerY c u) (0, 1))
    warpN0 c * (π ^ 2 / 12) * Real.sqrt (uctMderiv (T u) / (2 * uctM (T u))) * T' =
      warpNu K4 ε c L1 α * u ^ (-(1 / 2 : ℝ)) *
        Jfun S.V fctH ((c ^ (-(1 / 4 : ℝ))) ^ 2) (q, fctInnerY c u) :=
  fctInner_edge_jac_eqK .star hc0 hτ1_14 hKV hVjets hVeq hu hT_lt



end FormalResearch.SignUncertainty

