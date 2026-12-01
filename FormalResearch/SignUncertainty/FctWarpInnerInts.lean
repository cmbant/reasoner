/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpInnerIntsK

public import FormalResearch.SignUncertainty.FctWarpDerivEdgeK
public import FormalResearch.SignUncertainty.FctWarpInnerBridge
public import FormalResearch.SignUncertainty.FctInnerSymbolsA
public import FormalResearch.SignUncertainty.FctInnerSymbolsMono
public import FormalResearch.SignUncertainty.FctInnerSymbolsG0Init

/-!
# Inner integral identities and `(fct:RI-bounds)` pointwise estimates for `fct:warp-asymp` (1)

Paper I (`constant_terms_five.tex`), Proposition FCT.5 (1), Step 2:
proves the three concrete inner pullback identities (`I_ε`, `∂_α I_ε`, `∂_{L₁} I_ε` on
`1 - outerChiOut`), establishes linearity of `fctS` on `FctSymCls` symbols and the cutoff tail
symbol class for `1 - chiExt`, and bounds the full-axis residuals `R_I(L₁, 0)` (`O(c^{-4/3})`),
`∂_{û} (N₀ I_ε) - i G₀'(û)` (`O(c^{-1/2})`), and `∂_{α̃} (N₀ I_ε) + i c₂* G₀''(û)` (`O(c^{-1/2})`)
uniformly over admissible `(L₁, α)`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies
open FormalResearch.Special
open FormalResearch.Asymptotics
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctSymA


namespace FormalResearch.SignUncertainty


/-! ### 1. Exact inner pullback identities (`I_ε`, `∂_α I_ε`, `∂_{L₁} I_ε`) -/

private lemma tauD_pos : 0 < (fct_comp_D_part1 StripKernelChoice.star).choose :=
  tauD_posK .star

lemma vAlpha_one_inner {c t : ℝ} (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (ht : |t| ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    vAlpha 1 (c ^ (-(1 / 4 : ℝ))) t = t ^ 2 :=
  vAlpha_one_innerK .star hc0 hτD ht

lemma concrete_adm_pk_half {K4 ε : ℝ} :
    ∃ c₀ : ℝ, max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        ∀ u ∈ Icc (0 : ℝ) (fctUc c),
          ‖(L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c (concreteInnerV K4 ε c L1 α) u)‖ ≤ 1 / 2 :=
  concrete_adm_pk_halfK .star

private lemma adm_mu_cont {K4 ε c L1 α : ℝ} (_hK4 : 1 ≤ K4)
    (hB3 : FctInnerB3 (concreteInnerFamily K4 ε))
    (hc3 : hB3.choose_spec.choose ≤ c) (hadm : (concreteInnerFamily K4 ε).adm c L1 α) :
    ContinuousOn ((concreteInnerFamily K4 ε).mu c L1 α) (Icc 0 (fctUc c)) :=
  adm_mu_contK .star _hK4 hB3 hc3 hadm

private lemma fctInner_edgeAmp_pullback_eq {K4 ε c L1 α u : ℝ}
    (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτ1_14 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 8)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hKV : pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 1e-3)
    (hadm : (concreteInnerFamily K4 ε).adm c L1 α)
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
    ((warpN0 c : ℝ) : ℂ) * concreteEdgeAmp K4 c L1 α (T u) * ((T' : ℝ) : ℂ) =
      ((warpNu K4 ε c L1 α : ℝ) : ℂ) * ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (concreteInnerFamily K4 ε).mu c L1 α u :=
  fctInner_edgeAmp_pullback_eqK .star hK4 hc0 hτ1_14 hτD hKV hadm hVjets hVeq hu hT_lt

lemma fctInner_warpI_in_eq {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ c₀ : ℝ, max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        let S := concreteBoxS K4 ε c
        let V := concreteInnerV K4 ε c L1 α
        let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, α)
        ((warpN0 c : ℝ) : ℂ) * Complex.I *
            ∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) * fctWarpIntegrand K4 ε c L1 α τ =
          Complex.I * ((warpNu K4 ε c L1 α : ℝ) : ℂ) *
            fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (concreteInnerFamily K4 ε).mu c L1 α u)) :=
  fctInner_warpI_in_eqK .star hK4

lemma fctInner_warpI_derivAlpha_in_eq {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ c₀ : ℝ, max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        let S := concreteBoxS K4 ε c
        let V := concreteInnerV K4 ε c L1 α
        let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, α)
        ((c ^ (2 / 3 : ℝ) * warpN0 c : ℝ) : ℂ) * Complex.I *
            ∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) *
              fctWarpIntegrandDerivAlpha K4 ε c L1 α τ =
          Complex.I * ((warpNu K4 ε c L1 α : ℝ) : ℂ) *
            fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (((warpC2Star * u ^ 2 : ℝ) : ℂ) + (concreteInnerFamily K4 ε).eB c L1 α u) *
              (concreteInnerFamily K4 ε).mu c L1 α u)) :=
  fctInner_warpI_derivAlpha_in_eqK .star hK4

lemma fctInner_warpI_derivL_in_eq {K4 ε : ℝ} (hK4 : 1 ≤ K4) :
    ∃ c₀ : ℝ, max 100 ((30 * pbC0 + 1) ^ 2) ≤ c₀ ∧
      ∀ {c L1 α : ℝ}, c₀ ≤ c → (concreteInnerFamily K4 ε).adm c L1 α →
        let S := concreteBoxS K4 ε c
        let V := concreteInnerV K4 ε c L1 α
        let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L1, α)
        let uL := -fctKappa c * S.V ((concreteEll1 ε c L1, 1, α), S.A (concreteEll1 ε c L1, 1, α))
        ((warpN0 c / uL : ℝ) : ℂ) * Complex.I *
            ∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) *
              fctWarpIntegrandDerivL K4 ε c L1 α τ =
          Complex.I * ((warpNu K4 ε c L1 α : ℝ) : ℂ) *
            fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (-(Complex.I * (u : ℂ)) + (concreteInnerFamily K4 ε).eA c L1 α u) *
              (concreteInnerFamily K4 ε).mu c L1 α u)) :=
  fctInner_warpI_derivL_in_eqK .star hK4



end FormalResearch.SignUncertainty

