/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctInnerConcreteSetupK

public import FormalResearch.SignUncertainty.FctInnerJ0
public import FormalResearch.SignUncertainty.FctInnerFactorsA
public import FormalResearch.SignUncertainty.FctInnerFactorsB

/-!
# Concrete phase-box setup and family `concreteInnerFamily` for `fct:inner-symbols` (b3)–(b4)

Paper I (`constant_terms_five.tex`), Lemma `fct:inner-symbols` (b3)–(b4):
instantiates `FctInnerFamily` (`concreteInnerFamily K4 ε`) from the concrete CFU phase box
(`concretePhaseBox_exist`, `FctInnerPhase`) and proves:
* `concreteInnerB3`: `FctInnerB3 (concreteInnerFamily K4 ε)` (`δμ ∈ 𝒮^{10}(C c^{-4/3})`), combining
  `fctInner_J1_sub_J0_sym`, `fctInner_J0_sub_one_sym`, `fctInner_T4_sym`, `fctInner_v1_sym`,
  `fctInner_V_sq_sub_V0_sym`, `fctInner_binet_sym`, and `fctInner_phiKillDivM_sym`;
* `concreteInnerB4`: `FctInnerB4 (concreteInnerFamily K4 ε)` (`e_B ∈ 𝒮^{11}(C c^{-1/2})`,
  `e_A ∈ 𝒮^3(C c^{-2/3})`), combining `fctInner_V_sub_tauStar_sym`, `fctInner_theta1_sym`,
  `fctInner_V_sub_VA_sym`, and `fctInner_phiKillDivM_sym`;
* `concrete_eB_id`, `concrete_eA_id`: the defining `(b4)` identities for `ω₁(T)` and `ω₂(T)/û_L`.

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

/-! ### 1. Canonical CFU box selection from `concretePhaseBox_exist` -/

theorem pbTuple_exist :
    ∃ x : ℝ × ℝ × ℝ × ℝ × ℝ,
      0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧ x.2.2.2.2 ≤ 1 / 20 ∧
      ∀ {K4 ε c : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → 0 < c →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        τ₁ ≤ x.2.2.2.2 → K4 * τ₁ ^ 2 ≤ 1 →
        ∃ (p : CfuTheta × ChartSetup (ℝ × ℝ × ℝ)),
          let T := p.1
          let S := p.2
          T.M = x.1 ∧ T.mt = concreteMt ∧ T.θt = concreteThetaT ε ∧
          S.Ω = OmT τ₁ ∧ S.ℓ = (fun q : ℝ × ℝ × ℝ => q.1) ∧ S.r = T.r τ₁ K4 ∧
          S.ε = x.2.2.1 * τ₁ ^ 2 ∧ S.cV = x.2.1 ∧
          FctPhaseBox (concretePhiTilde K4 ε c) (concretePhaseDom x.2.2.2.1 ε c) (concreteTau0 ε c S) ∧
          (∀ p0 ∈ concretePhaseDom x.2.2.2.1 ε c,
            let q := (concreteEll1 ε c p0.1, (1 : ℝ), p0.2)
            concreteTau0 ε c S p0 < 2 * τ₁ ∧
            S.A q ∈ Ioo (0 : ℝ) 2.9 ∧
            fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p0 = τ₁ ^ 2 * S.A q ∧
            fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p0 (1, 0) = S.V (q, S.A q) ∧
            fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p0 (0, 1) =
              c⁻¹ * fctThetaD (vAlpha 1 τ₁) (concreteTau0 ε c S p0) /
                Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p0)) ∧
          (∀ {lam L1 α x : ℝ}, 0 ≤ x → x ≤ 2.4 →
            τ₁ ^ 3 * (x * ((L1 - ctTheta1 ε / c) / τ₁ ^ 2 - π ^ 2 / 36 * x ^ 2 +
              T.r τ₁ K4 (((L1 - ctTheta1 ε / c) / τ₁ ^ 2, lam, α), x ^ 2))) =
              concretePhiLambda K4 ε c lam (τ₁ * x) L1 α) :=
  pbTuple_existK .star

noncomputable abbrev pbTuple : ℝ × ℝ × ℝ × ℝ × ℝ :=
  pbTupleK .star

noncomputable abbrev pbM : ℝ :=
  pbMK .star

noncomputable abbrev pbcV : ℝ :=
  pbcVK .star

noncomputable abbrev pbC0 : ℝ :=
  pbC0K .star

noncomputable abbrev pbellMin : ℝ :=
  pbellMinK .star

noncomputable abbrev pbTauLim : ℝ :=
  pbTauLimK .star

lemma pbM_nonneg : 0 ≤ pbM :=
  pbM_nonnegK .star

lemma pbcV_nonneg : 0 ≤ pbcV :=
  pbcV_nonnegK .star

lemma pbC0_nonneg : 0 ≤ pbC0 :=
  pbC0_nonnegK .star

lemma pbellMin_pos : 0 < pbellMin :=
  pbellMin_posK .star

lemma pbTauLim_pos : 0 < pbTauLim :=
  pbTauLim_posK .star

lemma pbTauLim_le : pbTauLim ≤ 1 / 20 :=
  pbTauLim_leK .star

/-- Valid regime `(K₄, ε, c)` for `concretePhaseBox_exist`. -/
def concreteBoxValid (K4 ε c : ℝ) : Prop :=
  concreteBoxValidK .star K4 ε c

lemma concreteBox_witness_nonempty : Nonempty CfuTheta ∧ Nonempty (ChartSetup (ℝ × ℝ × ℝ)) :=
  concreteBox_witness_nonemptyK .star

noncomputable def pbBoxPair (K4 ε c : ℝ) : CfuTheta × ChartSetup (ℝ × ℝ × ℝ) :=
  pbBoxPairK .star K4 ε c

/-- Canonical `CfuTheta` at `(K4, ε, c)` when `concreteBoxValid K4 ε c`. -/
noncomputable def concreteBoxT (K4 ε c : ℝ) : CfuTheta :=
  concreteBoxTK .star K4 ε c

/-- Canonical `ChartSetup` at `(K4, ε, c)` when `concreteBoxValid K4 ε c`. -/
noncomputable def concreteBoxS (K4 ε c : ℝ) : ChartSetup (ℝ × ℝ × ℝ) :=
  concreteBoxSK .star K4 ε c

lemma concreteBox_spec {K4 ε c : ℝ} (h : concreteBoxValid K4 ε c) :
    let T := concreteBoxT K4 ε c
    let S := concreteBoxS K4 ε c
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    T.M = pbM ∧ T.mt = concreteMt ∧ T.θt = concreteThetaT ε ∧
    S.Ω = OmT τ₁ ∧ S.ℓ = (fun p : ℝ × ℝ × ℝ => p.1) ∧ S.r = T.r τ₁ K4 ∧
    S.ε = pbC0 * τ₁ ^ 2 ∧ S.cV = pbcV ∧
    FctPhaseBox (concretePhiTilde K4 ε c) (concretePhaseDom pbellMin ε c) (concreteTau0 ε c S) ∧
    (∀ p ∈ concretePhaseDom pbellMin ε c,
      let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
      concreteTau0 ε c S p < 2 * τ₁ ∧
      S.A q ∈ Ioo (0 : ℝ) 2.9 ∧
      fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p = τ₁ ^ 2 * S.A q ∧
      fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p (1, 0) = S.V (q, S.A q) ∧
      fderiv ℝ (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S)) p (0, 1) =
        c⁻¹ * fctThetaD (vAlpha 1 τ₁) (concreteTau0 ε c S p) /
          Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) p)) :=
  concreteBox_specK .star h

lemma concreteBox_phi_id {K4 ε c : ℝ} (h : concreteBoxValid K4 ε c) :
    let T := concreteBoxT K4 ε c
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    ∀ {lam L1 α x : ℝ}, 0 ≤ x → x ≤ 2.4 →
      τ₁ ^ 3 * (x * ((L1 - ctTheta1 ε / c) / τ₁ ^ 2 - π ^ 2 / 36 * x ^ 2 +
        T.r τ₁ K4 (((L1 - ctTheta1 ε / c) / τ₁ ^ 2, lam, α), x ^ 2))) =
        concretePhiLambda K4 ε c lam (τ₁ * x) L1 α :=
  concreteBox_phi_idK .star h

/-- Extended `V` function `Y ↦ S.V ((ell1, 1, α), clampY Y)` on `[0, 3.6]` agreeing with `S.V` on `[0, 3.5]`. -/
noncomputable def concreteInnerV (K4 ε c L1 α Y : ℝ) : ℝ :=
  concreteInnerVK .star K4 ε c L1 α Y

/-- Concrete inner-amplitude family of Lemma `fct:inner-symbols` (b3)–(b4). -/
noncomputable def concreteInnerFamily (K4 ε : ℝ) : FctInnerFamily :=
  concreteInnerFamilyK .star K4 ε

lemma concrete_eB_id {K4 ε c L1 α u : ℝ} (hc : 0 < c) :
    ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
      (((fctInnerT c (concreteInnerV K4 ε c L1 α) u) ^ 2 : ℝ) +
        Complex.I * ((fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) (fctInnerT c (concreteInnerV K4 ε c L1 α) u) : ℝ) : ℂ)) =
    (((2 : ℝ) ^ (-(4 / 3 : ℝ)) * τs ^ 2 * u ^ 2 : ℝ) : ℂ) + (concreteInnerFamily K4 ε).eB c L1 α u :=
  concrete_eB_idK .star hc

lemma concrete_eA_id {K4 ε c L1 α u : ℝ} (hc : 0 < c)
    (hVA : (concreteBoxS K4 ε c).V ((concreteEll1 ε c L1, (1 : ℝ), α),
      (concreteBoxS K4 ε c).A (concreteEll1 ε c L1, (1 : ℝ), α)) ≠ 0) :
    let V := concreteInnerV K4 ε c L1 α
    let T := fctInnerT c V u
    let S := concreteBoxS K4 ε c
    let q := (concreteEll1 ε c L1, (1 : ℝ), α)
    let uL := -fctKappa c * S.V (q, S.A q)
    let rhoK := phiKillDivM (c ^ (-(1 / 12 : ℝ))) T / (1 - (L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) T)
    (Complex.I * ((c * T : ℝ) : ℂ) - rhoK) / (uL : ℂ) =
      -(Complex.I * (u : ℂ)) + (concreteInnerFamily K4 ε).eA c L1 α u :=
  concrete_eA_idK .star hc hVA

noncomputable def pbKV : ℝ :=
  pbKVK .star

lemma pbKV_nonneg : 0 ≤ pbKV :=
  pbKV_nonnegK .star

lemma concrete_adm_facts {K4 ε c L1 α : ℝ}
    (hc : max 100 ((30 * pbC0 + 1) ^ 2) ≤ c)
    (hadm : (concreteInnerFamily K4 ε).adm c L1 α) :
    let S := concreteBoxS K4 ε c
    let q := (concreteEll1 ε c L1, (1 : ℝ), α)
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    let V := concreteInnerV K4 ε c L1 α
    0 < c ∧ 100 ≤ c ∧ τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) ∧
    q ∈ S.Ω ∧ concreteEll1 ε c L1 ∈ Ioo (0 : ℝ) 2.55 ∧
    S.A q ∈ Ioo (0 : ℝ) 2.9 ∧ S.A q ≤ 4 * c ^ (-(1 / 6 : ℝ)) ∧
    |L1| ≤ (8 + |ctTheta1 ε|) * c ^ (-(2 / 3 : ℝ)) ∧
    JC 16 Yint (fun y => S.V (q, y) - τs) ((Nat.factorial 16 : ℝ) * (pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)))) ∧
    (FctVJets pbKV c V ∧ ∀ y ∈ Icc (0 : ℝ) 3.5, V y = S.V (q, y)) ∧
    |S.V (q, S.A q) - τs| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) ∧
    |V 0 - τs| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) :=
  concrete_adm_factsK .star hc hadm



end FormalResearch.SignUncertainty

