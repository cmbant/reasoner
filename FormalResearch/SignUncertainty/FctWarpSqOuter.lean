/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpOuterIbp
public import FormalResearch.SignUncertainty.FctExactIbp
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete
public import FormalResearch.SignUncertainty.FctWarpSqOuterK

/-!
# Outer shoulder bounds and MVT estimate for `warpSqDensity` on the Airy window (`fct:warp-win`)

Leaf helper module for `FctWarpAsympWin.lean`:
* Splits off the outer shoulder tail `warpSqOut` of `warpSqDensity` using `outerChiOut c τ`
  on the Airy window `L ∈ [fctWarpL1 h ε c, Sw * c^{-2/3}]`.
* Shows that `warpSqOut K4 ε c L1 α L` and its `L`-derivative `warpSqOutDeriv` satisfy uniform
  shoulder IBP bounds `|warpSqOut| ≤ C * c^{-(85/24)}` and `|warpSqOutDeriv| ≤ C * c^{-(61/24)}`
  via `fct_edge_ibp_shoulder` (`n = 15`) and `outerPhi_shoulder_bounds`, yielding the MVT bound
  `|warpSqOut L - warpSqOut L1| ≤ C * c^{-(61/24)} * (L - L1)`.
* Establishes `fctWarpZero_window_geom`: uniform lower/upper `c^{-2/3}` bounds on `fctWarpL1` and
  verification that `concreteEll1 ε c L ∈ Ioo 0 2.55` across `[fctWarpL1 h ε c, Sw * c^{-2/3}]`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. Outer shoulder tail definitions and phase factorization -/

/-- Complex outer-shoulder integral of `warpSqDensity` (`outerChiOut c τ` cutoff). -/
noncomputable def warpSqOutComplex (K4 ε c L1 α L : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) *
    (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
      fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I))


/-- Real outer-shoulder contribution to `warpSqDensity` at `ξ = fctXi1 L`. -/
noncomputable def warpSqOut (K4 ε c L1 α L : ℝ) : ℝ :=
  (c ^ (1 / 3 : ℝ) / π) * (warpSqOutComplex K4 ε c L1 α L).re


/-- `L`-derivative of `warpSqOutComplex`. -/
noncomputable def warpSqOutDerivComplex (K4 ε c L1 α L : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) *
    (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
      fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I))


/-- `L`-derivative of `warpSqOut`. -/
noncomputable def warpSqOutDeriv (K4 ε c L1 α L : ℝ) : ℝ :=
  (c ^ (1 / 3 : ℝ) / π) * (warpSqOutDerivComplex K4 ε c L1 α L).re


lemma mellin_fctWarpA_eq_edge {K4 ε c L1 α L τ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hτ : 0 < τ) :
    mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((c * outerPhi K4 ε c L α τ - π / 4 : ℝ) : ℂ)) *
        concreteEdgeAmp K4 c L1 α τ :=
  mellin_fctWarpA_eq_edgeK .star hε hc hτ

private lemma concreteEdgeAmp_edge_bounds (n : ℕ) :
    ∃ (A0 A1 : ℝ), 0 ≤ A0 ∧ 0 ≤ A1 ∧
      ∀ {K4 c L1 α : ℝ}, 1 ≤ K4 → 1 ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        |L1| ≤ c ^ (-(1 / 2 : ℝ)) →
        ContDiffOn ℝ (n : ℕ) (concreteEdgeAmp K4 c L1 α) (Ioi 0) ∧
        ContDiffOn ℝ (n : ℕ) (fun t : ℝ => (t : ℂ) * concreteEdgeAmp K4 c L1 α t) (Ioi 0) ∧
        (∀ k ≤ n, ∀ τ : ℝ, 1.85 * c ^ (-(1 / 4 : ℝ)) < τ →
          ‖iteratedDeriv k (concreteEdgeAmp K4 c L1 α) τ‖ ≤
            A0 * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) ∧
        (∀ k ≤ n, ∀ τ : ℝ, 1.85 * c ^ (-(1 / 4 : ℝ)) < τ →
          ‖iteratedDeriv k (fun t : ℝ => (t : ℂ) * concreteEdgeAmp K4 c L1 α t) τ‖ ≤
            A1 * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :=
  concreteEdgeAmp_edge_boundsK .star n

private lemma shoulder_ibp_of_edge_amp :
    ∃ (C_ibp c₀ : ℝ), 0 ≤ C_ibp ∧ 16 ≤ c₀ ∧
      ∀ {K4 ε c L α A : ℝ} {amp : ℝ → ℂ},
        1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        concreteEll1 ε c L < 2.55 →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        0 ≤ A →
        ContDiffOn ℝ (15 : ℕ) amp (Ioi 0) →
        (∀ k ≤ 15, ∀ τ : ℝ, 1.85 * c ^ (-(1 / 4 : ℝ)) < τ →
          ‖iteratedDeriv k amp τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * amp τ *
          Complex.exp (Complex.I * ((c * outerPhi K4 ε c L α τ - π / 4 : ℝ) : ℂ))) (Ioi 0) ∧
        ‖∫ τ in Ioi (0 : ℝ), ((outerChiOut c τ : ℝ) : ℂ) * amp τ *
          Complex.exp (Complex.I * ((c * outerPhi K4 ε c L α τ - π / 4 : ℝ) : ℂ))‖ ≤
          C_ibp * A * c ^ (-(31 / 8 : ℝ)) :=
  shoulder_ibp_of_edge_ampK .star

/-- Shoulder IBP bounds on `warpSqOutComplex` and `warpSqOutDerivComplex`. -/
lemma warpSqOutComplex_bounds :
    ∃ (C_out c₀ : ℝ), 0 ≤ C_out ∧ 16 ≤ c₀ ∧
      ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        |L1| ≤ c ^ (-(1 / 2 : ℝ)) →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        concreteEll1 ε c L < 2.55 →
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
          (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0) ∧
        IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
          (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
            fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0) ∧
        ‖warpSqOutComplex K4 ε c L1 α L‖ ≤ C_out * c ^ (-(31 / 8 : ℝ)) ∧
        ‖warpSqOutDerivComplex K4 ε c L1 α L‖ ≤ C_out * c ^ (-(23 / 8 : ℝ)) :=
  warpSqOutComplex_boundsK .star

/-- Kind-indexed form of `hasDerivAt_warpSqOut` (star: `hasDerivAt_warpSqOut`). -/
private lemma hasDerivAt_warpSqOutK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α L : ℝ}
    (_hK4 : 1 ≤ K4) (_hε : kindEps kind ε) (_hc1 : 1 ≤ c)
    (_hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose)
    (hint0_L : ∀ x : ℝ, IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0))
    (hint1_L : IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
        (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0)) :
    HasDerivAt ((warpSqOutK kind) K4 ε c L1 α) ((warpSqOutDerivK kind) K4 ε c L1 α L) L := by
  let F : ℝ → ℝ → ℂ := fun x τ => ((outerChiOut c τ : ℝ) : ℂ) *
    (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))
  let F' : ℝ → ℝ → ℂ := fun x τ => ((outerChiOut c τ : ℝ) : ℂ) *
    (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) *
      (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))
  have hm_norm_eq : ∀ x τ : ℝ, ‖F' x τ‖ = ‖F' L τ‖ := fun x τ => by
    dsimp only [F']
    rw [mellinK0_fctXi1_shift (L1 := L)]
    have hex1 : ‖Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ))‖ = 1 := by
      simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (c * (x - L) * τ)
    have hrew : ((outerChiOut c τ : ℝ) : ℂ) * (Complex.I * ((c * τ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ)) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L)) *
        (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ)) * F' L τ := by
      dsimp only [F']; ring
    rw [hrew, norm_mul, hex1, one_mul]
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := fun x =>
    (hint0_L x).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' L) (volume.restrict (Ioi 0)) :=
    hint1_L.aestronglyMeasurable
  have hdC : HasDerivAt ((warpSqOutComplexK kind) K4 ε c L1 α) ((warpSqOutDerivComplexK kind) K4 ε c L1 α L) L := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := F) (F' := F') (x₀ := L) (s := univ) (bound := fun τ => ‖F' L τ‖) univ_mem
      (Eventually.of_forall hF_meas) (hint0_L L) hF'_meas ?_ hint1_L.norm ?_).2
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ x _ => ?_
      rw [hm_norm_eq]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ x _ => ?_
      have hξ : ∀ y : ℝ, 0 < fctXi1 y := fun y => by unfold fctXi1; positivity
      have hlog : ∀ y : ℝ, Real.log (π ^ 2 * fctXi1 y) = y := fun y => by
        unfold fctXi1; rw [mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_exp]
      set Km : ℂ := (1 - (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (FormalResearch.Asymptotics.binetDiff c ((τ : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (c : ℂ) * ((-π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ))
      have hm_eq : ∀ y : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 y) =
          Km * Complex.exp (Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ)) := fun y => by
        rw [FormalResearch.CohnElkies.mellinK0_imag_eq c (fctXi1 y) τ (hξ y), hlog y]
        dsimp only [Km]
        have hex : Complex.I * (c : ℂ) * ((y * τ - π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) =
            Complex.I * (c : ℂ) * ((-π ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) +
              Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ) := by push_cast; ring
        rw [hex, Complex.exp_add]; ring
      have hdm : HasDerivAt (fun y : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 y))
          (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x)) x := by
        rw [show (fun y : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 y)) =
            fun y : ℝ => Km * Complex.exp (Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ)) from funext hm_eq]
        have he1 : HasDerivAt (fun y : ℝ => Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ))
            (Complex.I * ((c * τ : ℝ) : ℂ)) x := by
          simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * ((c * τ : ℝ) : ℂ)))
        have he2 := (he1.cexp.const_mul Km)
        convert he2 using 1; rw [hm_eq x]; ring
      have htot := (hdm.mul_const ((fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))).const_mul ((outerChiOut c τ : ℝ) : ℂ)
      convert htot using 1
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt L hdC).const_mul (c ^ (1 / 3 : ℝ) / π)

private lemma hasDerivAt_warpSqOut {K4 ε c L1 α L : ℝ}
    (_hK4 : 1 ≤ K4) (_hε : ε = 1 ∨ ε = -1) (_hc1 : 1 ≤ c)
    (_hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hint0_L : ∀ x : ℝ, IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0))
    (hint1_L : IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
        fctWarpA K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0)) :
    HasDerivAt (warpSqOut K4 ε c L1 α) (warpSqOutDeriv K4 ε c L1 α L) L :=
  hasDerivAt_warpSqOutK StripKernelChoice.star _hK4 _hε _hc1 _hτD hint0_L hint1_L

/-- Kind-indexed form of `warpSqOut_mvt_bound` (star: `warpSqOut_mvt_bound`). -/
theorem warpSqOut_mvt_boundK (kind : StripKernelChoice) [KernelBandFacts kind] :
    ∃ (C c₀ : ℝ), 0 ≤ C ∧ 16 ≤ c₀ ∧
      ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (kindEps kind ε) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        |L1| ≤ c ^ (-(1 / 2 : ℝ)) →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        L1 ≤ L →
        concreteEll1 ε c L < 2.55 →
        |(warpSqOutK kind) K4 ε c L1 α L| ≤ C * c ^ (-(85 / 24 : ℝ)) ∧
        |(warpSqOutDerivK kind) K4 ε c L1 α L| ≤ C * c ^ (-(61 / 24 : ℝ)) ∧
        |(warpSqOutK kind) K4 ε c L1 α L - (warpSqOutK kind) K4 ε c L1 α L1| ≤
          C * c ^ (-(61 / 24 : ℝ)) * (L - L1) := by
  obtain ⟨C_out, c_sh, hCout0, hc16, hsh⟩ := (warpSqOutComplex_boundsK kind)
  refine ⟨C_out / π, c_sh, by positivity, hc16, ?_⟩
  intro K4 ε c L1 α L hK4 hε hc hτD hK4τ hL1 hα hL1_le_L hell
  have hc1 : 1 ≤ c := by linarith only [hc16, hc]
  have hc0 : 0 < c := by linarith only [hc1]
  have hsh_L := hsh hK4 hε hc hτD hK4τ hL1 hα hell
  have hpref0 : 0 ≤ c ^ (1 / 3 : ℝ) / π := by positivity
  have hc13_318 : c ^ (1 / 3 : ℝ) * c ^ (-(31 / 8 : ℝ)) = c ^ (-(85 / 24 : ℝ)) := by
    rw [← Real.rpow_add hc0]; congr 1; norm_num
  have hc13_238 : c ^ (1 / 3 : ℝ) * c ^ (-(23 / 8 : ℝ)) = c ^ (-(61 / 24 : ℝ)) := by
    rw [← Real.rpow_add hc0]; congr 1; norm_num
  have hw0 : |(warpSqOutK kind) K4 ε c L1 α L| ≤ C_out / π * c ^ (-(85 / 24 : ℝ)) := by
    unfold warpSqOutK
    rw [abs_mul, abs_of_nonneg hpref0]
    calc (c ^ (1 / 3 : ℝ) / π) * |((warpSqOutComplexK kind) K4 ε c L1 α L).re|
        ≤ (c ^ (1 / 3 : ℝ) / π) * (C_out * c ^ (-(31 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hsh_L.2.2.1) hpref0
      _ = C_out / π * (c ^ (1 / 3 : ℝ) * c ^ (-(31 / 8 : ℝ))) := by ring
      _ = C_out / π * c ^ (-(85 / 24 : ℝ)) := by rw [hc13_318]
  have hw1_all : ∀ x : ℝ, concreteEll1 ε c x < 2.55 →
      |(warpSqOutDerivK kind) K4 ε c L1 α x| ≤ C_out / π * c ^ (-(61 / 24 : ℝ)) := fun x hx => by
    have hsh_x := hsh hK4 hε hc hτD hK4τ hL1 hα hx
    unfold warpSqOutDerivK
    rw [abs_mul, abs_of_nonneg hpref0]
    calc (c ^ (1 / 3 : ℝ) / π) * |((warpSqOutDerivComplexK kind) K4 ε c L1 α x).re|
        ≤ (c ^ (1 / 3 : ℝ) / π) * (C_out * c ^ (-(23 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hsh_x.2.2.2) hpref0
      _ = C_out / π * (c ^ (1 / 3 : ℝ) * c ^ (-(23 / 8 : ℝ))) := by ring
      _ = C_out / π * c ^ (-(61 / 24 : ℝ)) := by rw [hc13_238]
  have hint0_all : ∀ x : ℝ, IntegrableOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
      (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0) := by
    intro x
    have hm_eq : EqOn (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)))
        (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) * (concreteEdgeAmpK kind) K4 c L1 α τ *
          Complex.exp (Complex.I * ((c * (outerPhiK kind) K4 ε c x α τ - π / 4 : ℝ) : ℂ))) (Ioi 0) := fun τ hτ => by
      dsimp only; rw [(mellin_fctWarpA_eq_edgeK kind) hε hc0 hτ]; ring
    have h_shift : ∀ τ : ℝ, ((outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ)) * (((outerChiOut c τ : ℝ) : ℂ) *
          (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) := fun τ => by
      rw [mellinK0_fctXi1_shift (L1 := L)]; ring
    have h_norm_int : Integrable (fun τ : ℝ => ‖((outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))‖)
        (volume.restrict (Ioi 0)) := by
      refine hsh_L.1.norm.congr (ae_of_all _ fun τ => ?_)
      dsimp only
      have hex1 : ‖Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ))‖ = 1 := by
        simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (c * (x - L) * τ)
      have heq_f : ((outerChiOut c τ : ℝ) : ℂ) * (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) *
          (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ)) * (((outerChiOut c τ : ℝ) : ℂ) *
            (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) := by
        rw [mellinK0_fctXi1_shift (L1 := L)]; ring
      rw [heq_f, norm_mul (Complex.exp _) _, hex1, one_mul]
    have hmeas : AEStronglyMeasurable (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)) := by
      have hmul : (fun τ : ℝ => ((outerChiOut c τ : ℝ) : ℂ) *
          (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) =
          fun τ => Complex.exp (Complex.I * ((c * (x - L) * τ : ℝ) : ℂ)) * (((outerChiOut c τ : ℝ) : ℂ) *
            (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * (fctWarpAK kind) K4 ε c L1 α ((τ : ℂ) * Complex.I))) :=
        funext h_shift
      rw [hmul]
      refine AEStronglyMeasurable.mul ?_ hsh_L.1.aestronglyMeasurable
      exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    exact h_norm_int.mono' hmeas (ae_of_all _ fun τ => le_of_eq rfl)
  have hmvt : |(warpSqOutK kind) K4 ε c L1 α L - (warpSqOutK kind) K4 ε c L1 α L1| ≤
      C_out / π * c ^ (-(61 / 24 : ℝ)) * (L - L1) := by
    have h_deriv : ∀ x ∈ Icc L1 L, HasDerivWithinAt ((warpSqOutK kind) K4 ε c L1 α)
        ((warpSqOutDerivK kind) K4 ε c L1 α x) (Icc L1 L) x := fun x hx => by
      have hxL : concreteEll1 ε c x < 2.55 := by
        have : concreteEll1 ε c x ≤ concreteEll1 ε c L := by
          unfold concreteEll1
          exact div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) (by positivity)
        linarith only [this, hell]
      have hx_sh := hsh hK4 hε hc hτD hK4τ hL1 hα hxL
      exact ((hasDerivAt_warpSqOutK kind) hK4 hε hc1 hτD hint0_all hx_sh.2.1).hasDerivWithinAt
    have h_bd : ∀ x ∈ Icc L1 L, ‖(warpSqOutDerivK kind) K4 ε c L1 α x‖ ≤ C_out / π * c ^ (-(61 / 24 : ℝ)) := fun x hx => by
      have hxL : concreteEll1 ε c x < 2.55 := by
        have : concreteEll1 ε c x ≤ concreteEll1 ε c L := by
          unfold concreteEll1
          exact div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) (by positivity)
        linarith only [this, hell]
      rw [Real.norm_eq_abs]; exact hw1_all x hxL
    have hmv := (convex_Icc L1 L).norm_image_sub_le_of_norm_hasDerivWithin_le h_deriv h_bd
      (left_mem_Icc.mpr hL1_le_L) (right_mem_Icc.mpr hL1_le_L)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hL1_le_L)] at hmv
  exact ⟨hw0, hw1_all L hell, hmvt⟩

/-- Uniform bounds and MVT difference bound for `warpSqOut` on `[L1, L]` when `concreteEll1 ε c L < 2.55`.
Class: proved (`fct:warp-win` outer shoulder tail). -/
theorem warpSqOut_mvt_bound :
    ∃ (C c₀ : ℝ), 0 ≤ C ∧ 16 ≤ c₀ ∧
      ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
        |L1| ≤ c ^ (-(1 / 2 : ℝ)) →
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        L1 ≤ L →
        concreteEll1 ε c L < 2.55 →
        |warpSqOut K4 ε c L1 α L| ≤ C * c ^ (-(85 / 24 : ℝ)) ∧
        |warpSqOutDeriv K4 ε c L1 α L| ≤ C * c ^ (-(61 / 24 : ℝ)) ∧
        |warpSqOut K4 ε c L1 α L - warpSqOut K4 ε c L1 α L1| ≤
          C * c ^ (-(61 / 24 : ℝ)) * (L - L1) :=
  warpSqOut_mvt_boundK StripKernelChoice.star

/-! ### 4. Airy-window geometry of the zero pair `(L₁, α)` -/

/-- For `h : FctWarpSolveStmt K4` (`1 ≤ K4`) and any `Sw ≥ 1`, for `c` sufficiently large and
`L ∈ [fctWarpL1 h ε c, Sw * c^{-2/3}]`, the zero pair satisfies positive `c^{-2/3}` lower/upper
bounds and `concreteEll1 ε c L, concreteEll1 ε c (fctWarpL1 h ε c) ∈ Ioo 0 2.55`.
Class: proved (`fct:warp-win` domain geometry). -/

lemma fctWarpZero_window_geom {K4 : ℝ} (_hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (_hSw : 1 ≤ Sw) :
    ∃ (c0_L c₀ : ℝ), 0 < c0_L ∧ 32 ^ 4 ≤ c₀ ∧
      ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        fctWarpL1 h ε c ≤ L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
        c0_L * c ^ (-(2 / 3 : ℝ)) ≤ fctWarpL1 h ε c ∧
        |fctWarpL1 h ε c| ≤ c ^ (-(1 / 2 : ℝ)) ∧
        |fctWarpAlpha h ε c| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ∧
        concreteEll1 ε c L ∈ Ioo (0 : ℝ) 2.55 ∧
        concreteEll1 ε c (fctWarpL1 h ε c) ∈ Ioo (0 : ℝ) 2.55 ∧
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 ∧
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose :=
  fctWarpZero_window_geomK .star _hK4 h _hSw

/-- info: 'FormalResearch.SignUncertainty.warpSqOut_mvt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpSqOut_mvt_bound
/-- info: 'FormalResearch.SignUncertainty.fctWarpZero_window_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpZero_window_geom

end FormalResearch.SignUncertainty
