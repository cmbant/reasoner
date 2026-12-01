/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpIntegrand


public import FormalResearch.SignUncertainty.FctInnerConcreteSetup
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctVacuumPointwise
public import FormalResearch.SignUncertainty.FctWarpZeroK
public import FormalResearch.SignUncertainty.FctKernelBandStar
public import FormalResearch.SignUncertainty.FctKernelCEBand

/-!
# Integrability and parametric derivatives of `fctWarpI` (`fct:warp-asymp` (1))

Leaf module proving:
* `integrableOn_fctWarpIntegrand`: for `1 ≤ K4`, `ε = ±1`, large `c`, and arbitrary `(L₁, α)`,
  `τ ↦ fctWarpIntegrand K4 ε c L1 α τ` is integrable on `Ioi 0` (`O(τ^{-1/2})` near `0`,
  `O((1+τ)^{-2})` on `[1, ∞)`).
* `hasDerivAt_fctWarpI_L`, `hasDerivAt_fctWarpI_alpha`: parametric derivatives of `fctWarpI` with
  respect to `L₁` and `α` via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
* `fctWarpIntegrandDerivL_eq_edge`, `fctWarpIntegrandDerivAlpha_eq_edge`: exact imaginary-axis
  factorizations matching `concreteEdgeAmp` and `(1 - L₁ φ_kill / m)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff Interval
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty
theorem hasDerivAt_fctWarpI_LK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : kindEps kind ε) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) (L1 α : ℝ) :
    HasDerivAt (fun x : ℝ => (fctWarpIK kind) K4 ε c x α)
      (Complex.I * ∫ τ in Ioi (0 : ℝ), (fctWarpIntegrandDerivLK kind) K4 ε c L1 α τ) L1 := by
  have hc0 : 0 < c := by linarith
  obtain ⟨g, hg_int, _, hg_bd⟩ :=
    (fctWarpIntegrand_domK kind) hK4 (kindEps_disj kind hε) hc1 hτ₁ (L_max := |L1| + 1) (α_max := |α|) (by positivity) (abs_nonneg α)
  have hd_int : HasDerivAt (fun x : ℝ => ∫ τ in Ioi (0 : ℝ), (fctWarpIntegrandK kind) K4 ε c x α τ)
      (∫ τ in Ioi (0 : ℝ), (fctWarpIntegrandDerivLK kind) K4 ε c L1 α τ) L1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun x τ => (fctWarpIntegrandK kind) K4 ε c x α τ)
      (F' := fun x τ => (fctWarpIntegrandDerivLK kind) K4 ε c x α τ)
      (x₀ := L1) (s := Metric.ball L1 1) (bound := g) (Metric.ball_mem_nhds L1 one_pos)
      ?_ ?_ ?_ ?_ hg_int ?_).2
    · exact Eventually.of_forall fun x =>
        ((fctWarpIntegrand_continuousOnK kind) hK4 hc0 hτ₁).aestronglyMeasurable measurableSet_Ioi
    · exact (integrableOn_fctWarpIntegrandK kind) hK4 (kindEps_disj kind hε) hc1 hτ₁ L1 α
    · exact ((fctWarpIntegrandDerivL_continuousOnK kind) hK4 hc0 hτ₁).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ x hx => ?_
      have hx_bd : |x| ≤ |L1| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        linarith [abs_sub_abs_le_abs_sub x L1]
      exact (hg_bd hx_bd le_rfl τ hτ).2.1
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ x _ => ?_
      have hξ : ∀ y : ℝ, 0 < fctXi1 y := fun y => by unfold fctXi1; positivity
      have hlog : ∀ y : ℝ, Real.log (π ^ 2 * fctXi1 y) = y := fun y => by
        unfold fctXi1; rw [mul_div_cancel₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.log_exp]
      set K_m : ℂ := (1 - (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (FormalResearch.Asymptotics.binetDiff c ((τ : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (c : ℂ) * ((-Real.pi ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ))
      have hm_eq : ∀ y : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 y) =
          K_m * Complex.exp (Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ)) := fun y => by
        rw [FormalResearch.CohnElkies.mellinK0_imag_eq c (fctXi1 y) τ (hξ y), hlog y]
        dsimp only [K_m]
        have hex : Complex.I * (c : ℂ) * ((y * τ - Real.pi ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) =
            Complex.I * (c : ℂ) * ((-Real.pi ^ 2 / 36 * τ ^ 3 + FormalResearch.CohnElkies.edgeR τ : ℝ) : ℂ) +
              Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ) := by push_cast; ring
        rw [hex, Complex.exp_add]; ring
      have hdm : HasDerivAt (fun y : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 y))
          (Complex.I * ((c * τ : ℝ) : ℂ) * mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 x)) x := by
        have hfun : (fun y : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 y)) =
            fun y : ℝ => K_m * Complex.exp (Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ)) :=
          funext hm_eq
        rw [hfun]
        have he1 : HasDerivAt (fun y : ℝ => Complex.I * ((c * τ : ℝ) : ℂ) * (y : ℂ))
            (Complex.I * ((c * τ : ℝ) : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * ((c * τ : ℝ) : ℂ))
        have he2 := (he1.cexp).const_mul K_m
        refine he2.congr_deriv ?_
        rw [hm_eq x]; ring
      have hds : HasDerivAt (fun y : ℝ => stripG ((τ : ℂ) * Complex.I) +
          (y : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I))
          (FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)) x := by
        have hy := ((hasDerivAt_id x).ofReal_comp).mul_const
          (FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I))
        exact ((hasDerivAt_const x (stripG ((τ : ℂ) * Complex.I))).add hy).congr_deriv (by simp)
      have hd_prod := hdm.mul ((hds.mul_const ((fctDcompAtK kind) K4 c α ((τ : ℂ) * Complex.I))).mul_const
        (ctHGk kind ε ((τ : ℂ) * Complex.I)))
      refine hd_prod.congr_deriv ?_
      unfold fctWarpIntegrandDerivLK fctWarpIntegrandK fctWarpAK
      ring
  exact hd_int.const_mul Complex.I

theorem hasDerivAt_fctWarpI_alphaK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : kindEps kind ε) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) (L1 α : ℝ) :
    HasDerivAt (fun x : ℝ => (fctWarpIK kind) K4 ε c L1 x)
      (Complex.I * ∫ τ in Ioi (0 : ℝ), (fctWarpIntegrandDerivAlphaK kind) K4 ε c L1 α τ) α := by
  have hc0 : 0 < c := by linarith
  obtain ⟨g, hg_int, _, hg_bd⟩ :=
    (fctWarpIntegrand_domK kind) hK4 (kindEps_disj kind hε) hc1 hτ₁ (L_max := |L1|) (α_max := |α| + 1) (abs_nonneg L1) (by positivity)
  have hd_int : HasDerivAt (fun x : ℝ => ∫ τ in Ioi (0 : ℝ), (fctWarpIntegrandK kind) K4 ε c L1 x τ)
      (∫ τ in Ioi (0 : ℝ), (fctWarpIntegrandDerivAlphaK kind) K4 ε c L1 α τ) α := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun x τ => (fctWarpIntegrandK kind) K4 ε c L1 x τ)
      (F' := fun x τ => (fctWarpIntegrandDerivAlphaK kind) K4 ε c L1 x τ)
      (x₀ := α) (s := Metric.ball α 1) (bound := g) (Metric.ball_mem_nhds α one_pos)
      ?_ ?_ ?_ ?_ hg_int ?_).2
    · exact Eventually.of_forall fun x =>
        ((fctWarpIntegrand_continuousOnK kind) hK4 hc0 hτ₁).aestronglyMeasurable measurableSet_Ioi
    · exact (integrableOn_fctWarpIntegrandK kind) hK4 (kindEps_disj kind hε) hc1 hτ₁ L1 α
    · exact ((fctWarpIntegrandDerivAlpha_continuousOnK kind) hK4 hc0 hτ₁).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ x hx => ?_
      have hx_bd : |x| ≤ |α| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        linarith [abs_sub_abs_le_abs_sub x α]
      exact (hg_bd le_rfl hx_bd τ hτ).2.2
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ x _ => ?_
      set wτ : ℂ := ((vAlpha 1 (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) +
        Complex.I * ((fctThetaD (vAlpha 1 (c ^ (-(1 / 4 : ℝ)))) τ : ℝ) : ℂ)
      have hD_eq : ∀ y : ℝ, (fctDcompAtK kind) K4 c y ((τ : ℂ) * Complex.I) =
          (fctDcompAtK kind) K4 c 0 ((τ : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * wτ) := fun y => by
        rw [(fctDcompAt_alpha_decompK kind) hK4 hc0 hτ₁ y τ]
        congr 2; dsimp only [wτ]; ring
      have hd_D : HasDerivAt (fun y : ℝ => (fctDcompAtK kind) K4 c y ((τ : ℂ) * Complex.I))
          ((fctDcompAtK kind) K4 c x ((τ : ℂ) * Complex.I) * wτ) x := by
        have hfun : (fun y : ℝ => (fctDcompAtK kind) K4 c y ((τ : ℂ) * Complex.I)) =
            fun y : ℝ => (fctDcompAtK kind) K4 c 0 ((τ : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * wτ) :=
          funext hD_eq
        rw [hfun]
        have he1 : HasDerivAt (fun y : ℝ => (y : ℂ) * wτ) wτ x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const wτ
        refine ((he1.cexp).const_mul _).congr_deriv ?_
        rw [hD_eq x]; ring
      have hd_A := ((hasDerivAt_const x (stripG ((τ : ℂ) * Complex.I) +
        (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I))).mul hd_D).mul_const
          (ctHGk kind ε ((τ : ℂ) * Complex.I))
      have hd_all := hd_A.const_mul (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L1))
      refine hd_all.congr_deriv ?_
      unfold fctWarpIntegrandDerivAlphaK fctWarpIntegrandK fctWarpAK
      dsimp only [wτ]; ring
  exact hd_int.const_mul Complex.I

/-! Star wrappers (the star case of the kind-indexed derivatives). -/
theorem hasDerivAt_fctWarpI_L {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (L1 α : ℝ) :
    HasDerivAt (fun x : ℝ => fctWarpI K4 ε c x α)
      (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivL K4 ε c L1 α τ) L1 :=
  hasDerivAt_fctWarpI_LK .star hK4 hε hc1 hτ₁ L1 α

theorem hasDerivAt_fctWarpI_alpha {K4 ε c : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc1 : 1 ≤ c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (L1 α : ℝ) :
    HasDerivAt (fun x : ℝ => fctWarpI K4 ε c L1 x)
      (Complex.I * ∫ τ in Ioi (0 : ℝ), fctWarpIntegrandDerivAlpha K4 ε c L1 α τ) α :=
  hasDerivAt_fctWarpI_alphaK .star hK4 hε hc1 hτ₁ L1 α

end FormalResearch.SignUncertainty

