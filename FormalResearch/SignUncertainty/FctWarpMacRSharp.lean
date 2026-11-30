/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacThetaSharp

/-!
# Macroscopic band `fct:warp-asymp` (3): the sharp error `R - m`

`R = farR = m + c⁻¹ θ_ε' - c⁻¹ ϑ_D'` (so `Φ' = L - R`).  `iteratedDeriv_farR_eq` is the exact formula for the derivatives
`R^{(j)} = m^{(j)} + c⁻¹ θ_ε^{(j+1)} - c⁻¹ ϑ_D^{(j+1)}` on `t > 0`; `farR_err_sharp` bounds the error
`E_c = R - m` in every order, `|E_c^{(j)}(t)| ≤ D_j (1 + K₄) (τ₁⁴ + τ₁⁶ t^{-(j+1)})`, `τ₁ = c^{-1/4}`
(from `farTheta_deriv_bounds` and the sharp `thetaD_sharp_cinv`).  This is the form needed for the saddle zone: `c⁻¹ θ'` is bounded by `τ₁⁴`,
and `c⁻¹ ϑ_D'` is `τ₁⁶ t^{-1}` (`τ₁⁵` at `t ≈ τ₁`), much smaller than the generic `τ₁³` of `farR_rel_bounds`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- **Exact derivatives of `R`**: `R^{(j)} = m^{(j)} + c⁻¹ θ_ε^{(j+1)} - c⁻¹ ϑ_D^{(j+1)}` on `t > 0`. -/
lemma iteratedDeriv_farR_eq {K4 ε c α : ℝ} (hK4 : 1 ≤ K4) (hε : ε = 1 ∨ ε = -1) (hc : 16 ≤ c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose)
    (hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1) (hα : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (farR K4 ε c α) t = iteratedDeriv j uctM t +
      c⁻¹ * iteratedDeriv (j + 1) (outerTheta ε) t -
        c⁻¹ * iteratedDeriv (j + 1) (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv_th⟩ := vTotal_thetaD_edge_bounds_pos 0
  have hc1 : 1 ≤ c := by linarith only [hc]
  obtain ⟨_, hth_cd, _, _, _⟩ := hv_th hK4 hc1 hτD hK4τ hα
  set v := vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) with hvdef
  have hϑ_cd : ContDiff ℝ ∞ (fctThetaD v) := hth_cd
  have hθ_cd : ContDiff ℝ ∞ (outerTheta ε) := (contDiff_outerTheta ε).of_le le_top
  have hdθ_cd : ContDiff ℝ ∞ (deriv (outerTheta ε)) := (contDiff_infty_iff_deriv.mp hθ_cd).2
  have hdϑ_cd : ContDiff ℝ ∞ (deriv (fctThetaD v)) := (contDiff_infty_iff_deriv.mp hϑ_cd).2
  have hm_cd : ContDiffOn ℝ ∞ uctM (Ioi 0) := CtMDeriv.contDiffOn_hankelEdgeM
  have hR_eq : farR K4 ε c α = (uctM + fun t => c⁻¹ * deriv (outerTheta ε) t) -
      fun t => c⁻¹ * deriv (fctThetaD v) t := rfl
  have hcdm : ContDiffAt ℝ j uctM t := (hm_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le
    (WithTop.coe_le_coe.mpr le_top)
  have hcdθ : ContDiffAt ℝ j (fun s => c⁻¹ * deriv (outerTheta ε) s) t :=
    ((contDiff_const.mul hdθ_cd).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcdϑ : ContDiffAt ℝ j (fun s => c⁻¹ * deriv (fctThetaD v) s) t :=
    ((contDiff_const.mul hdϑ_cd).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_add : ContDiffAt ℝ j (uctM + fun s => c⁻¹ * deriv (outerTheta ε) s) t := hcdm.add hcdθ
  rw [hR_eq, iteratedDeriv_sub hcd_add hcdϑ, iteratedDeriv_add hcdm hcdθ,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', ← iteratedDeriv_succ']

/-- **The sharp error of `R`** (see the module docstring). -/
lemma farR_err_sharp : ∃ D : ℕ → ℝ, (∀ k, 0 ≤ D k) ∧ ∀ {K4 ε c α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → 16 ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ j : ℕ, ∀ t : ℝ, 0 < t →
      |iteratedDeriv j (farR K4 ε c α) t - iteratedDeriv j uctM t| ≤
        D j * (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 * (t ^ (j + 1))⁻¹) := by
  obtain ⟨M, hM0, hM⟩ := thetaD_sharp_cinv
  have hθ : ∀ n : ℕ, ∃ Cθ : ℕ → ℝ, (∀ k, 0 ≤ Cθ k) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ τ : ℝ, |iteratedDeriv k (outerTheta ε) τ| ≤ Cθ k :=
    fun n => farTheta_deriv_bounds n
  choose Cθ hCθ0 hCθ using hθ
  refine ⟨fun j => Cθ (j + 1) (j + 1) + M (j + 1), fun j => add_nonneg (hCθ0 _ _) (hM0 _), ?_⟩
  intro K4 ε c α hK4 hε hc hτD hK4τ hα j t ht
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by
    have : 0 ≤ τ₁ ^ 2 := sq_nonneg _
    linarith only [hα, this]
  rw [iteratedDeriv_farR_eq hK4 hε hc hτD hK4τ hα2 j ht]
  have b1 := hCθ (j + 1) (j + 1) (by omega) le_rfl ε hε t
  have b2 := hM hK4 hc0 hτD hK4τ hα (j + 1) t ht
  have hK4nn : 0 ≤ K4 := by linarith only [hK4]
  have e1 : c⁻¹ * |iteratedDeriv (j + 1) (outerTheta ε) t| ≤ τ₁ ^ 4 * Cθ (j + 1) (j + 1) := by
    rw [hcinv]; exact mul_le_mul_of_nonneg_left b1 (by positivity)
  have e0 : iteratedDeriv j uctM t + c⁻¹ * iteratedDeriv (j + 1) (outerTheta ε) t -
      c⁻¹ * iteratedDeriv (j + 1) (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) t -
        iteratedDeriv j uctM t = c⁻¹ * iteratedDeriv (j + 1) (outerTheta ε) t -
      c⁻¹ * iteratedDeriv (j + 1) (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) t := by ring
  rw [e0]
  have a1 := abs_sub (c⁻¹ * iteratedDeriv (j + 1) (outerTheta ε) t)
    (c⁻¹ * iteratedDeriv (j + 1) (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) t)
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)] at a1
  have hCθ0' := hCθ0 (j + 1) (j + 1)
  have hMj := hM0 (j + 1)
  have hP : 0 ≤ (t ^ (j + 1))⁻¹ := by positivity
  have hdiff : (Cθ (j + 1) (j + 1) + M (j + 1)) * (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 * (t ^ (j + 1))⁻¹) -
      (τ₁ ^ 4 * Cθ (j + 1) (j + 1) + M (j + 1) * (1 + K4) * τ₁ ^ 6 * (t ^ (j + 1))⁻¹) =
      τ₁ ^ 4 * (Cθ (j + 1) (j + 1) * K4) + τ₁ ^ 4 * (M (j + 1) * (1 + K4)) +
        τ₁ ^ 6 * (t ^ (j + 1))⁻¹ * (Cθ (j + 1) (j + 1) * (1 + K4)) := by ring
  have hnn : 0 ≤ τ₁ ^ 4 * (Cθ (j + 1) (j + 1) * K4) + τ₁ ^ 4 * (M (j + 1) * (1 + K4)) +
      τ₁ ^ 6 * (t ^ (j + 1))⁻¹ * (Cθ (j + 1) (j + 1) * (1 + K4)) := by
    have : 0 ≤ 1 + K4 := by linarith only [hK4nn]
    positivity
  linarith only [a1, e1, b2, hdiff, hnn]

/-- info: 'FormalResearch.SignUncertainty.iteratedDeriv_farR_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iteratedDeriv_farR_eq

/-- info: 'FormalResearch.SignUncertainty.farR_err_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farR_err_sharp

end FormalResearch.SignUncertainty
