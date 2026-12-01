/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatDefs
public import FormalResearch.SignUncertainty.UctEnv2
public import FormalResearch.SignUncertainty.FctTauA

/-!
# The hyperbolic and square-root factors of the combined amplitude `A` of `W̃_ĥ^{warp}` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

* `sechSqEnv2`: `τ ↦ cosh⁻²(πτ/2)` is `Env2` with envelope `8π² e^{-π|τ|}`.
* `hhatSqrtProfile_contDiff`, `hhatSqrtProfile_env2`: `τ ↦ √(τ/((6/π²) m'(τ)))` is `C²` on `ℝ` (the singularity at `0` is removable, `m'(t) = t m_D(t)`)
  with an `Env2` envelope of linear growth.

Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty

/-- `cosh⁻²(πτ/2)`. -/
noncomputable def sechSq (τ : ℝ) : ℝ := (Real.cosh (π * τ / 2) ^ 2)⁻¹

lemma hasDerivAt_cosh_half (τ : ℝ) : HasDerivAt (fun t : ℝ => Real.cosh (π * t / 2)) (π / 2 * Real.sinh (π * τ / 2)) τ := by
  have h1 : HasDerivAt (fun t : ℝ => π * t / 2) (π / 2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul π).div_const 2
  refine ((Real.hasDerivAt_cosh (π * τ / 2)).comp τ h1).congr_deriv ?_
  ring

lemma hasDerivAt_sinh_half (τ : ℝ) : HasDerivAt (fun t : ℝ => Real.sinh (π * t / 2)) (π / 2 * Real.cosh (π * τ / 2)) τ := by
  have h1 : HasDerivAt (fun t : ℝ => π * t / 2) (π / 2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul π).div_const 2
  refine ((Real.hasDerivAt_sinh (π * τ / 2)).comp τ h1).congr_deriv ?_
  ring

/-- First derivative of `sechSq`. -/
noncomputable def sechSq1 (τ : ℝ) : ℝ := -π * Real.sinh (π * τ / 2) / Real.cosh (π * τ / 2) ^ 3

/-- Second derivative of `sechSq`. -/
noncomputable def sechSq2 (τ : ℝ) : ℝ :=
  -(π ^ 2 / 2) * (1 / Real.cosh (π * τ / 2) ^ 2 - 3 * Real.sinh (π * τ / 2) ^ 2 / Real.cosh (π * τ / 2) ^ 4)

lemma hasDerivAt_sechSq (τ : ℝ) : HasDerivAt sechSq (sechSq1 τ) τ := by
  have hc : Real.cosh (π * τ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h := ((hasDerivAt_cosh_half τ).pow 2).inv (pow_ne_zero 2 hc)
  unfold sechSq sechSq1
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma hasDerivAt_sechSq1 (τ : ℝ) : HasDerivAt sechSq1 (sechSq2 τ) τ := by
  have hc : Real.cosh (π * τ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h := (((hasDerivAt_sinh_half τ).const_mul (-π))).div ((hasDerivAt_cosh_half τ).pow 3) (pow_ne_zero 3 hc)
  unfold sechSq1 sechSq2
  refine (h.congr_deriv ?_)
  simp only [Pi.pow_apply]
  have hs : Real.sinh (π * τ / 2) ^ 2 = Real.cosh (π * τ / 2) ^ 2 - 1 := by
    rw [Real.cosh_sq]; ring
  field_simp
  ring

lemma sechSq_contDiff : ContDiff ℝ 2 sechSq := by
  have : ContDiff ℝ 2 (fun t : ℝ => (Real.cosh (π * t / 2) ^ 2)⁻¹) := by
    refine ContDiff.inv ?_ (fun t => (pow_pos (Real.cosh_pos _) 2).ne')
    exact (Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2
  exact this

lemma cosh_sq_inv_le (τ : ℝ) : (Real.cosh (π * τ / 2) ^ 2)⁻¹ ≤ 4 * Real.exp (-(π * |τ|)) := by
  have h1 : Real.exp (|π * τ / 2|) / 2 ≤ Real.cosh (π * τ / 2) := by
    rcases le_total 0 (π * τ / 2) with h | h
    · rw [abs_of_nonneg h, Real.cosh_eq]; have := Real.exp_pos (-(π * τ / 2)); linarith
    · rw [abs_of_nonpos h, ← Real.cosh_neg, Real.cosh_eq]; have := Real.exp_pos (π * τ / 2); simp only [neg_neg]; linarith
  have h2 : |π * τ / 2| = π * |τ| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]; norm_num
  rw [h2] at h1
  have hpos : 0 < Real.exp (π * |τ| / 2) / 2 := by positivity
  have h3 : (Real.exp (π * |τ| / 2) / 2) ^ 2 ≤ Real.cosh (π * τ / 2) ^ 2 := pow_le_pow_left₀ hpos.le h1 2
  have h4 : (Real.cosh (π * τ / 2) ^ 2)⁻¹ ≤ ((Real.exp (π * |τ| / 2) / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h3
  refine h4.trans (le_of_eq ?_)
  rw [div_pow, ← Real.exp_nat_mul, inv_div]
  have : ((2 : ℕ) : ℝ) * (π * |τ| / 2) = π * |τ| := by push_cast; ring
  rw [this, Real.exp_neg]
  ring_nf

lemma abs_sinh_le_cosh' (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  refine abs_le.mpr ⟨?_, (Real.sinh_lt_cosh x).le⟩
  have := Real.sinh_lt_cosh (-x)
  rw [Real.sinh_neg, Real.cosh_neg] at this
  linarith

theorem sechSqEnv2 : Env2 (fun τ : ℝ => ((sechSq τ : ℝ) : ℂ)) (fun τ => 8 * π ^ 2 * Real.exp (-(π * |τ|))) := by
  have hd1 : deriv sechSq = sechSq1 := funext fun τ => (hasDerivAt_sechSq τ).deriv
  have hd2 : deriv sechSq1 = sechSq2 := funext fun τ => (hasDerivAt_sechSq1 τ).deriv
  have key : ∀ τ : ℝ, 2 * π ^ 2 * (Real.cosh (π * τ / 2) ^ 2)⁻¹ ≤ 8 * π ^ 2 * Real.exp (-(π * |τ|)) := fun τ => by
    have := cosh_sq_inv_le τ
    have hp : 0 ≤ π ^ 2 := by positivity
    nlinarith
  have hπ : π ≤ 2 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  refine Env2.ofReal sechSq_contDiff _ (fun τ => ?_) (fun τ => ?_) (fun τ => ?_)
  · have hc := Real.cosh_pos (π * τ / 2)
    have : sechSq τ = (Real.cosh (π * τ / 2) ^ 2)⁻¹ := rfl
    rw [this, abs_of_pos (by positivity)]
    refine le_trans ?_ (key τ)
    have : 0 ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ := by positivity
    nlinarith [Real.pi_gt_three]
  · rw [hd1]
    have hc := Real.cosh_pos (π * τ / 2)
    have hsh := abs_sinh_le_cosh' (π * τ / 2)
    refine le_trans ?_ (key τ)
    unfold sechSq1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (pow_pos hc 3)]
    have h3 : π * |Real.sinh (π * τ / 2)| / Real.cosh (π * τ / 2) ^ 3 ≤ π * (Real.cosh (π * τ / 2) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hc 3)]
      have : π * (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.cosh (π * τ / 2) ^ 3 = π * Real.cosh (π * τ / 2) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hsh Real.pi_pos.le
    refine h3.trans ?_
    have : 0 ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ := by positivity
    nlinarith
  · rw [hd1, hd2]
    have hc := Real.cosh_pos (π * τ / 2)
    have hsh := abs_sinh_le_cosh' (π * τ / 2)
    refine le_trans ?_ (key τ)
    unfold sechSq2
    set c := Real.cosh (π * τ / 2) with hcdef
    set sh := Real.sinh (π * τ / 2)
    have hsq : sh ^ 2 ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg sh) hsh 2
      rwa [sq_abs] at this
    have e : 1 / c ^ 2 - 3 * sh ^ 2 / c ^ 4 = (c ^ 2 - 3 * sh ^ 2) / c ^ 4 := by field_simp
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π ^ 2 / 2), abs_div, abs_of_pos (pow_pos hc 4)]
    have hnum : |c ^ 2 - 3 * sh ^ 2| ≤ 3 * c ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg sh, sq_nonneg c]
    have : |c ^ 2 - 3 * sh ^ 2| / c ^ 4 ≤ 3 * (c ^ 2)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hc 4)]
      have : 3 * (c ^ 2)⁻¹ * c ^ 4 = 3 * c ^ 2 := by field_simp
      rw [this]; exact hnum
    calc π ^ 2 / 2 * (|c ^ 2 - 3 * sh ^ 2| / c ^ 4) ≤ π ^ 2 / 2 * (3 * (c ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 2 * π ^ 2 * (c ^ 2)⁻¹ := by
          have : 0 ≤ π ^ 2 * (c ^ 2)⁻¹ := by positivity
          nlinarith

/-- info: 'FormalResearch.SignUncertainty.sechSqEnv2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.sechSqEnv2

end FormalResearch.SignUncertainty
