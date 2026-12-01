/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatSaddle

/-!
# The modulus of the `ĥ` macroscopic amplitude (`fct:hhat-mac`; component (D) of `main_ce`)

`hhatMacAmp_norm`: the exact modulus `‖hhatMacAmp s‖ = e^{Re B(is) + v(s)} ‖Φ̂(1 - is)‖ cosh⁻²(πs/2) P(s) ‖(c⁻¹ + is)^{-1/2}‖` and the profile identity
`P(s) s^{-1/2} = π / √(6 m'(s))` (`hhatSqrtProfile_mul_rpow`); `hhatPhi_norm_le`: `‖Φ̂(1 - is)‖ ≤ 1 + M c⁻¹ s²`.

Class: proved.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ContDiff
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Modulus of `hhatMacAmp`** (exact). -/
lemma hhatMacAmp_norm (K4 c L1 α s : ℝ) :
    ‖hhatMacAmp K4 c L1 α s‖ =
      Real.exp ((binetDiff c (Complex.I * (s : ℂ))).re + vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) s) *
        ‖fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (s : ℂ) * Complex.I)‖ *
        (Real.cosh (π * s / 2) ^ 2)⁻¹ * hhatSqrtProfile s * ‖regSqrt (1 / c) s‖ := by
  unfold hhatMacAmp
  have hc : 0 < Real.cosh (π * s / 2) ^ 2 := by positivity
  have hP : 0 ≤ hhatSqrtProfile s := by
    unfold hhatSqrtProfile
    split_ifs
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), abs_of_nonneg hP, norm_mul, Complex.norm_exp]
  simp

/-- `P(s) s^{-1/2} = π/√(6 m'(s))` for `0 < s < 1/4`... in the form `P(s)² = π² s/(6 m'(s))`. -/
lemma hhatSqrtProfile_sq {s : ℝ} (hs : 0 < s) :
    hhatSqrtProfile s ^ 2 = π ^ 2 * s / (6 * uctMderiv s) := by
  unfold hhatSqrtProfile
  rw [if_neg hs.ne', abs_of_pos hs, Real.sq_sqrt]
  · field_simp
  · exact div_nonneg hs.le (mul_nonneg (by positivity) (uctMderiv_pos hs).le)

/-- **`‖Φ̂(1 - is)‖ ≤ 1 + M c⁻¹ s²`** on the saddle window. -/
theorem hhatPhi_norm_le {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ 16 ≤ c₀ ∧ ∀ {c L1 α s : ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α → 0 < s → s ≤ 1 / 4 →
      ‖fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (s : ℂ) * Complex.I)‖ ≤ 1 + M * c⁻¹ * s ^ 2 := by
  have hD := fctDescent_uncondK StripKernelChoice.ce hK4 h
  obtain ⟨M, cΦ, hM, hΦ⟩ := fctPhiHat_band_taylorK StripKernelChoice.ce hK4 hD
  refine ⟨M, max 16 cΦ, hM, le_max_left _ _, ?_⟩
  intro c L1 α s hc hadm hs hs4
  obtain ⟨-, rfl, rfl⟩ := hadm
  have hcΦ : cΦ ≤ c := (le_max_right _ _).trans hc
  obtain ⟨-, -, -, hq⟩ := hΦ (-1) c rfl hcΦ
  have hw : ‖-((s : ℂ) * Complex.I)‖ ≤ 1 / 4 := by
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hs]; exact hs4
  have := hq _ hw
  rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hs] at this
  have e : (1 : ℂ) - (s : ℂ) * Complex.I = 1 + -((s : ℂ) * Complex.I) := by ring
  show ‖fctPhiHatK StripKernelChoice.ce h (-1) c (1 - (s : ℂ) * Complex.I)‖ ≤ _
  rw [e]
  have h3 := norm_le_norm_add_norm_sub' (fctPhiHatK StripKernelChoice.ce h (-1) c (1 + -((s : ℂ) * Complex.I))) 1
  simp only [norm_one] at h3
  linarith only [h3, this]

/-- info: 'FormalResearch.SignUncertainty.hhatPhi_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatPhi_norm_le

end FormalResearch.SignUncertainty
