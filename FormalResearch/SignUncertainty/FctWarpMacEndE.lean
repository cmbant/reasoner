/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndD
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete

/-!
# Macroscopic band `fct:warp-asymp` (3): the endpoint expansion to relative order `τ³`

`macEnd_pointwise`: for `0 < τ ≤ c^{-2/5}` (`c ≥ c₀`, `|L₁| ≤ 3c^{-1/2}`, `|α| ≤ τ₁²`, `τ₁ = c^{-1/4}`, `K₄τ₁² ≤ 1`),
with `u = L - θ₁^ε/c`, `ζ = (π²/36) c τ³`, `β = b₂ = g₁''(0)/2` and the model amplitude
`macEndAmp c τ = (π²/12) τ^{-1/2} (2e^{-τ} - e^{-2τ}) (1 - iζ - ζ²/2 + (β+1)τ²)`:

`‖a(τ) e^{icΦ(τ)} - macEndAmp c τ · e^{icuτ}‖ ≤ τ^{-1/2} C ((1+K₄)τ³ + cτ⁵ + c³τ⁹ + τ/c + c^{-1/4}τ²)`.

This is the pointwise endpoint input of the macroscopic cusp estimate for `u < 1` (paper: `R_end` of `fct:warp-asymp` (3),
`B_end = 1 + b₁c⁻¹τ + b₂τ² - i(π²/36)cτ³ - (π⁴/2592)c²τ⁶ + R_end`; the term `b₁c⁻¹τ` is kept in the remainder, which the
budget allows).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- The model amplitude of the macroscopic endpoint zone. -/
noncomputable def macEndAmp (c τ : ℝ) : ℂ :=
  farModelAmp τ * ((1 - Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ) -
      (((π ^ 2 / 36 * c * τ ^ 3) ^ 2 / 2 : ℝ) : ℂ)) + (((macB2 + 1) * τ ^ 2 : ℝ) : ℂ))

lemma tau_pow_le {c τ : ℝ} (hc : 0 < c) (hτ0 : 0 ≤ τ) (hτ : τ ≤ c ^ (-(2 / 5 : ℝ))) (n : ℕ) :
    τ ^ n ≤ c ^ (-(2 * (n : ℝ) / 5)) := by
  calc τ ^ n ≤ (c ^ (-(2 / 5 : ℝ))) ^ n := pow_le_pow_left₀ hτ0 hτ n
    _ = c ^ (-(2 * (n : ℝ) / 5)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; congr 1; ring



set_option maxHeartbeats 1600000 in
/-- **Size of the compensator exponent on the macroscopic endpoint zone.**  For `0 < τ ≤ c^{-2/5}` and `c ≥ c₀`, with
`S = K₄τ⁴ + P τ₁ τ² + τ/c + Q c τ⁵ + T τ³` (`τ₁ = c^{-1/4}`): `‖e^{w(τ)} - 1‖ ≤ 2S` and `S ≤ 1/2`.  Shared by the `-h` and
`ĥ` endpoint expansions (`macEnd_pointwise`, `hhatEnd_pointwise`). -/
lemma macW_small (kind : StripKernelChoice) : ∃ P Q T c₀ : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ T ∧ 10000 ≤ c₀ ∧
    ∀ {K4 ε c α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(2 / 5 : ℝ)) →
      ‖Complex.exp (macW kind K4 ε c α τ) - 1‖ ≤
          2 * (K4 * τ ^ 4 + P * c ^ (-(1 / 4 : ℝ)) * τ ^ 2 + τ / c + Q * c * τ ^ 5 + T * τ ^ 3) ∧
        K4 * τ ^ 4 + P * c ^ (-(1 / 4 : ℝ)) * τ ^ 2 + τ / c + Q * c * τ ^ 5 + T * τ ^ 3 ≤ 1 / 2 := by
  obtain ⟨M1, hM10, hM1⟩ := macEnd_v1 kind
  obtain ⟨Mθ, hMθ0, hMθ⟩ := macEnd_thetaD kind
  obtain ⟨B5, hB50, hB5⟩ := intM_cubic
  obtain ⟨Cθ, hCθ0, hCθ⟩ := farEnd_theta
  set CS : ℝ := 1 + (M1 + 1) + 1 + B5 + Cθ + Mθ with hCS
  have hCS0 : 0 < CS := by positivity
  obtain ⟨c1, hc1, hc1'⟩ := FctSym.exists_rpow_neg_le (p := 2 / 5) (η := 1 / 9) (by norm_num) (by norm_num)
  obtain ⟨c3, hc3, hc3'⟩ := FctSym.exists_rpow_neg_le (p := 1) (η := 1 / (2 * CS)) (by norm_num) (by positivity)
  refine ⟨M1 + 1, B5, Cθ + Mθ, max 10000 (max c1 c3), by positivity, hB50, by positivity, le_max_left _ _, ?_⟩
  intro K4 ε c α hK4 hε hc hτD hK4τ hα τ hτ0 hτc
  have hc' := hc
  simp only [max_le_iff] at hc'
  obtain ⟨hc10, hcc1, hcc3⟩ := hc'
  have hc0 : 0 < c := by linarith only [hc10]
  have hc1l : 1 ≤ c := by linarith only [hc10]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1l (by norm_num)
  have hT19 : c ^ (-(2 / 5 : ℝ)) ≤ 1 / 9 := hc1' c hcc1
  have hτ19 : τ ≤ 1 / 9 := hτc.trans hT19
  have hττ₁ : τ ≤ τ₁ := hτc.trans (Real.rpow_le_rpow_of_exponent_le hc1l (by norm_num))
  have tp := fun n => tau_pow_le hc0 hτ0.le hτc n
  have hτ1 : τ ≤ 1 := by linarith only [hτ19]
  have hτ3 : τ ^ 3 ≤ c ^ (-(6 / 5 : ℝ)) := by have := tp 3; rwa [show (2 * ((3:ℕ):ℝ) / 5) = 6 / 5 by norm_num] at this
  have hτ2 : τ ^ 2 ≤ c ^ (-(4 / 5 : ℝ)) := by have := tp 2; rwa [show (2 * ((2:ℕ):ℝ) / 5) = 4 / 5 by norm_num] at this
  have hτ4 : τ ^ 4 ≤ c ^ (-(8 / 5 : ℝ)) := by have := tp 4; rwa [show (2 * ((4:ℕ):ℝ) / 5) = 8 / 5 by norm_num] at this
  have hτ5 : τ ^ 5 ≤ c ^ (-(2 : ℝ)) := by have := tp 5; rwa [show (2 * ((5:ℕ):ℝ) / 5) = 2 by norm_num] at this
  have hτ8 : τ ^ 8 ≤ c ^ (-(16 / 5 : ℝ)) := by have := tp 8; rwa [show (2 * ((8:ℕ):ℝ) / 5) = 16 / 5 by norm_num] at this
  have hK40 : 0 ≤ K4 := by linarith only [hK4]
  have hmono : ∀ a b : ℝ, a ≤ b → c ^ a ≤ c ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hc1l h
  have hadd : ∀ a b : ℝ, c ^ a * c ^ b = c ^ (a + b) := fun a b => (Real.rpow_add hc0 a b).symm
  have hcinv : c ^ (-(1 : ℝ)) = c⁻¹ := Real.rpow_neg_one c
  have hci0 : 0 < c⁻¹ := inv_pos.mpr hc0
  have hv1 := hM1 hK4 hc0 hτD hK4τ hα τ hτ0.le hττ₁
  have hth := hMθ hK4 hc0 hτD hK4τ hα τ hτ0.le hττ₁
  have hθo := hCθ hε τ hτ0.le hτ1
  have hbin := farEnd_binet hc0 hτ0.le
  have hint := hB5 τ hτ0.le (by linarith only [hτ19])
  have hτ₁9 : τ₁ ^ 9 = c ^ (-(9 / 4 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁sq : τ₁ ^ 2 = (c ^ (1 / 2 : ℝ))⁻¹ := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le]; norm_num
  have h8 : τ ^ 8 ≤ τ₁ ^ 9 := by
    rw [hτ₁9]; exact hτ8.trans (hmono _ _ (by norm_num))
  have hθ11 : (τ₁ ^ 9)⁻¹ * τ ^ 11 ≤ τ ^ 3 := by
    have hp : 0 < τ₁ ^ 9 := by positivity
    rw [inv_mul_le_iff₀ hp]
    calc τ ^ 11 = τ ^ 3 * τ ^ 8 := by ring
      _ ≤ τ ^ 3 * τ₁ ^ 9 := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = τ₁ ^ 9 * τ ^ 3 := by ring
  have hthD : |fctThetaD (vTotal kind K4 c α τ₁) τ| ≤ Mθ * τ ^ 3 := by
    refine hth.trans ?_
    calc Mθ * (τ₁ ^ 9)⁻¹ * τ ^ 11 = Mθ * ((τ₁ ^ 9)⁻¹ * τ ^ 11) := by ring
      _ ≤ Mθ * τ ^ 3 := mul_le_mul_of_nonneg_left hθ11 hMθ0
  have hδ : |macDelta kind K4 ε c α τ| ≤ B5 * c * τ ^ 5 + (Cθ + Mθ) * τ ^ 3 := by
    have h1 : |c * ((∫ u in (0 : ℝ)..τ, uctM u) - π ^ 2 / 36 * τ ^ 3)| ≤ c * (B5 * τ ^ 5) := by
      rw [abs_mul, abs_of_pos hc0]; exact mul_le_mul_of_nonneg_left hint hc0.le
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 hθo
    have h4 := abs_le.1 hthD
    unfold macDelta
    rw [abs_le]
    constructor <;> nlinarith only [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  -- the size of `w`
  set S : ℝ := K4 * τ ^ 4 + (M1 + 1) * τ₁ * τ ^ 2 + τ / c + B5 * c * τ ^ 5 + (Cθ + Mθ) * τ ^ 3 with hSdef
  have hw : ‖macW kind K4 ε c α τ‖ ≤ S := by
    unfold macW
    have n1 : ‖-((K4 * τ ^ 4 : ℝ) : ℂ)‖ = K4 * τ ^ 4 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have n2 : ‖((v1 kind K4 c τ₁ τ : ℝ) : ℂ)‖ ≤ M1 * τ₁ * τ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hv1
    have n3 : ‖((α * τ ^ 2 : ℝ) : ℂ)‖ ≤ τ₁ * τ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
      have : |α| ≤ τ₁ := hα.trans (by nlinarith only [hτ₁0, hτ₁1])
      exact mul_le_mul_of_nonneg_right this (sq_nonneg τ)
    have n4 : ‖FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))‖ ≤ τ / c := by
      refine hbin.trans ?_
      rw [div_le_div_iff₀ (by positivity) hc0]
      nlinarith only [hτ0, hc0]
    have n5 : ‖Complex.I * ((macDelta kind K4 ε c α τ : ℝ) : ℂ)‖ ≤ B5 * c * τ ^ 5 + (Cθ + Mθ) * τ ^ 3 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hδ
    have e := norm_add_le (-((K4 * τ ^ 4 : ℝ) : ℂ) + ((v1 kind K4 c τ₁ τ : ℝ) : ℂ) + ((α * τ ^ 2 : ℝ) : ℂ) +
      FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) (Complex.I * ((macDelta kind K4 ε c α τ : ℝ) : ℂ))
    have e2 := norm_add_le (-((K4 * τ ^ 4 : ℝ) : ℂ) + ((v1 kind K4 c τ₁ τ : ℝ) : ℂ) + ((α * τ ^ 2 : ℝ) : ℂ))
      (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)))
    have e3 := norm_add_le (-((K4 * τ ^ 4 : ℝ) : ℂ) + ((v1 kind K4 c τ₁ τ : ℝ) : ℂ))
      ((α * τ ^ 2 : ℝ) : ℂ)
    have e4 := norm_add_le (-((K4 * τ ^ 4 : ℝ) : ℂ)) ((v1 kind K4 c τ₁ τ : ℝ) : ℂ)
    rw [hSdef]
    nlinarith only [e, e2, e3, e4, n1, n2, n3, n4, n5]
  -- `S ≤ CS c⁻¹ ≤ 1/2`
  have hK4c : K4 ≤ c ^ (1 / 2 : ℝ) := by
    rw [hτ₁sq] at hK4τ
    rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hc0 _)] at hK4τ
    linarith only [hK4τ]
  have t1 : K4 * τ ^ 4 ≤ c⁻¹ := by
    calc K4 * τ ^ 4 ≤ c ^ (1 / 2 : ℝ) * c ^ (-(8 / 5 : ℝ)) :=
          mul_le_mul hK4c hτ4 (by positivity) (Real.rpow_nonneg hc0.le _)
      _ = c ^ (1 / 2 + -(8 / 5) : ℝ) := hadd _ _
      _ ≤ c ^ (-(1 : ℝ)) := hmono _ _ (by norm_num)
      _ = c⁻¹ := hcinv
  have t2 : τ₁ * τ ^ 2 ≤ c⁻¹ := by
    calc τ₁ * τ ^ 2 ≤ c ^ (-(1 / 4 : ℝ)) * c ^ (-(4 / 5 : ℝ)) :=
          mul_le_mul le_rfl hτ2 (by positivity) (Real.rpow_nonneg hc0.le _)
      _ = c ^ (-(1 / 4) + -(4 / 5) : ℝ) := hadd _ _
      _ ≤ c ^ (-(1 : ℝ)) := hmono _ _ (by norm_num)
      _ = c⁻¹ := hcinv
  have t3 : τ / c ≤ c⁻¹ := by
    rw [div_eq_mul_inv]
    calc τ * c⁻¹ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right hτ1 hci0.le
      _ = c⁻¹ := one_mul _
  have t4 : c * τ ^ 5 ≤ c⁻¹ := by
    calc c * τ ^ 5 ≤ c * c ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hτ5 hc0.le
      _ = c ^ (1 + -(2) : ℝ) := by rw [← Real.rpow_one_add' hc0.le (by norm_num)]
      _ = c⁻¹ := by rw [show (1 + -(2) : ℝ) = -1 by norm_num, hcinv]
  have t5 : τ ^ 3 ≤ c⁻¹ := by
    calc τ ^ 3 ≤ c ^ (-(6 / 5 : ℝ)) := hτ3
      _ ≤ c ^ (-(1 : ℝ)) := hmono _ _ (by norm_num)
      _ = c⁻¹ := hcinv
  have hSle : S ≤ CS * c⁻¹ := by
    have a2 : (M1 + 1) * τ₁ * τ ^ 2 ≤ (M1 + 1) * c⁻¹ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have a4 : B5 * c * τ ^ 5 ≤ B5 * c⁻¹ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t4 hB50
    have a5 : (Cθ + Mθ) * τ ^ 3 ≤ (Cθ + Mθ) * c⁻¹ := mul_le_mul_of_nonneg_left t5 (by positivity)
    rw [hSdef, hCS]
    nlinarith only [t1, a2, t3, a4, a5]
  have hS1 : S ≤ 1 / 2 := by
    have h3 : c⁻¹ ≤ 1 / (2 * CS) := by rw [← hcinv]; exact hc3' c hcc3
    calc S ≤ CS * c⁻¹ := hSle
      _ ≤ CS * (1 / (2 * CS)) := mul_le_mul_of_nonneg_left h3 hCS0.le
      _ = 1 / 2 := by field_simp
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hrW : ‖Complex.exp (macW kind K4 ε c α τ) - 1‖ ≤ 2 * S :=
    (Complex.norm_exp_sub_one_le (hw.trans (by linarith only [hS1]))).trans (by linarith only [hw])
  exact ⟨hrW, hS1⟩


set_option maxHeartbeats 1600000 in
/-- **Pointwise endpoint expansion to relative order `τ³`.** -/
lemma macEnd_pointwise (kind : StripKernelChoice) : ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧ ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) →
    c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(2 / 5 : ℝ)) →
      ‖concreteEdgeAmpK kind K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          macEndAmp c τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (C * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c +
          c ^ (-(1 / 4 : ℝ)) * τ ^ 2)) := by
  obtain ⟨Mg, hMg0, hMg⟩ := g1_expansion
  obtain ⟨Kf, hKf0, hKf⟩ := macEnd_fac
  obtain ⟨P, Q, T, cW, hP, hQ0, hT0, hcW, hW⟩ := macW_small kind
  have hτ20 : (fct_comp_D_part1 kind).choose ≤ 1 / 20 :=
    (fct_comp_D_part1 kind).choose_spec.2.1
  set β : ℝ := macB2 with hβdef
  -- thresholds
  obtain ⟨c1, hc1, hc1'⟩ := FctSym.exists_rpow_neg_le (p := 2 / 5) (η := 1 / 9) (by norm_num) (by norm_num)
  obtain ⟨c2, hc2, hc2'⟩ := FctSym.exists_rpow_neg_le (p := 4 / 5) (η := 1 / (2 * (|β| + 1))) (by norm_num) (by positivity)
  obtain ⟨c4, hc4, hc4'⟩ := FctSym.exists_rpow_neg_le (p := 8 / 5) (η := 1 / (Mg + 1)) (by norm_num) (by positivity)
  obtain ⟨c5, hc5, hc5'⟩ := FctSym.exists_rpow_neg_le (p := 6 / 5) (η := 1 / (Kf + 1)) (by norm_num) (by positivity)
  set C : ℝ := (π ^ 2 / 12) * (64 * (Mg + Kf + 2 * (1 + T)) + (|β| + 1) + 3 * (3 + |β|) + 128 * Q +
    2 * (|β| + 1) + 64 + 128 + 128 * P) with hC
  refine ⟨C, max 10000 (max c1 (max c2 (max cW (max c4 c5)))), by positivity, le_max_left _ _, ?_⟩
  intro K4 ε c L1 α L hK4 hε hc hτD hK4τ hL1 hα τ hτ0 hτc
  have hc' := hc
  simp only [max_le_iff] at hc'
  obtain ⟨hc10, hcc1, hcc2, hcc3, hcc4, hcc5⟩ := hc'
  have hc0 : 0 < c := by linarith only [hc10]
  have hc1l : 1 ≤ c := by linarith only [hc10]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1l (by norm_num)
  have hT19 : c ^ (-(2 / 5 : ℝ)) ≤ 1 / 9 := hc1' c hcc1
  have hτ19 : τ ≤ 1 / 9 := hτc.trans hT19
  have hττ₁ : τ ≤ τ₁ := hτc.trans (Real.rpow_le_rpow_of_exponent_le hc1l (by norm_num))
  have tp := fun n => tau_pow_le hc0 hτ0.le hτc n
  have hτ1 : τ ≤ 1 := by linarith only [hτ19]
  have hτ3 : τ ^ 3 ≤ c ^ (-(6 / 5 : ℝ)) := by have := tp 3; rwa [show (2 * ((3:ℕ):ℝ) / 5) = 6 / 5 by norm_num] at this
  have hτ2 : τ ^ 2 ≤ c ^ (-(4 / 5 : ℝ)) := by have := tp 2; rwa [show (2 * ((2:ℕ):ℝ) / 5) = 4 / 5 by norm_num] at this
  have hτ4 : τ ^ 4 ≤ c ^ (-(8 / 5 : ℝ)) := by have := tp 4; rwa [show (2 * ((4:ℕ):ℝ) / 5) = 8 / 5 by norm_num] at this
  have hτ5 : τ ^ 5 ≤ c ^ (-(2 : ℝ)) := by have := tp 5; rwa [show (2 * ((5:ℕ):ℝ) / 5) = 2 by norm_num] at this
  have hτ8 : τ ^ 8 ≤ c ^ (-(16 / 5 : ℝ)) := by have := tp 8; rwa [show (2 * ((8:ℕ):ℝ) / 5) = 16 / 5 by norm_num] at this
  -- (F1) `c^{1/6} τ³ ≤ 1`
  have hF1 : c ^ (1 / 6 : ℝ) * τ ^ 3 ≤ 1 := by
    calc c ^ (1 / 6 : ℝ) * τ ^ 3 ≤ c ^ (1 / 6 : ℝ) * c ^ (-(6 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hτ3 (Real.rpow_nonneg hc0.le _)
      _ = c ^ (1 / 6 + -(6 / 5) : ℝ) := (Real.rpow_add hc0 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1l (by norm_num)
  -- (F2) `ζ ≤ 1`
  set ζ : ℝ := π ^ 2 / 36 * c * τ ^ 3 with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 1 := by
    have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    calc ζ = (π ^ 2 / 36) * (c * τ ^ 3) := by rw [hζ]; ring
      _ ≤ 1 * (c * τ ^ 3) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ ≤ 1 * (c * c ^ (-(6 / 5 : ℝ))) := by
          rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left hτ3 hc0.le
      _ ≤ 1 := by
          rw [one_mul, show c * c ^ (-(6 / 5 : ℝ)) = c ^ (1 + -(6 / 5) : ℝ) by
            rw [Real.rpow_add hc0, Real.rpow_one]]
          exact Real.rpow_le_one_of_one_le_of_nonpos hc1l (by norm_num)
  -- (F3) `|β| τ² ≤ 1/2`
  have hF3 : |β| * τ ^ 2 ≤ 1 / 2 := by
    have h1 := hc2' c hcc2
    have h2 : τ ^ 2 ≤ 1 / (2 * (|β| + 1)) := hτ2.trans h1
    calc |β| * τ ^ 2 ≤ |β| * (1 / (2 * (|β| + 1))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith only [abs_nonneg β]
  -- (F5), (F6)
  have hF5 : Mg * τ ^ 4 ≤ 1 := by
    have h2 : τ ^ 4 ≤ 1 / (Mg + 1) := hτ4.trans (hc4' c hcc4)
    calc Mg * τ ^ 4 ≤ Mg * (1 / (Mg + 1)) := mul_le_mul_of_nonneg_left h2 hMg0
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith only [hMg0]
  have hcτ6 : c ^ (1 / 6 : ℝ) * τ ^ 6 ≤ τ ^ 3 := by
    calc c ^ (1 / 6 : ℝ) * τ ^ 6 = τ ^ 3 * (c ^ (1 / 6 : ℝ) * τ ^ 3) := by ring
      _ ≤ τ ^ 3 * 1 := mul_le_mul_of_nonneg_left hF1 (by positivity)
      _ = τ ^ 3 := mul_one _
  have hF6 : Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6) ≤ 1 := by
    have h2 : τ ^ 3 ≤ 1 / (Kf + 1) := hτ3.trans (hc5' c hcc5)
    calc Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6) ≤ Kf * τ ^ 3 := mul_le_mul_of_nonneg_left hcτ6 hKf0
      _ ≤ Kf * (1 / (Kf + 1)) := mul_le_mul_of_nonneg_left h2 hKf0
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith only [hKf0]
  have hK40 : 0 ≤ K4 := by linarith only [hK4]
  have hτ4' : τ < 1 / 4 := by linarith only [hτ19]
  have hτ2τ₁ : τ ≤ 2 * τ₁ := by linarith only [hττ₁, hτ₁0]
  have hmono : ∀ a b : ℝ, a ≤ b → c ^ a ≤ c ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hc1l h
  have hadd : ∀ a b : ℝ, c ^ a * c ^ b = c ^ (a + b) := fun a b => (Real.rpow_add hc0 a b).symm
  have hcinv : c ^ (-(1 : ℝ)) = c⁻¹ := Real.rpow_neg_one c
  have hci0 : 0 < c⁻¹ := inv_pos.mpr hc0
  have hg1 := hMg τ (by rw [abs_of_nonneg hτ0.le]; linarith only [hτ19])
  have hQ := hKf (by linarith only [hc10]) hL1 hτ0 (by linarith only [hτ19])
  set S : ℝ := K4 * τ ^ 4 + P * τ₁ * τ ^ 2 + τ / c + Q * c * τ ^ 5 + T * τ ^ 3 with hSdef
  obtain ⟨hrW, hS1⟩ : ‖Complex.exp (macW kind K4 ε c α τ) - 1‖ ≤ 2 * S ∧ S ≤ 1 / 2 :=
    hW hK4 hε hcc3 hτD hK4τ hα τ hτ0 hτc
  -- the exact factorisation and comparison
  rw [macEnd_decomp kind (L1 := L1) (L := L) hK4 hc0 hτD hα hτ0 hτ4' hτ2τ₁]
  unfold macEndAmp
  rw [← hζ]
  have hfm : farModelAmp τ = ((π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((1 : ℂ) - ((τ ^ 2 : ℝ) : ℂ) + (((2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1 + τ ^ 2 : ℝ) : ℂ)) := by
    unfold farModelAmp; push_cast; ring
  rw [hfm]
  have hex : ‖Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  set Z : ℂ := 1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ) with hZdef
  have hrg : ‖((g1Fun τ - 1 - β * τ ^ 2 : ℝ) : ℂ)‖ ≤ Mg * τ ^ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1
  have hrQ : ‖-((L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))‖ ≤
      Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6) := by rw [norm_neg]; exact hQ
  have hs2 : ‖Complex.exp (-(Complex.I * (ζ : ℂ))) - Z‖ ≤ ζ ^ 3 := by
    refine (exp_neg_I_expand hζ0 hζ1).trans ?_
    have : 0 ≤ ζ ^ 3 := by positivity
    nlinarith only [this]
  have hρ : ‖(((2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1 + τ ^ 2 : ℝ) : ℂ)‖ ≤ 3 * τ ^ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact farModel_two_exp_expand hτ0.le (by linarith only [hτ19])
  have hmac := mac_alg (τ := τ) (ζ := ζ) (β := β) (eg := Mg * τ ^ 4) (eQ := Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6))
    (ew := 2 * S) hτ0.le (by linarith only [hτ19]) hζ0 hζ1 hF3 hrg hrQ hs2 hrW hF5 hF6
    (by linarith only [hS1]) hρ
  -- the algebraic regrouping
  have hG : ((π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((g1Fun τ : ℝ) : ℂ) * ((1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) *
          Complex.exp (-(Complex.I * (ζ : ℂ))) * Complex.exp (macW kind K4 ε c α τ)) *
        Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) -
      ((π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((1 : ℂ) - ((τ ^ 2 : ℝ) : ℂ) + (((2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1 + τ ^ 2 : ℝ) : ℂ)) *
        (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) =
      ((π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((1 + ((β * τ ^ 2 : ℝ) : ℂ) + ((g1Fun τ - 1 - β * τ ^ 2 : ℝ) : ℂ)) *
            (1 + -((L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ))) *
            (Z + (Complex.exp (-(Complex.I * (ζ : ℂ))) - Z)) * (1 + (Complex.exp (macW kind K4 ε c α τ) - 1))) -
          ((1 - ((τ ^ 2 : ℝ) : ℂ) + (((2 * Real.exp (-τ) - Real.exp (-(2 * τ))) - 1 + τ ^ 2 : ℝ) : ℂ)) *
            (Z + (((β + 1) * τ ^ 2 : ℝ) : ℂ)))) *
        Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hG, norm_mul, norm_mul, hex, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- collect the coefficients
  obtain ⟨A3, hA3⟩ : ∃ A3 : ℝ, A3 = 64 * (Mg + Kf + 2 * (1 + T)) + (|β| + 1) + 3 * (3 + |β|) := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ A5 : ℝ, A5 = 128 * Q + 2 * (|β| + 1) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = 128 * P := ⟨_, rfl⟩
  have hβ0 := abs_nonneg β
  have hA3' : 128 ≤ A3 := by rw [hA3]; nlinarith only [hMg0, hKf0, hT0, hβ0]
  have hA30 : 0 ≤ A3 := by linarith only [hA3']
  have hA50 : 0 ≤ A5 := by rw [hA5]; nlinarith only [hQ0, hβ0]
  have hA20 : 0 ≤ A2 := by rw [hA2]; nlinarith only [hP]
  have hCin : (π ^ 2 / 12) * (A3 + A5 + 64 + 128 + A2) = C := by
    rw [hC, hA3, hA5, hA2]; ring
  set Y3 : ℝ := (1 + K4) * τ ^ 3 with hY3
  set Y5 : ℝ := c * τ ^ 5 with hY5
  set Y9 : ℝ := c ^ 3 * τ ^ 9 with hY9
  set Yc : ℝ := τ / c with hYc
  set Y2 : ℝ := τ₁ * τ ^ 2 with hY2
  have hY30 : 0 ≤ Y3 := by rw [hY3]; positivity
  have hY50 : 0 ≤ Y5 := by rw [hY5]; positivity
  have hY90 : 0 ≤ Y9 := by rw [hY9]; positivity
  have hYc0 : 0 ≤ Yc := by rw [hYc]; positivity
  have hY20 : 0 ≤ Y2 := by rw [hY2]; positivity
  -- elementary comparisons
  have a1 : Mg * τ ^ 4 ≤ Mg * τ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)) hMg0
  have a2 : Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6) ≤ Kf * τ ^ 3 := mul_le_mul_of_nonneg_left hcτ6 hKf0
  have a4 : K4 * τ ^ 4 ≤ K4 * τ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)) hK40
  have a5 : (|β| + 1) * τ ^ 4 ≤ (|β| + 1) * τ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)) (by positivity)
  have hζ3 : ζ ^ 3 ≤ c ^ 3 * τ ^ 9 := by
    have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    have hπ0 : 0 ≤ π ^ 2 / 36 := by positivity
    calc ζ ^ 3 = (π ^ 2 / 36) ^ 3 * (c ^ 3 * τ ^ 9) := by rw [hζ]; ring
      _ ≤ 1 * (c ^ 3 * τ ^ 9) := mul_le_mul_of_nonneg_right (pow_le_one₀ hπ0 hπ) (by positivity)
      _ = c ^ 3 * τ ^ 9 := one_mul _
  have hζτ : ζ * τ ^ 2 ≤ c * τ ^ 5 := by
    have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    calc ζ * τ ^ 2 = (π ^ 2 / 36) * (c * τ ^ 5) := by rw [hζ]; ring
      _ ≤ 1 * (c * τ ^ 5) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ = c * τ ^ 5 := one_mul _
  have a6 : (|β| + 1) * (ζ * τ ^ 2) ≤ (|β| + 1) * (c * τ ^ 5) := mul_le_mul_of_nonneg_left hζτ (by positivity)
  have hp := mul_nonneg (sub_nonneg.2 hA3') (mul_nonneg hK40 (pow_nonneg hτ0.le 3))
  have hA3τ : A3 * τ ^ 3 = (64 * (Mg + Kf + 2 * (1 + T)) + (|β| + 1) + 3 * (3 + |β|)) * τ ^ 3 := by rw [hA3]
  -- the bound `X ≤ A3 Y3 + A5 Y5 + 64 Y9 + 128 Yc + A2 Y2`
  have hX : 64 * (Mg * τ ^ 4 + Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6) + ζ ^ 3 + 2 * S) + (|β| + 1) * (2 * ζ * τ ^ 2 + τ ^ 4) +
      3 * τ ^ 3 * (3 + |β|) ≤ A3 * Y3 + A5 * Y5 + 64 * Y9 + 128 * Yc + A2 * Y2 := by
    rw [hSdef, hY3, hY5, hY9, hYc, hY2, hA5, hA2]
    linarith only [a1, a2, a4, a5, a6, hζ3, hp, hA3τ, pow_nonneg hτ0.le 3]
  have hAle : A3 * Y3 + A5 * Y5 + 64 * Y9 + 128 * Yc + A2 * Y2 ≤
      (A3 + A5 + 64 + 128 + A2) * (Y3 + Y5 + Y9 + Yc + Y2) := by
    have e1 : A3 * Y3 ≤ (A3 + A5 + 64 + 128 + A2) * Y3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hA50, hA20]) hY30
    have e2 : A5 * Y5 ≤ (A3 + A5 + 64 + 128 + A2) * Y5 :=
      mul_le_mul_of_nonneg_right (by linarith only [hA30, hA20]) hY50
    have e3 : 64 * Y9 ≤ (A3 + A5 + 64 + 128 + A2) * Y9 :=
      mul_le_mul_of_nonneg_right (by linarith only [hA30, hA50, hA20]) hY90
    have e4 : 128 * Yc ≤ (A3 + A5 + 64 + 128 + A2) * Yc :=
      mul_le_mul_of_nonneg_right (by linarith only [hA30, hA50, hA20]) hYc0
    have e5 : A2 * Y2 ≤ (A3 + A5 + 64 + 128 + A2) * Y2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hA30, hA50]) hY20
    nlinarith only [e1, e2, e3, e4, e5]
  have hpre : 0 ≤ π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ)) := by positivity
  calc _ ≤ (π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ))) *
        (64 * (Mg * τ ^ 4 + Kf * (c ^ (1 / 6 : ℝ) * τ ^ 6) + ζ ^ 3 + 2 * S) + (|β| + 1) * (2 * ζ * τ ^ 2 + τ ^ 4) +
          3 * τ ^ 3 * (3 + |β|)) := mul_le_mul_of_nonneg_left hmac hpre
    _ ≤ (π ^ 2 / 12 * τ ^ (-(1 / 2 : ℝ))) * ((A3 + A5 + 64 + 128 + A2) * (Y3 + Y5 + Y9 + Yc + Y2)) :=
        mul_le_mul_of_nonneg_left (hX.trans hAle) hpre
    _ = τ ^ (-(1 / 2 : ℝ)) * (C * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + τ₁ * τ ^ 2)) := by
        rw [← hCin, hY3, hY5, hY9, hYc, hY2]; ring

/-- info: 'FormalResearch.SignUncertainty.macEnd_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_pointwise

end FormalResearch.SignUncertainty
