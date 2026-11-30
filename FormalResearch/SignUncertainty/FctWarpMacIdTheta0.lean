/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacThetaRest

/-!
# Macroscopic band `fct:warp-asymp` (3): smoothness and sharp derivative bounds of `v₀`-phase and of `v`

* `theta0_smooth`: `ϑ_{D₀} = fctThetaD v₀` and `v = vTotal` are `C^∞`; `|v'(t)| ≤ K_v τ₁` for all `t`.
* `thetaD0_sharp`: `|ϑ_{D₀}^{(k)}(t)| ≤ M_k (1+K₄) τ₁² t^{-k}` (from `thetaD_sharp` and `thetaD_rest_sharp`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

lemma theta0_smooth : ∃ Kv : ℝ, 0 ≤ Kv ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ContDiff ℝ ∞ (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) ∧
    ContDiff ℝ ∞ (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) ∧
    ∀ t : ℝ, |deriv (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) t| ≤ Kv * c ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hτpos, hτ20, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, C_tail, C_int, hCv, hCth, hCL, hCt, hmain⟩ :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec
  refine ⟨Cv0b 1 + Cv0m 1 + Cva 1 + Cv1b 1 + Cv1m 1, ?_, ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := hCv 1
    linarith only [a, b, c, d, e]
  intro K4 c α hK4 hc hτD hK4τ hα
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτD, hτ20]
  have hcτ : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have hK4nn : 0 ≤ K4 := by linarith only [hK4]
  have hmain' := hmain hK4 hc hτ₁ hτD hcτ hα
  obtain ⟨⟨hcd_b0, hcd_m0, hcd_a, hcd_b1, hcd_m1, -⟩, -, -,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcs_b0, hcs_m0, hcs_a, hcs_b1, hcs_m1, hcs_v0, hcs_v1, _⟩,
    -, -, hv_der, -, -, -, -, -, -⟩ := hmain'
  have hcd_v0 : ContDiff ℝ (⊤ : ℕ∞) (v0 StripKernelChoice.star K4 τ₁) := hcd_b0.add (contDiff_const.mul hcd_m0)
  have hcd_v1 : ContDiff ℝ (⊤ : ℕ∞) (v1 StripKernelChoice.star K4 c τ₁) := hcd_b1.add (contDiff_const.mul hcd_m1)
  have hcd_v : ContDiff ℝ (⊤ : ℕ∞) (vTotal StripKernelChoice.star K4 c α τ₁) := (hcd_v0.add hcd_v1).add hcd_a
  refine ⟨contDiff_fctThetaD hcd_v0 hcs_v0, hcd_v, fun t => ?_⟩
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasDerivAt f (deriv f t) t := fun hf =>
    (hf.differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun s => (v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) +
        (v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s) + vAlpha α τ₁ s)
      ((deriv (v0Base StripKernelChoice.star τ₁) t + K4 * deriv (v0Marg τ₁) t) +
        (deriv (v1Base StripKernelChoice.star c τ₁) t + K4 * deriv (v1Marg c τ₁) t) + deriv (vAlpha α τ₁) t) t :=
    (((hd hcd_b0).add ((hd hcd_m0).const_mul K4)).add
      ((hd hcd_b1).add ((hd hcd_m1).const_mul K4))).add (hd hcd_a)
  change |deriv (fun s => (v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) +
        (v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s) + vAlpha α τ₁ s) t| ≤ _
  rw [h1.deriv]
  obtain ⟨b0, m0, ba, b1, m1⟩ := hv_der 1 t
  rw [iteratedDeriv_one] at b0 m0 ba b1 m1
  simp only [Nat.cast_one] at b0 m0 ba b1 m1
  rw [show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one] at b0
  rw [show ((4 : ℤ) - 1) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast] at m0
  rw [show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one] at ba
  rw [show ((-1 : ℤ) - 1) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, hcinv] at b1
  rw [show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero, hcinv] at m1
  obtain ⟨n0, n1, n2, n3, n4⟩ := hCv 1
  have hαle : |α| ≤ τ₁ := hα.trans (by nlinarith only [hτ₁, hτ₁1])
  have e0 : |deriv (v0Base StripKernelChoice.star τ₁) t| ≤ Cv0b 1 * τ₁ := b0
  have e1 : K4 * |deriv (v0Marg τ₁) t| ≤ Cv0m 1 * τ₁ := by
    refine (mul_le_mul_of_nonneg_left m0 hK4nn).trans ?_
    calc K4 * (Cv0m 1 * τ₁ ^ 3) = Cv0m 1 * (K4 * τ₁ ^ 2) * τ₁ := by ring
      _ ≤ Cv0m 1 * 1 * τ₁ := by gcongr
      _ = _ := by ring
  have e2 : |deriv (vAlpha α τ₁) t| ≤ Cva 1 * τ₁ := by
    refine ba.trans ?_
    calc Cva 1 * |α| * τ₁ ≤ Cva 1 * 1 * τ₁ := by
          have : |α| ≤ 1 := hαle.trans hτ₁1
          gcongr
      _ = _ := by ring
  have e3 : |deriv (v1Base StripKernelChoice.star c τ₁) t| ≤ Cv1b 1 * τ₁ := by
    refine b1.trans ?_
    calc Cv1b 1 * τ₁ ^ 4 * (τ₁ ^ 2)⁻¹ = Cv1b 1 * τ₁ ^ 2 := by field_simp
      _ ≤ Cv1b 1 * τ₁ := by
          have : τ₁ ^ 2 ≤ τ₁ := by nlinarith only [hτ₁, hτ₁1]
          gcongr
  have e4 : K4 * |deriv (v1Marg c τ₁) t| ≤ Cv1m 1 * τ₁ := by
    refine (mul_le_mul_of_nonneg_left m1 hK4nn).trans ?_
    calc K4 * (Cv1m 1 * τ₁ ^ 4 * 1) = Cv1m 1 * (K4 * τ₁ ^ 2) * τ₁ ^ 2 := by ring
      _ ≤ Cv1m 1 * 1 * τ₁ := by
          have : τ₁ ^ 2 ≤ τ₁ := by nlinarith only [hτ₁, hτ₁1]
          have h5 : K4 * τ₁ ^ 2 ≤ 1 := hK4τ
          have h6 : 0 ≤ Cv1m 1 := n4
          calc Cv1m 1 * (K4 * τ₁ ^ 2) * τ₁ ^ 2 ≤ Cv1m 1 * 1 * τ₁ ^ 2 := by gcongr
            _ ≤ Cv1m 1 * 1 * τ₁ := by gcongr
      _ = _ := by ring
  have a1 := abs_add_le (deriv (v0Base StripKernelChoice.star τ₁) t + K4 * deriv (v0Marg τ₁) t +
      (deriv (v1Base StripKernelChoice.star c τ₁) t + K4 * deriv (v1Marg c τ₁) t)) (deriv (vAlpha α τ₁) t)
  have a2 := abs_add_le (deriv (v0Base StripKernelChoice.star τ₁) t + K4 * deriv (v0Marg τ₁) t)
      (deriv (v1Base StripKernelChoice.star c τ₁) t + K4 * deriv (v1Marg c τ₁) t)
  have a3 := abs_add_le (deriv (v0Base StripKernelChoice.star τ₁) t) (K4 * deriv (v0Marg τ₁) t)
  have a4 := abs_add_le (deriv (v1Base StripKernelChoice.star c τ₁) t) (K4 * deriv (v1Marg c τ₁) t)
  rw [abs_mul, abs_of_nonneg hK4nn] at a3 a4
  nlinarith only [a1, a2, a3, a4, e0, e1, e2, e3, e4]

lemma thetaD0_sharp : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ k : ℕ, ∀ t : ℝ, 0 < t →
      |iteratedDeriv k (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) t| ≤
        M k * (1 + K4) * (c ^ (-(1 / 4 : ℝ))) ^ 2 * (t ^ k)⁻¹ := by
  obtain ⟨M1, hM1, h1⟩ := thetaD_sharp
  obtain ⟨M2, hM2, h2⟩ := thetaD_rest_sharp
  refine ⟨fun k => M1 k + M2 k, fun k => add_nonneg (hM1 k) (hM2 k), fun {K4 c α} hK4 hc hτD hK4τ hα k t ht => ?_⟩
  have a := h1 hK4 hc hτD hK4τ hα k t ht
  have b := h2 hK4 hc hτD hK4τ hα k t ht
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁1 : τ₁ ≤ 1 := by
    have := (fct_comp_D_part1 StripKernelChoice.star).choose_spec.2.1
    linarith only [hτD, this, show (1 / 20 : ℝ) ≤ 1 by norm_num]
  have h3 : τ₁ ^ 3 ≤ τ₁ ^ 2 := pow_le_pow_of_le_one hτ₁.le hτ₁1 (by norm_num)
  have hK : 0 ≤ (1 + K4) * (t ^ k)⁻¹ := by
    have : 0 ≤ K4 := by linarith only [hK4]
    positivity
  have e : iteratedDeriv k (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) t =
      iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) t -
        (iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) t -
          iteratedDeriv k (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) t) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : M2 k * (1 + K4) * τ₁ ^ 3 * (t ^ k)⁻¹ ≤ M2 k * (1 + K4) * τ₁ ^ 2 * (t ^ k)⁻¹ := by
    have := hM2 k
    have hh : 0 ≤ M2 k * (1 + K4) * (t ^ k)⁻¹ := by
      have : 0 ≤ K4 := by linarith only [hK4]
      positivity
    nlinarith only [mul_le_mul_of_nonneg_left h3 hh]
  nlinarith only [a, b, this]

end FormalResearch.SignUncertainty
