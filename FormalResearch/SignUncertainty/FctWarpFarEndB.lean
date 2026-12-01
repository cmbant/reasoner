/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarEndA
public import FormalResearch.SignUncertainty.FctWarpOuterPhase

/-!
# Far band `fct:warp-asymp` (4): `v = O(τ²)` and `ϑ_D = O(τ²)` at the cusp

For the strip compensator `v = vTotal` (`|α| ≤ τ₁²`, `τ₁ = c^{-1/4}`), `0 ≤ t ≤ τ₁`:

`|v(t)| ≤ M t²`  and  `|ϑ_D(t)| ≤ M t²`,  with `M` absolute.

`v` is smooth and even with `v(0) = 0` and `|v''| ≤ M` (the `r = 2` derivative bounds of `fct:v-derivs`);
`ϑ_D` is the sum of the component phases, each bounded by `τ₁^{2-j} min(1, (t/τ₁)^{11})` at `r = 0` (`fct:th-inner`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- `|v(t)| ≤ M t²` and `|ϑ_D(t)| ≤ M t²` on `0 ≤ t ≤ τ₁`. -/
lemma farEnd_vTheta : ∃ M : ℝ, 0 ≤ M ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ c ^ (-(1 / 4 : ℝ)) →
      |vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) t| ≤ M * t ^ 2 ∧
      |fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) t| ≤ M * t ^ 2 := by
  obtain ⟨hτpos, hτ20, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, C_tail, C_int, hCv, hCth, hCL, hCt, hmain⟩ :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec
  have hcv2 := hCv 2
  have hcth0 := hCth 0
  refine ⟨(Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2) +
    (Cth0b 0 + Cth0m 0 + Cth1b 0 + Cth1m 0 + Ctha 0),
    by linarith only [hcv2.1, hcv2.2.1, hcv2.2.2.1, hcv2.2.2.2.1, hcv2.2.2.2.2,
      hcth0.1, hcth0.2.1, hcth0.2.2.1, hcth0.2.2.2.1, hcth0.2.2.2.2], ?_⟩
  intro K4 c α hK4 hc hτD hK4τ hα t ht0 htτ
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτD, hτ20]
  have hcτ : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    exact (eq_inv_of_mul_eq_one_left hcτ).symm
  have hK4nn : 0 ≤ K4 := by linarith only [hK4]
  have hmain' := hmain hK4 hc hτ₁ hτD hcτ hα
  obtain ⟨⟨hcd_b0, hcd_m0, hcd_a, hcd_b1, hcd_m1, hcd_v⟩, ⟨-, -, -, -, -, hev_v⟩, ⟨-, -, -, -, -, hv0⟩,
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcs_b0, hcs_m0, hcs_a, hcs_b1, hcs_m1, hcs_v0, hcs_v1, hcs_v⟩,
    -, -, hderiv, -, hth_in, -, -, -, -⟩ := hmain'
  have hτ₁sq : τ₁ ^ 2 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
  have hK4le : K4 * τ₁ ^ 2 ≤ 1 := hK4τ
  -- ### the bound for `v`
  have hv_eq : vTotal StripKernelChoice.star K4 c α τ₁ = fun s =>
      ((v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) +
        (v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s)) + vAlpha α τ₁ s := rfl
  have hle_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hv2 : ∀ x : ℝ, |iteratedDeriv 2 (vTotal StripKernelChoice.star K4 c α τ₁) x| ≤
      Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2 := by
    intro x
    obtain ⟨hb0, hm0, ha, hb1, hm1⟩ := hderiv 2 x
    have e1 : τ₁ ^ ((2 : ℤ) - (2 : ℕ)) = 1 := by norm_num
    have e2 : τ₁ ^ ((4 : ℤ) - (2 : ℕ)) = τ₁ ^ 2 := by norm_num
    have e3 : τ₁ ^ ((-1 : ℤ) - (2 : ℕ)) = (τ₁ ^ 3)⁻¹ := by
      rw [show ((-1 : ℤ) - (2 : ℕ)) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have e4 : τ₁ ^ ((1 : ℤ) - (2 : ℕ)) = τ₁⁻¹ := by
      rw [show ((1 : ℤ) - (2 : ℕ)) = -1 by norm_num, zpow_neg_one]
    rw [e1] at hb0 ha
    rw [mul_one] at ha
    rw [e2] at hm0
    rw [e3, hcinv] at hb1
    rw [e4, hcinv] at hm1
    have cb0 : ContDiffAt ℝ 2 (v0Base StripKernelChoice.star τ₁) x := hcd_b0.contDiffAt.of_le hle_top
    have cm0 : ContDiffAt ℝ 2 (fun s => K4 * v0Marg τ₁ s) x :=
      (contDiff_const.mul hcd_m0).contDiffAt.of_le hle_top
    have cb1 : ContDiffAt ℝ 2 (v1Base StripKernelChoice.star c τ₁) x := hcd_b1.contDiffAt.of_le hle_top
    have cm1 : ContDiffAt ℝ 2 (fun s => K4 * v1Marg c τ₁ s) x :=
      (contDiff_const.mul hcd_m1).contDiffAt.of_le hle_top
    have ca : ContDiffAt ℝ 2 (vAlpha α τ₁) x := hcd_a.contDiffAt.of_le hle_top
    have c0 : ContDiffAt ℝ 2 (fun s => v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) x := cb0.add cm0
    have c1 : ContDiffAt ℝ 2 (fun s => v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s) x := cb1.add cm1
    have c01 : ContDiffAt ℝ 2 (fun s => (v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) +
        (v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s)) x := c0.add c1
    rw [hv_eq]
    change |iteratedDeriv 2 ((fun s => (v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) +
        (v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s)) + vAlpha α τ₁) x| ≤ _
    rw [iteratedDeriv_add c01 ca]
    change |iteratedDeriv 2 ((fun s => v0Base StripKernelChoice.star τ₁ s + K4 * v0Marg τ₁ s) +
        (fun s => v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s)) x +
        iteratedDeriv 2 (vAlpha α τ₁) x| ≤ _
    rw [iteratedDeriv_add c0 c1]
    change |(iteratedDeriv 2 (v0Base StripKernelChoice.star τ₁ + fun s => K4 * v0Marg τ₁ s) x +
      iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁ + fun s => K4 * v1Marg c τ₁ s) x) +
        iteratedDeriv 2 (vAlpha α τ₁) x| ≤ _
    rw [iteratedDeriv_add cb0 cm0, iteratedDeriv_add cb1 cm1, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    have t1 : |iteratedDeriv 2 (v0Base StripKernelChoice.star τ₁) x| ≤ Cv0b 2 := by simpa using hb0
    have t2 : K4 * |iteratedDeriv 2 (v0Marg τ₁) x| ≤ Cv0m 2 := by
      calc K4 * |iteratedDeriv 2 (v0Marg τ₁) x| ≤ K4 * (Cv0m 2 * τ₁ ^ 2) :=
            mul_le_mul_of_nonneg_left hm0 hK4nn
        _ = Cv0m 2 * (K4 * τ₁ ^ 2) := by ring
        _ ≤ Cv0m 2 * 1 := mul_le_mul_of_nonneg_left hK4le hcv2.2.1
        _ = Cv0m 2 := mul_one _
    have t3 : |iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁) x| ≤ Cv1b 2 := by
      refine hb1.trans ?_
      have : Cv1b 2 * τ₁ ^ 4 * (τ₁ ^ 3)⁻¹ = Cv1b 2 * τ₁ := by field_simp
      rw [this]
      calc Cv1b 2 * τ₁ ≤ Cv1b 2 * 1 := mul_le_mul_of_nonneg_left hτ₁1 hcv2.2.2.2.1
        _ = Cv1b 2 := mul_one _
    have t4 : K4 * |iteratedDeriv 2 (v1Marg c τ₁) x| ≤ Cv1m 2 := by
      calc K4 * |iteratedDeriv 2 (v1Marg c τ₁) x| ≤ K4 * (Cv1m 2 * τ₁ ^ 4 * τ₁⁻¹) :=
            mul_le_mul_of_nonneg_left hm1 hK4nn
        _ = Cv1m 2 * (K4 * τ₁ ^ 2) * τ₁ := by field_simp
        _ ≤ Cv1m 2 * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hK4le hcv2.2.2.2.2) hτ₁1 hτ₁.le
            exact mul_nonneg hcv2.2.2.2.2 zero_le_one
        _ = Cv1m 2 := by ring
    have t5 : |iteratedDeriv 2 (vAlpha α τ₁) x| ≤ Cva 2 := by
      refine ha.trans ?_
      calc Cva 2 * |α| ≤ Cva 2 * 1 := mul_le_mul_of_nonneg_left (hα.trans hτ₁sq) hcv2.2.2.1
        _ = Cva 2 := mul_one _
    have a1 := abs_add_le (iteratedDeriv 2 (v0Base StripKernelChoice.star τ₁) x + K4 * iteratedDeriv 2 (v0Marg τ₁) x +
      (iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁) x + K4 * iteratedDeriv 2 (v1Marg c τ₁) x))
      (iteratedDeriv 2 (vAlpha α τ₁) x)
    have a2 := abs_add_le (iteratedDeriv 2 (v0Base StripKernelChoice.star τ₁) x + K4 * iteratedDeriv 2 (v0Marg τ₁) x)
      (iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁) x + K4 * iteratedDeriv 2 (v1Marg c τ₁) x)
    have a3 := abs_add_le (iteratedDeriv 2 (v0Base StripKernelChoice.star τ₁) x) (K4 * iteratedDeriv 2 (v0Marg τ₁) x)
    have a4 := abs_add_le (iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁) x) (K4 * iteratedDeriv 2 (v1Marg c τ₁) x)
    rw [abs_mul, abs_of_nonneg hK4nn] at a3 a4
    linarith only [a1, a2, a3, a4, t1, t2, t3, t4, t5]
  have hMv0 : 0 ≤ Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2 := by
    linarith only [hcv2.1, hcv2.2.1, hcv2.2.2.1, hcv2.2.2.2.1, hcv2.2.2.2.2]
  have hMth0 : 0 ≤ Cth0b 0 + Cth0m 0 + Cth1b 0 + Cth1m 0 + Ctha 0 := by
    linarith only [hcth0.1, hcth0.2.1, hcth0.2.2.1, hcth0.2.2.2.1, hcth0.2.2.2.2]
  have hvbd : |vTotal StripKernelChoice.star K4 c α τ₁ t - vTotal StripKernelChoice.star K4 c α τ₁ 0| ≤
      (Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2) * t ^ 2 := by
    refine even_sub_le (δ := 1) (M := Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2)
      (hcd_v.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) (fun s _ => hev_v s) (fun x _ => ?_) t
      (by rw [abs_of_nonneg ht0]; linarith only [htτ, hτD, hτ20])
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hv2 x
  have hv_part : |vTotal StripKernelChoice.star K4 c α τ₁ t| ≤
      (Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2) * t ^ 2 := by
    rw [hv0, sub_zero] at hvbd; exact hvbd
  refine ⟨?_, ?_⟩
  · refine hv_part.trans ?_
    have : 0 ≤ (Cth0b 0 + Cth0m 0 + Cth1b 0 + Cth1m 0 + Ctha 0) * t ^ 2 := by positivity
    nlinarith only [this]
  -- ### the bound for `ϑ_D`
  have hcd_v0' : ContDiff ℝ (⊤ : ℕ∞) (v0 StripKernelChoice.star K4 τ₁) := hcd_b0.add (contDiff_const.mul hcd_m0)
  have hcd_v1' : ContDiff ℝ (⊤ : ℕ∞) (v1 StripKernelChoice.star K4 c τ₁) := hcd_b1.add (contDiff_const.mul hcd_m1)
  have hsplit : fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁) t =
      (fctThetaD (v0Base StripKernelChoice.star τ₁) t + K4 * fctThetaD (v0Marg τ₁) t) +
      (fctThetaD (v1Base StripKernelChoice.star c τ₁) t + K4 * fctThetaD (v1Marg c τ₁) t) +
      fctThetaD (vAlpha α τ₁) t := by
    have l0 := fctThetaD_linear hcd_b0 hcs_b0 hcd_m0 hcs_m0 1 K4 t
    have l1 := fctThetaD_linear hcd_b1 hcs_b1 hcd_m1 hcs_m1 1 K4 t
    have l01 := fctThetaD_linear hcd_v0' hcs_v0 hcd_v1' hcs_v1 1 1 t
    have l2 := fctThetaD_linear (hcd_v0'.add hcd_v1') (hcs_v0.add hcs_v1) hcd_a hcs_a 1 1 t
    simp only [one_mul] at l0 l1 l01 l2
    change fctThetaD (fun u => v0 StripKernelChoice.star K4 τ₁ u + v1 StripKernelChoice.star K4 c τ₁ u +
      vAlpha α τ₁ u) t = _
    rw [show (fun u => v0 StripKernelChoice.star K4 τ₁ u + v1 StripKernelChoice.star K4 c τ₁ u + vAlpha α τ₁ u) =
      fun u => (v0 StripKernelChoice.star K4 τ₁ + v1 StripKernelChoice.star K4 c τ₁) u + vAlpha α τ₁ u from rfl]
    have l2' : fctThetaD (fun u => (v0 StripKernelChoice.star K4 τ₁ + v1 StripKernelChoice.star K4 c τ₁) u +
        vAlpha α τ₁ u) t = fctThetaD (v0 StripKernelChoice.star K4 τ₁ + v1 StripKernelChoice.star K4 c τ₁) t +
          fctThetaD (vAlpha α τ₁) t := l2
    rw [l2']
    have l01' : fctThetaD (v0 StripKernelChoice.star K4 τ₁ + v1 StripKernelChoice.star K4 c τ₁) t =
        fctThetaD (v0 StripKernelChoice.star K4 τ₁) t + fctThetaD (v1 StripKernelChoice.star K4 c τ₁) t := l01
    rw [l01']
    have l0' : fctThetaD (v0 StripKernelChoice.star K4 τ₁) t =
        fctThetaD (v0Base StripKernelChoice.star τ₁) t + K4 * fctThetaD (v0Marg τ₁) t := l0
    have l1' : fctThetaD (v1 StripKernelChoice.star K4 c τ₁) t =
        fctThetaD (v1Base StripKernelChoice.star c τ₁) t + K4 * fctThetaD (v1Marg c τ₁) t := l1
    rw [l0', l1']
  have ht12 : |t| ≤ 12 * τ₁ := by rw [abs_of_nonneg ht0]; linarith only [htτ, hτ₁]
  obtain ⟨hb0, hm0, ha, hb1, hm1⟩ := hth_in 0 t ht12
  simp only [iteratedDeriv_zero] at hb0 hm0 ha hb1 hm1
  have hmin : min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤ t ^ 2 / τ₁ ^ 2 := by
    refine (min_le_right _ _).trans ?_
    rw [abs_of_nonneg ht0, ← div_pow t τ₁ 2]
    have hs0 : 0 ≤ t / τ₁ := div_nonneg ht0 hτ₁.le
    have hs1 : t / τ₁ ≤ 1 := by rw [div_le_one hτ₁]; exact htτ
    exact pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hmin0 : 0 ≤ min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) := le_min zero_le_one (by positivity)
  have e1 : τ₁ ^ ((2 : ℤ) - (0 : ℕ)) = τ₁ ^ 2 := by norm_num
  have e2 : τ₁ ^ ((4 : ℤ) - (0 : ℕ)) = τ₁ ^ 4 := by norm_num
  have e3 : τ₁ ^ ((-1 : ℤ) - (0 : ℕ)) = τ₁⁻¹ := by
    rw [show ((-1 : ℤ) - (0 : ℕ)) = -1 by norm_num, zpow_neg_one]
  have e4 : τ₁ ^ ((1 : ℤ) - (0 : ℕ)) = τ₁ := by norm_num
  rw [e1] at hb0 ha
  rw [e2] at hm0
  rw [e3, hcinv] at hb1
  rw [e4, hcinv] at hm1
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have tau2 : τ₁ ^ 2 * (t ^ 2 / τ₁ ^ 2) = t ^ 2 := by field_simp
  have s0 : |fctThetaD (v0Base StripKernelChoice.star τ₁) t| ≤ Cth0b 0 * t ^ 2 := by
    refine hb0.trans ?_
    calc Cth0b 0 * τ₁ ^ 2 * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤ Cth0b 0 * τ₁ ^ 2 * (t ^ 2 / τ₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hmin (by have := hcth0.1; positivity)
      _ = Cth0b 0 * t ^ 2 := by rw [mul_assoc, tau2]
  have s1 : K4 * |fctThetaD (v0Marg τ₁) t| ≤ Cth0m 0 * t ^ 2 := by
    calc K4 * |fctThetaD (v0Marg τ₁) t| ≤ K4 * (Cth0m 0 * τ₁ ^ 4 * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0))) :=
          mul_le_mul_of_nonneg_left hm0 hK4nn
      _ ≤ K4 * (Cth0m 0 * τ₁ ^ 4 * (t ^ 2 / τ₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.1; positivity)) hK4nn
      _ = Cth0m 0 * (K4 * τ₁ ^ 2) * t ^ 2 := by field_simp
      _ ≤ Cth0m 0 * 1 * t ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ ht2
          exact mul_le_mul_of_nonneg_left hK4le hcth0.2.1
      _ = Cth0m 0 * t ^ 2 := by ring
  have s2 : |fctThetaD (v1Base StripKernelChoice.star c τ₁) t| ≤ Cth1b 0 * t ^ 2 := by
    refine hb1.trans ?_
    calc Cth1b 0 * τ₁ ^ 4 * τ₁⁻¹ * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤
          Cth1b 0 * τ₁ ^ 4 * τ₁⁻¹ * (t ^ 2 / τ₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.2.2.1; positivity)
      _ = Cth1b 0 * τ₁ * t ^ 2 := by field_simp
      _ ≤ Cth1b 0 * 1 * t ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ ht2
          exact mul_le_mul_of_nonneg_left hτ₁1 hcth0.2.2.2.1
      _ = Cth1b 0 * t ^ 2 := by ring
  have s3 : K4 * |fctThetaD (v1Marg c τ₁) t| ≤ Cth1m 0 * t ^ 2 := by
    calc K4 * |fctThetaD (v1Marg c τ₁) t| ≤ K4 * (Cth1m 0 * τ₁ ^ 4 * τ₁ * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0))) :=
          mul_le_mul_of_nonneg_left hm1 hK4nn
      _ ≤ K4 * (Cth1m 0 * τ₁ ^ 4 * τ₁ * (t ^ 2 / τ₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.2.2.2; positivity)) hK4nn
      _ = Cth1m 0 * (K4 * τ₁ ^ 2) * τ₁ * t ^ 2 := by field_simp
      _ ≤ Cth1m 0 * 1 * 1 * t ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ ht2
          apply mul_le_mul (mul_le_mul_of_nonneg_left hK4le hcth0.2.2.2.2) hτ₁1 hτ₁.le
          exact mul_nonneg hcth0.2.2.2.2 zero_le_one
      _ = Cth1m 0 * t ^ 2 := by ring
  have s4 : |fctThetaD (vAlpha α τ₁) t| ≤ Ctha 0 * t ^ 2 := by
    refine ha.trans ?_
    calc Ctha 0 * |α| * τ₁ ^ 2 * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤
          Ctha 0 * |α| * τ₁ ^ 2 * (t ^ 2 / τ₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.2.1; positivity)
      _ = Ctha 0 * |α| * t ^ 2 := by rw [mul_assoc _ (τ₁ ^ 2), tau2]
      _ ≤ Ctha 0 * 1 * t ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ ht2
          exact mul_le_mul_of_nonneg_left (hα.trans hτ₁sq) hcth0.2.2.1
      _ = Ctha 0 * t ^ 2 := by ring
  rw [hsplit]
  have a1 := abs_add_le ((fctThetaD (v0Base StripKernelChoice.star τ₁) t + K4 * fctThetaD (v0Marg τ₁) t) +
      (fctThetaD (v1Base StripKernelChoice.star c τ₁) t + K4 * fctThetaD (v1Marg c τ₁) t))
    (fctThetaD (vAlpha α τ₁) t)
  have a2 := abs_add_le (fctThetaD (v0Base StripKernelChoice.star τ₁) t + K4 * fctThetaD (v0Marg τ₁) t)
    (fctThetaD (v1Base StripKernelChoice.star c τ₁) t + K4 * fctThetaD (v1Marg c τ₁) t)
  have a3 := abs_add_le (fctThetaD (v0Base StripKernelChoice.star τ₁) t) (K4 * fctThetaD (v0Marg τ₁) t)
  have a4 := abs_add_le (fctThetaD (v1Base StripKernelChoice.star c τ₁) t) (K4 * fctThetaD (v1Marg c τ₁) t)
  rw [abs_mul, abs_of_nonneg hK4nn] at a3 a4
  have hv0t : 0 ≤ (Cv0b 2 + Cv0m 2 + Cv1b 2 + Cv1m 2 + Cva 2) * t ^ 2 := by positivity
  nlinarith only [a1, a2, a3, a4, s0, s1, s2, s3, s4, hv0t]

end FormalResearch.SignUncertainty
