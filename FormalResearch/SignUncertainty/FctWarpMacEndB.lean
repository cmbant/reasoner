/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndA
public import FormalResearch.SignUncertainty.FctWarpFarEndD

/-!
# Macroscopic band `fct:warp-asymp` (3): the cusp bounds on the compensator pieces beyond the far-band range

On `0 < τ ≤ c^{-2/5}` (`τ₁ = c^{-1/4}`, so `τ ≤ τ₁^{8/5}`) the endpoint expansion keeps the amplitude and the phase to
relative order `τ³`:

* `macEnd_v1`: the curvature compensator `v₁ = v₁^{base} + K₄ v₁^{marg}` satisfies `|v₁(t)| ≤ M τ₁ t²` for `0 ≤ t ≤ τ₁`;
* `macEnd_thetaD`: the phase compensator satisfies `|ϑ_D(t)| ≤ M τ₁^{-9} t^{11}` for `0 ≤ t ≤ τ₁` (the ninth-order zero of `fct:th-inner`),
  hence `≤ M t³` for `t ≤ τ₁^{9/8}`;
* `macEnd_fac`: `|L₁ φ_kill(iτ; c^{-1/12})/m(τ)| ≤ K c^{1/6} τ⁶` for `0 < τ ≤ 1/8`, `|L₁| ≤ 3c^{-1/2}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- `|L₁ φ_kill(iτ; c^{-1/12})/m(τ)| ≤ K c^{1/6} τ⁶` for `0 < τ ≤ 1/8`, `|L₁| ≤ 3 c^{-1/2}`, `c ≥ 64`. -/
lemma macEnd_fac : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c L1 τ : ℝ}, 64 ≤ c → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    0 < τ → τ ≤ 1 / 8 →
    ‖(L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)‖ ≤
      K * (c ^ (1 / 6 : ℝ) * τ ^ 6) := by
  obtain ⟨Cpk, hCpk, hpk⟩ : ∃ C ≥ (0 : ℝ), ∀ {a : ℝ} {z : ℂ}, 0 < a → 0 ≤ z.re →
      ‖FctPhiKill.phiKill a z‖ ≤ C * min ((‖z‖ / a) ^ 8) 1 := (FctPhiKill.fct_phikill).2.2.2.2.2.1
  obtain ⟨m₀, B₀, hm₀, -, hmQ⟩ := mQ_bounds
  refine ⟨3 * Cpk / m₀, by positivity, fun {c L1 τ} hc hL1 hτ hτ18 => ?_⟩
  have hc0 : 0 < c := by linarith only [hc]
  have ha : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hmτ : m₀ * τ ^ 2 ≤ uctM τ := by
    rw [uctM_eq_sq_mul_mQ hτ]
    have := (hmQ τ ⟨hτ.le, hτ18⟩).1
    nlinarith only [this, sq_nonneg τ]
  have hmpos : 0 < uctM τ := lt_of_lt_of_le (by positivity) hmτ
  have hpkτ := hpk (a := c ^ (-(1 / 12 : ℝ))) (z := (τ : ℂ) * Complex.I) ha (by simp)
  have hnorm : ‖(τ : ℂ) * Complex.I‖ = τ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  rw [hnorm] at hpkτ
  have hpk8 : ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖ ≤
      Cpk * (τ / c ^ (-(1 / 12 : ℝ))) ^ 8 := hpkτ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCpk)
  have ha8 : (c ^ (-(1 / 12 : ℝ))) ^ 8 = c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have h8 : (τ / c ^ (-(1 / 12 : ℝ))) ^ 8 = τ ^ 8 * c ^ (2 / 3 : ℝ) := by
    rw [div_pow, ha8, Real.rpow_neg hc0.le, div_inv_eq_mul]
  rw [h8] at hpk8
  have hcc : c ^ (-(1 / 2 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hnum : |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖ ≤
      3 * Cpk * (c ^ (1 / 6 : ℝ) * τ ^ 8) := by
    calc |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖
        ≤ (3 * c ^ (-(1 / 2 : ℝ))) * (Cpk * (τ ^ 8 * c ^ (2 / 3 : ℝ))) :=
          mul_le_mul hL1 hpk8 (norm_nonneg _) (by positivity)
      _ = 3 * Cpk * ((c ^ (-(1 / 2 : ℝ)) * c ^ (2 / 3 : ℝ)) * τ ^ 8) := by ring
      _ = 3 * Cpk * (c ^ (1 / 6 : ℝ) * τ ^ 8) := by rw [hcc]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hmpos.le]
  rw [div_le_iff₀ hmpos]
  calc |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖ ≤ 3 * Cpk * (c ^ (1 / 6 : ℝ) * τ ^ 8) :=
        hnum
    _ = 3 * Cpk / m₀ * (c ^ (1 / 6 : ℝ) * τ ^ 6) * (m₀ * τ ^ 2) := by field_simp
    _ ≤ 3 * Cpk / m₀ * (c ^ (1 / 6 : ℝ) * τ ^ 6) * uctM τ := mul_le_mul_of_nonneg_left hmτ (by positivity)


/-- `|v₁(t)| ≤ M τ₁ t²` for `0 ≤ t ≤ τ₁`: `v₁ = v₁^{base} + K₄ v₁^{marg}` is even, vanishes at `0`, and `|v₁''| ≤ (C_b + C_m) τ₁`. -/
lemma macEnd_v1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ c ^ (-(1 / 4 : ℝ)) →
      |v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) t| ≤ M * c ^ (-(1 / 4 : ℝ)) * t ^ 2 := by
  obtain ⟨hτpos, hτ20, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, C_tail, C_int, hCv, hCth, hCL, hCt, hmain⟩ :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec
  have hcv2 := hCv 2
  refine ⟨Cv1b 2 + Cv1m 2, by linarith only [hcv2.2.2.2.1, hcv2.2.2.2.2], ?_⟩
  intro K4 c α hK4 hc hτD hK4τ hα t ht0 htτ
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
  obtain ⟨⟨-, -, -, hcd_b1, hcd_m1, -⟩, ⟨-, -, -, hev_b1, hev_m1, -⟩, ⟨-, -, -, hz_b1, hz_m1, -⟩,
    -, -, -, hderiv, -, -, -, -, -, -⟩ := hmain'
  have hle_top : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hK4le : K4 * τ₁ ^ 2 ≤ 1 := hK4τ
  have hf_def : v1 StripKernelChoice.star K4 c τ₁ = fun s => v1Base StripKernelChoice.star c τ₁ s + K4 * v1Marg c τ₁ s := rfl
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (v1 StripKernelChoice.star K4 c τ₁) := hcd_b1.add (contDiff_const.mul hcd_m1)
  have hev : ∀ s, v1 StripKernelChoice.star K4 c τ₁ (-s) = v1 StripKernelChoice.star K4 c τ₁ s := fun s => by
    rw [hf_def]; simp only [hev_b1, hev_m1]
  have h0 : v1 StripKernelChoice.star K4 c τ₁ 0 = 0 := by rw [hf_def]; simp only [hz_b1, hz_m1, mul_zero, add_zero]
  have hv2 : ∀ x : ℝ, |iteratedDeriv 2 (v1 StripKernelChoice.star K4 c τ₁) x| ≤ (Cv1b 2 + Cv1m 2) * τ₁ := by
    intro x
    obtain ⟨-, -, -, hb1, hm1⟩ := hderiv 2 x
    have e3 : τ₁ ^ ((-1 : ℤ) - (2 : ℕ)) = (τ₁ ^ 3)⁻¹ := by
      rw [show ((-1 : ℤ) - (2 : ℕ)) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have e4 : τ₁ ^ ((1 : ℤ) - (2 : ℕ)) = τ₁⁻¹ := by
      rw [show ((1 : ℤ) - (2 : ℕ)) = -1 by norm_num, zpow_neg_one]
    rw [e3, hcinv] at hb1
    rw [e4, hcinv] at hm1
    have cb1 : ContDiffAt ℝ 2 (v1Base StripKernelChoice.star c τ₁) x := hcd_b1.contDiffAt.of_le hle_top
    have cm1 : ContDiffAt ℝ 2 (fun s => K4 * v1Marg c τ₁ s) x := (contDiff_const.mul hcd_m1).contDiffAt.of_le hle_top
    rw [hf_def]
    change |iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁ + fun s => K4 * v1Marg c τ₁ s) x| ≤ _
    rw [iteratedDeriv_add cb1 cm1, iteratedDeriv_const_mul_field]
    have t3 : |iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁) x| ≤ Cv1b 2 * τ₁ := by
      refine hb1.trans (le_of_eq ?_)
      field_simp
    have t4 : K4 * |iteratedDeriv 2 (v1Marg c τ₁) x| ≤ Cv1m 2 * τ₁ := by
      calc K4 * |iteratedDeriv 2 (v1Marg c τ₁) x| ≤ K4 * (Cv1m 2 * τ₁ ^ 4 * τ₁⁻¹) :=
            mul_le_mul_of_nonneg_left hm1 hK4nn
        _ = Cv1m 2 * (K4 * τ₁ ^ 2) * τ₁ := by field_simp
        _ ≤ Cv1m 2 * 1 * τ₁ := by
            apply mul_le_mul_of_nonneg_right _ hτ₁.le
            exact mul_le_mul_of_nonneg_left hK4le hcv2.2.2.2.2
        _ = Cv1m 2 * τ₁ := by ring
    have a1 := abs_add_le (iteratedDeriv 2 (v1Base StripKernelChoice.star c τ₁) x) (K4 * iteratedDeriv 2 (v1Marg c τ₁) x)
    rw [abs_mul, abs_of_nonneg hK4nn] at a1
    linarith only [a1, t3, t4]
  have hMnn : 0 ≤ (Cv1b 2 + Cv1m 2) * τ₁ := by
    have := hcv2.2.2.2.1; have := hcv2.2.2.2.2; positivity
  have hb := even_sub_le (δ := 1) (M := (Cv1b 2 + Cv1m 2) * τ₁)
    (hcd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) (fun s _ => hev s) (fun x _ => ?_) t
    (by rw [abs_of_nonneg ht0]; linarith only [htτ, hτD, hτ20])
  · rw [h0, sub_zero] at hb
    calc |v1 StripKernelChoice.star K4 c τ₁ t| ≤ (Cv1b 2 + Cv1m 2) * τ₁ * t ^ 2 := hb
      _ = (Cv1b 2 + Cv1m 2) * τ₁ * t ^ 2 := rfl
  · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hv2 x


/-- `|ϑ_D(t)| ≤ M τ₁^{-9} t^{11}` for `0 ≤ t ≤ τ₁` (the ninth-order zero of `ϑ_D`, `fct:th-inner` with `r = 0`). -/
lemma macEnd_thetaD : ∃ M : ℝ, 0 ≤ M ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ c ^ (-(1 / 4 : ℝ)) →
      |fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ)))) t| ≤
        M * ((c ^ (-(1 / 4 : ℝ))) ^ 9)⁻¹ * t ^ 11 := by
  obtain ⟨hτpos, hτ20, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, C_tail, C_int, hCv, hCth, hCL, hCt, hmain⟩ :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec
  have hcth0 := hCth 0
  refine ⟨Cth0b 0 + Cth0m 0 + Cth1b 0 + Cth1m 0 + Ctha 0,
    by linarith only [hcth0.1, hcth0.2.1, hcth0.2.2.1, hcth0.2.2.2.1, hcth0.2.2.2.2], ?_⟩
  intro K4 c α hK4 hc hτD hK4τ hα t ht0 htτ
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
  obtain ⟨⟨hcd_b0, hcd_m0, hcd_a, hcd_b1, hcd_m1, hcd_v⟩, -, -,
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcs_b0, hcs_m0, hcs_a, hcs_b1, hcs_m1, hcs_v0, hcs_v1, hcs_v⟩,
    -, -, hderiv, -, hth_in, -, -, -, -⟩ := hmain'
  have hτ₁sq : τ₁ ^ 2 ≤ 1 := pow_le_one₀ hτ₁.le hτ₁1
  have hK4le : K4 * τ₁ ^ 2 ≤ 1 := hK4τ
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
  -- `min 1 ((t/τ₁)^11) ≤ t^11 / τ₁^11`
  set X : ℝ := t ^ 11 * ((τ₁ ^ 9)⁻¹) with hX
  have hmin : min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤ t ^ 11 / τ₁ ^ 11 := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg ht0, div_pow]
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
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have s0 : |fctThetaD (v0Base StripKernelChoice.star τ₁) t| ≤ Cth0b 0 * X := by
    refine hb0.trans ?_
    calc Cth0b 0 * τ₁ ^ 2 * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤ Cth0b 0 * τ₁ ^ 2 * (t ^ 11 / τ₁ ^ 11) :=
          mul_le_mul_of_nonneg_left hmin (by have := hcth0.1; positivity)
      _ = Cth0b 0 * X := by rw [hX]; field_simp
  have s1 : K4 * |fctThetaD (v0Marg τ₁) t| ≤ Cth0m 0 * X := by
    calc K4 * |fctThetaD (v0Marg τ₁) t| ≤ K4 * (Cth0m 0 * τ₁ ^ 4 * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0))) :=
          mul_le_mul_of_nonneg_left hm0 hK4nn
      _ ≤ K4 * (Cth0m 0 * τ₁ ^ 4 * (t ^ 11 / τ₁ ^ 11)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.1; positivity)) hK4nn
      _ = Cth0m 0 * (K4 * τ₁ ^ 2) * X := by rw [hX]; field_simp
      _ ≤ Cth0m 0 * 1 * X := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact mul_le_mul_of_nonneg_left hK4le hcth0.2.1
      _ = Cth0m 0 * X := by ring
  have s2 : |fctThetaD (v1Base StripKernelChoice.star c τ₁) t| ≤ Cth1b 0 * X := by
    refine hb1.trans ?_
    calc Cth1b 0 * τ₁ ^ 4 * τ₁⁻¹ * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤
          Cth1b 0 * τ₁ ^ 4 * τ₁⁻¹ * (t ^ 11 / τ₁ ^ 11) :=
          mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.2.2.1; positivity)
      _ = Cth1b 0 * τ₁ * X := by rw [hX]; field_simp
      _ ≤ Cth1b 0 * 1 * X := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact mul_le_mul_of_nonneg_left hτ₁1 hcth0.2.2.2.1
      _ = Cth1b 0 * X := by ring
  have s3 : K4 * |fctThetaD (v1Marg c τ₁) t| ≤ Cth1m 0 * X := by
    calc K4 * |fctThetaD (v1Marg c τ₁) t| ≤ K4 * (Cth1m 0 * τ₁ ^ 4 * τ₁ * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0))) :=
          mul_le_mul_of_nonneg_left hm1 hK4nn
      _ ≤ K4 * (Cth1m 0 * τ₁ ^ 4 * τ₁ * (t ^ 11 / τ₁ ^ 11)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.2.2.2; positivity)) hK4nn
      _ = Cth1m 0 * (K4 * τ₁ ^ 2) * τ₁ * X := by rw [hX]; field_simp
      _ ≤ Cth1m 0 * 1 * 1 * X := by
          apply mul_le_mul_of_nonneg_right _ hX0
          apply mul_le_mul (mul_le_mul_of_nonneg_left hK4le hcth0.2.2.2.2) hτ₁1 hτ₁.le
          exact mul_nonneg hcth0.2.2.2.2 zero_le_one
      _ = Cth1m 0 * X := by ring
  have s4 : |fctThetaD (vAlpha α τ₁) t| ≤ Ctha 0 * X := by
    refine ha.trans ?_
    calc Ctha 0 * |α| * τ₁ ^ 2 * min (1 : ℝ) ((|t| / τ₁) ^ (11 - 0)) ≤
          Ctha 0 * |α| * τ₁ ^ 2 * (t ^ 11 / τ₁ ^ 11) :=
          mul_le_mul_of_nonneg_left hmin (by have := hcth0.2.2.1; positivity)
      _ = Ctha 0 * |α| * X := by rw [hX]; field_simp
      _ ≤ Ctha 0 * 1 * X := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact mul_le_mul_of_nonneg_left (hα.trans hτ₁sq) hcth0.2.2.1
      _ = Ctha 0 * X := by ring
  rw [hsplit]
  have a1 := abs_add_le ((fctThetaD (v0Base StripKernelChoice.star τ₁) t + K4 * fctThetaD (v0Marg τ₁) t) +
      (fctThetaD (v1Base StripKernelChoice.star c τ₁) t + K4 * fctThetaD (v1Marg c τ₁) t))
    (fctThetaD (vAlpha α τ₁) t)
  have a2 := abs_add_le (fctThetaD (v0Base StripKernelChoice.star τ₁) t + K4 * fctThetaD (v0Marg τ₁) t)
    (fctThetaD (v1Base StripKernelChoice.star c τ₁) t + K4 * fctThetaD (v1Marg c τ₁) t)
  have a3 := abs_add_le (fctThetaD (v0Base StripKernelChoice.star τ₁) t) (K4 * fctThetaD (v0Marg τ₁) t)
  have a4 := abs_add_le (fctThetaD (v1Base StripKernelChoice.star c τ₁) t) (K4 * fctThetaD (v1Marg c τ₁) t)
  rw [abs_mul, abs_of_nonneg hK4nn] at a3 a4
  have hfin : (Cth0b 0 + Cth0m 0 + Cth1b 0 + Cth1m 0 + Ctha 0) * ((τ₁ ^ 9)⁻¹) * t ^ 11 =
      (Cth0b 0 + Cth0m 0 + Cth1b 0 + Cth1m 0 + Ctha 0) * X := by rw [hX]; ring
  rw [hfin]
  nlinarith only [a1, a2, a3, a4, s0, s1, s2, s3, s4]

/-- info: 'FormalResearch.SignUncertainty.macEnd_fac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_fac

/-- info: 'FormalResearch.SignUncertainty.macEnd_v1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_v1

/-- info: 'FormalResearch.SignUncertainty.macEnd_thetaD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_thetaD

end FormalResearch.SignUncertainty
