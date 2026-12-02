/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidSaddleJac

/-!
# Middle band: boundary-phase bounds at the saddle with `K₄`-separated constants (`fct:warp-mid`)

Leaf module for `mid_bleistein_coeff_bounds`.  `mid_theta_data` extracts, from `fct:comp-D` (1)
(`fct_comp_D_part1`, inner-phase bounds `(fct:th-inner)`–`(fct:th1-inner)`), absolute constants
`C_b0, C_m0, C_a, C_b1, C_m1` (independent of `K₄`, `c`, `α`) such that for `0 < τ ≤ 2 τ₁`, `r ∈ {1, 2}`:

* the primary phase `ϑ_{D₀} = fctThetaD (v0 …)` obeys `|ϑ_{D₀}^{(r)}(τ)| ≤ P₀ τ^{11-r}`,
  `P₀ = (C_b0 + K₄ C_m0 τ₁²)/τ₁⁹`;
* the secondary phase `ϑ_D - ϑ_{D₀} = ϑ_{D₁} + ϑ_{D_α}` obeys `|·^{(r)}(τ)| ≤ W τ^{11-r}`,
  `W = (C_b1 τ₁ + K₄ C_m1 τ₁³ + C_a |α|)/τ₁⁹`;
* `v₁(τ) = -Δ_curv[ϑ_{D₀}](τ)` (exact inner form).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
  FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- `τ₁^{e-r} · min 1 ((τ/τ₁)^{11-r}) ≤ τ₁^{e-11} τ^{11-r}`. -/
lemma mid_zpow_min {τ₁ τ : ℝ} (hτ₁ : 0 < τ₁) (hτ : 0 < τ) (e : ℤ) (r : ℕ) (hr : r ≤ 11) :
    τ₁ ^ (e - (r : ℤ)) * min 1 ((|τ| / τ₁) ^ (11 - r)) ≤ τ₁ ^ (e - 11) * τ ^ (11 - r) := by
  rw [abs_of_pos hτ]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (zpow_nonneg hτ₁.le _)).trans ?_
  have h1 : (τ / τ₁) ^ (11 - r) = τ ^ (11 - r) * τ₁ ^ (-((11 - r : ℕ) : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [h1, ← mul_assoc, mul_comm (τ₁ ^ (e - (r : ℤ))), mul_assoc, ← zpow_add₀ hτ₁.ne', mul_comm]
  refine le_of_eq (congrArg (fun z => τ₁ ^ z * τ ^ (11 - r)) ?_)
  push_cast [Nat.cast_sub hr]
  ring

/-- Conversion of a `min`-form inner-phase bound to the monomial form `C τ₁^{e-11} τ^{11-r}`. -/
lemma mid_conv {x C τ₁ τ : ℝ} {e : ℤ} {r : ℕ} (hτ₁ : 0 < τ₁) (hτ : 0 < τ) (hr : r ≤ 11)
    (hC : 0 ≤ C) (hx : |x| ≤ C * τ₁ ^ (e - (r : ℤ)) * min 1 ((|τ| / τ₁) ^ (11 - r))) :
    |x| ≤ C * τ₁ ^ (e - 11) * τ ^ (11 - r) := by
  calc |x| ≤ C * τ₁ ^ (e - (r : ℤ)) * min 1 ((|τ| / τ₁) ^ (11 - r)) := hx
    _ = C * (τ₁ ^ (e - (r : ℤ)) * min 1 ((|τ| / τ₁) ^ (11 - r))) := by ring
    _ ≤ C * (τ₁ ^ (e - 11) * τ ^ (11 - r)) :=
        mul_le_mul_of_nonneg_left (mid_zpow_min hτ₁ hτ e r hr) hC
    _ = C * τ₁ ^ (e - 11) * τ ^ (11 - r) := by ring

/-- Linearity of `r`-th derivatives of `fctThetaD` for smooth compactly supported densities. -/
lemma mid_iterTheta_lin {w₁ w₂ : ℝ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) w₁) (s1 : HasCompactSupport w₁)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) w₂) (s2 : HasCompactSupport w₂) (a b : ℝ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fctThetaD (fun s => a * w₁ s + b * w₂ s)) t =
      a * iteratedDeriv r (fctThetaD w₁) t + b * iteratedDeriv r (fctThetaD w₂) t := by
  have hfun : fctThetaD (fun s => a * w₁ s + b * w₂ s) =
      fun t => a * fctThetaD w₁ t + b * fctThetaD w₂ t :=
    funext (fctThetaD_linear h1 s1 h2 s2 a b)
  rw [hfun]
  have c1 : ContDiffAt ℝ r (fctThetaD w₁) t :=
    ((contDiff_fctThetaD h1 s1).of_le (by exact_mod_cast le_top)).contDiffAt
  have c2 : ContDiffAt ℝ r (fctThetaD w₂) t :=
    ((contDiff_fctThetaD h2 s2).of_le (by exact_mod_cast le_top)).contDiffAt
  have d1 : ContDiffAt ℝ r (fun t => a * fctThetaD w₁ t) t := contDiffAt_const.mul c1
  have d2 : ContDiffAt ℝ r (fun t => b * fctThetaD w₂ t) t := contDiffAt_const.mul c2
  rw [iteratedDeriv_fun_add d1 d2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- `fct:comp-D` (`fct:th-inner`, `fct:th1-inner`), `fct:warp-mid`: real-power form of the five
boundary-phase bounds at `0 < τ ≤ 2 τ₁`, with `K₄`-separated constants (see the module docstring). -/
theorem mid_theta_dataK (kind : StripKernelChoice) :
    ∃ Cb0 Cm0 Ca Cb1 Cm1 : ℝ, 0 ≤ Cb0 ∧ 0 ≤ Cm0 ∧ 0 ≤ Ca ∧ 0 ≤ Cb1 ∧ 0 ≤ Cm1 ∧
      ∀ {K4 c α τ₁ τ : ℝ}, 1 ≤ K4 → 0 < c → 0 < τ₁ →
        τ₁ ≤ (fct_comp_D_part1 kind).choose → τ₁ ^ 4 * c = 1 →
        |α| ≤ τ₁ ^ 2 → 0 < τ → τ ≤ 2 * τ₁ →
        (|deriv (fctThetaD (v0 kind K4 τ₁)) τ| ≤
            (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ ^ 10 ∧
          |iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ| ≤
            (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ ^ 9) ∧
        (|deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ -
              deriv (fctThetaD (v0 kind K4 τ₁)) τ| ≤
            (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9 * τ ^ 10 ∧
          |iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ -
              iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ| ≤
            (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9 * τ ^ 9) ∧
        v1 kind K4 c τ₁ τ =
          -(1 / (2 * c)) * (iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ /
              uctMderiv τ - deriv (fctThetaD (v0 kind K4 τ₁)) τ / uctM τ) := by
  obtain ⟨hτDpos, hτD20, C_v0b, C_v0m, C_va, C_v1b, C_v1m, C_th0b, C_th0m, C_tha, C_th1b, C_th1m,
    C_L1_0b, C_L1_0m, C_L1_a, C_L1_1b, C_L1_1m, C_tail, C_int, _, hCth_nn, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  refine ⟨C_th0b 1 + C_th0b 2, C_th0m 1 + C_th0m 2, C_tha 1 + C_tha 2, C_th1b 1 + C_th1b 2,
    C_th1m 1 + C_th1m 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (hCth_nn 1).1 (hCth_nn 2).1
  · exact add_nonneg (hCth_nn 1).2.1 (hCth_nn 2).2.1
  · exact add_nonneg (hCth_nn 1).2.2.1 (hCth_nn 2).2.2.1
  · exact add_nonneg (hCth_nn 1).2.2.2.1 (hCth_nn 2).2.2.2.1
  · exact add_nonneg (hCth_nn 1).2.2.2.2 (hCth_nn 2).2.2.2.2
  intro K4 c α τ₁ τ hK4 hc hτ₁ hτ₁_le hcτ hα hτ hτ2
  have hτ₁20 : τ₁ ≤ 1 / 20 := hτ₁_le.trans hτD20
  have hτ12 : |τ| ≤ 12 * τ₁ := by rw [abs_of_pos hτ]; linarith only [hτ2, hτ₁]
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    rw [inv_eq_iff_eq_inv]; field_simp [hc.ne', hτ₁.ne'] at hcτ ⊢; linarith only [hcτ]
  have hm := hmain hK4 hc hτ₁ hτ₁_le hcτ hα
  obtain ⟨⟨hcd_b0, hcd_m0, hcd_a, hcd_b1, hcd_m1, hcd_v⟩, _, _, hsupps, _, hinner, _, _, hth_in, _⟩ := hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcs_b0, hcs_m0, hcs_a, hcs_b1, hcs_m1, hcs_0, hcs_1,
    hcs_v⟩ := hsupps
  have hvb0 := hcd_b0
  have hv0eq : v0 kind K4 τ₁ =
      fun s => 1 * v0Base kind τ₁ s + K4 * v0Marg τ₁ s := by
    funext s; simp [v0]
  have hv1eq : v1 kind K4 c τ₁ =
      fun s => 1 * v1Base kind c τ₁ s + K4 * v1Marg c τ₁ s := by
    funext s; simp [v1]
  have hvTeq : vTotal kind K4 c α τ₁ = fun s =>
      1 * v0 kind K4 τ₁ s +
        1 * (v1 kind K4 c τ₁ s + vAlpha α τ₁ s) := by
    funext s; simp [vTotal]; ring
  have hcd_0 : ContDiff ℝ (⊤ : ℕ∞) (v0 kind K4 τ₁) := by
    rw [hv0eq]; exact (contDiff_const.mul hcd_b0).add (contDiff_const.mul hcd_m0)
  have hcd_1 : ContDiff ℝ (⊤ : ℕ∞) (v1 kind K4 c τ₁) := by
    rw [hv1eq]; exact (contDiff_const.mul hcd_b1).add (contDiff_const.mul hcd_m1)
  have hcd_w : ContDiff ℝ (⊤ : ℕ∞) (fun s => v1 kind K4 c τ₁ s + vAlpha α τ₁ s) :=
    hcd_1.add hcd_a
  have hcs_w : HasCompactSupport (fun s => v1 kind K4 c τ₁ s + vAlpha α τ₁ s) :=
    hcs_1.add hcs_a
  have hr_core : ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
      |iteratedDeriv r (fctThetaD (v0 kind K4 τ₁)) τ| ≤
        ((C_th0b 1 + C_th0b 2) + K4 * (C_th0m 1 + C_th0m 2) * τ₁ ^ 2) / τ₁ ^ 9 * τ ^ (11 - r) ∧
      |iteratedDeriv r (fctThetaD (vTotal kind K4 c α τ₁)) τ -
          iteratedDeriv r (fctThetaD (v0 kind K4 τ₁)) τ| ≤
        ((C_th1b 1 + C_th1b 2) * τ₁ + K4 * (C_th1m 1 + C_th1m 2) * τ₁ ^ 3 + (C_tha 1 + C_tha 2) * |α|) / τ₁ ^ 9 * τ ^ (11 - r) := by
    intro r hr1 hr2
    have hr11 : r ≤ 11 := by omega
    obtain ⟨hb0, hm0, ha, hb1, hm1⟩ := hth_in r τ hτ12
    have Cnn := hCth_nn r
    have hT0 : 0 ≤ τ ^ (11 - r) := by positivity
    have c_b0 := mid_conv (e := 2) hτ₁ hτ hr11 Cnn.1 hb0
    have c_m0 := mid_conv (e := 4) hτ₁ hτ hr11 Cnn.2.1 hm0
    have c_a := mid_conv (e := 2) hτ₁ hτ hr11 (mul_nonneg Cnn.2.2.1 (abs_nonneg α)) ha
    have c_b1 := mid_conv (e := -1) hτ₁ hτ hr11 (mul_nonneg Cnn.2.2.2.1 (inv_nonneg.mpr hc.le)) hb1
    have c_m1 := mid_conv (e := 1) hτ₁ hτ hr11 (mul_nonneg Cnn.2.2.2.2 (inv_nonneg.mpr hc.le)) hm1
    have z9 : τ₁ ^ ((2 : ℤ) - 11) = (τ₁ ^ 9)⁻¹ := by
      rw [show ((2 : ℤ) - 11) = -((9 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have z7 : τ₁ ^ ((4 : ℤ) - 11) = (τ₁ ^ 7)⁻¹ := by
      rw [show ((4 : ℤ) - 11) = -((7 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have z12 : τ₁ ^ ((-1 : ℤ) - 11) = (τ₁ ^ 12)⁻¹ := by
      rw [show ((-1 : ℤ) - 11) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have z10 : τ₁ ^ ((1 : ℤ) - 11) = (τ₁ ^ 10)⁻¹ := by
      rw [show ((1 : ℤ) - 11) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [z9] at c_b0 c_a
    rw [z7] at c_m0
    rw [z12, hcinv] at c_b1
    rw [z10, hcinv] at c_m1
    have hτ₁9 : 0 < τ₁ ^ 9 := by positivity
    -- linearity
    have e0 := mid_iterTheta_lin hcd_b0 hcs_b0 hcd_m0 hcs_m0 1 K4 r τ
    rw [← hv0eq] at e0
    have e1 := mid_iterTheta_lin hcd_b1 hcs_b1 hcd_m1 hcs_m1 1 K4 r τ
    rw [← hv1eq] at e1
    have eT := mid_iterTheta_lin hcd_0 hcs_0 hcd_w hcs_w 1 1 r τ
    rw [← hvTeq] at eT
    have ew := mid_iterTheta_lin hcd_1 hcs_1 hcd_a hcs_a 1 1 r τ
    have ewfun : (fun s => v1 kind K4 c τ₁ s + vAlpha α τ₁ s) =
        fun s => 1 * v1 kind K4 c τ₁ s + 1 * vAlpha α τ₁ s := by
      funext s; ring
    rw [← ewfun] at ew
    have hle0b : C_th0b r ≤ C_th0b 1 + C_th0b 2 := by
      interval_cases r <;> linarith only [(hCth_nn 1).1, (hCth_nn 2).1]
    have hle0m : C_th0m r ≤ C_th0m 1 + C_th0m 2 := by
      interval_cases r <;> linarith only [(hCth_nn 1).2.1, (hCth_nn 2).2.1]
    have hle1b : C_th1b r ≤ C_th1b 1 + C_th1b 2 := by
      interval_cases r <;> linarith only [(hCth_nn 1).2.2.2.1, (hCth_nn 2).2.2.2.1]
    have hle1m : C_th1m r ≤ C_th1m 1 + C_th1m 2 := by
      interval_cases r <;> linarith only [(hCth_nn 1).2.2.2.2, (hCth_nn 2).2.2.2.2]
    have hleA : C_tha r ≤ C_tha 1 + C_tha 2 := by
      interval_cases r <;> linarith only [(hCth_nn 1).2.2.1, (hCth_nn 2).2.2.1]
    set T := τ ^ (11 - r) with hT
    have i7 : (τ₁ ^ 7)⁻¹ = τ₁ ^ 2 / τ₁ ^ 9 := by field_simp
    have i8 : τ₁ ^ 4 * (τ₁ ^ 12)⁻¹ = τ₁ / τ₁ ^ 9 := by field_simp
    have i6 : τ₁ ^ 4 * (τ₁ ^ 10)⁻¹ = τ₁ ^ 3 / τ₁ ^ 9 := by field_simp
    have i9 : (τ₁ ^ 9)⁻¹ = 1 / τ₁ ^ 9 := by rw [one_div]
    constructor
    · rw [e0]
      have h1 : |1 * iteratedDeriv r (fctThetaD (v0Base kind τ₁)) τ +
          K4 * iteratedDeriv r (fctThetaD (v0Marg τ₁)) τ| ≤
          |iteratedDeriv r (fctThetaD (v0Base kind τ₁)) τ| +
          K4 * |iteratedDeriv r (fctThetaD (v0Marg τ₁)) τ| := by
        refine (abs_add_le _ _).trans ?_
        rw [one_mul, abs_mul, abs_of_nonneg (by linarith only [hK4] : 0 ≤ K4)]
      refine h1.trans ?_
      have h2 : C_th0b r * (τ₁ ^ 9)⁻¹ * T ≤ (C_th0b 1 + C_th0b 2) * (τ₁ ^ 9)⁻¹ * T := by
        gcongr
      have h3 : C_th0m r * (τ₁ ^ 7)⁻¹ * T ≤ (C_th0m 1 + C_th0m 2) * (τ₁ ^ 7)⁻¹ * T := by
        gcongr
      have h4 := mul_le_mul_of_nonneg_left c_m0 (by linarith only [hK4] : 0 ≤ K4)
      calc _ ≤ C_th0b r * (τ₁ ^ 9)⁻¹ * T + K4 * (C_th0m r * (τ₁ ^ 7)⁻¹ * T) := add_le_add c_b0 h4
        _ ≤ (C_th0b 1 + C_th0b 2) * (τ₁ ^ 9)⁻¹ * T +
            K4 * ((C_th0m 1 + C_th0m 2) * (τ₁ ^ 7)⁻¹ * T) := by
              gcongr
        _ = _ := by rw [i7, i9]; field_simp
    · rw [eT, show 1 * iteratedDeriv r (fctThetaD (v0 kind K4 τ₁)) τ +
          1 * iteratedDeriv r (fctThetaD fun s => v1 kind K4 c τ₁ s + vAlpha α τ₁ s) τ -
          iteratedDeriv r (fctThetaD (v0 kind K4 τ₁)) τ =
          iteratedDeriv r (fctThetaD fun s => v1 kind K4 c τ₁ s + vAlpha α τ₁ s) τ by ring,
        ew, e1]
      have h1 : |1 * (1 * iteratedDeriv r (fctThetaD (v1Base kind c τ₁)) τ +
            K4 * iteratedDeriv r (fctThetaD (v1Marg c τ₁)) τ) +
          1 * iteratedDeriv r (fctThetaD (vAlpha α τ₁)) τ| ≤
          |iteratedDeriv r (fctThetaD (v1Base kind c τ₁)) τ| +
          K4 * |iteratedDeriv r (fctThetaD (v1Marg c τ₁)) τ| +
          |iteratedDeriv r (fctThetaD (vAlpha α τ₁)) τ| := by
        have hK : 0 ≤ K4 := by linarith only [hK4]
        have hA := abs_add_le (1 * iteratedDeriv r (fctThetaD (v1Base kind c τ₁)) τ +
          K4 * iteratedDeriv r (fctThetaD (v1Marg c τ₁)) τ)
          (1 * iteratedDeriv r (fctThetaD (vAlpha α τ₁)) τ)
        have hB := abs_add_le (1 * iteratedDeriv r (fctThetaD (v1Base kind c τ₁)) τ)
          (K4 * iteratedDeriv r (fctThetaD (v1Marg c τ₁)) τ)
        simp only [one_mul, abs_mul, abs_of_nonneg hK] at hA hB ⊢
        linarith only [hA, hB]
      refine h1.trans ?_
      have hK : 0 ≤ K4 := by linarith only [hK4]
      have h4 := mul_le_mul_of_nonneg_left c_m1 hK
      have hαn : 0 ≤ |α| := abs_nonneg α
      calc _ ≤ C_th1b r * τ₁ ^ 4 * (τ₁ ^ 12)⁻¹ * T + K4 * (C_th1m r * τ₁ ^ 4 * (τ₁ ^ 10)⁻¹ * T) +
            C_tha r * |α| * (τ₁ ^ 9)⁻¹ * T := add_le_add (add_le_add c_b1 h4) c_a
        _ ≤ (C_th1b 1 + C_th1b 2) * τ₁ ^ 4 * (τ₁ ^ 12)⁻¹ * T +
            K4 * ((C_th1m 1 + C_th1m 2) * τ₁ ^ 4 * (τ₁ ^ 10)⁻¹ * T) +
            (C_tha 1 + C_tha 2) * |α| * (τ₁ ^ 9)⁻¹ * T := by gcongr
        _ = _ := by
            rw [mul_assoc (C_th1b 1 + C_th1b 2), i8, mul_assoc (C_th1m 1 + C_th1m 2), i6, i9]
            field_simp
  obtain ⟨p1a, w1a⟩ := hr_core 1 le_rfl (by norm_num)
  obtain ⟨p2a, w2a⟩ := hr_core 2 (by norm_num) le_rfl
  have hτ2' : |τ| ≤ 2 * τ₁ := by rw [abs_of_pos hτ]; exact hτ2
  have hv1 := ((hinner τ hτ2').2.2.2.2.2 hτ.ne').2.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa [iteratedDeriv_one] using p1a
  · simpa using p2a
  · simpa [iteratedDeriv_one] using w1a
  · simpa using w2a
  · rw [hv1]; unfold stripDeltaCurv; ring



theorem mid_theta_data :
    ∃ Cb0 Cm0 Ca Cb1 Cm1 : ℝ, 0 ≤ Cb0 ∧ 0 ≤ Cm0 ∧ 0 ≤ Ca ∧ 0 ≤ Cb1 ∧ 0 ≤ Cm1 ∧
      ∀ {K4 c α τ₁ τ : ℝ}, 1 ≤ K4 → 0 < c → 0 < τ₁ →
        τ₁ ≤ (fct_comp_D_part1 StripKernelChoice.star).choose → τ₁ ^ 4 * c = 1 →
        |α| ≤ τ₁ ^ 2 → 0 < τ → τ ≤ 2 * τ₁ →
        (|deriv (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) τ| ≤
            (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ ^ 10 ∧
          |iteratedDeriv 2 (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) τ| ≤
            (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ ^ 9) ∧
        (|deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ -
              deriv (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) τ| ≤
            (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9 * τ ^ 10 ∧
          |iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) τ -
              iteratedDeriv 2 (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) τ| ≤
            (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9 * τ ^ 9) ∧
        v1 StripKernelChoice.star K4 c τ₁ τ =
          -(1 / (2 * c)) * (iteratedDeriv 2 (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) τ /
              uctMderiv τ - deriv (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) τ / uctM τ) :=
  mid_theta_dataK StripKernelChoice.star 


/-- info: 'FormalResearch.SignUncertainty.mid_theta_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_theta_data
end FormalResearch.SignUncertainty
