/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarEndC
public import FormalResearch.SignUncertainty.FctPhiKill

/-!
# Far band `fct:warp-asymp` (4): the endpoint expansion of the edge amplitude

For `0 < τ ≤ c^{-1/2}`, `c ≥ c₀`, `|L₁| ≤ 3 c^{-1/2}`, `|α| ≤ τ₁²` (`τ₁ = c^{-1/4}`), `a = concreteEdgeAmp K4 c L₁ α`:

`‖a(τ)‖ ≤ C τ^{-1/2}`  and  `‖a(τ) - (π²/12) τ^{-1/2}‖ ≤ C τ^{-1/2} (τ/c + τ²)`.

The factors are `e^{B_c(iτ)}` (`‖B_c(iτ)‖ ≤ τ/(12c)`), `e^{v}` (`v = O(τ²)`), `W = warpAmpScal`
(`τ^{1/2} W = π²/12 + O(τ²)`) and `1 - L₁ φ_kill/m` (`= 1 + O(τ²)`: `|L₁| ≲ c^{-1/2}`, `φ_kill ≲ (τ/a)^8`,
`m ≳ τ²`, `a = c^{-1/12}`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- `|L₁ φ_kill(iτ; c^{-1/12}) / m(τ)| ≤ K τ²` for `0 < τ ≤ c^{-1/2}`, `|L₁| ≤ 3 c^{-1/2}`, `c ≥ 64`. -/
lemma farEnd_facK (_kind : StripKernelChoice) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c L1 τ : ℝ}, 64 ≤ c → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
    ‖(L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)‖ ≤ K * τ ^ 2 := by
  obtain ⟨Cpk, hCpk, hpk⟩ : ∃ C ≥ (0 : ℝ), ∀ {a : ℝ} {z : ℂ}, 0 < a → 0 ≤ z.re →
      ‖FctPhiKill.phiKill a z‖ ≤ C * min ((‖z‖ / a) ^ 8) 1 := (FctPhiKill.fct_phikill).2.2.2.2.2.1
  obtain ⟨m₀, B₀, hm₀, -, hmQ⟩ := mQ_bounds
  refine ⟨3 * Cpk / m₀, by positivity, fun {c L1 τ} hc hL1 hτ hτc => ?_⟩
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have ha : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hτ18 : τ ≤ 1 / 8 := by
    have h1 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 := by
      have : (c ^ (-(1 / 2 : ℝ))) = (c ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
      rw [this]
      have h64 : (8 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        have : (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
        exact Real.rpow_le_rpow (by norm_num) hc (by norm_num)
      calc (c ^ (1 / 2 : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h64
        _ = 1 / 8 := by norm_num
    linarith only [hτc, h1]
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
  have hτ4 : τ ^ 4 ≤ c ^ (-(2 : ℝ)) := by
    have : τ ^ 4 ≤ (c ^ (-(1 / 2 : ℝ))) ^ 4 := pow_le_pow_left₀ hτ.le hτc 4
    refine this.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hcc : c ^ (-(1 / 2 : ℝ)) * c ^ (2 / 3 : ℝ) * c ^ (-(2 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  -- `|L₁| ‖φ‖ ≤ 3 C c^{-1/2} c^{2/3} τ^8 ≤ 3 C τ⁴`
  have hnum : |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖ ≤ 3 * Cpk * τ ^ 4 := by
    have h8 : (τ / c ^ (-(1 / 12 : ℝ))) ^ 8 = τ ^ 8 * c ^ (2 / 3 : ℝ) := by
      rw [div_pow, ha8, Real.rpow_neg hc0.le, div_inv_eq_mul]
    rw [h8] at hpk8
    calc |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖
        ≤ (3 * c ^ (-(1 / 2 : ℝ))) * (Cpk * (τ ^ 8 * c ^ (2 / 3 : ℝ))) :=
          mul_le_mul hL1 hpk8 (norm_nonneg _) (by positivity)
      _ = 3 * Cpk * τ ^ 4 * (c ^ (-(1 / 2 : ℝ)) * c ^ (2 / 3 : ℝ) * τ ^ 4) := by ring
      _ ≤ 3 * Cpk * τ ^ 4 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc c ^ (-(1 / 2 : ℝ)) * c ^ (2 / 3 : ℝ) * τ ^ 4 ≤ c ^ (-(1 / 2 : ℝ)) * c ^ (2 / 3 : ℝ) * c ^ (-(2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hτ4 (by positivity)
            _ ≤ 1 := hcc
      _ = 3 * Cpk * τ ^ 4 := mul_one _
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hmpos.le]
  rw [div_le_iff₀ hmpos]
  calc |L1| * ‖FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I)‖ ≤ 3 * Cpk * τ ^ 4 := hnum
    _ = 3 * Cpk / m₀ * τ ^ 2 * (m₀ * τ ^ 2) := by field_simp
    _ ≤ 3 * Cpk / m₀ * τ ^ 2 * uctM τ := mul_le_mul_of_nonneg_left hmτ (by positivity)


/-- Endpoint expansion of the edge amplitude `a = concreteEdgeAmpK kind K4 c L₁ α` for `0 < τ ≤ c^{-1/2}`. -/
lemma farEnd_ampK (kind : StripKernelChoice) : ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {K4 c L1 α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
      ‖concreteEdgeAmpK kind K4 c L1 α τ‖ ≤ τ ^ (-(1 / 2 : ℝ)) * C ∧
      ‖concreteEdgeAmpK kind K4 c L1 α τ - (((π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (C * (τ / c + τ ^ 2)) := by
  obtain ⟨Kf, hKf0, hKf⟩ := farEnd_facK kind
  obtain ⟨M, hM0, hM⟩ := farEnd_vThetaK kind
  obtain ⟨Mw, hMw0, hMw⟩ := farEnd_WK kind
  refine ⟨(π ^ 2 / 12 + Mw) * (12 * (1 + 4 * M + 2 * Kf)) + Mw + 1 + Kf + M, max 100 (2 * M + 2 * Kf + 2),
    by positivity, (by norm_num : (64 : ℝ) ≤ 100).trans (le_max_left _ _), ?_⟩
  intro K4 c L1 α hK4 hc hτD hK4τ hL1 hα τ hτ hτc
  have hc100 : 100 ≤ c := (le_max_left _ _).trans hc
  have hc64 : 64 ≤ c := by linarith only [hc100]
  have hcM : 2 * M + 2 * Kf + 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  have hτ₁ : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hτc2 : c ^ (-(1 / 2 : ℝ)) = (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁1 : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hτ₁τ : τ ≤ c ^ (-(1 / 4 : ℝ)) := by
    refine hτc.trans ?_
    rw [hτc2]
    calc (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ c ^ (-(1 / 4 : ℝ)) * 1 := by
          rw [_root_.sq]; exact mul_le_mul_of_nonneg_left hτ₁1 hτ₁.le
      _ = _ := mul_one _
  have hcinv : c⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hc64
  have hτ18 : τ < 1 / 8 := by
    have h1 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 10 := by
      have : (c ^ (-(1 / 2 : ℝ))) = (c ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
      rw [this]
      have h64 : (10 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        have : (10 : ℝ) = (100 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
        exact Real.rpow_le_rpow (by norm_num) hc100 (by norm_num)
      calc (c ^ (1 / 2 : ℝ))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h64
        _ = 1 / 10 := by norm_num
    linarith only [hτc, h1]
  -- `τ² ≤ 1/c`
  have hτsq : τ ^ 2 ≤ c⁻¹ := by
    have : τ ^ 2 ≤ (c ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ hτ.le hτc 2
    refine this.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
  have hτ1 : τ ≤ 1 := by linarith only [hτ18]
  -- the pieces
  obtain ⟨hv, -⟩ := hM hK4 hc0 hτD hK4τ hα τ hτ.le hτ₁τ
  have hB := farEnd_binet hc0 hτ.le
  set v := vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) with hvdef
  set E : ℂ := FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)) + (v τ : ℂ) with hE
  have hEn : ‖E‖ ≤ τ / (12 * c) + M * τ ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add hB ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hv
  have hMτ : M * τ ^ 2 ≤ 1 / 2 := by
    have : M * τ ^ 2 ≤ M * c⁻¹ := mul_le_mul_of_nonneg_left hτsq hM0
    have h2 : M * c⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc0]; nlinarith only [hcM, hKf0, hM0]
    linarith only [this, h2]
  have hτ12c : τ / (12 * c) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hτ1, hc64]
  have hE1 : ‖E‖ ≤ 1 := by linarith only [hEn, hMτ, hτ12c]
  have hexp1 : ‖Complex.exp E - 1‖ ≤ 2 * ‖E‖ := Complex.norm_exp_sub_one_le hE1
  have hexpn : ‖Complex.exp E‖ ≤ 3 := by
    have := norm_sub_norm_le (Complex.exp E) 1
    have h3 : ‖Complex.exp E‖ - ‖(1 : ℂ)‖ ≤ ‖Complex.exp E - 1‖ := this
    rw [norm_one] at h3; linarith only [h3, hexp1, hE1]
  -- the factor `F = 1 - L₁ φ_kill/m`
  set F : ℂ := (1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ) with hF
  have hF1 : ‖F - 1‖ ≤ Kf * τ ^ 2 := by
    have : F - 1 = -((L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)) := by
      rw [hF]; ring
    rw [this, norm_neg]; exact hKf hc64 hL1 hτ hτc
  have hKτ : Kf * τ ^ 2 ≤ 1 / 2 := by
    have : Kf * τ ^ 2 ≤ Kf * c⁻¹ := mul_le_mul_of_nonneg_left hτsq hKf0
    have h2 : Kf * c⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc0]; nlinarith only [hcM, hKf0, hM0]
    linarith only [this, h2]
  have hFn : ‖F‖ ≤ 2 := by
    have h3 := norm_sub_norm_le F 1
    rw [norm_one] at h3; linarith only [h3, hF1, hKτ]
  -- `W`
  have hq : 0 < τ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have hqq : τ ^ (-(1 / 2 : ℝ)) * τ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hτ]; norm_num
  have hW := hMw τ hτ hτ18
  set Wn := warpAmpScalK kind τ with hWn
  set q := τ ^ (-(1 / 2 : ℝ)) with hqdef
  set g := τ ^ (1 / 2 : ℝ) * Wn with hg
  have hWq : Wn = q * g := by rw [hg, ← mul_assoc, hqq, one_mul]
  have hW0q : (π ^ 2 / 12) * q = q * (π ^ 2 / 12) := mul_comm _ _
  have hWdiff : |Wn - (π ^ 2 / 12) * q| ≤ q * (Mw * τ ^ 2) := by
    have : Wn - (π ^ 2 / 12) * q = q * (g - π ^ 2 / 12) := by rw [hWq]; ring
    rw [this, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left hW hq.le
  have hWnn : 0 ≤ Wn := by
    rw [hWn]; unfold warpAmpScalK
    have := uctM_pos hτ
    positivity
  have hWle : Wn ≤ q * (π ^ 2 / 12 + Mw) := by
    have h1 : g ≤ π ^ 2 / 12 + Mw * τ ^ 2 := by linarith only [(abs_le.mp hW).2]
    have h2 : Mw * τ ^ 2 ≤ Mw := by
      have : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
      nlinarith only [this, hMw0]
    rw [hWq]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hq.le
  -- the amplitude
  have ha_eq : concreteEdgeAmpK kind K4 c L1 α τ = Complex.exp E * ((Wn : ℝ) : ℂ) * F := rfl
  set S : ℝ := π ^ 2 / 12 + Mw with hS
  have hS0 : 0 ≤ S := by positivity
  have hnorm_a : ‖concreteEdgeAmpK kind K4 c L1 α τ‖ ≤ q * (6 * S) := by
    rw [ha_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hWnn]
    calc ‖Complex.exp E‖ * Wn * ‖F‖ ≤ 3 * (q * S) * 2 :=
          mul_le_mul (mul_le_mul hexpn hWle hWnn (by norm_num)) hFn (norm_nonneg _) (by positivity)
      _ = q * (6 * S) := by ring
  have hdiff : ‖concreteEdgeAmpK kind K4 c L1 α τ - (((π ^ 2 / 12) * q : ℝ) : ℂ)‖ ≤
      q * (S * (τ / (3 * c) + (4 * M + Kf) * τ ^ 2) + Mw * τ ^ 2) := by
    have hsplit : concreteEdgeAmpK kind K4 c L1 α τ - (((π ^ 2 / 12) * q : ℝ) : ℂ) =
        (Complex.exp E * F - 1) * ((Wn : ℝ) : ℂ) + (((Wn - (π ^ 2 / 12) * q : ℝ)) : ℂ) := by
      rw [ha_eq]; push_cast; ring
    have hEF : ‖Complex.exp E * F - 1‖ ≤ τ / (3 * c) + (4 * M + Kf) * τ ^ 2 := by
      have e1 : Complex.exp E * F - 1 = (Complex.exp E - 1) * F + (F - 1) := by ring
      rw [e1]
      calc ‖(Complex.exp E - 1) * F + (F - 1)‖ ≤ ‖Complex.exp E - 1‖ * ‖F‖ + ‖F - 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ (2 * ‖E‖) * 2 + Kf * τ ^ 2 :=
            add_le_add (mul_le_mul hexp1 hFn (norm_nonneg _) (by positivity)) hF1
        _ ≤ (2 * (τ / (12 * c) + M * τ ^ 2)) * 2 + Kf * τ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hEn (by norm_num : (0 : ℝ) ≤ 2)
            nlinarith only [this]
        _ = τ / (3 * c) + (4 * M + Kf) * τ ^ 2 := by field_simp; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hWnn, Complex.norm_real, Real.norm_eq_abs]
    have hX : 0 ≤ τ / (3 * c) + (4 * M + Kf) * τ ^ 2 := by positivity
    calc ‖Complex.exp E * F - 1‖ * Wn + |Wn - (π ^ 2 / 12) * q| ≤
          (τ / (3 * c) + (4 * M + Kf) * τ ^ 2) * (q * S) + q * (Mw * τ ^ 2) :=
          add_le_add (mul_le_mul hEF hWle hWnn hX) hWdiff
      _ = q * (S * (τ / (3 * c) + (4 * M + Kf) * τ ^ 2) + Mw * τ ^ 2) := by ring
  refine ⟨?_, ?_⟩
  · refine hnorm_a.trans ?_
    apply mul_le_mul_of_nonneg_left _ hq.le
    have : 0 ≤ S * (12 * (1 + 4 * M + 2 * Kf)) := by positivity
    nlinarith only [this, hS0, hMw0, hKf0, hM0, hS]
  · refine hdiff.trans ?_
    apply mul_le_mul_of_nonneg_left _ hq.le
    have hA : S / 3 ≤ S * (12 * (1 + 4 * M + 2 * Kf)) + Mw + 1 + Kf + M := by
      nlinarith only [hS0, hMw0, hKf0, hM0, mul_nonneg hS0 (by positivity : (0 : ℝ) ≤ 4 * M + 2 * Kf)]
    have hB : S * (4 * M + Kf) + Mw ≤ S * (12 * (1 + 4 * M + 2 * Kf)) + Mw + 1 + Kf + M := by
      nlinarith only [hS0, hMw0, hKf0, hM0, mul_nonneg hS0 (by positivity : (0 : ℝ) ≤ 4 * M + 2 * Kf)]
    have hτc0 : 0 ≤ τ / c := by positivity
    have hτ20 : 0 ≤ τ ^ 2 := sq_nonneg τ
    have e1 : S * (τ / (3 * c)) = S / 3 * (τ / c) := by field_simp
    calc S * (τ / (3 * c) + (4 * M + Kf) * τ ^ 2) + Mw * τ ^ 2 =
          S / 3 * (τ / c) + (S * (4 * M + Kf) + Mw) * τ ^ 2 := by rw [mul_add, e1]; ring
      _ ≤ (S * (12 * (1 + 4 * M + 2 * Kf)) + Mw + 1 + Kf + M) * (τ / c) +
          (S * (12 * (1 + 4 * M + 2 * Kf)) + Mw + 1 + Kf + M) * τ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hA hτc0) (mul_le_mul_of_nonneg_right hB hτ20)
      _ = _ := by ring



/-- `|L₁ φ_kill(iτ; c^{-1/12}) / m(τ)| ≤ K τ²` for `0 < τ ≤ c^{-1/2}`, `|L₁| ≤ 3 c^{-1/2}`, `c ≥ 64`. -/
lemma farEnd_fac : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c L1 τ : ℝ}, 64 ≤ c → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
    ‖(L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((τ : ℂ) * Complex.I) / (uctM τ : ℂ)‖ ≤ K * τ ^ 2 :=
  farEnd_facK StripKernelChoice.star 


/-- Endpoint expansion of the edge amplitude `a = concreteEdgeAmp K4 c L₁ α` for `0 < τ ≤ c^{-1/2}`. -/
lemma farEnd_amp : ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {K4 c L1 α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
    |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
      ‖concreteEdgeAmp K4 c L1 α τ‖ ≤ τ ^ (-(1 / 2 : ℝ)) * C ∧
      ‖concreteEdgeAmp K4 c L1 α τ - (((π ^ 2 / 12) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (C * (τ / c + τ ^ 2)) :=
  farEnd_ampK StripKernelChoice.star 

end FormalResearch.SignUncertainty
