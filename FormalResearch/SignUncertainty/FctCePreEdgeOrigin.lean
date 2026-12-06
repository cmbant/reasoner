/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCePreEdgeOriginAux
public import FormalResearch.SignUncertainty.TwoEdgeOriginHelpers

/-!
# Pre-edge positivity of `ĥ_c` on the compact origin interval `[0, Δ₁]` (`fct:ce-preedge` Step 2)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.9 (`fct:ce-preedge`),
Step 2 (compact origin interval `Δ ∈ [0, Δ₁]`, via Lemma `uct:gen-preedge` (2)).

Main result:
* `fct_ce_preedge_origin_pos`: for any `Δ₁ ≥ 1`, `IsCutoff χ`, `K₄ ≥ 1`, `h : FctWarpSolveStmtK .ce K4`,
  `Kfl > 0`, `K0, K1, K2, K3, Kd ≥ 0`, there exists `c₀ ≥ 64` such that for all `c ≥ c₀`,
  `d ∈ [0, Kd c^{-13/12}]`, and `Δ ∈ [0, Δ₁]`, `0 < admissF c (ceWhat ...) Δ` and
  `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Elementary bound `u^{3/2} ≤ u^{1/2} + u^2` and `u ≤ u^{1/2} + u^2` for `u ≥ 0`. -/
private lemma rpow_three_halves_and_self_le {u : ℝ} (hu : 0 ≤ u) :
    u ^ (3 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) + u ^ 2 ∧ u ≤ u ^ (1 / 2 : ℝ) + u ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · rcases le_or_gt u 1 with h1 | h1
    · have h32 : u ^ (3 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num)
      have h10 : u ≤ u ^ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact ⟨by linarith only [h32, sq_nonneg u], by linarith only [h10, sq_nonneg u]⟩
    · have h32 : u ^ (3 / 2 : ℝ) ≤ u ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (3 / 2 : ℝ) ≤ 2)
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      have h10 : u ≤ u ^ 2 := by nlinarith only [h1]
      exact ⟨by linarith only [h32, Real.rpow_nonneg hu (1 / 2 : ℝ)],
        by linarith only [h10, Real.rpow_nonneg hu (1 / 2 : ℝ)]⟩

/-- Elementary helper `a * c^p * exp(-κ * c^q) ≤ η` for large `c`. -/
private lemma origin_exp_crush_le {p q κ η : ℝ} (hq : 0 < q) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c → c ^ p * Real.exp (-(κ * c ^ q)) ≤ η := by
  set N : ℕ := Nat.ceil (max 0 (p + 1) / q) + 1
  have hNq : p + 1 ≤ (N : ℝ) * q := by
    have h1 : max 0 (p + 1) / q ≤ (N : ℝ) := by
      have := Nat.le_ceil (max 0 (p + 1) / q)
      dsimp only [N]; push_cast; linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right h1 hq.le
    rw [div_mul_cancel₀ _ hq.ne'] at h2
    exact (le_max_right 0 (p + 1)).trans h2
  have hdiff : 1 ≤ (N : ℝ) * q - p := by linarith only [hNq]
  set C_f : ℝ := (Nat.factorial N : ℝ) / κ ^ N
  have hCf0 : 0 < C_f := by positivity
  obtain ⟨c1, hc1, hrpow⟩ := FctSym.exists_rpow_neg_le (p := (N : ℝ) * q - p) (η := η / C_f)
    (by linarith only [hdiff]) (div_pos hη hCf0)
  refine ⟨max c1 1, le_max_right _ _, fun {c} hc => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith only [(le_max_right c1 1).trans hc]
  have hfac : (κ * c ^ q) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (κ * c ^ q) :=
    Real.pow_div_factorial_le_exp (κ * c ^ q) (by positivity) N
  have hexp_le : Real.exp (-(κ * c ^ q)) ≤ C_f * c ^ (-((N : ℝ) * q)) := by
    have h1 := mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(κ * c ^ q))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    rw [mul_pow, ← Real.rpow_natCast (c ^ q) N, ← Real.rpow_mul hc0.le, mul_comm q (N : ℝ)] at h1
    have h2 : κ ^ N * c ^ ((N : ℝ) * q) * Real.exp (-(κ * c ^ q)) ≤ (Nat.factorial N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h1; exact h1
    have hdiv : C_f * c ^ (-((N : ℝ) * q)) = (Nat.factorial N : ℝ) / (κ ^ N * c ^ ((N : ℝ) * q)) := by
      rw [show C_f = (Nat.factorial N : ℝ) / κ ^ N from rfl, Real.rpow_neg hc0.le]; field_simp
    rw [hdiv, le_div_iff₀ (by positivity)]
    linarith only [h2]
  have hpow : c ^ p * c ^ (-((N : ℝ) * q)) = c ^ (-((N : ℝ) * q - p)) := by
    rw [← Real.rpow_add hc0]; congr 1; ring
  calc c ^ p * Real.exp (-(κ * c ^ q))
      ≤ c ^ p * (C_f * c ^ (-((N : ℝ) * q))) := mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hc0.le _)
    _ = C_f * (c ^ p * c ^ (-((N : ℝ) * q))) := by ring
    _ = C_f * c ^ (-((N : ℝ) * q - p)) := by rw [hpow]
    _ ≤ C_f * (η / C_f) := mul_le_mul_of_nonneg_left (hrpow c hc1') hCf0.le
    _ = η := mul_div_cancel₀ η hCf0.ne'

/-- Pointwise bound on `R_lo(y)` for `0 < |y| ≤ T_y` in Step 2 of `fct:ce-preedge`. -/
private lemma cePreEdge_origin_Rlo_pt_bound
    {c Δ d C_H C_W C_1rem C_3'' C_fl_var C_5 C_lo K0 K2 Kd C_lead : ℝ}
    {W T1 T3m T3p T2 T4p T4m T5 : ℂ → ℂ} {y : ℝ}
    (hc1 : 1 ≤ c) (_hd0 : 0 ≤ d) (hd_hi : d ≤ Kd * c ^ (-(13 / 12 : ℝ)))
    (hΔ_pos : 0 < Δ) (hK0 : 0 ≤ K0) (hK2 : 0 ≤ K2) (hKd : 0 ≤ Kd)
    (hCH : 0 < C_H) (hCW : 0 < C_W) (hC1rem : 0 < C_1rem) (hC3'' : 0 ≤ C_3'')
    (hCfl_v : 0 < C_fl_var) (hC5 : 0 < C_5)
    (hClo_ge : 2 * C_H * C_W + 2 * C_1rem + 1 + C_3'' + (K2 + K0) * C_fl_var + 2 * Kd * C_5 ≤ C_lo)
    (hW_split : ∀ ζ : ℂ, ζ.re ≤ 1 → W ζ = T1 ζ + T3m ζ + T4p ζ + T2 ζ - T3p ζ - T4m ζ + T5 ζ)
    (hT1_one : T1 1 = 0)
    (hE_bd : ‖ceOriginE c ((y : ℂ) * Complex.I) - 1‖ ≤ 2 * C_H * |y| ^ 2 / c)
    (hW_bd : ‖W (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_W)
    (hT1_bd : ‖T1 (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
      ((C_lead : ℝ) : ℂ) * ((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ ≤
      C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)))
    (hT4p_bd : ‖T4p (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T4p 1‖ ≤ K2 * C_fl_var * (|y| / c))
    (hT2_bd : ‖T2 (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T2 1‖ ≤ c⁻¹ * |y|)
    (hT3p_bd : ‖T3p (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3p 1‖ ≤ C_3'' * c ^ (-(13 / 12 : ℝ)) * |y|)
    (hT4m_bd : ‖T4m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T4m 1‖ ≤
      K0 * c ^ (-(4 / 3 : ℝ)) * (C_fl_var * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)))
    (hT5_bd : ‖T5 (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T5 1‖ ≤
      d * (C_5 * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) + c⁻¹ * |y|))) :
    ‖ceOriginG c W y * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      ((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
          ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)))‖ ≤
      ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ * ((C_lo * c⁻¹) * (|y| ^ (1 / 2 : ℝ) + |y| ^ 2)) := by
  have hc0 : 0 < c := by linarith only [hc1]
  set ζ : ℂ := 1 - ((y : ℂ) * Complex.I) / (c : ℂ)
  have hnorm4 : ‖(4 : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
  have hnormΔ : ‖(Δ : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hΔ_pos]; simp
  unfold ceOriginG
  have hfac : (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (ceOriginE c ((y : ℂ) * Complex.I) * W ζ - W 1) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (T3m ζ - T3m 1) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      ((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
          ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) =
      ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) *
      ((ceOriginE c ((y : ℂ) * Complex.I) - 1) * W ζ +
        (T1 ζ - ((C_lead : ℝ) : ℂ) * ((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) +
        (T4p ζ - T4p 1) + (T2 ζ - T2 1) - (T3p ζ - T3p 1) - (T4m ζ - T4m 1) + (T5 ζ - T5 1)) := by
    rw [hW_split ζ (by simp [ζ]), hW_split 1 (by simp), hT1_one]
    push_cast; ring
  rw [hfac, norm_mul, norm_mul, norm_mul, hnorm4, one_mul, hnormΔ, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have htri7 : ∀ a1 a2 a3 a4 a5 a6 a7 : ℂ,
      ‖a1 + a2 + a3 + a4 - a5 - a6 + a7‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := by
    intro a1 a2 a3 a4 a5 a6 a7
    have h1 := norm_add_le (a1 + a2 + a3 + a4 - a5 - a6) a7
    have h2 := norm_sub_le (a1 + a2 + a3 + a4 - a5) a6
    have h3 := norm_sub_le (a1 + a2 + a3 + a4) a5
    have h4 := norm_add_le (a1 + a2 + a3) a4
    have h5 := norm_add_le (a1 + a2) a3
    have h6 := norm_add_le a1 a2
    linarith only [h1, h2, h3, h4, h5, h6]
  obtain ⟨hy32, hy1⟩ := rpow_three_halves_and_self_le (abs_nonneg y)
  set U_y : ℝ := |y| ^ (1 / 2 : ℝ) + |y| ^ 2
  have hUy_nn : 0 ≤ U_y := by dsimp only [U_y]; positivity
  have hbE : ‖(ceOriginE c ((y : ℂ) * Complex.I) - 1) * W ζ‖ ≤ (2 * C_H * C_W) * c⁻¹ * U_y := by
    rw [norm_mul]
    calc ‖ceOriginE c ((y : ℂ) * Complex.I) - 1‖ * ‖W ζ‖
        ≤ (2 * C_H * |y| ^ 2 / c) * C_W := mul_le_mul hE_bd hW_bd (norm_nonneg _) (by positivity)
      _ = (2 * C_H * C_W) * c⁻¹ * |y| ^ 2 := by rw [div_eq_mul_inv]; ring
      _ ≤ (2 * C_H * C_W) * c⁻¹ * U_y := by gcongr; dsimp only [U_y]; linarith only [Real.rpow_nonneg (abs_nonneg y) (1 / 2 : ℝ)]
  have hb1 : ‖T1 ζ - ((C_lead : ℝ) : ℂ) * ((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ ≤
      (2 * C_1rem) * c⁻¹ * U_y := by
    calc ‖T1 ζ - _‖ ≤ C_1rem * c⁻¹ * (|y| ^ (1 / 2 : ℝ) + |y| ^ (3 / 2 : ℝ)) := hT1_bd
      _ ≤ C_1rem * c⁻¹ * (2 * U_y) := by gcongr; dsimp only [U_y]; linarith only [hy32, sq_nonneg |y|]
      _ = (2 * C_1rem) * c⁻¹ * U_y := by ring
  have hb4p : ‖T4p ζ - T4p 1‖ ≤ (K2 * C_fl_var) * c⁻¹ * U_y := by
    calc ‖T4p ζ - T4p 1‖ ≤ K2 * C_fl_var * (|y| / c) := hT4p_bd
      _ = (K2 * C_fl_var) * c⁻¹ * |y| := by rw [div_eq_mul_inv]; ring
      _ ≤ (K2 * C_fl_var) * c⁻¹ * U_y := by gcongr
  have hb2 : ‖T2 ζ - T2 1‖ ≤ 1 * c⁻¹ * U_y := by
    calc ‖T2 ζ - T2 1‖ ≤ c⁻¹ * |y| := hT2_bd
      _ ≤ 1 * c⁻¹ * U_y := by rw [one_mul]; gcongr
  have hb3p : ‖T3p ζ - T3p 1‖ ≤ C_3'' * c⁻¹ * U_y := by
    have hc13 : c ^ (-(13 / 12 : ℝ)) ≤ c⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc ‖T3p ζ - T3p 1‖ ≤ C_3'' * c ^ (-(13 / 12 : ℝ)) * |y| := hT3p_bd
      _ ≤ C_3'' * c⁻¹ * U_y := by gcongr
  have hb4m : ‖T4m ζ - T4m 1‖ ≤ (K0 * C_fl_var) * c⁻¹ * U_y := by
    have hc53 : c ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) ≤ c⁻¹ := by
      rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc ‖T4m ζ - T4m 1‖
        ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (C_fl_var * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)) := hT4m_bd
      _ = (K0 * C_fl_var) * (c ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) * |y| ^ (1 / 2 : ℝ) := by ring
      _ ≤ (K0 * C_fl_var) * c⁻¹ * U_y := by
          gcongr; dsimp only [U_y]; linarith only [sq_nonneg |y|]
  have hb5 : ‖T5 ζ - T5 1‖ ≤ (2 * Kd * C_5) * c⁻¹ * U_y := by
    have hc13 : c ^ (-(13 / 12 : ℝ)) ≤ c⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hc13' : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hcinv : c⁻¹ ≤ 1 := by rw [← one_div, div_le_one hc0]; linarith only [hc1]
    calc ‖T5 ζ - T5 1‖
        ≤ d * (C_5 * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) + c⁻¹ * |y|)) := hT5_bd
      _ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (C_5 * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) + c⁻¹ * |y|)) :=
          mul_le_mul_of_nonneg_right hd_hi (by positivity)
      _ ≤ (Kd * c⁻¹) * (C_5 * (1 * |y| ^ (1 / 2 : ℝ) + 1 * |y|)) := by gcongr
      _ ≤ (Kd * C_5) * c⁻¹ * (2 * U_y) := by
          have hle : 1 * |y| ^ (1 / 2 : ℝ) + 1 * |y| ≤ 2 * U_y := by dsimp only [U_y]; linarith only [hy1, sq_nonneg |y|]
          have := mul_le_mul_of_nonneg_left hle (show 0 ≤ Kd * C_5 * c⁻¹ by positivity)
          linarith only [this]
      _ = (2 * Kd * C_5) * c⁻¹ * U_y := by ring
  refine (htri7 _ _ _ _ _ _ _).trans ?_
  have heq : (2 * C_H * C_W) * c⁻¹ * U_y + (2 * C_1rem) * c⁻¹ * U_y + (K2 * C_fl_var) * c⁻¹ * U_y +
      1 * c⁻¹ * U_y + C_3'' * c⁻¹ * U_y + (K0 * C_fl_var) * c⁻¹ * U_y + (2 * Kd * C_5) * c⁻¹ * U_y =
      (2 * C_H * C_W + 2 * C_1rem + 1 + C_3'' + (K2 + K0) * C_fl_var + 2 * Kd * C_5) * c⁻¹ * U_y := by ring
  have hsum : (2 * C_H * C_W + 2 * C_1rem + 1 + C_3'' + (K2 + K0) * C_fl_var + 2 * Kd * C_5) * c⁻¹ * U_y ≤
      (C_lo * c⁻¹) * U_y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClo_ge (inv_nonneg.mpr hc0.le)) hUy_nn
  linarith only [hbE, hb1, hb4p, hb2, hb3p, hb4m, hb5, heq, hsum]

/-- Pointwise bound on `R_hi(y)` for `T_y < |y|` in Step 2 of `fct:ce-preedge`. -/
private lemma cePreEdge_origin_Rhi_pt_bound
    {c Δ C_W C_3m C_J C_lead C_lead_max y : ℝ} {W T3m : ℂ → ℂ}
    (hc1 : 1 ≤ c) (hΔ_pos : 0 < Δ) (hC3m : 0 < C_3m) (hClead_ub : C_lead ≤ C_lead_max)
    (hClead_pos : 0 < C_lead) (hCJ_def : C_W + 2 * C_3m ≤ C_J) (hy_ne : y ≠ 0)
    (hW_y : ‖W (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_W)
    (hW_1 : ‖W 1‖ ≤ C_W)
    (hT3m_1 : ‖T3m 1‖ ≤ C_3m)
    (hT3m_y : ‖T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_3m) :
    ‖ceOriginG c W y * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      ((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
          ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)))‖ ≤
      ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ *
        (Real.exp (c * hB (|y| / c)) * C_J + C_J + c ^ (-(1 / 3 : ℝ)) * C_lead_max * |y| ^ (1 / 2 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc1]
  have hnorm4 : ‖(4 : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
  have hnormΔ : ‖(Δ : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hΔ_pos]; simp
  unfold ceOriginG
  have hfac : (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (ceOriginE c ((y : ℂ) * Complex.I) * W (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - W 1) *
        (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) -
      ((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
          ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) =
      ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
        (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) *
      (ceOriginE c ((y : ℂ) * Complex.I) * W (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
        (W 1 + T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) -
        ((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) := by ring
  rw [hfac, norm_mul, norm_mul, norm_mul, hnorm4, one_mul, hnormΔ, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hE_norm : ‖ceOriginE c ((y : ℂ) * Complex.I)‖ = Real.exp (c * hB (|y| / c)) := by
    rw [norm_ceOriginE_imag hc0 y]
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
    · rw [abs_of_neg hy0, neg_div, hB_neg_even]
  have h1 : ‖ceOriginE c ((y : ℂ) * Complex.I) * W (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤
      Real.exp (c * hB (|y| / c)) * C_J := by
    rw [norm_mul, hE_norm]
    exact mul_le_mul_of_nonneg_left (hW_y.trans (by linarith only [hCJ_def, hC3m])) (Real.exp_pos _).le
  have h2 : ‖W 1 + T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1‖ ≤ C_J := by
    have ht := (norm_sub_le (W 1 + T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) (T3m 1)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [ht, hW_1, hT3m_y, hT3m_1, hCJ_def]
  have h3 : ‖((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ ≤
      c ^ (-(1 / 3 : ℝ)) * C_lead_max * |y| ^ (1 / 2 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hyI_ne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy_ne) Complex.I_ne_zero
    rw [Complex.norm_cpow_of_ne_zero hyI_ne]
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      zero_div, mul_zero, Real.exp_zero, div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    calc C_lead * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)
        ≤ C_lead_max * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) := by gcongr
      _ = c ^ (-(1 / 3 : ℝ)) * C_lead_max * |y| ^ (1 / 2 : ℝ) := by ring
  calc ‖ceOriginE c ((y : ℂ) * Complex.I) * W (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
          (W 1 + T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) -
          ((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖
      ≤ ‖ceOriginE c ((y : ℂ) * Complex.I) * W (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
          (W 1 + T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1)‖ +
        ‖((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (‖ceOriginE c ((y : ℂ) * Complex.I) * W (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ +
          ‖W 1 + T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1‖) +
        ‖((C_lead * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ Real.exp (c * hB (|y| / c)) * C_J + C_J + c ^ (-(1 / 3 : ℝ)) * C_lead_max * |y| ^ (1 / 2 : ℝ) := by
        linarith only [h1, h2, h3]

/-- **Step 2 of Proposition FCT.9 (`fct:ce-preedge`, compact origin interval `Δ ∈ [0, Δ₁]`):**
for any `Δ₁ ≥ 1`, `IsCutoff χ`, `K₄ ≥ 1`, `h : FctWarpSolveStmtK .ce K4`, `Kfl > 0`, and
`K0, K1, K2, K3, Kd ≥ 0`, there exists `c₀ ≥ 64` such that for all `c ≥ c₀`,
`d ∈ [0, Kd c^{-13/12}]`, and `Δ ∈ [0, Δ₁]`,
`0 < admissF c (ceWhat ...) Δ` and `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0`. -/
theorem fct_ce_preedge_origin_pos {Δ₁ : ℝ} (hΔ₁ : 1 ≤ Δ₁) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {Kfl K0 K1 K2 K3 Kd : ℝ} (hKfl : 0 < Kfl) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hKd : 0 ≤ Kd) :
    ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
      0 ≤ Δ → Δ ≤ Δ₁ →
      0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
      admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨C_H, c_E, hCH, _, hE_sub⟩ := ceOriginE_sub_one_bound
  obtain ⟨C_3m, c_3m, hC3m, _, hT3m⟩ := ceT3m_origin_exact_floor hχ hK4 h hK1
  obtain ⟨C_fl, C_fl_var, c_4, hCfl, hCfl_v, _, hT4⟩ := ceT4_origin_bounds hKfl
  obtain ⟨C_1g, c_1g, hC1g, _, hT1g⟩ := ceT1_origin_global_bound hK4 h
  obtain ⟨C_lead_max, C_1rem, c_1e, hClead, hC1rem, _, hT1e⟩ := ceT1_origin_leading_expansion hK4 h
  obtain ⟨C_2, κ_2, c_2, hC2, hκ2, _, hT2⟩ := cePreEdge_T2_bounds hχ hK4 h hK1 hK3
  obtain ⟨C_3, _, C_3'', _, c_3, hC3, _, hC3'', _, _, hT3⟩ := cePreEdge_T3_bounds hχ hK4 h hK1
  obtain ⟨C_5, hC5, hT5⟩ := cePreEdge_T5_bounds
  obtain ⟨CRu, hCRu, hR_unif⟩ := ceR_bound_unif
  obtain ⟨BT, hBT, hT_unif⟩ := ctTg1_bound
  obtain ⟨c_adm, _, hAdmc⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  -- Floor constant `b_fl > 0`
  have hIfl_pos : 0 < uctIfl 2 := by unfold uctIfl; exact mul_pos uctAlphaFl_pos (Real.rpow_pos_of_pos (by norm_num) _)
  set b_fl : ℝ := (3 / 1280 : ℝ) * uctIfl 2 * Real.exp (-(4 * Real.exp 2 * Δ₁))
  have hb_fl : 0 < b_fl := by positivity
  -- Global constants
  set C_W : ℝ := C_1g + C_3m + (K2 + K0) * C_fl + 1 + C_3 + Kd * (CRu * BT) + 1
  have hCW_pos : 0 < C_W := by positivity
  set C_J : ℝ := C_W + 2 * C_3m
  have hCJ_pos : 0 < C_J := by positivity
  set C_0err : ℝ := 1 + C_3 + (K2 + K0) * C_fl + Kd * ceK + 1
  have hC0err : 0 < C_0err := by have := ceK_pos; positivity
  set C_lo : ℝ := 2 * C_H * C_W + 2 * C_1rem + 1 + C_3'' + (K2 + K0) * C_fl_var + 2 * Kd * C_5 + 1
  have hClo : 0 < C_lo := by positivity
  -- Constants from `pe3_remainder_integral_bound` (with `C_err = 0`) and `gamma_weighted_lo_integral_bound`
  set K_tail : ℝ := 2 * (2 * 0 + 2 * Real.sqrt (3 * π) * 0 * (24 / (π / 4) ^ 4) * (4 / π) +
    Real.sqrt (3 * π) * C_J * (4 / π) +
    Real.sqrt (3 * π) * C_J * (1 / 3) * (32 / Real.log 2 ^ 2) +
    (2 / π) * Real.sqrt (3 * π) * (C_J + C_lead_max))
  have hKtail_nn : 0 ≤ K_tail := by dsimp only [K_tail]; positivity
  set K_lo : ℝ := 2 * (4 + 2 * Real.sqrt (3 * π) * 16 * (4 / π))
  have hKlo_pos : 0 < K_lo := by dsimp only [K_lo]; positivity
  -- Decay thresholds
  obtain ⟨c_e2a, _, hce2a⟩ := origin_exp_crush_le (p := 5 / 12) (q := 1 / 6) (κ := κ_2) (η := 1 / (C_2 + 1))
    (by norm_num) hκ2 (by positivity)
  obtain ⟨c_e2b, _, hce2b⟩ := origin_exp_crush_le (p := 17 / 12) (q := 1 / 2) (κ := κ_2) (η := 1 / (2 * C_2 + 1))
    (by norm_num) hκ2 (by positivity)
  obtain ⟨c_0e, _, hc0e⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := b_fl / (4 * C_0err)) (by norm_num) (by positivity)
  obtain ⟨c_tl, _, hctl⟩ := FctSym.exists_rpow_neg_le (p := 1 / 3) (η := b_fl / (4 * (K_tail / (2 * π) + 1))) (by norm_num) (by positivity)
  obtain ⟨c_lo, _, hclo⟩ := FctSym.exists_rpow_neg_le (p := 2 / 3) (η := b_fl / (4 * (K_lo * C_lo / (2 * π) + 1))) (by norm_num) (by positivity)
  obtain ⟨c_ty, _, hcty⟩ := FctSym.exists_rpow_neg_le (p := 5 / 12) (η := 1 / 8) (by norm_num) (by positivity)
  set c₀ : ℝ := max (max (max (max c_E c_3m) (max c_4 c_1g)) (max (max c_1e c_2) (max c_3 c_adm)))
    (max (max (max c_e2a c_e2b) (max c_0e c_tl)) (max (max c_lo c_ty) 1000))
  refine ⟨c₀, le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (by norm_num))),
    fun {c Δ d} hc hd0 hd_hi hΔ0 hΔ_le => ?_⟩
  have hcE' : c_E ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc3m' : c_3m ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc4' : c_4 ≤ c := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc1g' : c_1g ≤ c := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc1e' : c_1e ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc2' : c_2 ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hc3' : c_3 ≤ c := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcAdm' : c_adm ≤ c := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hce2a' : c_e2a ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hce2b' : c_e2b ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hc0e' : c_0e ≤ c := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hctl' : c_tl ≤ c := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc
  have hclo' : c_lo ≤ c := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hcty' : c_ty ≤ c := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc1000 : 1000 ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hc0 : 0 < c := by linarith only [hc1000]
  have hc1 : 1 ≤ c := by linarith only [hc1000]
  have hc2 : 2 ≤ c := by linarith only [hc1000]
  have hc4 : 4 ≤ c := by linarith only [hc1000]
  -- Pull all component facts at `c`
  obtain ⟨hadm, _⟩ := hAdmc K0 K2 d hKfl hK1 hcAdm'
  obtain ⟨hT3m1_im, hT3m1_lb, hT3m1_ub, hT3m_vert, hT3m_floor⟩ := hT3m hc3m'
  obtain ⟨hT4_glob, hT4p_var, hT4m_var⟩ := hT4 hc4'
  have hT1_glob := hT1g hc1g'
  obtain ⟨hClead_pos, hClead_ub, hT1_exp⟩ := hT1e hc1e'
  obtain ⟨hT2_glob, _, hT2_1, hT2_var⟩ := hT2 hc2'
  obtain ⟨_, _, hT3_eq, _, hT3p_glob, _, hT3p_1, hT3p_var⟩ := hT3 hc3'
  obtain ⟨_, _, hT5_1, hT5_var⟩ := hT5 hc2
  set W : ℂ → ℂ := ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d
  set B_neg := preEdgeNegPart (cePhysBump χ h c K1)
  set T3m : ℂ → ℂ := fun ζ => bumpDW c B_neg (1 - ζ)
  set T3p : ℂ → ℂ := fun ζ => bumpDW c (preEdgePosPart (cePhysBump χ h c K1)) (1 - ζ)
  set T2 : ℂ → ℂ := fun ζ => bumpDW c (ceHhatBump χ h K1 K3 c) ζ
  set T4p : ℂ → ℂ := fun ζ => ((K2 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ
  set T4m : ℂ → ℂ := fun ζ => ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflRefl Kfl c ζ
  set T5 : ℂ → ℂ := fun ζ => ((-d : ℝ) : ℂ) * ceWg1Hat (-1) c ζ
  have hW_split : ∀ ζ : ℂ, ζ.re ≤ 1 → W ζ = ceT1 h c ζ + T3m ζ + T4p ζ + T2 ζ - T3p ζ - T4m ζ + T5 ζ := fun ζ hζ => by
    dsimp only [W, T3m, T3p, T2, T4p, T4m, T5]
    rw [ceWhat_eq_sum]
    have h3 := hT3_eq ζ hζ
    have h1eq : -ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c (1 - ζ) = ceT1 h c ζ := rfl
    have hneg1 : ((-1 : ℝ) : ℂ) * bumpDW c (cePhysBump χ h c K1) (1 - ζ) = -bumpDW c (cePhysBump χ h c K1) (1 - ζ) := by
      push_cast; ring
    rw [h1eq, hneg1, h3]; push_cast; ring
  have hT1_one : ceT1 h c 1 = 0 := by
    unfold ceT1; rw [sub_self, ctWwarpK_ce_zero, neg_zero]
  -- Useful `T₂` crush bounds at `c`
  have hT2_crush1 : C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 6 : ℝ))) ≤ 1 := by
    have h1 := hce2a hce2a'
    calc C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 6 : ℝ)))
        = C_2 * (c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 6 : ℝ)))) := by ring
      _ ≤ C_2 * (1 / (C_2 + 1)) := mul_le_mul_of_nonneg_left h1 hC2
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith only [hC2])]; linarith only [hC2]
  have hT2_crush2 : 2 * C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ))) ≤ c⁻¹ := by
    have h1 := hce2b hce2b'
    have hpow : c ^ (5 / 12 : ℝ) = c ^ (17 / 12 : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
    calc 2 * C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ)))
        = (2 * C_2 * (c ^ (17 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ))))) * c⁻¹ := by rw [hpow]; ring
      _ ≤ (2 * C_2 * (1 / (2 * C_2 + 1))) * c⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (inv_nonneg.mpr hc0.le)
      _ ≤ 1 * c⁻¹ := mul_le_mul_of_nonneg_right
          (by rw [mul_one_div, div_le_one (by linarith only [hC2])]; linarith only [hC2]) (inv_nonneg.mpr hc0.le)
      _ = c⁻¹ := one_mul _
  -- Bound `‖W 1 - T3m 1‖ ≤ C_0err * c^{-7/12}`
  have hW1_err : ‖W 1 - T3m 1‖ ≤ C_0err * c ^ (-(7 / 12 : ℝ)) := by
    rw [hW_split 1 (by simp), hT1_one, zero_add]
    have hsub : T3m 1 + T4p 1 + T2 1 - T3p 1 - T4m 1 + T5 1 - T3m 1 =
        T4p 1 + T2 1 - T3p 1 - T4m 1 + T5 1 := by ring
    rw [hsub]
    have htri5 : ∀ a1 a2 a3 a4 a5 : ℂ, ‖a1 + a2 - a3 - a4 + a5‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ := by
      intro a1 a2 a3 a4 a5
      have h1 := norm_add_le (a1 + a2 - a3 - a4) a5
      have h2 := norm_sub_le (a1 + a2 - a3) a4
      have h3 := norm_sub_le (a1 + a2) a3
      have h4 := norm_add_le a1 a2
      linarith only [h1, h2, h3, h4]
    have h4p1 : ‖T4p 1‖ ≤ K2 * C_fl * c ^ (-(7 / 12 : ℝ)) := by
      dsimp only [T4p]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := (hT4_glob 0).1; simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero] at h1
      have hcp : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(7 / 12 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      calc K2 * c ^ (-(4 / 3 : ℝ)) * ‖ctWflMain Kfl c 1‖
          ≤ K2 * c ^ (-(7 / 12 : ℝ)) * C_fl := mul_le_mul (mul_le_mul_of_nonneg_left hcp hK2) h1 (norm_nonneg _) (by positivity)
        _ = K2 * C_fl * c ^ (-(7 / 12 : ℝ)) := by ring
    have h4m1 : ‖T4m 1‖ ≤ K0 * C_fl * c ^ (-(7 / 12 : ℝ)) := by
      dsimp only [T4m]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := (hT4_glob 0).2; simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero] at h1
      have hcp : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(7 / 12 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      calc K0 * c ^ (-(4 / 3 : ℝ)) * ‖ctWflRefl Kfl c 1‖
          ≤ K0 * c ^ (-(7 / 12 : ℝ)) * C_fl := mul_le_mul (mul_le_mul_of_nonneg_left hcp hK0) h1 (norm_nonneg _) (by positivity)
        _ = K0 * C_fl * c ^ (-(7 / 12 : ℝ)) := by ring
    have h21 : ‖T2 1‖ ≤ 1 * c ^ (-(7 / 12 : ℝ)) := by
      have hcp : c⁻¹ ≤ c ^ (-(7 / 12 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      calc ‖T2 1‖ ≤ C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ))) := hT2_1
        _ ≤ 2 * C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ))) := by
            have : 0 ≤ C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ))) := by positivity
            linarith only [this]
        _ ≤ c⁻¹ := hT2_crush2
        _ ≤ 1 * c ^ (-(7 / 12 : ℝ)) := by rw [one_mul]; exact hcp
    have h51 : ‖T5 1‖ ≤ Kd * ceK * c ^ (-(7 / 12 : ℝ)) := by
      dsimp only [T5]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hd0]
      have hcp : c ^ (-(13 / 12 : ℝ)) ≤ c ^ (-(7 / 12 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      calc d * ‖ceWg1Hat (-1) c 1‖ ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * ceK :=
            mul_le_mul hd_hi hT5_1 (norm_nonneg _) (by positivity)
        _ ≤ (Kd * c ^ (-(7 / 12 : ℝ))) * ceK := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp hKd) ceK_pos.le
        _ = Kd * ceK * c ^ (-(7 / 12 : ℝ)) := by ring
    refine (htri5 _ _ _ _ _).trans ?_
    have hsum : K2 * C_fl * c ^ (-(7 / 12 : ℝ)) + 1 * c ^ (-(7 / 12 : ℝ)) + C_3 * c ^ (-(7 / 12 : ℝ)) +
        K0 * C_fl * c ^ (-(7 / 12 : ℝ)) + Kd * ceK * c ^ (-(7 / 12 : ℝ)) ≤ C_0err * c ^ (-(7 / 12 : ℝ)) := by
      have heq : K2 * C_fl * c ^ (-(7 / 12 : ℝ)) + 1 * c ^ (-(7 / 12 : ℝ)) + C_3 * c ^ (-(7 / 12 : ℝ)) +
          K0 * C_fl * c ^ (-(7 / 12 : ℝ)) + Kd * ceK * c ^ (-(7 / 12 : ℝ)) =
          (1 + C_3 + (K2 + K0) * C_fl + Kd * ceK) * c ^ (-(7 / 12 : ℝ)) := by ring
      have hC0_le : 1 + C_3 + (K2 + K0) * C_fl + Kd * ceK ≤ C_0err := by dsimp only [C_0err]; linarith only []
      rw [heq]; exact mul_le_mul_of_nonneg_right hC0_le (Real.rpow_nonneg hc0.le _)
    linarith only [h4p1, h21, hT3p_1, h4m1, h51, hsum]
  have hW1_err_q : C_0err * c ^ (-(7 / 12 : ℝ)) ≤ (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := by
    have hpow : c ^ (-(7 / 12 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [hpow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hc0.le _)
    calc C_0err * c ^ (-(1 / 4 : ℝ)) ≤ C_0err * (b_fl / (4 * C_0err)) := mul_le_mul_of_nonneg_left (hc0e c hc0e') hC0err.le
      _ = b_fl / 4 := by field_simp [hC0err.ne']
  -- Handle `Δ = 0` directly (`admissF c W 0 = (W 1).re`)
  rcases hΔ0.eq_or_lt with rfl | hΔ_pos
  · have hW1_pos : 0 < (W 1).re := by
      have h1 : (T3m 1).re - ‖W 1 - T3m 1‖ ≤ (W 1).re := by
        have h := (Complex.abs_re_le_norm (W 1 - T3m 1))
        rw [Complex.sub_re] at h; linarith only [(abs_le.mp h).1]
      have hfl0 : b_fl * c ^ (-(1 / 3 : ℝ)) ≤ (T3m 1).re := by
        have hexp1 : Real.exp (-(4 * Real.exp 2 * Δ₁)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := Real.exp_pos 2; nlinarith only [this, hΔ₁])
        have h1' : b_fl ≤ (3 / 1280 : ℝ) * uctIfl 2 := by
          dsimp only [b_fl]; exact mul_le_of_le_one_right (by positivity) hexp1
        exact (mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hc0.le _)).trans hT3m1_lb
      have hc13_pos : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
      have hb_pos : 0 < (3 / 4 : ℝ) * b_fl * c ^ (-(1 / 3 : ℝ)) := by positivity
      linarith only [h1, hfl0, hW1_err, hW1_err_q, hb_pos]
    have hF0 : admissF c W 0 = (W 1).re := by simp [admissF]
    have hF0_neg : admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) 0 =
        -(W 1).re := by
      simp only [admissF, ite_true]
      show (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - 1)).re = -(W 1).re
      have heq : W 1 = -ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - 1) := rfl
      rw [heq, Complex.neg_re, neg_neg]
    exact ⟨by rw [hF0]; exact hW1_pos, by rw [hF0_neg]; linarith only [hW1_pos]⟩
  -- Now `0 < Δ ≤ Δ₁`: use `uct_gen_preedge_origin_of_holder`!
  obtain ⟨hG_int, _, hOrigin_rep, _⟩ := uct_gen_preedge_origin_of_holder hc2 (by norm_num : (0 : ℝ) < 1 / 2)
    hadm.toStripM1 hadm.holder1
  -- Global bound `‖W(1 - iy/c)‖ ≤ C_W` on ALL `y ∈ ℝ`
  have hW_glob : ∀ y : ℝ, ‖W (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_W := fun y => by
    set ζ : ℂ := 1 - ((y : ℂ) * Complex.I) / (c : ℂ)
    have hζ_re : ζ.re = 1 := by simp [ζ]
    rw [hW_split ζ (by linarith only [hζ_re])]
    have htri7 : ∀ a1 a2 a3 a4 a5 a6 a7 : ℂ,
        ‖a1 + a2 + a3 + a4 - a5 - a6 + a7‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := by
      intro a1 a2 a3 a4 a5 a6 a7
      have h1 := norm_add_le (a1 + a2 + a3 + a4 - a5 - a6) a7
      have h2 := norm_sub_le (a1 + a2 + a3 + a4 - a5) a6
      have h3 := norm_sub_le (a1 + a2 + a3 + a4) a5
      have h4 := norm_add_le (a1 + a2 + a3) a4
      have h5 := norm_add_le (a1 + a2) a3
      have h6 := norm_add_le a1 a2
      linarith only [h1, h2, h3, h4, h5, h6]
    have hb1 : ‖ceT1 h c ζ‖ ≤ C_1g := hT1_glob y
    have hb2 : ‖T3m ζ‖ ≤ C_3m := (hT3m_vert y).trans (hT3m1_ub.trans
      (mul_le_of_le_one_right hC3m.le (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))))
    have hb3 : ‖T4p ζ‖ ≤ K2 * C_fl := by
      dsimp only [T4p]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hc43 : c ^ (-(4 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      calc K2 * c ^ (-(4 / 3 : ℝ)) * ‖ctWflMain Kfl c ζ‖
          ≤ K2 * 1 * C_fl := mul_le_mul (mul_le_mul_of_nonneg_left hc43 hK2) (hT4_glob y).1 (norm_nonneg _) (by positivity)
        _ = K2 * C_fl := by ring
    have hb4 : ‖T2 ζ‖ ≤ 1 := by
      have hhalf : c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
          have : (2 : ℝ) = 8 ^ (1 / 3 : ℝ) := by rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this]; exact Real.rpow_le_rpow (by norm_num) (by linarith only [hc1000]) (by norm_num)
        rw [Real.rpow_neg hc0.le, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
      exact (hT2_glob hhalf (by rw [hζ_re]; norm_num)).trans hT2_crush1
    have hb5 : ‖T3p ζ‖ ≤ C_3 := by
      have h1 := hT3p_glob (r := 0) (ζ := ζ) le_rfl (by simp [ζ])
      simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at h1
      exact h1.trans (mul_le_of_le_one_right hC3 (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)))
    have hb6 : ‖T4m ζ‖ ≤ K0 * C_fl := by
      dsimp only [T4m]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hc43 : c ^ (-(4 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      calc K0 * c ^ (-(4 / 3 : ℝ)) * ‖ctWflRefl Kfl c ζ‖
          ≤ K0 * 1 * C_fl := mul_le_mul (mul_le_mul_of_nonneg_left hc43 hK0) (hT4_glob y).2 (norm_nonneg _) (by positivity)
        _ = K0 * C_fl := by ring
    have hb7 : ‖T5 ζ‖ ≤ Kd * (CRu * BT) := by
      dsimp only [T5]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hd0]
      have hwg1 : ‖ceWg1Hat (-1) c ζ‖ ≤ CRu * BT := by
        unfold ceWg1Hat
        rw [norm_neg, ctWg1K_ce_eq, norm_mul]
        have h1ζ_re : (1 - ζ).re = 0 := by simp [ζ]
        have hR : ‖ceR c (1 - ζ)‖ ≤ CRu := by
          have h1 := hR_unif hc0 (1 - ζ) (by rw [h1ζ_re]) (by rw [h1ζ_re]; norm_num)
          have h2 : (1 + |(1 - ζ).im|) ^ (-(2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (1 - ζ).im]) (by norm_num)
          exact h1.trans (mul_le_of_le_one_right hCRu h2)
        have hT : ‖ctTg1 ((seedScale c : ℂ) * (1 - ζ))‖ ≤ BT :=
          hT_unif ((seedScale c : ℂ) * (1 - ζ)) (by rw [Complex.re_ofReal_mul, h1ζ_re, mul_zero])
        exact (mul_le_mul hT hR (norm_nonneg _) hBT).trans_eq (mul_comm BT CRu)
      have hc13 : c ^ (-(13 / 12 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      calc d * ‖ceWg1Hat (-1) c ζ‖ ≤ (Kd * 1) * (CRu * BT) :=
            mul_le_mul (hd_hi.trans (mul_le_mul_of_nonneg_left hc13 hKd)) hwg1 (norm_nonneg _) (by positivity)
        _ = Kd * (CRu * BT) := by ring
    refine (htri7 _ _ _ _ _ _ _).trans ?_
    have hsum : C_1g + C_3m + K2 * C_fl + 1 + C_3 + K0 * C_fl + Kd * (CRu * BT) ≤ C_W := by
      dsimp only [C_W]; linarith only []
    linarith only [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hsum]
  -- Split `ceOriginG c W y * Δ^{-iy} = G_3(y) + G_1(y) + R(y)`
  set G_3 : ℝ → ℂ := fun y => (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
    (T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3m 1) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))
  set G_1 : ℝ → ℂ := fun y => ((ceT1LeadCoef h c * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
    ((4 : ℂ) ^ (-((y : ℂ) * Complex.I)) * Complex.Gamma ((y : ℂ) * Complex.I) *
      ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)))
  set R : ℝ → ℂ := fun y => ceOriginG c W y * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) - G_3 y - G_1 y
  have hnorm4 : ∀ y : ℝ, ‖(4 : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := fun y => by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
  have hnormΔ : ∀ y : ℝ, ‖(Δ : ℂ) ^ (-((y : ℂ) * Complex.I))‖ = 1 := fun y => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hΔ_pos]; simp
  have hGΔ_int : Integrable (fun y : ℝ => ceOriginG c W y * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) := by
    refine hG_int.norm.mono' (hG_int.1.mul (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hΔ_pos.ne'))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, hnormΔ y, mul_one]
  obtain ⟨hG3_int, hT3m_lb⟩ := hT3m_floor hΔ₁ hΔ_pos hΔ_le
  obtain ⟨hSqrt_int, _, hSqrt_eq, hSqrt_nn⟩ := uct_sqrt_iy_inv hΔ_pos
  have hG1_int : Integrable G_1 := hSqrt_int.const_mul _
  have hR_int : Integrable R := (hGΔ_int.sub hG3_int).sub hG1_int
  -- Split `R` at `T_y = (8 / π) log(c^{1/3})` into `R_lo` and `R_hi`
  set T_y : ℝ := (8 / π) * Real.log (c ^ (1 / 3 : ℝ))
  set R_lo : ℝ → ℂ := fun y => if |y| ≤ T_y then R y else 0
  set R_hi : ℝ → ℂ := fun y => if T_y < |y| then R y else 0
  have hmeas_set : MeasurableSet {y : ℝ | |y| ≤ T_y} := isClosed_le continuous_abs continuous_const |>.measurableSet
  have hR_lo_meas : AEStronglyMeasurable R_lo volume := by
    have heq : R_lo = Set.indicator {y : ℝ | |y| ≤ T_y} R := by
      funext y; dsimp only [R_lo]; split_ifs with h
      · exact (Set.indicator_of_mem h R).symm
      · exact (Set.indicator_of_notMem h R).symm
    rw [heq]; exact hR_int.1.indicator hmeas_set
  have hR_hi_meas : AEStronglyMeasurable R_hi volume := by
    have heq : R_hi = Set.indicator {y : ℝ | |y| ≤ T_y}ᶜ R := by
      funext y; dsimp only [R_hi]; split_ifs with h
      · exact (Set.indicator_of_mem (show ¬ |y| ≤ T_y from not_le.mpr h) R).symm
      · exact (Set.indicator_of_notMem (by simp [not_lt.mp h]) R).symm
    rw [heq]; exact hR_int.1.indicator hmeas_set.compl
  -- Bound `R_hi` via `pe3_remainder_integral_bound` with `C_err = 0`!
  have hR_hi_bd := pe3_remainder_integral_bound (Φ := R_hi) (c := c) (C_err := 0) (C_J := C_J) (C_B := C_lead_max)
    hc4 le_rfl hCJ_pos.le hClead.le hR_hi_meas
    (fun y _ hy => by
      have h0 : R_hi y = 0 := ite_eq_right_iff.mpr (fun h => False.elim (not_lt.mpr hy h))
      rw [h0, norm_zero]; positivity)
    (fun y hy => by
      have hval : R_hi y = R y := ite_eq_left_iff.mpr (fun h => False.elim (h hy))
      rw [hval]
      have hTnn : 0 ≤ T_y := mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_rpow hc1 (by norm_num)))
      have hy_ne : y ≠ 0 := abs_pos.mp (lt_of_le_of_lt hTnn hy)
      have hW1 : ‖W 1‖ ≤ C_W := by simpa using hW_glob 0
      have hT3m_ub' : ‖T3m 1‖ ≤ C_3m := by
        have := hT3m_vert 0; simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero] at this
        exact this.trans (hT3m1_ub.trans (mul_le_of_le_one_right hC3m.le (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))))
      have hT3my : ‖T3m (1 - ((y : ℂ) * Complex.I) / (c : ℂ))‖ ≤ C_3m :=
        (hT3m_vert y).trans (hT3m1_ub.trans (mul_le_of_le_one_right hC3m.le (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))))
      exact cePreEdge_origin_Rhi_pt_bound hc1 hΔ_pos hC3m hClead_ub hClead_pos le_rfl hy_ne
        (hW_glob y) hW1 hT3m_ub' hT3my)
  -- Bound `R_lo` via `gamma_weighted_lo_integral_bound` with `A = C_lo * c⁻¹`!
  have hR_lo_bd := gamma_weighted_lo_integral_bound (Φ := R_lo) (A := C_lo * c⁻¹) (by positivity) hR_lo_meas
    (fun y hy0 => by
      by_cases hyT : |y| ≤ T_y
      · have hval : R_lo y = R y := ite_eq_left_iff.mpr (fun h => False.elim (h hyT))
        rw [hval]
        have hy_le_c23 : |y| ≤ c ^ (2 / 3 : ℝ) / 2 := by
          have h1 : |y| ≤ 4 * c ^ (1 / 4 : ℝ) := hyT.trans (originTy_le_four_rpow_quarter hc1)
          have hpow : c ^ (1 / 4 : ℝ) = c ^ (-(5 / 12 : ℝ)) * c ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hc0]; congr 1; norm_num
          calc |y| ≤ 4 * (c ^ (-(5 / 12 : ℝ)) * c ^ (2 / 3 : ℝ)) := by rw [← hpow]; exact h1
            _ ≤ 4 * ((1 / 8) * c ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hcty c hcty') (Real.rpow_nonneg hc0.le _)) (by norm_num)
            _ = c ^ (2 / 3 : ℝ) / 2 := by ring
        have hy_le_c4 : |y| ≤ c / 4 := by
          have hc13 : c ^ (2 / 3 : ℝ) ≤ c / 2 := by
            have h2 : (2 : ℝ) ≤ c ^ (1 / 3 : ℝ) := by
              have : (2 : ℝ) = 8 ^ (1 / 3 : ℝ) := by rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              rw [this]; exact Real.rpow_le_rpow (by norm_num) (by linarith only [hc1000]) (by norm_num)
            have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hc0 (2 / 3 : ℝ)).le
            rw [← Real.rpow_add hc0, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one] at hm
            linarith only [hm]
          linarith only [hy_le_c23, hc13]
        refine cePreEdge_origin_Rlo_pt_bound hc1 hd0 hd_hi hΔ_pos hK0 hK2 hKd hCH hCW_pos hC1rem hC3'' hCfl_v hC5
          (by dsimp only [C_lo]; linarith only []) hW_split hT1_one
          (hE_sub hcE' hyT) (hW_glob y) (hT1_exp hy0 hyT)
          (by
            dsimp only [T4p]; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hc43 : c ^ (-(4 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
            calc K2 * c ^ (-(4 / 3 : ℝ)) * ‖ctWflMain Kfl c _ - ctWflMain Kfl c 1‖
                ≤ (K2 * 1) * (C_fl_var * (|y| / c)) := mul_le_mul (mul_le_mul_of_nonneg_left hc43 hK2) (hT4p_var y hy_le_c4) (norm_nonneg _) (by positivity)
              _ = K2 * C_fl_var * (|y| / c) := by ring)
          (by
            calc ‖T2 _ - T2 1‖ ≤ 2 * C_2 * |y| * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ))) := hT2_var y
              _ = (2 * C_2 * c ^ (5 / 12 : ℝ) * Real.exp (-(κ_2 * c ^ (1 / 2 : ℝ)))) * |y| := by ring
              _ ≤ c⁻¹ * |y| := mul_le_mul_of_nonneg_right hT2_crush2 (abs_nonneg y))
          (hT3p_var y)
          (by
            dsimp only [T4m]; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hT4m_var y hy_le_c23) (by positivity))
          (by
            dsimp only [T5]; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hd0]
            exact mul_le_mul_of_nonneg_left (hT5_var y hy_le_c4) hd0)
      · have h0 : R_lo y = 0 := ite_eq_right_iff.mpr (fun h => False.elim (hyT h))
        rw [h0, norm_zero]; positivity)
  -- Combine `∫ R = ∫ R_lo + ∫ R_hi` and bound `‖(2π)⁻¹ ∫ R‖ ≤ (b_fl / 2) * c^{-1/3}`
  have hR_sum : ∀ y : ℝ, R y = R_lo y + R_hi y := fun y => by
    by_cases h1 : |y| ≤ T_y
    · have hlo : R_lo y = R y := ite_eq_left_iff.mpr (fun h => False.elim (h h1))
      have hhi : R_hi y = 0 := ite_eq_right_iff.mpr (fun h => False.elim (not_lt.mpr h1 h))
      rw [hlo, hhi, add_zero]
    · have hlo : R_lo y = 0 := ite_eq_right_iff.mpr (fun h => False.elim (h1 h))
      have hhi : R_hi y = R y := ite_eq_left_iff.mpr (fun h => False.elim (h (lt_of_not_ge h1)))
      rw [hlo, hhi, zero_add]
  have hR_int_bd : ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, R y‖ ≤ (b_fl / 2) * c ^ (-(1 / 3 : ℝ)) := by
    have hsplit_int : ∫ y : ℝ, R y = (∫ y : ℝ, R_lo y) + ∫ y : ℝ, R_hi y := by
      rw [← integral_add hR_lo_bd.1 hR_hi_bd.1]
      exact integral_congr_ae (ae_of_all _ hR_sum)
    rw [hsplit_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ y : ℝ, R_lo y‖ ≤ K_lo * (C_lo * c⁻¹) := (norm_integral_le_integral_norm _).trans hR_lo_bd.2
    have h2 : ‖∫ y : ℝ, R_hi y‖ ≤ K_tail * c ^ (-(2 / 3 : ℝ)) := (norm_integral_le_integral_norm _).trans hR_hi_bd.2
    have hlo_q : (1 / (2 * π)) * (K_lo * (C_lo * c⁻¹)) ≤ (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := by
      have hpow : c⁻¹ = c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
      have hp : 0 ≤ K_lo * C_lo / (2 * π) := div_nonneg (mul_nonneg hKlo_pos.le hClo.le) (by positivity)
      have hcoef : (K_lo * C_lo / (2 * π)) * (b_fl / (4 * (K_lo * C_lo / (2 * π) + 1))) ≤ b_fl / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith only [hp])]; nlinarith only [hp, hb_fl]
      calc (1 / (2 * π)) * (K_lo * (C_lo * c⁻¹))
          = (K_lo * C_lo / (2 * π)) * c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by rw [hpow]; ring
        _ ≤ (K_lo * C_lo / (2 * π)) * (b_fl / (4 * (K_lo * C_lo / (2 * π) + 1))) * c ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hclo c hclo') hp) (Real.rpow_nonneg hc0.le _)
        _ ≤ (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hc0.le _)
    have hhi_q : (1 / (2 * π)) * (K_tail * c ^ (-(2 / 3 : ℝ))) ≤ (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := by
      have hpow : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      have hp : 0 ≤ K_tail / (2 * π) := div_nonneg hKtail_nn (by positivity)
      have hcoef : (K_tail / (2 * π)) * (b_fl / (4 * (K_tail / (2 * π) + 1))) ≤ b_fl / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith only [hp])]; nlinarith only [hp, hb_fl]
      calc (1 / (2 * π)) * (K_tail * c ^ (-(2 / 3 : ℝ)))
          = (K_tail / (2 * π)) * c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by rw [hpow]; ring
        _ ≤ (K_tail / (2 * π)) * (b_fl / (4 * (K_tail / (2 * π) + 1))) * c ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hctl c hctl') hp) (Real.rpow_nonneg hc0.le _)
        _ ≤ (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hc0.le _)
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
    linarith only [hmul, hlo_q, hhi_q]
  -- Assemble `admissF c W Δ > 0`!
  have hF_rep : admissF c W Δ =
      ((T3m 1).re * Real.exp (-(4 * Δ)) + (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, G_3 y).re) +
      (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, G_1 y).re +
      ((W 1 - T3m 1).re * Real.exp (-(4 * Δ))) +
      (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, R y).re := by
    have hre := congrArg Complex.re (hOrigin_rep hΔ_pos)
    simp only [Complex.ofReal_re] at hre
    have hF0 : admissF c W 0 = (W 1).re := by simp [admissF]
    rw [hF0] at hre
    have hint_decomp : ∫ y : ℝ, ceOriginG c W y * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I)) =
        (∫ y : ℝ, G_3 y) + (∫ y : ℝ, G_1 y) + ∫ y : ℝ, R y := by
      have h12_int : Integrable (fun y : ℝ => G_3 y + G_1 y) := hG3_int.add hG1_int
      have h1 : (fun y : ℝ => ceOriginG c W y * (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) =
          fun y : ℝ => (G_3 y + G_1 y) + R y := by funext y; dsimp only [R]; ring
      rw [h1, integral_add h12_int hR_int, integral_add hG3_int hG1_int]
    rw [hint_decomp, mul_add, mul_add, Complex.add_re, Complex.add_re] at hre
    have hW1_re : (W 1).re = (T3m 1).re + (W 1 - T3m 1).re := by rw [Complex.sub_re]; ring
    rw [hW1_re, add_mul] at hre
    linarith only [hre]
  have hG1_nn : 0 ≤ (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, G_1 y).re := by
    have hpull : ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, G_1 y =
        ((ceT1LeadCoef h c * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
          (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, (4 : ℂ) ^ (-((y : ℂ) * Complex.I)) *
            Complex.Gamma ((y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
            (Δ : ℂ) ^ (-((y : ℂ) * Complex.I))) := by
      dsimp only [G_1]; rw [integral_const_mul]; ring
    rw [hpull, hSqrt_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (by positivity) hSqrt_nn
  have hW1_re_lb : -((b_fl / 4) * c ^ (-(1 / 3 : ℝ))) ≤ (W 1 - T3m 1).re * Real.exp (-(4 * Δ)) := by
    have h1 : |(W 1 - T3m 1).re * Real.exp (-(4 * Δ))| ≤ (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(4 * Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hΔ_pos])
      exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans
        ((Complex.abs_re_le_norm _).trans (hW1_err.trans hW1_err_q))
    exact (abs_le.mp h1).1
  have hR_re_lb : -((b_fl / 2) * c ^ (-(1 / 3 : ℝ))) ≤ (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, R y).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hR_int_bd)).1
  have hpos : 0 < admissF c W Δ := by
    have hc13_pos : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hq : 0 < (b_fl / 4) * c ^ (-(1 / 3 : ℝ)) := by positivity
    have hT3m_lb' : b_fl * c ^ (-(1 / 3 : ℝ)) ≤
        (T3m 1).re * Real.exp (-(4 * Δ)) + (((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, G_3 y).re := hT3m_lb
    linarith only [hF_rep, hT3m_lb', hG1_nn, hW1_re_lb, hR_re_lb, hq]
  refine ⟨hpos, ?_⟩
  -- Sign conversion to `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0`
  have hξ_pos : 0 < Δ / c := div_pos hΔ_pos hc0
  have hr_pos : 0 < hankelRho0 c Δ := by
    unfold hankelRho0
    have := Real.Gamma_pos_of_pos hc0
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) c
    have := Real.rpow_pos_of_pos hΔ_pos (c - 1)
    positivity
  have hpref : 0 < c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ := by
    have := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ); positivity
  have heq1 := normDensity_eq_admissF hc2 hξ_pos hadm.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne', ← mul_assoc] at heq1
  have hnd_pos : 0 < normDensity W c (Δ / c) := by rw [heq1]; exact mul_pos hpref hpos
  have hfun : (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) =
      fun ζ => ((-1 : ℝ) : ℂ) * W ζ := by
    funext ζ; dsimp only [W]; unfold ceWhat; push_cast; ring
  have hadm_refl : StripAdmissFullData (1 / 2 : ℝ)
      (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) := by
    rw [hfun]; exact hadm.smul_real (-1)
  have heq2 := normDensity_eq_admissF hc2 hξ_pos hadm_refl.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne', ← mul_assoc] at heq2
  have hnd_neg : normDensity (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) c (Δ / c) < 0 := by
    rw [hfun, normDensity_smul_real]; linarith only [hnd_pos]
  by_contra hgt; push Not at hgt
  have : 0 ≤ (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
      admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ :=
    mul_nonneg hpref.le hgt.le
  linarith only [hnd_neg, heq2, this]

/-- info: 'FormalResearch.SignUncertainty.fct_ce_preedge_origin_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_preedge_origin_pos

end FormalResearch.SignUncertainty
