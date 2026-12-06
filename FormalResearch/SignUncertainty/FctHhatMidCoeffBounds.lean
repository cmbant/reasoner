/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidCoeffSaddle
public import FormalResearch.SignUncertainty.FctHhatBinetLin
public import FormalResearch.SignUncertainty.FctHhatPhiBand
public import FormalResearch.SignUncertainty.FctWarpMidTheta
public import FormalResearch.SignUncertainty.FctWarpMidTau0
public import FormalResearch.SignUncertainty.FctWarpMidCoeffA

/-!
# `ĥ` middle band: sharp dual ratio and Bleistein coefficient bounds `(α₁, γ₁)` / `(A, B)`

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of `fct:ce-band`, middle band
`π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L` and display `(fct:ce-dual-ratio)`.

This module proves:
1. Sharp two-sided bounds on the explicit dual ratio `G(y) = y tanh y / (3 ℓ(y))` on `(0, 1/10]`:
   `1 - 2 ℓ(y) ≤ G(y) ≤ 1 - (11/40) ℓ(y)` (`hhatDualG_bounds_sharp`), refining `hhatDualG_le_t`
   (`1 - m/15`) so as to recover the paper's exact constant `-L / 4`.
2. Uniform `O(c^{-3/4} L)` / `O(c^{-1/4} L)` bounds at the saddle `τ₀` for `L̃ - m(τ₀)`,
   `Δ_curv(τ₀) = -v₁(τ₀)`, and `log(√(L̃ / m(τ₀)) √(m'(τ₀) / (-Φ'')))` (via `mid_theta_dataK .ce`,
   `mid_logJ_cancel`, `mid_outerTheta_curv_le`, `mid_outerTheta_small`).
3. Complex saddle factor bound `‖e^{B_c(i τ₀)} Φ̂_c^{CE}(1 - i τ₀) - 1‖ ≤ C c⁻¹ √L`
   (via `norm_exp_binetDiff_sub_one_le` and `fctPhiHat_band_taylorK`).
4. **Headline theorem `hhatMid_bleistein_coeff_bounds`**: for every `K₄ ≥ 1`,
   `h : FctWarpSolveStmtK .ce K4`, and **every `S_w > 0`**, at `u₀ = 2 √v̂`:
   * `-3 L ≤ α₁ ã ≤ -L / 4`, `A ≤ 0`, and `(1/16) L ≤ -2 A (-x) ≤ 1/2` (at `x = û + ρ²/4`);
   * `|γ₁ √ã| ≤ C_B c⁻¹ √L`, `|B| ≤ C_B c⁻¹ √L / √v̂`, and `|B| ≤ C_B c⁻¹ / √v̂`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.CtCfu
open FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

/-! ### 1. Sharp two-sided bounds on the explicit dual ratio `G(y) = y tanh y / (3 ℓ(y))` -/

lemma tanh_ge_quintic_lower {y : ℝ} (hy : 0 ≤ y) (hy5 : y ≤ 1 / 5) :
    y - y ^ 3 / 3 + y ^ 5 / 8 ≤ Real.tanh y := by
  have := le_of_deriv_nonneg_Icc (f := fun z => Real.tanh z - (z - z ^ 3 / 3 + z ^ 5 / 8))
    (f' := fun z => z ^ 2 - 5 * z ^ 4 / 8 - Real.tanh z ^ 2) (b := y)
    (fun z _ _ => by
      have h3 : HasDerivAt (fun w : ℝ => w ^ 3 / 3) (z ^ 2) z := by
        simpa using (hasDerivAt_pow 3 z).div_const 3
      have h5 : HasDerivAt (fun w : ℝ => w ^ 5 / 8) (5 * z ^ 4 / 8) z := by
        have := (hasDerivAt_pow 5 z).div_const 8
        convert this using 1
      have := (hasDerivAt_tanh_sq z).sub (((hasDerivAt_id' z).sub h3).add h5)
      convert this using 1; ring)
    (fun z hz hzy => by
      have hz5 : z ≤ 1 / 5 := hzy.trans hy5
      have hz2 : z ^ 2 ≤ 1 / 25 := by nlinarith
      have hT_nn : 0 ≤ Real.tanh z := tanh_nonneg' hz
      have hT_le : Real.tanh z ≤ z - z ^ 3 / 3 + 2 * z ^ 5 / 15 :=
        tanh_le_quintic hz (by nlinarith)
      have hsq : Real.tanh z ^ 2 ≤ (z - z ^ 3 / 3 + 2 * z ^ 5 / 15) ^ 2 :=
        pow_le_pow_left₀ hT_nn hT_le 2
      have hpoly : z ^ 2 - 5 * z ^ 4 / 8 - (z - z ^ 3 / 3 + 2 * z ^ 5 / 15) ^ 2 =
          z ^ 4 * (1 / 24 - 17 * z ^ 2 / 45 + 4 * z ^ 4 / 45 - 4 * z ^ 6 / 225) := by ring
      have hpos : 0 ≤ z ^ 4 * (1 / 24 - 17 * z ^ 2 / 45 + 4 * z ^ 4 / 45 - 4 * z ^ 6 / 225) := by
        refine mul_nonneg (by positivity) ?_
        have hz4 : z ^ 4 ≤ 1 / 625 := by nlinarith
        have hz6 : z ^ 6 ≤ 1 / 15625 := by nlinarith
        nlinarith [sq_nonneg (z ^ 2), pow_nonneg hz 4]
      linarith) hy le_rfl
  simp at this
  linarith

/-- Sharp upper bound `ℓ(y) = log(y / tanh y) ≤ y² / 3` on `(0, 1/5]`. -/
lemma ceEll_le_third_sq {y : ℝ} (hy : 0 < y) (hy5 : y ≤ 1 / 5) : ceEll y ≤ y ^ 2 / 3 := by
  have hT0 : 0 < Real.tanh y := tanh_pos_of_pos hy
  have hTl := tanh_ge_quintic_lower hy.le hy5
  have hle : y / Real.tanh y ≤ 1 + y ^ 2 / 3 := by
    rw [div_le_iff₀ hT0]
    have h1 : (1 + y ^ 2 / 3) * (y - y ^ 3 / 3 + y ^ 5 / 8) ≤ (1 + y ^ 2 / 3) * Real.tanh y :=
      mul_le_mul_of_nonneg_left hTl (by positivity)
    have h2 : (1 + y ^ 2 / 3) * (y - y ^ 3 / 3 + y ^ 5 / 8) = y + y ^ 5 / 72 + y ^ 7 / 24 := by ring
    have h3 : 0 ≤ y ^ 5 / 72 + y ^ 7 / 24 := by positivity
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hT0)
  unfold ceEll
  linarith

/-- Sharp lower bound `ℓ(y) ≥ x₀ - x₀² / 2` with `x₀ = y²/3 - y⁴/42` on `(0, 1/10]`. -/
lemma ceEll_ge_poly_sharp {y : ℝ} (hy : 0 < y) (hy10 : y ≤ 1 / 10) :
    (y ^ 2 / 3 - y ^ 4 / 42) - (y ^ 2 / 3 - y ^ 4 / 42) ^ 2 / 2 ≤ ceEll y := by
  have hy2 : y ^ 2 ≤ 1 / 100 := by nlinarith
  have hT0 : 0 < Real.tanh y := tanh_pos_of_pos hy
  have hTp := tanh_le_quintic hy.le (by nlinarith)
  set x0 : ℝ := y ^ 2 / 3 - y ^ 4 / 42 with hx0
  have hx0nn : 0 ≤ x0 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hx : 1 + x0 ≤ y / Real.tanh y := by
    rw [le_div_iff₀ hT0]
    have h1 : (1 + x0) * Real.tanh y ≤ (1 + x0) * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) :=
      mul_le_mul_of_nonneg_left hTp (by linarith)
    have h2 : y - (1 + x0) * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) =
        y ^ 5 * (1 / 630 - 11 * y ^ 2 / 210 + y ^ 4 / 315) := by rw [hx0]; ring
    have h3 : 0 ≤ y ^ 5 * (1 / 630 - 11 * y ^ 2 / 210 + y ^ 4 / 315) := by
      refine mul_nonneg (by positivity) ?_
      nlinarith [sq_nonneg (y ^ 2)]
    linarith
  have hlog1 : x0 - x0 ^ 2 / 2 ≤ Real.log (1 + x0) := log_one_add_ge hx0nn
  have hlog2 : Real.log (1 + x0) ≤ Real.log (y / Real.tanh y) :=
    Real.log_le_log (by linarith) hx
  exact hlog1.trans hlog2

/-- **Sharp two-sided dual-ratio bounds on `(0, 1/10]`**:
`1 - 2 ℓ(y) ≤ y tanh y / (3 ℓ(y)) ≤ 1 - (11/40) ℓ(y)` (the series is `1 - (3/10) ℓ(y) + O(ℓ²)`). -/
lemma hhatDualG_bounds_sharp {y : ℝ} (hy : 0 < y) (hy10 : y ≤ 1 / 10) :
    1 - 2 * ceEll y ≤ y * Real.tanh y / (3 * ceEll y) ∧
    y * Real.tanh y / (3 * ceEll y) ≤ 1 - 11 / 40 * ceEll y := by
  have hy2 : y ^ 2 ≤ 1 / 100 := by nlinarith
  have hy5 : y ≤ 1 / 5 := by linarith
  have hℓ0 : 0 < ceEll y := ceEll_pos hy
  have hℓ_hi : ceEll y ≤ y ^ 2 / 3 := ceEll_le_third_sq hy hy5
  have hℓ_lo := ceEll_ge_poly_sharp hy hy10
  set x0 : ℝ := y ^ 2 / 3 - y ^ 4 / 42 with hx0
  constructor
  · -- Lower bound: `y tanh y ≥ y² (1 - y²/3)`, `3 ℓ ≤ y²`, and `y² / 6 ≤ ℓ`
    have hTc := tanh_ge_cubic hy.le
    have h1 : y ^ 2 * (1 - y ^ 2 / 3) ≤ y * Real.tanh y := by
      have := mul_le_mul_of_nonneg_left hTc hy.le
      nlinarith
    have h2 : 1 - y ^ 2 / 3 ≤ y * Real.tanh y / (3 * ceEll y) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : (1 - y ^ 2 / 3) * (3 * ceEll y) ≤ (1 - y ^ 2 / 3) * y ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      linarith
    have hℓ_sixth : y ^ 2 / 6 ≤ ceEll y := by
      have : x0 - x0 ^ 2 / 2 - y ^ 2 / 6 =
          y ^ 2 * (1 / 6 - 5 * y ^ 2 / 63 + y ^ 4 / 126 - y ^ 6 / 3528) := by rw [hx0]; ring
      have hpos : 0 ≤ y ^ 2 * (1 / 6 - 5 * y ^ 2 / 63 + y ^ 4 / 126 - y ^ 6 / 3528) := by
        refine mul_nonneg (by positivity) ?_
        have hy4 : y ^ 4 ≤ 1 / 10000 := by nlinarith
        have hy6 : y ^ 6 ≤ 1 / 1000000 := by nlinarith
        nlinarith [sq_nonneg (y ^ 2)]
      linarith
    linarith
  · -- Upper bound: `y tanh y / (3 ℓ) ≤ 1 - (11/120) y² ≤ 1 - (11/40) ℓ`
    have hTp := tanh_le_quintic hy.le (by nlinarith)
    have hstep1 : y * Real.tanh y / (3 * ceEll y) ≤ 1 - 11 / 120 * y ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : y * Real.tanh y ≤ y * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) :=
        mul_le_mul_of_nonneg_left hTp hy.le
      have hpoly : 3 * (x0 - x0 ^ 2 / 2) * (1 - 11 / 120 * y ^ 2) -
            y * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) =
          y ^ 4 * (1 / 280 - 221 * y ^ 2 / 2520 - (1 / 1176 + 11 / 5040) * y ^ 4 +
            11 * y ^ 6 / 141120) := by rw [hx0]; ring
      have hpos : 0 ≤ y ^ 4 * (1 / 280 - 221 * y ^ 2 / 2520 - (1 / 1176 + 11 / 5040) * y ^ 4 +
            11 * y ^ 6 / 141120) := by
        refine mul_nonneg (by positivity) ?_
        have hy4 : y ^ 4 ≤ 1 / 10000 := by nlinarith
        nlinarith [pow_nonneg hy.le 6]
      have h2 : (1 - 11 / 120 * y ^ 2) * (3 * (x0 - x0 ^ 2 / 2)) ≤
          (1 - 11 / 120 * y ^ 2) * (3 * ceEll y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      linarith
    linarith

/-! ### 2. Real and complex saddle-factor estimates -/

set_option maxHeartbeats 800000 in
/-- Auxiliary: `min 1 (x ^ 10) ≤ x ^ 2` is not even needed; directly from `mid_theta_dataK .ce`,
bound `L̃ - m(τ₀)`, `Δ_curv(τ₀) = -v₁(τ₀)`, and `log J_rad` in terms of `c^{-1/4} L`. -/
lemma hhatMid_saddle_real_factors {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {Sw : ℝ} (hSw : 0 < Sw) :
    ∃ C_r c₀ : ℝ, 0 ≤ C_r ∧ 15000 ≤ c₀ ∧
      ∀ {c L : ℝ}, c₀ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
        ∀ (_hg : MidChartGeomK .ce h (-1) c L Sw),
          let α := fctWarpAlphaK .ce h (-1) c
          let S := concreteBoxSK .ce K4 (-1) c
          let τ₁ := c ^ (-(1 / 4 : ℝ))
          let τ₀ := concreteTau0 (-1) c S (L, α)
          let Ltil := L - ctTheta1 (-1) / c
          let Φ'' := deriv (fun τ => fctPhTau (concretePhiTildeK .ce K4 (-1) c) τ (L, α)) τ₀
          0 < τ₀ ∧ π * τ₀ / 2 ≤ 1 / 10 ∧
          |Ltil - uctM τ₀| ≤ C_r * c ^ (-(3 / 4 : ℝ)) * L ∧
          |stripDeltaCurv c (fctThetaD (v0 .ce K4 τ₁)) τ₀| ≤ C_r * c ^ (-(1 / 4 : ℝ)) * L ∧
          v1 .ce K4 c τ₁ τ₀ = -stripDeltaCurv c (fctThetaD (v0 .ce K4 τ₁)) τ₀ ∧
          |Real.log (Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')))| ≤
            C_r * c ^ (-(1 / 4 : ℝ)) * L ∧
          |uctM τ₀ - L| ≤ C_r * c ^ (-(1 / 3 : ℝ)) * L := by
  obtain ⟨Cb0, Cm0, Ca, Cb1, Cm1, hCb0, hCm0, hCa, hCb1, hCm1, hθd⟩ := mid_theta_dataK .ce
  obtain ⟨m0Q, BQ, hm0Q, _, hmQ⟩ := FctSym.mQ_bounds
  obtain ⟨m0D, hm0D, hmD⟩ := FctSym.mD_ge
  obtain ⟨B_s, hBs0, hBs⟩ := mid_outerTheta_small
  obtain ⟨Cθ, hCθ0, hθcurv⟩ := mid_outerTheta_curv_le
  set m0 : ℝ := min m0Q m0D with hm0def
  have hm0 : 0 < m0 := lt_min hm0Q hm0D
  set P : ℝ := (Cb0 + Cm0) + (Cb1 + Cm1 + Ca) with hPdef
  have hP0 : 0 ≤ P := by positivity
  set Bθ : ℝ := B_s / m0 with hBθdef
  have hBθ0 : 0 ≤ Bθ := by positivity
  -- Aggregate constant `C_r`
  set C1 : ℝ := 4 * B_s + 1024 * P with hC1def
  set C2 : ℝ := 256 * P / m0 with hC2def
  set C3 : ℝ := 2 * Cθ + 256 * P / m0 + (2 * Bθ ^ 2 + 2 * (256 * P / m0) ^ 2) * (1 / Sw + 1) with hC3def
  set C4 : ℝ := C1 + |ctTheta1 (-1)| / Sw with hC4def
  set C_r : ℝ := max (max C1 C2) (max C3 C4) with hCrdef
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  have hCr0 : 0 ≤ C_r := by positivity
  have hev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧
      c ^ (-(1 / 4 : ℝ)) ≤ 1 / 32 ∧
      (Bθ + 256 * P / m0) * c ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and ?_ ?_)
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul (Bθ + 256 * P / m0)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨c1, hc1⟩ := eventually_atTop.mp hev
  refine ⟨C_r, max 15000 c1, hCr0, le_max_left _ _, fun {c L} hc hL_lo hL_hi hg => ?_⟩
  obtain ⟨hc15, hτ32, hhalf⟩ := hc1 c ((le_max_right _ _).trans hc)
  have hc0 := hg.hc0
  have hc1_ge : 1 ≤ c := by linarith only [hc15]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hgeom := mid_chart_saddle_geomK .ce hK4 hε hSw h hg
  dsimp only at hgeom
  obtain ⟨_, _, _, _, _, hτ0_pos, hτ0_184, _, hτ0_hi, hLtil_pos, hΦ2_pos, _, _, _, hcrit, hΦ2_eq⟩ := hgeom
  set α := fctWarpAlphaK .ce h (-1) c
  set S := concreteBoxSK .ce K4 (-1) c
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  set τ₀ := concreteTau0 (-1) c S (L, α)
  set Ltil := L - ctTheta1 (-1) / c
  set Φ'' := deriv (fun τ => fctPhTau (concretePhiTildeK .ce K4 (-1) c) τ (L, α)) τ₀
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁_le1 : τ₁ ≤ 1 := by linarith only [hτ32]
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτ₁_cube : τ₁ ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hcτ : τ₁ ^ 4 * c = 1 := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc0.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have hτ0_2τ1 : τ₀ ≤ 2 * τ₁ := by linarith only [hτ0_184, hτ₁_pos]
  have hτ0_18 : τ₀ ≤ 1 / 8 := by linarith only [hτ0_2τ1, hτ32]
  have hy10 : π * τ₀ / 2 ≤ 1 / 10 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hτ0_16 : τ₀ ≤ 1 / 16 := by linarith only [hτ0_2τ1, hτ32]
    nlinarith only [hpi, hτ0_16, hτ0_pos]
  have hL0 : 0 < L := lt_of_lt_of_le (mul_pos hSw (Real.rpow_pos_of_pos hc0 _)) hL_lo
  have hτ0_sq_le : τ₀ ^ 2 ≤ 4 * L := by
    have hsq := pow_le_pow_left₀ hτ0_pos.le hτ0_hi 2
    have hLsq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    nlinarith only [hsq, hLsq]
  have hα_τ2 : |α| ≤ τ₁ ^ 2 := by rw [hτ₁_sq]; exact hg.hα
  -- Apply `mid_theta_dataK .ce` at `τ₀`
  obtain ⟨⟨hθ0_1, hθ0_2⟩, ⟨hθdiff_1, hθdiff_2⟩, hv1_eq⟩ :=
    hθd hK4 hc0 hτ₁_pos hg.hτD hcτ hα_τ2 hτ0_pos hτ0_2τ1
  have hK4τ' : K4 * τ₁ ^ 2 ≤ 1 := hg.hK4τ
  have hP0_le : Cb0 + K4 * Cm0 * τ₁ ^ 2 ≤ Cb0 + Cm0 := by
    have h1 : K4 * Cm0 * τ₁ ^ 2 = Cm0 * (K4 * τ₁ ^ 2) := by ring
    rw [h1]; nlinarith only [hK4τ', hCm0]
  have hW_le : Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α| ≤ (Cb1 + Cm1 + Ca) * τ₁ := by
    have h1 : K4 * Cm1 * τ₁ ^ 3 = Cm1 * (K4 * τ₁ ^ 2) * τ₁ := by ring
    have h2 : |α| ≤ τ₁ := hα_τ2.trans (by nlinarith only [hτ₁_pos, hτ₁_le1])
    have h3 : Cm1 * (K4 * τ₁ ^ 2) * τ₁ ≤ Cm1 * 1 * τ₁ := by gcongr
    have h4 : Ca * |α| ≤ Ca * τ₁ := mul_le_mul_of_nonneg_left h2 hCa
    rw [h1]; linarith only [h3, h4]
  have hθtot_1 : |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| ≤ P / τ₁ ^ 9 * τ₀ ^ 10 := by
    have htri : |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| ≤
        |deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀| +
        |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ - deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀| := by
      have := abs_add_le (deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀)
        (deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ - deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀)
      simpa using this
    have h1 : (Cb0 + K4 * Cm0 * τ₁ ^ 2) + (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) ≤ P := by
      dsimp only [P]
      have : (Cb1 + Cm1 + Ca) * τ₁ ≤ Cb1 + Cm1 + Ca := by nlinarith only [hτ₁_le1, hCb1, hCm1, hCa]
      linarith only [hP0_le, hW_le, this]
    calc |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀|
        ≤ (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ₀ ^ 10 +
          (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9 * τ₀ ^ 10 := htri.trans (add_le_add hθ0_1 hθdiff_1)
      _ = ((Cb0 + K4 * Cm0 * τ₁ ^ 2) + (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|)) / τ₁ ^ 9 * τ₀ ^ 10 := by ring
      _ ≤ P / τ₁ ^ 9 * τ₀ ^ 10 := by gcongr
  have hθtot_2 : |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| ≤ P / τ₁ ^ 9 * τ₀ ^ 9 := by
    have htri : |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| ≤
        |iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀| +
        |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ - iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀| := by
      have := abs_add_le (iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀)
        (iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ - iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀)
      simpa using this
    have h1 : (Cb0 + K4 * Cm0 * τ₁ ^ 2) + (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) ≤ P := by
      dsimp only [P]
      have : (Cb1 + Cm1 + Ca) * τ₁ ≤ Cb1 + Cm1 + Ca := by nlinarith only [hτ₁_le1, hCb1, hCm1, hCa]
      linarith only [hP0_le, hW_le, this]
    calc |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀|
        ≤ (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ₀ ^ 9 +
          (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9 * τ₀ ^ 9 := htri.trans (add_le_add hθ0_2 hθdiff_2)
      _ = ((Cb0 + K4 * Cm0 * τ₁ ^ 2) + (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|)) / τ₁ ^ 9 * τ₀ ^ 9 := by ring
      _ ≤ P / τ₁ ^ 9 * τ₀ ^ 9 := by gcongr
  -- Lower bounds `m0 τ₀² ≤ uctM τ₀` and `m0 τ₀ ≤ uctMderiv τ₀`
  have hM_lo : m0 * τ₀ ^ 2 ≤ uctM τ₀ := by
    rw [uctM_eq_sq_mul_mQ hτ0_pos]
    have h1 := (hmQ τ₀ ⟨hτ0_pos.le, hτ0_18⟩).1
    have h2 : m0 ≤ mQ τ₀ := (min_le_left _ _).trans h1
    nlinarith only [h2, sq_nonneg τ₀]
  have hM'_lo : m0 * τ₀ ≤ uctMderiv τ₀ := by
    rw [uctMderiv_eq_mul_mD hτ0_pos (by linarith only [hτ0_18])]
    have h1 := hmD τ₀ ⟨hτ0_pos, hτ0_18⟩
    have h2 : m0 ≤ mD τ₀ := (min_le_right _ _).trans h1
    nlinarith only [h2, hτ0_pos]
  have hm0_pos : 0 < uctM τ₀ := uctM_pos hτ0_pos
  have hmd_pos : 0 < uctMderiv τ₀ := uctMderiv_pos hτ0_pos
  -- Ratios `τ₀^8 / τ₁^5 ≤ 64 τ₁ τ₀²` and `τ₀^10 / τ₁^5 ≤ 256 τ₁^3 τ₀²`
  have hrat6 : τ₀ ^ 6 ≤ 64 * τ₁ ^ 6 := by
    have := pow_le_pow_left₀ hτ0_pos.le hτ0_2τ1 6
    linarith [show (2 * τ₁) ^ 6 = 64 * τ₁ ^ 6 by ring]
  have hrat8 : τ₀ ^ 8 ≤ 256 * τ₁ ^ 8 := by
    have := pow_le_pow_left₀ hτ0_pos.le hτ0_2τ1 8
    linarith [show (2 * τ₁) ^ 8 = 256 * τ₁ ^ 8 by ring]
  have hθ_d1_c : c⁻¹ * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| ≤ 256 * P * c ^ (-(3 / 4 : ℝ)) * τ₀ ^ 2 := by
    rw [hcinv, ← hτ₁_cube]
    calc τ₁ ^ 4 * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀|
        ≤ τ₁ ^ 4 * (P / τ₁ ^ 9 * τ₀ ^ 10) := mul_le_mul_of_nonneg_left hθtot_1 (by positivity)
      _ = P * (τ₀ ^ 8 / τ₁ ^ 5) * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne']
      _ ≤ P * (256 * τ₁ ^ 8 / τ₁ ^ 5) * τ₀ ^ 2 := by gcongr
      _ = 256 * P * τ₁ ^ 3 * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne']
  -- Bound `|Ltil - uctM τ₀| ≤ C1 * c^{-3/4} * L`
  have houter := hBs (Or.inr rfl) hτ0_pos hτ0_18
  have hc1_le_34 : c⁻¹ ≤ c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
  have hLtil_sub_m : |Ltil - uctM τ₀| ≤ C1 * c ^ (-(3 / 4 : ℝ)) * L := by
    have heq : Ltil - uctM τ₀ = c⁻¹ * (deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) -
        c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ := by linarith only [hcrit]
    rw [heq]
    calc |c⁻¹ * (deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) -
            c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀|
        ≤ |c⁻¹ * (deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1))| +
          |c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| := abs_sub _ _
      _ = c⁻¹ * |deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)| +
          c⁻¹ * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
      _ ≤ c⁻¹ * (B_s * τ₀ ^ 2) + 256 * P * c ^ (-(3 / 4 : ℝ)) * τ₀ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left houter.1 (inv_nonneg.mpr hc0.le)) hθ_d1_c
      _ ≤ c ^ (-(3 / 4 : ℝ)) * (B_s * τ₀ ^ 2) + 256 * P * c ^ (-(3 / 4 : ℝ)) * τ₀ ^ 2 := by gcongr
      _ = (B_s + 256 * P) * c ^ (-(3 / 4 : ℝ)) * τ₀ ^ 2 := by ring
      _ ≤ (B_s + 256 * P) * c ^ (-(3 / 4 : ℝ)) * (4 * L) := by gcongr
      _ = C1 * c ^ (-(3 / 4 : ℝ)) * L := by dsimp only [C1]; ring
  -- Bound `c⁻¹ * |ϑ_D'| / m` and `c⁻¹ * |ϑ_D''| / m'` (both for `vTotal` and `v0`) by `(256 * P / m0) * c^{-1/4} * L`
  have hθ_d1_div_m : c⁻¹ * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctM τ₀ ≤
      (64 * P / m0) * τ₁ * τ₀ ^ 2 := by
    rw [hcinv]
    calc τ₁ ^ 4 * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctM τ₀
        ≤ τ₁ ^ 4 * (P / τ₁ ^ 9 * τ₀ ^ 10) / (m0 * τ₀ ^ 2) := by gcongr
      _ = (P / m0) * (τ₀ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hτ0_pos.ne', hm0.ne']
      _ ≤ (P / m0) * (64 * τ₁ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by gcongr
      _ = (64 * P / m0) * τ₁ * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hm0.ne']
  have hθ_d2_div_m' : c⁻¹ * |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctMderiv τ₀ ≤
      (64 * P / m0) * τ₁ * τ₀ ^ 2 := by
    rw [hcinv]
    calc τ₁ ^ 4 * |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctMderiv τ₀
        ≤ τ₁ ^ 4 * (P / τ₁ ^ 9 * τ₀ ^ 9) / (m0 * τ₀) := by gcongr
      _ = (P / m0) * (τ₀ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hτ0_pos.ne', hm0.ne']
      _ ≤ (P / m0) * (64 * τ₁ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by gcongr
      _ = (64 * P / m0) * τ₁ * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hm0.ne']
  -- Same bound for `v0` (giving `|stripDeltaCurv| ≤ C2 * c^{-1/4} * L`)
  have hθ0_d1_div_m : c⁻¹ * |deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀| / uctM τ₀ ≤
      (64 * P / m0) * τ₁ * τ₀ ^ 2 := by
    have hP0_P : Cb0 + K4 * Cm0 * τ₁ ^ 2 ≤ P := by dsimp only [P]; linarith only [hP0_le, hCb1, hCm1, hCa]
    rw [hcinv]
    calc τ₁ ^ 4 * |deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀| / uctM τ₀
        ≤ τ₁ ^ 4 * ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ₀ ^ 10) / (m0 * τ₀ ^ 2) := by gcongr
      _ ≤ τ₁ ^ 4 * (P / τ₁ ^ 9 * τ₀ ^ 10) / (m0 * τ₀ ^ 2) := by gcongr
      _ = (P / m0) * (τ₀ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hτ0_pos.ne', hm0.ne']
      _ ≤ (P / m0) * (64 * τ₁ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by gcongr
      _ = (64 * P / m0) * τ₁ * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hm0.ne']
  have hθ0_d2_div_m' : c⁻¹ * |iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀| / uctMderiv τ₀ ≤
      (64 * P / m0) * τ₁ * τ₀ ^ 2 := by
    have hP0_P : Cb0 + K4 * Cm0 * τ₁ ^ 2 ≤ P := by dsimp only [P]; linarith only [hP0_le, hCb1, hCm1, hCa]
    rw [hcinv]
    calc τ₁ ^ 4 * |iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀| / uctMderiv τ₀
        ≤ τ₁ ^ 4 * ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 * τ₀ ^ 9) / (m0 * τ₀) := by gcongr
      _ ≤ τ₁ ^ 4 * (P / τ₁ ^ 9 * τ₀ ^ 9) / (m0 * τ₀) := by gcongr
      _ = (P / m0) * (τ₀ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hτ0_pos.ne', hm0.ne']
      _ ≤ (P / m0) * (64 * τ₁ ^ 6 / τ₁ ^ 5) * τ₀ ^ 2 := by gcongr
      _ = (64 * P / m0) * τ₁ * τ₀ ^ 2 := by field_simp [hτ₁_pos.ne', hm0.ne']
  have hΔcurv_le : |stripDeltaCurv c (fctThetaD (v0 .ce K4 τ₁)) τ₀| ≤ C2 * c ^ (-(1 / 4 : ℝ)) * L := by
    unfold stripDeltaCurv
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * c))]
    calc (1 / (2 * c)) * |iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀ / uctMderiv τ₀ -
            deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀ / uctM τ₀|
        ≤ (1 / (2 * c)) * (|iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀ / uctMderiv τ₀| +
            |deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀ / uctM τ₀|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = (1 / 2) * (c⁻¹ * |iteratedDeriv 2 (fctThetaD (v0 .ce K4 τ₁)) τ₀| / uctMderiv τ₀ +
            c⁻¹ * |deriv (fctThetaD (v0 .ce K4 τ₁)) τ₀| / uctM τ₀) := by
          rw [abs_div, abs_div, abs_of_pos hmd_pos, abs_of_pos hm0_pos]; ring
      _ ≤ (1 / 2) * ((64 * P / m0) * τ₁ * τ₀ ^ 2 + (64 * P / m0) * τ₁ * τ₀ ^ 2) := by gcongr
      _ = (64 * P / m0) * τ₁ * τ₀ ^ 2 := by ring
      _ ≤ (64 * P / m0) * τ₁ * (4 * L) := by gcongr
      _ = C2 * c ^ (-(1 / 4 : ℝ)) * L := by dsimp only [C2, τ₁]; ring
  -- Bound `|log J_rad|` via `mid_logJ_cancel`
  set p := Ltil - uctM τ₀ with hpdef
  set q := (-Φ'') - uctMderiv τ₀ with hqdef
  have hp_eq : p = c⁻¹ * (deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) -
      c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ := by linarith only [hcrit, hpdef]
  have hq_eq : q = c⁻¹ * iteratedDeriv 2 (outerTheta (-1)) τ₀ -
      c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ := by linarith only [hΦ2_eq, hqdef]
  have hp_outer : c⁻¹ * |deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)| / uctM τ₀ ≤ Bθ * c⁻¹ := by
    calc c⁻¹ * |deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)| / uctM τ₀
        ≤ c⁻¹ * (B_s * τ₀ ^ 2) / (m0 * τ₀ ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left houter.1 (inv_nonneg.mpr hc0.le))
            (by positivity) hM_lo
      _ = Bθ * c⁻¹ := by dsimp only [Bθ]; field_simp [hm0.ne', hτ0_pos.ne']
  have hq_outer : c⁻¹ * |iteratedDeriv 2 (outerTheta (-1)) τ₀| / uctMderiv τ₀ ≤ Bθ * c⁻¹ := by
    calc c⁻¹ * |iteratedDeriv 2 (outerTheta (-1)) τ₀| / uctMderiv τ₀
        ≤ c⁻¹ * (B_s * τ₀) / (m0 * τ₀) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left houter.2 (inv_nonneg.mpr hc0.le))
            (by positivity) hM'_lo
      _ = Bθ * c⁻¹ := by dsimp only [Bθ]; field_simp [hm0.ne', hτ0_pos.ne']
  have hτ0_sq_4τ1 : τ₀ ^ 2 ≤ 4 * τ₁ ^ 2 := by
    have h1 := pow_le_pow_left₀ hτ0_pos.le hτ0_2τ1 2
    rw [mul_pow] at h1; linarith only [h1]
  have hpM_le : |p / uctM τ₀| ≤ Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2 := by
    rw [abs_div, abs_of_pos hm0_pos, hp_eq]
    calc |c⁻¹ * (deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) -
            c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctM τ₀
        ≤ (c⁻¹ * |deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)| +
            c⁻¹ * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀|) / uctM τ₀ := by
          gcongr; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)])
      _ = c⁻¹ * |deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)| / uctM τ₀ +
          c⁻¹ * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctM τ₀ := add_div _ _ _
      _ ≤ Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2 := add_le_add hp_outer hθ_d1_div_m
  have hqM'_le : |q / uctMderiv τ₀| ≤ Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2 := by
    rw [abs_div, abs_of_pos hmd_pos, hq_eq]
    calc |c⁻¹ * iteratedDeriv 2 (outerTheta (-1)) τ₀ -
            c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctMderiv τ₀
        ≤ (c⁻¹ * |iteratedDeriv 2 (outerTheta (-1)) τ₀| +
            c⁻¹ * |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀|) / uctMderiv τ₀ := by
          gcongr; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)])
      _ = c⁻¹ * |iteratedDeriv 2 (outerTheta (-1)) τ₀| / uctMderiv τ₀ +
          c⁻¹ * |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctMderiv τ₀ := add_div _ _ _
      _ ≤ Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2 := add_le_add hq_outer hθ_d2_div_m'
  have hpq_half : Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2 ≤ 1 / 2 := by
    calc Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2
        ≤ Bθ * c ^ (-(3 / 4 : ℝ)) + (64 * P / m0) * τ₁ * (4 * τ₁ ^ 2) := by gcongr
      _ = (Bθ + 256 * P / m0) * c ^ (-(3 / 4 : ℝ)) := by rw [← hτ₁_cube]; ring
      _ ≤ 1 / 2 := hhalf
  have hlogJ_cancel := mid_logJ_cancel hm0_pos hmd_pos (hpM_le.trans hpq_half) (hqM'_le.trans hpq_half)
  have hMp : uctM τ₀ + p = Ltil := by linarith only [hpdef]
  have hM'q : uctMderiv τ₀ + q = -Φ'' := by linarith only [hqdef]
  rw [hMp, hM'q] at hlogJ_cancel
  -- Bound `|(p / m - q / m') / 2|` using `mid_outerTheta_curv_le`
  have hcurv_out := hθcurv (Or.inr rfl) hτ0_pos hτ0_18
  have hlin_le : |(p / uctM τ₀ - q / uctMderiv τ₀) / 2| ≤ (2 * Cθ + 256 * P / m0) * c ^ (-(1 / 4 : ℝ)) * L := by
    have hsplit : p / uctM τ₀ - q / uctMderiv τ₀ =
        c⁻¹ * ((deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) / uctM τ₀ -
          iteratedDeriv 2 (outerTheta (-1)) τ₀ / uctMderiv τ₀) +
        (c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ / uctMderiv τ₀ -
          c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ / uctM τ₀) := by
      rw [hp_eq, hq_eq]; ring
    have hc1_14 : c⁻¹ ≤ c ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsplit]
    have h1 : |c⁻¹ * ((deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) / uctM τ₀ -
          iteratedDeriv 2 (outerTheta (-1)) τ₀ / uctMderiv τ₀)| ≤ Cθ * c ^ (-(1 / 4 : ℝ)) * τ₀ ^ 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc0)]
      calc c⁻¹ * |(deriv (outerTheta (-1)) τ₀ - ctTheta1 (-1)) / uctM τ₀ -
            iteratedDeriv 2 (outerTheta (-1)) τ₀ / uctMderiv τ₀|
          ≤ c⁻¹ * (Cθ * τ₀ ^ 2) := mul_le_mul_of_nonneg_left hcurv_out (inv_nonneg.mpr hc0.le)
        _ ≤ c ^ (-(1 / 4 : ℝ)) * (Cθ * τ₀ ^ 2) := by gcongr
        _ = Cθ * c ^ (-(1 / 4 : ℝ)) * τ₀ ^ 2 := by ring
    have h2 : |c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ / uctMderiv τ₀ -
          c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ / uctM τ₀| ≤
          (128 * P / m0) * c ^ (-(1 / 4 : ℝ)) * τ₀ ^ 2 := by
      calc _ ≤ |c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ / uctMderiv τ₀| +
              |c⁻¹ * deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀ / uctM τ₀| := abs_sub _ _
        _ = c⁻¹ * |iteratedDeriv 2 (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctMderiv τ₀ +
              c⁻¹ * |deriv (fctThetaD (vTotal .ce K4 c α τ₁)) τ₀| / uctM τ₀ := by
            rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0),
              abs_of_pos hmd_pos, abs_of_pos hm0_pos]
        _ ≤ (64 * P / m0) * τ₁ * τ₀ ^ 2 + (64 * P / m0) * τ₁ * τ₀ ^ 2 := add_le_add hθ_d2_div_m' hθ_d1_div_m
        _ = (128 * P / m0) * c ^ (-(1 / 4 : ℝ)) * τ₀ ^ 2 := by dsimp only [τ₁]; ring
    have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
    calc _ ≤ ((Cθ + 128 * P / m0) * c ^ (-(1 / 4 : ℝ)) * τ₀ ^ 2) / 2 := by linarith only [hsum]
      _ ≤ ((Cθ + 128 * P / m0) * c ^ (-(1 / 4 : ℝ)) * (4 * L)) / 2 := by gcongr
      _ = (2 * Cθ + 256 * P / m0) * c ^ (-(1 / 4 : ℝ)) * L := by ring
  -- Bound `(p / m)² + (q / m')² ≤ (2 * Bθ² + 2 * (256 P / m0)²) * (1 / Sw + 1) * c^{-1/4} * L`
  have hsq_le : (p / uctM τ₀) ^ 2 + (q / uctMderiv τ₀) ^ 2 ≤
      (2 * Bθ ^ 2 + 2 * (256 * P / m0) ^ 2) * (1 / Sw + 1) * c ^ (-(1 / 4 : ℝ)) * L := by
    have hterm_sq : (Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2) ^ 2 ≤
        2 * (Bθ * c⁻¹) ^ 2 + 2 * ((64 * P / m0) * τ₁ * τ₀ ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg (Bθ * c⁻¹ - (64 * P / m0) * τ₁ * τ₀ ^ 2)]
    have hp_sq : (p / uctM τ₀) ^ 2 ≤ (Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpM_le 2
    have hq_sq : (q / uctMderiv τ₀) ^ 2 ≤ (Bθ * c⁻¹ + (64 * P / m0) * τ₁ * τ₀ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqM'_le 2
    have h1Sw : 0 ≤ 1 / Sw := by positivity
    have hterm_comb : Bθ ^ 2 * (1 / Sw) * c ^ (-(1 / 4 : ℝ)) * L +
        (256 * P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L ≤
        (Bθ ^ 2 + (256 * P / m0) ^ 2) * (1 / Sw + 1) * c ^ (-(1 / 4 : ℝ)) * L := by
      have h1 : Bθ ^ 2 * (1 / Sw) + (256 * P / m0) ^ 2 ≤ (Bθ ^ 2 + (256 * P / m0) ^ 2) * (1 / Sw + 1) := by
        nlinarith only [sq_nonneg Bθ, sq_nonneg (256 * P / m0), h1Sw]
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c ^ (-(1 / 4 : ℝ)) * L by positivity)
      linarith only [h2]
    have hhalf_c : (c⁻¹) ^ 2 ≤ (1 / 2) * ((1 / Sw) * c ^ (-(1 / 4 : ℝ)) * L) := by
      have hpow : (c⁻¹) ^ 2 ≤ (1 / 2) * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by
        have h1 : (c⁻¹) ^ 2 = c ^ (-(13 / 12 : ℝ)) * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le,
            ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
        have h2 : c ^ (-(13 / 12 : ℝ)) ≤ 1 / 2 := by
          have hc1 : c ^ (-(13 / 12 : ℝ)) ≤ c ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
          rw [Real.rpow_neg_one] at hc1
          have : c⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hc0 (by norm_num)]; linarith only [hc15]
          exact hc1.trans this
        rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      calc (c⁻¹) ^ 2 ≤ (1 / 2) * (c ^ (-(1 / 4 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := hpow
        _ = (1 / 2) * ((1 / Sw) * c ^ (-(1 / 4 : ℝ)) * (Sw * c ^ (-(2 / 3 : ℝ)))) := by
            field_simp [hSw.ne']
        _ ≤ (1 / 2) * ((1 / Sw) * c ^ (-(1 / 4 : ℝ)) * L) := by gcongr
    have h1st' : 2 * (Bθ * c⁻¹) ^ 2 ≤ Bθ ^ 2 * (1 / Sw) * c ^ (-(1 / 4 : ℝ)) * L := by
      calc 2 * (Bθ * c⁻¹) ^ 2 = 2 * Bθ ^ 2 * (c⁻¹) ^ 2 := by ring
        _ ≤ 2 * Bθ ^ 2 * ((1 / 2) * ((1 / Sw) * c ^ (-(1 / 4 : ℝ)) * L)) :=
            mul_le_mul_of_nonneg_left hhalf_c (by positivity)
        _ = Bθ ^ 2 * (1 / Sw) * c ^ (-(1 / 4 : ℝ)) * L := by ring
    have h2nd' : 2 * ((64 * P / m0) * τ₁ * τ₀ ^ 2) ^ 2 ≤ (256 * P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L := by
      have hτ0_le1 : τ₀ ^ 2 ≤ 1 := by nlinarith only [hτ0_pos, hτ0_18]
      have hτ1_sq_le : τ₁ ^ 2 ≤ τ₁ := by nlinarith only [hτ₁_pos, hτ₁_le1]
      calc 2 * ((64 * P / m0) * τ₁ * τ₀ ^ 2) ^ 2
          = 2 * (64 * P / m0) ^ 2 * τ₁ ^ 2 * τ₀ ^ 2 * τ₀ ^ 2 := by ring
        _ ≤ 2 * (64 * P / m0) ^ 2 * τ₁ * 1 * (4 * L) := by gcongr
        _ ≤ (256 * P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L := by
            have hnn : 0 ≤ (P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L := by positivity
            have he1 : 2 * (64 * P / m0) ^ 2 * τ₁ * 1 * (4 * L) =
                32768 * ((P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L) := by dsimp only [τ₁]; ring
            have he2 : (256 * P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L =
                65536 * ((P / m0) ^ 2 * c ^ (-(1 / 4 : ℝ)) * L) := by ring
            linarith only [hnn, he1, he2]
    linarith only [hp_sq, hq_sq, hterm_sq, h1st', h2nd', hterm_comb]
  have hlogJ_le : |Real.log (Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')))| ≤
      C3 * c ^ (-(1 / 4 : ℝ)) * L := by
    have htri : |Real.log (Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')))| ≤
        |Real.log (Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ''))) -
          (p / uctM τ₀ - q / uctMderiv τ₀) / 2| + |(p / uctM τ₀ - q / uctMderiv τ₀) / 2| := by
      have := abs_add_le (Real.log (Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ''))) -
          (p / uctM τ₀ - q / uctMderiv τ₀) / 2) ((p / uctM τ₀ - q / uctMderiv τ₀) / 2)
      simpa using this
    calc |Real.log (Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')))|
        ≤ ((p / uctM τ₀) ^ 2 + (q / uctMderiv τ₀) ^ 2) +
            (2 * Cθ + 256 * P / m0) * c ^ (-(1 / 4 : ℝ)) * L := htri.trans (add_le_add hlogJ_cancel hlin_le)
      _ ≤ (2 * Bθ ^ 2 + 2 * (256 * P / m0) ^ 2) * (1 / Sw + 1) * c ^ (-(1 / 4 : ℝ)) * L +
            (2 * Cθ + 256 * P / m0) * c ^ (-(1 / 4 : ℝ)) * L := by linarith only [hsq_le]
      _ = C3 * c ^ (-(1 / 4 : ℝ)) * L := by dsimp only [C3]; ring
  -- Bound `|uctM τ₀ - L| ≤ C4 * c^{-1/3} * L`
  have hm_sub_L : |uctM τ₀ - L| ≤ C4 * c ^ (-(1 / 3 : ℝ)) * L := by
    have h1 : |uctM τ₀ - L| ≤ |Ltil - uctM τ₀| + |ctTheta1 (-1) / c| := by
      have heq : uctM τ₀ - L = -(Ltil - uctM τ₀) - ctTheta1 (-1) / c := by dsimp only [Ltil]; ring
      rw [heq]
      calc |-(Ltil - uctM τ₀) - ctTheta1 (-1) / c| ≤ |-(Ltil - uctM τ₀)| + |ctTheta1 (-1) / c| := abs_sub _ _
        _ = |Ltil - uctM τ₀| + |ctTheta1 (-1) / c| := by rw [abs_neg]
    have h2 : |ctTheta1 (-1) / c| ≤ (|ctTheta1 (-1)| / Sw) * c ^ (-(1 / 3 : ℝ)) * L := by
      have hcinv_split : c⁻¹ = c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
      rw [abs_div, abs_of_pos hc0, div_eq_mul_inv, hcinv_split]
      calc |ctTheta1 (-1)| * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)))
          = (|ctTheta1 (-1)| / Sw) * c ^ (-(1 / 3 : ℝ)) * (Sw * c ^ (-(2 / 3 : ℝ))) := by
              field_simp [hSw.ne']
        _ ≤ (|ctTheta1 (-1)| / Sw) * c ^ (-(1 / 3 : ℝ)) * L := by gcongr
    have h3 : c ^ (-(3 / 4 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
    calc |uctM τ₀ - L| ≤ C1 * c ^ (-(3 / 4 : ℝ)) * L + (|ctTheta1 (-1)| / Sw) * c ^ (-(1 / 3 : ℝ)) * L :=
          h1.trans (add_le_add hLtil_sub_m h2)
      _ ≤ C1 * c ^ (-(1 / 3 : ℝ)) * L + (|ctTheta1 (-1)| / Sw) * c ^ (-(1 / 3 : ℝ)) * L := by gcongr
      _ = C4 * c ^ (-(1 / 3 : ℝ)) * L := by dsimp only [C4]; ring
  have hC1_Cr : C1 ≤ C_r := (le_max_left _ _).trans (le_max_left _ _)
  have hC2_Cr : C2 ≤ C_r := (le_max_right _ _).trans (le_max_left _ _)
  have hC3_Cr : C3 ≤ C_r := (le_max_left _ _).trans (le_max_right _ _)
  have hC4_Cr : C4 ≤ C_r := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hτ0_pos, hy10,
    hLtil_sub_m.trans (by gcongr),
    hΔcurv_le.trans (by gcongr),
    by rw [hv1_eq]; unfold stripDeltaCurv; ring,
    hlogJ_le.trans (by gcongr),
    hm_sub_L.trans (by gcongr)⟩

/-- Complex saddle factor bound `‖e^{B_c(i τ₀)} Φ̂_c^{CE}(1 - i τ₀) - 1‖ ≤ C_z * c⁻¹ * √L`. -/
lemma hhatMid_saddle_cplx_factor {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ C_z c₀ : ℝ, 0 ≤ C_z ∧ 16 ≤ c₀ ∧
      ∀ {c τ L : ℝ}, c₀ ≤ c → 0 < τ → τ ≤ 1 / 4 → τ ≤ 2 * Real.sqrt L → L ≤ 1 →
        let L1 := fctWarpL1K .ce h (-1) c
        let α := fctWarpAlphaK .ce h (-1) c
        ‖Complex.exp (binetDiff c (Complex.I * (τ : ℂ))) *
            fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) - 1‖ ≤
          C_z * c⁻¹ * Real.sqrt L := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨M, cΦ, hM0, hΦ⟩ := fctPhiHat_band_taylorK .ce hK4 hD
  refine ⟨Real.exp (1 / 12) + 4 * M + Real.exp (1 / 12) * 4 * M, max 16 cΦ, by positivity, le_max_left _ _,
    fun {c τ L} hc hτ0 hτ14 hτL hL1 => ?_⟩
  have hc16 : 16 ≤ c := (le_max_left 16 cΦ).trans hc
  have hcΦ : cΦ ≤ c := (le_max_right 16 cΦ).trans hc
  have hc1 : 1 ≤ c := by linarith only [hc16]
  have hc0 : 0 < c := by linarith only [hc1]
  have hL0 : 0 ≤ L := by
    by_contra hlt; push Not at hlt
    have hsq0 : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
    linarith only [hτ0, hτL, hsq0]
  have hsqL_le1 : Real.sqrt L ≤ 1 := by rw [Real.sqrt_le_one]; exact hL1
  have hB : ‖Complex.exp (binetDiff c (Complex.I * (τ : ℂ))) - 1‖ ≤ Real.exp (1 / 12) * c⁻¹ * Real.sqrt L := by
    have hre : (Complex.I * (τ : ℂ)).re ≤ 1 / 2 := by simp
    have hnorm : ‖Complex.I * (τ : ℂ)‖ = τ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    have h1 := norm_exp_binetDiff_sub_one_le hc1 hre (by rw [hnorm]; exact hτ14)
    rw [hnorm] at h1
    calc ‖Complex.exp (binetDiff c (Complex.I * (τ : ℂ))) - 1‖
        ≤ Real.exp (1 / 12) * (τ / (3 * c)) := h1
      _ ≤ Real.exp (1 / 12) * ((2 * Real.sqrt L) / (3 * c)) := by gcongr
      _ ≤ Real.exp (1 / 12) * c⁻¹ * Real.sqrt L := by
          have : 0 ≤ Real.exp (1 / 12) * c⁻¹ * Real.sqrt L := by positivity
          have : Real.exp (1 / 12) * (2 * Real.sqrt L / (3 * c)) =
              (2 / 3) * (Real.exp (1 / 12) * c⁻¹ * Real.sqrt L) := by ring
          linarith
  have hP : ‖fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
        (1 - (τ : ℂ) * Complex.I) - 1‖ ≤ 4 * M * c⁻¹ * Real.sqrt L := by
    obtain ⟨-, -, -, -, hq⟩ := hΦ (-1) c rfl hcΦ
    have h1 : ‖fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
        (1 - (τ : ℂ) * Complex.I) - 1‖ ≤ M * c⁻¹ * τ ^ 2 := hq τ
    have hτ2 : τ ^ 2 ≤ 4 * L := by
      have := pow_le_pow_left₀ hτ0.le hτL 2
      rw [mul_pow, Real.sq_sqrt hL0] at this; linarith
    have hL_sq : L ≤ Real.sqrt L := by
      calc L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL0).symm
        _ ≤ Real.sqrt L * 1 := mul_le_mul_of_nonneg_left hsqL_le1 (Real.sqrt_nonneg _)
        _ = Real.sqrt L := mul_one _
    calc _ ≤ M * c⁻¹ * τ ^ 2 := h1
      _ ≤ M * c⁻¹ * (4 * L) := by gcongr
      _ ≤ M * c⁻¹ * (4 * Real.sqrt L) := by gcongr
      _ = 4 * M * c⁻¹ * Real.sqrt L := by ring
  dsimp only
  set z1 := Complex.exp (binetDiff c (Complex.I * (τ : ℂ)))
  set z2 := fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - (τ : ℂ) * Complex.I)
  have hsplit : z1 * z2 - 1 = (z1 - 1) * (z2 - 1) + (z1 - 1) + (z2 - 1) := by ring
  rw [hsplit]
  have hcinv_le1 : c⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact hc1
  have hprod : ‖(z1 - 1) * (z2 - 1)‖ ≤ Real.exp (1 / 12) * 4 * M * c⁻¹ * Real.sqrt L := by
    rw [norm_mul]
    calc ‖z1 - 1‖ * ‖z2 - 1‖
        ≤ (Real.exp (1 / 12) * c⁻¹ * Real.sqrt L) * (4 * M * c⁻¹ * Real.sqrt L) :=
          mul_le_mul hB hP (norm_nonneg _) (by positivity)
      _ = (Real.exp (1 / 12) * 4 * M * c⁻¹ * Real.sqrt L) * (c⁻¹ * Real.sqrt L) := by ring
      _ ≤ (Real.exp (1 / 12) * 4 * M * c⁻¹ * Real.sqrt L) * (1 * 1) := by gcongr
      _ = Real.exp (1 / 12) * 4 * M * c⁻¹ * Real.sqrt L := by ring
  calc ‖(z1 - 1) * (z2 - 1) + (z1 - 1) + (z2 - 1)‖
      ≤ ‖(z1 - 1) * (z2 - 1) + (z1 - 1)‖ + ‖z2 - 1‖ := norm_add_le _ _
    _ ≤ ‖(z1 - 1) * (z2 - 1)‖ + ‖z1 - 1‖ + ‖z2 - 1‖ := by linarith [norm_add_le ((z1 - 1) * (z2 - 1)) (z1 - 1)]
    _ ≤ Real.exp (1 / 12) * 4 * M * c⁻¹ * Real.sqrt L + Real.exp (1 / 12) * c⁻¹ * Real.sqrt L +
          4 * M * c⁻¹ * Real.sqrt L := by linarith [hprod, hB, hP]
    _ = (Real.exp (1 / 12) + 4 * M + Real.exp (1 / 12) * 4 * M) * c⁻¹ * Real.sqrt L := by ring

/-! ### 3. Headline theorem: Bleistein coefficient bounds `(α₁, γ₁)` and `(A, B)` -/

set_option maxHeartbeats 800000 in
/-- **Bleistein coefficient bounds on the `ĥ` middle band** (`fct:ce-band`, step 2a):
for every `K₄ ≥ 1`, CE datum `h : FctWarpSolveStmtK .ce K4`, and **every `S_w > 0`**,
there exist `C_B ≥ 0` and `c₀ ≥ 15000` such that for all `c ≥ c₀` and
`π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c`, setting `u₀ = 2 √v̂`, `x = û + ρ²/4`,
`A = hhatMidCoeffA`, `B = hhatMidCoeffB`, `α₁ = hhatMidAlpha1`, `γ₁ = hhatMidGamma1`:

1. `MidChartGeomK .ce h (-1) c L (π² S_w)` holds;
2. `hhatMidSmAmp K4 c L1 α L u₀ = 1 + A u₀² + i B u₀`;
3. `-3 L ≤ α₁ ã ≤ -L / 4`, `A ≤ 0`, and `(1/16) L ≤ -2 A (-x) ≤ 1/2` (with `v̂ / 2 ≤ -x ≤ v̂`);
4. `|γ₁ √ã| ≤ C_B c⁻¹ √L`, `|B| ≤ C_B c⁻¹ √L / √v̂`, and `|B| ≤ C_B c⁻¹ / √v̂`. -/
theorem hhatMid_bleistein_coeff_bounds {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {S_w : ℝ} (hSw : 0 < S_w) :
    ∃ C_B c₀ : ℝ, 0 ≤ C_B ∧ 15000 ≤ c₀ ∧
      ∀ {c L : ℝ}, c₀ ≤ c →
        π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
        let L1 := fctWarpL1K .ce h (-1) c
        let α := fctWarpAlphaK .ce h (-1) c
        let S := concreteBoxSK .ce K4 (-1) c
        let ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
        let ρ := hhatMidRho K4 c L α
        let v := -(winUhatK .ce K4 (-1) c α L)
        let x := winUhatK .ce K4 (-1) c α L + ρ ^ 2 / 4
        let u₀ := hhatMidSaddleU K4 c L α
        let A := hhatMidCoeffA K4 c L1 α L
        let B := hhatMidCoeffB K4 c L1 α L
        let α₁ := hhatMidAlpha1 K4 c L1 α L
        let γ₁ := hhatMidGamma1 K4 c L1 α L
        MidChartGeomK .ce h (-1) c L (π ^ 2 * S_w) ∧
        hhatMidSmAmp K4 c L1 α L u₀ = 1 + (A : ℂ) * (u₀ : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u₀ : ℂ) ∧
        -(3 * L) ≤ α₁ * ã ∧ α₁ * ã ≤ -(L / 4) ∧
        v / 2 ≤ -x ∧ -x ≤ v ∧
        A ≤ 0 ∧ (1 / 16 : ℝ) * L ≤ -(2 * A * (-x)) ∧ -(2 * A * (-x)) ≤ 1 / 2 ∧
        |γ₁ * Real.sqrt ã| ≤ C_B * c⁻¹ * Real.sqrt L ∧
        |B| ≤ C_B * c⁻¹ * Real.sqrt L / Real.sqrt v ∧
        |B| ≤ C_B * c⁻¹ / Real.sqrt v := by
  have hSw_pi : 0 < π ^ 2 * S_w := by have := Real.pi_pos; positivity
  obtain ⟨c_geom, hc_geom15, hgeom⟩ := mid_chart_geom_propsK .ce hK4 h hSw_pi
  obtain ⟨C_r, c_r, hCr0, _, hreal⟩ := hhatMid_saddle_real_factors hK4 h hSw_pi
  obtain ⟨C_z, c_z, hCz0, _, hcplx⟩ := hhatMid_saddle_cplx_factor hK4 h
  set v_min : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (π ^ 2 * S_w) with hvmin_def
  have hvmin_pos : 0 < v_min := by positivity
  set K_s : ℝ := 3 * C_r + 16 * K4 + 4 with hKs_def
  have hKs0 : 0 ≤ K_s := by positivity
  have hev : ∀ᶠ c : ℝ in atTop,
      c_geom ≤ c ∧ c_r ≤ c ∧ c_z ≤ c ∧ (15000 : ℝ) ≤ c ∧
      C_r * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 20 ∧
      K_s * c ^ (-(1 / 4 : ℝ)) ≤ 1 / 200 ∧
      (C_z / (π * Real.sqrt S_w)) * c ^ (-(2 / 3 : ℝ)) ≤ 1 / 1000 ∧
      c ^ (-(4 / 3 : ℝ)) ≤ v_min / 2 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))))))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul C_r
        |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul K_s
        |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul
        (C_z / (π * Real.sqrt S_w)) |>.eventually (Iic_mem_nhds (by norm_num))
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).eventually (Iic_mem_nhds (by positivity))
  obtain ⟨c1, hc1⟩ := eventually_atTop.mp hev
  refine ⟨C_z, max 15000 c1, hCz0, le_max_left _ _, fun {c L} hc hL_lo hL_hi => ?_⟩
  obtain ⟨hc_geom, hc_r, hc_z, hc15, hCr_sm, hKs_sm, hCz_sm, hc43_vmin⟩ := hc1 c ((le_max_right _ _).trans hc)
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1_ge : 1 ≤ c := by linarith only [hc15]
  have hδ0 : 0 ≤ physDelta c := by unfold physDelta; exact hankelEdgeM_nonneg (by positivity)
  have hL_3δ : L ≤ 3 * physDelta c := by linarith only [hL_hi, hδ0]
  have hg := hgeom hε hc_geom hL_lo hL_3δ
  have hL0 : 0 < L := lt_of_lt_of_le (mul_pos hSw_pi (Real.rpow_pos_of_pos hc0 _)) hL_lo
  have hL_le1 : L ≤ 1 := by
    have hc12 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ^ 2 ≤ c := by linarith only [hc15]
      have h2 : (100 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) hc0.le]; linarith
      rw [Real.rpow_neg hc0.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith only [hg.hL_ub, hc12]
  have hL_le003 : L ≤ 3 / 100 := by
    have hc12 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 100 := by
      have h2 : (100 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) hc0.le]; linarith
      rw [Real.rpow_neg hc0.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith only [hg.hL_ub, hc12]
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set S := concreteBoxSK .ce K4 (-1) c
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  set τ₀ := concreteTau0 (-1) c S (L, α)
  set Ltil := L - ctTheta1 (-1) / c
  set Φ'' := deriv (fun τ => fctPhTau (concretePhiTildeK .ce K4 (-1) c) τ (L, α)) τ₀
  set ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
  set ρ := hhatMidRho K4 c L α
  set v := -(winUhatK .ce K4 (-1) c α L)
  set x := winUhatK .ce K4 (-1) c α L + ρ ^ 2 / 4
  set u₀ := hhatMidSaddleU K4 c L α
  set A := hhatMidCoeffA K4 c L1 α L
  set B := hhatMidCoeffB K4 c L1 α L
  set α₁ := hhatMidAlpha1 K4 c L1 α L
  set γ₁ := hhatMidGamma1 K4 c L1 α L
  -- Extract saddle geometry, exact saddle identity, real factor bounds, and complex factor bound
  have hsg := mid_chart_saddle_geomK .ce hK4 hε hSw_pi h hg
  dsimp only at hsg
  obtain ⟨_, _, _, _, _, hτ0_pos, hτ0_184, _, hτ0_hi, hLtil_pos, hΦ2_pos, _, _, _, _, _⟩ := hsg
  have hsid := hhatMid_saddle_id hK4 hSw_pi h hg
  dsimp only at hsid
  obtain ⟨_, hy10, hLtil_m, hΔcurv, hv1_eq, hlogJ, hm_L⟩ := hreal hc_r hL_lo hL_hi hg
  have hτ0_14 : τ₀ ≤ 1 / 4 := by
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith only [hy10, hpi, hτ0_pos]
  have hτ0_hi' : τ₀ ≤ 2 * Real.sqrt L := by rwa [Real.sqrt_eq_rpow]
  have hz_bd := hcplx hc_z hτ0_pos hτ0_14 hτ0_hi' hL_le1
  dsimp only at hz_bd
  -- 1. Bound `R_tot = G(τ₀) * exp(s_tot)`
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hα_τ2 : |α| ≤ τ₁ ^ 2 := by rw [hτ₁_sq]; exact hg.hα
  have hτ0_2τ1 : τ₀ ≤ 2 * τ₁ := by linarith only [hτ0_184, Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))]
  have hIosc_eq := hhatIoscD_ratio_eq h hK4 hc0 hg.hτD hα_τ2 hτ0_pos hτ0_2τ1
  have hG_eq := hhatDualG_eq hτ0_pos
  have hG_bds := hhatDualG_bounds_sharp (y := π * τ₀ / 2) (by have := Real.pi_pos; positivity) hy10
  set G := (π * τ₀ / 2) * Real.tanh (π * τ₀ / 2) / (3 * ceEll (π * τ₀ / 2))
  set Jrad := Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ''))
  have hJrad_pos : 0 < Jrad := mul_pos (Real.sqrt_pos.mpr (div_pos hLtil_pos (uctM_pos hτ0_pos)))
    (Real.sqrt_pos.mpr (div_pos (uctMderiv_pos hτ0_pos) hΦ2_pos))
  set s_tot : ℝ := (Ltil - uctM τ₀) + Real.log Jrad + (-K4 * τ₀ ^ 4 + v1 .ce K4 c τ₁ τ₀ + α * τ₀ ^ 2)
  set R_tot : ℝ := Real.exp (Ltil - uctM τ₀) * Jrad * (hhatIoscD h c (uctM τ₀) / uctIflHhat (uctM τ₀))
  have hR_eq : R_tot = G * Real.exp s_tot := by
    have hIosc_G : hhatIoscD h c (uctM τ₀) / uctIflHhat (uctM τ₀) =
        G * Real.exp (-K4 * τ₀ ^ 4 + v1 .ce K4 c τ₁ τ₀ + α * τ₀ ^ 2) := by
      rw [hIosc_eq, hG_eq]
    dsimp only [R_tot, s_tot]
    rw [hIosc_G]
    conv_rhs => rw [Real.exp_add, Real.exp_add, Real.exp_log hJrad_pos]
    ring
  -- Bound `|s_tot| ≤ (1/200) * L`
  have hτ0_sq_le : τ₀ ^ 2 ≤ 4 * L := by
    have := pow_le_pow_left₀ hτ0_pos.le hτ0_hi' 2
    rw [mul_pow, Real.sq_sqrt hL0.le] at this; linarith
  have hK4_τ4 : K4 * τ₀ ^ 4 ≤ 16 * K4 * c ^ (-(1 / 4 : ℝ)) * L := by
    have hτ2_c : τ₀ ^ 2 ≤ 4 * c ^ (-(1 / 2 : ℝ)) := by
      have := pow_le_pow_left₀ hτ0_pos.le hτ0_2τ1 2; rw [mul_pow, hτ₁_sq] at this; linarith
    have hc12_14 : c ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
    calc K4 * τ₀ ^ 4 = K4 * τ₀ ^ 2 * τ₀ ^ 2 := by ring
      _ ≤ K4 * (4 * c ^ (-(1 / 2 : ℝ))) * (4 * L) := by gcongr
      _ ≤ K4 * (4 * c ^ (-(1 / 4 : ℝ))) * (4 * L) := by gcongr
      _ = 16 * K4 * c ^ (-(1 / 4 : ℝ)) * L := by ring
  have hα_τ2_le : |α * τ₀ ^ 2| ≤ 4 * c ^ (-(1 / 4 : ℝ)) * L := by
    have hc12_14 : c ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
    rw [abs_mul, abs_of_nonneg (sq_nonneg τ₀)]
    calc |α| * τ₀ ^ 2 ≤ c ^ (-(1 / 2 : ℝ)) * (4 * L) := mul_le_mul hg.hα hτ0_sq_le (sq_nonneg _) (by positivity)
      _ ≤ c ^ (-(1 / 4 : ℝ)) * (4 * L) := by gcongr
      _ = 4 * c ^ (-(1 / 4 : ℝ)) * L := by ring
  have hs_abs : |s_tot| ≤ (1 / 200 : ℝ) * L := by
    have hc34_14 : c ^ (-(3 / 4 : ℝ)) ≤ c ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
    have h1 : |Ltil - uctM τ₀| ≤ C_r * c ^ (-(1 / 4 : ℝ)) * L := hLtil_m.trans (by gcongr)
    have h2 : |v1 .ce K4 c τ₁ τ₀| ≤ C_r * c ^ (-(1 / 4 : ℝ)) * L := by
      rw [hv1_eq, abs_neg]; exact hΔcurv
    have h3 : |-K4 * τ₀ ^ 4| ≤ 16 * K4 * c ^ (-(1 / 4 : ℝ)) * L := by
      rw [show -K4 * τ₀ ^ 4 = -(K4 * τ₀ ^ 4) by ring, abs_neg, abs_of_nonneg (by positivity)]
      exact hK4_τ4
    have htri : |s_tot| ≤ |Ltil - uctM τ₀| + |Real.log Jrad| + |-K4 * τ₀ ^ 4| +
        |v1 .ce K4 c τ₁ τ₀| + |α * τ₀ ^ 2| := by
      dsimp only [s_tot]
      have a1 := abs_add_le ((Ltil - uctM τ₀) + Real.log Jrad) (-K4 * τ₀ ^ 4 + v1 .ce K4 c τ₁ τ₀ + α * τ₀ ^ 2)
      have a2 := abs_add_le (Ltil - uctM τ₀) (Real.log Jrad)
      have a3 := abs_add_le (-K4 * τ₀ ^ 4 + v1 .ce K4 c τ₁ τ₀) (α * τ₀ ^ 2)
      have a4 := abs_add_le (-K4 * τ₀ ^ 4) (v1 .ce K4 c τ₁ τ₀)
      linarith
    calc |s_tot| ≤ C_r * c ^ (-(1 / 4 : ℝ)) * L + C_r * c ^ (-(1 / 4 : ℝ)) * L +
            16 * K4 * c ^ (-(1 / 4 : ℝ)) * L + C_r * c ^ (-(1 / 4 : ℝ)) * L +
            4 * c ^ (-(1 / 4 : ℝ)) * L := by linarith only [htri, h1, hlogJ, h3, h2, hα_τ2_le]
      _ = (K_s * c ^ (-(1 / 4 : ℝ))) * L := by dsimp only [K_s]; ring
      _ ≤ (1 / 200 : ℝ) * L := mul_le_mul_of_nonneg_right hKs_sm hL0.le
  -- From `|s_tot| ≤ (1/200) * L ≤ 1/2`, get `1 - (1/100) * L ≤ exp(s_tot) ≤ 1 + (1/100) * L`
  have hexp_bds : 1 - (1 / 100 : ℝ) * L ≤ Real.exp s_tot ∧ Real.exp s_tot ≤ 1 + (1 / 100 : ℝ) * L := by
    have hs_ab := abs_le.mp hs_abs
    have hs1 : s_tot ≤ 1 := by linarith only [hs_ab.2, hL_le1]
    have hlo : 1 + s_tot ≤ Real.exp s_tot := by linarith [Real.add_one_le_exp s_tot]
    have hhi : Real.exp s_tot ≤ 1 + s_tot + s_tot ^ 2 := by
      have := Real.exp_bound (x := s_tot) (n := 2) (by rw [abs_le]; constructor <;> linarith only [hs_ab.1, hs_ab.2, hL_le1])
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at this
      have h3 := (abs_le.mp this).2
      have hsq : |s_tot| ^ 2 = s_tot ^ 2 := sq_abs s_tot
      rw [hsq] at h3
      have hnn : 0 ≤ s_tot ^ 2 := sq_nonneg s_tot
      nlinarith only [h3, hnn]
    have hs2 : s_tot ^ 2 ≤ (1 / 200 : ℝ) * L := by
      have := pow_le_pow_left₀ (abs_nonneg s_tot) hs_abs 2
      rw [sq_abs] at this
      nlinarith only [this, hL0, hL_le1]
    exact ⟨by linarith only [hlo, hs_ab.1, hL0], by linarith only [hhi, hs_ab.2, hs2]⟩
  -- Compare `uctM τ₀` with `L`: `0.95 * L ≤ uctM τ₀ ≤ 1.05 * L`
  have hm_comp : (19 / 20 : ℝ) * L ≤ uctM τ₀ ∧ uctM τ₀ ≤ (21 / 20 : ℝ) * L := by
    have hm1 : |uctM τ₀ - L| ≤ (1 / 20 : ℝ) * L :=
      hm_L.trans (mul_le_mul_of_nonneg_right hCr_sm hL0.le)
    have hm2 := abs_le.mp hm1
    exact ⟨by linarith only [hm2.1], by linarith only [hm2.2]⟩
  -- Bounds on `G`: `1 - 2.1 * L ≤ G ≤ 1 - 0.26125 * L`
  have hG_lo : 1 - (21 / 10 : ℝ) * L ≤ G := by
    have h1 : 1 - 2 * uctM τ₀ ≤ G := hG_bds.1
    linarith only [h1, hm_comp.2]
  have hG_hi : G ≤ 1 - (209 / 800 : ℝ) * L := by
    have h1 : G ≤ 1 - 11 / 40 * uctM τ₀ := hG_bds.2
    linarith only [h1, hm_comp.1]
  have hG_nn : 0 ≤ G := by linarith only [hG_lo, hL_le003]
  -- Bounds on `R_tot`: `1 - 2.2 * L ≤ R_tot ≤ 1 - 0.25125 * L` and `0 ≤ R_tot ≤ 1`
  have hR_hi : R_tot ≤ 1 - (201 / 800 : ℝ) * L := by
    rw [hR_eq]
    have h1 : G * Real.exp s_tot ≤ (1 - (209 / 800 : ℝ) * L) * (1 + (1 / 100 : ℝ) * L) :=
      mul_le_mul hG_hi hexp_bds.2 (Real.exp_pos _).le (by linarith only [hL_le003])
    nlinarith only [h1, hL0, sq_nonneg L]
  have hR_lo : 1 - (22 / 10 : ℝ) * L ≤ R_tot := by
    rw [hR_eq]
    have h1 : (1 - (21 / 10 : ℝ) * L) * (1 - (1 / 100 : ℝ) * L) ≤ G * Real.exp s_tot :=
      mul_le_mul hG_lo hexp_bds.1 (by linarith only [hL_le003]) hG_nn
    nlinarith only [h1, hL0, sq_nonneg L]
  have hR_nn : 0 ≤ R_tot := by linarith only [hR_lo, hL_le003]
  have hR_le1 : R_tot ≤ 1 := by linarith only [hR_hi, hL0]
  -- 2. Combine with `z_cplx`
  set z_cplx : ℂ := Complex.exp (binetDiff c (Complex.I * (τ₀ : ℂ))) *
    fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ₀ : ℂ) * Complex.I)
  have hSm_eq : hhatMidSmAmp K4 c L1 α L u₀ = (R_tot : ℂ) * z_cplx := by
    dsimp only [R_tot, Jrad, z_cplx, u₀, L1, α, S, τ₀, Ltil, Φ'']
    rw [hsid]; ring
  have hz_L : C_z * c⁻¹ * Real.sqrt L ≤ (1 / 1000 : ℝ) * L := by
    have hsqL_lo : π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hL_lo
      have h2 : Real.sqrt (π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ))) = π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le,
          Real.sqrt_eq_rpow (c ^ _), ← Real.rpow_mul hc0.le]; norm_num
      linarith only [h1, h2]
    have hcinv_split : c⁻¹ = c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    have hπSw : 0 < π * Real.sqrt S_w := by have := Real.pi_pos; positivity
    have h1 : C_z * c⁻¹ ≤ (C_z / (π * Real.sqrt S_w)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt L := by
      rw [hcinv_split]
      calc C_z * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)))
          = (C_z / (π * Real.sqrt S_w)) * c ^ (-(2 / 3 : ℝ)) * (π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ))) := by
              field_simp [hπSw.ne']
        _ ≤ (C_z / (π * Real.sqrt S_w)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt L := by gcongr
    calc C_z * c⁻¹ * Real.sqrt L
        ≤ ((C_z / (π * Real.sqrt S_w)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt L) * Real.sqrt L :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = ((C_z / (π * Real.sqrt S_w)) * c ^ (-(2 / 3 : ℝ))) * L := by
          rw [mul_assoc, Real.mul_self_sqrt hL0.le]
      _ ≤ (1 / 1000 : ℝ) * L := mul_le_mul_of_nonneg_right hCz_sm hL0.le
  have hz_re_abs : |z_cplx.re - 1| ≤ (1 / 1000 : ℝ) * L := by
    have h1 : |z_cplx.re - 1| ≤ ‖z_cplx - 1‖ := by
      have := Complex.abs_re_le_norm (z_cplx - 1); simpa using this
    exact h1.trans (hz_bd.trans hz_L)
  have hz_im_abs : |z_cplx.im| ≤ C_z * c⁻¹ * Real.sqrt L := by
    have h1 : |z_cplx.im| ≤ ‖z_cplx - 1‖ := by
      have := Complex.abs_im_le_norm (z_cplx - 1); simpa using this
    exact h1.trans hz_bd
  have hz_re_ab := abs_le.mp hz_re_abs
  -- Real part of `hhatMidSmAmp u₀`
  have hSm_re_eq : (hhatMidSmAmp K4 c L1 α L u₀).re = R_tot * z_cplx.re := by
    rw [hSm_eq, Complex.re_ofReal_mul]
  have hSm_im_eq : (hhatMidSmAmp K4 c L1 α L u₀).im = R_tot * z_cplx.im := by
    rw [hSm_eq, Complex.im_ofReal_mul]
  have hre_hi : (hhatMidSmAmp K4 c L1 α L u₀).re - 1 ≤ -(L / 4) := by
    rw [hSm_re_eq]
    have h1 : R_tot * z_cplx.re ≤ (1 - (201 / 800 : ℝ) * L) * (1 + (1 / 1000 : ℝ) * L) :=
      mul_le_mul hR_hi (by linarith only [hz_re_ab.2]) (by linarith only [hz_re_ab.1, hL_le003])
        (by linarith only [hL_le003])
    nlinarith only [h1, hL0, sq_nonneg L]
  have hre_lo : -(3 * L) ≤ (hhatMidSmAmp K4 c L1 α L u₀).re - 1 := by
    rw [hSm_re_eq]
    have h1 : (1 - (22 / 10 : ℝ) * L) * (1 - (1 / 1000 : ℝ) * L) ≤ R_tot * z_cplx.re :=
      mul_le_mul hR_lo (by linarith only [hz_re_ab.1]) (by linarith only [hL_le003]) hR_nn
    nlinarith only [h1, hL0, sq_nonneg L]
  have him_bd : |(hhatMidSmAmp K4 c L1 α L u₀).im| ≤ C_z * c⁻¹ * Real.sqrt L := by
    rw [hSm_im_eq, abs_mul, abs_of_nonneg hR_nn]
    calc R_tot * |z_cplx.im| ≤ 1 * (C_z * c⁻¹ * Real.sqrt L) :=
          mul_le_mul hR_le1 hz_im_abs (abs_nonneg _) zero_le_one
      _ = C_z * c⁻¹ * Real.sqrt L := one_mul _
  -- 3. Translate into `(α₁, γ₁)` and `(A, B)` and `-x = v - ρ²/4`
  have hmul := hhatMidAlpha1_mul_atil (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hc0 hg.hv_pos
  dsimp only at hmul
  have hα1_lo : -(3 * L) ≤ α₁ * ã := by rw [hmul.1]; exact hre_lo
  have hα1_hi : α₁ * ã ≤ -(L / 4) := by rw [hmul.1]; exact hre_hi
  have hγ1_bd : |γ₁ * Real.sqrt ã| ≤ C_z * c⁻¹ * Real.sqrt L := by rw [hmul.2.1]; exact him_bd
  have hv_min_le : v_min ≤ v := by
    have h1 : v_min ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
      have hc_id : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hc0]; norm_num
      calc v_min = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
              (π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ))) := by
            dsimp only [v_min]
            calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (π ^ 2 * S_w)
                = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) *
                    (π ^ 2 * S_w) := by rw [hc_id, mul_one]
              _ = _ := by ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by gcongr
    exact h1.trans hg.hv_comp.1
  have hv_pos : 0 < v := hg.hv_pos
  have hρ_le : ρ ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by
    dsimp only [ρ]; unfold hhatMidRho
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hV0_ge1 : (1 : ℝ) ≤ concreteInnerVK .ce K4 (-1) c L α 0 := by linarith only [hg.hV0_lo]
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / concreteInnerVK .ce K4 (-1) c L α 0
        ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / 1 := by gcongr
      _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by rw [div_one]; gcongr
  have hρ2_4 : ρ ^ 2 / 4 ≤ v / 2 := by
    have hV0_pos : 0 < concreteInnerVK .ce K4 (-1) c L α 0 := by linarith only [hg.hV0_lo]
    have hρ_pos : 0 ≤ ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
    have h1 : ρ ^ 2 ≤ 4 * c ^ (-(4 / 3 : ℝ)) := by
      have hsq := pow_le_pow_left₀ hρ_pos hρ_le 2
      have hc43 : (c ^ (-(2 / 3 : ℝ))) ^ 2 = c ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      rw [mul_pow, hc43] at hsq; linarith
    linarith only [h1, hc43_vmin, hv_min_le]
  have hnegx_eq : -x = v - ρ ^ 2 / 4 := by dsimp only [x, v]; ring
  have hnegx_lo : v / 2 ≤ -x := by rw [hnegx_eq]; linarith only [hρ2_4]
  have hnegx_hi : -x ≤ v := by rw [hnegx_eq]; linarith [sq_nonneg ρ]
  have hu0_sq : u₀ ^ 2 = 4 * v := by
    dsimp only [u₀]; unfold hhatMidSaddleU; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
  have hA_eq : A * (4 * v) = (hhatMidSmAmp K4 c L1 α L u₀).re - 1 := by
    rw [← hu0_sq]; exact hmul.2.2.1
  have hA_le0 : A ≤ 0 := by
    have h1 : A * (4 * v) ≤ -(L / 4) := by rw [hA_eq]; exact hre_hi
    have h4v : 0 < 4 * v := by linarith only [hv_pos]
    nlinarith only [h1, h4v, hL0]
  have hnegA_lo : L / (16 * v) ≤ -A := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * v)]
    linarith only [hA_eq, hre_hi]
  have hnegA_hi : -A ≤ 3 * L / (4 * v) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * v)]
    linarith only [hA_eq, hre_lo]
  have h2Ax_lo : (1 / 16 : ℝ) * L ≤ -(2 * A * (-x)) := by
    have hnegA_nn : 0 ≤ -A := by linarith only [hA_le0]
    calc (1 / 16 : ℝ) * L = 2 * (L / (16 * v)) * (v / 2) := by field_simp [hv_pos.ne']
      _ ≤ 2 * (-A) * (-x) := mul_le_mul (mul_le_mul_of_nonneg_left hnegA_lo (by norm_num)) hnegx_lo
            (by positivity) (by positivity)
      _ = -(2 * A * (-x)) := by ring
  have h2Ax_hi : -(2 * A * (-x)) ≤ 1 / 2 := by
    have hnegA_nn : 0 ≤ -A := by linarith only [hA_le0]
    calc -(2 * A * (-x)) = 2 * (-A) * (-x) := by ring
      _ ≤ 2 * (3 * L / (4 * v)) * v := mul_le_mul (mul_le_mul_of_nonneg_left hnegA_hi (by norm_num)) hnegx_hi
            (by linarith only [hnegx_lo, hv_pos]) (by positivity)
      _ = 3 / 2 * L := by field_simp [hv_pos.ne']; norm_num
      _ ≤ 1 / 2 := by linarith only [hL_le003]
  have hB_bd1 : |B| ≤ C_z * c⁻¹ * Real.sqrt L / Real.sqrt v := by
    have hsqv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hBeq : B = (hhatMidSmAmp K4 c L1 α L u₀).im / (2 * Real.sqrt v) := rfl
    rw [hBeq, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt v)]
    calc |(hhatMidSmAmp K4 c L1 α L u₀).im| / (2 * Real.sqrt v)
        ≤ (C_z * c⁻¹ * Real.sqrt L) / (2 * Real.sqrt v) :=
          div_le_div_of_nonneg_right him_bd (by positivity)
      _ ≤ C_z * c⁻¹ * Real.sqrt L / Real.sqrt v := by
          have hnn : 0 ≤ C_z * c⁻¹ * Real.sqrt L / Real.sqrt v := by positivity
          have heq : (C_z * c⁻¹ * Real.sqrt L) / (2 * Real.sqrt v) =
              (1 / 2) * (C_z * c⁻¹ * Real.sqrt L / Real.sqrt v) := by ring
          linarith only [hnn, heq]
  have hB_bd2 : |B| ≤ C_z * c⁻¹ / Real.sqrt v := by
    have hsq1 : Real.sqrt L ≤ 1 := by rw [Real.sqrt_le_one]; exact hL_le1
    exact hB_bd1.trans (by
      calc C_z * c⁻¹ * Real.sqrt L / Real.sqrt v
          ≤ C_z * c⁻¹ * 1 / Real.sqrt v := by gcongr
        _ = C_z * c⁻¹ / Real.sqrt v := by rw [mul_one])
  exact ⟨hg, hhatMidSmAmp_at_saddleU hg.hv_pos, hα1_lo, hα1_hi, hnegx_lo, hnegx_hi,
    hA_le0, h2Ax_lo, h2Ax_hi, hγ1_bd, hB_bd1, hB_bd2⟩

/-- info: 'FormalResearch.SignUncertainty.hhatDualG_bounds_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatDualG_bounds_sharp

/-- info: 'FormalResearch.SignUncertainty.hhatMid_bleistein_coeff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_bleistein_coeff_bounds

end FormalResearch.SignUncertainty
