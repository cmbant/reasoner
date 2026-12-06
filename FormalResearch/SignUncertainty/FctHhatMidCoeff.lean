/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidCoeffBounds
public import FormalResearch.SignUncertainty.FctHhatStmt

/-!
# `ĥ` middle band: Airy-energy main lower bound and conditional assembly into `FctHhatMidStmt`

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of `fct:ce-band`, middle band
`π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`.

This module proves:
* **`hhatMid_main_lower`**: for every `K₄ ≥ 1`, CE datum `h : FctWarpSolveStmtK .ce K4`, and
  **every `S_w > 0`**, there exist `c_* > 0` and `c₀ ≥ 15000` such that on
  `π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c`, the leading Bleistein Airy-energy term
  `hhatMidPrefac * e^{-ρ³/12} * (hhatReg_halfline_re closed form at A, B)` is bounded below by
  `c_* * c⁻¹ * √L` (via `hhatMid_bleistein_coeff_bounds`, `hhatReg_rhs_lower`, and
  `hhatAiry_energy_lower`).
* **`HhatMidCutoffTailStmt`** and **`HhatMidDivRemStmt`**: the exact statements of the two
  Step 3 bounds (cutoff tail `O(c^{-5/2})` and divided remainder `O(c^{-13/8})`), proved in `FctHhatMidRem`.
* **`fctHhatMid_of_remainders`**: combines `hhatMid_chart_pullback`, `hhatMid_bleistein_split`,
  and `hhatMid_main_lower` with `HhatMidCutoffTailStmt h` and `HhatMidDivRemStmt h` to prove
  `FctHhatMidStmt h`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. Main Airy-energy lower bound (`hhatMid_main_lower`) -/

/-- **Main Airy-energy lower bound on the `ĥ` middle band** (`fct:ce-band`, step 2b):
for every `K₄ ≥ 1`, CE datum `h : FctWarpSolveStmtK .ce K4`, and **every `S_w > 0`**,
there exist `c_* > 0` and `c₀ ≥ 15000` such that for all `c ≥ c₀` and
`π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c`, the leading regularised Bleistein Airy-energy term
(at `A = hhatMidCoeffA`, `B = hhatMidCoeffB`, `ρ = hhatMidRho`, `x = û + ρ²/4`) satisfies
`≥ c_* * (c⁻¹ * √L)`. -/
theorem hhatMid_main_lower {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    {S_w : ℝ} (hSw : 0 < S_w) :
    ∃ cstar c₀ : ℝ, 0 < cstar ∧ 15000 ≤ c₀ ∧
      ∀ {c L : ℝ}, c₀ ≤ c →
        π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
        let L1 := fctWarpL1K .ce h (-1) c
        let α := fctWarpAlphaK .ce h (-1) c
        let ρ := hhatMidRho K4 c L α
        let x := winUhatK .ce K4 (-1) c α L + ρ ^ 2 / 4
        let A := hhatMidCoeffA K4 c L1 α L
        let B := hhatMidCoeffB K4 c L1 α L
        cstar * (c⁻¹ * Real.sqrt L) ≤
          hhatMidPrefac K4 c L α * Real.exp (-(ρ ^ 3 / 12)) *
            (1 / 2 * (4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
              ((1 - A * ρ ^ 2 - 2 * A * x - B * ρ) * airyAi x ^ 2 -
                (4 * A * ρ + 2 * B) * (airyAi x * airyAi' x) - 2 * A * airyAi' x ^ 2))) := by
  have hSw_pi : 0 < π ^ 2 * S_w := by have := Real.pi_pos; positivity
  obtain ⟨C_B, c_B, hCB0, hcB15, hcoeff⟩ := hhatMid_bleistein_coeff_bounds hK4 h hSw
  set v_min : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (π ^ 2 * S_w) with hvmin_def
  set w_min : ℝ := v_min / 2 with hwmin_def
  have hvmin_pos : 0 < v_min := by positivity
  have hwmin_pos : 0 < w_min := by positivity
  obtain ⟨cA, hcA_pos, hAiry⟩ := hhatAiry_energy_lower hwmin_pos
  have hCAi_pos : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  set cstar : ℝ := ((π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ))) * Real.exp (-1) *
    (2 * π ^ (3 / 2 : ℝ)) * cA * (1 / (16 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ))) with hcstar_def
  have hcstar_pos : 0 < cstar := by have := Real.pi_pos; positivity
  have hev : ∀ᶠ c : ℝ in atTop,
      c_B ≤ c ∧ (15000 : ℝ) ≤ c ∧
      8 * c ^ (-(2 / 3 : ℝ)) ≤ Real.sqrt w_min ∧
      (2 * C_B / Real.sqrt v_min) * c ^ (-(5 / 3 : ℝ)) ≤ 1 / 4 ∧
      (32 * Real.sqrt 2 * C_B) * c ^ (-(2 / 3 : ℝ)) ≤ π * Real.sqrt S_w ∧
      |ctTheta1 (-1)| * c⁻¹ ≤ 1 / 2 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul 8
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr hwmin_pos))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 3)).const_mul (2 * C_B / Real.sqrt v_min)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (32 * Real.sqrt 2 * C_B)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by have := Real.pi_pos; positivity))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul |ctTheta1 (-1)|
      rw [mul_zero] at ht
      filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop (0 : ℝ)] with c hc hc0
      rwa [Real.rpow_neg_one] at hc
  obtain ⟨c1, hc1⟩ := eventually_atTop.mp hev
  refine ⟨cstar, max 15000 c1, hcstar_pos, le_max_left _ _, fun {c L} hc hL_lo hL_hi => ?_⟩
  obtain ⟨hc_B, hc15, hρ_s, hBρ_le, hBs_le, hθ_le⟩ := hc1 c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hL0 : 0 < L := lt_of_lt_of_le (mul_pos hSw_pi (Real.rpow_pos_of_pos hc0 _)) hL_lo
  obtain ⟨hg, _, hα1_lo, hα1_hi, hnegx_lo, hnegx_hi, hA_le0, _, _, _, hB_bd1, hB_bd2⟩ :=
    hcoeff hc_B hL_lo hL_hi
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set S := concreteBoxSK .ce K4 (-1) c
  set ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
  set ρ := hhatMidRho K4 c L α
  set v := -(winUhatK .ce K4 (-1) c α L)
  set x := winUhatK .ce K4 (-1) c α L + ρ ^ 2 / 4
  set A := hhatMidCoeffA K4 c L1 α L
  set B := hhatMidCoeffB K4 c L1 α L
  set a : ℝ := -A
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith only [hA_le0]
  have hV0_pos : 0 < concreteInnerVK .ce K4 (-1) c L α 0 := by linarith only [hg.hV0_lo]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  have hv_pos : 0 < v := hg.hv_pos
  have hρ_le : ρ ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by
    dsimp only [ρ]; unfold hhatMidRho
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hV0_ge1 : (1 : ℝ) ≤ concreteInnerVK .ce K4 (-1) c L α 0 := by linarith only [hg.hV0_lo]
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / concreteInnerVK .ce K4 (-1) c L α 0
        ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / 1 := by gcongr
      _ ≤ 2 * c ^ (-(2 / 3 : ℝ)) := by rw [div_one]; gcongr
  have hv_min_le : v_min ≤ v := by
    have hc_id : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    have h1 : v_min ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by
      calc v_min = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
              (π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ))) := by
            dsimp only [v_min]
            calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (π ^ 2 * S_w)
                = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) *
                    (π ^ 2 * S_w) := by rw [hc_id, mul_one]
              _ = _ := by ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by gcongr
    exact h1.trans hg.hv_comp.1
  set w : ℝ := -x
  have hw_lo : w_min ≤ w := by dsimp only [w, w_min]; linarith only [hnegx_lo, hv_min_le]
  have hw_pos : 0 < w := lt_of_lt_of_le hwmin_pos hw_lo
  set s : ℝ := Real.sqrt w
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
  have hs_sq : s ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hx_eq : x = -s ^ 2 := by rw [hs_sq]; dsimp only [w]; ring
  have hA_neg : A = -a := by dsimp only [a]; ring
  -- Bounds on `a = -A`: `L / (16 v) ≤ a ≤ 3 L / (4 v)`
  have hmul := hhatMidAlpha1_mul_atil (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hc0 hv_pos
  dsimp only at hmul
  have hu0_sq : hhatMidSaddleU K4 c L α ^ 2 = 4 * v := by
    unfold hhatMidSaddleU; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
  have h4av_eq : 4 * a * v = -(hhatMidAlpha1 K4 c L1 α L * ã) := by
    have h1 : A * (4 * v) = hhatMidAlpha1 K4 c L1 α L * ã := by
      rw [← hu0_sq, hmul.2.2.1, ← hmul.1]
    dsimp only [a]; linarith only [h1]
  have h4av_lo : L / 4 ≤ 4 * a * v := by rw [h4av_eq]; linarith only [hα1_hi]
  have h4av_hi : 4 * a * v ≤ 3 * L := by rw [h4av_eq]; linarith only [hα1_lo]
  have ha_lo : L / (16 * v) ≤ a := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * v)]; linarith only [h4av_lo]
  -- Verify hypotheses of `hhatReg_rhs_lower`:
  -- (1) `4 * a * s² ≤ 1/2`
  have hL_le003 : L ≤ 3 / 100 := by
    have hc12 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 100 := by
      have h2 : (100 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hc0.le]; linarith only [hc15]
      rw [Real.rpow_neg hc0.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith only [hg.hL_ub, hc12]
  have hP : 4 * a * s ^ 2 ≤ 1 / 2 := by
    rw [hs_sq]
    have h1 : 4 * a * w ≤ 4 * a * v := mul_le_mul_of_nonneg_left hnegx_hi (by positivity)
    linarith only [h1, h4av_hi, hL_le003]
  -- (2) `|B| * ρ ≤ 1/4`
  have hBρ : |B| * ρ ≤ 1 / 4 := by
    have hsqv : Real.sqrt v_min ≤ Real.sqrt v := Real.sqrt_le_sqrt hv_min_le
    have h1 : |B| ≤ C_B * c⁻¹ / Real.sqrt v_min :=
      hB_bd2.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hvmin_pos) hsqv)
    have hpow : c⁻¹ * c ^ (-(2 / 3 : ℝ)) = c ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    calc |B| * ρ ≤ (C_B * c⁻¹ / Real.sqrt v_min) * (2 * c ^ (-(2 / 3 : ℝ))) :=
          mul_le_mul h1 hρ_le hρ_pos.le (by positivity)
      _ = (2 * C_B / Real.sqrt v_min) * (c⁻¹ * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = (2 * C_B / Real.sqrt v_min) * c ^ (-(5 / 3 : ℝ)) := by rw [hpow]
      _ ≤ 1 / 4 := hBρ_le
  -- (3) `4 * a * ρ + 2 * |B| ≤ 2 * a * s`
  have hs_lo_v : Real.sqrt v / Real.sqrt 2 ≤ s := by
    dsimp only [s, w]
    rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt hnegx_lo
  have hs_lo_wmin : Real.sqrt w_min ≤ s := Real.sqrt_le_sqrt hw_lo
  have h4aρ : 4 * a * ρ ≤ a * s := by
    have h1 : 4 * ρ ≤ s := by
      calc 4 * ρ ≤ 4 * (2 * c ^ (-(2 / 3 : ℝ))) := by linarith only [hρ_le]
        _ = 8 * c ^ (-(2 / 3 : ℝ)) := by ring
        _ ≤ Real.sqrt w_min := hρ_s
        _ ≤ s := hs_lo_wmin
    nlinarith only [h1, ha0]
  have has_lo_Lv : L / (16 * Real.sqrt 2 * Real.sqrt v) ≤ a * s := by
    have hsqv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
    calc L / (16 * Real.sqrt 2 * Real.sqrt v)
        = (L / (16 * v)) * (Real.sqrt v / Real.sqrt 2) := by
          field_simp [(Real.sqrt_pos.mpr hv_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hv_pos.ne']
          rw [Real.sq_sqrt hv_pos.le]
      _ ≤ a * s := mul_le_mul ha_lo hs_lo_v (by positivity) ha0
  have h2B_le : 2 * |B| ≤ a * s := by
    have hsqL_lo : π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hL_lo
      have h2 : Real.sqrt (π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ))) = π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le,
          Real.sqrt_eq_rpow (c ^ _), ← Real.rpow_mul hc0.le]; norm_num
      linarith only [h1, h2]
    have hcinv_split : c⁻¹ = c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    have hcomp : 2 * C_B * c⁻¹ * Real.sqrt L ≤ L / (16 * Real.sqrt 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.sqrt 2)]
      calc 2 * C_B * c⁻¹ * Real.sqrt L * (16 * Real.sqrt 2)
          = ((32 * Real.sqrt 2 * C_B) * c ^ (-(2 / 3 : ℝ))) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L := by
            rw [hcinv_split]; ring
        _ ≤ (π * Real.sqrt S_w) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L := by gcongr
        _ = (π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ))) * Real.sqrt L := by ring
        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hsqL_lo (Real.sqrt_nonneg _)
        _ = L := Real.mul_self_sqrt hL0.le
    calc 2 * |B| ≤ 2 * (C_B * c⁻¹ * Real.sqrt L / Real.sqrt v) := by linarith only [hB_bd1]
      _ = (2 * C_B * c⁻¹ * Real.sqrt L) / Real.sqrt v := by ring
      _ ≤ (L / (16 * Real.sqrt 2)) / Real.sqrt v := div_le_div_of_nonneg_right hcomp (Real.sqrt_nonneg _)
      _ = L / (16 * Real.sqrt 2 * Real.sqrt v) := by rw [div_div]
      _ ≤ a * s := has_lo_Lv
  have hsm : 4 * a * ρ + 2 * |B| ≤ 2 * a * s := by linarith only [h4aρ, h2B_le]
  -- (4) Airy energy bound `cA * s ≤ s² Ai(-s²)² + Ai'(-s²)²`
  have hE : cA * s ≤ s ^ 2 * airyAi (-s ^ 2) ^ 2 + airyAi' (-s ^ 2) ^ 2 := by
    rw [hs_sq]; exact hAiry hw_lo
  -- Apply `hhatReg_rhs_lower`
  have hrhs := hhatReg_rhs_lower ha0 hρ_pos hs_pos hP hBρ hsm hE
  -- Lower bound the exponential product `exp(-(ρ³/12)) * exp(-(ρ * s²)) ≥ exp(-1)`
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(ρ ^ 3 / 12)) * Real.exp (-(ρ * s ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsg := mid_chart_saddle_geomK .ce hK4 hε hSw_pi h hg
    dsimp only at hsg
    have hρv : ρ * v = L - ctTheta1 (-1) / c := by
      rw [(hhatMidRho_mul_u0_sq_div_four hc0 hv_pos).2]; exact hsg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hρs2 : ρ * s ^ 2 = ρ * v - ρ ^ 3 / 4 := by
      rw [hs_sq]; dsimp only [w, x, v]; ring
    have hθ_abs : -(ctTheta1 (-1) / c) ≤ 1 / 2 := by
      have h1 : |ctTheta1 (-1) / c| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hc0, div_eq_mul_inv]; exact hθ_le
      linarith only [(abs_le.mp h1).1]
    have hρ3_nn : 0 ≤ ρ ^ 3 / 6 := by positivity
    have hcomb : -(ρ ^ 3 / 12) + -(ρ * s ^ 2) = ρ ^ 3 / 6 - (L - ctTheta1 (-1) / c) := by
      rw [hρs2, hρv]; ring
    rw [hcomb]
    linarith only [hρ3_nn, hL_le003, hθ_abs]
  -- Lower bound `hhatMidPrefac`
  have hpref_ge : (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) ≤ hhatMidPrefac K4 c L α := by
    unfold hhatMidPrefac
    have hsqV0 : (1 : ℝ) ≤ Real.sqrt (concreteInnerVK .ce K4 (-1) c L α 0) := by
      rw [Real.le_sqrt zero_le_one hV0_pos.le]; linarith only [hg.hV0_lo]
    have hpos : 0 ≤ (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      have := Real.pi_pos; positivity
    calc _ = (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqV0 hpos
  -- Lower bound `a * s ≥ (1 / (16 √2 * 2^{1/6})) * c^{-1/3} * √L`
  have has_lo_cL : (1 / (16 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ))) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L ≤ a * s := by
    have hv_hi_L : v ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * L := by
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((1 : ℝ) + -(2 / 3 : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      have h1 := hg.hv_comp.2
      calc v ≤ 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := h1
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * L := by rw [h2]
    have hsqv_hi : Real.sqrt v ≤ (2 : ℝ) ^ (1 / 6 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hv_hi_L
      have h2 : Real.sqrt ((2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * L) =
          (2 : ℝ) ^ (1 / 6 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt L := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          Real.sqrt_eq_rpow (c ^ _), ← Real.rpow_mul hc0.le]
        norm_num
      linarith only [h1, h2]
    have hstep : L / (16 * Real.sqrt 2 * ((2 : ℝ) ^ (1 / 6 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt L)) ≤
        L / (16 * Real.sqrt 2 * Real.sqrt v) :=
      div_le_div_of_nonneg_left hL0.le (by positivity) (by gcongr)
    have hsimp : L / (16 * Real.sqrt 2 * ((2 : ℝ) ^ (1 / 6 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt L)) =
        (1 / (16 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ))) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L := by
      have hc_inv : (c ^ (1 / 3 : ℝ))⁻¹ = c ^ (-(1 / 3 : ℝ)) := (Real.rpow_neg hc0.le _).symm
      rw [← hc_inv]
      have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL0).ne'
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have h216_ne : (2 : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by positivity
      have hc13_ne : c ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      field_simp [hsqL_ne, hsq2_ne, h216_ne, hc13_ne]
      exact (Real.sq_sqrt hL0.le).symm
    exact (hsimp ▸ hstep).trans has_lo_Lv
  -- Combine all factors
  have hc_pow : c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) = c⁻¹ := by
    rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
  have hpref_pos : 0 < hhatMidPrefac K4 c L α := by unfold hhatMidPrefac; have := Real.pi_pos; positivity
  calc cstar * (c⁻¹ * Real.sqrt L)
      = ((π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) *
          Real.exp (-1) * (2 * π ^ (3 / 2 : ℝ)) *
          (cA * ((1 / (16 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ))) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L)) := by
        dsimp only [cstar]; rw [← hc_pow]; ring
    _ ≤ hhatMidPrefac K4 c L α * (Real.exp (-(ρ ^ 3 / 12)) * Real.exp (-(ρ * s ^ 2))) *
          (2 * π ^ (3 / 2 : ℝ)) * (cA * (a * s)) := by
        have h1 : ((π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * Real.exp (-1) ≤
            hhatMidPrefac K4 c L α * (Real.exp (-(ρ ^ 3 / 12)) * Real.exp (-(ρ * s ^ 2))) :=
          mul_le_mul hpref_ge hexp_ge (Real.exp_pos _).le hpref_pos.le
        have h2 : cA * ((1 / (16 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ))) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L) ≤
            cA * (a * s) := mul_le_mul_of_nonneg_left has_lo_cL hcA_pos.le
        have h3 : (2 * π ^ (3 / 2 : ℝ)) ≥ 0 := by positivity
        have h4 : 0 ≤ cA * ((1 / (16 * Real.sqrt 2 * (2 : ℝ) ^ (1 / 6 : ℝ))) * c ^ (-(1 / 3 : ℝ)) * Real.sqrt L) := by
          positivity
        have h5 : 0 ≤ hhatMidPrefac K4 c L α * (Real.exp (-(ρ ^ 3 / 12)) * Real.exp (-(ρ * s ^ 2))) *
            (2 * π ^ (3 / 2 : ℝ)) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 h4 h5
    _ = hhatMidPrefac K4 c L α * Real.exp (-(ρ ^ 3 / 12)) *
          (1 / 2 * (4 * π ^ (3 / 2 : ℝ) * Real.exp (-(ρ * s ^ 2)) * (a * (cA * s)))) := by ring
    _ ≤ hhatMidPrefac K4 c L α * Real.exp (-(ρ ^ 3 / 12)) *
          (1 / 2 * (4 * π ^ (3 / 2 : ℝ) * Real.exp (ρ * x) *
            ((1 - A * ρ ^ 2 - 2 * A * x - B * ρ) * airyAi x ^ 2 -
              (4 * A * ρ + 2 * B) * (airyAi x * airyAi' x) - 2 * A * airyAi' x ^ 2))) := by
        rw [hx_eq, hA_neg]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs (by norm_num)) (by positivity)

/-! ### 2. Step 3 remainder interfaces and conditional assembly into `FctHhatMidStmt` -/

/-- Step 3a hypothesis: the regularised Bleistein cutoff tail `(1 - χ_ext) * hhatBleinInt`
contributes `O(c^{-5/2})` to `(hhatWarpC h c L).re` on the middle band. -/
def HhatMidCutoffTailStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∀ S_w : ℝ, 0 < S_w → ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧
    ∀ {c L : ℝ}, c₀ ≤ c →
      π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
      let L1 := fctWarpL1K .ce h (-1) c
      let α := fctWarpAlphaK .ce h (-1) c
      let ρ := hhatMidRho K4 c L α
      let x := winUhatK .ce K4 (-1) c α L + ρ ^ 2 / 4
      let A := hhatMidCoeffA K4 c L1 α L
      let B := hhatMidCoeffB K4 c L1 α L
      |hhatMidPrefac K4 c L α * Real.exp (-(ρ ^ 3 / 12)) *
        (∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u).re| ≤
        C * c ^ (-(5 / 2 : ℝ))

/-- Step 3b hypothesis: the divided-remainder integral on `(0, U_c)` contributes `O(c^{-13/8})`
to `(hhatWarpC h c L).re` on the middle band. -/
def HhatMidDivRemStmt {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) : Prop :=
  ∀ S_w : ℝ, 0 < S_w → ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧
    ∀ {c L : ℝ}, c₀ ≤ c →
      π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 / 4 * physDelta c →
      let L1 := fctWarpL1K .ce h (-1) c
      let α := fctWarpAlphaK .ce h (-1) c
      let V := concreteInnerVK .ce K4 (-1) c L α
      let ρ := hhatMidRho K4 c L α
      let û := winUhatK .ce K4 (-1) c α L
      let A := hhatMidCoeffA K4 c L1 α L
      let B := hhatMidCoeffB K4 c L1 α L
      |hhatMidPrefac K4 c L α *
        (∫ u in Ioo (0 : ℝ) (fctUc c),
          ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
            Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
            (hhatMidSmAmp K4 c L1 α L u - (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)))).re| ≤
        C * c ^ (-(13 / 8 : ℝ))

/-- **Conditional assembly of `FctHhatMidStmt h`**: combines `hhatMid_chart_pullback`,
`hhatMid_bleistein_split`, and `hhatMid_main_lower` with the two Step 3 remainder bounds
(`HhatMidCutoffTailStmt h` and `HhatMidDivRemStmt h`) to conclude `FctHhatMidStmt h`. -/
theorem fctHhatMid_of_remainders {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4)
    (hcut : HhatMidCutoffTailStmt h) (hrem : HhatMidDivRemStmt h) :
    FctHhatMidStmt h := by
  intro S_w hSw
  obtain ⟨C_cusp, C_out, c_pb, hCcusp, hCout, hc_pb15, hpb⟩ := hhatMid_chart_pullback hK4 h hSw
  obtain ⟨cstar, c_ml, hcstar, _, hml⟩ := hhatMid_main_lower hK4 h hSw
  obtain ⟨C_cut, c_cut, hCcut, _, hct⟩ := hcut S_w hSw
  obtain ⟨C_rem, c_rem, hCrem, _, hrm⟩ := hrem S_w hSw
  let C : ℝ := C_cusp + C_out + C_cut + C_rem
  let c₀ : ℝ := max (max c_pb c_ml) (max c_cut c_rem)
  refine ⟨cstar, C, c₀, hcstar, by positivity,
    (by linarith only [hc_pb15] : (60 : ℝ) ≤ c_pb).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun {c L} hc hL_lo hL_hi => ?_⟩
  have hc_pb : c_pb ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_ml : c_ml ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_cut : c_cut ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc_rem : c_rem ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc15 : (15000 : ℝ) ≤ c := hc_pb15.trans hc_pb
  have hc1 : 1 ≤ c := by linarith only [hc15]
  obtain ⟨hg, _, hchi_cont, hSm_cont, hdecomp, hcusp_bd, hout_bd⟩ := hpb hc_pb hL_lo hL_hi
  have hmain := hml hc_ml hL_lo hL_hi
  have hcut_bd := hct hc_cut hL_lo hL_hi
  have hrem_bd := hrm hc_rem hL_lo hL_hi
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set α₁ := hhatMidAlpha1 K4 c L1 α L
  set γ₁ := hhatMidGamma1 K4 c L1 α L
  have hV0_pos : 0 < concreteInnerVK .ce K4 (-1) c L α 0 := by linarith only [hg.hV0_lo]
  have hsplit := (hhatMid_bleistein_split (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L)
    hg.hc0 hV0_pos hchi_cont hSm_cont α₁ γ₁).2.2
  have hresc := hhatMidAlpha1_rescale (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hg.hc0
  rw [hresc.1, hresc.2] at hsplit
  have h158 : c ^ (-(15 / 8 : ℝ)) ≤ c ^ (-(13 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have h52 : c ^ (-(5 / 2 : ℝ)) ≤ c ^ (-(13 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hcusp_le := (abs_le.mp (hcusp_bd.trans (mul_le_mul_of_nonneg_left h158 hCcusp))).1
  have hout_le := (abs_le.mp (hout_bd.trans (mul_le_mul_of_nonneg_left h52 hCout))).1
  have hcut_le := (abs_le.mp (hcut_bd.trans (mul_le_mul_of_nonneg_left h52 hCcut))).2
  have hrem_le := (abs_le.mp hrem_bd).1
  rw [hdecomp, hsplit]
  dsimp only [C]
  linarith only [hmain, hcusp_le, hout_le, hcut_le, hrem_le]

/-- info: 'FormalResearch.SignUncertainty.hhatMid_main_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_main_lower

/-- info: 'FormalResearch.SignUncertainty.fctHhatMid_of_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctHhatMid_of_remainders

end FormalResearch.SignUncertainty
