/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCePreEdgeT1A
public import FormalResearch.SignUncertainty.FctRayTanLower
public import FormalResearch.SignUncertainty.FctDescentRay
public import FormalResearch.SignUncertainty.FctLeftEdgeAxis
public import FormalResearch.SignUncertainty.FctHhatBinetLin
public import FormalResearch.SignUncertainty.StripGExpansion
public import FormalResearch.SignUncertainty.CtOuterDeriv
public import FormalResearch.SignUncertainty.FctWarpAsympWinAux
public import FormalResearch.SignUncertainty.FctKernelCEBand
public import FormalResearch.Asymptotics.BinetRemainder

/-!
# Preparatory estimates for `Ψ_c^{CE}` on the pre-edge ray (`fct:ce-preedge`, Step 1 (b))

Provides strictly absolute bounds for every ingredient entering the real-axis, small-argument
segment, and one-IBP ray estimates of `Ψ_c^{CE}` on `0 < Re w ≤ 13/32`:

* `fctWarpL1K_ce_bounds`: `3 c^{-2/3} ≤ L₁ ≤ 4 c^{-2/3}` for `c ≥ c₀(K₄)` and the uniform
  `phiKill` product bound `L₁ ‖φ_kill(c^{-1/12}, z)‖ ≤ C ‖z‖²` on `0 ≤ Re z, ‖z‖ ≤ 1`.
* `fctRayP_lower_preedge`: strictly absolute lower bound on `‖g_tan(σ + iv) + L₁‖` in
  Case (I) (`c^{-1/3} ≤ σ ≤ 1/2, v ≥ 0`) and Case (II) (`0 < σ ≤ 2 c^{-1/3}, v ≥ 4 c^{-1/3}`).
* `norm_stripG_le_sq` & `norm_deriv_stripG_strip`: `‖g_tan(t)‖ ≤ 2 ‖t‖²` (`‖t‖ ≤ 1/4`) and
  `‖g_tan'(t)‖ ≤ 300 ‖t‖` (`0 ≤ Im t ≤ 1`), `≤ 2` (`1 ≤ Im t`) on `0 < Re t ≤ 1/2`.
* `uR2_abs_le_const` & `norm_deriv_outerH_le_strip`: uniform bound `‖deriv outerH ζ‖ ≤ C`
  on the open strip `0 < Re ζ < 1`.
* `ctHGk_ce_strip_bounds`: two-sided real-axis bound (`≍ s^{-5/2}`) and piecewise norm &
  derivative bounds for `ctHGk .ce (-1)` on `0 < Re ζ ≤ 1/2, 0 ≤ Im ζ`.
* `norm_binetDiff_le_uniform`: `‖binetDiff c ζ‖ ≤ 1 / (4 c)` for all `Re ζ ≤ 1/2`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.Asymptotics
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctPhiKill

namespace FormalResearch.SignUncertainty

/-! ### 1. Size of `L₁` and uniform `L₁ · φ_kill` bound -/

/-- `ceCs * (-airyZero 1) ∈ (3.2, 3.6)`. -/
private lemma ceCs_mul_neg_airyZero_bounds :
    32 / 10 < ceCs * (-airyZero 1) ∧ ceCs * (-airyZero 1) < 36 / 10 := by
  obtain ⟨ha_lo, ha_hi⟩ := airyZero_one
  have hpi_lo : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi_hi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hcs_pos : 0 < ceCs := ceCs_pos
  have hcs_cube : ceCs ^ 3 = π ^ 2 / 3 := by
    unfold ceCs
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ π ^ 2 / 3)]
    norm_num
  have hcs_lo : (14 / 10 : ℝ) < ceCs := by
    by_contra h; push Not at h
    have h1 : ceCs ^ 3 ≤ (14 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hcs_pos.le h 3
    have h2 : (14 / 10 : ℝ) ^ 3 < π ^ 2 / 3 := by nlinarith
    linarith
  have hcs_hi : ceCs < 151 / 100 := by
    by_contra h; push Not at h
    have h1 : (151 / 100 : ℝ) ^ 3 ≤ ceCs ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    have h2 : π ^ 2 / 3 < (151 / 100 : ℝ) ^ 3 := by nlinarith
    linarith
  constructor <;> nlinarith

/-- For the CE warp solution `h`, for `c ≥ c₀(K₄)` we have
`3 c^{-2/3} ≤ L₁ ≤ 4 c^{-2/3}` and `0 < L₁ ≤ 1 / 100`. -/
theorem fctWarpL1K_ce_bounds {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let L1 := fctWarpL1K .ce h (-1) c
      3 * c ^ (-(2 / 3 : ℝ)) ≤ L1 ∧ L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)) ∧ 0 < L1 ∧ L1 ≤ 1 / 100 := by
  have _ := hK4
  set c_pair : ℝ := h.choose_spec.choose
  have hc_pair := fun c (hc : c_pair ≤ c) =>
    fctWarpPairK_spec .ce h (by simp [kindEps] : kindEps .ce (-1)) hc
  obtain ⟨K_L, c_L, hcL1, hL1_bd⟩ := FctSym.physL1_leK .ce (fctWarpT1K .ce h)
    ⟨h.choose, h.choose_spec.choose, fun ε c hε hc => (fctWarpPairK_spec .ce h hε hc).1.2.1⟩
  obtain ⟨hca_lo, hca_hi⟩ := ceCs_mul_neg_airyZero_bounds
  have hpi := Real.pi_pos
  have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
  have h_coeff_eq : π ^ 2 * airyOrderCoeff = ceCs * (-airyZero 1) := by
    have hce_h : ceCs * hankelBeta1 = π ^ 2 := by
      unfold ceCs hankelBeta1
      have h3 : (0 : ℝ) < 3 := by norm_num
      have hsq : Real.sqrt 3 = 3 ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 3
      rw [hsq, Real.div_rpow (by positivity) h3.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul h3.le]
      have hp1 : (π ^ 2) ^ (1 / 3 : ℝ) * (π ^ 2) ^ (2 / 3 : ℝ) = π ^ 2 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hp3 : (3 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
      calc (π ^ 2) ^ (1 / 3 : ℝ) / (3 : ℝ) ^ (1 / 3 : ℝ) * ((π ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 2 * (2 / 3 : ℝ)))
          = ((π ^ 2) ^ (1 / 3 : ℝ) * (π ^ 2) ^ (2 / 3 : ℝ)) * ((3 : ℝ) ^ (1 / 3 : ℝ) / (3 : ℝ) ^ (1 / 3 : ℝ)) := by
              rw [show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num]; ring
        _ = π ^ 2 := by rw [hp1, div_self hp3, mul_one]
    unfold airyOrderCoeff
    rw [abs_of_neg ha1_neg, ← hce_h]
    have hb_ne : hankelBeta1 ≠ 0 := hankelBeta1_pos.ne'
    field_simp [hb_ne]
  set K_L' : ℝ := max K_L 1
  set C_err : ℝ := |ctTheta1 (-1)| + K_L' ^ 2 + |h.choose| * π ^ 2 +
      π ^ 2 * (|ctC1Langer| + |ctD2star (-1)|) + 1
  have hCerr_pos : 0 < C_err := by positivity
  set c₀ : ℝ := max (max (max c_pair c_L) (max ((2 * K_L') ^ (3 / 2 : ℝ)) ((400 : ℝ) ^ (3 / 2 : ℝ))))
      ((10 * C_err + 1) ^ (3 : ℝ))
  have hc0_ge1 : 1 ≤ c₀ := by
    refine le_trans ?_ (le_max_right _ _)
    exact Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨c₀, hc0_ge1, fun {c} hc => ?_⟩
  have hc1 : 1 ≤ c := hc0_ge1.trans hc
  have hc0 : 0 < c := by linarith
  have hc_pair' : c_pair ≤ c := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hc_L' : c_L ≤ c := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc
  have hKL_half : K_L' * c ^ (-(2 / 3 : ℝ)) ≤ 1 / 2 := by
    have hge : (2 * K_L') ^ (3 / 2 : ℝ) ≤ c :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
    have hr := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hc400 : 4 * c ^ (-(2 / 3 : ℝ)) ≤ 1 / 100 := by
    have hge : (400 : ℝ) ^ (3 / 2 : ℝ) ≤ c :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
    have hr := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hc_err_small : C_err * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 10 := by
    have hge : (10 * C_err + 1) ^ (3 : ℝ) ≤ c := (le_max_right _ _).trans hc
    have hr := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  set L1 : ℝ := fctWarpL1K .ce h (-1) c
  have hL1_pos : 0 < L1 := (hc_pair c hc_pair').1.1
  have hL1_23 : |L1| ≤ K_L' * c ^ (-(2 / 3 : ℝ)) := by
    have h1 := hL1_bd (-1) c (by simp [kindEps]) hc_L'
    unfold FctSym.physL1 at h1
    rw [physL1_fctWarpT1K .ce h hc0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hL1_half : |L1| ≤ 1 / 2 := hL1_23.trans hKL_half
  have hT1_err : |fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c| ≤ h.choose * c⁻¹ :=
    (hc_pair c hc_pair').1.2.1
  have hexp_L1 : |Real.exp L1 - 1 - L1| ≤ L1 ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le (by linarith only [hL1_half])
  have hL1_diff_eq : L1 - (π ^ 2 * airyOrderCoeff) * c ^ (-(2 / 3 : ℝ)) =
      ctTheta1 (-1) / c + (L1 - (Real.exp L1 - 1)) +
      (π ^ 2 / c) * (fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c) +
      (π ^ 2 / c) * (ctC1Langer * c ^ (-(1 / 3 : ℝ)) + ctD2star (-1) * c ^ (-(2 / 3 : ℝ))) := by
    dsimp only [L1]
    unfold fctWarpT1K fctWarpL1K ctDelta5 ctKappa
    have h13 : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc0]; congr 1; norm_num
    rw [← h13]
    field_simp [hc0.ne', hpi.ne']
    ring
  have hc1_le_1 : c ^ (-(4 / 3 : ℝ)) ≤ c⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hc23_sq : (c ^ (-(2 / 3 : ℝ))) ^ 2 = c ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hdiff_le : |L1 - (π ^ 2 * airyOrderCoeff) * c ^ (-(2 / 3 : ℝ))| ≤ C_err * c⁻¹ := by
    rw [hL1_diff_eq]
    have b0 : |ctTheta1 (-1) / c| ≤ |ctTheta1 (-1)| * c⁻¹ := by
      rw [abs_div, abs_of_pos hc0, div_eq_mul_inv]
    have b1 : |L1 - (Real.exp L1 - 1)| ≤ K_L' ^ 2 * c⁻¹ := by
      rw [abs_sub_comm]
      calc |Real.exp L1 - 1 - L1| ≤ L1 ^ 2 := hexp_L1
        _ ≤ (K_L' * c ^ (-(2 / 3 : ℝ))) ^ 2 := by rw [← sq_abs L1]; exact pow_le_pow_left₀ (abs_nonneg _) hL1_23 2
        _ = K_L' ^ 2 * c ^ (-(4 / 3 : ℝ)) := by rw [mul_pow, hc23_sq]
        _ ≤ K_L' ^ 2 * c⁻¹ := mul_le_mul_of_nonneg_left hc1_le_1 (by positivity)
    have b2 : |(π ^ 2 / c) * (fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c)| ≤ |h.choose| * π ^ 2 * c⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < π ^ 2 / c)]
      have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      calc (π ^ 2 / c) * |fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c|
          ≤ (π ^ 2 / c) * (h.choose * c⁻¹) := by gcongr
        _ ≤ (π ^ 2 / c) * (|h.choose| * 1) := by
            have : h.choose * c⁻¹ ≤ |h.choose| * 1 := by
              calc h.choose * c⁻¹ ≤ |h.choose| * c⁻¹ := by gcongr; exact le_abs_self _
                _ ≤ |h.choose| * 1 := by gcongr
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = |h.choose| * π ^ 2 * c⁻¹ := by ring
    have b3 : |(π ^ 2 / c) * (ctC1Langer * c ^ (-(1 / 3 : ℝ)) + ctD2star (-1) * c ^ (-(2 / 3 : ℝ)))| ≤
        π ^ 2 * (|ctC1Langer| + |ctD2star (-1)|) * c⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < π ^ 2 / c)]
      have h13_le : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have h23_le : c ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      have hsum : |ctC1Langer * c ^ (-(1 / 3 : ℝ)) + ctD2star (-1) * c ^ (-(2 / 3 : ℝ))| ≤
          |ctC1Langer| + |ctD2star (-1)| := by
        have hc13_p : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
        have hc23_p : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hc13_p]; nlinarith only [h13_le, abs_nonneg ctC1Langer]
        · rw [abs_mul, abs_of_pos hc23_p]; nlinarith only [h23_le, abs_nonneg (ctD2star (-1))]
      calc (π ^ 2 / c) * |ctC1Langer * c ^ (-(1 / 3 : ℝ)) + ctD2star (-1) * c ^ (-(2 / 3 : ℝ))|
          ≤ (π ^ 2 / c) * (|ctC1Langer| + |ctD2star (-1)|) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = π ^ 2 * (|ctC1Langer| + |ctD2star (-1)|) * c⁻¹ := by ring
    have htr1 := abs_add_le (ctTheta1 (-1) / c + (L1 - (Real.exp L1 - 1)) +
        (π ^ 2 / c) * (fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c))
        ((π ^ 2 / c) * (ctC1Langer * c ^ (-(1 / 3 : ℝ)) + ctD2star (-1) * c ^ (-(2 / 3 : ℝ))))
    have htr2 := abs_add_le (ctTheta1 (-1) / c + (L1 - (Real.exp L1 - 1)))
        ((π ^ 2 / c) * (fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c))
    have htr3 := abs_add_le (ctTheta1 (-1) / c) (L1 - (Real.exp L1 - 1))
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
    dsimp only [C_err]
    linarith
  have hcinv_split : C_err * c⁻¹ = (C_err * c ^ (-(1 / 3 : ℝ))) * c ^ (-(2 / 3 : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add hc0, show -(1 / 3 : ℝ) + -(2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [h_coeff_eq, hcinv_split] at hdiff_le
  have hdiff_23 : |L1 - ceCs * (-airyZero 1) * c ^ (-(2 / 3 : ℝ))| ≤ (1 / 10) * c ^ (-(2 / 3 : ℝ)) :=
    hdiff_le.trans (mul_le_mul_of_nonneg_right hc_err_small (by positivity))
  have hc23_pos : 0 < c ^ (-(2 / 3 : ℝ)) := by positivity
  have hlo : 3 * c ^ (-(2 / 3 : ℝ)) ≤ L1 := by
    have h1 := (abs_le.mp hdiff_23).1
    nlinarith only [h1, hca_lo, hc23_pos]
  have hhi : L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)) := by
    have h1 := (abs_le.mp hdiff_23).2
    nlinarith only [h1, hca_hi, hc23_pos]
  exact ⟨hlo, hhi, hL1_pos, hhi.trans hc400⟩

/-- Uniform quadratic bound `L₁ * ‖φ_kill(c^{-1/12}, z)‖ ≤ C_φ ‖z‖²` for all `0 ≤ Re z`, `‖z‖ ≤ 1`,
`c ≥ 1`, and `0 ≤ L₁ ≤ 4 c^{-2/3}`. -/
lemma norm_L1_mul_phiKill_le_sq :
    ∃ C_φ : ℝ, 0 < C_φ ∧ ∀ {c L1 : ℝ} {z : ℂ}, 1 ≤ c → 0 ≤ L1 → L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)) →
      0 ≤ z.re → ‖z‖ ≤ 1 →
      L1 * ‖phiKill (c ^ (-(1 / 12 : ℝ))) z‖ ≤ C_φ * ‖z‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := norm_phiPQ_le 8 8
  refine ⟨4 * max C 1, by positivity, fun {c L1 z} hc1 hL0 hL_le hzre hzn1 => ?_⟩
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < c ^ (-(1 / 12 : ℝ)) := by positivity
  have hphi := hC ha0 hzre
  have hC' : C ≤ max C 1 := le_max_left C 1
  have hphi' : ‖phiKill (c ^ (-(1 / 12 : ℝ))) z‖ ≤ max C 1 * min ((‖z‖ / c ^ (-(1 / 12 : ℝ))) ^ 8) 1 := by
    unfold phiKill
    exact hphi.trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  rcases le_or_gt ‖z‖ (c ^ (-(1 / 3 : ℝ))) with hsm | hlg
  · have hmin : min ((‖z‖ / c ^ (-(1 / 12 : ℝ))) ^ 8) 1 ≤ (‖z‖ / c ^ (-(1 / 12 : ℝ))) ^ 8 := min_le_left _ _
    have hpow_a : (c ^ (-(1 / 12 : ℝ))) ^ 8 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have hdiv : (‖z‖ / c ^ (-(1 / 12 : ℝ))) ^ 8 = ‖z‖ ^ 8 / c ^ (-(2 / 3 : ℝ)) := by
      rw [div_pow, hpow_a]
    have hz8 : ‖z‖ ^ 8 ≤ ‖z‖ ^ 2 := by
      have : ‖z‖ ^ 6 ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn1
      calc ‖z‖ ^ 8 = ‖z‖ ^ 2 * ‖z‖ ^ 6 := by ring
        _ ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = ‖z‖ ^ 2 := mul_one _
    have hc23 : (0 : ℝ) < c ^ (-(2 / 3 : ℝ)) := by positivity
    calc L1 * ‖phiKill (c ^ (-(1 / 12 : ℝ))) z‖
        ≤ (4 * c ^ (-(2 / 3 : ℝ))) * (max C 1 * (‖z‖ ^ 8 / c ^ (-(2 / 3 : ℝ)))) := by
            have h1 := hphi'.trans (mul_le_mul_of_nonneg_left (hmin.trans_eq hdiv) (by positivity))
            exact mul_le_mul hL_le h1 (norm_nonneg _) (by positivity)
      _ = 4 * max C 1 * ‖z‖ ^ 8 := by field_simp [hc23.ne']
      _ ≤ 4 * max C 1 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hz8 (by positivity)
  · have hmin : min ((‖z‖ / c ^ (-(1 / 12 : ℝ))) ^ 8) 1 ≤ 1 := min_le_right _ _
    have hc23_le : c ^ (-(2 / 3 : ℝ)) ≤ ‖z‖ ^ 2 := by
      have hsq : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) hlg.le 2
    calc L1 * ‖phiKill (c ^ (-(1 / 12 : ℝ))) z‖
        ≤ (4 * ‖z‖ ^ 2) * (max C 1 * 1) := by
            have h1 := hphi'.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
            exact mul_le_mul (hL_le.trans (mul_le_mul_of_nonneg_left hc23_le (by norm_num))) h1
              (norm_nonneg _) (by positivity)
      _ = 4 * max C 1 * ‖z‖ ^ 2 := by ring

/-- Uniform bound `‖deriv (phiKill a) z‖ ≤ C / ‖z‖` for all `a > 0`, `0 ≤ Re z`, `z ≠ 0`. -/
lemma norm_deriv_phiKill_le_inv :
    ∃ C_dφ : ℝ, 0 < C_dφ ∧ ∀ {a : ℝ} {z : ℂ}, 0 < a → 0 ≤ z.re → z ≠ 0 →
      ‖deriv (phiKill a) z‖ ≤ C_dφ / ‖z‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_iteratedDeriv_phiPQ_le 8 8 1 (by omega) (by omega) (by omega)
  refine ⟨max C 1, by positivity, fun {a z} ha hzre hzne => ?_⟩
  have h1 := hC ha hzre hzne
  rw [iteratedDeriv_one] at h1
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hmin_le : min (‖z‖ ^ ((8 : ℤ) - 1) * a ^ (-(8 : ℤ))) (a ^ (8 : ℕ) * ‖z‖ ^ (-((8 + 1 : ℕ) : ℤ))) ≤ ‖z‖⁻¹ := by
    set u : ℝ := ‖z‖ ^ (7 : ℤ) * a ^ (-(8 : ℤ))
    set v : ℝ := a ^ (8 : ℕ) * ‖z‖ ^ (-(9 : ℤ))
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have huv : u * v = (‖z‖⁻¹) ^ 2 := by
      dsimp only [u, v]
      rw [show (a ^ (8 : ℕ) : ℝ) = a ^ (8 : ℤ) by norm_cast]
      have ha_ne : a ≠ 0 := ha.ne'
      have hz_ne : ‖z‖ ≠ 0 := hz_pos.ne'
      calc (‖z‖ ^ (7 : ℤ) * a ^ (-(8 : ℤ))) * (a ^ (8 : ℤ) * ‖z‖ ^ (-(9 : ℤ)))
          = (‖z‖ ^ (7 : ℤ) * ‖z‖ ^ (-(9 : ℤ))) * (a ^ (-(8 : ℤ)) * a ^ (8 : ℤ)) := by ring
        _ = ‖z‖ ^ (-(2 : ℤ)) * a ^ (0 : ℤ) := by
            rw [← zpow_add₀ hz_ne, ← zpow_add₀ ha_ne]; norm_num
        _ = (‖z‖⁻¹) ^ 2 := by rw [zpow_zero, mul_one, zpow_neg, zpow_two, inv_pow, _root_.sq]
    have hsq : (min u v) ^ 2 ≤ (‖z‖⁻¹) ^ 2 := by
      rw [← huv, _root_.sq]
      exact mul_le_mul (min_le_left u v) (min_le_right u v) (le_min hu0 hv0) hu0
    exact le_of_sq_le_sq hsq (by positivity)
  unfold phiKill
  calc ‖deriv (phiPQ 8 8 a) z‖
      ≤ C * min (‖z‖ ^ ((8 : ℤ) - 1) * a ^ (-(8 : ℤ))) (a ^ (8 : ℕ) * ‖z‖ ^ (-((8 + 1 : ℕ) : ℤ))) := h1
    _ ≤ max C 1 * ‖z‖⁻¹ := mul_le_mul (le_max_left C 1) hmin_le (by positivity) (by positivity)
    _ = max C 1 / ‖z‖ := div_eq_mul_inv _ _

/-! ### 2. Lower bound on `fctRayP L₁ = g_tan + L₁` and bounds on `g_tan`, `g_tan'` -/

/-- Strict nonvanishing of `stripG t` on `{0 ≤ Re t ≤ 1/2, 0 ≤ Im t, t ≠ 0}`. -/
private lemma stripG_ne_zero_quad {t : ℂ} (hre0 : 0 ≤ t.re) (hre1 : t.re ≤ 1 / 2)
    (him0 : 0 ≤ t.im) (hne : t ≠ 0) : stripG t ≠ 0 := by
  have hpi := Real.pi_pos
  by_cases hre : t.re = 0
  · have him_pos : 0 < t.im := by
      rcases lt_or_eq_of_le him0 with h | h
      · exact h
      · exact absurd (Complex.ext hre h.symm) hne
    have ht_eq : t = (t.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    rw [ht_eq, stripG_imag_eq_neg_m him_pos.ne']
    intro h0
    have hre0' := congrArg Complex.re h0
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re, neg_eq_zero] at hre0'
    have hm_pos : 0 < hankelEdgeM t.im := by
      rcases le_or_gt t.im 2 with h2 | h2
      · have h1 := hankelEdgeM_ge_sq_tenth him0 h2
        have hsq : 0 < t.im ^ 2 := sq_pos_of_pos him_pos
        linarith
      · linarith [hankelEdgeM_ge_two_fifths h2.le]
    rw [abs_of_pos him_pos] at hre0'
    linarith
  · have hre_pos : 0 < t.re := lt_of_le_of_ne hre0 (Ne.symm hre)
    by_cases him : t.im = 0
    · have ht_eq : t = (t.re : ℂ) := by apply Complex.ext <;> simp [him]
      have hre_g : (stripG (t.re : ℂ)).re = stripGReal t.re := by
        unfold stripG stripGReal
        have hne' : (t.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre_pos.ne'
        rw [if_neg hne', if_neg hre_pos.ne']
        have harg : (π : ℂ) * (t.re : ℂ) / 2 = ((π * t.re / 2 : ℝ) : ℂ) := by push_cast; ring
        have hq_pos : 0 < Real.tan (π * t.re / 2) / (π * t.re / 2) := by
          have hx0 : 0 < π * t.re / 2 := by positivity
          have hx1 : π * t.re / 2 < π / 2 := by nlinarith
          exact div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hx0 hx1) hx0
        rw [harg, ← Complex.ofReal_tan, ← Complex.ofReal_div, ← Complex.ofReal_log hq_pos.le, Complex.ofReal_re]
      intro h0
      rw [ht_eq] at h0
      have hre0' := congrArg Complex.re h0
      rw [hre_g, Complex.zero_re] at hre0'
      have hpos := stripGReal_pos hre_pos (by linarith : t.re < 1)
      linarith
    · have him_pos : 0 < t.im := lt_of_le_of_ne him0 (Ne.symm him)
      set w : ℂ := (π : ℂ) * t / 2
      have hx0 : 0 < w.re := by simp [w]; positivity
      have hx1 : w.re < π / 2 := by simp [w]; nlinarith
      have hy0 : 0 < w.im := by simp [w]; positivity
      have hw_ne : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hsin_lt : Real.sin (2 * w.re) < 2 * w.re := Real.sin_lt (by positivity)
      have hsinh_gt : 2 * w.im < Real.sinh (2 * w.im) := by
        have hd : ∀ u : ℝ, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh u - 1) u :=
          fun u => (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
        have hm := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
          (Real.continuous_sinh.sub continuous_id).continuousOn fun u hu => by
            rw [interior_Ici] at hu
            change 0 < deriv (fun s => Real.sinh s - s) u
            rw [(hd u).deriv]
            have hsq := Real.cosh_sq u
            have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
            have hc : 0 < Real.cosh u := Real.cosh_pos u
            nlinarith
        have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
        have h2y_mem : 2 * w.im ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
        have hlt := hm h0_mem h2y_mem (by positivity : (0 : ℝ) < 2 * w.im)
        change Real.sinh 0 - 0 < Real.sinh (2 * w.im) - 2 * w.im at hlt
        rw [Real.sinh_zero, sub_zero] at hlt
        linarith
      have hdenom_pos : 0 < Real.cos (2 * w.re) + Real.cosh (2 * w.im) := by
        have h1 : -1 ≤ Real.cos (2 * w.re) := Real.neg_one_le_cos _
        have hsq := Real.cosh_sq (2 * w.im)
        have hsh : 0 < Real.sinh (2 * w.im) := Real.sinh_pos_iff.mpr (by positivity)
        have hc : 0 < Real.cosh (2 * w.im) := Real.cosh_pos _
        nlinarith
      have htan_eq : Complex.tan w =
          ((Real.sin (2 * w.re) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) : ℝ) : ℂ) +
          ((Real.sinh (2 * w.im) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) : ℝ) : ℂ) * Complex.I := by
        have hw' : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
        rw [Complex.tan_eq_sin_div_cos, div_eq_iff (by
          intro hc0
          have hsq : ‖Complex.cos w‖ ^ 2 = 0 := by simp [hc0]
          rw [hw', norm_sq_complex_cos] at hsq
          have hsh : 0 < Real.sinh w.im := Real.sinh_pos_iff.mpr hy0
          nlinarith [sq_nonneg (Real.cos w.re)])]
        have hs2 := Real.sin_two_mul w.re
        have hc2 := Real.cos_two_mul w.re
        have hsh2 := Real.sinh_two_mul w.im
        have hch2 := Real.cosh_two_mul w.im
        have hsc := Real.sin_sq_add_cos_sq w.re
        have hsch := Real.cosh_sq w.im
        apply Complex.ext
        · rw [hw', Complex.sin_add_mul_I, Complex.cos_add_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add,
            Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
            Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
            Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]
          field_simp [hdenom_pos.ne']
          rw [hs2, hc2, hsh2, hch2]
          linear_combination (Real.sin w.re * Real.cosh w.im) * hsch
        · rw [hw', Complex.sin_add_mul_I, Complex.cos_add_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add,
            Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
            Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
            Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im]
          field_simp [hdenom_pos.ne']
          rw [hs2, hc2, hsh2, hch2]
          linear_combination (Real.cos w.re * Real.sinh w.im) * (2 * hsc - hsch)
      have him_quot_pos : 0 < (Complex.tan w / w).im := by
        rw [Complex.div_im, htan_eq]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
        have hnum_pos : 0 < Real.sinh (2 * w.im) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) * w.re -
            Real.sin (2 * w.re) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) * w.im := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
          refine div_pos ?_ hdenom_pos
          nlinarith
        have heq : Real.sinh (2 * w.im) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) * w.re / Complex.normSq w -
            Real.sin (2 * w.re) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) * w.im / Complex.normSq w =
            (Real.sinh (2 * w.im) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) * w.re -
            Real.sin (2 * w.re) / (Real.cos (2 * w.re) + Real.cosh (2 * w.im)) * w.im) / Complex.normSq w := by ring
        rw [heq]; exact div_pos hnum_pos hnsq
      intro h0
      have him0' := congrArg Complex.im h0
      simp only [stripG, hne, ↓reduceIte, Complex.log_im, Complex.zero_im] at him0'
      have hq_ne : Complex.tan w / w ≠ 0 := fun hq => by
        rw [hq, Complex.zero_im] at him_quot_pos; exact lt_irrefl 0 him_quot_pos
      have hsin_arg := Complex.sin_arg (Complex.tan w / w)
      rw [him0', Real.sin_zero] at hsin_arg
      exact absurd hsin_arg.symm (div_pos him_quot_pos (norm_pos_iff.mpr hq_ne)).ne'

/-- Uniform positive lower bound for `‖stripG t‖` on the compact set
`{0 ≤ Re t ≤ 1/2, 0 ≤ Im t ≤ 1, 1/25 ≤ ‖t‖}`. -/
private lemma stripG_lower_compact :
    ∃ m_comp : ℝ, 0 < m_comp ∧ m_comp ≤ 1 / 4 ∧ ∀ {t : ℂ},
      0 ≤ t.re → t.re ≤ 1 / 2 → 0 ≤ t.im → t.im ≤ 1 → 1 / 25 ≤ ‖t‖ →
      m_comp ≤ ‖stripG t‖ := by
  let K : Set ℂ := {t : ℂ | 0 ≤ t.re ∧ t.re ≤ 1 / 2 ∧ 0 ≤ t.im ∧ t.im ≤ 1 ∧ 1 / 25 ≤ ‖t‖}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le Complex.continuous_re continuous_const).inter <|
    (isClosed_le continuous_const Complex.continuous_im).inter <|
    (isClosed_le Complex.continuous_im continuous_const).inter <|
    isClosed_le continuous_const continuous_norm
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨2, fun t ht => ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 := Complex.norm_le_abs_re_add_abs_im t
    rw [abs_of_nonneg ht.1, abs_of_nonneg ht.2.2.1] at h1
    linarith [ht.2.1, ht.2.2.2.1]
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨(1 / 2 : ℂ), by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num⟩
  have hcont : ContinuousOn (fun t : ℂ => ‖stripG t‖) K := by
    refine continuous_norm.comp_continuousOn ?_
    refine (differentiableOn_stripG.continuousOn).mono fun t ht => ?_
    show |t.re| < 1
    rw [abs_of_nonneg ht.1]
    linarith [ht.2.1]
  obtain ⟨t₀, ht₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0; have := ht₀.2.2.2.2; rw [h0, norm_zero] at this; norm_num at this
  have hm_pos : 0 < ‖stripG t₀‖ := norm_pos_iff.mpr (stripG_ne_zero_quad ht₀.1 ht₀.2.1 ht₀.2.2.1 ht₀_ne)
  refine ⟨min ‖stripG t₀‖ (1 / 4), lt_min hm_pos (by norm_num), min_le_right _ _,
    fun {t} h0 h1 hv0 hv1 hn => (min_le_left _ _).trans (hmin ⟨h0, h1, hv0, hv1, hn⟩)⟩

/-- **Pre-edge lower bound on `Φ'(t) = g_tan(t) + L₁` (`fctRayP`)**:
strictly absolute `c_p > 0, L_max > 0` covering Case (I) (`c^{-1/3} ≤ σ ≤ 1/2`) and
Case (II) (`0 < σ ≤ 2 c^{-1/3}, 4 c^{-1/3} ≤ v`) for all `v ≥ 0`. -/
theorem fctRayP_lower_preedge :
    ∃ c_p L_max : ℝ, 0 < c_p ∧ 0 < L_max ∧
      ∀ {c L1 σ v : ℝ}, 1 ≤ c → 0 < L1 → L1 ≤ L_max → L1 ≤ 4 * c ^ (-(2 / 3 : ℝ)) →
        0 < σ → σ ≤ 1 / 2 → 0 ≤ v →
        (c ^ (-(1 / 3 : ℝ)) ≤ σ ∨ (σ ≤ 2 * c ^ (-(1 / 3 : ℝ)) ∧ 4 * c ^ (-(1 / 3 : ℝ)) ≤ v)) →
        (v ≤ 1 → c_p * (σ ^ 2 + v ^ 2) ≤ ‖fctRayP L1 ((σ : ℂ) + (v : ℂ) * Complex.I)‖) ∧
        (1 ≤ v → (1 / 12 : ℝ) * Real.log (2 + v) ≤ ‖fctRayP L1 ((σ : ℂ) + (v : ℂ) * Complex.I)‖) := by
  obtain ⟨m_comp, hm_pos, hm_le, hm_bd⟩ := stripG_lower_compact
  refine ⟨min (π ^ 2 / 408) (m_comp / 4), min (m_comp / 2) (1 / 8), by positivity, by positivity,
    fun {c L1 σ v} hc1 hL0 hL_max hL_23 hσ0 hσ1 hv0 hcase => ?_⟩
  have hL_abs : |L1| ≤ 1 / 8 := by rw [abs_of_pos hL0]; exact hL_max.trans (min_le_right _ _)
  refine ⟨fun hv1 => ?_, fun hv1 => fctRayP_lower_large_im hL_abs hσ0.le hσ1 hv1⟩
  set t : ℂ := (σ : ℂ) + (v : ℂ) * Complex.I
  have htn_sq : ‖t‖ ^ 2 = σ ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [t]; ring
  rcases le_or_gt ‖t‖ (1 / 25 : ℝ) with hsm | hlg
  · have hsg := stripG_sub_le (z := t) (hsm.trans (by norm_num))
    have htri : ‖((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)‖ - 10 * ‖t‖ ^ 4 ≤ ‖fctRayP L1 t‖ := by
      have h1 : ((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ) =
          fctRayP L1 t - (stripG t - (π : ℂ) ^ 2 / 12 * t ^ 2) := by
        unfold fctRayP; push_cast; ring
      have h2 := norm_sub_le (fctRayP L1 t) (stripG t - (π : ℂ) ^ 2 / 12 * t ^ 2)
      rw [← h1] at h2
      linarith
    have hre_q : (((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)).re = (π ^ 2 / 12) * (σ ^ 2 - v ^ 2) + L1 := by
      simp [t, _root_.sq, Complex.mul_re]
    have him_q : (((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)).im = (π ^ 2 / 6) * σ * v := by
      simp [t, _root_.sq, Complex.mul_im]; ring
    have hpi_sq : (9 : ℝ) < π ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hquad_lb : (π ^ 2 / 204) * (σ ^ 2 + v ^ 2) ≤ ‖((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)‖ := by
      rcases hcase with hI | ⟨hIIσ, hIIv⟩
      · have hc23_le : c ^ (-(2 / 3 : ℝ)) ≤ σ ^ 2 := by
          have hsq : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul (by linarith only [hc1] : (0 : ℝ) ≤ c)]; norm_num
          rw [← hsq]; exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith only [hc1]) _) hI 2
        have hL_σ : L1 ≤ 4 * σ ^ 2 := hL_23.trans (by linarith only [hc23_le])
        rcases le_or_gt v (σ / 2) with hv_lo | hv_mid
        · have hre_ge : (π ^ 2 / 204) * (σ ^ 2 + v ^ 2) ≤ (((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)).re := by
            rw [hre_q]
            have hv2 : v ^ 2 ≤ σ ^ 2 / 4 := by nlinarith only [hv_lo, hv0, hσ0]
            nlinarith only [hv2, sq_nonneg v, sq_nonneg σ, hL0, hpi_sq]
          exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        · rcases le_or_gt v (4 * σ) with hv_mid2 | hv_hi
          · have him_ge : (π ^ 2 / 204) * (σ ^ 2 + v ^ 2) ≤ (((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)).im := by
              rw [him_q]
              have h1 : σ ^ 2 + v ^ 2 ≤ 34 * (σ * v) := by nlinarith only [hv_mid, hv_mid2, hσ0, hv0]
              nlinarith only [h1, hpi_sq]
            exact him_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
          · have hneg_re : (π ^ 2 / 204) * (σ ^ 2 + v ^ 2) ≤ -(((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)).re := by
              rw [hre_q]
              have hσ2 : 16 * σ ^ 2 ≤ v ^ 2 := by nlinarith only [hv_hi, hσ0, hv0]
              nlinarith only [hσ2, hL_σ, hpi_sq, sq_nonneg σ, sq_nonneg v]
            exact hneg_re.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      · have hc23_le : 16 * c ^ (-(2 / 3 : ℝ)) ≤ v ^ 2 := by
          have hsq : (4 * c ^ (-(1 / 3 : ℝ))) ^ 2 = 16 * c ^ (-(2 / 3 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul (by linarith only [hc1] : (0 : ℝ) ≤ c)]; norm_num
          rw [← hsq]; exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith only [hc1]) _)) hIIv 2
        have hL_v : L1 ≤ v ^ 2 / 4 := by linarith only [hL_23, hc23_le]
        have hσ_v : σ ≤ v / 2 := by linarith only [hIIσ, hIIv]
        have hneg_re : (π ^ 2 / 204) * (σ ^ 2 + v ^ 2) ≤ -(((π ^ 2 / 12 : ℝ) : ℂ) * t ^ 2 + (L1 : ℂ)).re := by
          rw [hre_q]
          have hσ2 : σ ^ 2 ≤ v ^ 2 / 4 := by nlinarith only [hσ_v, hσ0, hv0]
          nlinarith only [hσ2, hL_v, hpi_sq, sq_nonneg σ, sq_nonneg v]
        exact hneg_re.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have herr_le : 10 * ‖t‖ ^ 4 ≤ (π ^ 2 / 408) * (σ ^ 2 + v ^ 2) := by
      have ht4 : ‖t‖ ^ 4 = ‖t‖ ^ 2 * ‖t‖ ^ 2 := by ring
      have ht2_le : ‖t‖ ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) hsm 2
      rw [ht4, htn_sq]
      rw [htn_sq] at ht2_le
      nlinarith only [ht2_le, hpi_sq, sq_nonneg σ, sq_nonneg v]
    have hmin_le : min (π ^ 2 / 408) (m_comp / 4) ≤ π ^ 2 / 408 := min_le_left _ _
    have hstep : (π ^ 2 / 408) * (σ ^ 2 + v ^ 2) ≤ ‖fctRayP L1 t‖ := by linarith
    exact (mul_le_mul_of_nonneg_right hmin_le (by positivity)).trans hstep
  · have hsg := hm_bd (t := t) (by simpa [t] using hσ0.le) (by simpa [t] using hσ1)
      (by simpa [t] using hv0) (by simpa [t] using hv1) hlg.le
    have hL_half : L1 ≤ m_comp / 2 := hL_max.trans (min_le_left _ _)
    have htri : m_comp / 2 ≤ ‖fctRayP L1 t‖ := by
      have h1 : stripG t = fctRayP L1 t - (L1 : ℂ) := by unfold fctRayP; ring
      have h2 := norm_sub_le (fctRayP L1 t) (L1 : ℂ)
      rw [← h1, Complex.norm_real, Real.norm_of_nonneg hL0.le] at h2
      linarith
    have hsq_le : σ ^ 2 + v ^ 2 ≤ 2 := by nlinarith
    calc min (π ^ 2 / 408) (m_comp / 4) * (σ ^ 2 + v ^ 2)
        ≤ (m_comp / 4) * 2 := mul_le_mul (min_le_right _ _) hsq_le (by positivity) (by positivity)
      _ = m_comp / 2 := by ring
      _ ≤ ‖fctRayP L1 t‖ := htri

/-- Quadratic upper bound `‖stripG z‖ ≤ 2 ‖z‖²` for `‖z‖ ≤ 1/4`. -/
lemma norm_stripG_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖stripG z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have h1 := stripG_sub_le hz
  have h2 : ‖stripG z‖ ≤ ‖(π : ℂ) ^ 2 / 12 * z ^ 2‖ + 10 * ‖z‖ ^ 4 := by
    have := norm_add_le ((π : ℂ) ^ 2 / 12 * z ^ 2) (stripG z - (π : ℂ) ^ 2 / 12 * z ^ 2)
    rw [add_sub_cancel] at this; linarith
  have h3 : ‖(π : ℂ) ^ 2 / 12 * z ^ 2‖ = π ^ 2 / 12 * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have hpi2 : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hz4 : ‖z‖ ^ 4 ≤ (1 / 16 : ℝ) * ‖z‖ ^ 2 := by
    have : ‖z‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    nlinarith [sq_nonneg ‖z‖]
  nlinarith [sq_nonneg ‖z‖]

/-- Derivative bound for `stripG` on `0 < Re t ≤ 1/2, 0 ≤ Im t`:
`‖deriv stripG t‖ ≤ 300 ‖t‖` for `Im t ≤ 1` and `≤ 2` for `1 ≤ Im t`. -/
lemma norm_deriv_stripG_strip {t : ℂ} (h0 : 0 < t.re) (h1 : t.re ≤ 1 / 2) (hv0 : 0 ≤ t.im) :
    (t.im ≤ 1 → ‖deriv stripG t‖ ≤ 300 * ‖t‖) ∧
    (1 ≤ t.im → ‖deriv stripG t‖ ≤ 2) := by
  have hpi := Real.pi_pos
  have hd_eq : deriv stripG t = (π : ℂ) / Complex.sin ((π : ℂ) * t) - 1 / t :=
    (hasDerivAt_stripG h0 (by linarith)).deriv
  constructor
  · intro hv1
    rcases le_or_gt ‖t‖ (1 / 8 : ℝ) with hsm | hlg
    · set r : ℝ := ‖t‖ / 2
      have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hr_pos : 0 < r := by positivity
      have hsub : closure (Metric.ball t r) ⊆ edgeStrip := fun w hw => by
        have hw' : w ∈ Metric.closedBall t r := Metric.closure_ball_subset_closedBall hw
        have hmem : ‖w - t‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
        have hwn : ‖w‖ ≤ 3 / 16 := by
          have htri := norm_add_le (w - t) t; rw [sub_add_cancel] at htri
          dsimp only [r] at hmem; linarith only [htri, hmem, hsm]
        show |w.re| < 1
        exact (Complex.abs_re_le_norm w).trans_lt (hwn.trans_lt (by norm_num))
      have hdiff' : DiffContOnCl ℂ stripG (Metric.ball t r) :=
        ⟨differentiableOn_stripG.mono (subset_closure.trans hsub),
          differentiableOn_stripG.continuousOn.mono hsub⟩
      have hbd : ∀ w ∈ Metric.sphere t r, ‖stripG w‖ ≤ 2 * (3 / 2 * ‖t‖) ^ 2 := fun w hw => by
        have hdist : ‖w - t‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
        have hwn : ‖w‖ ≤ 3 / 2 * ‖t‖ := by
          have htri := norm_add_le (w - t) t; rw [sub_add_cancel] at htri
          dsimp only [r] at hdist; linarith only [htri, hdist]
        exact (norm_stripG_le_sq (hwn.trans (by linarith))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwn 2) (by norm_num))
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff' hbd
      refine hcauchy.trans ?_
      rw [div_le_iff₀ hr_pos]
      dsimp only [r]
      nlinarith [sq_nonneg ‖t‖]
    · rw [hd_eq]
      have hsin_lb : 1 / 4 ≤ ‖Complex.sin ((π : ℂ) * t)‖ := by
        have hsq : ‖Complex.sin ((π : ℂ) * t)‖ ^ 2 = Real.sin (π * t.re) ^ 2 + Real.sinh (π * t.im) ^ 2 := by
          have h := norm_sin_sq ((π : ℂ) * t)
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.mul_im, add_zero] at h
          exact h
        have hs1 : 2 * t.re ≤ Real.sin (π * t.re) := by
          have h := Real.mul_le_sin (by positivity : 0 ≤ π * t.re) (by nlinarith : π * t.re ≤ π / 2)
          have h1 : 2 / π * (π * t.re) = 2 * t.re := by field_simp [hpi.ne']
          linarith
        have hs2 : π * t.im ≤ Real.sinh (π * t.im) := Real.self_le_sinh_iff.mpr (by positivity)
        have htn : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hsq_lb : (1 / 4 : ℝ) ^ 2 ≤ ‖Complex.sin ((π : ℂ) * t)‖ ^ 2 := by
          rw [hsq]
          have h1 : 4 * t.re ^ 2 ≤ Real.sin (π * t.re) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hs1 2; linarith
          have h2 : 4 * t.im ^ 2 ≤ Real.sinh (π * t.im) ^ 2 := by
            have h2' : 2 * t.im ≤ Real.sinh (π * t.im) := by nlinarith [Real.pi_gt_three]
            have := pow_le_pow_left₀ (by positivity) h2' 2; linarith
          have h3 : (1 / 8 : ℝ) ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hlg.le 2
          linarith
        exact le_of_sq_le_sq hsq_lb (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_one]
      have h1 : π / ‖Complex.sin ((π : ℂ) * t)‖ ≤ 4 * π := by
        rw [div_le_iff₀ (by linarith only [hsin_lb])]; nlinarith only [hsin_lb, hpi]
      have h2 : 1 / ‖t‖ ≤ 8 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith [Real.pi_lt_four]
  · intro hv1
    rw [hd_eq]
    have hsin_lb : π ≤ ‖Complex.sin ((π : ℂ) * t)‖ := by
      have hsq : ‖Complex.sin ((π : ℂ) * t)‖ ^ 2 = Real.sin (π * t.re) ^ 2 + Real.sinh (π * t.im) ^ 2 := by
        have h := norm_sin_sq ((π : ℂ) * t)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_im, add_zero] at h
        exact h
      have hsh : π ≤ Real.sinh (π * t.im) := by
        calc π ≤ π * t.im := by nlinarith
          _ ≤ Real.sinh (π * t.im) := Real.self_le_sinh_iff.mpr (by positivity)
      have hsq_lb : π ^ 2 ≤ ‖Complex.sin ((π : ℂ) * t)‖ ^ 2 := by
        rw [hsq]
        nlinarith [sq_nonneg (Real.sin (π * t.re)), pow_le_pow_left₀ hpi.le hsh 2]
      exact le_of_sq_le_sq hsq_lb (norm_nonneg _)
    have ht_ge1 : 1 ≤ ‖t‖ := by
      calc (1 : ℝ) ≤ t.im := hv1
        _ = |t.im| := (abs_of_nonneg hv0).symm
        _ ≤ ‖t‖ := Complex.abs_im_le_norm t
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_one]
    have h1 : π / ‖Complex.sin ((π : ℂ) * t)‖ ≤ 1 := (div_le_one (by linarith)).mpr hsin_lb
    have h2 : 1 / ‖t‖ ≤ 1 := (div_le_one (by linarith)).mpr ht_ge1
    linarith

/-! ### 3. Uniform derivative bound for `outerH` on `strip` and `ctHGk .ce` strip bounds -/

/-- Global boundedness of `uR2 = deriv uR1` on `ℝ`. -/
lemma uR2_abs_le_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |uR2 t| ≤ C := by
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_uR2.continuousOn
  have hB0_nn : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0 ⟨by norm_num, by norm_num⟩)
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hw2_far : ∀ t : ℝ, 1 ≤ t → |w2 t| ≤ 2 * (2 + 5 * π ^ 2) + (2 * (1 + 2 * π)) ^ 2 + 3 := fun t ht => by
    have ht0 : 0 < t := by linarith
    have hN := mPrime_pos ht0
    have hsh_ge : π * t ≤ Real.sinh (π * t) := Real.self_le_sinh_iff.mpr (by positivity)
    have hsh_pos : 0 < Real.sinh (π * t) := lt_of_lt_of_le (by positivity) hsh_ge
    have hsh1 : 1 ≤ Real.sinh (π * t) := by nlinarith
    have hcosh_le : Real.cosh (π * t) ≤ 2 * Real.sinh (π * t) := by
      have hsq := Real.cosh_sq (π * t)
      have hc0 := Real.cosh_pos (π * t)
      nlinarith
    have hmP1 : |mP1 t| ≤ (1 + 2 * π) / t := by
      unfold mP1
      have h1 : 1 / t ^ 2 ≤ 1 / t := one_div_le_one_div_of_le ht0 (by nlinarith)
      have h2 : |π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2| ≤ 2 * π / t := by
        rw [abs_of_pos (by positivity)]
        calc π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2
            ≤ π ^ 2 * (2 * Real.sinh (π * t)) / Real.sinh (π * t) ^ 2 := by gcongr
          _ = 2 * π ^ 2 / Real.sinh (π * t) := by field_simp [hsh_pos.ne']
          _ ≤ 2 * π ^ 2 / (π * t) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_ge
          _ = 2 * π / t := by field_simp [hpi.ne']
      calc |-1 / t ^ 2 + π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2|
          ≤ |-1 / t ^ 2| + |π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2| := abs_add_le _ _
        _ = 1 / t ^ 2 + |π ^ 2 * Real.cosh (π * t) / Real.sinh (π * t) ^ 2| := by
            rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
        _ ≤ 1 / t + 2 * π / t := add_le_add h1 h2
        _ = (1 + 2 * π) / t := by ring
    have ha : |mP1 t / mPrime t| ≤ 2 * (1 + 2 * π) := by
      rw [abs_div, abs_of_pos hN, div_eq_mul_one_div]
      calc |mP1 t| * (1 / mPrime t) ≤ ((1 + 2 * π) / t) * (2 * t) :=
            mul_le_mul hmP1 (inv_mPrime_le ht) (by positivity) (by positivity)
        _ = 2 * (1 + 2 * π) := by field_simp [ht0.ne']
    have hmP2 : |mP2 t| ≤ (2 + 5 * π ^ 2) / t := by
      unfold mP2
      have h1 : 2 / t ^ 3 ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht0 (by nlinarith [ht, sq_nonneg t])
      have h2 : π ^ 3 * (1 + Real.cosh (π * t) ^ 2) / Real.sinh (π * t) ^ 3 ≤ 5 * π ^ 2 / t := by
        have hch2 : 1 + Real.cosh (π * t) ^ 2 ≤ 5 * Real.sinh (π * t) ^ 2 := by
          have := Real.cosh_sq (π * t)
          nlinarith [sq_nonneg (Real.sinh (π * t)), hsh_ge, Real.pi_gt_three]
        calc π ^ 3 * (1 + Real.cosh (π * t) ^ 2) / Real.sinh (π * t) ^ 3
            ≤ π ^ 3 * (5 * Real.sinh (π * t) ^ 2) / Real.sinh (π * t) ^ 3 := by gcongr
          _ = 5 * π ^ 3 / Real.sinh (π * t) := by field_simp [hsh_pos.ne']
          _ ≤ 5 * π ^ 3 / (π * t) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_ge
          _ = 5 * π ^ 2 / t := by field_simp [hpi.ne']
      rw [abs_le]
      have h1_nn : 0 ≤ 2 / t ^ 3 := by positivity
      have h2_nn : 0 ≤ π ^ 3 * (1 + Real.cosh (π * t) ^ 2) / Real.sinh (π * t) ^ 3 := by positivity
      have hsum : 2 / t + 5 * π ^ 2 / t = (2 + 5 * π ^ 2) / t := by ring
      constructor <;> linarith
    have hb : |mP2 t / mPrime t| ≤ 2 * (2 + 5 * π ^ 2) := by
      rw [abs_div, abs_of_pos hN, div_eq_mul_one_div]
      calc |mP2 t| * (1 / mPrime t) ≤ ((2 + 5 * π ^ 2) / t) * (2 * t) :=
            mul_le_mul hmP2 (inv_mPrime_le ht) (by positivity) (by positivity)
        _ = 2 * (2 + 5 * π ^ 2) := by field_simp [ht0.ne']
    have hc : |(mP1 t / mPrime t) ^ 2| ≤ (2 * (1 + 2 * π)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 : |1 / t ^ 2| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith
    have h3 : |2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + t ^ 2) ^ 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)]
      have : |1 - t ^ 2| ≤ 1 + t ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg t]
    unfold w2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t1 := abs_sub (mP2 t / mPrime t - (mP1 t / mPrime t) ^ 2 + 1 / t ^ 2) (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
    have t2 := abs_add_le (mP2 t / mPrime t - (mP1 t / mPrime t) ^ 2) (1 / t ^ 2)
    have t3 := abs_sub (mP2 t / mPrime t) ((mP1 t / mPrime t) ^ 2)
    have hall : |mP2 t / mPrime t - (mP1 t / mPrime t) ^ 2 + 1 / t ^ 2 - 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤
        2 * (2 + 5 * π ^ 2) + (2 * (1 + 2 * π)) ^ 2 + 3 := by linarith
    have hpos_rhs : 0 ≤ 2 * (2 + 5 * π ^ 2) + (2 * (1 + 2 * π)) ^ 2 + 3 := by positivity
    linarith
  set M : ℝ := max B0 (2 * (2 + 5 * π ^ 2) + (2 * (1 + 2 * π)) ^ 2 + 3)
  refine ⟨M, by positivity, fun t => ?_⟩
  rcases le_or_gt 1 |t| with h1 | h1
  · rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h1
      rw [uR2_eq (by linarith)]
      exact (hw2_far t h1).trans (le_max_right _ _)
    · rw [abs_of_nonpos h0] at h1
      rw [← uR2_neg t, uR2_eq (by linarith)]
      exact (hw2_far (-t) h1).trans (le_max_right _ _)
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    have hb := hB0 t hmem
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)

/-- `t ↦ exp(-π |t|)` is integrable on `ℝ`. -/
private lemma integrable_exp_neg_pi_abs : Integrable (fun t : ℝ => Real.exp (-(π * |t|))) := by
  have hpi := Real.pi_pos
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_exp_mul_Iic (by positivity : (0 : ℝ) < π) 0).congr_fun
      (fun t ht => by rw [abs_of_nonpos ht]; congr 1; ring) measurableSet_Iic
  · refine (integrableOn_exp_mul_Ioi (by linarith : -π < 0) 0).congr_fun
      (fun t ht => by rw [abs_of_pos ht]; congr 1; ring) measurableSet_Ioi

/-- `‖∫_{-1}^1 1 / sin(π(σ - i u)) du‖ ≤ 1` uniformly for `σ ∈ (0, 1)`. -/
private lemma norm_integral_inv_sin_Icc_le_one {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ‖∫ u in (-1 : ℝ)..1, (1 : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))‖ ≤ 1 := by
  have hpi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (π * σ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hdenom_pos : ∀ u : ℝ, 0 < Real.sin (π * σ) ^ 2 + Real.sinh (π * u) ^ 2 :=
    fun u => by positivity
  have hsplit : ∀ u : ℝ, (1 : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))) =
      ((Real.sin (π * σ) * Real.cosh (π * u) / (Real.sin (π * σ) ^ 2 + Real.sinh (π * u) ^ 2) : ℝ) : ℂ) +
      ((Real.cos (π * σ) * Real.sinh (π * u) / (Real.sin (π * σ) ^ 2 + Real.sinh (π * u) ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro u
    have hsin_eq : Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))) =
        ((Real.sin (π * σ) * Real.cosh (π * u) : ℝ) : ℂ) -
        ((Real.cos (π * σ) * Real.sinh (π * u) : ℝ) : ℂ) * Complex.I := by
      have h := sin_eq_re_im ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))
      have hre : ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))).re = π * σ := by simp
      have him : ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))).im = -(π * u) := by simp
      rw [hre, him, Real.cosh_neg, Real.sinh_neg] at h
      rw [h]; push_cast; ring
    have hsin_ne : Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))) ≠ 0 := by
      intro h0
      have hsq : ‖Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))‖ ^ 2 = 0 := by simp [h0]
      rw [norm_sin_sq] at hsq
      have hre : ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))).re = π * σ := by simp
      rw [hre] at hsq
      nlinarith [sq_pos_of_pos hsin_pos, sq_nonneg (Real.sinh ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))).im)]
    rw [div_eq_iff hsin_ne, hsin_eq]
    have hch := Real.cosh_sq (π * u)
    have hsc := Real.sin_sq_add_cos_sq (π * σ)
    apply Complex.ext
    · simp only [Complex.one_re, Complex.mul_re, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_mul, add_zero, mul_one, Complex.add_im, Complex.sub_im, Complex.mul_im]
      field_simp [(hdenom_pos u).ne']
      nlinarith [hch, hsc]
    · simp only [Complex.one_im, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_mul, add_zero, mul_one, Complex.add_im, Complex.sub_im, Complex.mul_re]
      field_simp [(hdenom_pos u).ne']
      ring
  let fR : ℝ → ℝ := fun u => Real.sin (π * σ) * Real.cosh (π * u) / (Real.sin (π * σ) ^ 2 + Real.sinh (π * u) ^ 2)
  let fI : ℝ → ℝ := fun u => Real.cos (π * σ) * Real.sinh (π * u) / (Real.sin (π * σ) ^ 2 + Real.sinh (π * u) ^ 2)
  have hfR_cont : Continuous fR :=
    (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2))
      fun u => (hdenom_pos u).ne'
  have hfI_cont : Continuous fI :=
    (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2))
      fun u => (hdenom_pos u).ne'
  have hint_fI : ∫ u in (-1 : ℝ)..1, fI u = 0 := by
    have hodd : ∀ u : ℝ, fI (-u) = -fI u := fun u => by
      dsimp only [fI]
      rw [mul_neg, Real.sinh_neg, neg_sq]; ring
    have h1 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) fI
    simp only [neg_neg] at h1
    have h2 : ∫ u in (-1 : ℝ)..1, fI (-u) = -(∫ u in (-1 : ℝ)..1, fI u) := by
      simp_rw [hodd]; exact intervalIntegral.integral_neg
    linarith
  have hint_fR : ∫ u in (-1 : ℝ)..1, fR u =
      (1 / π) * (Real.arctan (Real.sinh π / Real.sin (π * σ)) -
        Real.arctan (Real.sinh (-π) / Real.sin (π * σ))) := by
    let F : ℝ → ℝ := fun u => (1 / π) * Real.arctan (Real.sinh (π * u) / Real.sin (π * σ))
    have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (fR u) u := fun u _ => by
      have h1 : HasDerivAt (fun s => Real.sinh (π * s)) (Real.cosh (π * u) * π) u := by
        have hlin : HasDerivAt (fun s : ℝ => π * s) π u := by simpa using (hasDerivAt_id u).const_mul π
        exact (Real.hasDerivAt_sinh (π * u)).comp u hlin
      have h2 : HasDerivAt (fun s => Real.sinh (π * s) / Real.sin (π * σ))
          (Real.cosh (π * u) * π / Real.sin (π * σ)) u := h1.div_const _
      have h3 := (Real.hasDerivAt_arctan _).comp u h2
      refine (h3.const_mul (1 / π)).congr_deriv ?_
      dsimp only [fR]
      have hd_ne : Real.sin (π * σ) ^ 2 + Real.sinh (π * u) ^ 2 ≠ 0 := (hdenom_pos u).ne'
      field_simp [hpi.ne', hsin_pos.ne', hd_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hfR_cont.intervalIntegrable _ _)]
    dsimp only [F]; simp [mul_one, mul_neg]; ring
  have hval : ∫ u in (-1 : ℝ)..1, (1 : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))) =
      ((∫ u in (-1 : ℝ)..1, fR u : ℝ) : ℂ) := by
    simp_rw [hsplit]
    have hR_int : IntervalIntegrable (fun u : ℝ => (fR u : ℂ)) volume (-1) 1 :=
      (Complex.continuous_ofReal.comp hfR_cont).intervalIntegrable _ _
    have hI_int : IntervalIntegrable (fun u : ℝ => (fI u : ℂ) * Complex.I) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp hfI_cont).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hR_int hI_int,
      intervalIntegral.integral_mul_const,
      show (∫ u in (-1 : ℝ)..1, (fR u : ℂ)) = ((∫ u in (-1 : ℝ)..1, fR u : ℝ) : ℂ) from intervalIntegral.integral_ofReal,
      show (∫ u in (-1 : ℝ)..1, (fI u : ℂ)) = ((∫ u in (-1 : ℝ)..1, fI u : ℝ) : ℂ) from intervalIntegral.integral_ofReal,
      hint_fI, Complex.ofReal_zero, zero_mul, add_zero]
  rw [hval, Complex.norm_real, Real.norm_eq_abs, hint_fR]
  have ha1 := Real.arctan_lt_pi_div_two (Real.sinh π / Real.sin (π * σ))
  have ha2 := Real.neg_pi_div_two_lt_arctan (Real.sinh π / Real.sin (π * σ))
  have hb1 := Real.arctan_lt_pi_div_two (Real.sinh (-π) / Real.sin (π * σ))
  have hb2 := Real.neg_pi_div_two_lt_arctan (Real.sinh (-π) / Real.sin (π * σ))
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π), one_div, inv_mul_le_iff₀ hpi, mul_one]
  rw [abs_le]
  constructor <;> linarith

/-- **Uniform derivative bound of `outerH` on the entire open strip `0 < Re ζ < 1`**:
integrating `hasDerivAt_outerH` by parts gives
`deriv outerH ζ = -i ∫ uR1(t) / sin(π(ζ - i t)) dt`, whose norm is uniformly bounded on `strip`. -/
theorem norm_deriv_outerH_le_strip :
    ∃ C_oh : ℝ, 0 ≤ C_oh ∧ ∀ ζ ∈ strip, ‖deriv outerH ζ‖ ≤ C_oh := by
  obtain ⟨C1, hC1_nn, hC1⟩ := uR1_abs_le_const
  obtain ⟨C2, hC2_nn, hC2⟩ := uR2_abs_le_const
  have hpi := Real.pi_pos
  have hq_pos : 0 < 1 - Real.exp (-(2 * π)) := by
    have : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set C_tail : ℝ := 4 / (1 - Real.exp (-(2 * π))) * (Real.exp (-π) / π)
  refine ⟨C1 * (1 + C_tail) + 2 * C2 / π, by positivity, fun ζ hζ => ?_⟩
  set σ : ℝ := ζ.re
  set y : ℝ := ζ.im
  have hσ0 : 0 < σ := hζ.1
  have hσ1 : σ < 1 := hζ.2
  have hsin_pos : 0 < Real.sin (π * σ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hsin_ne : ∀ t : ℝ, Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ))) ≠ 0 :=
    fun t => sin_arg_ne_zero t hζ
  have hsin_lb : ∀ t : ℝ, Real.sin (π * σ) ≤ ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ := fun t => by
    have hsq := norm_sin_sq ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))
    rw [re_arg ζ t, im_arg ζ t] at hsq
    exact le_of_sq_le_sq (by rw [hsq]; nlinarith [sq_nonneg (Real.sinh (π * (y - t)))]) (norm_nonneg _)
  have hsin_sinh : ∀ t : ℝ, |Real.sinh (π * (y - t))| ≤ ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ := fun t => by
    have hsq := norm_sin_sq ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))
    rw [re_arg ζ t, im_arg ζ t] at hsq
    exact le_of_sq_le_sq (by rw [hsq, sq_abs]; nlinarith [sq_nonneg (Real.sin (π * σ))]) (norm_nonneg _)
  have hinv_exp : ∀ t : ℝ, 1 ≤ |y - t| →
      1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ≤
        2 / (1 - Real.exp (-(2 * π))) * Real.exp (-(π * |y - t|)) := fun t ht => by
    have hsh := sinh_pi_lower (m := 1) (s := |y - t|) ht
    have hsh_abs : |Real.sinh (π * (y - t))| = Real.sinh (π * |y - t|) := by
      rcases le_total 0 (y - t) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
      · rw [abs_of_nonpos h, show π * -(y - t) = -(π * (y - t)) by ring, Real.sinh_neg,
          abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith))]
    have hlb : (1 - Real.exp (-(2 * π))) / 2 * Real.exp (π * |y - t|) ≤
        ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ := by
      calc (1 - Real.exp (-(2 * π))) / 2 * Real.exp (π * |y - t|)
          ≤ Real.sinh (π * |y - t|) := by simpa [mul_one] using hsh
        _ = |Real.sinh (π * (y - t))| := hsh_abs.symm
        _ ≤ ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ := hsin_sinh t
    have hpos_l : 0 < (1 - Real.exp (-(2 * π))) / 2 * Real.exp (π * |y - t|) := by positivity
    calc 1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖
        ≤ 1 / ((1 - Real.exp (-(2 * π))) / 2 * Real.exp (π * |y - t|)) :=
          one_div_le_one_div_of_le hpos_l hlb
      _ = 2 / (1 - Real.exp (-(2 * π))) * Real.exp (-(π * |y - t|)) := by
          rw [Real.exp_neg (π * |y - t|)]; field_simp [hq_pos.ne', (Real.exp_pos (π * |y - t|)).ne']
  -- Integrability of `g(t) = uR1(t) / sin(π(ζ - i t))`
  let g : ℝ → ℂ := fun t => (uR1 t : ℂ) / Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp continuous_uR1).div
      (Complex.continuous_sin.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))))
      hsin_ne
  have hexp_shift_int : Integrable (fun t : ℝ => Real.exp (-(π * |y - t|))) := by
    have h := integrable_exp_neg_pi_abs.comp_sub_left y
    exact h
  have hg_int : Integrable g := by
    set Mσ : ℝ := max (Real.exp π / Real.sin (π * σ)) (2 / (1 - Real.exp (-(2 * π))))
    refine (hexp_shift_int.const_mul (C1 * Mσ)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [g]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div, mul_assoc]
    refine mul_le_mul (hC1 t) ?_ (by positivity) hC1_nn
    rcases le_or_gt 1 |y - t| with h1 | h1
    · exact (hinv_exp t h1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have h1' : 1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ≤ 1 / Real.sin (π * σ) :=
        one_div_le_one_div_of_le hsin_pos (hsin_lb t)
      have hexp1 : 1 ≤ Real.exp π * Real.exp (-(π * |y - t|)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc 1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖
          ≤ (1 / Real.sin (π * σ)) * 1 := by linarith
        _ ≤ (1 / Real.sin (π * σ)) * (Real.exp π * Real.exp (-(π * |y - t|))) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = (Real.exp π / Real.sin (π * σ)) * Real.exp (-(π * |y - t|)) := by ring
        _ ≤ Mσ * Real.exp (-(π * |y - t|)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- Integrability of `f_orig(t) = -(uR t) * π * cos(π(ζ - it)) / sin(π(ζ - it))²`
  let f_orig : ℝ → ℂ := fun t =>
    -(uR t : ℂ) * (π : ℂ) * Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ))) /
      Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ))) ^ 2
  have hf_orig_eq : deriv outerH ζ = ∫ t : ℝ, f_orig t := (hasDerivAt_outerH hζ).deriv
  -- `|uR t| ≤ |uR 0| + C1 * |t|`
  have huR_lin : ∀ t : ℝ, |uR t| ≤ |uR 0| + C1 * |t| := fun t => by
    have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le (f := uR) (s := univ) (C := C1)
      (fun s _ => (hasDerivAt_uR s).differentiableAt)
      (fun s _ => by rw [(hasDerivAt_uR s).deriv, Real.norm_eq_abs]; exact hC1 s)
      convex_univ (mem_univ 0) (mem_univ t)
    simp only [Real.norm_eq_abs, sub_zero] at hdiff
    have := abs_sub_abs_le_abs_sub (uR t) (uR 0)
    linarith
  have hf_orig_int : Integrable f_orig := by
    have hcont : Continuous f_orig := by
      refine ((((Complex.continuous_ofReal.comp contDiff_uR.continuous).neg.mul continuous_const).mul
        (Complex.continuous_cos.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))))).div
        ((Complex.continuous_sin.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))).pow 2)
        fun t => pow_ne_zero 2 (hsin_ne t)
    have hcos_le : ∀ t : ℝ, ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ≤ Real.cosh (π * |y - t|) := fun t => by
      have hsq : ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 =
          Real.cos (π * σ) ^ 2 + Real.sinh (π * (y - t)) ^ 2 := by
        have hw : (π : ℂ) * (ζ - Complex.I * (t : ℂ)) = ((π * σ : ℝ) : ℂ) + ((π * (y - t) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [σ, y]
        rw [hw, norm_sq_complex_cos]
      have hle : ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 ≤ Real.cosh (π * |y - t|) ^ 2 := by
        rw [hsq, Real.cosh_sq]
        have hc1 : Real.cos (π * σ) ^ 2 ≤ 1 := by
          have := Real.sin_sq_add_cos_sq (π * σ); nlinarith [sq_nonneg (Real.sin (π * σ))]
        have hs_eq : Real.sinh (π * (y - t)) ^ 2 = Real.sinh (π * |y - t|) ^ 2 := by
          rcases le_total 0 (y - t) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg, neg_sq]
        linarith
      exact le_of_sq_le_sq hle (Real.cosh_pos _).le
    have hdom : Integrable (fun t : ℝ => Real.exp (-(π / 2 * |y - t|))) := by
      have hbase : Integrable (fun u : ℝ => Real.exp (-(π / 2 * |u|))) := by
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
        refine ⟨?_, ?_⟩
        · refine (integrableOn_exp_mul_Iic (by positivity : (0 : ℝ) < π / 2) 0).congr_fun
            (fun t ht => by rw [abs_of_nonpos ht]; congr 1; ring) measurableSet_Iic
        · refine (integrableOn_exp_mul_Ioi (by linarith : -(π / 2) < 0) 0).congr_fun
            (fun t ht => by rw [abs_of_pos ht]; congr 1; ring) measurableSet_Ioi
      exact hbase.comp_sub_left y
    -- On `|y - t| ≥ 1`, `‖f_orig t‖ ≤ C * (1 + |y - t|) * exp(-π |y - t|) ≤ C' * exp(-(π/2) |y - t|)`
    set A : ℝ := |uR 0| + C1 * |y| + C1
    set K0 : ℝ := π * A * (Real.cosh π / Real.sin (π * σ) ^ 2 * Real.exp (π / 2) +
        4 / (1 - Real.exp (-(2 * π))) ^ 2 * 2)
    refine (hdom.const_mul K0).mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [f_orig]
    rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]
    have huR_y : |uR t| ≤ A * (1 + |y - t|) := by
      have ht_le : |t| ≤ |y| + |y - t| := by
        have := abs_sub_abs_le_abs_sub t y; rw [abs_sub_comm] at this; linarith
      have h1 := huR_lin t
      have h2 := mul_le_mul_of_nonneg_left ht_le hC1_nn
      have hdiff : A * (1 + |y - t|) - (|uR 0| + C1 * (|y| + |y - t|)) =
          (|uR 0| + C1 * |y|) * |y - t| + C1 := by dsimp only [A]; ring
      have hnn : 0 ≤ (|uR 0| + C1 * |y|) * |y - t| + C1 := by positivity
      linarith only [h1, h2, hdiff, hnn]
    rcases le_or_gt 1 |y - t| with h1 | h1
    · have hinv := hinv_exp t h1
      have hch_le : Real.cosh (π * |y - t|) ≤ Real.exp (π * |y - t|) := by
        rw [Real.cosh_eq]
        have : Real.exp (-(π * |y - t|)) ≤ Real.exp (π * |y - t|) := Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hlin_exp : (1 + |y - t|) * Real.exp (-(π * |y - t|)) ≤ 2 * Real.exp (-(π / 2 * |y - t|)) := by
        have hlin : (1 + |y - t|) ≤ 2 * Real.exp ((π / 2) * |y - t|) := by
          have := Real.add_one_le_exp ((π / 2) * |y - t|)
          have hpi3 := Real.pi_gt_three
          nlinarith [abs_nonneg (y - t)]
        calc (1 + |y - t|) * Real.exp (-(π * |y - t|))
            ≤ 2 * Real.exp ((π / 2) * |y - t|) * Real.exp (-(π * |y - t|)) := by gcongr
          _ = 2 * Real.exp (-(π / 2 * |y - t|)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hsin_sq : 1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 ≤
          (4 / (1 - Real.exp (-(2 * π))) ^ 2) * Real.exp (-(2 * (π * |y - t|))) := by
        have hsq := pow_le_pow_left₀ (by positivity) hinv 2
        rw [div_pow, one_pow, mul_pow, div_pow, ← Real.exp_nat_mul] at hsq
        simpa [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_neg] using hsq
      have hcomb : Real.cosh (π * |y - t|) / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 ≤
          (4 / (1 - Real.exp (-(2 * π))) ^ 2) * Real.exp (-(π * |y - t|)) := by
        rw [div_eq_mul_one_div]
        calc Real.cosh (π * |y - t|) * (1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2)
            ≤ Real.exp (π * |y - t|) * ((4 / (1 - Real.exp (-(2 * π))) ^ 2) * Real.exp (-(2 * (π * |y - t|)))) :=
              mul_le_mul hch_le hsin_sq (by positivity) (Real.exp_pos _).le
          _ = (4 / (1 - Real.exp (-(2 * π))) ^ 2) * (Real.exp (π * |y - t|) * Real.exp (-(2 * (π * |y - t|)))) := by ring
          _ = (4 / (1 - Real.exp (-(2 * π))) ^ 2) * Real.exp (-(π * |y - t|)) := by
              rw [← Real.exp_add]; congr 2; ring
      calc |uR t| * π * ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ /
            ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2
          = π * |uR t| * (‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ /
              ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2) := by ring
        _ ≤ π * (A * (1 + |y - t|)) * ((4 / (1 - Real.exp (-(2 * π))) ^ 2) * Real.exp (-(π * |y - t|))) := by
            have hdiv_le : ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ /
                ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 ≤
                (4 / (1 - Real.exp (-(2 * π))) ^ 2) * Real.exp (-(π * |y - t|)) :=
              (div_le_div_of_nonneg_right (hcos_le t) (sq_nonneg _)).trans hcomb
            exact mul_le_mul (mul_le_mul_of_nonneg_left huR_y hpi.le) hdiv_le (by positivity) (by positivity)
        _ = π * A * (4 / (1 - Real.exp (-(2 * π))) ^ 2) * ((1 + |y - t|) * Real.exp (-(π * |y - t|))) := by ring
        _ ≤ π * A * (4 / (1 - Real.exp (-(2 * π))) ^ 2) * (2 * Real.exp (-(π / 2 * |y - t|))) := by gcongr
        _ ≤ K0 * Real.exp (-(π / 2 * |y - t|)) := by
            dsimp only [K0]
            have h0 : 0 ≤ π * A * (Real.cosh π / Real.sin (π * σ) ^ 2 * Real.exp (π / 2)) *
                Real.exp (-(π / 2 * |y - t|)) := by positivity
            linarith
    · have hch_le : Real.cosh (π * |y - t|) ≤ Real.cosh π :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by positivity), abs_of_pos hpi]; nlinarith)
      have hsin_sq : Real.sin (π * σ) ^ 2 ≤ ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 :=
        pow_le_pow_left₀ hsin_pos.le (hsin_lb t) 2
      have hexp1 : 1 ≤ Real.exp (π / 2) * Real.exp (-(π / 2 * |y - t|)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have huR_1 : |uR t| ≤ A := by
        have ht_le : |t| ≤ |y| + |y - t| := by
          have := abs_sub_abs_le_abs_sub t y; rw [abs_sub_comm] at this; linarith
        have h2 := mul_le_mul_of_nonneg_left (show |t| ≤ |y| + 1 by linarith) hC1_nn
        have := huR_lin t; dsimp only [A]; linarith
      have hstep : |uR t| * π * ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ /
          ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 ≤
          π * A * (Real.cosh π / Real.sin (π * σ) ^ 2) * (Real.exp (π / 2) * Real.exp (-(π / 2 * |y - t|))) := by
        have hle1 : |uR t| * π * ‖Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ /
            ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))‖ ^ 2 ≤
            π * A * (Real.cosh π / Real.sin (π * σ) ^ 2) * 1 := by
          have hdiv := div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_right huR_1 hpi.le) ((hcos_le t).trans hch_le)
              (norm_nonneg _) (by positivity))
            (by positivity) hsin_sq
          linarith [show A * π * Real.cosh π / Real.sin (π * σ) ^ 2 =
            π * A * (Real.cosh π / Real.sin (π * σ) ^ 2) * 1 by ring]
        exact hle1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      refine hstep.trans ?_
      dsimp only [K0]
      have h0 : 0 ≤ π * A * (4 / (1 - Real.exp (-(2 * π))) ^ 2 * 2) * Real.exp (-(π / 2 * |y - t|)) := by positivity
      linarith [show π * A * (Real.cosh π / Real.sin (π * σ) ^ 2) * (Real.exp (π / 2) * Real.exp (-(π / 2 * |y - t|))) +
          π * A * (4 / (1 - Real.exp (-(2 * π))) ^ 2 * 2) * Real.exp (-(π / 2 * |y - t|)) =
          π * A * (Real.cosh π / Real.sin (π * σ) ^ 2 * Real.exp (π / 2) +
            4 / (1 - Real.exp (-(2 * π))) ^ 2 * 2) * Real.exp (-(π / 2 * |y - t|)) by ring]
  -- IBP identity: `∫ t, f_orig t = -I * ∫ t, g t` via `[-R, R]` and `R → ∞`
  have hIBP : ∫ t : ℝ, f_orig t = -Complex.I * ∫ t : ℝ, g t := by
    let u : ℝ → ℂ := fun t => (uR t : ℂ)
    let u' : ℝ → ℂ := fun t => (uR1 t : ℂ)
    let v : ℝ → ℂ := fun t => (1 : ℂ) / Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))
    let v' : ℝ → ℂ := fun t =>
      Complex.I * (π : ℂ) * Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ))) /
        Complex.sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ))) ^ 2
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => (hasDerivAt_uR t).ofReal_comp
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
      have harg : HasDerivAt (fun s : ℝ => (π : ℂ) * (ζ - Complex.I * (s : ℂ))) (-(π : ℂ) * Complex.I) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => ζ - Complex.I * (s : ℂ)) (-Complex.I) t := by
          simpa using (h1.const_mul Complex.I).const_sub ζ
        exact (h2.const_mul (π : ℂ)).congr_deriv (by ring)
      have hsin_d : HasDerivAt (fun s : ℝ => Complex.sin ((π : ℂ) * (ζ - Complex.I * (s : ℂ))))
          (Complex.cos ((π : ℂ) * (ζ - Complex.I * (t : ℂ))) * (-(π : ℂ) * Complex.I)) t := by
        have hs := ((Complex.hasDerivAt_sin ((π : ℂ) * (ζ - Complex.I * (t : ℂ)))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg
        exact hs.congr_deriv (by simp [ContinuousLinearMap.smulRight_apply]; ring)
      refine ((hasDerivAt_const t (1 : ℂ)).div hsin_d (hsin_ne t)).congr_deriv ?_
      dsimp only [v']; ring
    have hfin : ∀ R : ℝ, ∫ t in (-R)..R, f_orig t =
        Complex.I * (u R * v R - u (-R) * v (-R)) - Complex.I * ∫ t in (-R)..R, g t := fun R => by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
        (fun t _ => hu t) (fun t _ => hv t)
        ((Complex.continuous_ofReal.comp continuous_uR1).intervalIntegrable _ _)
        (((continuous_const.mul (Complex.continuous_cos.comp
            (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))))).div
          ((Complex.continuous_sin.comp
            (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))).pow 2)
          fun t => pow_ne_zero 2 (hsin_ne t)).intervalIntegrable _ _)
      have hfg1 : ∫ t in (-R)..R, f_orig t = Complex.I * ∫ t in (-R)..R, u t * v' t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [f_orig, u, v']
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        ring_nf
        rw [Complex.I_sq]; ring
      have hfg2 : ∫ t in (-R)..R, u' t * v t = ∫ t in (-R)..R, g t := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [u', v, g]; ring
      rw [hfg1, h1, hfg2]; ring
    -- Limits as `R → ∞`
    have hlim_L : Tendsto (fun R : ℝ => ∫ t in (-R)..R, f_orig t) atTop (𝓝 (∫ t : ℝ, f_orig t)) :=
      intervalIntegral_tendsto_integral hf_orig_int tendsto_neg_atTop_atBot tendsto_id
    have hlim_g : Tendsto (fun R : ℝ => ∫ t in (-R)..R, g t) atTop (𝓝 (∫ t : ℝ, g t)) :=
      intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
    have huv_zero : ∀ s : ℝ → ℝ, Tendsto (fun R => |y - s R|) atTop atTop →
        (∃ B : ℝ, ∀ᶠ R in atTop, |s R| ≤ |y| + |y - s R| + B) →
        Tendsto (fun R => u (s R) * v (s R)) atTop (𝓝 0) := fun s hs _ => by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom0 : Tendsto (fun R : ℝ =>
          ((|uR 0| + C1 * |y| + C1) * (2 / (1 - Real.exp (-(2 * π))))) *
            ((1 + |y - s R|) * Real.exp (-(π * |y - s R|)))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun x : ℝ => (1 + x) * Real.exp (-(π * x))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => 2 * Real.exp (-(π / 2 * x))) atTop (𝓝 0) := by
            have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(π / 2) < 0))
            simpa using this.const_mul 2
          refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun x hx => by positivity⟩)
            (eventually_atTop.mpr ⟨0, fun x hx => ?_⟩) h1
          have hexp : 1 + x ≤ 2 * Real.exp ((π / 2) * x) := by
            have := Real.add_one_le_exp ((π / 2) * x); nlinarith [Real.pi_gt_three]
          calc (1 + x) * Real.exp (-(π * x))
              ≤ 2 * Real.exp ((π / 2) * x) * Real.exp (-(π * x)) := by gcongr
            _ = 2 * Real.exp (-(π / 2 * x)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        simpa using (hlin.comp hs).const_mul ((|uR 0| + C1 * |y| + C1) * (2 / (1 - Real.exp (-(2 * π)))))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom0
      filter_upwards [hs.eventually_ge_atTop 1] with R hR
      dsimp only [u, v]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one]
      have hinv := hinv_exp (s R) hR
      have ht_le : |s R| ≤ |y| + |y - s R| := by
        have := abs_sub_abs_le_abs_sub (s R) y; rw [abs_sub_comm] at this; linarith
      have hu_le : |uR (s R)| ≤ (|uR 0| + C1 * |y| + C1) * (1 + |y - s R|) := by
        have h1 := huR_lin (s R)
        have h2 := mul_le_mul_of_nonneg_left ht_le hC1_nn
        have hdiff : (|uR 0| + C1 * |y| + C1) * (1 + |y - s R|) - (|uR 0| + C1 * (|y| + |y - s R|)) =
            (|uR 0| + C1 * |y|) * |y - s R| + C1 := by ring
        have hnn : 0 ≤ (|uR 0| + C1 * |y|) * |y - s R| + C1 := by positivity
        linarith only [h1, h2, hdiff, hnn]
      calc |uR (s R)| * (1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * (s R : ℂ)))‖)
          ≤ ((|uR 0| + C1 * |y| + C1) * (1 + |y - s R|)) *
              (2 / (1 - Real.exp (-(2 * π))) * Real.exp (-(π * |y - s R|))) :=
            mul_le_mul hu_le hinv (by positivity) (by positivity)
        _ = (|uR 0| + C1 * |y| + C1) * (2 / (1 - Real.exp (-(2 * π)))) *
              ((1 + |y - s R|) * Real.exp (-(π * |y - s R|))) := by ring
    have huv_pos : Tendsto (fun R : ℝ => u R * v R) atTop (𝓝 0) :=
      huv_zero id (by
        rw [tendsto_atTop_atTop]
        intro M; refine ⟨|y| + M, fun R hR => ?_⟩
        dsimp only [id]
        have h1 : |R| - |y| ≤ |y - R| := by
          have := abs_sub_abs_le_abs_sub R y; rw [abs_sub_comm] at this; exact this
        have hR' : R ≤ |R| := le_abs_self R
        linarith only [hR, h1, hR']) ⟨0, Eventually.of_forall fun R => by
          dsimp only [id]
          have := abs_sub_abs_le_abs_sub R y; rw [abs_sub_comm] at this; linarith only [this]⟩
    have huv_neg : Tendsto (fun R : ℝ => u (-R) * v (-R)) atTop (𝓝 0) :=
      huv_zero Neg.neg (by
        rw [tendsto_atTop_atTop]
        intro M; refine ⟨|y| + M, fun R hR => ?_⟩
        have h1 : R - |y| ≤ |y - -R| := by
          have := abs_sub_abs_le_abs_sub (-R) y; rw [abs_neg, abs_sub_comm] at this
          linarith only [this, le_abs_self R]
        linarith only [hR, h1]) ⟨0, Eventually.of_forall fun R => by
          have := abs_sub_abs_le_abs_sub (-R) y; rw [abs_sub_comm] at this; linarith only [this]⟩
    have hlim_R : Tendsto (fun R : ℝ => Complex.I * (u R * v R - u (-R) * v (-R)) -
        Complex.I * ∫ t in (-R)..R, g t) atTop (𝓝 (-Complex.I * ∫ t : ℝ, g t)) := by
      have h1 := ((huv_pos.sub huv_neg).const_mul Complex.I).sub (hlim_g.const_mul Complex.I)
      simpa using h1
    have hlim_L' : Tendsto (fun R : ℝ => Complex.I * (u R * v R - u (-R) * v (-R)) -
        Complex.I * ∫ t in (-R)..R, g t) atTop (𝓝 (∫ t : ℝ, f_orig t)) :=
      hlim_L.congr hfin
    exact tendsto_nhds_unique hlim_L' hlim_R
  -- Step B: bound `‖∫ t, g t‖` by shifting `t = y + u` and splitting `|u| ≤ 1` vs `|u| > 1`
  rw [hf_orig_eq, hIBP, norm_mul, norm_neg, Complex.norm_I, one_mul]
  let h : ℝ → ℂ := fun u => (uR1 (y + u) : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))
  have hh_eq : ∀ u : ℝ, g (y + u) = h u := fun u => by
    dsimp only [g, h]
    congr 2
    have hζ_eq : ζ = (σ : ℂ) + Complex.I * (y : ℂ) := by apply Complex.ext <;> simp [σ, y]
    rw [hζ_eq]; push_cast; ring
  have hint_shift : ∫ t : ℝ, g t = ∫ u : ℝ, h u := by
    rw [← MeasureTheory.integral_add_left_eq_self g y]
    congr 1; ext u; exact hh_eq u
  have hh_int : Integrable h := by
    have := hg_int.comp_add_left y
    exact this.congr (ae_of_all _ hh_eq)
  rw [hint_shift]
  -- Split `ℝ = Ioc (-1) 1 ∪ (Ioc (-1) 1)ᶜ`
  have hsplit_set : ∫ u : ℝ, h u = (∫ u in Ioc (-1 : ℝ) 1, h u) + ∫ u in (Ioc (-1 : ℝ) 1)ᶜ, h u := by
    rw [← MeasureTheory.setIntegral_union (disjoint_compl_right) measurableSet_Ioc.compl hh_int.integrableOn hh_int.integrableOn,
      union_compl_self, setIntegral_univ]
  rw [hsplit_set]
  refine (norm_add_le _ _).trans ?_
  -- Bound on `Ioc (-1) 1` (`= ∫ u in (-1)..1, h u`)
  have h_mid : ‖∫ u in Ioc (-1 : ℝ) 1, h u‖ ≤ C1 + 2 * C2 / π := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let h1 : ℝ → ℂ := fun u => (uR1 y : ℂ) * ((1 : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))))
    let h2 : ℝ → ℂ := fun u => ((uR1 (y + u) - uR1 y : ℝ) : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))
    have hsum : ∀ u : ℝ, h u = h1 u + h2 u := fun u => by
      dsimp only [h, h1, h2]; push_cast; ring
    have hsin_u_ne : ∀ u : ℝ, Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ))) ≠ 0 := fun u => by
      have harg : (π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)) = (π : ℂ) * (ζ - Complex.I * ((y + u : ℝ) : ℂ)) := by
        have hζ_eq : ζ = (σ : ℂ) + Complex.I * (y : ℂ) := by apply Complex.ext <;> simp [σ, y]
        rw [hζ_eq]; push_cast; ring
      rw [harg]; exact hsin_ne (y + u)
    have hh1_int : IntervalIntegrable h1 volume (-1) 1 :=
      (continuous_const.mul (continuous_const.div
        (Complex.continuous_sin.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))))
        hsin_u_ne)).intervalIntegrable _ _
    have hh2_int : IntervalIntegrable h2 volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp ((continuous_uR1.comp (continuous_const.add continuous_id)).sub continuous_const)).div
        (Complex.continuous_sin.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))))
        hsin_u_ne).intervalIntegrable _ _
    simp_rw [hsum]
    rw [intervalIntegral.integral_add hh1_int hh2_int]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · dsimp only [h1]
      rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |uR1 y| * ‖∫ u in (-1 : ℝ)..1, (1 : ℂ) / Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))‖
          ≤ C1 * 1 := mul_le_mul (hC1 y) (norm_integral_inv_sin_Icc_le_one hσ0 hσ1) (norm_nonneg _) hC1_nn
        _ = C1 := mul_one _
    · have hh2_bd : ∀ u ∈ Set.uIoc (-1 : ℝ) 1, ‖h2 u‖ ≤ C2 / π := fun u _ => by
        dsimp only [h2]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hlip : |uR1 (y + u) - uR1 y| ≤ C2 * |u| := by
          have := Convex.norm_image_sub_le_of_norm_deriv_le (f := uR1) (s := univ) (C := C2)
            (fun s _ => (hasDerivAt_uR1 s).differentiableAt)
            (fun s _ => by rw [(hasDerivAt_uR1 s).deriv, Real.norm_eq_abs]; exact hC2 s)
            convex_univ (mem_univ y) (mem_univ (y + u))
          simpa [Real.norm_eq_abs] using this
        by_cases hu0 : u = 0
        · subst hu0; simp [show (0 : ℝ) ≤ C2 / π by positivity]
        · have hsin_u : π * |u| ≤ ‖Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))‖ := by
            have harg : (π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)) = (π : ℂ) * (ζ - Complex.I * ((y + u : ℝ) : ℂ)) := by
              have hζ_eq : ζ = (σ : ℂ) + Complex.I * (y : ℂ) := by apply Complex.ext <;> simp [σ, y]
              rw [hζ_eq]; push_cast; ring
            rw [harg]
            have h1 := hsin_sinh (y + u)
            rw [show y - (y + u) = -u by ring, mul_neg, Real.sinh_neg, abs_neg] at h1
            have h2 : π * |u| ≤ |Real.sinh (π * u)| := by
              rcases le_total 0 u with h | h
              · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
                exact Real.self_le_sinh_iff.mpr (by positivity)
              · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith)),
                  ← Real.sinh_neg, show -(π * u) = π * -u by ring]
                exact Real.self_le_sinh_iff.mpr (by nlinarith)
            exact h2.trans h1
          have hpu_pos : 0 < π * |u| := mul_pos hpi (abs_pos.mpr hu0)
          calc |uR1 (y + u) - uR1 y| / ‖Complex.sin ((π : ℂ) * ((σ : ℂ) - Complex.I * (u : ℂ)))‖
              ≤ (C2 * |u|) / (π * |u|) := div_le_div₀ (by positivity) hlip hpu_pos hsin_u
            _ = C2 / π := by field_simp [abs_ne_zero.mpr hu0]
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const hh2_bd
      simpa [show |(1 : ℝ) - -1| = 2 by norm_num, mul_div_assoc] using hnb.trans_eq (by ring)
  -- Bound on `(Ioc (-1) 1)ᶜ`
  have h_tail : ‖∫ u in (Ioc (-1 : ℝ) 1)ᶜ, h u‖ ≤ C1 * C_tail := by
    have hsub : (Ioc (-1 : ℝ) 1)ᶜ ⊆ Iic (-1 : ℝ) ∪ Ioi (1 : ℝ) := by
      intro u hu
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hu
      exact hu
    have hdom_u : ∀ u ∈ (Ioc (-1 : ℝ) 1)ᶜ,
        ‖h u‖ ≤ (C1 * (2 / (1 - Real.exp (-(2 * π))))) * Real.exp (-(π * |u|)) := fun u hu => by
      have hu1 : 1 ≤ |u| := by
        rcases hsub hu with hlo | hhi
        · have hlo' : u ≤ -1 := mem_Iic.mp hlo
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hhi' : 1 < u := mem_Ioi.mp hhi
          rw [abs_of_pos (by linarith)]; exact hhi'.le
      rw [← hh_eq u]
      dsimp only [g]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div]
      have hinv := hinv_exp (y + u) (by simpa [show y - (y + u) = -u by ring] using hu1)
      rw [show y - (y + u) = -u by ring, abs_neg] at hinv
      calc |uR1 (y + u)| * (1 / ‖Complex.sin ((π : ℂ) * (ζ - Complex.I * ((y + u : ℝ) : ℂ)))‖)
          ≤ C1 * (2 / (1 - Real.exp (-(2 * π))) * Real.exp (-(π * |u|))) :=
            mul_le_mul (hC1 _) hinv (by positivity) hC1_nn
        _ = (C1 * (2 / (1 - Real.exp (-(2 * π))))) * Real.exp (-(π * |u|)) := by ring
    -- Use `norm_integral_le_integral_norm` + `setIntegral_mono_on`
    have hint_dom : IntegrableOn (fun u : ℝ => (C1 * (2 / (1 - Real.exp (-(2 * π))))) * Real.exp (-(π * |u|)))
        (Ioc (-1 : ℝ) 1)ᶜ := (integrable_exp_neg_pi_abs.const_mul _).integrableOn
    have hle1 : ‖∫ u in (Ioc (-1 : ℝ) 1)ᶜ, h u‖ ≤
        ∫ u in (Ioc (-1 : ℝ) 1)ᶜ, (C1 * (2 / (1 - Real.exp (-(2 * π))))) * Real.exp (-(π * |u|)) :=
      (norm_integral_le_integral_norm _).trans <|
        setIntegral_mono_on hh_int.norm.integrableOn hint_dom measurableSet_Ioc.compl hdom_u
    have hle2 : ∫ u in (Ioc (-1 : ℝ) 1)ᶜ, Real.exp (-(π * |u|)) ≤ 2 * (Real.exp (-π) / π) := by
      have hmono := setIntegral_mono_set (integrable_exp_neg_pi_abs.integrableOn)
        (ae_of_all _ fun u => (Real.exp_pos _).le) hsub.eventuallySubset
      have hunion : ∫ u in Iic (-1 : ℝ) ∪ Ioi (1 : ℝ), Real.exp (-(π * |u|)) =
          (∫ u in Iic (-1 : ℝ), Real.exp (-(π * |u|))) + ∫ u in Ioi (1 : ℝ), Real.exp (-(π * |u|)) :=
        MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [mem_Iic.mp hx1, mem_Ioi.mp hx2])
          measurableSet_Ioi integrable_exp_neg_pi_abs.integrableOn integrable_exp_neg_pi_abs.integrableOn
      have hpos_val : ∫ u in Ioi (1 : ℝ), Real.exp (-(π * |u|)) = Real.exp (-π) / π := by
        have hcongr : ∫ u in Ioi (1 : ℝ), Real.exp (-(π * |u|)) = ∫ u in Ioi (1 : ℝ), Real.exp ((-π) * u) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu => by
            rw [abs_of_pos (by linarith [mem_Ioi.mp hu])]; congr 1; ring
        rw [hcongr, integral_exp_mul_Ioi (by linarith : -π < 0) 1]
        rw [mul_one, neg_div, div_neg, neg_neg]
      have hneg_val : ∫ u in Iic (-1 : ℝ), Real.exp (-(π * |u|)) = Real.exp (-π) / π := by
        have hcongr : ∫ u in Iic (-1 : ℝ), Real.exp (-(π * |u|)) = ∫ u in Iic (-1 : ℝ), Real.exp (π * u) :=
          setIntegral_congr_fun measurableSet_Iic fun u hu => by
            rw [abs_of_nonpos (by linarith [mem_Iic.mp hu])]; congr 1; ring
        rw [hcongr, integral_exp_mul_Iic hpi (-1)]
        simp [mul_neg, mul_one]
      rw [hunion, hpos_val, hneg_val] at hmono
      linarith
    calc ‖∫ u in (Ioc (-1 : ℝ) 1)ᶜ, h u‖
        ≤ (C1 * (2 / (1 - Real.exp (-(2 * π))))) * ∫ u in (Ioc (-1 : ℝ) 1)ᶜ, Real.exp (-(π * |u|)) := by
            rwa [integral_const_mul] at hle1
      _ ≤ (C1 * (2 / (1 - Real.exp (-(2 * π))))) * (2 * (Real.exp (-π) / π)) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = C1 * C_tail := by dsimp only [C_tail]; ring
  linarith

/-- Closed form of `ctHGk .ce (-1)` on the open strip `0 < Re ζ < 1`:
`ctHGk .ce (-1) ζ = (π/2)² * exp(-outerH ζ) / (sin(π ζ / 2)² * ζ^{1/2} * (1 - ζ)^{1/2})`. -/
lemma ctHGk_ce_strip_eq {ζ : ℂ} (hζ : ζ ∈ strip) :
    ctHGk .ce (-1) ζ =
      ((π / 2 : ℝ) : ℂ) ^ 2 * Complex.exp (-outerH ζ) /
        (Complex.sin ((π : ℂ) * ζ / 2) ^ 2 * ζ ^ (1 / 2 : ℂ) * (1 - ζ) ^ (1 / 2 : ℂ)) := by
  have h0 : ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hζ.1]
  have h1 : 1 - ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hζ.2]
  have hζ52 : ζ ^ (5 / 2 : ℂ) = ζ ^ 2 * ζ ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ h0, Complex.cpow_two]
  have h1ζ52 : (1 - ζ) ^ (5 / 2 : ℂ) = (1 - ζ) ^ 2 * (1 - ζ) ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ h1, Complex.cpow_two]
  have hsin_ne : Complex.sin ((π : ℂ) * ζ / 2) ≠ 0 :=
    ce_sin_half_ne_zero_strip (strip_subset_closedStrip hζ) h0
  unfold ctHGk ctZK uctHCE
  rw [outerHbar_of_mem_strip hζ, hζ52, h1ζ52]
  have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have h1z2 : (1 - ζ) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  have hz12 : ζ ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero h0]; exact Complex.exp_ne_zero _
  have h1z12 : (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero h1]; exact Complex.exp_ne_zero _
  push_cast
  field_simp [hz2, h1z2, hz12, h1z12, hsin_ne]
  norm_num

/-- **Piecewise norm, derivative, and real-axis bounds for `ctHGk .ce (-1)`** on
`0 < Re ζ ≤ 1/2, 0 ≤ Im ζ`, with strictly absolute constants. -/
theorem ctHGk_ce_strip_bounds :
    ∃ c_H C_H : ℝ, 0 < c_H ∧ 0 < C_H ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
        (ctHGk .ce (-1) (s : ℂ)).im = 0 ∧
        c_H * s ^ (-(5 / 2 : ℝ)) ≤ (ctHGk .ce (-1) (s : ℂ)).re ∧
        (ctHGk .ce (-1) (s : ℂ)).re ≤ C_H * s ^ (-(5 / 2 : ℝ))) ∧
      (∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ 1 / 2 → 0 ≤ ζ.im →
        (ζ.im ≤ 1 →
          ‖ctHGk .ce (-1) ζ‖ ≤ C_H * ‖ζ‖ ^ (-(5 / 2 : ℝ)) ∧
          ‖deriv (ctHGk .ce (-1)) ζ‖ ≤ C_H * ‖ζ‖ ^ (-(7 / 2 : ℝ))) ∧
        (1 ≤ ζ.im →
          ‖ctHGk .ce (-1) ζ‖ ≤ C_H * (1 + ζ.im) * Real.exp (-(π * ζ.im)) ∧
          ‖deriv (ctHGk .ce (-1)) ζ‖ ≤ C_H * (1 + ζ.im) * Real.exp (-(π * ζ.im)))) := by
  obtain ⟨Cge, hCge⟩ := re_outerHbar_ge
  obtain ⟨Cbd, hCbd⟩ := re_outerHbar_bound
  obtain ⟨C_oh, hCoh_nn, hCoh⟩ := norm_deriv_outerH_le_strip
  obtain ⟨cB, CB, hcB, hCB, hbig⟩ := ctHGk_ce_big_two_sided
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  -- Near-origin bound (`0 ≤ ζ.im ≤ 1`, `0 < ζ.re ≤ 1/2`):
  -- `‖exp(-outerHbar ζ)‖ ≤ 4 * exp Cge`, `‖sin(πζ/2)‖ ≥ ‖ζ‖`, `‖1 - ζ‖ ≥ 1/2`
  set C_near : ℝ := (π ^ 2 / 4) * (4 * Real.exp Cge) * Real.sqrt 2
  set C_log : ℝ := 2 * C_oh + 4 * π * Real.cosh (π / 2) + 4
  set C_H : ℝ := max (max C_near CB) (max (C_near * C_log) (CB * (C_oh + 2 * π + 2))) + 1
  set c_H : ℝ := (π ^ 2 / 4) * Real.exp (-Cbd) / (Real.cosh (π / 4) ^ 2 * (π / 2) ^ 2)
  have hCH_pos : 0 < C_H := by positivity
  have hcH_pos : 0 < c_H := by positivity
  -- Helper: `‖sin(π ζ / 2)‖ ≥ ‖ζ‖` for `0 ≤ ζ.re ≤ 1/2, 0 ≤ ζ.im`
  have hsin_ge_norm : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 / 2 → 0 ≤ ζ.im →
      ‖ζ‖ ≤ ‖Complex.sin ((π : ℂ) * ζ / 2)‖ := fun ζ hre0 hre1 him0 => by
    have hsq := norm_sin_half_sq ζ
    have hs1 : ζ.re ≤ Real.sin (π * (ζ.re / 2)) := by
      have h := Real.mul_le_sin (by positivity : 0 ≤ π * (ζ.re / 2)) (by nlinarith : π * (ζ.re / 2) ≤ π / 2)
      have heq : 2 / π * (π * (ζ.re / 2)) = ζ.re := by field_simp [hpi.ne']
      linarith
    have hs2 : ζ.im ≤ Real.sinh (π * (ζ.im / 2)) := by
      calc ζ.im ≤ π * (ζ.im / 2) := by nlinarith
        _ ≤ Real.sinh (π * (ζ.im / 2)) := Real.self_le_sinh_iff.mpr (by positivity)
    have htn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle : ‖ζ‖ ^ 2 ≤ ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 := by
      rw [htn, hsq]
      exact add_le_add (pow_le_pow_left₀ hre0 hs1 2) (pow_le_pow_left₀ him0 hs2 2)
    exact le_of_sq_le_sq hle (norm_nonneg _)
  -- Helper: `‖ctHGk .ce (-1) ζ‖ ≤ C_near * ‖ζ‖^{-5/2}` on `0 < ζ.re ≤ 1/2, 0 ≤ ζ.im ≤ 1`
  have hnorm_near : ∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ 1 / 2 → 0 ≤ ζ.im → ζ.im ≤ 1 →
      ‖ctHGk .ce (-1) ζ‖ ≤ C_near * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := fun ζ hre0 hre1 him0 him1 => by
    have hζ : ζ ∈ strip := ⟨hre0, by linarith⟩
    have h0 : ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have h1 : 1 - ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
    have h1ζ_lb : 1 / 2 ≤ ‖1 - ζ‖ := by
      have : (1 - ζ).re = 1 - ζ.re := by simp
      calc (1 / 2 : ℝ) ≤ (1 - ζ).re := by linarith
        _ ≤ |(1 - ζ).re| := le_abs_self _
        _ ≤ ‖1 - ζ‖ := Complex.abs_re_le_norm _
    rw [ctHGk_ce_strip_eq hζ, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ π / 2),
      Complex.norm_exp, Complex.neg_re, norm_mul, norm_mul, norm_pow,
      Complex.norm_cpow_of_ne_zero h0, Complex.norm_cpow_of_ne_zero h1]
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
      Complex.one_im, zero_div, mul_zero, neg_zero, Real.exp_zero, mul_one, div_one]
    have hexp_bd : Real.exp (-(outerH ζ).re) ≤ 4 * Real.exp Cge := by
      have hge := hCge ζ (strip_subset_closedStrip hζ)
      rw [outerHbar_of_mem_strip hζ, abs_of_nonneg him0] at hge
      have hlog : 2 * Real.log (1 + ζ.im) ≤ Real.log 4 := by
        rw [show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
        gcongr; linarith
      calc Real.exp (-(outerH ζ).re)
          ≤ Real.exp (2 * Real.log (1 + ζ.im) + Cge) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (2 * Real.log (1 + ζ.im)) * Real.exp Cge := Real.exp_add _ _
        _ ≤ Real.exp (Real.log 4) * Real.exp Cge := by gcongr
        _ = 4 * Real.exp Cge := by rw [Real.exp_log (by norm_num)]
    have hsin_lb := hsin_ge_norm ζ hre0.le hre1 him0
    have h1ζ_rpow : (1 / Real.sqrt 2 : ℝ) ≤ ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by rwa [← one_div])
    have hden_lb : ‖ζ‖ ^ (5 / 2 : ℝ) * (1 / Real.sqrt 2) ≤
        ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
      have h52 : ‖ζ‖ ^ (5 / 2 : ℝ) = ‖ζ‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) := rpow_five_halves hζ_pos
      rw [h52]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hζ_pos.le hsin_lb 2) (by positivity))
        h1ζ_rpow (by positivity) (by positivity)
    calc (π / 2) ^ 2 * Real.exp (-(outerH ζ).re) /
          (‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) * ‖1 - ζ‖ ^ (1 / 2 : ℝ))
        ≤ (π / 2) ^ 2 * (4 * Real.exp Cge) / (‖ζ‖ ^ (5 / 2 : ℝ) * (1 / Real.sqrt 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) (by positivity) hden_lb
      _ = C_near * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := by
          dsimp only [C_near]
          rw [Real.rpow_neg hζ_pos.le]
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.rpow_pos_of_pos hζ_pos _).ne']
          ring
  -- Helper: logarithmic derivative identity for `ctHGk .ce (-1)` on `strip`
  have hderiv_eq : ∀ ζ ∈ strip,
      deriv (ctHGk .ce (-1)) ζ = ctHGk .ce (-1) ζ *
        (-deriv outerH ζ - (π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) / Complex.sin ((π : ℂ) * ζ / 2) -
          1 / (2 * ζ) + 1 / (2 * (1 - ζ))) := fun ζ hζ => by
    have h0 : ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hζ.1]
    have h1 : 1 - ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hζ.2]
    have hsin_ne : Complex.sin ((π : ℂ) * ζ / 2) ≠ 0 :=
      ce_sin_half_ne_zero_strip (strip_subset_closedStrip hζ) h0
    have hnum : HasDerivAt (fun w : ℂ => ((π / 2 : ℝ) : ℂ) ^ 2 * Complex.exp (-outerH w))
        (((π / 2 : ℝ) : ℂ) ^ 2 * Complex.exp (-outerH ζ) * (-deriv outerH ζ)) ζ := by
      have hd_oh := (hasDerivAt_outerH hζ)
      have hd_neg : HasDerivAt (fun w => -outerH w) (-deriv outerH ζ) ζ := by
        rw [hd_oh.deriv]; exact hd_oh.neg
      exact (hd_neg.cexp.const_mul _).congr_deriv (by ring)
    have hsin_d : HasDerivAt (fun w : ℂ => Complex.sin ((π : ℂ) * w / 2) ^ 2)
        ((π : ℂ) * Complex.sin ((π : ℂ) * ζ / 2) * Complex.cos ((π : ℂ) * ζ / 2)) ζ := by
      have harg : HasDerivAt (fun w : ℂ => (π : ℂ) * w / 2) ((π : ℂ) / 2) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (π : ℂ)).div_const 2
      have h2 := ((Complex.hasDerivAt_sin ((π : ℂ) * ζ / 2)).comp ζ harg).pow 2
      exact h2.congr_deriv (by simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hζ_d : HasDerivAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) ((1 / 2 : ℂ) * ζ ^ (-(1 / 2 : ℂ))) ζ := by
      have h := (hasDerivAt_id ζ).cpow_const (c := (1 / 2 : ℂ)) (Or.inl hζ.1)
      exact h.congr_deriv (by norm_num)
    have h1ζ_d : HasDerivAt (fun w : ℂ => (1 - w) ^ (1 / 2 : ℂ)) (-(1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ))) ζ := by
      have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) ζ := by simpa using (hasDerivAt_id ζ).const_sub (1 : ℂ)
      have h := hsub.cpow_const (c := (1 / 2 : ℂ)) (Or.inl (by simp; linarith [hζ.2]))
      exact h.congr_deriv (by norm_num)
    have hden_d := (hsin_d.mul hζ_d).mul h1ζ_d
    have hz12 : ζ ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero h0]; exact Complex.exp_ne_zero _
    have h1z12 : (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero h1]; exact Complex.exp_ne_zero _
    have hden_ne : Complex.sin ((π : ℂ) * ζ / 2) ^ 2 * ζ ^ (1 / 2 : ℂ) * (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsin_ne) hz12) h1z12
    have hquot := hnum.div hden_d hden_ne
    have hev : ctHGk .ce (-1) =ᶠ[𝓝 ζ] fun w : ℂ =>
        ((π / 2 : ℝ) : ℂ) ^ 2 * Complex.exp (-outerH w) /
          (Complex.sin ((π : ℂ) * w / 2) ^ 2 * w ^ (1 / 2 : ℂ) * (1 - w) ^ (1 / 2 : ℂ)) := by
      filter_upwards [isOpen_strip.mem_nhds hζ] with w hw using ctHGk_ce_strip_eq hw
    rw [(hquot.congr_of_eventuallyEq hev).deriv, ctHGk_ce_strip_eq hζ]
    dsimp only [Pi.mul_apply]
    have hz_neg : ζ ^ (-(1 / 2 : ℂ)) = ζ ^ (1 / 2 : ℂ) / ζ := by
      have hadd := Complex.cpow_add (-(1 / 2 : ℂ)) 1 h0
      rw [Complex.cpow_one] at hadd
      rw [eq_div_iff h0, ← hadd]; congr 1; norm_num
    have h1z_neg : (1 - ζ) ^ (-(1 / 2 : ℂ)) = (1 - ζ) ^ (1 / 2 : ℂ) / (1 - ζ) := by
      have hadd := Complex.cpow_add (-(1 / 2 : ℂ)) 1 h1
      rw [Complex.cpow_one] at hadd
      rw [eq_div_iff h1, ← hadd]; congr 1; norm_num
    rw [hz_neg, h1z_neg]
    field_simp [h0, h1, hsin_ne, hz12, h1z12]
    ring
  refine ⟨c_H, C_H, hcH_pos, hCH_pos, ?_, ?_⟩
  · -- Real axis `0 < s ≤ 1/2`
    intro s hs0 hs1
    have hζ : (s : ℂ) ∈ strip := ⟨by simpa using hs0, by simp; linarith⟩
    have hconj := ctHGk_ce_conj (-1) (strip_subset_closedStrip hζ)
    simp only [Complex.conj_ofReal] at hconj
    have him0 : (ctHGk .ce (-1) (s : ℂ)).im = 0 := by
      have := congrArg Complex.im hconj; simp at this; linarith
    -- `(outerH s).im = 0` so `exp(-outerH s) = Real.exp (-(outerH s).re)`
    have hoh_im : (outerH (s : ℂ)).im = 0 := by
      have h1 := outerHbar_conj (strip_subset_closedStrip hζ)
      rw [Complex.conj_ofReal, outerHbar_of_mem_strip hζ] at h1
      have := congrArg Complex.im h1; simp at this; linarith
    have hre_pos_eq : (ctHGk .ce (-1) (s : ℂ)).re =
        (π / 2) ^ 2 * Real.exp (-(outerH (s : ℂ)).re) /
          (Real.sin (π * s / 2) ^ 2 * s ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ)) := by
      rw [ctHGk_ce_strip_eq hζ]
      have h1 : Complex.exp (-outerH (s : ℂ)) = ((Real.exp (-(outerH (s : ℂ)).re) : ℝ) : ℂ) := by
        rw [show -outerH (s : ℂ) = ((-(outerH (s : ℂ)).re : ℝ) : ℂ) by apply Complex.ext <;> simp [hoh_im],
          Complex.ofReal_exp]
      have h2 : Complex.sin ((π : ℂ) * (s : ℂ) / 2) = ((Real.sin (π * s / 2) : ℝ) : ℂ) := by
        rw [show (π : ℂ) * (s : ℂ) / 2 = ((π * s / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sin]
      have h3 : (s : ℂ) ^ (1 / 2 : ℂ) = ((s ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hs0.le]
      have h4 : (1 - (s : ℂ)) ^ (1 / 2 : ℂ) = (((1 - s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow (by linarith)]
      rw [h1, h2, h3, h4]
      norm_cast
    have hre_pos : 0 < (ctHGk .ce (-1) (s : ℂ)).re := by
      rw [hre_pos_eq]
      have hsin_p : 0 < Real.sin (π * s / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      have h1s_p : 0 < 1 - s := by linarith
      positivity
    refine ⟨him0, ?_, ?_⟩
    · rw [hre_pos_eq]
      have hbd := hCbd (s : ℂ) (strip_subset_closedStrip hζ)
      rw [outerHbar_of_mem_strip hζ] at hbd
      simp only [Complex.ofReal_im, abs_zero, add_zero, Real.log_one, mul_zero, zero_add] at hbd
      have hexp_lb : Real.exp (-Cbd) ≤ Real.exp (-(outerH (s : ℂ)).re) := Real.exp_le_exp.mpr (by linarith)
      have hsin_le : Real.sin (π * s / 2) ≤ (π / 2) * s := by
        have := Real.sin_le (by positivity : 0 ≤ π * s / 2); linarith
      have h1s_pos : 0 < 1 - s := by linarith
      have h1s_le : (1 - s) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h1s_pos.le (by linarith) (by norm_num)
      have hch_ge1 : (1 : ℝ) ≤ Real.cosh (π / 4) ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
      have hden_ub : Real.sin (π * s / 2) ^ 2 * s ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ) ≤
          (Real.cosh (π / 4) ^ 2 * (π / 2) ^ 2) * s ^ (5 / 2 : ℝ) := by
        have hsin_p : 0 ≤ Real.sin (π * s / 2) := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).le
        have h52 : s ^ (5 / 2 : ℝ) = s ^ 2 * s ^ (1 / 2 : ℝ) := rpow_five_halves hs0
        rw [h52]
        calc Real.sin (π * s / 2) ^ 2 * s ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ)
            ≤ ((π / 2) * s) ^ 2 * s ^ (1 / 2 : ℝ) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsin_p hsin_le 2) (by positivity))
                h1s_le (by positivity) (by positivity)
          _ = 1 * ((π / 2) ^ 2 * (s ^ 2 * s ^ (1 / 2 : ℝ))) := by ring
          _ ≤ Real.cosh (π / 4) ^ 2 * ((π / 2) ^ 2 * (s ^ 2 * s ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hch_ge1 (by positivity)
          _ = Real.cosh (π / 4) ^ 2 * (π / 2) ^ 2 * (s ^ 2 * s ^ (1 / 2 : ℝ)) := by ring
      calc c_H * s ^ (-(5 / 2 : ℝ))
          = (π / 2) ^ 2 * Real.exp (-Cbd) / ((Real.cosh (π / 4) ^ 2 * (π / 2) ^ 2) * s ^ (5 / 2 : ℝ)) := by
              dsimp only [c_H]; rw [Real.rpow_neg hs0.le]
              field_simp [(Real.rpow_pos_of_pos hs0 _).ne', (Real.cosh_pos _).ne', hpi.ne']
              ring
        _ ≤ (π / 2) ^ 2 * Real.exp (-(outerH (s : ℂ)).re) /
              (Real.sin (π * s / 2) ^ 2 * s ^ (1 / 2 : ℝ) * (1 - s) ^ (1 / 2 : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_lb (by positivity))
              (by have := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π * s / 2) (by nlinarith); positivity)
              hden_ub
    · have hn := hnorm_near (s : ℂ) (by simpa using hs0) (by simpa using hs1) (by simp) (by simp)
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le] at hn
      have hre_le_norm : (ctHGk .ce (-1) (s : ℂ)).re ≤ ‖ctHGk .ce (-1) (s : ℂ)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have hcn_le : C_near ≤ C_H := by dsimp only [C_H]; linarith [le_max_left C_near CB, le_max_left (max C_near CB) (max (C_near * C_log) (CB * (C_oh + 2 * π + 2)))]
      exact (hre_le_norm.trans hn).trans (mul_le_mul_of_nonneg_right hcn_le (by positivity))
  · -- General `ζ` with `0 < ζ.re ≤ 1/2, 0 ≤ ζ.im`
    intro ζ hre0 hre1 him0
    have hζ : ζ ∈ strip := ⟨hre0, by linarith⟩
    have h0 : ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
    have h1ζ_lb : 1 / 2 ≤ ‖1 - ζ‖ := by
      have : (1 - ζ).re = 1 - ζ.re := by simp
      calc (1 / 2 : ℝ) ≤ (1 - ζ).re := by linarith
        _ ≤ |(1 - ζ).re| := le_abs_self _
        _ ≤ ‖1 - ζ‖ := Complex.abs_re_le_norm _
    refine ⟨fun him1 => ?_, fun him1 => ?_⟩
    · have hn := hnorm_near ζ hre0 hre1 him0 him1
      have hcn_le : C_near ≤ C_H := by
        dsimp only [C_H]
        linarith [le_max_left C_near CB, le_max_left (max C_near CB) (max (C_near * C_log) (CB * (C_oh + 2 * π + 2)))]
      refine ⟨hn.trans (mul_le_mul_of_nonneg_right hcn_le (by positivity)), ?_⟩
      rw [hderiv_eq ζ hζ, norm_mul]
      have hζ_le2 : ‖ζ‖ ≤ 2 := by
        have := Complex.norm_le_abs_re_add_abs_im ζ
        rw [abs_of_pos hre0, abs_of_nonneg him0] at this; linarith
      have hcos_bd : ‖Complex.cos ((π : ℂ) * ζ / 2)‖ ≤ Real.cosh (π / 2) := by
        have hw : (π : ℂ) * ζ / 2 = ((π * ζ.re / 2 : ℝ) : ℂ) + ((π * ζ.im / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        have hsq : ‖Complex.cos ((π : ℂ) * ζ / 2)‖ ^ 2 ≤ Real.cosh (π / 2) ^ 2 := by
          rw [hw, norm_sq_complex_cos, Real.cosh_sq]
          have hc1 : Real.cos (π * ζ.re / 2) ^ 2 ≤ 1 := by
            have := Real.sin_sq_add_cos_sq (π * ζ.re / 2); nlinarith [sq_nonneg (Real.sin (π * ζ.re / 2))]
          have hsh : Real.sinh (π * ζ.im / 2) ≤ Real.sinh (π / 2) :=
            Real.sinh_le_sinh.mpr (by nlinarith)
          have hsh0 : 0 ≤ Real.sinh (π * ζ.im / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
          nlinarith [pow_le_pow_left₀ hsh0 hsh 2]
        exact le_of_sq_le_sq hsq (Real.cosh_pos _).le
      have hlog_bd : ‖-deriv outerH ζ - (π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) / Complex.sin ((π : ℂ) * ζ / 2) -
          1 / (2 * ζ) + 1 / (2 * (1 - ζ))‖ ≤ C_log / ‖ζ‖ := by
        have h1 : ‖-deriv outerH ζ‖ ≤ C_oh := by rw [norm_neg]; exact hCoh ζ hζ
        have h2 : ‖(π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) / Complex.sin ((π : ℂ) * ζ / 2)‖ ≤
            π * Real.cosh (π / 2) / ‖ζ‖ := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcos_bd hpi.le)
            hζ_pos (hsin_ge_norm ζ hre0.le hre1 him0)
        have h3 : ‖(1 : ℂ) / (2 * ζ)‖ ≤ 1 / (2 * ‖ζ‖) := by
          rw [norm_div, norm_one, norm_mul]; norm_num
        have h4 : ‖(1 : ℂ) / (2 * (1 - ζ))‖ ≤ 1 := by
          rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by linarith)]
          linarith
        have htr := (norm_add_le _ _).trans <| add_le_add
          ((norm_sub_le _ _).trans <| add_le_add ((norm_sub_le _ _).trans <| add_le_add h1 h2) h3) h4
        refine htr.trans ?_
        rw [le_div_iff₀ hζ_pos]
        have h2m : π * Real.cosh (π / 2) / ‖ζ‖ * ‖ζ‖ = π * Real.cosh (π / 2) := by field_simp [hζ_pos.ne']
        have h3m : 1 / (2 * ‖ζ‖) * ‖ζ‖ = 1 / 2 := by field_simp [hζ_pos.ne']
        dsimp only [C_log]
        nlinarith [Real.cosh_pos (π / 2)]
      have hrpow_mul : ‖ζ‖ ^ (-(5 / 2 : ℝ)) * (1 / ‖ζ‖) = ‖ζ‖ ^ (-(7 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hζ_pos]; congr 1; norm_num
      have hcn_log : C_near * C_log ≤ C_H := by
        dsimp only [C_H]
        linarith [le_max_left (C_near * C_log) (CB * (C_oh + 2 * π + 2)),
          le_max_right (max C_near CB) (max (C_near * C_log) (CB * (C_oh + 2 * π + 2)))]
      calc ‖ctHGk .ce (-1) ζ‖ * ‖-deriv outerH ζ - (π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) /
              Complex.sin ((π : ℂ) * ζ / 2) - 1 / (2 * ζ) + 1 / (2 * (1 - ζ))‖
          ≤ (C_near * ‖ζ‖ ^ (-(5 / 2 : ℝ))) * (C_log / ‖ζ‖) :=
            mul_le_mul hn hlog_bd (norm_nonneg _) (by positivity)
        _ = (C_near * C_log) * (‖ζ‖ ^ (-(5 / 2 : ℝ)) * (1 / ‖ζ‖)) := by ring
        _ = (C_near * C_log) * ‖ζ‖ ^ (-(7 / 2 : ℝ)) := by rw [hrpow_mul]
        _ ≤ C_H * ‖ζ‖ ^ (-(7 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hcn_log (by positivity)
    · have hbig' := (hbig (-1) ζ (strip_subset_closedStrip hζ) (by rwa [abs_of_nonneg him0])).2
      rw [abs_of_nonneg him0] at hbig'
      have hCB_le : CB ≤ C_H := by
        dsimp only [C_H]
        linarith [le_max_right C_near CB, le_max_left (max C_near CB) (max (C_near * C_log) (CB * (C_oh + 2 * π + 2)))]
      refine ⟨hbig'.trans (by gcongr), ?_⟩
      rw [hderiv_eq ζ hζ, norm_mul]
      have hcos_div_sin : ‖Complex.cos ((π : ℂ) * ζ / 2)‖ ≤ 2 * ‖Complex.sin ((π : ℂ) * ζ / 2)‖ := by
        have hw : (π : ℂ) * ζ / 2 = ((π * ζ.re / 2 : ℝ) : ℂ) + ((π * ζ.im / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        have hsh_ge1 : 1 ≤ Real.sinh (π * ζ.im / 2) := by
          have := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ π * ζ.im / 2)
          nlinarith
        have hsq : ‖Complex.cos ((π : ℂ) * ζ / 2)‖ ^ 2 ≤ (2 * ‖Complex.sin ((π : ℂ) * ζ / 2)‖) ^ 2 := by
          rw [mul_pow, hw, norm_sq_complex_cos, norm_sq_complex_sin]
          have hc1 : Real.cos (π * ζ.re / 2) ^ 2 ≤ 1 := by
            have := Real.sin_sq_add_cos_sq (π * ζ.re / 2); nlinarith [sq_nonneg (Real.sin (π * ζ.re / 2))]
          nlinarith [sq_nonneg (Real.sin (π * ζ.re / 2)), sq_nonneg (Real.sinh (π * ζ.im / 2))]
        exact le_of_sq_le_sq hsq (by positivity)
      have hζ_ge1 : 1 ≤ ‖ζ‖ := by
        calc (1 : ℝ) ≤ ζ.im := him1
          _ = |ζ.im| := (abs_of_nonneg him0).symm
          _ ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
      have hlog_bd : ‖-deriv outerH ζ - (π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) / Complex.sin ((π : ℂ) * ζ / 2) -
          1 / (2 * ζ) + 1 / (2 * (1 - ζ))‖ ≤ C_oh + 2 * π + 2 := by
        have h1 : ‖-deriv outerH ζ‖ ≤ C_oh := by rw [norm_neg]; exact hCoh ζ hζ
        have h2 : ‖(π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) / Complex.sin ((π : ℂ) * ζ / 2)‖ ≤ 2 * π := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
          have hsin_p : 0 < ‖Complex.sin ((π : ℂ) * ζ / 2)‖ :=
            norm_pos_iff.mpr (ce_sin_half_ne_zero_strip (strip_subset_closedStrip hζ) h0)
          rw [div_le_iff₀ hsin_p]
          nlinarith [hcos_div_sin]
        have h3 : ‖(1 : ℂ) / (2 * ζ)‖ ≤ 1 := by
          rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by linarith)]
          linarith
        have h4 : ‖(1 : ℂ) / (2 * (1 - ζ))‖ ≤ 1 := by
          rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by linarith)]
          linarith
        have htr := (norm_add_le _ _).trans <| add_le_add
          ((norm_sub_le _ _).trans <| add_le_add ((norm_sub_le _ _).trans <| add_le_add h1 h2) h3) h4
        linarith
      have hCB_log : CB * (C_oh + 2 * π + 2) ≤ C_H := by
        dsimp only [C_H]
        linarith [le_max_right (C_near * C_log) (CB * (C_oh + 2 * π + 2)),
          le_max_right (max C_near CB) (max (C_near * C_log) (CB * (C_oh + 2 * π + 2)))]
      calc ‖ctHGk .ce (-1) ζ‖ * ‖-deriv outerH ζ - (π : ℂ) * Complex.cos ((π : ℂ) * ζ / 2) /
              Complex.sin ((π : ℂ) * ζ / 2) - 1 / (2 * ζ) + 1 / (2 * (1 - ζ))‖
          ≤ (CB * (1 + ζ.im) * Real.exp (-(π * ζ.im))) * (C_oh + 2 * π + 2) :=
            mul_le_mul hbig' hlog_bd (norm_nonneg _) (by positivity)
        _ = (CB * (C_oh + 2 * π + 2)) * (1 + ζ.im) * Real.exp (-(π * ζ.im)) := by ring
        _ ≤ C_H * (1 + ζ.im) * Real.exp (-(π * ζ.im)) := by gcongr

/-- Uniform norm bound `‖ctHGk .ce (-1) ζ‖ ≤ C * ‖ζ‖^{-5/2}` on the closed left half-box
`0 ≤ Re ζ ≤ 1/2, |Im ζ| ≤ 1, ζ ≠ 0` (including the left edge `Re ζ = 0`, used in Step 2). -/
lemma ctHGk_ce_norm_near_closed :
    ∃ C_nc : ℝ, 0 < C_nc ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 / 2 → |ζ.im| ≤ 1 → ζ ≠ 0 →
      ‖ctHGk .ce (-1) ζ‖ ≤ C_nc * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨Cge, hCge⟩ := re_outerHbar_ge
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  refine ⟨(π ^ 2 / 4) * (4 * Real.exp Cge) * Real.sqrt 2, by positivity,
    fun ζ hre0 hre1 him1 h0 => ?_⟩
  have hζ_cl : ζ ∈ closedStrip := ⟨hre0, by linarith⟩
  have h1 : 1 - ζ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
  have h1ζ_lb : 1 / 2 ≤ ‖1 - ζ‖ := by
    have : (1 - ζ).re = 1 - ζ.re := by simp
    calc (1 / 2 : ℝ) ≤ (1 - ζ).re := by linarith
      _ ≤ |(1 - ζ).re| := le_abs_self _
      _ ≤ ‖1 - ζ‖ := Complex.abs_re_le_norm _
  rw [ctHGk_ce_norm_eq (-1) h0 h1, norm_mul, Complex.norm_exp, Complex.neg_re]
  have hzk : ‖ctZK .ce (-1) ζ‖ = ‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 * (π ^ 2 / (4 * ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2)) := by
    simp only [ctZK, norm_mul, norm_pow, norm_uctHCE]
  rw [hzk]
  have hsin_lb : ‖ζ‖ ≤ ‖Complex.sin ((π : ℂ) * ζ / 2)‖ := by
    have hsq := norm_sin_half_sq ζ
    have hs1 : ζ.re ≤ Real.sin (π * (ζ.re / 2)) := by
      have h := Real.mul_le_sin (by positivity : 0 ≤ π * (ζ.re / 2)) (by nlinarith : π * (ζ.re / 2) ≤ π / 2)
      have heq : 2 / π * (π * (ζ.re / 2)) = ζ.re := by field_simp [hpi.ne']
      linarith
    have hs2 : |ζ.im| ≤ |Real.sinh (π * (ζ.im / 2))| := by
      rcases le_total 0 ζ.im with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
        calc ζ.im ≤ π * (ζ.im / 2) := by nlinarith
          _ ≤ Real.sinh (π * (ζ.im / 2)) := Real.self_le_sinh_iff.mpr (by positivity)
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith)),
          ← Real.sinh_neg, show -(π * (ζ.im / 2)) = π * (-ζ.im / 2) by ring]
        calc -ζ.im ≤ π * (-ζ.im / 2) := by nlinarith
          _ ≤ Real.sinh (π * (-ζ.im / 2)) := Real.self_le_sinh_iff.mpr (by nlinarith)
    have htn : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle : ‖ζ‖ ^ 2 ≤ ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 := by
      rw [htn, hsq, ← sq_abs ζ.im, ← sq_abs (Real.sinh (π * (ζ.im / 2)))]
      exact add_le_add (pow_le_pow_left₀ hre0 hs1 2) (pow_le_pow_left₀ (abs_nonneg _) hs2 2)
    exact le_of_sq_le_sq hle (norm_nonneg _)
  have hexp_bd : Real.exp (-(outerHbar ζ).re) ≤ 4 * Real.exp Cge := by
    have hge := hCge ζ hζ_cl
    have hlog : 2 * Real.log (1 + |ζ.im|) ≤ Real.log 4 := by
      rw [show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
      gcongr; linarith
    calc Real.exp (-(outerHbar ζ).re)
        ≤ Real.exp (2 * Real.log (1 + |ζ.im|) + Cge) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (2 * Real.log (1 + |ζ.im|)) * Real.exp Cge := Real.exp_add _ _
      _ ≤ Real.exp (Real.log 4) * Real.exp Cge := by gcongr
      _ = 4 * Real.exp Cge := by rw [Real.exp_log (by norm_num)]
  have h1ζ_rpow : (1 / Real.sqrt 2 : ℝ) ≤ ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by rwa [← one_div])
  have h52z : ‖ζ‖ ^ (5 / 2 : ℝ) = ‖ζ‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) := rpow_five_halves hζ_pos
  have h521z : ‖1 - ζ‖ ^ (5 / 2 : ℝ) = ‖1 - ζ‖ ^ 2 * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := rpow_five_halves (by linarith)
  have hsin_pos : 0 < ‖Complex.sin ((π : ℂ) * ζ / 2)‖ := lt_of_lt_of_le hζ_pos hsin_lb
  have hcancel : ‖ζ‖ ^ 2 * ‖1 - ζ‖ ^ 2 * (π ^ 2 / (4 * ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2)) *
      Real.exp (-(outerHbar ζ).re) / (‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ)) =
      (π ^ 2 / 4) * Real.exp (-(outerHbar ζ).re) /
        (‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) * ‖1 - ζ‖ ^ (1 / 2 : ℝ)) := by
    rw [h52z, h521z]
    have h1n : ‖ζ‖ ≠ 0 := hζ_pos.ne'
    have h2n : ‖1 - ζ‖ ≠ 0 := by linarith
    have h3n : ‖ζ‖ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hζ_pos _).ne'
    have h4n : ‖1 - ζ‖ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have h5n : ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ≠ 0 := hsin_pos.ne'
    field_simp [h1n, h2n, h3n, h4n, h5n]
  rw [hcancel]
  have hden_lb : ‖ζ‖ ^ (5 / 2 : ℝ) * (1 / Real.sqrt 2) ≤
      ‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) * ‖1 - ζ‖ ^ (1 / 2 : ℝ) := by
    rw [h52z]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hζ_pos.le hsin_lb 2) (by positivity))
      h1ζ_rpow (by positivity) (by positivity)
  calc (π ^ 2 / 4) * Real.exp (-(outerHbar ζ).re) /
        (‖Complex.sin ((π : ℂ) * ζ / 2)‖ ^ 2 * ‖ζ‖ ^ (1 / 2 : ℝ) * ‖1 - ζ‖ ^ (1 / 2 : ℝ))
      ≤ (π ^ 2 / 4) * (4 * Real.exp Cge) / (‖ζ‖ ^ (5 / 2 : ℝ) * (1 / Real.sqrt 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_bd (by positivity)) (by positivity) hden_lb
    _ = (π ^ 2 / 4) * (4 * Real.exp Cge) * Real.sqrt 2 * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := by
        rw [Real.rpow_neg hζ_pos.le]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.rpow_pos_of_pos hζ_pos _).ne']

/-! ### 4. Uniform `binetDiff` bound on `Re ζ ≤ 1/2` -/

/-- Uniform bound `‖binetDiff c ζ‖ ≤ 1 / (4 * c)` for all `ζ` with `ζ.re ≤ 1/2` and `c > 0`. -/
lemma norm_binetDiff_le_uniform {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ.re ≤ 1 / 2) :
    ‖binetDiff c ζ‖ ≤ 1 / (4 * c) := by
  unfold binetDiff
  have hw1 : 0 < ((c : ℂ) * (1 - ζ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
    nlinarith
  have hw2 : 0 < (c : ℂ).re := by simpa using hc
  have h1 := binetRem_iteratedDeriv_norm_le 0 hw1
  have h2 := binetRem_iteratedDeriv_norm_le 0 hw2
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h1 h2
  have hre1 : ((c : ℂ) * (1 - ζ)).re = c * (1 - ζ.re) := by simp [Complex.mul_re]
  rw [hre1] at h1
  simp only [Complex.ofReal_re] at h2
  have hb1 : ‖binetRem ((c : ℂ) * (1 - ζ))‖ ≤ 1 / (6 * c) :=
    h1.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have htri := norm_sub_le (binetRem ((c : ℂ) * (1 - ζ))) (binetRem (c : ℂ))
  have hsum : 1 / (6 * c) + 1 / (12 * c) = 1 / (4 * c) := by field_simp [hc.ne']; ring
  linarith

end FormalResearch.SignUncertainty
