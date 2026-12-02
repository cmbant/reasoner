/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeHhatPos
public import FormalResearch.SignUncertainty.FctHhatAiry
public import FormalResearch.SignUncertainty.FctHhatMidRem

/-!
# Cohn--Elkies `ĥ_c` positivity on the Airy window and middle band (`fct:ce-band`, `-π² U c^{-2/3} ≤ L ≤ ¾ δ_L`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.8 (`fct:ce-band`),
paragraph "Band and Airy-window positivity of `ĥ_c`", items "Airy window" and "Middle band".

Combines the six-summand splitting `ceWhat_admiss_and_split` (`FctCeHhatPos`) with:
* `fctHhatWin_ce` (`FctHhatAiry`): lower bound `Re h_norm^{ĥ,warp}(L) ≥ -C_U c^{-4/3}` on `-U ≤ S_eff ≤ S_w`;
* `fctHhatMid_ce` (`FctHhatMidRem`): lower bound `Re h_norm^{ĥ,warp}(L) ≥ c_* c^{-1} √L - C c^{-13/8}` on
  `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`;
* `uct_pos_floor_main` (`UctPosFloor`): positive floor lower bound `c_fl (1 + S_eff⁺)^{-3/2}` and reflected
  floor upper bounds (`O(c^{-1/2})` on `S_eff ≤ 100`, `O(c^{-1} L^{-1/4})` on `S_eff ≥ 1`);
* `ceHhatBump_pretrans_bound` (`FctBhatInv`), `fct_bump5_refl` (`FctBump5`), `ceG1Hat_refl_bound` (`FctCEG1Refl`).

Main theorems (all unconditional):
* `ceWhat_pretrans_errors_bound`: unified `O((1 + K_d + K_0 + K_1 + K_3) c^{-11/6})` bound on all four
  error summands (`-d W̃_ĥ^{g_1}`, reflected floor, `B_ĥ`, reflected `B_{-h}`) and main-floor lower bound
  for all `-π² U c^{-2/3} ≤ L ≤ ¾ δ_L`.
* `fct_ce_hhat_win_pos`: `ĥ_c > 0` on the Airy window `-π² U ≤ c^{2/3} L ≤ π² S_w` (for `K₂ ≥ K₂_min`
  depending only on `K₄, h, U, S_w`, matching the paper's `K₂ = 2 C_U / c'_fl + 1`).
* `fct_ce_hhat_mid_pos`: `ĥ_c > 0` on the middle band `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L` (for any `K₂ ≥ 0`).
* `fct_ce_hhat_lower_bands_pos`: combined positivity on `-π² U c^{-2/3} ≤ L ≤ ¾ δ_L`.
* `fct_ce_hhat_postedge_pos`: combined positivity on all `-(π² U c^{-2/3}) ≤ L` (i.e. all
  `Δ ≥ (c / π²) exp(-π² U c^{-2/3})`), merging `fct_ce_hhat_lower_bands_pos` and
  `fct_ce_hhat_upper_bands_pos`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Elementary helpers -/

/-- `c² exp(-κ c^{1/4}) ≤ 8! κ⁻⁸` for `κ > 0`, `c > 0`. -/
private lemma exp_quarter_absorb_c2 {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    c ^ 2 * Real.exp (-(κ * Real.sqrt (Real.sqrt c))) ≤ (Nat.factorial 8 : ℝ) * (κ ^ 8)⁻¹ := by
  set t : ℝ := Real.sqrt (Real.sqrt c) with ht_def
  have ht0 : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hc)
  have ht2 : t ^ 2 = Real.sqrt c := Real.sq_sqrt (Real.sqrt_nonneg c)
  have ht4 : t ^ 4 = c := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt c) ^ 2 := by rw [ht2]
      _ = c := Real.sq_sqrt hc.le
  have ht8 : t ^ 8 = c ^ 2 := by
    calc t ^ 8 = (t ^ 4) ^ 2 := by ring
      _ = c ^ 2 := by rw [ht4]
  have h1 := Real.pow_div_factorial_le_exp (κ * t) (by positivity) 8
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(κ * t))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have hfac_pos : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by positivity
  have hκ8_pos : 0 < κ ^ 8 := by positivity
  rw [mul_pow, ht8, div_mul_eq_mul_div, div_le_one hfac_pos] at h2
  rw [le_mul_inv_iff₀ hκ8_pos]
  linarith only [h2]

/-- `c² exp(-κ √c) ≤ 4! κ⁻⁴` for `κ > 0`, `c > 0`. -/
private lemma exp_half_absorb_c2 {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    c ^ 2 * Real.exp (-(κ * Real.sqrt c)) ≤ (Nat.factorial 4 : ℝ) * (κ ^ 4)⁻¹ := by
  set s : ℝ := Real.sqrt c with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr hc
  have hs4 : s ^ 4 = c ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = c ^ 2 := by rw [Real.sq_sqrt hc.le]
  have h1 := Real.pow_div_factorial_le_exp (κ * s) (by positivity) 4
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(κ * s))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have hfac_pos : (0 : ℝ) < (Nat.factorial 4 : ℝ) := by positivity
  have hκ4_pos : 0 < κ ^ 4 := by positivity
  rw [mul_pow, hs4, div_mul_eq_mul_div, div_le_one hfac_pos] at h2
  rw [le_mul_inv_iff₀ hκ4_pos]
  linarith only [h2]

/-- Identity `hbS c ξ = c^{2/3} log(π² ξ) / π²` for `c > 0`. -/
private lemma hbS_eq_c23_log {c ξ : ℝ} (hc : 0 < c) :
    hbS c ξ = c ^ (2 / 3 : ℝ) * Real.log (π ^ 2 * ξ) / π ^ 2 := by
  have he := hb_L_eq (ξ := ξ) hc
  have hπ2 : 0 < π ^ 2 := by positivity
  have hε2 : liftEps c ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
    unfold liftEps
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1; norm_num
  rw [he, hε2]
  have hinv : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc]; simp
  have hmul : c ^ (2 / 3 : ℝ) * (π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ) = π ^ 2 * hbS c ξ := by
    calc c ^ (2 / 3 : ℝ) * (π ^ 2 * c ^ (-(2 / 3 : ℝ)) * hbS c ξ)
        = π ^ 2 * hbS c ξ * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = π ^ 2 * hbS c ξ := by rw [hinv, mul_one]
  rw [hmul, mul_div_cancel_left₀ _ hπ2.ne']

/-- Sign conversion: strict positivity of `normDensity (ceWhat ...)` implies `0 < admissF c (ceWhat ...) Δ`
and `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0` (i.e., `ĥ_c(Δ) ≥ 0`). -/
private lemma admissF_pos_and_refl_neg_low {K4 : ℝ} {h : FctWarpSolveStmtK .ce K4}
    {B_negh B_hat : ℝ → ℝ} {c Kfl K0 K2 d Δ : ℝ} (hc : 2 ≤ c) (hΔ : 0 < Δ)
    (hadm : StripAdmissFullData (1 / 2 : ℝ) (ceWhat h B_negh B_hat c Kfl K0 K2 d))
    (hpos : 0 < normDensity (ceWhat h B_negh B_hat c Kfl K0 K2 d) c (Δ / c)) :
    0 < admissF c (ceWhat h B_negh B_hat c Kfl K0 K2 d) Δ ∧
      admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  have hc0 : 0 < c := by linarith only [hc]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hr : 0 < hankelRho0 c Δ := by
    unfold hankelRho0
    have := Real.Gamma_pos_of_pos hc0
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) c
    have := Real.rpow_pos_of_pos hΔ (c - 1)
    positivity
  have hpref : 0 < c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ := by
    have := Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)
    positivity
  have heq1 := normDensity_eq_admissF hc hξ hadm.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne'] at heq1
  have hpos1 : 0 < admissF c (ceWhat h B_negh B_hat c Kfl K0 K2 d) Δ := by
    have hmul : 0 < (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
        admissF c (ceWhat h B_negh B_hat c Kfl K0 K2 d) Δ := by linarith only [hpos, heq1]
    exact pos_of_mul_pos_right hmul hpref.le
  have hcongr : (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) =
      fun ζ => ((-1 : ℝ) : ℂ) * ceWhat h B_negh B_hat c Kfl K0 K2 d ζ := by
    funext ζ; unfold ceWhat; push_cast; ring
  have hadm_refl : StripAdmissFullData (1 / 2 : ℝ)
      (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) := by
    rw [hcongr]; exact hadm.smul_real (-1)
  have heq2 := normDensity_eq_admissF hc hξ hadm_refl.toStripAdmissData
  rw [mul_div_cancel₀ Δ hc0.ne'] at heq2
  have hnd_neg : normDensity (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) c (Δ / c) < 0 := by
    rw [hcongr, normDensity_smul_real]; linarith only [hpos]
  have hneg2 : admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) Δ < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ (c ^ (1 / 3 : ℝ) * (Δ / c) * hankelRho0 c Δ) *
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) B_negh B_hat c Kfl K0 K2 d (1 - ζ)) Δ :=
      mul_nonneg hpref.le hge
    linarith only [this, heq2, hnd_neg]
  exact ⟨hpos1, hneg2.le⟩

/-! ### 2. Unified pre-transition error bound (`-π² U c^{-2/3} ≤ L ≤ ¾ δ_L`) -/

/-- **Unified pre-transition floor lower bound and error upper bound**: for any `U ≥ 1`, there exist
`Kst ≥ 1` (absolute), `cfl > 0` (depending only on `U`), and `C_err ≥ 0` (depending on `χ, K₄, h, U`)
such that for all `K_fl ≥ Kst` there is `c₀ ≥ 64` so that for all `c ≥ c₀`, `K₀, K₁, K₃, K_d ≥ 0`,
`0 < ξ`, `d ∈ [0, K_d c^{-13/12}]`, and `-π² U c^{-2/3} ≤ L := log(π² ξ) ≤ ¾ δ_L`:
1. `cfl * (1 + max (hbS c ξ) 0)^{-3/2} ≤ normDensity (ctWflMain Kfl c) c ξ`;
2. the sum of absolute values of all four error summands (`-d (ceG1HatDens c L).re`,
   reflected floor, `B_ĥ`, reflected `B_{-h}`) is at most `C_err * (1 + K_d + K_0 + K_1 + K_3) * c^{-11/6}`. -/
lemma ceWhat_pretrans_errors_bound {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {U : ℝ} (hU : 1 ≤ U) :
    ∃ Kst cfl C_err : ℝ, 1 ≤ Kst ∧ 0 < cfl ∧ 0 ≤ C_err ∧
      ∀ {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {K0 K1 K3 Kd c ξ d : ℝ},
        0 ≤ K0 → 0 ≤ K1 → 0 ≤ K3 → 0 ≤ Kd → c₀ ≤ c → 0 < ξ →
        0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        -(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))) ≤ Real.log (π ^ 2 * ξ) →
        Real.log (π ^ 2 * ξ) ≤ 3 / 4 * physDelta c →
        let L := Real.log (π ^ 2 * ξ)
        cfl * (1 + max (hbS c ξ) 0) ^ (-(3 / 2 : ℝ)) ≤ normDensity (ctWflMain Kfl c) c ξ ∧
        |d * (ceG1HatDens c L).re| +
          |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ| +
          |normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c ξ| +
          |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c ξ| ≤
          C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by
  obtain ⟨Cg, cg, hCg0, hcg64, hg1⟩ := ceG1Hat_refl_bound
  obtain ⟨Kst, hKst1, C_dual, hCdual, hfloor⟩ := uct_pos_floor_main
  obtain ⟨cfl, CU, hcfl, hCU, hfloor_U⟩ := hfloor U hU
  obtain ⟨C0b, C1b, C3b, κb, cb, hC0b, hC1b, hC3b, hκb, hcb2, hBhat⟩ :=
    ceHhatBump_pretrans_bound hχ hK4 h
  have hwz := fctWarpZeroK_of_solve .ce h
  have hnf := fctNinvK_half_two .ce (fctDescent_uncondK .ce hK4 h)
  obtain ⟨cd, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B,
    _, ha₀, _, _, _, _, _, hMB0, hMBK, _, hdec⟩ :=
    physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  obtain ⟨Cr, κr, hCr0, hκr0, hrefl_b⟩ := fct_bump5_refl (α := 7 / 2) (β := 3 / 2) le_rfl K_B ha₀
  set C_fl : ℝ := max CU C_dual with hCfl_def
  set C_bh : ℝ := (C0b + C1b + C3b) * ((Nat.factorial 8 : ℝ) * (κb ^ 8)⁻¹) with hCbh_def
  set C_bp : ℝ := Cr * (M_B0 + M_BK) * ((Nat.factorial 4 : ℝ) * (κr ^ 4)⁻¹) with hCbp_def
  set C_err : ℝ := Cg + C_fl + C_bh + C_bp with hCerr_def
  have hCfl0 : 0 ≤ C_fl := le_trans hCU.le (le_max_left _ _)
  have hCbh0 : 0 ≤ C_bh := by rw [hCbh_def]; positivity
  have hCbp0 : 0 ≤ C_bp := by rw [hCbp_def]; positivity
  have hCerr0 : 0 ≤ C_err := by rw [hCerr_def]; positivity
  refine ⟨Kst, cfl, C_err, hKst1, hcfl, hCerr0, fun {Kfl} hKfl => ?_⟩
  have hKfl1 : 1 ≤ Kfl := hKst1.trans hKfl
  have hKfl_pos : 0 < Kfl := by linarith only [hKfl1]
  obtain ⟨c_fl, hfl_bd⟩ := hfloor_U Kfl hKfl
  set c_a0 : ℝ := (1 / a₀ + 1) ^ 2
  refine ⟨max (max (max cg cb) (max cd c_fl)) (max c_a0 64),
    le_max_of_le_right (le_max_right _ _),
    fun {K0 K1 K3 Kd c ξ d} hK0 hK1 hK3 hKd hc hξ hd0 hd_hi hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcg', hcb'⟩, ⟨hcd', hcfl'⟩⟩, ⟨hca0', hc64⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hc8 : 8 ≤ c := by linarith only [hc64]
  set L : ℝ := Real.log (π ^ 2 * ξ) with hLdef
  -- Verify `-U ≤ hbS c ξ`
  have hS_eq : hbS c ξ = c ^ (2 / 3 : ℝ) * L / π ^ 2 := hbS_eq_c23_log hc0
  have hSU : -U ≤ hbS c ξ := by
    rw [hS_eq, le_div_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hL_lo (Real.rpow_pos_of_pos hc0 (2 / 3 : ℝ)).le
    have hinv : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
    have e : c ^ (2 / 3 : ℝ) * -(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))) =
        -(π ^ 2 * U) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
    rw [e, hinv, mul_one] at hmul
    linarith only [hmul]
  -- Floor bounds from `uct_pos_floor_main`
  obtain ⟨hmain_fl, hdual_near, hdual_far⟩ := hfl_bd c ξ hcfl' hξ hSU
  rw [← normDensity_ctWflMain hKfl_pos hc8 hξ] at hmain_fl
  refine ⟨hmain_fl, ?_⟩
  -- Piece 1: reflected g₁ bound `O(Kd * c^{-9/4}) ≤ Cg * Kd * c^{-11/6}`
  have hpiece1 : |d * (ceG1HatDens c L).re| ≤ Cg * Kd * c ^ (-(11 / 6 : ℝ)) := by
    obtain ⟨hg_glob, _⟩ := hg1 hcg'
    rw [abs_mul, abs_of_nonneg hd0]
    have hre_le : |(ceG1HatDens c L).re| ≤ ‖ceG1HatDens c L‖ := Complex.abs_re_le_norm _
    have hpow_le : c ^ (-(9 / 4 : ℝ)) ≤ c ^ (-(11 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc d * |(ceG1HatDens c L).re|
        ≤ (Kd * c ^ (-(13 / 12 : ℝ))) * (Cg * c ^ (-(7 / 6 : ℝ))) :=
          mul_le_mul hd_hi (hre_le.trans (hg_glob L)) (abs_nonneg _) (by positivity)
      _ = Cg * Kd * (c ^ (-(13 / 12 : ℝ)) * c ^ (-(7 / 6 : ℝ))) := by ring
      _ = Cg * Kd * c ^ (-(9 / 4 : ℝ)) := by rw [← Real.rpow_add hc0]; congr 2; norm_num
      _ ≤ Cg * Kd * c ^ (-(11 / 6 : ℝ)) := by gcongr
  -- Piece 2: reflected floor bound `≤ C_fl * K0 * c^{-11/6}`
  have hpiece2 : |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c ξ| ≤
      C_fl * K0 * c ^ (-(11 / 6 : ℝ)) := by
    rw [normDensity_ctWflRefl hKfl_pos hc8 hξ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K0 * c ^ (-(4 / 3 : ℝ)))]
    have hre_le : |((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re| ≤
        ‖(ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ‖ := Complex.abs_re_le_norm _
    have hKfl4 : Kfl ^ (-(4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKfl1 (by norm_num)
    rcases le_or_gt (hbS c ξ) 100 with hS100 | hS100
    · have hd := hdual_near hS100
      calc K0 * c ^ (-(4 / 3 : ℝ)) * |((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re|
          ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (CU * Kfl ^ (-(4 : ℝ)) * c ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hre_le.trans hd) (by positivity)
        _ ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (CU * 1 * c ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = CU * K0 * (c ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ))) := by ring
        _ = CU * K0 * c ^ (-(11 / 6 : ℝ)) := by rw [← Real.rpow_add hc0]; congr 2; norm_num
        _ ≤ C_fl * K0 * c ^ (-(11 / 6 : ℝ)) := by gcongr; exact le_max_left _ _
    · have hS1 : 1 ≤ hbS c ξ := by linarith only [hS100]
      have hd := (hdual_far hS1).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      rw [← hLdef] at hd
      -- `L = π² c^{-2/3} hbS c ξ ≥ c^{-2/3}` since `π² ≥ 1` and `hbS c ξ ≥ 1`
      have hL_ge_c : c ^ (-(2 / 3 : ℝ)) ≤ L := by
        have h1 : π ^ 2 ≤ c ^ (2 / 3 : ℝ) * L := by
          have := (one_le_div (by positivity : (0 : ℝ) < π ^ 2)).mp (hS_eq ▸ hS1)
          exact this
        have hpi1 : (1 : ℝ) ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
        have h2 : 1 ≤ c ^ (2 / 3 : ℝ) * L := hpi1.trans h1
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))).le
        rw [mul_one, ← mul_assoc, ← Real.rpow_add hc0, show -(2 / 3 : ℝ) + 2 / 3 = 0 by norm_num,
          Real.rpow_zero, one_mul] at h3
        exact h3
      have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hL_ge_c
      have hL14 : L ^ (-(1 / 4 : ℝ)) ≤ c ^ (1 / 6 : ℝ) := by
        calc L ^ (-(1 / 4 : ℝ)) ≤ (c ^ (-(2 / 3 : ℝ))) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hc0 _) hL_ge_c (by norm_num)
          _ = c ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul hc0.le]; congr 1; norm_num
      have hcp : c ^ (-(4 / 3 : ℝ)) * c⁻¹ * c ^ (1 / 6 : ℝ) ≤ c ^ (-(11 / 6 : ℝ)) := by
        rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0, ← Real.rpow_add hc0]
        exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      calc K0 * c ^ (-(4 / 3 : ℝ)) * |((ξ : ℂ) * iDual uctSpos (ceBeta1 * Kfl * liftEps c / 2) 4 c ξ).re|
          ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (C_dual * Kfl ^ (-(4 : ℝ)) * c⁻¹ * L ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hre_le.trans hd) (by positivity)
        _ ≤ K0 * c ^ (-(4 / 3 : ℝ)) * (C_dual * 1 * c⁻¹ * c ^ (1 / 6 : ℝ)) := by
            have hL14_nn : 0 ≤ L ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hLpos.le _
            gcongr
        _ = C_dual * K0 * (c ^ (-(4 / 3 : ℝ)) * c⁻¹ * c ^ (1 / 6 : ℝ)) := by ring
        _ ≤ C_dual * K0 * c ^ (-(11 / 6 : ℝ)) := by gcongr
        _ ≤ C_fl * K0 * c ^ (-(11 / 6 : ℝ)) := by gcongr; exact le_max_right _ _
  -- Piece 3: `B_ĥ` pre-transition bound `≤ C_bh * (1 + K1 + K3) * c^{-11/6}`
  have hpiece3 : |normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c ξ| ≤
      C_bh * (1 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by
    rw [normDensity_bumpDW]
    have hre_le : |(bumpHmain c (ceHhatBump χ h K1 K3 c) ξ).re| ≤
        ‖bumpHmain c (ceHhatBump χ h K1 K3 c) ξ‖ := Complex.abs_re_le_norm _
    have hbh := hBhat K1 K3 c ξ hcb' hξ hL_hi
    rw [abs_of_nonneg hK1, abs_of_nonneg hK3] at hbh
    have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hcoef : C0b + C1b * K1 * c⁻¹ + C3b * K3 * c⁻¹ ≤ (C0b + C1b + C3b) * (1 + K1 + K3) := by
      have h1 : C1b * K1 * c⁻¹ ≤ C1b * K1 := mul_le_of_le_one_right (mul_nonneg hC1b hK1) hci
      have h2 : C3b * K3 * c⁻¹ ≤ C3b * K3 := mul_le_of_le_one_right (mul_nonneg hC3b hK3) hci
      linarith only [h1, h2, hC1b, hC3b, mul_nonneg hC0b hK1, mul_nonneg hC0b hK3, mul_nonneg hC1b hK3, mul_nonneg hC3b hK1]
    have hexp : Real.exp (-(κb * Real.sqrt (Real.sqrt c))) ≤
        (Nat.factorial 8 : ℝ) * (κb ^ 8)⁻¹ * (c ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity : 0 < c ^ 2), mul_comm]
      exact exp_quarter_absorb_c2 hκb hc0
    have hc2_le : (c ^ 2)⁻¹ ≤ c ^ (-(11 / 6 : ℝ)) := by
      rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by
        rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc |(bumpHmain c (ceHhatBump χ h K1 K3 c) ξ).re|
        ≤ (C0b + C1b * K1 * c⁻¹ + C3b * K3 * c⁻¹) * Real.exp (-(κb * Real.sqrt (Real.sqrt c))) :=
          hre_le.trans hbh
      _ ≤ ((C0b + C1b + C3b) * (1 + K1 + K3)) * ((Nat.factorial 8 : ℝ) * (κb ^ 8)⁻¹ * (c ^ 2)⁻¹) :=
          mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
      _ = C_bh * (1 + K1 + K3) * (c ^ 2)⁻¹ := by rw [hCbh_def]; ring
      _ ≤ C_bh * (1 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by gcongr
  -- Piece 4: reflected physical bump bound `≤ C_bp * (1 + K1) * c^{-11/6}`
  have hpiece4 : |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c ξ| ≤
      C_bp * (1 + K1) * c ^ (-(11 / 6 : ℝ)) := by
    rw [normDensity_bumpDW_refl]
    have hre_le : |(bumpHrefl c (cePhysBump χ h c K1) ξ).re| ≤
        ‖bumpHrefl c (cePhysBump χ h c K1) ξ‖ := Complex.abs_re_le_norm _
    have hdec_c := hdec K1 (-1) c hK1 rfl hcd'
    obtain ⟨_, _, hsqrt_δ, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
    have hprof_p := hdec_c.2.2.2.2.2.2.2.2
    have ha0_sq : 1 ≤ a₀ * Real.sqrt c := by
      have h1 : 1 / a₀ + 1 ≤ Real.sqrt c := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / a₀ + 1)]
        exact Real.sqrt_le_sqrt hca0'
      have h2 : 1 ≤ a₀ * (1 / a₀ + 1) := by field_simp; linarith only [ha₀]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 ha₀.le)
    have hMp : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
    obtain ⟨hr1, _⟩ := hrefl_b (cePhysBump χ h c K1) (physDelta c) (M_B0 + M_BK * K1 * c⁻¹) c ξ
      hδ0 hδ1 hδ32 hMp hc2 ha0_sq hsqrt_δ hξ hprof_p
    have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hM_le : M_B0 + M_BK * K1 * c⁻¹ ≤ (M_B0 + M_BK) * (1 + K1) := by
      have h1 : M_BK * K1 * c⁻¹ ≤ M_BK * K1 := mul_le_of_le_one_right (mul_nonneg hMBK hK1) hci
      linarith only [h1, hMBK, mul_nonneg hMB0 hK1]
    have hexp : Real.exp (-(κr * Real.sqrt c)) ≤ (Nat.factorial 4 : ℝ) * (κr ^ 4)⁻¹ * (c ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity : 0 < c ^ 2), mul_comm]
      exact exp_half_absorb_c2 hκr0 hc0
    have hc2_le : (c ^ 2)⁻¹ ≤ c ^ (-(11 / 6 : ℝ)) := by
      rw [show (c ^ 2)⁻¹ = c ^ (-2 : ℝ) by
        rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    calc |(bumpHrefl c (cePhysBump χ h c K1) ξ).re|
        ≤ Cr * (M_B0 + M_BK * K1 * c⁻¹) * Real.exp (-(κr * Real.sqrt c)) := hre_le.trans hr1
      _ ≤ Cr * ((M_B0 + M_BK) * (1 + K1)) * ((Nat.factorial 4 : ℝ) * (κr ^ 4)⁻¹ * (c ^ 2)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le hCr0) hexp (Real.exp_pos _).le (by positivity)
      _ = C_bp * (1 + K1) * (c ^ 2)⁻¹ := by rw [hCbp_def]; ring
      _ ≤ C_bp * (1 + K1) * c ^ (-(11 / 6 : ℝ)) := by gcongr
  -- Sum all four pieces
  have hc11 : 0 ≤ c ^ (-(11 / 6 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hs1 : Cg * Kd * c ^ (-(11 / 6 : ℝ)) ≤ Cg * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by
    gcongr; linarith only [hK0, hK1, hK3]
  have hs2 : C_fl * K0 * c ^ (-(11 / 6 : ℝ)) ≤ C_fl * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by
    gcongr; linarith only [hKd, hK1, hK3]
  have hs3 : C_bh * (1 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) ≤ C_bh * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by
    gcongr; linarith only [hKd, hK0]
  have hs4 : C_bp * (1 + K1) * c ^ (-(11 / 6 : ℝ)) ≤ C_bp * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hKd, hK0, hK3]) hCbp0) hc11
  have hsum : (Cg + C_fl + C_bh + C_bp) * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) =
      C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) := by rw [hCerr_def]
  linarith only [hpiece1, hpiece2, hpiece3, hpiece4, hs1, hs2, hs3, hs4, hsum]

/-! ### 3. Airy window positivity (`-π² U ≤ c^{2/3} L ≤ π² S_w`) -/

/-- **Airy-window positivity of `ĥ_c` (`fct:ce-band`, Airy window `-U ≤ S_eff ≤ S_w`)**:
for any `1 ≤ K₄`, `h : FctWarpSolveStmtK .ce K4`, `1 ≤ U`, and `0 < S_w`, there exist `Kst ≥ 1`
(absolute) and `K2_min > 0` (depending only on `K₄, h, U, S_w`, corresponding to `2 C_U / c'_fl + 1`)
such that for all `K_fl ≥ Kst`, `K₂ ≥ K2_min`, `K₀, K₁, K₃, K_d ≥ 0`, and all sufficiently large `c`,
for every `Δ > 0` in the Airy window `-π² U ≤ c^{2/3} log(π² Δ / c) ≤ π² S_w` and every
`d ∈ [0, K_d c^{-13/12}]`:
- `0 < normDensity (ceWhat ...) c (Δ / c)`,
- `0 < admissF c (ceWhat ...) Δ`, and
- `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0` (i.e. `ĥ_c(Δ) ≥ 0`). -/
theorem fct_ce_hhat_win_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {U S_w : ℝ} (hU : 1 ≤ U) (hSw : 0 < S_w) :
    ∃ Kst K2_min : ℝ, 1 ≤ Kst ∧ 0 < K2_min ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → 0 ≤ K1 → K2_min ≤ K2 → 0 ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        -(π ^ 2 * U) ≤ c ^ (2 / 3 : ℝ) * Real.log (π ^ 2 * Δ / c) →
        c ^ (2 / 3 : ℝ) * Real.log (π ^ 2 * Δ / c) ≤ π ^ 2 * S_w →
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Cw, cw, hCw, _, hwin⟩ := fctHhatWin_ce hK4 h U S_w hU hSw
  obtain ⟨Kst, cfl, C_err, hKst1, hcfl, hCerr, herr⟩ := ceWhat_pretrans_errors_bound hχ hK4 h hU
  obtain ⟨a₀, _, cδ, ha₀, _, _, hδb⟩ := physDelta_bounds
  set cfl' : ℝ := cfl * (1 + S_w) ^ (-(3 / 2 : ℝ)) with hcfl'_def
  have hcfl' : 0 < cfl' := by rw [hcfl'_def]; positivity
  set K2_min : ℝ := 2 * Cw / cfl' + 1 with hK2m_def
  have hK2m : 0 < K2_min := by rw [hK2m_def]; positivity
  refine ⟨Kst, K2_min, hKst1, hK2m, fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le (by norm_num) (hKst1.trans hKfl)
  obtain ⟨cadm, _, hadm_split⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  obtain ⟨cerr, hcerr64, herr_c⟩ := herr hKfl
  obtain ⟨c_δw, _, hcδw⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 3 / 4 * a₀ / (π ^ 2 * S_w))
    (by norm_num) (by positivity)
  obtain ⟨c_sm, _, hcsm⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2)
    (η := cfl' / (2 * (C_err * (1 + Kd + K0 + K1 + K3) + 1))) (by norm_num) (by positivity)
  refine ⟨max (max (max cw cadm) (max cerr cδ)) (max c_δw c_sm),
    le_trans hcerr64 ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
    fun {c Δ d} hc hΔ hd0 hd_hi hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcw', hcadm'⟩, ⟨hcerr', hcδ'⟩⟩, ⟨hcδw', hcsm'⟩⟩ := hc
  have hc64 : 64 ≤ c := hcerr64.trans hcerr'
  have hc0 : 0 < c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hlog_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  set L : ℝ := Real.log (π ^ 2 * Δ / c) with hLdef
  -- Window bounds in terms of `L`
  have hL_ge : -(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))) ≤ L := by
    have hmul := mul_le_mul_of_nonneg_left hL_lo (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))).le
    have hinv : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
    have e1 : c ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * L) = L := by rw [← mul_assoc, hinv, one_mul]
    rw [e1] at hmul
    linarith only [hmul]
  have hL_le_w : L ≤ π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hL_hi (Real.rpow_pos_of_pos hc0 (-(2 / 3 : ℝ))).le
    have hinv : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
    have e1 : c ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * L) = L := by rw [← mul_assoc, hinv, one_mul]
    rw [e1] at hmul
    linarith only [hmul]
  have hL_le34 : L ≤ 3 / 4 * physDelta c := by
    have hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c := (hδb c hcδ').1
    have h1 : π ^ 2 * S_w * c ^ (-(1 / 6 : ℝ)) ≤ 3 / 4 * a₀ := by
      have h2 := hcδw c hcδw'
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < π ^ 2 * S_w)] at h2
      linarith only [h2]
    have hpow : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc L ≤ π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) := hL_le_w
      _ = (π ^ 2 * S_w * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [hpow]; ring
      _ ≤ (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hc0 _).le
      _ ≤ 3 / 4 * physDelta c := by linarith only [hδ_lo]
  -- Admissibility, six-summand splitting, warp lower bound, floor and error bounds
  obtain ⟨hadm, hsplit⟩ := hadm_split K0 K2 d hKfl_pos hK1 hcadm'
  have hsp := hsplit hξ
  rw [hlog_eq] at hsp
  have hwarp_lb : -(Cw * c ^ (-(4 / 3 : ℝ))) ≤ (hhatWarpC h c L).re :=
    (hwin hcw' hL_lo hL_hi).2
  obtain ⟨hfl_lb, herr_bd⟩ := herr_c hK0 hK1 hK3 hKd hcerr' hξ hd0 hd_hi
    (by rwa [hlog_eq]) (by rwa [hlog_eq])
  rw [hlog_eq] at herr_bd
  -- Main floor lower bound on the Airy window: `hbS c (Δ/c) ≤ S_w`, so `normDensity (ctWflMain ...) ≥ cfl'`
  have hS_le : hbS c (Δ / c) ≤ S_w := by
    rw [hbS_eq_c23_log hc0, hlog_eq, div_le_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]
    linarith only [hL_hi]
  have hfl_win : cfl' ≤ normDensity (ctWflMain Kfl c) c (Δ / c) := by
    have hmax_le : max (hbS c (Δ / c)) 0 ≤ S_w := max_le hS_le hSw.le
    have hpow : (1 + S_w) ^ (-(3 / 2 : ℝ)) ≤ (1 + max (hbS c (Δ / c)) 0) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [le_max_right (hbS c (Δ / c)) 0]) (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow hcfl.le).trans hfl_lb
  have hfl_term : (2 * Cw + cfl') * c ^ (-(4 / 3 : ℝ)) ≤
      K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c (Δ / c) := by
    have hK2_mul : 2 * Cw + cfl' ≤ K2 * cfl' := by
      have h1 := mul_le_mul_of_nonneg_right hK2 hcfl'.le
      have e : K2_min * cfl' = 2 * Cw + cfl' := by rw [hK2m_def]; field_simp [hcfl'.ne']
      linarith only [h1, e]
    have hc43 : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
    calc (2 * Cw + cfl') * c ^ (-(4 / 3 : ℝ))
        ≤ (K2 * cfl') * c ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hK2_mul hc43
      _ = K2 * c ^ (-(4 / 3 : ℝ)) * cfl' := by ring
      _ ≤ K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c (Δ / c) :=
          mul_le_mul_of_nonneg_left hfl_win (mul_nonneg (hK2m.le.trans hK2) hc43)
  -- Absorb all four error summands into `(cfl' / 2) * c^{-4/3}`
  have herr_small : C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) ≤
      (cfl' / 2) * c ^ (-(4 / 3 : ℝ)) := by
    have hpow : c ^ (-(11 / 6 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h1 : C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(1 / 2 : ℝ)) ≤ cfl' / 2 := by
      calc C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(1 / 2 : ℝ))
          ≤ C_err * (1 + Kd + K0 + K1 + K3) * (cfl' / (2 * (C_err * (1 + Kd + K0 + K1 + K3) + 1))) :=
            mul_le_mul_of_nonneg_left (hcsm c hcsm') (by positivity)
        _ ≤ cfl' / 2 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hnn : 0 ≤ C_err * (1 + Kd + K0 + K1 + K3) := by positivity
            nlinarith only [hnn, hcfl']
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc0.le _)
  -- Combine all six summands
  have hnd_pos : 0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    have h1 : |d * (ceG1HatDens c L).re| ≥ d * (ceG1HatDens c L).re := le_abs_self _
    have h2 : |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c)| ≥
        K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) := le_abs_self _
    have h3 : |normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Δ / c)| ≥
        -normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Δ / c) := neg_le_abs _
    have h4 : |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c)| ≥
        normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c) := le_abs_self _
    have hpos_lead : 0 < (Cw + cfl' / 2) * c ^ (-(4 / 3 : ℝ)) := by positivity
    linarith only [hsp, hwarp_lb, hfl_term, herr_bd, herr_small, h1, h2, h3, h4, hpos_lead]
  exact ⟨hnd_pos, admissF_pos_and_refl_neg_low hc2 hΔ hadm hnd_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_win_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_win_pos

/-! ### 4. Middle-band positivity (`π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`) -/

/-- **Middle-band positivity of `ĥ_c` (`fct:ce-band`, middle band `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`)**:
for any `1 ≤ K₄`, `h : FctWarpSolveStmtK .ce K4`, and `0 < S_w`, there exists `Kst ≥ 1` (absolute)
such that for all `K_fl ≥ Kst`, `K₀, K₁, K₂, K₃, K_d ≥ 0`, and all sufficiently large `c`, for every
`Δ > 0` with `π² S_w c^{-2/3} ≤ log(π² Δ / c) ≤ ¾ δ_L` and every `d ∈ [0, K_d c^{-13/12}]`:
- `0 < normDensity (ceWhat ...) c (Δ / c)`,
- `0 < admissF c (ceWhat ...) Δ`, and
- `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0` (i.e. `ĥ_c(Δ) ≥ 0`). -/
theorem fct_ce_hhat_mid_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {S_w : ℝ} (hSw : 0 < S_w) :
    ∃ Kst : ℝ, 1 ≤ Kst ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * Δ / c) →
        Real.log (π ^ 2 * Δ / c) ≤ 3 / 4 * physDelta c →
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨cstar, Cm, cm, hcstar, hCm, _, hmid⟩ := fctHhatMid_ce hK4 h S_w hSw
  obtain ⟨Kst, cfl, C_err, hKst1, hcfl, hCerr, herr⟩ := ceWhat_pretrans_errors_bound hχ hK4 h (U := 1) le_rfl
  set c_lead : ℝ := cstar * π * Real.sqrt S_w with hclead_def
  have hclead : 0 < c_lead := by rw [hclead_def]; positivity
  refine ⟨Kst, hKst1, fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le (by norm_num) (hKst1.trans hKfl)
  obtain ⟨cadm, _, hadm_split⟩ := ceWhat_admiss_and_split hχ hK4 h K1 K3
  obtain ⟨cerr, hcerr64, herr_c⟩ := herr hKfl
  -- `c^{-13/8} = c^{-7/24} * c^{-4/3}` and `c^{-11/6} = c^{-1/2} * c^{-4/3}`
  obtain ⟨c_m1, _, hcm1⟩ := FctSym.exists_rpow_neg_le (p := 7 / 24)
    (η := c_lead / (4 * (Cm + 1))) (by norm_num) (by positivity)
  obtain ⟨c_m2, _, hcm2⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2)
    (η := c_lead / (4 * (C_err * (1 + Kd + K0 + K1 + K3) + 1))) (by norm_num) (by positivity)
  refine ⟨max (max cm cadm) (max cerr (max c_m1 c_m2)),
    le_trans hcerr64 ((le_max_left _ _).trans (le_max_right _ _)),
    fun {c Δ d} hc hΔ hd0 hd_hi hL_lo hL_hi => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcm', hcadm'⟩, ⟨hcerr', hcm1', hcm2'⟩⟩ := hc
  have hc64 : 64 ≤ c := hcerr64.trans hcerr'
  have hc0 : 0 < c := by linarith only [hc64]
  have hc2 : 2 ≤ c := by linarith only [hc64]
  have hξ : 0 < Δ / c := div_pos hΔ hc0
  have hlog_eq : Real.log (π ^ 2 * (Δ / c)) = Real.log (π ^ 2 * Δ / c) := by congr 1; ring
  set L : ℝ := Real.log (π ^ 2 * Δ / c) with hLdef
  -- Admissibility, splitting, warp lower bound, floor ≥ 0, error bound
  obtain ⟨hadm, hsplit⟩ := hadm_split K0 K2 d hKfl_pos hK1 hcadm'
  have hsp := hsplit hξ
  rw [hlog_eq] at hsp
  have hwarp_lb := hmid hcm' hL_lo hL_hi
  have hL_ge_neg : -(π ^ 2 * 1 * c ^ (-(2 / 3 : ℝ))) ≤ L := by
    have hpos1 : 0 < π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) := by positivity
    have hpos2 : 0 < π ^ 2 * 1 * c ^ (-(2 / 3 : ℝ)) := by positivity
    linarith only [hL_lo, hpos1, hpos2]
  obtain ⟨hfl_lb, herr_bd⟩ := herr_c hK0 hK1 hK3 hKd hcerr' hξ hd0 hd_hi
    (by rwa [hlog_eq]) (by rwa [hlog_eq])
  rw [hlog_eq] at herr_bd
  -- Main floor is nonnegative
  have hfl_nn : 0 ≤ K2 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflMain Kfl c) c (Δ / c) := by
    have h1 : 0 ≤ cfl * (1 + max (hbS c (Δ / c)) 0) ^ (-(3 / 2 : ℝ)) := by
      have : 0 ≤ max (hbS c (Δ / c)) 0 := le_max_right _ _
      positivity
    exact mul_nonneg (by positivity) (h1.trans hfl_lb)
  -- Leading warp lower bound: `cstar * (c⁻¹ * √L) ≥ c_lead * c^{-4/3}`
  have hlead_lb : c_lead * c ^ (-(4 / 3 : ℝ)) ≤ cstar * (c⁻¹ * Real.sqrt L) := by
    have hsqrt_lo : π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt L := by
      have h1 := Real.sqrt_le_sqrt hL_lo
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq Real.pi_pos.le, Real.sqrt_eq_rpow (c ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul hc0.le,
        show -(2 / 3 : ℝ) * (1 / 2 : ℝ) = -(1 / 3 : ℝ) by norm_num] at h1
      exact h1
    have hcp : c⁻¹ * c ^ (-(1 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0]; congr 1; norm_num
    calc c_lead * c ^ (-(4 / 3 : ℝ))
        = cstar * (c⁻¹ * (π * Real.sqrt S_w * c ^ (-(1 / 3 : ℝ)))) := by
            rw [hclead_def, ← hcp]; ring
      _ ≤ cstar * (c⁻¹ * Real.sqrt L) := by gcongr
  -- Absorb `Cm * c^{-13/8}` into `(c_lead / 4) * c^{-4/3}`
  have hCm_small : Cm * c ^ (-(13 / 8 : ℝ)) ≤ (c_lead / 4) * c ^ (-(4 / 3 : ℝ)) := by
    have hpow : c ^ (-(13 / 8 : ℝ)) = c ^ (-(7 / 24 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h1 : Cm * c ^ (-(7 / 24 : ℝ)) ≤ c_lead / 4 := by
      calc Cm * c ^ (-(7 / 24 : ℝ))
          ≤ Cm * (c_lead / (4 * (Cm + 1))) := mul_le_mul_of_nonneg_left (hcm1 c hcm1') hCm
        _ ≤ c_lead / 4 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hCm, hclead]
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc0.le _)
  -- Absorb `C_err * (1 + Kd + K0 + K1 + K3) * c^{-11/6}` into `(c_lead / 4) * c^{-4/3}`
  have herr_small : C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(11 / 6 : ℝ)) ≤
      (c_lead / 4) * c ^ (-(4 / 3 : ℝ)) := by
    have hpow : c ^ (-(11 / 6 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h1 : C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(1 / 2 : ℝ)) ≤ c_lead / 4 := by
      calc C_err * (1 + Kd + K0 + K1 + K3) * c ^ (-(1 / 2 : ℝ))
          ≤ C_err * (1 + Kd + K0 + K1 + K3) * (c_lead / (4 * (C_err * (1 + Kd + K0 + K1 + K3) + 1))) :=
            mul_le_mul_of_nonneg_left (hcm2 c hcm2') (by positivity)
        _ ≤ c_lead / 4 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hnn : 0 ≤ C_err * (1 + Kd + K0 + K1 + K3) := by positivity
            nlinarith only [hnn, hclead]
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc0.le _)
  -- Combine all six summands
  have hnd_pos : 0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) := by
    have h1 : |d * (ceG1HatDens c L).re| ≥ d * (ceG1HatDens c L).re := le_abs_self _
    have h2 : |K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c)| ≥
        K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWflRefl Kfl c) c (Δ / c) := le_abs_self _
    have h3 : |normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Δ / c)| ≥
        -normDensity (bumpDW c (ceHhatBump χ h K1 K3 c)) c (Δ / c) := neg_le_abs _
    have h4 : |normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c)| ≥
        normDensity (fun ζ => bumpDW c (cePhysBump χ h c K1) (1 - ζ)) c (Δ / c) := le_abs_self _
    have hpos_lead : 0 < (c_lead / 2) * c ^ (-(4 / 3 : ℝ)) := by positivity
    linarith only [hsp, hwarp_lb, hlead_lb, hCm_small, hfl_nn, herr_bd, herr_small, h1, h2, h3, h4, hpos_lead]
  exact ⟨hnd_pos, admissF_pos_and_refl_neg_low hc2 hΔ hadm hnd_pos⟩

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_mid_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_mid_pos

/-! ### 5. Combined lower bands and full post-edge positivity -/

/-- **Combined positivity of `ĥ_c` across the Airy window and middle band (`-π² U c^{-2/3} ≤ L ≤ ¾ δ_L`,
Proposition FCT.8)**: joins `fct_ce_hhat_win_pos` and `fct_ce_hhat_mid_pos` at `S_w = 1`. -/
theorem fct_ce_hhat_lower_bands_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {U : ℝ} (hU : 1 ≤ U) :
    ∃ Kst K2_min : ℝ, 1 ≤ Kst ∧ 0 < K2_min ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → 0 ≤ K1 → K2_min ≤ K2 → 0 ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        -(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))) ≤ Real.log (π ^ 2 * Δ / c) →
        Real.log (π ^ 2 * Δ / c) ≤ 3 / 4 * physDelta c →
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Kst1, K2_min, hKst1, hK2m, hwin⟩ := fct_ce_hhat_win_pos hχ hK4 h hU (S_w := 1) one_pos
  obtain ⟨Kst2, hKst2, hmid⟩ := fct_ce_hhat_mid_pos hχ hK4 h (S_w := 1) one_pos
  refine ⟨max Kst1 Kst2, K2_min, le_trans hKst1 (le_max_left _ _), hK2m,
    fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  obtain ⟨c1, hc1, hW⟩ := hwin ((le_max_left _ _).trans hKfl) hK0 hK1 hK2 hK3 hKd
  obtain ⟨c2, hc2, hM⟩ := hmid ((le_max_right _ _).trans hKfl) hK0 hK1 (hK2m.le.trans hK2) hK3 hKd
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun {c Δ d} hc hΔ hd0 hd_hi hL_lo hL_hi => ?_⟩
  have hc0 : 0 < c := by linarith [hc1.trans ((le_max_left _ _).trans hc)]
  rcases le_or_gt (Real.log (π ^ 2 * Δ / c)) (π ^ 2 * 1 * c ^ (-(2 / 3 : ℝ))) with hL1 | hL1
  · have hlo' : -(π ^ 2 * U) ≤ c ^ (2 / 3 : ℝ) * Real.log (π ^ 2 * Δ / c) := by
      have hmul := mul_le_mul_of_nonneg_left hL_lo (Real.rpow_pos_of_pos hc0 (2 / 3 : ℝ)).le
      have hinv : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      have e : c ^ (2 / 3 : ℝ) * -(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))) =
          -(π ^ 2 * U) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
      rw [e, hinv, mul_one] at hmul
      exact hmul
    have hhi' : c ^ (2 / 3 : ℝ) * Real.log (π ^ 2 * Δ / c) ≤ π ^ 2 * 1 := by
      have hmul := mul_le_mul_of_nonneg_left hL1 (Real.rpow_pos_of_pos hc0 (2 / 3 : ℝ)).le
      have hinv : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; simp
      have e : c ^ (2 / 3 : ℝ) * (π ^ 2 * 1 * c ^ (-(2 / 3 : ℝ))) =
          (π ^ 2 * 1) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
      rw [e, hinv, mul_one] at hmul
      exact hmul
    exact hW ((le_max_left _ _).trans hc) hΔ hd0 hd_hi hlo' hhi'
  · exact hM ((le_max_right _ _).trans hc) hΔ hd0 hd_hi hL1.le hL_hi

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_lower_bands_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_lower_bands_pos

/-- **Complete post-edge positivity of `ĥ_c` (`Δ ≥ (c / π²) exp(-π² U c^{-2/3})`, Proposition FCT.8)**:
merges `fct_ce_hhat_lower_bands_pos` (Airy window and middle band) with `fct_ce_hhat_upper_bands_pos`
(transition, macroscopic, and far bands). -/
theorem fct_ce_hhat_postedge_pos {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {U : ℝ} (hU : 1 ≤ U) :
    ∃ Kst K1_min K2_min K3_min : ℝ, 1 ≤ Kst ∧ 0 < K1_min ∧ 0 < K2_min ∧ 0 < K3_min ∧
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, Kst ≤ Kfl → 0 ≤ K0 → K1_min ≤ K1 → K2_min ≤ K2 → K3_min ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        (c / π ^ 2) * Real.exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ)))) ≤ Δ →
        0 < normDensity (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) c (Δ / c) ∧
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨Kst1, K2_min, hKst1, hK2m, hlow⟩ := fct_ce_hhat_lower_bands_pos hχ hK4 h hU
  obtain ⟨Kst2, K1_min, K3_min, hKst2, hK1m, hK3m, hup⟩ := fct_ce_hhat_upper_bands_pos hχ hK4 h
  refine ⟨max Kst1 Kst2, K1_min, K2_min, K3_min, le_trans hKst1 (le_max_left _ _), hK1m, hK2m, hK3m,
    fun {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  obtain ⟨c1, hc1, hL⟩ := hlow ((le_max_left _ _).trans hKfl) hK0 (hK1m.le.trans hK1) hK2 (hK3m.le.trans hK3) hKd
  obtain ⟨c2, hc2, hU'⟩ := hup ((le_max_right _ _).trans hKfl) hK0 hK1 (hK2m.le.trans hK2) hK3 hKd
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun {c Δ d} hc hd0 hd_hi hΔ_lo => ?_⟩
  have hc0 : 0 < c := by linarith [hc1.trans ((le_max_left _ _).trans hc)]
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_lo
  have hL_lo : -(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))) ≤ Real.log (π ^ 2 * Δ / c) := by
    rw [← Real.log_exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))))]
    refine Real.log_le_log (Real.exp_pos _) ?_
    have hmul := mul_le_mul_of_nonneg_left hΔ_lo (by positivity : (0 : ℝ) ≤ π ^ 2 / c)
    have e1 : π ^ 2 / c * ((c / π ^ 2) * Real.exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))))) =
        Real.exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ)))) := by field_simp [hc0.ne', Real.pi_ne_zero]
    have e2 : π ^ 2 / c * Δ = π ^ 2 * Δ / c := by ring
    linarith only [hmul, e1, e2]
  rcases le_or_gt (Real.log (π ^ 2 * Δ / c)) (3 / 4 * physDelta c) with h34 | h34
  · exact hL ((le_max_left _ _).trans hc) hΔ_pos hd0 hd_hi hL_lo h34
  · exact hU' ((le_max_right _ _).trans hc) hΔ_pos hd0 hd_hi h34.le

/-- info: 'FormalResearch.SignUncertainty.fct_ce_hhat_postedge_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_hhat_postedge_pos

end FormalResearch.SignUncertainty
