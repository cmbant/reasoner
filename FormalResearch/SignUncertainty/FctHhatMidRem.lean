module

public import FormalResearch.SignUncertainty.FctHhatMidRemCore
public import FormalResearch.SignUncertainty.FctHhatMidRemChart
public import FormalResearch.SignUncertainty.FctHhatMidRemAmp
public import FormalResearch.SignUncertainty.FctHhatMidCutTail

/-!
# Divided-Remainder Bound (Step 3b) and Unconditional `ĥ` Middle Band (`FctHhatMidStmt`)

This module finishes Step 3b of the `ĥ` middle-band proof and assembles the full unconditional
`ĥ` middle-band theorem `FctHhatMidStmt h` for the Cohn–Elkies datum (`kind = .ce`).

Main results:
* `hhatMid_div_rem`: for every `S_w > 0`, the divided-remainder integral on `(0, U_c)` contributes
  `O(c^{-13/8})` to `(hhatWarpC h c L).re`, proving `HhatMidDivRemStmt h`.
  The proof changes variables to the CFU variable `s = 2^{-2/3} c^{-1/3} u`, lifts the smooth
  multiplier `ℳ_ĥ^{sm}(s) = F_ev(s²) + i s h_odd(s²)` into the unified `MidCompJet` class using
  `hhatMid_chart_factors_jet` and `hhatMid_tauAmp_lifts`, and applies the single-step IBP engine
  `hhatMid_divRem_one_ibp` (requiring no lower bound on `ã > 0`).
* `fctHhatMid_ce`: unconditional proof of `FctHhatMidStmt h` for every `h : FctWarpSolveStmtK .ce K4`
  (`1 ≤ K4`), assembling `fctHhatMid_of_remainders`, `hhatMid_cutoff_tail`, and `hhatMid_div_rem`.

Class: proved, no hypotheses beyond `1 ≤ K4` and `h : FctWarpSolveStmtK .ce K4`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-! ### 1. Exact CFU change of variables for the divided-remainder integral -/

private lemma cpow_ofReal_mul' {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((a : ℂ) * z) ^ s = ((a : ℂ) ^ s) * (z ^ s) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero haC hz), Complex.cpow_def_of_ne_zero haC,
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul ha hz, add_mul, Complex.exp_add,
    Complex.ofReal_log ha.le]

/-- Linear change of variables `u = 2^{2/3} c^{1/3} s` expressing the divided-remainder integral
in the paper's CFU variable `s ∈ (0, smax)`. -/
private lemma hhatMidDivRem_eq_s_var {K4 c L1 α L : ℝ} (hc0 : 0 < c)
    (hV0 : 0 < concreteInnerVK .ce K4 (-1) c L α 0) :
    let S := concreteBoxSK .ce K4 (-1) c
    let V := concreteInnerVK .ce K4 (-1) c L α
    let ρ := hhatMidRho K4 c L α
    let û := winUhatK .ce K4 (-1) c α L
    let A := hhatMidCoeffA K4 c L1 α L
    let B := hhatMidCoeffB K4 c L1 α L
    let α₁ := hhatMidAlpha1 K4 c L1 α L
    let γ₁ := hhatMidGamma1 K4 c L1 α L
    let ε₀ := hhatMidEps0 K4 c L α
    let ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
    let κs := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)
    let smax := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * fctUc c
    ((hhatMidPrefac K4 c L α : ℝ) : ℂ) *
      (∫ u in Ioo (0 : ℝ) (fctUc c),
        ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer ρ u *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
          (hhatMidSmAmp K4 c L1 α L u - (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)))) =
      (((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) : ℝ) : ℂ) *
        ∫ s in Ioo (0 : ℝ) smax,
          ((fctInnerChi outerChiIn c V (κs * s) : ℝ) : ℂ) *
          (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
          (hhatMidSmAmpS K4 c L1 α L s -
            (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ))) := by
  intro S V ρ û A B α₁ γ₁ ε₀ ã κs smax
  have hκs_pos : 0 < κs := by dsimp only [κs]; positivity
  have hε0_pos : 0 < ε₀ := by dsimp only [ε₀]; unfold hhatMidEps0; positivity
  have hκs_smax : κs * smax = fctUc c := by
    dsimp only [κs, smax]
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * fctUc c)
        = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) * fctUc c := by ring
      _ = fctUc c := by rw [h2, hc, one_mul, one_mul]
  have himg : (fun s : ℝ => κs * s) '' Ioo (0 : ℝ) smax = Ioo (0 : ℝ) (fctUc c) := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨mul_pos hκs_pos hs0, by rw [← hκs_smax]; exact mul_lt_mul_of_pos_left hs1 hκs_pos⟩
    · intro ⟨hu0, hu1⟩
      refine ⟨κs⁻¹ * u, ⟨mul_pos (inv_pos.mpr hκs_pos) hu0, ?_⟩, mul_inv_cancel_left₀ hκs_pos.ne' u⟩
      rw [← hκs_smax] at hu1
      calc κs⁻¹ * u < κs⁻¹ * (κs * smax) := mul_lt_mul_of_pos_left hu1 (inv_pos.mpr hκs_pos)
        _ = smax := inv_mul_cancel_left₀ hκs_pos.ne' smax
  have hhd : ∀ s ∈ Ioo (0 : ℝ) smax, HasDerivWithinAt (fun y : ℝ => κs * y) κs (Ioo 0 smax) s := fun s _ => by
    have := ((hasDerivAt_id s).const_mul κs).hasDerivWithinAt (s := Ioo 0 smax)
    simpa only [mul_one, id_eq] using this
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hhd
    (mul_right_injective₀ hκs_pos.ne').injOn]
  simp_rw [abs_of_pos hκs_pos, Complex.real_smul]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  have hκ3 : κs ^ 3 = 4 * c := by
    dsimp only [κs]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
  have hρ_eq : ρ = κs * ε₀ := by
    dsimp only [ρ, κs, ε₀]; unfold hhatMidRho hhatMidEps0
    have hc : c ^ (-(2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) * c⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc0]; norm_num
    rw [hc, mul_inv, div_eq_mul_inv]; ring
  have hpre_eq : hhatMidPrefac K4 c L α * (κs * κs ^ (-(1 / 2 : ℝ))) =
      (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) := by
    have hκ12 : κs * κs ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) := by
      have h1 : κs * κs ^ (-(1 / 2 : ℝ)) = κs ^ (1 / 2 : ℝ) := by
        calc κs * κs ^ (-(1 / 2 : ℝ)) = κs ^ (1 : ℝ) * κs ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = κs ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hκs_pos _ _).symm
          _ = κs ^ (1 / 2 : ℝ) := by norm_num
      rw [h1]; dsimp only [κs]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hc0.le]; norm_num
    have h2 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    unfold hhatMidPrefac
    rw [hκ12]
    calc (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt (V 0) *
          ((2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ))
        = (π / 4 * |uctCAi|) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
          (c ^ (-(2 / 3 : ℝ)) * c ^ (1 / 6 : ℝ)) * Real.sqrt (V 0) := by ring
      _ = (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) := by rw [h2, hc]; ring
  have hresc := hhatMidAlpha1_rescale (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hc0
  have hAκ : A * κs ^ 2 = α₁ := by
    dsimp only [A, α₁]
    rw [← hresc.1]
    dsimp only [κs]
    have h2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * hhatMidAlpha1 K4 c L1 α L * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) ^ 2
        = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
          (c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2) * hhatMidAlpha1 K4 c L1 α L := by ring
      _ = hhatMidAlpha1 K4 c L1 α L := by rw [h2, hc, one_mul, one_mul]
  have hBκ : B * κs = γ₁ := by
    dsimp only [B, γ₁]
    rw [← hresc.2]
    dsimp only [κs]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * hhatMidGamma1 K4 c L1 α L * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ))
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
          (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * hhatMidGamma1 K4 c L1 α L := by ring
      _ = hhatMidGamma1 K4 c L1 α L := by rw [h2, hc, one_mul, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  have hgauss_eq : -(ρ * (κs * s) ^ 2 / 4) = -(c * ε₀ * s ^ 2) := by
    rw [hρ_eq]
    calc -(κs * ε₀ * (κs * s) ^ 2 / 4) = -(κs ^ 3 / 4 * ε₀ * s ^ 2) := by ring
      _ = -(c * ε₀ * s ^ 2) := by rw [hκ3]; ring
  have hphase_eq : -(û * (κs * s) + (κs * s) ^ 3 / 12) = c * (ã * s - s ^ 3 / 3) := by
    have hûκ : -(û * κs) = c * ã := by
      dsimp only [û, κs, ã]; unfold winUhatK fctKappa
      have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have hc : c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = c := by
        rw [← Real.rpow_add hc0]; norm_num
      calc -(-((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * ã * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)))
          = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) * ã := by ring
        _ = c * ã := by rw [h2, hc, one_mul]
    calc -(û * (κs * s) + (κs * s) ^ 3 / 12)
        = (-(û * κs)) * s - (κs ^ 3 / 12) * s ^ 3 := by ring
      _ = c * ã * s - (4 * c / 12) * s ^ 3 := by rw [hûκ, hκ3]
      _ = c * (ã * s - s ^ 3 / 3) := by ring
  have hw_ne : (ε₀ : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hε0_pos.ne' this
  have hker_eq : hhatKer ρ (κs * s) =
      ((κs ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) := by
    unfold hhatKer
    rw [hgauss_eq, hρ_eq]
    have harg : ((κs * ε₀ : ℝ) : ℂ) + ((κs * s : ℝ) : ℂ) * Complex.I =
        (κs : ℂ) * ((ε₀ : ℂ) + (s : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, cpow_ofReal_mul' hκs_pos hw_ne]
    have hκc : (κs : ℂ) ^ (-(1 / 2 : ℂ)) = ((κs ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num, Complex.ofReal_cpow hκs_pos.le]
    rw [hκc]
  have hmod_eq : (1 : ℂ) + (A : ℂ) * ((κs * s : ℝ) : ℂ) ^ 2 + Complex.I * (B : ℂ) * ((κs * s : ℝ) : ℂ) =
      1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ) := by
    have hA' : ((A * κs ^ 2 : ℝ) : ℂ) = (α₁ : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hAκ
    have hB' : ((B * κs : ℝ) : ℂ) = (γ₁ : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hBκ
    push_cast at hA' hB' ⊢
    linear_combination (s : ℂ) ^ 2 * hA' + Complex.I * (s : ℂ) * hB'
  have hphaseC : -(Complex.I * (((û * (κs * s) + (κs * s) ^ 3 / 12) : ℝ) : ℂ)) =
      Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ) := by
    rw [← hphase_eq]; push_cast; ring
  have hpreC : ((hhatMidPrefac K4 c L α : ℝ) : ℂ) * (((κs : ℝ) : ℂ) * ((κs ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
      (((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) : ℝ) : ℂ) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hpre_eq
    simpa [Complex.ofReal_mul] using this
  have hSmS : hhatMidSmAmp K4 c L1 α L (κs * s) = hhatMidSmAmpS K4 c L1 α L s := rfl
  rw [hker_eq, hphaseC, hmod_eq, hSmS]
  linear_combination
    (((fctInnerChi outerChiIn c V (κs * s) : ℝ) : ℂ) *
      (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
      (hhatMidSmAmpS K4 c L1 α L s -
        (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ)))) * hpreC

/-! ### 2. Small numerical helper -/

private lemma tauStar_lt_107_rem : (12 / π ^ 2) ^ (1 / 3 : ℝ) < 1.07 := by
  have h3 : ((12 / π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 12 / π ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpi : (9.85 : ℝ) < π ^ 2 := by have := Real.pi_gt_d2; nlinarith
  have h12 : (12 : ℝ) / π ^ 2 < 1.07 ^ 3 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  by_contra hle; push Not at hle
  have : (1.07 : ℝ) ^ 3 ≤ ((12 / π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
  linarith [h3, h12]

/-! ### 3. Step 3b headline theorem: `O(c^{-13/8})` divided-remainder bound -/

set_option maxHeartbeats 800000 in
/-- **Step 3b (`O(c^{-13/8})` divided-remainder bound on `(0, U_c)`)**: for every `S_w > 0`,
the divided-remainder integral in `hhatMid_bleistein_split` contributes at most `C c^{-13/8}`
to `(hhatWarpC h c L).re` on `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`. -/
theorem hhatMid_div_rem {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    HhatMidDivRemStmt h := by
  intro S_w hSw
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hSw_pi : 0 < π ^ 2 * S_w := by positivity
  obtain ⟨c_g, hc_g15, hGeom⟩ := mid_chart_geom_propsK .ce hK4 h hSw_pi
  obtain ⟨c_z0, hc_z015, hSm0⟩ := hhatMidSmAmp_zero hK4 h
  obtain ⟨C_ch, c_ch, hCch0, hcch160, hCh⟩ := hhatMid_chart_factors_jet hK4
  obtain ⟨C_amp, c_amp, hCamp0, hcamp160, hAmp⟩ := hhatMid_tauAmp_lifts hK4 h
  obtain ⟨_, c_b2, hB2⟩ := fctInnerB2 outerChiIn_cutoff (pbKV_nonnegK .ce)
  obtain ⟨M_chi', hMchi'⟩ := fctB2_cutoff_bound outerChiIn_cutoff
  have hMchi'_nn : 0 ≤ M_chi' := (norm_nonneg _).trans (hMchi' 0 (by norm_num) 0)
  -- Universal `MidCompJet` constants for `F_ev` and `h_odd`
  let C_P1 : ℝ := 8 * C_ch * C_ch
  let C_P : ℝ := 8 * C_P1 * C_ch
  let C_comp : ℝ := 5 * C_amp * (max C_ch 1) ^ 3
  let C_Fev : ℝ := 8 * C_P * C_comp
  let C_hod1 : ℝ := 8 * C_P * C_ch
  let C_hod : ℝ := 8 * C_hod1 * C_comp
  let C_tot : ℝ := max C_Fev C_hod
  have hCtot_nn : 0 ≤ C_tot := by positivity
  let B_χ : ℝ := 4 * M_chi' * C_ch
  have hBχ_nn : 0 ≤ B_χ := by positivity
  let C_rem : ℝ := (π / 4 * |uctCAi|) * 2 * (2 * (B_χ + 4)) * (30 * C_tot)
  have hCrem_nn : 0 ≤ C_rem := by have := Real.pi_pos; positivity
  -- Threshold `c_ev` ensuring `ctTheta1 (-1) / c < π² S_w c^{-2/3}` (so `0 ≤ concreteEll1 (-1) c L`)
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      |ctTheta1 (-1)| * c ^ (-(1 / 3 : ℝ)) < π ^ 2 * S_w := by
    have h0 : Tendsto (fun c : ℝ => |ctTheta1 (-1)| * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul |ctTheta1 (-1)|
    exact h0.eventually (Iio_mem_nhds hSw_pi)
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hc_ev
  let c₀ : ℝ := max (max (max c_g c_z0) (max c_ch c_amp)) (max c_b2 c_ev)
  have hc₀_15 : 15000 ≤ c₀ :=
    hc_g15.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C_rem, c₀, hCrem_nn, hc₀_15, fun {c L} hc hL_lo hL_hi => ?_⟩
  have hc_g : c_g ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_z0 : c_z0 ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_ch : c_ch ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc_amp : c_amp ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hc
  have hc_b2 : c_b2 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc_ev' : c_ev ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc160 : (160000 : ℝ) ≤ c := hcch160.trans hc_ch
  have hc0 : 0 < c := by linarith only [hc160]
  have hδ0 : 0 ≤ physDelta c := by unfold physDelta; exact hankelEdgeM_nonneg (Real.rpow_pos_of_pos hc0 _).le
  have hL_3δ : L ≤ 3 * physDelta c := by linarith only [hL_hi, hδ0]
  have hg := hGeom hε hc_g hL_lo hL_3δ
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set S := concreteBoxSK .ce K4 (-1) c
  set V := concreteInnerVK .ce K4 (-1) c L α
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ))
  set ell : ℝ := concreteEll1 (-1) c L
  set q : ℝ × ℝ × ℝ := (ell, (1 : ℝ), α)
  set U_V : ℝ → ℝ := fun w => S.V (q, w / τ₁ ^ 2)
  set U_w : Set ℝ := Ioo (-(0.1 * τ₁ ^ 2)) (3.6 * τ₁ ^ 2)
  set K_w : Set ℝ := Icc (0 : ℝ) (3.5 * τ₁ ^ 2)
  set U_z : Set ℝ := Ioo (-(0.2 * τ₁ ^ 2)) (5.5 * τ₁ ^ 2)
  set K_z : Set ℝ := Icc (0 : ℝ) (5.4 * τ₁ ^ 2)
  set ε₀ := hhatMidEps0 K4 c L α
  set ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
  set α₁ := hhatMidAlpha1 K4 c L1 α L
  set γ₁ := hhatMidGamma1 K4 c L1 α L
  set κs : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)
  set smax : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * fctUc c
  have hτ0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ20 : τ₁ ≤ 1 / 20 := by
    have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num) hc160 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have h3 : (160000 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 20 := by
      rw [show (160000 : ℝ) = (20 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    exact h2.trans_eq h3
  have hτ1 : τ₁ ≤ 1 := by linarith only [hτ20]
  have hτ_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hV0_pos : 0 < V 0 := by linarith only [hg.hV0_lo]
  have hε0_pos : 0 < ε₀ := by dsimp only [ε₀]; unfold hhatMidEps0; positivity
  have hcε : c * ε₀ ≤ 1 := by
    dsimp only [ε₀]; unfold hhatMidEps0
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    exact inv_le_one_of_one_le₀ (by linarith only [hg.hV0_lo])
  have hκs_pos : 0 < κs := by dsimp only [κs]; positivity
  -- 1. Parameter range: `0 ≤ ell ≤ 13/5`, `smax ≤ 1.8648 τ₁`, `0 < ã ≤ 3.5 τ₁²`
  have hell0 : 0 ≤ ell := by
    dsimp only [ell]; unfold concreteEll1
    refine div_nonneg ?_ (sq_nonneg _)
    have hθ_lt : ctTheta1 (-1) / c < L := by
      have h1 : |ctTheta1 (-1)| * c ^ (-(1 / 3 : ℝ)) < π ^ 2 * S_w := hc_ev c hc_ev'
      have h2 : c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c⁻¹ := by
        rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
      have h3 : |ctTheta1 (-1)| / c < π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← h2, ← mul_assoc]
        exact mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hc0 _)
      have h4 : ctTheta1 (-1) / c ≤ |ctTheta1 (-1)| / c :=
        div_le_div_of_nonneg_right (le_abs_self _) hc0.le
      linarith only [h4, h3, hL_lo]
    linarith only [hθ_lt]
  have hell_ub : ell ≤ 13 / 5 := by linarith only [hg.hell_L.2]
  have hsmax_eq : smax = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2.96 * τ₁ := by
    dsimp only [smax, τ₁]; unfold fctUc
    have hc_exp : c ^ (-(1 / 3 : ℝ)) * c ^ ((1 : ℝ) / 12) = c ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (2.96 * c ^ ((1 : ℝ) / 12))
        = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2.96 * (c ^ (-(1 / 3 : ℝ)) * c ^ ((1 : ℝ) / 12)) := by ring
      _ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2.96 * c ^ (-(1 / 4 : ℝ)) := by rw [hc_exp]
  have hsmax_pos : 0 < smax := by rw [hsmax_eq]; positivity
  have hsmax_le_18648 : smax ≤ 1.8648 * τ₁ := by
    rw [hsmax_eq]
    have h2 := fctB2_two_rpow_neg23_le
    nlinarith only [h2, hτ0]
  have hsmax_le_2τ : smax ≤ 2 * τ₁ := by linarith only [hsmax_le_18648, hτ0]
  have hsmax_le1 : smax ≤ 1 := by linarith only [hsmax_le_2τ, hτ20]
  have hsmax2_le : smax ^ 2 ≤ 3.5 * τ₁ ^ 2 := by
    have hsq : smax ^ 2 ≤ (1.8648 * τ₁) ^ 2 := pow_le_pow_left₀ hsmax_pos.le hsmax_le_18648 2
    nlinarith only [hsq, sq_pos_of_pos hτ0]
  have hã_pos : 0 < ã := by
    have hv := hg.hv_pos
    unfold winUhatK fctKappa at hv
    have hfac : 0 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [hv, hfac]
  have hã_le : ã ≤ 3.5 * τ₁ ^ 2 := by
    have hL_le : L ≤ 0.62 * τ₁ ^ 2 := by
      have hδ_le : physDelta c ≤ π ^ 2 / 12 * τ₁ ^ 2 := by
        unfold physDelta; exact hankelEdgeM_le_sq hτ0.le
      have hpi_le : π ^ 2 < 9.9 := by have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith
      have h1 : L ≤ (3 / 4 : ℝ) * (π ^ 2 / 12 * τ₁ ^ 2) := by linarith only [hL_hi, hδ_le]
      nlinarith only [h1, hpi_le, sq_pos_of_pos hτ0]
    have hsqa : Real.sqrt ã ≤ 1.6 * L ^ (1 / 2 : ℝ) := hg.hb_comp.2
    have hL0 : 0 ≤ L := le_trans (by positivity) hL_lo
    have hsq_le : ã ≤ (1.6 * L ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.sq_sqrt hã_pos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqa 2
    have hL_pow : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hL0]
    have ha_L : ã ≤ 2.56 * L := by
      calc ã ≤ 2.56 * (L ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith only [hsq_le]
        _ = 2.56 * L := by rw [hL_pow]
    nlinarith only [ha_L, hL_le, sq_pos_of_pos hτ0]
  have hKU_w : K_w ⊆ U_w := fun w hw =>
    ⟨by linarith only [hw.1, sq_pos_of_pos hτ0], by linarith only [hw.2, sq_pos_of_pos hτ0]⟩
  have hKU_z : K_z ⊆ U_z := fun z hz =>
    ⟨by linarith only [hz.1, sq_pos_of_pos hτ0], by linarith only [hz.2, sq_pos_of_pos hτ0]⟩
  -- 2. Assemble `MidCompJet` bounds for `F_ev` and `h_odd`
  obtain ⟨hUV_jet, hRsm_jet, hTd_jet, hz_jet, hexp_jet, hz_mapsU, hz_mapsK⟩ :=
    hCh hc_ch hg.hτD_lim hg.hK4τ hg.hα hell0 hell_ub
  obtain ⟨G_ev, G_od, hGev_jet, hGod_jet, hAmp_eq⟩ := hAmp hc_amp
  let f_exp : ℝ → ℝ := fun w => Real.exp (w / U_V 0)
  let f_Rsm : ℝ → ℝ := fun w => (U_V w / U_V 0) ^ (-(1 / 2 : ℝ))
  let f_Td : ℝ → ℝ := fun w => (U_V w + 2 * w * deriv U_V w) / U_V 0
  let f_z : ℝ → ℝ := fun w => w * U_V w ^ 2
  let P_ch : ℝ → ℝ := fun w => f_exp w * f_Rsm w * f_Td w
  let F_ev : ℝ → ℝ := fun w => P_ch w * G_ev (f_z w)
  let h_odd : ℝ → ℝ := fun w => P_ch w * U_V w * G_od (f_z w)
  have hP1_jet : MidCompJet C_P1 τ₁ U_w K_w (fun w => f_exp w * f_Rsm w) :=
    hexp_jet.mul isOpen_Ioo hKU_w hτ0 hτ1 hCch0 hCch0 hRsm_jet
  have hP_jet : MidCompJet C_P τ₁ U_w K_w P_ch :=
    hP1_jet.mul isOpen_Ioo hKU_w hτ0 hτ1 (by positivity) hCch0 hTd_jet
  have hGev_comp : MidCompJet C_comp τ₁ U_w K_w (fun w => G_ev (f_z w)) :=
    hGev_jet.comp isOpen_Ioo isOpen_Ioo hKU_w hτ0 hτ1 hCamp0 hz_jet hz_mapsU hz_mapsK
  have hGod_comp : MidCompJet C_comp τ₁ U_w K_w (fun w => G_od (f_z w)) :=
    hGod_jet.comp isOpen_Ioo isOpen_Ioo hKU_w hτ0 hτ1 hCamp0 hz_jet hz_mapsU hz_mapsK
  have hFev_jet0 : MidCompJet C_Fev τ₁ U_w K_w F_ev :=
    hP_jet.mul isOpen_Ioo hKU_w hτ0 hτ1 (by positivity) (by positivity) hGev_comp
  have hhod1_jet : MidCompJet C_hod1 τ₁ U_w K_w (fun w => P_ch w * U_V w) :=
    hP_jet.mul isOpen_Ioo hKU_w hτ0 hτ1 (by positivity) hCch0 hUV_jet
  have hhod_jet0 : MidCompJet C_hod τ₁ U_w K_w h_odd :=
    hhod1_jet.mul isOpen_Ioo hKU_w hτ0 hτ1 (by positivity) (by positivity) hGod_comp
  have hFev_jet : MidCompJet C_tot τ₁ U_w K_w F_ev := hFev_jet0.mono_C hτ0 (le_max_left _ _)
  have hhod_jet : MidCompJet C_tot τ₁ U_w K_w h_odd := hhod_jet0.mono_C hτ0 (le_max_right _ _)
  -- 3. Pointwise identification `hhatMidSmAmpS s = F_ev(s²) + i s h_odd(s²)` on `s ∈ Icc 0 smax`
  have hUV_eq_V : ∀ w ∈ K_w, U_V w = V (w / τ₁ ^ 2) := fun w hw => by
    have hY : w / τ₁ ^ 2 ∈ Icc (0 : ℝ) 3.5 :=
      ⟨div_nonneg hw.1 (sq_nonneg τ₁), (div_le_iff₀ (sq_pos_of_pos hτ0)).mpr hw.2⟩
    exact (hg.heq_V _ hY).symm
  have hUV0_eq : U_V 0 = V 0 := by
    have h0K : (0 : ℝ) ∈ K_w := ⟨le_rfl, by positivity⟩
    simpa [zero_div] using hUV_eq_V 0 h0K
  have hY_eq_s : ∀ s : ℝ, fctInnerY c (κs * s) = s ^ 2 / τ₁ ^ 2 := fun s => by
    dsimp only [κs, τ₁]; unfold fctInnerY
    have h2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hc1 : c ^ (-(1 / 6 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2 = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
    have hc2 : ((c ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹ = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le]; norm_num
    rw [div_eq_mul_inv (s ^ 2), hc2]
    calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) ^ 2
        = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
          (c ^ (-(1 / 6 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2) * s ^ 2 := by ring
      _ = s ^ 2 * c ^ (1 / 2 : ℝ) := by rw [h2, hc1]; ring
  have hT_eq_s : ∀ s ∈ Icc (0 : ℝ) smax, fctInnerT c V (κs * s) = s * U_V (s ^ 2) := fun s hs => by
    have hs2K : s ^ 2 ∈ K_w := ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1 hs.2 2).trans hsmax2_le⟩
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc1 : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    change ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (κs * s)) * V (fctInnerY c (κs * s)) = _
    rw [hY_eq_s s, ← hUV_eq_V (s ^ 2) hs2K]
    dsimp only [κs]
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) * U_V (s ^ 2)
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
          (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * s * U_V (s ^ 2) := by ring
      _ = s * U_V (s ^ 2) := by rw [h2, hc1, one_mul, one_mul]
  have hderiv_UV : ∀ w ∈ K_w,
      deriv U_V w = (τ₁ ^ 2)⁻¹ * fderiv ℝ S.V (q, w / τ₁ ^ 2) (0, 1) := fun w hw => by
    have hvalid : concreteBoxValidK .ce K4 (-1) c := ⟨hK4, hε, hc0, hg.hτD_lim, hg.hK4τ⟩
    have hSΩ := (concreteBox_specK .ce hvalid).2.2.2.1
    have hq_mem : q ∈ S.Ω := by
      rw [hSΩ]
      have hα_om : |α| < 2 * τ₁ ^ 2 := by
        rw [hτ_sq]; linarith only [hg.hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
      have hα_pair := abs_lt.mp hα_om
      exact ⟨⟨by linarith only [hell0], by linarith only [hell_ub]⟩,
        ⟨by norm_num, by norm_num⟩, ⟨by simpa [q, τ₁] using hα_pair.1, by simpa [q, τ₁] using hα_pair.2⟩⟩
    have hY_mem : w / τ₁ ^ 2 ∈ Yint :=
      ⟨by linarith only [div_nonneg hw.1 (sq_nonneg τ₁)],
        by have := (div_le_iff₀ (sq_pos_of_pos hτ0)).mpr hw.2; linarith⟩
    have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
    have hSV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := (S.V_jc (β := 4) (by norm_num : (4 : ℝ) ≤ 4)).1
    have hqY_mem : (q, w / τ₁ ^ 2) ∈ S.Ω ×ˢ Yint := ⟨hq_mem, hY_mem⟩
    have hf := ((hSV_cd.contDiffAt (hO.mem_nhds hqY_mem)).differentiableAt (by norm_num)).hasFDerivAt
    have hg_d : HasDerivAt (fun x : ℝ => (q, x / τ₁ ^ 2)) ((0 : ℝ × ℝ × ℝ), (τ₁ ^ 2)⁻¹) w :=
      (hasDerivAt_const w q).prodMk (by simpa [div_eq_mul_inv] using (hasDerivAt_id w).mul_const (τ₁ ^ 2)⁻¹)
    have hcomp := hf.comp_hasDerivAt w hg_d
    have hsm : ((0 : ℝ × ℝ × ℝ), (τ₁ ^ 2)⁻¹) = (τ₁ ^ 2)⁻¹ • ((0 : ℝ × ℝ × ℝ), (1 : ℝ)) := by simp
    rw [hsm, map_smul, smul_eq_mul] at hcomp
    exact hcomp.deriv
  have hSmAmp_split : ∀ s ∈ Icc (0 : ℝ) smax,
      hhatMidSmAmpS K4 c L1 α L s =
        ((F_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * h_odd (s ^ 2) : ℝ) : ℂ) := fun s hs => by
    have hs2K : s ^ 2 ∈ K_w := ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1 hs.2 2).trans hsmax2_le⟩
    have hY_Icc : s ^ 2 / τ₁ ^ 2 ∈ Icc (0 : ℝ) 3.5 :=
      ⟨div_nonneg (sq_nonneg s) (sq_nonneg τ₁), (div_le_iff₀ (sq_pos_of_pos hτ0)).mpr hs2K.2⟩
    -- Show `|fctInnerT c V (κs * s)| ≤ 2 * τ₁`
    have hT_bd : |fctInnerT c V (κs * s)| ≤ 2 * τ₁ := by
      rw [hT_eq_s s hs, hUV_eq_V (s ^ 2) hs2K]
      have hVY_le : V (s ^ 2 / τ₁ ^ 2) ≤ 1.071 := by
        have h1 := hg.hjets_V.2 0 (by norm_num) (s ^ 2 / τ₁ ^ 2) ⟨hY_Icc.1, by linarith only [hY_Icc.2]⟩
        simp only [iteratedDerivWithin_zero] at h1
        have h2 := abs_le.mp (h1.trans hg.hKV_small)
        linarith only [h2.2, tauStar_lt_107_rem]
      have hVY_nn : 0 ≤ V (s ^ 2 / τ₁ ^ 2) := (hg.hbd_V _ ⟨by linarith only [hY_Icc.1], by linarith only [hY_Icc.2]⟩).1
      rw [abs_of_nonneg (mul_nonneg hs.1 hVY_nn)]
      have h1 : s * V (s ^ 2 / τ₁ ^ 2) ≤ (1.8648 * τ₁) * 1.071 :=
        mul_le_mul (hs.2.trans hsmax_le_18648) hVY_le hVY_nn (by positivity)
      linarith only [h1, hτ0]
    -- Factor-by-factor identification
    have hexp_eq : Real.exp (hhatMidRho K4 c L α * (κs * s) ^ 2 / 4) = f_exp (s ^ 2) := by
      dsimp only [f_exp, κs]; rw [hUV0_eq]; unfold hhatMidRho
      congr 1
      have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
      have hc1 : c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
      calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / V 0 * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * s) ^ 2 / 4
          = ((2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
            (c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2) * s ^ 2 / (4 * V 0) := by ring
        _ = s ^ 2 / V 0 := by rw [h2, hc1]; ring
    have hRsm_eq : hhatMidRsm K4 c L α (κs * s) = f_Rsm (s ^ 2) := by
      dsimp only [f_Rsm]; unfold hhatMidRsm; dsimp only
      rw [hY_eq_s s, show concreteInnerVK .ce K4 (-1) c L α (s ^ 2 / τ₁ ^ 2) = U_V (s ^ 2) from (hUV_eq_V (s ^ 2) hs2K).symm,
        show concreteInnerVK .ce K4 (-1) c L α 0 = U_V 0 from hUV0_eq.symm]
    have hTd_eq : hhatMidTderivRatio K4 c L α (κs * s) = f_Td (s ^ 2) := by
      dsimp only [f_Td]; unfold hhatMidTderivRatio; dsimp only
      rw [hY_eq_s s, show concreteInnerVK .ce K4 (-1) c L α (s ^ 2 / τ₁ ^ 2) = U_V (s ^ 2) from (hUV_eq_V (s ^ 2) hs2K).symm,
        show concreteInnerVK .ce K4 (-1) c L α 0 = U_V 0 from hUV0_eq.symm, hderiv_UV (s ^ 2) hs2K]
      congr 1; ring
    have hAmp_s := hAmp_eq (fctInnerT c V (κs * s)) hT_bd
    rw [hT_eq_s s hs] at hAmp_s
    have hsqT : (s * U_V (s ^ 2)) ^ 2 = f_z (s ^ 2) := by dsimp only [f_z]; ring
    rw [hsqT] at hAmp_s
    unfold hhatMidSmAmpS hhatMidSmAmp; dsimp only
    change ((Real.exp (hhatMidRho K4 c L α * (κs * s) ^ 2 / 4) * hhatMidRsm K4 c L α (κs * s) *
      hhatMidTderivRatio K4 c L α (κs * s) : ℝ) : ℂ) * hhatSmoothAmp K4 c L1 α (fctInnerT c V (κs * s)) = _
    rw [hexp_eq, hRsm_eq, hTd_eq, hT_eq_s s hs, hAmp_s]
    dsimp only [F_ev, h_odd, P_ch]
    push_cast; ring
  -- 4. Boundary values `F_ev 0 = 1`, `F_ev ã = 1 + α₁ ã`, `h_odd ã = γ₁`
  have hF0 : F_ev 0 = 1 := by
    have h1 := hSmAmp_split 0 ⟨le_rfl, hsmax_pos.le⟩
    have h2 : hhatMidSmAmpS K4 c L1 α L 0 = 1 := by
      unfold hhatMidSmAmpS; rw [mul_zero]; exact hSm0 hc_z0 hV0_pos
    rw [h2] at h1
    have hre := congrArg Complex.re h1
    simpa using hre.symm
  have hsqa_mem : Real.sqrt ã ∈ Icc (0 : ℝ) smax := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h1 : Real.sqrt ã ≤ 1.6 * (0.62 * τ₁ ^ 2) ^ (1 / 2 : ℝ) := by
      have hL_le : L ≤ 0.62 * τ₁ ^ 2 := by
        have hδ_le : physDelta c ≤ π ^ 2 / 12 * τ₁ ^ 2 := by
          unfold physDelta; exact hankelEdgeM_le_sq hτ0.le
        have hpi_le : π ^ 2 < 9.9 := by have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith
        have h1 : L ≤ (3 / 4 : ℝ) * (π ^ 2 / 12 * τ₁ ^ 2) := by linarith only [hL_hi, hδ_le]
        nlinarith only [h1, hpi_le, sq_pos_of_pos hτ0]
      exact hg.hb_comp.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_trans (by positivity) hL_lo) hL_le (by norm_num)) (by norm_num))
    have h2 : (0.62 * τ₁ ^ 2) ^ (1 / 2 : ℝ) ≤ 0.8 * τ₁ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hτ0.le]
      have hsq : Real.sqrt 0.62 ≤ 0.8 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith only [hsq, hτ0]
    have h3 : 1.8 * τ₁ ≤ smax := by
      rw [hsmax_eq]
      have h2_lo : (0.62 : ℝ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
        by_contra hlt; push Not at hlt
        have hpow : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 < (0.62 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        have h3 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = 1 / 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h3] at hpow; norm_num at hpow
      nlinarith only [h2_lo, hτ0]
    nlinarith only [h1, h2, h3, hτ0]
  have hFa_hha : F_ev ã = 1 + α₁ * ã ∧ h_odd ã = γ₁ := by
    have h1 := hSmAmp_split (Real.sqrt ã) hsqa_mem
    rw [Real.sq_sqrt hã_pos.le] at h1
    have hu0_eq : κs * Real.sqrt ã = hhatMidSaddleU K4 c L α := by
      unfold hhatMidSaddleU winUhatK fctKappa
      dsimp only [κs, ã]
      rw [neg_mul, neg_neg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        Real.sqrt_eq_rpow (c ^ _), ← Real.rpow_mul hc0.le]
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]; norm_num
          _ = (2 : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) := by norm_num
      have hc1 : c ^ ((2 / 3 : ℝ) * (1 / 2 : ℝ)) = c ^ (1 / 3 : ℝ) := by norm_num
      rw [hc1]; linear_combination -Real.sqrt ã * c ^ (1 / 3 : ℝ) * h2
    have hsat := hhatMidSmAmp_at_saddleU (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hg.hv_pos
    dsimp only at hsat
    have hSm_at : hhatMidSmAmpS K4 c L1 α L (Real.sqrt ã) =
        1 + (α₁ : ℂ) * (ã : ℂ) + Complex.I * (γ₁ : ℂ) * (Real.sqrt ã : ℂ) := by
      change hhatMidSmAmp K4 c L1 α L (κs * Real.sqrt ã) = _
      rw [hu0_eq, hsat, ← hu0_eq]
      have hresc := hhatMidAlpha1_rescale (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hc0
      have hAκ : hhatMidCoeffA K4 c L1 α L * κs ^ 2 = α₁ := by
        rw [← hresc.1]; dsimp only [κs]
        have h2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
        have hc1 : c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
        calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * α₁ * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ)) ^ 2
            = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2) *
              (c ^ (-(2 / 3 : ℝ)) * (c ^ (1 / 3 : ℝ)) ^ 2) * α₁ := by ring
          _ = α₁ := by rw [h2, hc1, one_mul, one_mul]
      have hBκ : hhatMidCoeffB K4 c L1 α L * κs = γ₁ := by
        rw [← hresc.2]; dsimp only [κs]
        have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        have hc1 : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hc0]; norm_num
        calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * γ₁ * ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ))
            = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
              (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * γ₁ := by ring
          _ = γ₁ := by rw [h2, hc1, one_mul, one_mul]
      have hA' : ((hhatMidCoeffA K4 c L1 α L * κs ^ 2 : ℝ) : ℂ) = (α₁ : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hAκ
      have hB' : ((hhatMidCoeffB K4 c L1 α L * κs : ℝ) : ℂ) = (γ₁ : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hBκ
      have hsqC : ((Real.sqrt ã : ℝ) : ℂ) ^ 2 = (ã : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hã_pos.le]
      push_cast at hA' hB' ⊢
      linear_combination (ã : ℂ) * hA' + (hhatMidCoeffA K4 c L1 α L : ℂ) * (κs : ℂ) ^ 2 * hsqC +
        Complex.I * (Real.sqrt ã : ℂ) * hB'
    rw [hSm_at] at h1
    constructor
    · have hre := congrArg Complex.re h1
      simpa using hre.symm
    · have him := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, one_mul, zero_add] at him
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr hã_pos).ne' (by linarith only [him])
  -- 5. Globally `C^1` extended cutoff `χ_ext_s` with `|deriv χ_ext_s s| ≤ B_χ / s`
  obtain ⟨hb2_end, _, _, _, hb2_one⟩ := hB2 c hc_b2 V hg.hjets_V
  let s_star : ℝ := κs⁻¹ * fctUstar c
  let s_295 : ℝ := κs⁻¹ * (2.95 * c ^ ((1 : ℝ) / 12))
  have hκs_smax : κs * smax = fctUc c := by
    dsimp only [κs, smax]
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc1 : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * fctUc c)
        = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) * fctUc c := by ring
      _ = fctUc c := by rw [h2, hc1, one_mul, one_mul]
  have hs_star_pos : 0 < s_star := by dsimp only [s_star]; unfold fctUstar; positivity
  have hs_star_lt : s_star < s_295 := by
    dsimp only [s_star, s_295]; unfold fctUstar
    have hc12 : 0 < c ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hc0 _
    exact mul_lt_mul_of_pos_left (by nlinarith only [hc12]) (inv_pos.mpr hκs_pos)
  have hs_295_lt : s_295 < smax := by
    dsimp only [s_295]
    rw [inv_mul_lt_iff₀ hκs_pos, hκs_smax]; unfold fctUc
    have hc12 : 0 < c ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hc0 _
    nlinarith only [hc12]
  let χ_ext_s : ℝ → ℝ := fun s => if s ≤ 0 then 1 else if s < smax then fctInnerChi outerChiIn c V (κs * s) else 0
  have hχ_eq_inner : ∀ s ∈ Ioo (0 : ℝ) smax, χ_ext_s s = outerChiIn (s * U_V (s ^ 2) / τ₁) := fun s hs => by
    dsimp only [χ_ext_s]
    simp only [not_le_of_gt hs.1, ↓reduceIte, hs.2]
    unfold fctInnerChi fctTau1
    rw [hT_eq_s s (Ioo_subset_Icc_self hs)]
  have hχ_eq_one_on : ∀ s < s_star, χ_ext_s s = 1 := fun s hs => by
    dsimp only [χ_ext_s]
    split_ifs with h1 h2
    · rfl
    · push Not at h1
      have hu : κs * s ∈ Icc (0 : ℝ) (fctUstar c) := by
        refine ⟨(mul_pos hκs_pos h1).le, ?_⟩
        calc κs * s ≤ κs * s_star := mul_le_mul_of_nonneg_left hs.le hκs_pos.le
          _ = fctUstar c := mul_inv_cancel_left₀ hκs_pos.ne' _
      have h0 := hb2_one (κs * s) hu
      linarith only [h0]
    · linarith only [hs, hs_star_lt, hs_295_lt, h2]
  have hχ_eq_zero_on : ∀ s > s_295, χ_ext_s s = 0 := fun s hs => by
    dsimp only [χ_ext_s]
    split_ifs with h1 h2
    · linarith only [hs, hs_star_pos, hs_star_lt, h1]
    · have hu : κs * s ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c) := by
        refine ⟨?_, ?_⟩
        · calc 2.95 * c ^ ((1 : ℝ) / 12) = κs * s_295 := (mul_inv_cancel_left₀ hκs_pos.ne' _).symm
            _ ≤ κs * s := mul_le_mul_of_nonneg_left hs.le hκs_pos.le
        · rw [← hκs_smax]; exact mul_le_mul_of_nonneg_left h2.le hκs_pos.le
      exact hb2_end (κs * s) hu
    · rfl
  have hχ_inner_cd : ContDiffOn ℝ 1 (fun s : ℝ => outerChiIn (s * U_V (s ^ 2) / τ₁)) (Ioo (0 : ℝ) smax) := by
    have hUV_sq : ContDiffOn ℝ 1 (fun s : ℝ => U_V (s ^ 2)) (Ioo (0 : ℝ) smax) :=
      (hUV_jet.smooth.of_le (by norm_num)).comp (contDiffOn_id.pow 2) fun s hs =>
        hKU_w ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1.le hs.2.le 2).trans hsmax2_le⟩
    have harg : ContDiffOn ℝ 1 (fun s : ℝ => s * U_V (s ^ 2) / τ₁) (Ioo (0 : ℝ) smax) :=
      (contDiffOn_id.mul hUV_sq).div_const τ₁
    exact (outerChiIn_cutoff.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn harg
  have hχ_cd : ContDiffOn ℝ 1 χ_ext_s (Ioo (-(1 : ℝ)) (smax + 1)) := by
    refine (contDiff_iff_contDiffAt.mpr fun s => ?_).contDiffOn
    by_cases hs1 : s < s_star
    · exact contDiffAt_const.congr_of_eventuallyEq
        (by filter_upwards [isOpen_Iio.mem_nhds hs1] with t ht using hχ_eq_one_on t ht)
    · by_cases hs2 : s_295 < s
      · exact contDiffAt_const.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioi.mem_nhds hs2] with t ht using hχ_eq_zero_on t ht)
      · push Not at hs1 hs2
        have hmem : s ∈ Ioo (0 : ℝ) smax := ⟨lt_of_lt_of_le hs_star_pos hs1, lt_of_le_of_lt hs2 hs_295_lt⟩
        exact (hχ_inner_cd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht using hχ_eq_inner t ht)
  have hχ_end : χ_ext_s smax = 0 := hχ_eq_zero_on smax hs_295_lt
  have hχ_bd : ∀ s ∈ Icc (0 : ℝ) smax, |χ_ext_s s| ≤ 1 := fun s _ => by
    dsimp only [χ_ext_s]
    split_ifs
    · norm_num
    · have hm := outerChiIn_cutoff.mem (fctInnerT c V (κs * s) / fctTau1 c)
      unfold fctInnerChi; rw [abs_le]; constructor <;> linarith only [hm.1, hm.2]
    · norm_num
  have hχ_d : ∀ s ∈ Ioo (0 : ℝ) smax, |deriv χ_ext_s s| ≤ B_χ / s := fun s hs => by
    by_cases hlt : s < s_star
    · have hev : χ_ext_s =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht using hχ_eq_one_on t ht
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact div_nonneg hBχ_nn hs.1.le
    · push Not at hlt
      have hev : χ_ext_s =ᶠ[𝓝 s] fun t => outerChiIn (t * U_V (t ^ 2) / τ₁) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hχ_eq_inner t ht
      rw [hev.deriv_eq]
      have hs2K : s ^ 2 ∈ K_w := ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1.le hs.2.le 2).trans hsmax2_le⟩
      have hUV_hd : HasDerivAt U_V (deriv U_V (s ^ 2)) (s ^ 2) :=
        ((hUV_jet.smooth.contDiffAt (isOpen_Ioo.mem_nhds (hKU_w hs2K))).differentiableAt (by norm_num)).hasDerivAt
      have hsq_hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hUVsq_hd : HasDerivAt (fun t : ℝ => U_V (t ^ 2)) (deriv U_V (s ^ 2) * (2 * s)) s :=
        HasDerivAt.comp (h₂ := U_V) (h := fun t : ℝ => t ^ 2) s hUV_hd hsq_hd
      have harg_hd : HasDerivAt (fun t : ℝ => t * U_V (t ^ 2) / τ₁)
          ((U_V (s ^ 2) + 2 * s ^ 2 * deriv U_V (s ^ 2)) / τ₁) s := by
        have hp := ((hasDerivAt_id' s).mul hUVsq_hd).div_const τ₁
        exact hp.congr_deriv (by field_simp [hτ0.ne'])
      have hchi_hd : HasDerivAt outerChiIn (deriv outerChiIn (s * U_V (s ^ 2) / τ₁)) (s * U_V (s ^ 2) / τ₁) :=
        (outerChiIn_cutoff.smooth.differentiable (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) _).hasDerivAt
      have hcomp_hd : HasDerivAt (fun t : ℝ => outerChiIn (t * U_V (t ^ 2) / τ₁))
          (deriv outerChiIn (s * U_V (s ^ 2) / τ₁) * ((U_V (s ^ 2) + 2 * s ^ 2 * deriv U_V (s ^ 2)) / τ₁)) s :=
        HasDerivAt.comp (h₂ := outerChiIn) (h := fun t : ℝ => t * U_V (t ^ 2) / τ₁) s hchi_hd harg_hd
      rw [hcomp_hd.deriv, abs_mul, abs_div, abs_of_pos hτ0]
      have hchi'_le : |deriv outerChiIn (s * U_V (s ^ 2) / τ₁)| ≤ M_chi' := by
        have h1 := hMchi' 1 (by norm_num) (s * U_V (s ^ 2) / τ₁)
        rw [norm_iteratedFDeriv_one] at h1
        rw [← Real.norm_eq_abs]
        change ‖fderiv ℝ outerChiIn (s * U_V (s ^ 2) / τ₁) (1 : ℝ)‖ ≤ M_chi'
        exact ((fderiv ℝ outerChiIn _).le_opNorm (1 : ℝ)).trans (by simpa using h1)
      have hnum_le : |U_V (s ^ 2) + 2 * s ^ 2 * deriv U_V (s ^ 2)| ≤ 2 * C_ch := by
        have hTd0 : |f_Td (s ^ 2)| ≤ C_ch := hTd_jet.b0 (s ^ 2) hs2K
        dsimp only [f_Td] at hTd0
        have hUV0_pos : 0 < U_V 0 := by rw [hUV0_eq]; exact hV0_pos
        have hUV0_le2 : U_V 0 ≤ 2 := by rw [hUV0_eq]; linarith only [hg.hV0_hi]
        rw [abs_div, abs_of_pos hUV0_pos, div_le_iff₀ hUV0_pos] at hTd0
        calc |U_V (s ^ 2) + 2 * s ^ 2 * deriv U_V (s ^ 2)| ≤ C_ch * U_V 0 := hTd0
          _ ≤ C_ch * 2 := mul_le_mul_of_nonneg_left hUV0_le2 hCch0
          _ = 2 * C_ch := mul_comm _ _
      have hs_inv : 1 / τ₁ ≤ 2 / s := by
        rw [div_le_div_iff₀ hτ0 hs.1]; linarith only [hs.2, hsmax_le_2τ]
      calc |deriv outerChiIn (s * U_V (s ^ 2) / τ₁)| * (|U_V (s ^ 2) + 2 * s ^ 2 * deriv U_V (s ^ 2)| / τ₁)
          ≤ M_chi' * ((2 * C_ch) / τ₁) :=
            mul_le_mul hchi'_le (div_le_div_of_nonneg_right hnum_le hτ0.le) (by positivity) hMchi'_nn
        _ = (2 * M_chi' * C_ch) * (1 / τ₁) := by ring
        _ ≤ (2 * M_chi' * C_ch) * (2 / s) := mul_le_mul_of_nonneg_left hs_inv (by positivity)
        _ = B_χ / s := by dsimp only [B_χ]; ring
  -- 6. Apply `hhatMidDivRem_eq_s_var` and `hhatMid_divRem_one_ibp`
  have hchvar := hhatMidDivRem_eq_s_var (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hc0 hV0_pos
  dsimp only at hchvar
  have hLHS_eq :
      hhatMidPrefac K4 c L α *
        (∫ u in Ioo (0 : ℝ) (fctUc c),
          ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer (hhatMidRho K4 c L α) u *
            Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ))) *
            (hhatMidSmAmp K4 c L1 α L u -
              (1 + (hhatMidCoeffA K4 c L1 α L : ℂ) * (u : ℂ) ^ 2 +
                Complex.I * (hhatMidCoeffB K4 c L1 α L : ℂ) * (u : ℂ)))).re =
      (((hhatMidPrefac K4 c L α : ℝ) : ℂ) *
        (∫ u in Ioo (0 : ℝ) (fctUc c),
          ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * hhatKer (hhatMidRho K4 c L α) u *
            Complex.exp (-(Complex.I * ((winUhatK .ce K4 (-1) c α L * u + u ^ 3 / 12 : ℝ) : ℂ))) *
            (hhatMidSmAmp K4 c L1 α L u -
              (1 + (hhatMidCoeffA K4 c L1 α L : ℂ) * (u : ℂ) ^ 2 +
                Complex.I * (hhatMidCoeffB K4 c L1 α L : ℂ) * (u : ℂ))))).re := by
    simp [Complex.mul_re]
  dsimp only
  rw [hLHS_eq, hchvar]
  have hint_congr :
      (∫ s in Ioo (0 : ℝ) smax,
        ((fctInnerChi outerChiIn c V (κs * s) : ℝ) : ℂ) *
        (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
        (hhatMidSmAmpS K4 c L1 α L s -
          (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ)))) =
      ∫ s in Ioo (0 : ℝ) smax,
        ((χ_ext_s s : ℝ) : ℂ) *
        (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
        (((F_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * h_odd (s ^ 2) : ℝ) : ℂ) -
          (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hχs : fctInnerChi outerChiIn c V (κs * s) = χ_ext_s s := by
      dsimp only [χ_ext_s]; simp only [not_le_of_gt hs.1, ↓reduceIte, hs.2]
    rw [hχs, hSmAmp_split s (Ioo_subset_Icc_self hs)]
  rw [hint_congr]
  have hibp := hhatMid_divRem_one_ibp
    (c := c) (ε₀ := ε₀) (smax := smax) (ã := ã) (α₁ := α₁) (γ₁ := γ₁) (B_χ := B_χ)
    (R := 3.5 * τ₁ ^ 2) (lo := -(0.1 * τ₁ ^ 2)) (hi := 3.6 * τ₁ ^ 2)
    (M2 := C_tot / τ₁) (M3 := C_tot / τ₁ ^ 3) (N1 := C_tot) (N2 := C_tot / τ₁)
    hc0 hε0_pos hcε hsmax_pos hsmax_le1 hã_pos hã_le hsmax2_le hKU_w
    hBχ_nn (by positivity) (by positivity) hCtot_nn (by positivity)
    hχ_cd hχ_end hχ_bd hχ_d
    hFev_jet.smooth hF0 hFa_hha.1 hFev_jet.b2 hFev_jet.b3
    (hhod_jet.smooth.of_le (by norm_num)) hFa_hha.2 hhod_jet.b1 hhod_jet.b2
  -- Bound the bracket by `30 * C_tot * τ₁^{1/2}`
  have hbrack :
      C_tot / τ₁ * smax ^ (3 / 2 : ℝ) + C_tot / τ₁ ^ 3 * smax ^ (7 / 2 : ℝ) +
        C_tot * smax ^ (1 / 2 : ℝ) + C_tot / τ₁ * smax ^ (5 / 2 : ℝ) ≤
      30 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by
    have hp_le : ∀ {p : ℝ}, 0 ≤ p → smax ^ p ≤ (2 : ℝ) ^ p * τ₁ ^ p := fun {p} hp => by
      calc smax ^ p ≤ (2 * τ₁) ^ p := Real.rpow_le_rpow hsmax_pos.le hsmax_le_2τ hp
        _ = (2 : ℝ) ^ p * τ₁ ^ p := Real.mul_rpow (by norm_num) hτ0.le
    have ht1 : C_tot / τ₁ * smax ^ (3 / 2 : ℝ) ≤ 4 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by
      have h1 := hp_le (p := 3 / 2) (by norm_num)
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num)
      have h3 : τ₁ ^ (3 / 2 : ℝ) / τ₁ = τ₁ ^ (1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hτ0]; norm_num
      calc C_tot / τ₁ * smax ^ (3 / 2 : ℝ)
          ≤ C_tot / τ₁ * ((2 : ℝ) ^ (3 / 2 : ℝ) * τ₁ ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * C_tot * (τ₁ ^ (3 / 2 : ℝ) / τ₁) := by ring
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * C_tot * τ₁ ^ (1 / 2 : ℝ) := by rw [h3]
        _ ≤ 4 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by gcongr
    have ht2 : C_tot / τ₁ ^ 3 * smax ^ (7 / 2 : ℝ) ≤ 16 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by
      have h1 := hp_le (p := 7 / 2) (by norm_num)
      have h2 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (7 / 2 : ℝ) ≤ 4)).trans_eq (by norm_num)
      have h3 : τ₁ ^ (7 / 2 : ℝ) / τ₁ ^ 3 = τ₁ ^ (1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast τ₁ 3, ← Real.rpow_neg hτ0.le, ← Real.rpow_add hτ0]; norm_num
      calc C_tot / τ₁ ^ 3 * smax ^ (7 / 2 : ℝ)
          ≤ C_tot / τ₁ ^ 3 * ((2 : ℝ) ^ (7 / 2 : ℝ) * τ₁ ^ (7 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ (7 / 2 : ℝ) * C_tot * (τ₁ ^ (7 / 2 : ℝ) / τ₁ ^ 3) := by ring
        _ = (2 : ℝ) ^ (7 / 2 : ℝ) * C_tot * τ₁ ^ (1 / 2 : ℝ) := by rw [h3]
        _ ≤ 16 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by gcongr
    have ht3 : C_tot * smax ^ (1 / 2 : ℝ) ≤ 2 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by
      have h1 := hp_le (p := 1 / 2) (by norm_num)
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      calc C_tot * smax ^ (1 / 2 : ℝ)
          ≤ C_tot * ((2 : ℝ) ^ (1 / 2 : ℝ) * τ₁ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 hCtot_nn
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * C_tot * τ₁ ^ (1 / 2 : ℝ) := by ring
        _ ≤ 2 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by gcongr
    have ht4 : C_tot / τ₁ * smax ^ (5 / 2 : ℝ) ≤ 8 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by
      have h1 := hp_le (p := 5 / 2) (by norm_num)
      have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 3)).trans_eq (by norm_num)
      have h3 : τ₁ ^ (5 / 2 : ℝ) / τ₁ ≤ τ₁ ^ (1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hτ0]
        exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
      calc C_tot / τ₁ * smax ^ (5 / 2 : ℝ)
          ≤ C_tot / τ₁ * ((2 : ℝ) ^ (5 / 2 : ℝ) * τ₁ ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ (5 / 2 : ℝ) * C_tot * (τ₁ ^ (5 / 2 : ℝ) / τ₁) := by ring
        _ ≤ (2 : ℝ) ^ (5 / 2 : ℝ) * C_tot * τ₁ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 8 * C_tot * τ₁ ^ (1 / 2 : ℝ) := by gcongr
    linarith only [ht1, ht2, ht3, ht4]
  -- Combine prefactor and exponent `c^{-1/2} * c^{-1} * τ₁^{1/2} = c^{-13/8}`
  have hsqV0 : Real.sqrt (V 0) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hg.hV0_hi]
  have hc_exp138 : c ^ (-(1 / 2 : ℝ)) * c⁻¹ * τ₁ ^ (1 / 2 : ℝ) = c ^ (-(13 / 8 : ℝ)) := by
    dsimp only [τ₁]
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0, ← Real.rpow_add hc0]
    norm_num
  have hpref_nn : 0 ≤ (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) := by
    have := Real.pi_pos; positivity
  set I_s : ℂ := ∫ s in Ioo (0 : ℝ) smax,
    ((χ_ext_s s : ℝ) : ℂ) *
    (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
    Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
    (((F_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * h_odd (s ^ 2) : ℝ) : ℂ) -
      (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ)))
  calc |((((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) : ℝ) : ℂ) * I_s).re|
      ≤ ‖((((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) : ℝ) : ℂ) * I_s)‖ :=
        Complex.abs_re_le_norm _
    _ = ((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0)) * ‖I_s‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpref_nn]
    _ ≤ ((π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * 2) *
          ((2 * (B_χ + 4)) * c⁻¹ * (30 * C_tot * τ₁ ^ (1 / 2 : ℝ))) := by
        have h1 : (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (V 0) ≤
            (π / 4 * |uctCAi|) * c ^ (-(1 / 2 : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hsqV0 (by have := Real.pi_pos; positivity)
        have h2 : ‖I_s‖ ≤ (2 * (B_χ + 4)) * c⁻¹ * (30 * C_tot * τ₁ ^ (1 / 2 : ℝ)) :=
          hibp.trans (mul_le_mul_of_nonneg_left hbrack (by positivity))
        exact mul_le_mul h1 h2 (norm_nonneg _) (by have := Real.pi_pos; positivity)
    _ = C_rem * (c ^ (-(1 / 2 : ℝ)) * c⁻¹ * τ₁ ^ (1 / 2 : ℝ)) := by dsimp only [C_rem]; ring
    _ = C_rem * c ^ (-(13 / 8 : ℝ)) := by rw [hc_exp138]

/-! ### 4. Unconditional `ĥ` middle-band theorem `FctHhatMidStmt` -/

/-- **Unconditional `ĥ` middle-band theorem (`FctHhatMidStmt h`) for the Cohn–Elkies datum**:
for every `S_w > 0`, there exist `c_* > 0`, `C ≥ 0`, and `c₀ ≥ 60` such that
`Re h_norm^{ĥ,warp}(L) ≥ c_* c⁻¹ √L - C c^{-13/8}` on `π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L` for all `c ≥ c₀`. -/
theorem fctHhatMid_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    FctHhatMidStmt h :=
  fctHhatMid_of_remainders hK4 h (hhatMid_cutoff_tail hK4 h) (hhatMid_div_rem hK4 h)

/-- info: 'FormalResearch.SignUncertainty.hhatMid_div_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_div_rem

/-- info: 'FormalResearch.SignUncertainty.fctHhatMid_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctHhatMid_ce

end FormalResearch.SignUncertainty
