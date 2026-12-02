/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidCoeffN
public import FormalResearch.SignUncertainty.FctWarpMidTheta
public import FormalResearch.SignUncertainty.FctWarpMidTau0
public import FormalResearch.SignUncertainty.FctWarpMidKill
public import FormalResearch.SignUncertainty.CtBinetComplex

/-!
# Middle band: the saddle value `winMuMix(2√v)` as `e^s z` with explicit control (`fct:warp-mid`)

`mid_rho_decomp` writes `ρ₊ = winMuMix K₄ ε c L₁ L α (2√v)` as `ρ₊ = e^s z` and proves

* `|s + K₄ τ₀⁴| ≤ (A_free + K₄/16) τ₀⁴ + C_E c^{-2/3} L` (`A_free` independent of `K₄`; the curvature
  cancellation `v₁ + log J = O(secondary)` of `mid_v1_logJ_cancel`, `K₄`-free secondary part
  `16 C_{b1}/m₀`),
* `‖z - 1‖ ≤ C_E c^{-2/3} L`,

together with `τ₀ ≍ √L`, `K₄ τ₀⁴ ≤ 1/16`, `C_E c^{-2/3} L ≤ 1/16`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
  FormalResearch.SignUncertainty.CtOuter FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

/-- Kind-indexed `fct:warp-mid` (curvature cancellation, `fct:comp-D`/`fct:th-inner`): decomposition
of the saddle value `winMuMixK kind (2√v) = e^s z` with
`|s + K₄ τ₀⁴| ≤ (A_free + K₄/16) τ₀⁴ + C_E c^{-2/3} L` (`A_free` independent of `K₄`) and
`‖z - 1‖ ≤ C_E c^{-2/3} L`, on the middle band `L ∈ [S_w c^{-2/3}, 3δ_L]`. -/
theorem mid_rho_decompK (kind : StripKernelChoice) [KernelBandFacts kind] :
    ∃ A_free : ℝ, 0 ≤ A_free ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmtK kind K4) {Sw : ℝ},
      900 ≤ Sw → ∃ C_E c₁ : ℝ, 0 ≤ C_E ∧ 15000 ≤ c₁ ∧ ∀ {ε c L : ℝ}, kindEps kind ε →
        c₁ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
        MidBandGeomK kind h ε c L Sw ∧
        (let α := fctWarpAlphaK kind h ε c
         let L1 := fctWarpL1K kind h ε c
         let S := concreteBoxSK kind K4 ε c
         let τ₀ := concreteTau0 ε c S (L, α)
         let v := -winUhatK kind K4 ε c α L
         ∃ (s : ℝ) (z : ℂ), winMuMixK kind K4 ε c L1 L α (2 * Real.sqrt v) = ((Real.exp s : ℝ) : ℂ) * z ∧
           |s + K4 * τ₀ ^ 4| ≤ (A_free + K4 / 16) * τ₀ ^ 4 + C_E * (c ^ (-(2 / 3 : ℝ)) * L) ∧
           ‖z - 1‖ ≤ C_E * (c ^ (-(2 / 3 : ℝ)) * L) ∧
           (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧ τ₀ ≤ 2 * L ^ (1 / 2 : ℝ) ∧
           K4 * τ₀ ^ 4 ≤ 1 / 16 ∧ C_E * (c ^ (-(2 / 3 : ℝ)) * L) ≤ 1 / 16) := by
  obtain ⟨Cb0, Cm0, Ca, Cb1, Cm1, hCb0, hCm0, hCa, hCb1, hCm1, hθd⟩ := mid_theta_dataK kind
  obtain ⟨m0Q, BQ, hm0Q, _, hmQ⟩ := FctSym.mQ_bounds
  obtain ⟨m0D, hm0D, hmD⟩ := FctSym.mD_ge
  obtain ⟨B_s, hBs0, hBs⟩ := mid_outerTheta_small
  obtain ⟨Cθ, hCθ0, hθcurv⟩ := mid_outerTheta_curv_le
  obtain ⟨Cw, c_w, hCw0, hkill⟩ := mid_killfactor_boundK kind
  set m0 : ℝ := min m0Q m0D with hm0def
  have hm0 : 0 < m0 := lt_min hm0Q hm0D
  set Bθ : ℝ := B_s / m0 with hBθdef
  have hBθ0 : 0 ≤ Bθ := by positivity
  refine ⟨16 * Cb1 / m0, by positivity, fun {K4} hK4 h {Sw} hSw => ?_⟩
  obtain ⟨c_mg, hc_mg, hmg⟩ := mid_band_geom_propsK kind hK4 h hSw
  obtain ⟨Cz, c_zw, hzw⟩ := fctWarpZeroK_of_solve kind h
  -- `c`-large conditions
  set Pmax : ℝ := Cb0 + K4 * Cm0 + Cb1 + K4 * Cm1 + Ca with hPmax
  set Ks : ℝ := (16 / m0) * (K4 * Cm1 + Ca) + 16384 * Pmax ^ 2 / m0 ^ 2 with hKs
  set C_E : ℝ := 2 * Cθ + 4 * Bθ ^ 2 + 4 * |Cz| + 4 + 7 * Cw with hCE
  have hK40 : 0 ≤ K4 := by linarith only [hK4]
  have hPmax0 : 0 ≤ Pmax := by positivity
  have hKs0 : 0 ≤ Ks := by positivity
  have hCE0 : 0 ≤ C_E := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, (15000 : ℝ) ≤ c ∧ c_mg ≤ c ∧ c_zw ≤ c ∧ c_w ≤ c ∧
      256 * K4 * c ^ (-1 : ℝ) ≤ 1 ∧ (Bθ + 256 * Pmax / m0) * c ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 ∧
      Ks * c ^ (-(1 / 4 : ℝ)) ≤ K4 / 16 ∧ C_E * 2.468 * c ^ (-(7 / 6 : ℝ)) ≤ 1 / 16 ∧
      Cw * 2.468 ^ 3 * c ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
        (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))))))) 
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (256 * K4)
        |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul
        (Bθ + 256 * Pmax / m0) |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul Ks
        |>.eventually (Iic_mem_nhds (by linarith only [hK4]))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 6)).const_mul
        (C_E * 2.468) |>.eventually (Iic_mem_nhds (by norm_num))
    · simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
        (Cw * 2.468 ^ 3) |>.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨c₂, hc₂⟩ := eventually_atTop.mp hev
  refine ⟨C_E, max c₂ 15000, hCE0, le_max_right _ _, ?_⟩
  intro ε c L hε hc hLlo hLhi
  obtain ⟨hc15, hcmg, hczw, hcw, h3, h4, h5, h6, h7⟩ := hc₂ c (le_trans (le_max_left _ _) hc)
  have hg := hmg hε hcmg hLlo hLhi
  refine ⟨hg, ?_⟩
  dsimp only
  have hjac := mid_saddle_jac_eqK kind hK4 hε h hg
  dsimp only at hjac
  obtain ⟨⟨hu0_pos, hu0_uc⟩, hu0_21, hchi, hYu0, hTu0, hLth_pos, hΦ2_pos, hcrit, hΦ2_eq, hJ_eq⟩ := hjac
  have hτ16 : c ^ (-(1 / 4 : ℝ)) ≤ 1 / 16 := by
    have := (fct_comp_D_part1 kind).choose_spec.2.1
    linarith only [hg.hτD, this]
  have hτ0c := mid_tau0_compK kind hK4 hε h hg hτ16
  dsimp only at hτ0c
  obtain ⟨hτ0_pos, hτ0_18, hτ0_loL, hτ0_hiL⟩ := hτ0c
  set α := fctWarpAlphaK kind h ε c with hαdef
  set S := concreteBoxSK kind K4 ε c with hSdef
  set τ₀ := concreteTau0 ε c S (L, α) with hτ₀def
  set v := -winUhatK kind K4 ε c α L with hvdef
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hc0 : 0 < c := hg.hc0
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτ16]
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have h4 : τ₁ ^ 4 = c⁻¹ := by
      rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
    rw [h4]; field_simp
  have hτ₁sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hα_τ1 : |α| ≤ τ₁ ^ 2 := by rw [hτ₁sq]; exact hg.hα
  have hτ0_2τ1 : τ₀ ≤ 2 * τ₁ := by
    have hT_le : fctInnerT c (concreteInnerVK kind K4 ε c L α) (2 * Real.sqrt v) ≤ 1.84 * c ^ (-(1 / 4 : ℝ)) :=
      hg.hT_cut (2 * Real.sqrt v) ⟨hu0_pos.le, hu0_21⟩
    rw [hTu0] at hT_le
    linarith only [hT_le, hτ₁0, hτ₁def]
  obtain ⟨⟨hu1, hu2⟩, ⟨hw1, hw2⟩, hv1⟩ :=
    hθd hK4 hc0 hτ₁0 hg.hτD hcτ hα_τ1 hτ0_pos hτ0_2τ1
  obtain ⟨hθ1, hθ2⟩ := hBs (kindEps_disj kind hε) hτ0_pos hτ0_18
  have hMpos := uctM_pos hτ0_pos
  have hM'pos := uctMderiv_pos hτ0_pos
  have hM : m0 * τ₀ ^ 2 ≤ uctM τ₀ := by
    rw [uctM_eq_sq_mul_mQ hτ0_pos]
    have h1 := (hmQ τ₀ ⟨hτ0_pos.le, hτ0_18⟩).1
    have h2 : m0 ≤ mQ τ₀ := (min_le_left _ _).trans h1
    nlinarith only [h2, sq_nonneg τ₀]
  have hM' : m0 * τ₀ ≤ uctMderiv τ₀ := by
    rw [uctMderiv_eq_mul_mD hτ0_pos (by linarith only [hτ0_18])]
    have h1 := hmD τ₀ ⟨hτ0_pos, hτ0_18⟩
    have h2 : m0 ≤ mD τ₀ := (min_le_right _ _).trans h1
    nlinarith only [h2, hτ0_pos]
  have hp1 : |deriv (outerTheta ε) τ₀ - ctTheta1 ε| ≤ Bθ * uctM τ₀ := by
    refine hθ1.trans ?_
    have : B_s * τ₀ ^ 2 = Bθ * (m0 * τ₀ ^ 2) := by rw [hBθdef]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hM hBθ0
  have hp2 : |iteratedDeriv 2 (outerTheta ε) τ₀| ≤ Bθ * uctMderiv τ₀ := by
    refine hθ2.trans ?_
    have : B_s * τ₀ = Bθ * (m0 * τ₀) := by rw [hBθdef]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hM' hBθ0
  have hcurv := hθcurv (kindEps_disj kind hε) hτ0_pos hτ0_18
  have hCb0' := hCb0
  -- `X ≤ 1/2`
  have hτ₁3 : τ₁ ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hXle : Bθ / c + ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 +
        (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9) * τ₀ ^ 8 / (c * m0) ≤ 1 / 2 := by
    have h1 := mid_X_le hτ₁0 hτ₁1 hc0 hcτ hτ0_pos hτ0_2τ1 hm0 hBθ0 hCb0 hCm0 hCa hCb1 hCm1 hK40 hα_τ1
    have h2 : Bθ * τ₁ ^ 4 ≤ Bθ * τ₁ ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)) hBθ0
    have h3' : (Bθ + 256 * Pmax / m0) * τ₁ ^ 3 ≤ 1 / 2 := by rw [hτ₁3]; exact h4
    have e : Bθ * τ₁ ^ 3 + 256 * Pmax * τ₁ ^ 3 / m0 = (Bθ + 256 * Pmax / m0) * τ₁ ^ 3 := by ring
    linarith only [h1, h2, h3', e]
  have hcancel := mid_v1_logJ_cancel (c := c) (τ := τ₀) (M := uctM τ₀) (M' := uctMderiv τ₀)
    (m0 := m0) (Bθ := Bθ) (Cθ := Cθ)
    (P0 := (Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9)
    (W := (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9)
    (p1 := deriv (outerTheta ε) τ₀ - ctTheta1 ε) (p2 := iteratedDeriv 2 (outerTheta ε) τ₀)
    (u1 := deriv (fctThetaD (v0 kind K4 τ₁)) τ₀)
    (u2 := iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ₀)
    (w1 := deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ -
      deriv (fctThetaD (v0 kind K4 τ₁)) τ₀)
    (w2 := iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ -
      iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ₀)
    hc0 hτ0_pos hm0 hM hM' hp1 hp2 hcurv hu1 hu2 hw1 hw2 (by positivity) (by positivity) hXle
  -- the Jacobian factor
  set Jv : ℝ := Jfun S.V fctH (τ₁ ^ 2) ((concreteEll1 ε c L, (1 : ℝ), α), fctInnerY c (2 * Real.sqrt v))
    with hJvdef
  have hJpos : 0 < Jv := by
    rw [hJ_eq]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hLth_pos hMpos))
      (Real.sqrt_pos.mpr (div_pos hM'pos hΦ2_pos))
  have hJ' : Jv = Real.sqrt ((uctM τ₀ + c⁻¹ * ((deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
        (deriv (fctThetaD (v0 kind K4 τ₁)) τ₀ +
          (deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ -
            deriv (fctThetaD (v0 kind K4 τ₁)) τ₀)))) / uctM τ₀) *
      Real.sqrt (uctMderiv τ₀ / (uctMderiv τ₀ + c⁻¹ * (iteratedDeriv 2 (outerTheta ε) τ₀ -
        (iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ₀ +
          (iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ -
            iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ₀))))) := by
    rw [hJ_eq, hcrit, hΦ2_eq]
    have hA : uctM τ₀ + c⁻¹ * (deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
          c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ =
        uctM τ₀ + c⁻¹ * ((deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
          (deriv (fctThetaD (v0 kind K4 τ₁)) τ₀ +
            (deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ -
              deriv (fctThetaD (v0 kind K4 τ₁)) τ₀))) := by ring
    have hB : uctMderiv τ₀ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ₀ -
          c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ =
        uctMderiv τ₀ + c⁻¹ * (iteratedDeriv 2 (outerTheta ε) τ₀ -
          (iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ₀ +
            (iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ -
              iteratedDeriv 2 (fctThetaD (v0 kind K4 τ₁)) τ₀))) := by ring
    rw [hA, hB]
  have hcancel' : |v1 kind K4 c τ₁ τ₀ + Real.log Jv| ≤
      Cθ * τ₀ ^ 2 / (2 * c) +
        ((Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9) * τ₀ ^ 8 / (c * m0) +
        2 * (Bθ / c + ((Cb0 + K4 * Cm0 * τ₁ ^ 2) / τ₁ ^ 9 +
          (Cb1 * τ₁ + K4 * Cm1 * τ₁ ^ 3 + Ca * |α|) / τ₁ ^ 9) * τ₀ ^ 8 / (c * m0)) ^ 2 := by
    rw [hv1, hJ']; exact hcancel
  set Bc : ℂ := binetDiff c (Complex.I * (τ₀ : ℂ)) with hBc
  have hBcn : ‖Bc‖ ≤ 4 * τ₀ / c := by
    have hζ : ‖Complex.I * (τ₀ : ℂ)‖ = τ₀ := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0_pos, one_mul]
    have := BinetDecay.norm_binetDiff_complex_le hc0 (ζ := Complex.I * (τ₀ : ℂ)) (by
      rw [hζ]; linarith only [hτ0_18])
    rw [hζ] at this
    exact this
  set v1v : ℝ := v1 kind K4 c τ₁ τ₀ with hv1v
  set wK : ℂ := (1 : ℂ) - ((fctWarpL1K kind h ε c : ℝ) : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) τ₀
    with hwK
  have hρ : winMuMixK kind K4 ε c (fctWarpL1K kind h ε c) L α (2 * Real.sqrt v) =
      (Jv : ℂ) * Complex.exp (-((K4 * τ₀ ^ 4 : ℝ) : ℂ) + (v1v : ℂ) + ((α * τ₀ ^ 2 : ℝ) : ℂ) + Bc) *
        wK := by
    unfold winMuMixK
    dsimp only
    rw [hTu0]
  have hk : ‖((fctWarpL1K kind h ε c : ℝ) : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ)))
      (fctInnerT c (concreteInnerVK kind K4 ε c L α) (2 * Real.sqrt v))‖ ≤ Cw * L ^ 3 :=
    hkill hK4 h hSw hε hcw hg
  rw [hTu0] at hk
  have hwK1 : ‖wK - 1‖ ≤ Cw * L ^ 3 := by
    have : wK - 1 = -(((fctWarpL1K kind h ε c : ℝ) : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) τ₀) := by
      rw [hwK]; ring
    rw [this, norm_neg]; exact hk
  -- band numerics
  set r : ℝ := c ^ (-(1 / 3 : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hc0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hr2 : r ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hr3 : r ^ 3 = c⁻¹ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
  have hL900 : 900 * r ^ 2 ≤ L := by
    have h1 := hg.hL_Sw
    rw [hr2]
    have : 900 * c ^ (-(2 / 3 : ℝ)) ≤ Sw * c ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hSw (Real.rpow_nonneg hc0.le _)
    linarith only [this, h1]
  obtain ⟨hn1, hn2⟩ := mid_band_numeric hr0 hr1 hL900
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL900
  have hsqrtL : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  have hτ0_sq : τ₀ ^ 2 ≤ 4 * L := by
    have h1 : τ₀ ≤ 2 * Real.sqrt L := by rw [← hsqrtL]; exact hτ0_hiL
    have h2 := pow_le_pow_left₀ hτ0_pos.le h1 2
    have h3 : (2 * Real.sqrt L) ^ 2 = 4 * L := by
      rw [mul_pow, Real.sq_sqrt hL0.le]; ring
    linarith only [h2, h3]
  have hq : c ^ (-(2 / 3 : ℝ)) = r ^ 2 := hr2.symm
  have hc_inv_le : c⁻¹ ≤ r ^ 2 := by
    rw [← hr3]; exact pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
  -- `4 τ₀ / c ≤ (8/30) r² L`
  have hbinet : 4 * τ₀ / c ≤ 8 / 30 * (r ^ 2 * L) := by
    have h1 : τ₀ ≤ 2 * Real.sqrt L := by rw [← hsqrtL]; exact hτ0_hiL
    have e : 4 * τ₀ / c = 4 * τ₀ * c⁻¹ := by rw [div_eq_mul_inv]
    rw [e, ← hr3]
    have h2 : 4 * τ₀ * r ^ 3 ≤ 8 * (Real.sqrt L * r ^ 3) := by
      have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le 3)
      nlinarith only [this]
    nlinarith only [h2, hn1]
  have hFnum := mid_F_numeric (K4 := K4) (α := α) (L := L) hτ₁0 hτ₁1 hc0 hcτ hτ0_pos hτ0_2τ1
    hτ0_sq hm0 hCθ0 hBθ0 hCb0 hCm0 hCa hCb1 hCm1 hK40 hα_τ1
  have hFnum' : _ ≤ (16 * Cb1 / m0 + τ₁ * Ks) * τ₀ ^ 4 + 2 * Cθ * L * τ₁ ^ 4 + 4 * Bθ ^ 2 * τ₁ ^ 8 :=
    hFnum
  have hKs' : τ₁ * Ks ≤ K4 / 16 := by rw [mul_comm]; exact h5
  have hτ₁4 : τ₁ ^ 4 = c⁻¹ := by
    have := hcτ
    field_simp at this ⊢; linarith only [this]
  have hτ₁8 : τ₁ ^ 8 = r ^ 6 := by
    have : τ₁ ^ 8 = (τ₁ ^ 4) ^ 2 := by ring
    rw [this, hτ₁4, ← hr3]; ring
  have hαz : |α| ≤ Cz * r ^ 2 := by rw [hr2]; exact (hzw ε c hε hczw).2
  have hCz0 : Cz ≤ |Cz| := le_abs_self Cz
  have hr2L : 0 ≤ r ^ 2 * L := by positivity
  have hBcre : |Bc.re| ≤ 8 / 30 * (r ^ 2 * L) :=
    (Complex.abs_re_le_norm Bc).trans (hBcn.trans hbinet)
  have hBcim : |Bc.im| ≤ 8 / 30 * (r ^ 2 * L) :=
    (Complex.abs_im_le_norm Bc).trans (hBcn.trans hbinet)
  have hLub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) := hg.hL_ub
  have hc12 : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
  have hL2 : L ^ 2 ≤ 2.468 ^ 2 * c⁻¹ := by
    have := pow_le_pow_left₀ hL0.le hLub 2
    rw [mul_pow, hc12] at this; exact this
  have hL3 : L ^ 3 ≤ 6.1 * (r ^ 2 * L) := by
    have h1 : L ^ 3 = L * L ^ 2 := by ring
    have h2 : L * L ^ 2 ≤ L * (2.468 ^ 2 * c⁻¹) := mul_le_mul_of_nonneg_left hL2 hL0.le
    have h3' : 2.468 ^ 2 * c⁻¹ ≤ 6.1 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left hc_inv_le (by norm_num : (0 : ℝ) ≤ 2.468 ^ 2)
      nlinarith only [this, sq_nonneg r]
    nlinarith only [h1, h2, h3', hL0, mul_le_mul_of_nonneg_left h3' hL0.le]
  have hω1 : Cw * L ^ 3 ≤ 1 := by
    have h1 : L ^ 3 ≤ (2.468 * c ^ (-(1 / 2 : ℝ))) ^ 3 := pow_le_pow_left₀ hL0.le hLub 3
    have h2 : (c ^ (-(1 / 2 : ℝ))) ^ 3 = c ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [mul_pow, h2] at h1
    have := mul_le_mul_of_nonneg_left h1 hCw0
    nlinarith only [this, h7]
  refine ⟨Real.log Jv + (-(K4 * τ₀ ^ 4) + v1v + α * τ₀ ^ 2 + Bc.re),
    Complex.exp (((Bc.im : ℝ) : ℂ) * Complex.I) * wK, ?_, ?_, ?_, hτ0_loL, hτ0_hiL, ?_, ?_⟩
  · rw [hρ]
    have hexp : Real.exp (Real.log Jv + (-(K4 * τ₀ ^ 4) + v1v + α * τ₀ ^ 2 + Bc.re)) =
        Jv * Real.exp (-(K4 * τ₀ ^ 4) + v1v + α * τ₀ ^ 2 + Bc.re) := by
      rw [Real.exp_add, Real.exp_log hJpos]
    have key : (-((K4 * τ₀ ^ 4 : ℝ) : ℂ) + (v1v : ℂ) + ((α * τ₀ ^ 2 : ℝ) : ℂ) + Bc) =
        ((-(K4 * τ₀ ^ 4) + v1v + α * τ₀ ^ 2 + Bc.re : ℝ) : ℂ) + (Bc.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hexp, key, Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  · have e : (Real.log Jv + (-(K4 * τ₀ ^ 4) + v1v + α * τ₀ ^ 2 + Bc.re)) + K4 * τ₀ ^ 4 =
        (v1v + Real.log Jv) + α * τ₀ ^ 2 + Bc.re := by ring
    rw [e]
    have h1 := abs_add_three (v1v + Real.log Jv) (α * τ₀ ^ 2) Bc.re
    have h2 : |α * τ₀ ^ 2| ≤ |Cz| * r ^ 2 * (4 * L) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg τ₀)]
      calc |α| * τ₀ ^ 2 ≤ (Cz * r ^ 2) * (4 * L) :=
            mul_le_mul hαz hτ0_sq (sq_nonneg τ₀) (le_trans (abs_nonneg _) hαz)
        _ ≤ |Cz| * r ^ 2 * (4 * L) := by
            have : 0 ≤ r ^ 2 * (4 * L) := by positivity
            nlinarith only [hCz0, this]
    have h3' : 2 * Cθ * L * τ₁ ^ 4 ≤ 2 * Cθ * (r ^ 2 * L) := by
      rw [hτ₁4]
      have : 0 ≤ 2 * Cθ * L := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hc_inv_le this]
    have h4' : 4 * Bθ ^ 2 * τ₁ ^ 8 ≤ 4 * Bθ ^ 2 * (r ^ 2 * L) := by
      rw [hτ₁8]
      have h900 : r ^ 6 ≤ r ^ 2 * L := by nlinarith only [hn2, hr2L]
      exact mul_le_mul_of_nonneg_left h900 (by positivity)
    have hτ₀4 : 0 ≤ τ₀ ^ 4 := by positivity
    have h5' : τ₁ * Ks * τ₀ ^ 4 ≤ K4 / 16 * τ₀ ^ 4 := mul_le_mul_of_nonneg_right hKs' hτ₀4
    rw [← hr2]
    have hCEeq : C_E * (r ^ 2 * L) = (2 * Cθ + 4 * Bθ ^ 2 + 4 * |Cz| + 4 + 7 * Cw) * (r ^ 2 * L) := rfl
    nlinarith only [h1, h2, h3', h4', h5', hcancel', hFnum', hBcre, hCEeq, hr2L, hCθ0, hCw0,
      sq_nonneg Bθ, abs_nonneg Cz, abs_nonneg (v1v + Real.log Jv)]
  · have h1 := mid_unit_factor_close (b := Bc.im) hwK1
    refine h1.trans ?_
    have hω : Cw * L ^ 3 ≤ 7 * Cw * (r ^ 2 * L) := by
      have := mul_le_mul_of_nonneg_left hL3 hCw0
      nlinarith only [this, hCw0, hr2L]
    have h2 : |Bc.im| * (1 + Cw * L ^ 3) ≤ |Bc.im| * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hω1]) (abs_nonneg _)
    have hCEeq : C_E * (r ^ 2 * L) = (2 * Cθ + 4 * Bθ ^ 2 + 4 * |Cz| + 4 + 7 * Cw) * (r ^ 2 * L) := rfl
    rw [← hr2]
    nlinarith only [hBcim, hω, h2, hr2L, hCθ0, hCw0, sq_nonneg Bθ, abs_nonneg Cz, hCEeq]
  · have h1 : τ₀ ^ 4 ≤ 16 * τ₁ ^ 4 := by
      have := pow_le_pow_left₀ hτ0_pos.le hτ0_2τ1 4; nlinarith only [this]
    rw [hτ₁4] at h1
    rw [Real.rpow_neg_one] at h3
    nlinarith only [h1, h3, hK40, mul_le_mul_of_nonneg_left h1 hK40]
  · have h1 : c ^ (-(2 / 3 : ℝ)) * L ≤ 2.468 * c ^ (-(7 / 6 : ℝ)) := by
      have : c ^ (-(2 / 3 : ℝ)) * (2.468 * c ^ (-(1 / 2 : ℝ))) = 2.468 * c ^ (-(7 / 6 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hc0]; norm_num
      calc c ^ (-(2 / 3 : ℝ)) * L ≤ c ^ (-(2 / 3 : ℝ)) * (2.468 * c ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hLub (Real.rpow_nonneg hc0.le _)
        _ = _ := this
    have := mul_le_mul_of_nonneg_left h1 hCE0
    nlinarith only [this, h6]

/-- `fct:warp-mid` (curvature cancellation, `fct:comp-D`/`fct:th-inner`): decomposition of the saddle
value `winMuMix(2√v) = e^s z` with `|s + K₄ τ₀⁴| ≤ (A_free + K₄/16) τ₀⁴ + C_E c^{-2/3} L`
(`A_free` independent of `K₄`) and `‖z - 1‖ ≤ C_E c^{-2/3} L`, on the middle band `L ∈ [S_w c^{-2/3}, 3δ_L]`. -/
theorem mid_rho_decomp :
    ∃ A_free : ℝ, 0 ≤ A_free ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmt K4) {Sw : ℝ},
      900 ≤ Sw → ∃ C_E c₁ : ℝ, 0 ≤ C_E ∧ 15000 ≤ c₁ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) →
        c₁ ≤ c → Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
        MidBandGeom h ε c L Sw ∧
        (let α := fctWarpAlpha h ε c
         let L1 := fctWarpL1 h ε c
         let S := concreteBoxS K4 ε c
         let τ₀ := concreteTau0 ε c S (L, α)
         let v := -winUhat K4 ε c α L
         ∃ (s : ℝ) (z : ℂ), winMuMix K4 ε c L1 L α (2 * Real.sqrt v) = ((Real.exp s : ℝ) : ℂ) * z ∧
           |s + K4 * τ₀ ^ 4| ≤ (A_free + K4 / 16) * τ₀ ^ 4 + C_E * (c ^ (-(2 / 3 : ℝ)) * L) ∧
           ‖z - 1‖ ≤ C_E * (c ^ (-(2 / 3 : ℝ)) * L) ∧
           (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧ τ₀ ≤ 2 * L ^ (1 / 2 : ℝ) ∧
           K4 * τ₀ ^ 4 ≤ 1 / 16 ∧ C_E * (c ^ (-(2 / 3 : ℝ)) * L) ≤ 1 / 16) :=
  mid_rho_decompK .star

/-- info: 'FormalResearch.SignUncertainty.mid_rho_decompK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_rho_decompK

/-- info: 'FormalResearch.SignUncertainty.mid_rho_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_rho_decomp

end FormalResearch.SignUncertainty
