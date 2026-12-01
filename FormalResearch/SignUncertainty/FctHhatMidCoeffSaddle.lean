/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidChart
public import FormalResearch.SignUncertainty.FctHhatMidDual
public import FormalResearch.SignUncertainty.FctHhatRatioNorm
public import FormalResearch.SignUncertainty.FctWarpMidSaddleJac

/-!
# `ĥ` middle band: `MidChartGeomK`-based saddle geometry and exact `ĥ` saddle identity

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of `fct:ce-band`, middle band
`π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`.

Unlike `mid_saddle_jac_eqK` in `FctWarpMidSaddleJac` (which uses `MidBandGeomK` and therefore
requires `900 ≤ Sw` / `100 ≤ v̂` and `L₁ < L`), this module works directly from `MidChartGeomK`
(`FctHhatMidChartGeom`), valid for **every `Sw > 0`**:

* `mid_chart_saddle_geomK`: exact saddle identities at `u₀ = 2 √v̂` (`T(u₀) = τ₀`, `Y(u₀) = S.A q`,
  `χ(u₀) = 1`, `ã / V(0) = L - θ₁^ε / c`, `-Φ'' * T'(u₀)² = c⁻¹ √v̂`, critical-point and
  second-derivative identities for `L - θ₁^ε / c` and `-Φ''`, and `(1/2) √L ≤ τ₀ ≤ 2 √L`).
* Named Bleistein parameters at `u₀ = 2 √v̂`:
  `hhatMidSaddleU`, `hhatMidCoeffA`, `hhatMidCoeffB`, `hhatMidAlpha1`, `hhatMidGamma1`, with
  `hhatMidSmAmp u₀ = 1 + A u₀² + i B u₀` (`hhatMidSmAmp_at_saddleU`),
  `α₁ ã = A u₀² = Re(hhatMidSmAmp u₀) - 1`, `γ₁ √ã = B u₀ = Im(hhatMidSmAmp u₀)`, and
  `ρ u₀² / 4 = ρ v̂ = L - θ₁^- / c`.
* **`hhatMid_saddle_id`**: the exact `ĥ` saddle identity
  `hhatMidSmAmp K4 c L1 α L u₀ = e^{L̃ - m(τ₀)} √(L̃ / m(τ₀)) √(m'(τ₀) / (-Φ'')) (I_osc^{ĥ,D}(m(τ₀)) / I_fl^{ĥ}(m(τ₀))) * e^{B_c(i τ₀)} Φ̂_c^{CE}(1 - i τ₀)`.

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

local notation "τs" => ((12 / π ^ 2) ^ (1 / 3 : ℝ))

/-! ### 1. `MidChartGeomK`-based saddle geometry (valid for all `Sw > 0`) -/

private lemma mid_chart_deriv_outerTheta_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    HasDerivAt (outerTheta ε) (ctTheta1 ε) 0 := by
  obtain ⟨th, hth, hrel, hth0, _⟩ := CtCfu.theta_hat hε
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Tendsto (fun x : ℝ => th (x ^ 2)) (𝓝[≠] 0) (𝓝 (th 0)) := by
    have h0 : ContinuousAt (fun x : ℝ => th (x ^ 2)) 0 :=
      hth.continuousAt.comp_of_eq ((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).pow 2) (by norm_num)
    exact (by simpa [zero_pow (by norm_num : 2 ≠ 0)] using h0.tendsto :
      Tendsto (fun x : ℝ => th (x ^ 2)) (𝓝 0) (𝓝 (th 0))).mono_left nhdsWithin_le_nhds
  rw [hth0] at hcont
  refine hcont.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hrel, self_mem_nhdsWithin] with x hx hne
  have hne' : x ≠ 0 := hne
  rw [slope_def_field, sub_zero, outerTheta_zero, sub_zero, hx]
  field_simp [hne']

/-- Kind-generic saddle identities at `u₀ = 2 √v̂` directly from `MidChartGeomK` (valid for **all**
`Sw > 0`, with no `100 ≤ v̂` or `L₁ < L` restriction). -/
theorem mid_chart_saddle_geomK (kind : StripKernelChoice) {K4 ε c L Sw : ℝ}
    (hK4 : 1 ≤ K4) (hε : kindEps kind ε) (hSw : 0 < Sw)
    (h : FctWarpSolveStmtK kind K4) (hg : MidChartGeomK kind h ε c L Sw) :
    let α := fctWarpAlphaK kind h ε c
    let S := concreteBoxSK kind K4 ε c
    let V := concreteInnerVK kind K4 ε c L α
    let q := (concreteEll1 ε c L, (1 : ℝ), α)
    let τ₁ := c ^ (-(1 / 4 : ℝ))
    let τ₀ := concreteTau0 ε c S (L, α)
    let ã := fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α)
    let v := -(winUhatK kind K4 ε c α L)
    let u₀ := 2 * Real.sqrt v
    let Φ'' := deriv (fun τ => fctPhTau (concretePhiTildeK kind K4 ε c) τ (L, α)) τ₀
    let T'0 := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
      (V (fctInnerY c u₀) + 2 * fctInnerY c u₀ * fderiv ℝ S.V (q, fctInnerY c u₀) (0, 1))
    u₀ ∈ Ioo 0 (fctUc c) ∧
    u₀ ≤ 2.05 * Real.sqrt v ∧
    fctInnerChi outerChiIn c V u₀ = 1 ∧
    fctInnerY c u₀ = S.A q ∧
    fctInnerT c V u₀ = τ₀ ∧
    0 < τ₀ ∧
    τ₀ ≤ 1.84 * τ₁ ∧
    (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧
    τ₀ ≤ 2 * L ^ (1 / 2 : ℝ) ∧
    0 < L - ctTheta1 ε / c ∧
    0 < -Φ'' ∧
    0 < T'0 ∧
    ã / V 0 = L - ctTheta1 ε / c ∧
    -Φ'' * T'0 ^ 2 = c⁻¹ * Real.sqrt v ∧
    L - ctTheta1 ε / c = uctM τ₀ + c⁻¹ * (deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
      c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ ∧
    -Φ'' = uctMderiv τ₀ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ₀ -
      c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ := by
  intro α S V q τ₁ τ₀ ã v u₀ Φ'' T'0
  have hc0 := hg.hc0
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hg.hτD_lim, hg.hK4τ⟩
  obtain ⟨_, _, _, hSΩ, hSℓ, hSr, _, _, hPB, hbox⟩ := concreteBox_specK kind hvalid
  have hp_dom : (L, α) ∈ concretePhaseDom (pbellMinK kind) ε c := hg.hp_dom
  have hqΩ : q ∈ S.Ω := by rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le hp_dom
  obtain ⟨hT_mono, hT_img, _, hT_deriv⟩ :=
    fctInnerT_deriv_and_imageK kind hc0 hg.hKV_small hg.hjets_V hqΩ hg.heq_V
  have hv_pos : 0 < v := hg.hv_pos
  have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hu0_pos : 0 < u₀ := by dsimp only [u₀]; linarith only [hsv_pos]
  have hu0_205 : u₀ ≤ 2.05 * Real.sqrt v := by dsimp only [u₀]; linarith only [hsv_pos]
  have h205_lt_uc : 2.05 * Real.sqrt v < fctUc c := by
    have h1 : Real.sqrt v ≤ Real.sqrt (1.75 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hg.hv_hi
    have hc16 : Real.sqrt (c ^ (1 / 6 : ℝ)) = c ^ ((1 : ℝ) / 12) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le]; norm_num
    have h175 : Real.sqrt 1.75 < 1.33 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h12_pos : 0 < c ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hc0 _
    calc 2.05 * Real.sqrt v ≤ 2.05 * (Real.sqrt 1.75 * c ^ ((1 : ℝ) / 12)) := by
          rw [← hc16, ← Real.sqrt_mul (by norm_num)]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ < 2.05 * (1.33 * c ^ ((1 : ℝ) / 12)) := by gcongr
      _ < 2.96 * c ^ ((1 : ℝ) / 12) := by linarith only [h12_pos]
      _ = fctUc c := rfl
  have hu0_uc : u₀ < fctUc c := lt_of_le_of_lt hu0_205 h205_lt_uc
  have hT_u0_184 : fctInnerT c V u₀ ≤ 1.84 * τ₁ := hg.hT_cut u₀ ⟨hu0_pos.le, hu0_205⟩
  have hTu0_mem_Ioo : fctInnerT c V u₀ ∈ Ioo 0 (fctInnerT c V (fctUc c)) := by
    dsimp only [V]
    rw [← hT_img]
    exact mem_image_of_mem _ ⟨hu0_pos, hu0_uc⟩
  have hT_u0_nn : 0 ≤ fctInnerT c V u₀ := hTu0_mem_Ioo.1.le
  have hchi_u0 : fctInnerChi outerChiIn c V u₀ = 1 := by
    unfold fctInnerChi fctTau1
    exact outerChiIn_cutoff.one _ (by
      rw [abs_div, abs_of_nonneg hT_u0_nn, abs_of_pos (Real.rpow_pos_of_pos hc0 _),
        div_le_iff₀ (Real.rpow_pos_of_pos hc0 _)]
      exact hT_u0_184.trans (by linarith [Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))]))
  -- 1. `fctInnerY c u₀ = S.A q`
  have hã_eq : ã = τ₁ ^ 2 * S.A q := (hbox (L, α) hp_dom).2.2.1
  have hv_def : v = fctKappa c * ã := by dsimp only [v, ã]; unfold winUhatK; ring
  have hYu0 : fctInnerY c u₀ = S.A q := by
    have h2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (4 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ (2 : ℝ)),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hc_pow : c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    have hτ2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
      dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    calc fctInnerY c u₀
        = (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * (4 * v) := by
          unfold fctInnerY; rw [show u₀ ^ 2 = 4 * v by dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring]
      _ = (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) *
            (4 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (τ₁ ^ 2 * S.A q))) := by
          rw [hv_def, hã_eq]; rfl
      _ = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * (4 * (2 : ℝ) ^ (-(2 / 3 : ℝ)))) *
            (c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * τ₁ ^ 2) * S.A q := by ring
      _ = S.A q := by rw [h2, hτ2, hc_pow, one_mul, one_mul]
  -- 2. Phase pullback `P(u) = Q(u)` on `Ioo 0 (2.05 √v)`
  let P : ℝ → ℝ := fun u => concretePhiTildeK kind K4 ε c (fctInnerT c V u) (L, α)
  let Q : ℝ → ℝ := fun u => c⁻¹ * (v * u - u ^ 3 / 12)
  have hPQ : EqOn P Q (Ioo 0 (2.05 * Real.sqrt v)) := fun u hu => by
    have hT_le2 : fctInnerT c V u ≤ 2 * τ₁ :=
      (hg.hT_cut u ⟨hu.1.le, hu.2.le⟩).trans (by linarith [Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))])
    have hu_Icc : u ∈ Icc 0 (fctUc c) := ⟨hu.1.le, hu.2.le.trans h205_lt_uc.le⟩
    have hph := fctInnerT_phase_eqK kind hvalid hp_dom hg.hKV_small hg.hjets_V hg.heq_V hu_Icc hT_le2
    have hvu : v = -(-fctKappa c * fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α)) := by
      dsimp only [v]; unfold winUhatK; rfl
    have hcp : c * P u = v * u - u ^ 3 / 12 := by
      calc c * P u = -((-fctKappa c * fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α)) * u +
              u ^ 3 / 12) := hph
        _ = v * u - u ^ 3 / 12 := by rw [hvu]; ring
    calc P u = c⁻¹ * (c * P u) := by field_simp [hc0.ne']
      _ = c⁻¹ * (v * u - u ^ 3 / 12) := by rw [hcp]
  -- 3. `fctInnerT c V u₀ = τ₀`
  have hTu0_pos : 0 < fctInnerT c V u₀ := hTu0_mem_Ioo.1
  have hτ0_pos : 0 < τ₀ := hPB.pos (L, α) hp_dom
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hTu0_eq_τ0 : fctInnerT c V u₀ = τ₀ := by
    have hA_mem := (hbox (L, α) hp_dom).2.1
    have hSA_int : S.A q ∈ Yint := ⟨by linarith only [hA_mem.1], by linarith only [hA_mem.2]⟩
    have hVY_eq : V (S.A q) = S.V (q, S.A q) := by
      dsimp only [V]; exact hg.heq_V (S.A q) ⟨hA_mem.1.le, by linarith only [hA_mem.2]⟩
    have hZ_pos : 0 < S.Z (q, S.A q) := by
      have hzd := S.Z_D (y := (q, S.A q)) ⟨hqΩ, hSA_int⟩
      have ha_pos : 0 < S.A q := hA_mem.1
      have hdsq : 0 ≤ S.D (q, S.Z (q, S.A q)) ^ 2 := sq_nonneg _
      nlinarith only [hzd, ha_pos, hdsq]
    have h2 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 * 4 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num)]; norm_num
    have hsq_eq : (fctInnerT c V u₀ / τ₁) ^ 2 = (τ₀ / τ₁) ^ 2 := by
      have hτ0_sq : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
        dsimp only [τ₀]; unfold concreteTau0
        rw [mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
      have hcτ : (c ^ (-(1 / 3 : ℝ)) / τ₁) ^ 2 = c ^ (-(1 / 6 : ℝ)) := by
        dsimp only [τ₁]
        rw [div_eq_mul_inv, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0,
          ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      have hTu0_val : fctInnerT c V u₀ / τ₁ =
          (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ)) / τ₁) * u₀ * S.V (q, S.A q) := by
        unfold fctInnerT
        have hY_eq : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u₀ ^ 2 = S.A q := hYu0
        rw [hY_eq, hVY_eq]; ring
      rw [hτ0_sq, hTu0_val, ← S.V_eq (y := (q, S.A q)) ⟨hqΩ, hSA_int⟩]
      calc ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (-(1 / 3 : ℝ)) / τ₁) * (2 * Real.sqrt v) * S.V (q, S.A q)) ^ 2
          = ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 * 4 * (c ^ (-(1 / 3 : ℝ)) / τ₁) ^ 2 * (Real.sqrt v) ^ 2 *
              S.V (q, S.A q) ^ 2 := by ring
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(1 / 6 : ℝ)) * v * S.V (q, S.A q) ^ 2 := by
            rw [h2, hcτ, Real.sq_sqrt hv_pos.le]
        _ = S.A q * S.V (q, S.A q) ^ 2 := by
            rw [hv_def, hã_eq]
            have hpow2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
              rw [← Real.rpow_add (by norm_num)]; norm_num
            have hpowc : c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * τ₁ ^ 2 = 1 := by
              dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le,
                ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
            calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(1 / 6 : ℝ)) *
                  ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (τ₁ ^ 2 * S.A q)) * S.V (q, S.A q) ^ 2
                = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) *
                    (c ^ (-(1 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) * τ₁ ^ 2) * (S.A q * S.V (q, S.A q) ^ 2) := by ring
              _ = S.A q * S.V (q, S.A q) ^ 2 := by rw [hpow2, hpowc, one_mul, one_mul]
    have hdiv_eq : fctInnerT c V u₀ / τ₁ = τ₀ / τ₁ := by
      have h1 : 0 ≤ fctInnerT c V u₀ / τ₁ := (div_pos hTu0_pos hτ₁_pos).le
      have h2' : 0 ≤ τ₀ / τ₁ := (div_pos hτ0_pos hτ₁_pos).le
      nlinarith only [hsq_eq, h1, h2']
    exact (div_left_inj₀ hτ₁_pos.ne').mp hdiv_eq
  have hτ0_184 : τ₀ ≤ 1.84 * τ₁ := hTu0_eq_τ0 ▸ hT_u0_184
  -- 4. Two-sided comparison `(1/2) √L ≤ τ₀ ≤ 2 √L`
  have hL0 : 0 < L := lt_of_lt_of_le (mul_pos hSw (Real.rpow_pos_of_pos hc0 _)) hg.hL_Sw
  have hã_nn : 0 ≤ ã := (hPB.atil_pos hp_dom).le
  have hsv_eq : Real.sqrt v = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) * Real.sqrt ã := by
    have h2 : ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) * Real.sqrt ã) ^ 2 = v := by
      rw [hv_def]; unfold fctKappa
      rw [mul_pow, mul_pow, Real.sq_sqrt hã_nn,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]
      norm_num
    rw [← h2, Real.sqrt_sq (by positivity)]
  have hτ0_eq : τ₀ = Real.sqrt ã * V (S.A q) := by
    rw [← hTu0_eq_τ0]
    have hdef : fctInnerT c V u₀ =
        ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u₀) * V (fctInnerY c u₀) := rfl
    rw [hdef, hYu0]; dsimp only [u₀]; rw [hsv_eq]
    have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 * (2 : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; norm_num
    have hc' : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
          (2 * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) * Real.sqrt ã)) * V (S.A q)
        = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 * (2 : ℝ) ^ (-(1 / 3 : ℝ)))) *
            (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * Real.sqrt ã * V (S.A q) := by ring
      _ = Real.sqrt ã * V (S.A q) := by rw [h2, hc', one_mul, one_mul]
  have hV_bd : (1 : ℝ) ≤ V (S.A q) ∧ V (S.A q) ≤ 1.1 := by
    have hA := (hbox (L, α) hp_dom).2.1
    have hV_int := hg.hbd_V (S.A q) ⟨by linarith only [hA.1], by linarith only [hA.2]⟩
    refine ⟨?_, hV_int.2⟩
    have hj := hg.hjets_V.2 0 (by norm_num) (S.A q) ⟨hA.1.le, by linarith only [hA.2]⟩
    simp only [iteratedDerivWithin_zero] at hj
    have hsm := abs_le.mp (hj.trans hg.hKV_small)
    have hts : (1.06 : ℝ) ≤ τs := warpTauStar_ge
    linarith only [hsm.1, hts]
  have hL_half_nn : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  have hτ0_lo : (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ := by
    rw [hτ0_eq]
    calc (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ 0.7 * L ^ (1 / 2 : ℝ) * 1 := by linarith only [hL_half_nn]
      _ ≤ Real.sqrt ã * V (S.A q) := mul_le_mul hg.hb_comp.1 hV_bd.1 (by norm_num) (by positivity)
  have hτ0_hi : τ₀ ≤ 2 * L ^ (1 / 2 : ℝ) := by
    rw [hτ0_eq]
    calc Real.sqrt ã * V (S.A q)
        ≤ (1.6 * L ^ (1 / 2 : ℝ)) * 1.1 := mul_le_mul hg.hb_comp.2 hV_bd.2 (by linarith only [hV_bd.1]) (by positivity)
      _ ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith only [hL_half_nn]
  -- 5. Positivity of `L - ctTheta1 ε / c`, critical point, and second-derivative identities
  have hLth_pos : 0 < L - ctTheta1 ε / c := by
    have h1 : 0 < concreteEll1 ε c L := lt_trans (mul_pos (pbellMin_posK kind) (Real.rpow_pos_of_pos hc0 _)) hg.hell_L.1
    unfold concreteEll1 at h1
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (Real.rpow_pos_of_pos hc0 (-(1 / 4 : ℝ))))).mp h1
  have hcrit : L - ctTheta1 ε / c = uctM τ₀ + c⁻¹ * (deriv (outerTheta ε) τ₀ - ctTheta1 ε) -
      c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ := by
    have hc0_crit : fctPhTau (concretePhiTildeK kind K4 ε c) τ₀ (L, α) = 0 := hPB.crit (L, α) hp_dom
    have hd_eq : fctPhTau (concretePhiTildeK kind K4 ε c) τ₀ (L, α) =
        deriv (fun u => concretePhiTildeK kind K4 ε c u (L, α)) τ₀ := by
      unfold fctPhTau fctPh
      have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hτ0_pos, mem_univ (L, α)⟩ : (τ₀, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
      have hd_emb : HasDerivAt (fun u : ℝ => (u, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) τ₀ :=
        (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (L, α))
      exact ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt τ₀ hd_emb).deriv.symm
    rw [hd_eq, mid_concretePhiTilde_deriv_eqK kind hK4 hc0 hg.hτD hτ0_pos] at hc0_crit
    dsimp only [τ₁] at *
    linear_combination hc0_crit
  have hΦ2_eq : -Φ'' = uctMderiv τ₀ + c⁻¹ * iteratedDeriv 2 (outerTheta ε) τ₀ -
      c⁻¹ * iteratedDeriv 2 (fctThetaD (vTotal kind K4 c α τ₁)) τ₀ := by
    dsimp only [Φ'']; rw [deriv_fctPhTau_eqK kind hK4 hc0 hg.hτD hτ0_pos]; ring
  -- 6. `-Φ'' * T'0² = c⁻¹ * √v` and `0 < -Φ''`
  let f : ℝ → ℝ := fun τ => concretePhiTildeK kind K4 ε c τ (L, α)
  let T : ℝ → ℝ := fctInnerT c V
  have hu0_mem_Ioo : u₀ ∈ Ioo 0 (2.05 * Real.sqrt v) := ⟨hu0_pos, by dsimp only [u₀]; linarith only [hsv_pos]⟩
  have hPQ_nhd : P =ᶠ[𝓝 u₀] Q := by
    filter_upwards [isOpen_Ioo.mem_nhds hu0_mem_Ioo] with u hu
    exact hPQ hu
  have hQ_d1 : HasDerivAt Q (c⁻¹ * (v - u₀ ^ 2 / 4)) u₀ := by
    dsimp only [Q]
    have hd := ((hasDerivAt_id u₀).const_mul v).sub (((hasDerivAt_pow 3 u₀).div_const 12))
    exact (hd.const_mul c⁻¹).congr_deriv (by ring)
  have hQ_d2 : HasDerivAt (fun u => c⁻¹ * (v - u ^ 2 / 4)) (-(c⁻¹ * Real.sqrt v)) u₀ := by
    have hd : HasDerivAt (fun u : ℝ => c⁻¹ * (v - u ^ 2 / 4)) (c⁻¹ * (-(2 * u₀ / 4))) u₀ := by
      have h1 : HasDerivAt (fun u : ℝ => v - u ^ 2 / 4) (-(2 * u₀ / 4)) u₀ :=
        ((hasDerivAt_const u₀ v).sub ((hasDerivAt_pow 2 u₀).div_const 4)).congr_deriv (by ring)
      exact h1.const_mul c⁻¹
    refine hd.congr_deriv ?_
    dsimp only [u₀]; ring
  have hT_cdOn : ContDiffOn ℝ 3 T (Ioo 0 (fctUc c)) := by
    have hY_maps : MapsTo (fctInnerY c) (Ioo 0 (fctUc c)) Yint := fun u hu => by
      have hY_nn : 0 ≤ fctInnerY c u := by unfold fctInnerY; have := hu.1; positivity
      have h43 := fctB2_two_rpow_neg43_le
      have hc_pow : c ^ (-(1 / 6 : ℝ)) * (c ^ ((1 : ℝ) / 12)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; norm_num
      have hu2 : u ^ 2 ≤ (2.96 * c ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ hu.1.le hu.2.le 2
      have hY35 : fctInnerY c u ≤ 3.5 := by
        unfold fctInnerY
        calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u ^ 2
            ≤ 0.3969 * c ^ (-(1 / 6 : ℝ)) * (2.96 * c ^ ((1 : ℝ) / 12)) ^ 2 := by gcongr
          _ = (0.3969 * 2.96 ^ 2) * (c ^ (-(1 / 6 : ℝ)) * (c ^ ((1 : ℝ) / 12)) ^ 2) := by ring
          _ = 0.3969 * 2.96 ^ 2 := by rw [hc_pow, mul_one]
          _ ≤ 3.5 := by norm_num
      exact ⟨by linarith only [hY_nn], by linarith only [hY35]⟩
    have hY_cd : ContDiff ℝ 3 (fctInnerY c) := by
      unfold fctInnerY; exact contDiff_const.mul (contDiff_id.pow 2)
    have hV_cd : ContDiffOn ℝ 3 V Yint := by dsimp only [V]; exact hg.hcd_V.of_le (by norm_num)
    have hlin_cd : ContDiffOn ℝ 3 (fun u : ℝ => (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u) (Ioo 0 (fctUc c)) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    exact hlin_cd.mul (hV_cd.comp hY_cd.contDiffOn hY_maps)
  have hf_cdOn : ContDiffOn ℝ 3 f (Ioi 0) := by
    have h1 := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).of_le
      (by norm_num : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hemb : ContDiffOn ℝ 3 (fun τ : ℝ => (τ, (L, α))) (Ioi 0) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact h1.comp hemb (fun τ hτ => ⟨hτ, mem_univ _⟩)
  have hT_d1 : HasDerivAt T T'0 u₀ := by
    dsimp only [T, T'0, V, S, q]; exact (hT_deriv u₀ ⟨hu0_pos, hu0_uc⟩).1
  have hT_pos' : 0 < T'0 := (hT_deriv u₀ ⟨hu0_pos, hu0_uc⟩).2
  have hT_cont : ContinuousAt T u₀ := (hT_cdOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_uc⟩))
  have hP_d1_nhd : ∀ᶠ u in 𝓝 u₀, HasDerivAt P (deriv f (T u) * deriv T u) u := by
    have hu_pos_nhd : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo 0 (fctUc c) := isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_uc⟩
    have hT_pos_nhd : ∀ᶠ u in 𝓝 u₀, T u ∈ Ioi 0 :=
      hT_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
        have heq : T u₀ = τ₀ := hTu0_eq_τ0
        rw [heq]; exact hτ0_pos))
    filter_upwards [hu_pos_nhd, hT_pos_nhd] with u hu hTu
    have hTu_d : HasDerivAt T (deriv T u) u := by
      have h1 : HasDerivAt (fctInnerT c (concreteInnerVK kind K4 ε c L (fctWarpAlphaK kind h ε c))) _ u := (hT_deriv u hu).1
      change HasDerivAt T _ u at h1
      exact h1.congr_deriv h1.deriv.symm
    have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hTu, mem_univ (L, α)⟩ : (T u, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
    have hemb : HasDerivAt (fun τ : ℝ => (τ, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) (T u) :=
      (hasDerivAt_id (T u)).prodMk (hasDerivAt_const (T u) (L, α))
    have hf_u : HasDerivAt f (deriv f (T u)) (T u) := by
      have h1 := ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt (T u) hemb)
      exact h1.congr_deriv h1.deriv.symm
    exact (hf_u.comp u hTu_d).congr_deriv rfl
  have hf'_τ0 : deriv f τ₀ = 0 := by
    have hPd := (hP_d1_nhd.self_of_nhds).congr_of_eventuallyEq hPQ_nhd.symm
    have hval := hPd.unique hQ_d1
    have hQ0 : c⁻¹ * (v - u₀ ^ 2 / 4) = 0 := by
      dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
    change deriv f (T u₀) * deriv T u₀ = c⁻¹ * (v - u₀ ^ 2 / 4) at hval
    rw [show T u₀ = τ₀ from hTu0_eq_τ0, hT_d1.deriv, hQ0] at hval
    exact (mul_eq_zero.mp hval).resolve_right hT_pos'.ne'
  have hf'_d : HasDerivAt (deriv f) Φ'' τ₀ := by
    have hcd2 : ContDiffOn ℝ 2 (deriv f) (Ioi 0) := hf_cdOn.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hev_ph : (fun τ => fctPhTau (concretePhiTildeK kind K4 ε c) τ (L, α)) =ᶠ[𝓝 τ₀] deriv f := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ0_pos] with τ hτ
      unfold fctPhTau fctPh
      have hcd := (concretePhiLambda_contDiffOnK kind (ε := ε) (lam := 1) hK4 hc0 hg.hτD).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨hτ, mem_univ (L, α)⟩ : (τ, (L, α)) ∈ Ioi (0 : ℝ) ×ˢ univ))
      have hemb : HasDerivAt (fun u : ℝ => (u, (L, α))) ((1 : ℝ), (0 : ℝ × ℝ)) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (L, α))
      exact ((hcd.differentiableAt (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivAt τ hemb).deriv.symm
    have hd := ((hcd2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hτ0_pos)).hasDerivAt
    dsimp only [Φ'']
    rw [hev_ph.deriv_eq]
    exact hd
  have hT'_d : HasDerivAt (deriv T) (deriv (deriv T) u₀) u₀ := by
    have hcd2 : ContDiffOn ℝ 2 (deriv T) (Ioo 0 (fctUc c)) := hT_cdOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact ((hcd2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_uc⟩)).hasDerivAt
  have hPd2 : HasDerivAt (deriv P) (Φ'' * T'0 ^ 2) u₀ := by
    have hP'_eq : deriv P =ᶠ[𝓝 u₀] fun u => deriv f (T u) * deriv T u := by
      filter_upwards [hP_d1_nhd] with u hu; exact hu.deriv
    have hhf : HasDerivAt (fun u => deriv f (T u)) (Φ'' * T'0) u₀ := by
      have h1 : HasDerivAt (deriv f) Φ'' (T u₀) := by rw [show T u₀ = τ₀ from hTu0_eq_τ0]; exact hf'_d
      exact h1.comp u₀ hT_d1
    have hmul := hhf.fun_mul hT'_d
    refine (hmul.congr_of_eventuallyEq hP'_eq).congr_deriv ?_
    rw [hT_d1.deriv, show T u₀ = τ₀ from hTu0_eq_τ0, hf'_τ0]; ring
  have hQd2_eq : deriv P =ᶠ[𝓝 u₀] fun u => c⁻¹ * (v - u ^ 2 / 4) := by
    have hQ'_nhd : deriv Q =ᶠ[𝓝 u₀] fun u => c⁻¹ * (v - u ^ 2 / 4) := by
      filter_upwards with u
      exact (((hasDerivAt_id u).const_mul v).sub ((hasDerivAt_pow 3 u).div_const 12)).const_mul c⁻¹
        |>.congr_deriv (by ring) |>.deriv
    exact hPQ_nhd.deriv.trans hQ'_nhd
  have hΦ2_T2 : -Φ'' * T'0 ^ 2 = c⁻¹ * Real.sqrt v := by
    have heq := (hPd2.congr_of_eventuallyEq hQd2_eq.symm).unique hQ_d2
    linarith only [heq]
  have hΦ2_pos : 0 < -Φ'' := by
    have hR : 0 < c⁻¹ * Real.sqrt v := mul_pos (inv_pos.mpr hc0) hsv_pos
    have hT2_pos : 0 < T'0 ^ 2 := sq_pos_of_pos hT_pos'
    nlinarith only [hΦ2_T2, hR, hT2_pos]
  -- 7. `ã / V 0 = L - ctTheta1 ε / c` by `x → 0⁺`
  have hã_V0 : ã / V 0 = L - ctTheta1 ε / c := by
    have hV0_eq : V 0 = S.V (q, 0) := hg.heq_V 0 ⟨le_rfl, by norm_num⟩
    rw [hV0_eq]
    have hrr := rr_pos
    let d0 : ℝ := min 2 (Real.sqrt rr / (2 * τ₁))
    have hd0_pos : 0 < d0 := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hrr) (by positivity))
    have heq_on : ∀ x ∈ Ioo (0 : ℝ) d0,
        concretePhiTildeK kind K4 ε c (τ₁ * x) (L, α) / (τ₁ * x) =
          τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3) := fun x hx => by
      have hx24 : x ≤ 2.4 := hx.2.le.trans ((min_le_left _ _).trans (by norm_num))
      have hbox_phi := concreteBox_phi_idK kind hvalid (lam := 1) (L1 := L) (α := α) hx.1.le hx24
      change τ₁ ^ 3 * _ = concretePhiTildeK kind K4 ε c (τ₁ * x) (L, α) at hbox_phi
      have hS_id := S.hid (q := (q, x ^ 2)) ⟨hqΩ, ⟨by linarith only [sq_nonneg x], by
        have hx2 : x < 2 := hx.2.trans_le (min_le_left _ _)
        nlinarith only [hx.1, hx2]⟩⟩
      rw [hSℓ] at hS_id
      dsimp only at hS_id
      rw [← hbox_phi, ← hSr]
      have hell : (L - ctTheta1 ε / c) / τ₁ ^ 2 = q.1 := rfl
      rw [hell]
      have hlin : τ₁ ^ 3 * (x * (q.1 - π ^ 2 / 36 * x ^ 2 + S.r (q, x ^ 2))) / (τ₁ * x) =
          τ₁ ^ 2 * (q.1 - π ^ 2 / 36 * x ^ 2 + S.r (q, x ^ 2)) := by
        field_simp [hτ₁_pos.ne', hx.1.ne']
      rw [hlin, hS_id]
    have heq_phi : ∀ x ∈ Ioo (0 : ℝ) d0,
        concretePhiTildeK kind K4 ε c (τ₁ * x) (L, α) / (τ₁ * x) =
          L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
            c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x)) := fun x hx => by
      have hτx_pos : 0 < τ₁ * x := mul_pos hτ₁_pos hx.1
      have hτx_lt : (τ₁ * x) ^ 2 < rr := by
        have hx_lt : x < Real.sqrt rr / (2 * τ₁) := hx.2.trans_le (min_le_right _ _)
        have h1 : τ₁ * x < Real.sqrt rr / 2 := by
          calc τ₁ * x < τ₁ * (Real.sqrt rr / (2 * τ₁)) := mul_lt_mul_of_pos_left hx_lt hτ₁_pos
            _ = Real.sqrt rr / 2 := by field_simp [hτ₁_pos.ne']
        have hsq : (τ₁ * x) ^ 2 < (Real.sqrt rr / 2) ^ 2 := pow_lt_pow_left₀ h1 hτx_pos.le (by norm_num)
        rw [div_pow, Real.sq_sqrt hrr.le] at hsq
        linarith only [hsq, hrr]
      unfold concretePhiTildeK concretePhiLambdaK
      rw [concretePhiPh_eq_ntil hτx_pos.le hτx_lt, one_mul]
      dsimp only [τ₁]
      change (L * (c ^ (-(1 / 4 : ℝ)) * x) - (c ^ (-(1 / 4 : ℝ)) * x) ^ 3 * ntil ((c ^ (-(1 / 4 : ℝ)) * x) ^ 2) -
        c⁻¹ * outerTheta ε (c ^ (-(1 / 4 : ℝ)) * x) +
        c⁻¹ * fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ)))) (c ^ (-(1 / 4 : ℝ)) * x)) /
          (c ^ (-(1 / 4 : ℝ)) * x) = _
      have hτx_pos' : 0 < c ^ (-(1 / 4 : ℝ)) * x := hτx_pos
      field_simp [hc0.ne', hx.1.ne', hτx_pos'.ne']
    have ht_zero : Tendsto (fun x : ℝ => τ₁ * x) (𝓝[>] 0) (𝓝[≠] 0) := by
      have hcont0 : Tendsto (fun x : ℝ => τ₁ * x) (𝓝[>] 0) (𝓝 0) := by
        have h1 : ContinuousAt (fun x : ℝ => τ₁ * x) 0 := (continuous_const.mul continuous_id).continuousAt
        have h1' : Tendsto (fun x : ℝ => τ₁ * x) (𝓝 0) (𝓝 (τ₁ * 0)) := h1.tendsto
        rw [mul_zero] at h1'
        exact h1'.mono_left nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_iff.mpr ⟨hcont0, eventually_nhdsWithin_of_forall fun x hx => (mul_pos hτ₁_pos hx).ne'⟩
    have hlim1 : Tendsto (fun x : ℝ => τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3))
        (𝓝[>] 0) (𝓝 (ã / S.V (q, 0))) := by
      have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
      have hD_cont : ContinuousAt (fun x : ℝ => S.D (q, x ^ 2)) 0 := by
        have hD0 : ContinuousAt S.D (q, (0 : ℝ)) :=
          S.D_diff.continuousOn.continuousAt (hO.mem_nhds (⟨hqΩ, by norm_num⟩ : (q, (0 : ℝ)) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6))
        exact hD0.comp_of_eq (continuousAt_const.prodMk ((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).pow 2))
          (by simp)
      have hlim : ContinuousAt (fun x : ℝ => τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3)) 0 :=
        continuousAt_const.mul ((continuousAt_const.mul hD_cont).sub
          (((continuous_id.pow 2).continuousAt.mul (hD_cont.pow 3)).div_const 3))
      have hval : τ₁ ^ 2 * (S.A q * S.D (q, (0 : ℝ) ^ 2) - (0 : ℝ) ^ 2 * S.D (q, (0 : ℝ) ^ 2) ^ 3 / 3) =
          ã / S.V (q, 0) := by
        have hZ0 : S.Z (q, 0) = 0 := by
          have hveq := S.V_eq (y := (q, (0 : ℝ))) ⟨hqΩ, ⟨by norm_num, by norm_num⟩⟩
          change (0 : ℝ) * S.V (q, 0) ^ 2 = S.Z (q, 0) at hveq
          rw [zero_mul] at hveq; exact hveq.symm
        have hSV0_inv : S.D (q, 0) = (S.V (q, 0))⁻¹ := by
          change S.D (q, 0) = ((S.D (q, S.Z (q, 0)))⁻¹)⁻¹
          rw [hZ0, inv_inv]
        rw [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, sub_zero, hã_eq, hSV0_inv, div_eq_mul_inv]
        ring
      exact hval ▸ hlim.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun x : ℝ =>
          L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
            c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x)))
        (𝓝[>] 0) (𝓝 (L - ctTheta1 ε / c)) := by
      have hsq_zero : Tendsto (fun x : ℝ => (τ₁ * x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun x : ℝ => (τ₁ * x) ^ 2) 0 := ((continuous_const.mul continuous_id).pow 2).continuousAt
        have hev0 : (τ₁ * (0 : ℝ)) ^ 2 = 0 := by ring
        have h1 : Tendsto (fun x : ℝ => (τ₁ * x) ^ 2) (𝓝 0) (𝓝 ((τ₁ * (0 : ℝ)) ^ 2)) := h0.tendsto
        rw [hev0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hnt_zero : Tendsto (fun x : ℝ => (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hnt_at : ContinuousAt ntil 0 :=
          (contDiffOn_ntil.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (by rwa [mem_Ioo, neg_lt_zero, and_self])))
        have hcomp : Tendsto (fun x : ℝ => ntil ((τ₁ * x) ^ 2)) (𝓝[>] 0) (𝓝 (ntil 0)) :=
          hnt_at.tendsto.comp hsq_zero
        simpa only [zero_mul] using hsq_zero.mul hcomp
      have hθ_at : HasDerivAt (outerTheta ε) (ctTheta1 ε) 0 := mid_chart_deriv_outerTheta_zero (kindEps_disj kind hε)
      have hθ_lim : Tendsto (fun x : ℝ => outerTheta ε (τ₁ * x) / (τ₁ * x)) (𝓝[>] 0) (𝓝 (ctTheta1 ε)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hθ_at).comp ht_zero
        refine hs.congr fun x => ?_
        dsimp only [Function.comp_def]
        rw [slope_def_field, sub_zero, outerTheta_zero, sub_zero]
      have hcτ : τ₁ ^ 4 * c = 1 := by
        dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
        exact inv_mul_cancel₀ hc0.ne'
      have hα_bd : |α| ≤ τ₁ ^ 2 := by
        have : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
          dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
        rw [this]; exact hg.hα
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
        (fct_comp_D_part1 kind).choose_spec
      have h0 := hmain hK4 hc0 hτ₁_pos hg.hτD hcτ hα_bd
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv_cs⟩ := h0.2.2.2.1
      have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (vTotal kind K4 c α τ₁) := h0.1.2.2.2.2.2
      have hv_even : ∀ t, vTotal kind K4 c α τ₁ (-t) = vTotal kind K4 c α τ₁ t := h0.2.1.2.2.2.2.2
      have hth_0 : fctThetaD (vTotal kind K4 c α τ₁) 0 = 0 := by
        have h := fctThetaD_odd hv_even 0; simp only [neg_zero] at h; linarith only [h]
      have hth_d0 : deriv (fctThetaD (vTotal kind K4 c α τ₁)) 0 = 0 := by
        rw [← iteratedDeriv_one]
        exact (h0.2.2.2.2.1 0 (by norm_num)).2.2.2.2.2.2.2
      have hth_at : HasDerivAt (fctThetaD (vTotal kind K4 c α τ₁)) 0 0 :=
        ((contDiff_fctThetaD hv_cd hv_cs).differentiable (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) 0).hasDerivAt.congr_deriv hth_d0
      have hth_lim : Tendsto (fun x : ℝ => fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x))
          (𝓝[>] 0) (𝓝 0) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hth_at).comp ht_zero
        refine hs.congr fun x => ?_
        dsimp only [Function.comp_def]
        rw [slope_def_field, sub_zero, hth_0, sub_zero]
      have htot : Tendsto (fun x : ℝ =>
          L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
            c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x)))
          (𝓝[>] 0) (𝓝 (L - 0 - c⁻¹ * ctTheta1 ε + c⁻¹ * 0)) :=
        ((tendsto_const_nhds.sub hnt_zero).sub (hθ_lim.const_mul c⁻¹)).add (hth_lim.const_mul c⁻¹)
      simpa [div_eq_mul_inv, mul_comm] using htot
    have hev_eq : (fun x : ℝ => τ₁ ^ 2 * (S.A q * S.D (q, x ^ 2) - x ^ 2 * S.D (q, x ^ 2) ^ 3 / 3)) =ᶠ[𝓝[>] 0]
        (fun x : ℝ => L - (τ₁ * x) ^ 2 * ntil ((τ₁ * x) ^ 2) - c⁻¹ * (outerTheta ε (τ₁ * x) / (τ₁ * x)) +
          c⁻¹ * (fctThetaD (vTotal kind K4 c α τ₁) (τ₁ * x) / (τ₁ * x))) := by
      filter_upwards [Ioo_mem_nhdsGT hd0_pos] with x hx
      rw [← heq_on x hx, heq_phi x hx]
    exact tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2
  exact ⟨⟨hu0_pos, hu0_uc⟩, hu0_205, hchi_u0, hYu0, hTu0_eq_τ0, hτ0_pos, hτ0_184,
    hτ0_lo, hτ0_hi, hLth_pos, hΦ2_pos, hT_pos', hã_V0, hΦ2_T2, hcrit, hΦ2_eq⟩

/-! ### 2. Named Bleistein coefficients `(A, B)` / `(α₁, γ₁)` at `u₀ = 2 √v̂` -/

/-- The Bleistein saddle point `u₀ = 2 √v̂` (`v̂ = -û > 0`) for the `ĥ` middle band. -/
noncomputable def hhatMidSaddleU (K4 c L α : ℝ) : ℝ :=
  2 * Real.sqrt (-(winUhatK .ce K4 (-1) c α L))

/-- The Bleistein quadratic coefficient `A = (Re ℳ_ĥ^{sm}(u₀) - 1) / u₀²` in the `u`-variable. -/
noncomputable def hhatMidCoeffA (K4 c L1 α L : ℝ) : ℝ :=
  let u₀ := hhatMidSaddleU K4 c L α
  ((hhatMidSmAmp K4 c L1 α L u₀).re - 1) / u₀ ^ 2

/-- The Bleistein linear coefficient `B = Im ℳ_ĥ^{sm}(u₀) / u₀` in the `u`-variable. -/
noncomputable def hhatMidCoeffB (K4 c L1 α L : ℝ) : ℝ :=
  let u₀ := hhatMidSaddleU K4 c L α
  (hhatMidSmAmp K4 c L1 α L u₀).im / u₀

/-- The paper's Bleistein quadratic coefficient `α₁^{ĥ} = 2^{4/3} c^{2/3} A` in the CFU variable `s`. -/
noncomputable def hhatMidAlpha1 (K4 c L1 α L : ℝ) : ℝ :=
  (2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * hhatMidCoeffA K4 c L1 α L

/-- The paper's Bleistein linear coefficient `γ₁^{ĥ} = 2^{2/3} c^{1/3} B` in the CFU variable `s`. -/
noncomputable def hhatMidGamma1 (K4 c L1 α L : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * hhatMidCoeffB K4 c L1 α L

/-- Exact matching of `hhatMidSmAmp` with `1 + A u₀² + i B u₀` at `u₀ = 2 √v̂`. -/
lemma hhatMidSmAmp_at_saddleU {K4 c L1 α L : ℝ} (hv : 0 < -(winUhatK .ce K4 (-1) c α L)) :
    let u₀ := hhatMidSaddleU K4 c L α
    let A := hhatMidCoeffA K4 c L1 α L
    let B := hhatMidCoeffB K4 c L1 α L
    hhatMidSmAmp K4 c L1 α L u₀ = 1 + (A : ℂ) * (u₀ : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u₀ : ℂ) := by
  intro u₀ A B
  have hu0 : hhatMidSaddleU K4 c L α ≠ 0 := by unfold hhatMidSaddleU; positivity
  apply Complex.ext
  · simp only [A, B, u₀, hhatMidCoeffA, hhatMidCoeffB, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two, mul_zero, zero_mul,
      sub_zero, add_zero]
    field_simp [hu0]; ring
  · simp only [A, B, u₀, hhatMidCoeffA, hhatMidCoeffB, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two, mul_zero, zero_mul,
      add_zero, sub_zero, one_mul]
    field_simp [hu0]; ring

/-- Exact rescaling recovery `2^{-4/3} c^{-2/3} α₁ = A` and `2^{-2/3} c^{-1/3} γ₁ = B`. -/
lemma hhatMidAlpha1_rescale {K4 c L1 α L : ℝ} (hc0 : 0 < c) :
    (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * hhatMidAlpha1 K4 c L1 α L =
      hhatMidCoeffA K4 c L1 α L ∧
    (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * hhatMidGamma1 K4 c L1 α L =
      hhatMidCoeffB K4 c L1 α L := by
  unfold hhatMidAlpha1 hhatMidGamma1
  have h2a : (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (2 : ℝ) ^ (4 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hca : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have h2b : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hcb : c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  constructor
  · calc _ = ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * (2 : ℝ) ^ (4 / 3 : ℝ)) *
          (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * hhatMidCoeffA K4 c L1 α L := by ring
      _ = _ := by rw [h2a, hca, one_mul, one_mul]
  · calc _ = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
          (c ^ (-(1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) * hhatMidCoeffB K4 c L1 α L := by ring
      _ = _ := by rw [h2b, hcb, one_mul, one_mul]

/-- Exact identities `α₁ ã = A u₀² = Re(ℳ_ĥ^{sm}(u₀)) - 1` and `γ₁ √ã = B u₀ = Im(ℳ_ĥ^{sm}(u₀))`. -/
lemma hhatMidAlpha1_mul_atil {K4 c L1 α L : ℝ} (hc0 : 0 < c)
    (hv : 0 < -(winUhatK .ce K4 (-1) c α L)) :
    let S := concreteBoxSK .ce K4 (-1) c
    let ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
    let u₀ := hhatMidSaddleU K4 c L α
    hhatMidAlpha1 K4 c L1 α L * ã = (hhatMidSmAmp K4 c L1 α L u₀).re - 1 ∧
    hhatMidGamma1 K4 c L1 α L * Real.sqrt ã = (hhatMidSmAmp K4 c L1 α L u₀).im ∧
    hhatMidCoeffA K4 c L1 α L * u₀ ^ 2 = (hhatMidSmAmp K4 c L1 α L u₀).re - 1 ∧
    hhatMidCoeffB K4 c L1 α L * u₀ = (hhatMidSmAmp K4 c L1 α L u₀).im := by
  intro S ã u₀
  have hu0 : u₀ ≠ 0 := by dsimp only [u₀]; unfold hhatMidSaddleU; positivity
  set v := -(winUhatK .ce K4 (-1) c α L) with hv_def
  have hv_eq : v = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã := by
    dsimp only [v, ã, S]; unfold winUhatK fctKappa; ring
  have hã_pos : 0 < ã := by
    have hpos : 0 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) := by positivity
    nlinarith [hv_eq, hv]
  have hu0_sq : u₀ ^ 2 = 4 * v := by
    dsimp only [u₀]; unfold hhatMidSaddleU; rw [mul_pow, Real.sq_sqrt hv.le]; ring
  have hu0_sq_ã : u₀ ^ 2 = (2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * ã := by
    rw [hu0_sq, hv_eq]
    have h2 : (4 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]; norm_num
    calc 4 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã)
        = (4 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * c ^ (2 / 3 : ℝ) * ã := by ring
      _ = (2 : ℝ) ^ (4 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * ã := by rw [h2]
  have hu0_ã : u₀ = (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt ã := by
    have hnn1 : 0 ≤ u₀ := by dsimp only [u₀]; unfold hhatMidSaddleU; positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) * Real.sqrt ã := by positivity
    refine (sq_eq_sq₀ hnn1 hnn2).mp ?_
    rw [hu0_sq_ã, mul_pow, mul_pow, Real.sq_sqrt hã_pos.le,
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]
    norm_num
  have hA_eq : hhatMidCoeffA K4 c L1 α L * u₀ ^ 2 = (hhatMidSmAmp K4 c L1 α L u₀).re - 1 := by
    unfold hhatMidCoeffA; change (((hhatMidSmAmp K4 c L1 α L u₀).re - 1) / u₀ ^ 2) * u₀ ^ 2 = _
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hu0)
  have hB_eq : hhatMidCoeffB K4 c L1 α L * u₀ = (hhatMidSmAmp K4 c L1 α L u₀).im := by
    unfold hhatMidCoeffB; change ((hhatMidSmAmp K4 c L1 α L u₀).im / u₀) * u₀ = _
    exact div_mul_cancel₀ _ hu0
  refine ⟨?_, ?_, hA_eq, hB_eq⟩
  · unfold hhatMidAlpha1
    rw [mul_assoc, mul_assoc, mul_comm (hhatMidCoeffA K4 c L1 α L), ← mul_assoc, ← mul_assoc, ← hu0_sq_ã, mul_comm]
    exact hA_eq
  · unfold hhatMidGamma1
    rw [mul_assoc, mul_assoc, mul_comm (hhatMidCoeffB K4 c L1 α L), ← mul_assoc, ← mul_assoc, ← hu0_ã, mul_comm]
    exact hB_eq

/-- Exact identity `ρ u₀² / 4 = ρ v̂ = ã / V(0)`. -/
lemma hhatMidRho_mul_u0_sq_div_four {K4 c L α : ℝ} (hc0 : 0 < c)
    (hv : 0 < -(winUhatK .ce K4 (-1) c α L)) :
    let S := concreteBoxSK .ce K4 (-1) c
    let ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
    let V0 := concreteInnerVK .ce K4 (-1) c L α 0
    let u₀ := hhatMidSaddleU K4 c L α
    hhatMidRho K4 c L α * u₀ ^ 2 / 4 = ã / V0 ∧
    hhatMidRho K4 c L α * (-(winUhatK .ce K4 (-1) c α L)) = ã / V0 := by
  intro S ã V0 u₀
  have hu0_sq : u₀ ^ 2 / 4 = -(winUhatK .ce K4 (-1) c α L) := by
    dsimp only [u₀]; unfold hhatMidSaddleU; rw [mul_pow, Real.sq_sqrt hv.le]; ring
  have hv_eq : -(winUhatK .ce K4 (-1) c α L) = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã := by
    dsimp only [ã, S]; unfold winUhatK fctKappa; ring
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hc : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hmain : hhatMidRho K4 c L α * (-(winUhatK .ce K4 (-1) c α L)) = ã / V0 := by
    unfold hhatMidRho
    rw [hv_eq]
    calc (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / V0 *
          ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã)
        = ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) *
          (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * (ã / V0) := by ring
      _ = ã / V0 := by rw [h2, hc, one_mul, one_mul]
  exact ⟨by rw [mul_div_assoc, hu0_sq, hmain], hmain⟩

/-! ### 3. The exact `ĥ` saddle identity for `hhatMidSmAmp` at `u₀ = 2 √v̂` -/

/-- Pure real ratio identity:
`r_ĥ(τ; 1) = I_osc^{ĥ}(m(τ)) / I_fl^{ĥ}(m(τ)) = (π / √3) * √(m(τ)) * e^{m(τ)} / (cosh(π τ / 2)² * m'(τ))`. -/
lemma uctIoscH_div_uctIflHhat_eq {τ : ℝ} (hτ : 0 < τ) :
    uctIoscH (uctM τ) / uctIflHhat (uctM τ) =
      (π / Real.sqrt 3) * Real.sqrt (uctM τ) * Real.exp (uctM τ) *
        (Real.cosh (π * τ / 2) ^ 2)⁻¹ / uctMderiv τ := by
  have hm0 : 0 < uctM τ := uctM_pos hτ
  have hmd : 0 < uctMderiv τ := uctMderiv_pos hτ
  have hH : uctIoscH (uctM τ) = uctAlphaOsc * (π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2)) / uctMderiv τ := by
    rw [eq_div_iff hmd.ne', mul_comm]; exact uctMderiv_mul_uctIoscH hτ
  have hCAi : |uctCAi| ≠ 0 := abs_ne_zero.mpr uctCAi_ne
  have hpi : 0 < π := Real.pi_pos
  have hpi32 : π ^ (3 / 2 : ℝ) = π * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpi.le (by norm_num)]; norm_num
  have hm_inv : (uctM τ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (uctM τ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hm0.le]
  rw [hH]
  unfold uctIflHhat uctAlphaHhat uctAlphaOsc
  rw [hpi32, hm_inv, Real.exp_neg, Real.sqrt_div hpi.le]
  have hch : Real.cosh (π * τ / 2) ^ 2 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsqpi : Real.sqrt π ≠ 0 := by positivity
  have hsqm : Real.sqrt (uctM τ) ≠ 0 := by positivity
  have hexp : Real.exp (uctM τ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hCAi, hpi.ne', hmd.ne', hch, hsq3, hsqpi, hsqm, hexp]

/-- **Exact `ĥ` saddle identity** (`constant_terms_five.tex`, display at line 1874):
for any `Sw > 0` and `hg : MidChartGeomK .ce h (-1) c L Sw`, at `u₀ = 2 √v̂` with
`τ₀ = concreteTau0 (-1) c S (L, α)` and `L̃ = L - θ₁^- / c`,
```
ℳ_ĥ^{sm}(u₀) =
  e^{L̃ - m(τ₀)} √(L̃ / m(τ₀)) √(m'(τ₀) / (-Φ''(τ₀))) (I_osc^{ĥ,D}(m(τ₀)) / I_fl^{ĥ}(m(τ₀)))
    * e^{B_c(i τ₀)} Φ̂_c^{CE}(1 - i τ₀).
``` -/
theorem hhatMid_saddle_id {K4 c L Sw : ℝ} (hK4 : 1 ≤ K4) (hSw : 0 < Sw)
    (h : FctWarpSolveStmtK .ce K4) (hg : MidChartGeomK .ce h (-1) c L Sw) :
    let L1 := fctWarpL1K .ce h (-1) c
    let α := fctWarpAlphaK .ce h (-1) c
    let S := concreteBoxSK .ce K4 (-1) c
    let τ₀ := concreteTau0 (-1) c S (L, α)
    let Ltil := L - ctTheta1 (-1) / c
    let Φ'' := deriv (fun τ => fctPhTau (concretePhiTildeK .ce K4 (-1) c) τ (L, α)) τ₀
    let u₀ := hhatMidSaddleU K4 c L α
    hhatMidSmAmp K4 c L1 α L u₀ =
      ((Real.exp (Ltil - uctM τ₀) * Real.sqrt (Ltil / uctM τ₀) *
        Real.sqrt (uctMderiv τ₀ / (-Φ'')) *
        (hhatIoscD h c (uctM τ₀) / uctIflHhat (uctM τ₀)) : ℝ) : ℂ) *
      Complex.exp (binetDiff c (Complex.I * (τ₀ : ℂ))) *
      fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ₀ : ℂ) * Complex.I) := by
  intro L1 α S τ₀ Ltil Φ'' u₀
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hc0 := hg.hc0
  have hgeom := mid_chart_saddle_geomK .ce hK4 hε hSw h hg
  dsimp only at hgeom
  obtain ⟨_, _, _, hYu0, hTu0, hτ0_pos, _, _, _, hLtil_pos, hΦ2_pos, hT'0_pos, hã_V0, hΦ2_T2, _, _⟩ := hgeom
  set V := concreteInnerVK .ce K4 (-1) c L α
  set q := (concreteEll1 (-1) c L, (1 : ℝ), α)
  set v := -(winUhatK .ce K4 (-1) c α L)
  set ã := fctAtil (concretePhiTildeK .ce K4 (-1) c) (concreteTau0 (-1) c S) (L, α)
  set T'0 := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
    (V (fctInnerY c u₀) + 2 * fctInnerY c u₀ * fderiv ℝ S.V (q, fctInnerY c u₀) (0, 1))
  have hv_pos : 0 < v := hg.hv_pos
  have hV0_pos : 0 < V 0 := by linarith only [hg.hV0_lo]
  have hρ_eq : hhatMidRho K4 c L α * u₀ ^ 2 / 4 = Ltil := by
    rw [(hhatMidRho_mul_u0_sq_div_four hc0 hv_pos).1]; exact hã_V0
  -- Rewrite `hhatMidSmAmp` at `u₀` using `T(u₀) = τ₀` and `ρ u₀² / 4 = Ltil`
  unfold hhatMidSmAmp hhatSmoothAmp
  dsimp only
  have hTu0' : fctInnerT c V u₀ = τ₀ := hTu0
  change (((Real.exp (hhatMidRho K4 c L α * u₀ ^ 2 / 4) * hhatMidRsm K4 c L α u₀ *
      hhatMidTderivRatio K4 c L α u₀ : ℝ) : ℂ) *
    (Complex.exp (binetDiff c (Complex.I * ((fctInnerT c V u₀ : ℝ) : ℂ)) +
      ((vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V u₀) : ℝ) : ℂ)) *
    fctPhiHatAtK .ce K4 (-1) c L1 α (1 - ((fctInnerT c V u₀ : ℝ) : ℂ) * Complex.I) *
    (((Real.cosh (π * fctInnerT c V u₀ / 2) ^ 2)⁻¹ : ℝ) : ℂ) *
    ((hhatSqrtProfile (fctInnerT c V u₀) : ℝ) : ℂ))) = _
  rw [hTu0', hρ_eq, Complex.exp_add]
  have hreal_factor :
      Real.exp Ltil * hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ *
        Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) *
        (Real.cosh (π * τ₀ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ₀ =
      Real.exp (Ltil - uctM τ₀) * Real.sqrt (Ltil / uctM τ₀) *
        Real.sqrt (uctMderiv τ₀ / (-Φ'')) *
        (hhatIoscD h c (uctM τ₀) / uctIflHhat (uctM τ₀)) := by
    -- Unfold `hhatIoscD` and `uctIoscH / uctIflHhat`, cancelling `exp(Ltil)`, `exp(v(τ₀))`, `(cosh²)⁻¹`
    have hIosc_eq : hhatIoscD h c (uctM τ₀) / uctIflHhat (uctM τ₀) =
        Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) *
          (uctIoscH (uctM τ₀) / uctIflHhat (uctM τ₀)) := by
      unfold hhatIoscD
      have htau : FormalResearch.CohnElkies.tau0 (uctM τ₀) = τ₀ := tau0_ceEll hτ0_pos
      rw [htau, mul_div_assoc]
    rw [hIosc_eq, uctIoscH_div_uctIflHhat_eq hτ0_pos]
    -- Reduce to proving the pure square-root identity
    have hsqrt_id :
        hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ * hhatSqrtProfile τ₀ =
        (π / Real.sqrt 3) * Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')) *
          Real.sqrt (uctM τ₀) / uctMderiv τ₀ := by
      have hVY_pos : 0 < V (fctInnerY c u₀) := by
        have hTdef : fctInnerT c V u₀ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u₀ * V (fctInnerY c u₀) := rfl
        have hu0_pos : 0 < u₀ := by dsimp only [u₀]; unfold hhatMidSaddleU; positivity
        have hfac : 0 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u₀ := by positivity
        nlinarith [hTdef, hTu0', hτ0_pos]
      have hRsm_pos : 0 < hhatMidRsm K4 c L α u₀ := by
        unfold hhatMidRsm; exact Real.rpow_pos_of_pos (div_pos hVY_pos hV0_pos) _
      have hT0_pos : 0 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * V 0 := by positivity
      have hTr_eq : hhatMidTderivRatio K4 c L α u₀ =
          T'0 / ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * V 0) := by
        unfold hhatMidTderivRatio
        dsimp only [T'0, V, S, q]
        have h2c : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) ≠ 0 := by positivity
        field_simp [hV0_pos.ne', h2c]
      have hTr_pos : 0 < hhatMidTderivRatio K4 c L α u₀ := by rw [hTr_eq]; exact div_pos hT'0_pos hT0_pos
      have hP_pos : 0 < hhatSqrtProfile τ₀ := by
        unfold hhatSqrtProfile
        rw [ite_eq_right_iff.mpr fun h => absurd h hτ0_pos.ne', abs_of_pos hτ0_pos]
        exact Real.sqrt_pos.mpr (div_pos hτ0_pos (mul_pos (by positivity) (uctMderiv_pos hτ0_pos)))
      have hm0_pos : 0 < uctM τ₀ := uctM_pos hτ0_pos
      have hmd_pos : 0 < uctMderiv τ₀ := uctMderiv_pos hτ0_pos
      refine (sq_eq_sq₀ (by positivity) (by have := Real.pi_pos; positivity)).mp ?_
      -- Square of LHS
      have hRsm_sq : hhatMidRsm K4 c L α u₀ ^ 2 = V 0 / V (fctInnerY c u₀) := by
        unfold hhatMidRsm
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hVY_pos hV0_pos).le]
        norm_num [Real.rpow_neg_one, inv_div]
      have hT'0_sq : T'0 ^ 2 = c⁻¹ * Real.sqrt v / (-Φ'') := by
        rw [eq_div_iff hΦ2_pos.ne', mul_comm]; exact hΦ2_T2
      have hTr_sq : hhatMidTderivRatio K4 c L α u₀ ^ 2 =
          (c⁻¹ * Real.sqrt v / (-Φ'')) / ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * V 0 ^ 2) := by
        rw [hTr_eq, div_pow, hT'0_sq, mul_pow, mul_pow,
          ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]
        norm_num
      have hτ0_fac : τ₀ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (2 * Real.sqrt v) * V (fctInnerY c u₀) := by
        rw [← hTu0']; rfl
      have hP_sq : hhatSqrtProfile τ₀ ^ 2 =
          π ^ 2 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (2 * Real.sqrt v) * V (fctInnerY c u₀)) /
            (6 * uctMderiv τ₀) := by
        rw [hhatSqrtProfile_sq hτ0_pos]; congr 2
      have hv_ã : v = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * ã := by
        dsimp only [v, ã, S]; unfold winUhatK fctKappa; ring
      have hpow2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (-(4 / 3 : ℝ)) = 2 := by
        have h1 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        have hne : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≠ 0 := by positivity
        calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (-(4 / 3 : ℝ))
            = 2 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) / (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by ring
          _ = 2 := by rw [h1, mul_div_cancel_right₀ _ hne]
      have hpowc : c⁻¹ * c ^ (-(1 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) / c ^ (-(2 / 3 : ℝ)) = 1 := by
        have hne : c ^ (-(2 / 3 : ℝ)) ≠ 0 := by positivity
        have h1 : c⁻¹ * c ^ (-(1 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
        rw [h1, div_self hne]
      have hLHS_sq : (hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ * hhatSqrtProfile τ₀) ^ 2 =
          (π ^ 2 / 3) * Ltil / ((-Φ'') * uctMderiv τ₀) := by
        rw [mul_pow, mul_pow, hRsm_sq, hTr_sq, hP_sq]
        have hsqv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
        have h2ne : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≠ 0 := by positivity
        have hcne : c ^ (-(2 / 3 : ℝ)) ≠ 0 := by positivity
        calc (V 0 / V (fctInnerY c u₀)) *
              ((c⁻¹ * Real.sqrt v / (-Φ'')) / ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * V 0 ^ 2)) *
              (π ^ 2 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * (2 * Real.sqrt v) * V (fctInnerY c u₀)) /
                (6 * uctMderiv τ₀))
            = (π ^ 2 / 6) *
              (((2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2 / (2 : ℝ) ^ (-(4 / 3 : ℝ))) *
                (c⁻¹ * c ^ (-(1 / 3 : ℝ)) / c ^ (-(2 / 3 : ℝ))) * (Real.sqrt v * Real.sqrt v) / V 0) /
              ((-Φ'') * uctMderiv τ₀) := by
                field_simp [hV0_pos.ne', hVY_pos.ne', hΦ2_pos.ne', hmd_pos.ne', h2ne, hcne]
          _ = (π ^ 2 / 6) *
              (((2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (-(4 / 3 : ℝ))) *
                (c⁻¹ * c ^ (-(1 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) / c ^ (-(2 / 3 : ℝ))) * (ã / V 0)) /
              ((-Φ'') * uctMderiv τ₀) := by
                rw [hsqv, hv_ã]; ring
          _ = (π ^ 2 / 3) * Ltil / ((-Φ'') * uctMderiv τ₀) := by
                rw [hpow2, hpowc, hã_V0]; ring
      -- Square of RHS
      have hRHS_sq : ((π / Real.sqrt 3) * Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')) *
          Real.sqrt (uctM τ₀) / uctMderiv τ₀) ^ 2 =
          (π ^ 2 / 3) * Ltil / ((-Φ'') * uctMderiv τ₀) := by
        have halg : ∀ a b d e : ℝ, 0 < a → 0 < b → 0 < d → 0 < e →
            ((π / Real.sqrt 3) * Real.sqrt (a / b) * Real.sqrt (d / e) * Real.sqrt b / d) ^ 2 =
              (π ^ 2 / 3) * a / (e * d) := fun a b d e ha hb hd he => by
          rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (div_nonneg ha.le hb.le),
            Real.sq_sqrt (div_nonneg hd.le he.le),
            Real.sq_sqrt hb.le]
          field_simp [hb.ne', hd.ne', he.ne']
        exact halg Ltil (uctM τ₀) (uctMderiv τ₀) (-Φ'') hLtil_pos hm0_pos hmd_pos hΦ2_pos
      rw [hLHS_sq, hRHS_sq]
    have hexp_split : Real.exp (Ltil - uctM τ₀) * Real.exp (uctM τ₀) = Real.exp Ltil := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp Ltil * hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ *
          Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) *
          (Real.cosh (π * τ₀ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ₀
        = Real.exp Ltil * Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) *
          (Real.cosh (π * τ₀ / 2) ^ 2)⁻¹ *
          (hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ * hhatSqrtProfile τ₀) := by ring
      _ = (Real.exp (Ltil - uctM τ₀) * Real.exp (uctM τ₀)) *
          Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) *
          (Real.cosh (π * τ₀ / 2) ^ 2)⁻¹ *
          ((π / Real.sqrt 3) * Real.sqrt (Ltil / uctM τ₀) * Real.sqrt (uctMderiv τ₀ / (-Φ'')) *
            Real.sqrt (uctM τ₀) / uctMderiv τ₀) := by rw [← hexp_split, hsqrt_id]
      _ = _ := by ring
  rw [← Complex.ofReal_exp]
  have hre_collect :
      (((Real.exp Ltil * hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ : ℝ) : ℂ) *
        (Complex.exp (binetDiff c (Complex.I * (τ₀ : ℂ))) *
          ((Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) : ℝ) : ℂ) *
          fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ₀ : ℂ) * Complex.I) *
          (((Real.cosh (π * τ₀ / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile τ₀ : ℝ) : ℂ))) =
      (((Real.exp Ltil * hhatMidRsm K4 c L α u₀ * hhatMidTderivRatio K4 c L α u₀ *
          Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ₀) *
          (Real.cosh (π * τ₀ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ₀ : ℝ) : ℂ)) *
        Complex.exp (binetDiff c (Complex.I * (τ₀ : ℂ))) *
        fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ₀ : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hre_collect, hreal_factor]

/-- info: 'FormalResearch.SignUncertainty.mid_chart_saddle_geomK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.mid_chart_saddle_geomK

/-- info: 'FormalResearch.SignUncertainty.hhatMid_saddle_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_saddle_id

end FormalResearch.SignUncertainty
