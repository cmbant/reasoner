/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidSaddle
public import FormalResearch.SignUncertainty.FctCfuTheta

/-!
# Middle-band `warpSqDensity` split and prefactor bounds (`fct:warp-mid`)

Leaf helper module for `FctWarpMidSaddleJac.lean`, `FctWarpMidModel.lean`, and `FctWarpMidNewton.lean`:
* `mid_warpSqDensity_split`: exact inner/outer decomposition of `warpSqDensity` on the middle band
  `Sw c^{-2/3} ≤ L ≤ 3 * physDelta c` (`900 ≤ Sw`), together with `winP0`, `warpSqOut`, and
  `κ_L := (1/Nc) * |C_Ai| * c^{-5/6} * winP0 / (L - L1)` bounds.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.FctSym FormalResearch.Asymptotics FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-! ### 1. Continuity of `winMuMix`, middle-band `warpSqDensity` split, and prefactor bounds -/

private lemma mid_contDiff_v1K (kind : StripKernelChoice) {K4 c : ℝ} (hK4 : 1 ≤ K4) (hc0 : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) :
    ContDiff ℝ (⊤ : ℕ∞) (v1 kind K4 c (c ^ (-(1 / 4 : ℝ)))) := by
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  have hcd := (hmain hK4 hc0 hτ₁ hτD hcτ (show |(0 : ℝ)| ≤ τ₁ ^ 2 by rw [abs_zero]; positivity)).1
  change ContDiff ℝ (⊤ : ℕ∞) (fun t => v1Base kind c τ₁ t + K4 * v1Marg c τ₁ t)
  exact hcd.2.2.2.1.add (contDiff_const.mul hcd.2.2.2.2.1)

lemma mid_winMuMix_continuousOnK (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c L1 L α : ℝ},
      kindEps kind ε → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      (concreteEll1 ε c L, (1 : ℝ), α) ∈ (concreteBoxSK kind K4 ε c).Ω →
      pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
      FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α) →
      ContinuousOn (winMuMixK kind K4 ε c L1 L α) (Icc 0 (fctUc c)) := by
  obtain ⟨_, c_pk, _, _, hpk⟩ := fctInner_phiKillDivM_sym (pbKV_nonnegK kind)
  obtain ⟨_, _, hbin⟩ := fctInner_binet_sym (pbKV_nonnegK kind)
  obtain ⟨_, _, hBT⟩ := fctInnerT_sym_bounds (pbKV_nonnegK kind)
  obtain ⟨δH, _, hδH_pos, _, _, hH_jc, _⟩ := fctH_spec
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ c_pk ≤ c ∧ c ^ (-(1 / 2 : ℝ)) < δH / 6 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _) ?_)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (Iio_mem_nhds (by positivity))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨max 15000 c₀, le_max_left _ _, fun {ε c L1 L α} hε hc hτD hK4τ hqΩ hKV hjets_V => ?_⟩
  obtain ⟨hc15, hcpk, hδH_c⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  set S := concreteBoxSK kind K4 ε c
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  set q := (concreteEll1 ε c L, (1 : ℝ), α)
  set V := concreteInnerVK kind K4 ε c L α
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁_sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hT_cont : ContinuousOn (fctInnerT c V) (Icc 0 (fctUc c)) := (hBT hc1 hKV hjets_V).1.continuousOn
  have hY_cont : Continuous (fctInnerY c) := by unfold fctInnerY; fun_prop
  have hO : IsOpen (S.Ω ×ˢ Yint) := S.hΩ.prod isOpen_Ioo
  have hSV_cd : ContDiffOn ℝ 16 S.V (S.Ω ×ˢ Yint) := (S.V_jc (by norm_num : (4 : ℝ) ≤ 4)).1
  have hSV_y : ContinuousOn (fun y => S.V (q, y)) Yint :=
    hSV_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hqΩ, hy⟩
  have hSV'_y : ContinuousOn (fun y => fderiv ℝ S.V (q, y) (0, 1)) Yint := by
    have hfd : ContDiffOn ℝ 15 (fun x => fderiv ℝ S.V x) (S.Ω ×ˢ Yint) :=
      hSV_cd.fderiv_of_isOpen hO (by norm_num)
    exact (hfd.continuousOn.clm_apply continuousOn_const).comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hqΩ, hy⟩
  have hmapsY : MapsTo (fctInnerY c) (Icc 0 (fctUc c)) Yint := fun u hu => by
    have h35 := fctInnerY_mem_35 hc1 hu; exact ⟨by linarith [h35.1], by linarith [h35.2]⟩
  have hJ_cont : ContinuousOn (fun u => ((Jfun S.V fctH (τ₁ ^ 2) (q, fctInnerY c u) : ℝ) : ℂ))
      (Icc 0 (fctUc c)) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have hH_maps : MapsTo (fun y => τ₁ ^ 2 * (y * S.V (q, y) ^ 2)) Yint (Ioo (-δH) δH) := fun y hy => by
      have hVb := S.V_bounds (⟨hqΩ, hy⟩ : (q, y) ∈ S.Ω ×ˢ Yint)
      have hV2 : S.V (q, y) ^ 2 ≤ 36 / 25 := by nlinarith only [hVb.1, hVb.2]
      have hy2 : |y| < 3.6 := abs_lt.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
      have hprod : |τ₁ ^ 2 * (y * S.V (q, y) ^ 2)| < 6 * τ₁ ^ 2 := by
        have h1 : |y| * S.V (q, y) ^ 2 < 6 := by nlinarith only [abs_nonneg y, hy2, hV2, hVb.1]
        rw [abs_mul, abs_of_nonneg (sq_nonneg τ₁), abs_mul, abs_of_nonneg (sq_nonneg (S.V (q, y)))]
        exact (mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hτ₁_pos)).trans_eq (mul_comm _ 6)
      exact abs_lt.mp (hprod.trans (by rw [hτ₁_sq]; linarith only [hδH_c]))
    have hJ_y : ContinuousOn (fun y => Jfun S.V fctH (τ₁ ^ 2) (q, y)) Yint := by
      unfold Jfun
      have hVne : ∀ y ∈ Yint, S.V (q, y) ≠ 0 := fun y hy => by
        have := (S.V_bounds (⟨hqΩ, hy⟩ : (q, y) ∈ S.Ω ×ˢ Yint)).1; linarith only [this]
      have hH_c : ContinuousOn fctH (Ioo (-δH) δH) := hH_jc.1.continuousOn
      have harg_c : ContinuousOn (fun y => τ₁ ^ 2 * (y * S.V (q, y) ^ 2)) Yint :=
        continuousOn_const.mul (continuousOn_id.mul (hSV_y.pow 2))
      change ContinuousOn (fun y => (1 + 2 * (y * (fderiv ℝ S.V (q, y)) (0, 1)) * (S.V (q, y))⁻¹) *
        (S.V (q, y) * (S.V (q, 0))⁻¹) ^ (1 / 2 : ℝ) * fctH (τ₁ ^ 2 * (y * S.V (q, y) ^ 2))) Yint
      refine ((continuousOn_const.add ((continuousOn_const.mul (continuousOn_id.mul hSV'_y)).mul
        (hSV_y.inv₀ hVne))).mul
        (ContinuousOn.rpow_const (hSV_y.mul continuousOn_const)
          (fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))).mul
        (hH_c.comp harg_c hH_maps)
    exact hJ_y.comp hY_cont.continuousOn hmapsY
  have hv1_cont : Continuous (v1 kind K4 c τ₁) := (mid_contDiff_v1K kind hK4 hc0 hτD).continuous
  have hbin_cont : ContinuousOn (fun u => binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ)))
      (Icc 0 (fctUc c)) := (hbin hc1 hKV hjets_V).1.continuousOn
  have hexp_cont : ContinuousOn (fun u => Complex.exp (-((K4 * (fctInnerT c V u) ^ 4 : ℝ) : ℂ) +
      ((v1 kind K4 c τ₁ (fctInnerT c V u) : ℝ) : ℂ) +
      ((α * (fctInnerT c V u) ^ 2 : ℝ) : ℂ) +
      binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ)))) (Icc 0 (fctUc c)) := by
    refine ContinuousOn.cexp (((((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul (continuousOn_id.pow 4)).comp hT_cont (mapsTo_univ _ _))).neg).add
      (Complex.continuous_ofReal.comp_continuousOn (hv1_cont.continuousOn.comp hT_cont (mapsTo_univ _ _)))).add
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul (continuousOn_id.pow 2)).comp hT_cont (mapsTo_univ _ _)))).add hbin_cont)
  have hpk_cont : ContinuousOn (fun u => (1 : ℂ) - (L1 : ℂ) *
      phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)) (Icc 0 (fctUc c)) :=
    continuousOn_const.sub (continuousOn_const.mul (hpk hcpk hjets_V).1.continuousOn)
  exact (hJ_cont.mul hexp_cont).mul hpk_cont

lemma mid_winMuMix_continuousOn {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c L1 L α : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      (concreteEll1 ε c L, (1 : ℝ), α) ∈ (concreteBoxS K4 ε c).Ω →
      pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
      FctVJets pbKV c (concreteInnerV K4 ε c L α) →
      ContinuousOn (winMuMix K4 ε c L1 L α) (Icc 0 (fctUc c)) :=
  mid_winMuMix_continuousOnK StripKernelChoice.star hK4

/-- Kind-indexed middle-band splitting of `warpSqDensityK` and prefactor comparisons (`fct:warp-mid`), carrying
`n_c = fctNinvK kind h ε c = R(1)/N_c`. -/
theorem mid_warpSqDensity_splitK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) {Sw : ℝ} (hSw : 900 ≤ Sw) :
    ∃ (c_fl_lo c_fl_hi C_out c₀ : ℝ), 0 < c_fl_lo ∧ c_fl_lo ≤ c_fl_hi ∧ 0 ≤ C_out ∧ 15000 ≤ c₀ ∧
      ∀ {ε c L : ℝ}, kindEps kind ε → c₀ ≤ c →
        Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
        MidBandGeomK kind h ε c L Sw ∧
        let L1 := fctWarpL1K kind h ε c
        let α := fctWarpAlphaK kind h ε c
        let v := -winUhatK kind K4 ε c α L
        let κL := fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * winP0K kind K4 ε c L α / (L - L1)
        warpSqDensityK kind K4 ε c L1 α (fctXi1 L) =
          winP0K kind K4 ε c L α * (airyAi (-v)) ^ 2 + winRSqInK kind K4 ε c L1 α L + warpSqOutK kind K4 ε c L1 α L ∧
        |warpSqOutK kind K4 ε c L1 α L| ≤ C_out * c ^ (-(85 / 24 : ℝ)) ∧
        (2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) ≤ κL ∧
        κL ≤ (4 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) ∧
        c_fl_lo * (c⁻¹ * uctIfl L) ≤ κL * v ^ (-(1 / 2 : ℝ)) ∧
        κL * v ^ (-(1 / 2 : ℝ)) ≤ c_fl_hi * (c⁻¹ * uctIfl L) ∧
        fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1) ≤ 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * L⁻¹ := by
  obtain ⟨c_mg, _, hmg⟩ := mid_band_geom_propsK kind hK4 h hSw
  obtain ⟨c_mu, _, hmu_cont⟩ := mid_winMuMix_continuousOnK kind hK4
  obtain ⟨_, c_χ, hB2⟩ := fctInnerB2 outerChiIn_cutoff (pbKV_nonnegK kind)
  obtain ⟨C_out, c_sh, hCout0, _, hsh⟩ := warpSqOutComplex_boundsK kind
  obtain ⟨C_u, c_u, _, _, hu_err⟩ := win_zero_a1_errK kind hK4 h
  obtain ⟨C_N, c_N, hCN⟩ := fctSplittingNorm_of_descentK kind (fctDescent_uncondK kind hK4 h)
  set c_v_lo : ℝ := (1 / 2 : ℝ) * (100 / 95) * (2 : ℝ) ^ (-(2 / 3 : ℝ))
  set c_v_hi : ℝ := 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hcvlo_pos : 0 < c_v_lo := by positivity
  have hcvhi_pos : 0 < c_v_hi := by positivity
  set c_fl_lo : ℝ := ((2 / 3 : ℝ) * (ceK / ceCs) / uctAlphaFl) * c_v_hi ^ (-(3 / 2 : ℝ))
  set c_fl_hi : ℝ := ((4 / 3 : ℝ) * (ceK / ceCs) / (0.97 * uctAlphaFl)) * c_v_lo ^ (-(3 / 2 : ℝ))
  have hcfl_lo_pos : 0 < c_fl_lo := by
    have := ceK_pos; have := ceCs_pos; have := uctAlphaFl_pos; positivity
  have hcfl_le : c_fl_lo ≤ c_fl_hi := by
    have hcv_le : c_v_lo ≤ c_v_hi := by dsimp only [c_v_lo, c_v_hi]; gcongr <;> norm_num
    have hrpow : c_v_hi ^ (-(3 / 2 : ℝ)) ≤ c_v_lo ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hcvlo_pos hcv_le (by norm_num)
    have hce : 0 ≤ ceK / ceCs := div_nonneg ceK_pos.le ceCs_pos.le
    have hfl := uctAlphaFl_pos
    have hfl_le : 0.97 * uctAlphaFl ≤ uctAlphaFl := by linarith only [hfl]
    have hnum_le : (2 / 3 : ℝ) * (ceK / ceCs) / uctAlphaFl ≤ (4 / 3 : ℝ) * (ceK / ceCs) / (0.97 * uctAlphaFl) :=
      div_le_div₀ (by positivity) (by linarith only [hce]) (by positivity) hfl_le
    exact mul_le_mul hnum_le hrpow (Real.rpow_nonneg hcvhi_pos.le _) (by positivity)
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (8 : ℝ) ^ 6 ≤ c ∧ c_mg ≤ c ∧ c_mu ≤ c ∧ c_χ ≤ c ∧ c_sh ≤ c ∧
      c_u ≤ c ∧ c_N ≤ c ∧
      pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.02 ∧
      (1 + pbcVK kind * pbC0K kind / warpTauStar * c ^ (-(1 / 2 : ℝ))) ≤ 1.05 ∧
      (0.95 : ℝ) ≤ (1 - pbcVK kind * pbC0K kind / warpTauStar * c ^ (-(1 / 2 : ℝ))) ∧
      |C_N| * c ^ (-1 : ℝ) ≤ 0.1 ∧
      C_u * c ^ (-(4 / 3 : ℝ)) ≤ 1 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _)
      (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))))))))))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbcVK kind * pbC0K kind)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbcVK kind * pbC0K kind / warpTauStar))
      rw [mul_zero, add_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (pbcVK kind * pbC0K kind / warpTauStar))
      rw [mul_zero, sub_zero] at ht; exact ht.eventually (Ici_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop zero_lt_one).const_mul |C_N|
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds (by norm_num))
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).const_mul C_u
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨c_fl_lo, c_fl_hi, C_out, max 15000 c₀, hcfl_lo_pos, hcfl_le, hCout0, le_max_left _ _,
    fun {ε c L} hε hc hL_Sw hL_3δ => ?_⟩
  obtain ⟨hc86, hcmg, hcmu, hcχ, hcsh, hcu, hcN, hV0_sm, hVτ_hi, hVτ_lo, hCN_sm, hCu_1⟩ :=
    hc₀ c ((le_max_right _ _).trans hc)
  have hg := hmg hε hcmg hL_Sw hL_3δ
  refine ⟨hg, ?_⟩
  set L1 := fctWarpL1K kind h ε c
  set α := fctWarpAlphaK kind h ε c
  set S := concreteBoxSK kind K4 ε c
  set V := concreteInnerVK kind K4 ε c L α
  set û := winUhatK kind K4 ε c α L
  set v := -û
  have hc0 := hg.hc0
  have hc1 : 1 ≤ c := by linarith only [hg.hc15000]
  have hεpm : ε = 1 ∨ ε = -1 := kindEps_disj kind hε
  have hvalid : concreteBoxValidK kind K4 ε c := ⟨hK4, hε, hc0, hg.hτD_lim, hg.hK4τ⟩
  obtain ⟨_, _, _, hSΩ, _, _, hSε, hScV, hPB, _⟩ := concreteBox_specK kind hvalid
  have hqΩ : (concreteEll1 ε c L, (1 : ℝ), α) ∈ S.Ω := by
    rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le (hg.hdom_all L (right_mem_Icc.mpr hg.hL1_le))
  obtain ⟨hT_mono, hT_img, hT_lo, hT_deriv⟩ :=
    fctInnerT_deriv_and_imageK kind hc0 hg.hKV_small hg.hjets_V hqΩ hg.heq_V
  have hb2 := hB2 c hcχ _ hg.hjets_V
  have hint_full : IntegrableOn (fun τ : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
      fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I)) (Ioi 0) := by
    have hfull0 := integrableOn_fctWarpIntegrandK kind hK4 hεpm hc1 hg.hτD L1 α
    have hm_eq : ∀ τ : ℝ, mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((c * (L - L1) * τ : ℝ) : ℂ)) * fctWarpIntegrandK kind K4 ε c L1 α τ := fun τ => by
      rw [mellinK0_fctXi1_shift (L1 := L1)]; unfold fctWarpIntegrandK; ring
    have hce : Continuous (fun τ : ℝ => Complex.exp (Complex.I * ((c * (L - L1) * τ : ℝ) : ℂ))) :=
      Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have hmeas : AEStronglyMeasurable (fun τ : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
        fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I)) (volume.restrict (Ioi 0)) :=
      (hce.aestronglyMeasurable.mul hfull0.aestronglyMeasurable).congr (ae_of_all _ fun τ => (hm_eq τ).symm)
    exact hfull0.integrable.mono hmeas (ae_of_all _ fun τ => by
      rw [hm_eq τ, norm_mul,
        show ‖Complex.exp (Complex.I * ((c * (L - L1) * τ : ℝ) : ℂ))‖ = 1 by
          simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (c * (L - L1) * τ), one_mul])
  have hα_2τ : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have hsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have hgα : |α| ≤ c ^ (-(1 / 2 : ℝ)) := hg.hα
    rw [hsq]; linarith only [hgα, Real.rpow_nonneg hc0.le (-(1 / 2 : ℝ))]
  have hL1_c12 : |L1| ≤ c ^ (-(1 / 2 : ℝ)) := by
    have h1 : (0 : ℝ) < L1 := hg.hL1_pos
    have h23 : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hc16_8 : 8 * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h12 : 8 ^ 6 ≤ (c ^ ((1 : ℝ) / 6)) ^ 6 := by
        rw [← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]; norm_num
        linarith only [hc86]
      have hle : 8 ≤ c ^ ((1 : ℝ) / 6) := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h12
      rw [Real.rpow_neg hc0.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hle
    rw [abs_of_pos h1]
    calc L1 ≤ 8 * c ^ (-(2 / 3 : ℝ)) := hg.hL1_bd
      _ = (8 * c ^ (-(1 / 6 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [h23]; ring
      _ ≤ 1 * c ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = c ^ (-(1 / 2 : ℝ)) := one_mul _
  have hell_255 : concreteEll1 ε c L < 2.55 := lt_trans hg.hell_L.2 (by norm_num)
  have hsh_L := hsh hK4 hε hcsh hg.hτD hg.hK4τ hL1_c12 hα_2τ hell_255
  have hint_out := hsh_L.1
  have hout_bd : |warpSqOutK kind K4 ε c L1 α L| ≤ C_out * c ^ (-(85 / 24 : ℝ)) := by
    unfold warpSqOutK
    have hre : ‖(warpSqOutComplexK kind K4 ε c L1 α L).re‖ ≤ ‖warpSqOutComplexK kind K4 ε c L1 α L‖ :=
      Complex.abs_re_le_norm _
    have hpre_nn : 0 ≤ c ^ (1 / 3 : ℝ) / π := by have := Real.pi_pos; positivity
    have hpre_le : c ^ (1 / 3 : ℝ) / π ≤ c ^ (1 / 3 : ℝ) :=
      div_le_self (Real.rpow_nonneg hc0.le _) (by have := Real.pi_gt_three; linarith)
    have hnorm : |c ^ (1 / 3 : ℝ) / π * (warpSqOutComplexK kind K4 ε c L1 α L).re| ≤
        c ^ (1 / 3 : ℝ) * (C_out * c ^ (-(31 / 8 : ℝ))) := by
      rw [abs_mul, abs_of_nonneg hpre_nn]
      exact mul_le_mul hpre_le ((Real.norm_eq_abs _ ▸ hre).trans hsh_L.2.2.1) (abs_nonneg _)
        (Real.rpow_nonneg hc0.le _)
    have hpow_eq : c ^ (1 / 3 : ℝ) * (C_out * c ^ (-(31 / 8 : ℝ))) = C_out * c ^ (-(85 / 24 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hc0]; congr 2; norm_num
    exact hnorm.trans_eq hpow_eq
  have hint_in : IntegrableOn (fun τ : ℝ => ((1 - outerChiOut c τ : ℝ) : ℂ) *
      (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I))) (Ioi 0) := by
    have heq : (fun τ : ℝ => ((1 - outerChiOut c τ : ℝ) : ℂ) *
          (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I))) =
        fun τ : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I) -
          ((outerChiOut c τ : ℝ) : ℂ) * (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
            fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I)) := by
      ext τ; push_cast; ring
    rw [heq]; exact hint_full.sub hint_out
  have hsplit : ∫ τ in Ioi (0 : ℝ), mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) *
        fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I) =
      (∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I))) +
      warpSqOutComplexK kind K4 ε c L1 α L := by
    unfold warpSqOutComplexK
    rw [← MeasureTheory.integral_add hint_in hint_out]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    push_cast; ring
  have hf_cont : ContinuousOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u)
      (Icc 0 (fctUc c)) :=
    (hb2.2.2.1.1.continuousOn).mul (hmu_cont hε hcmu hg.hτD hg.hK4τ hqΩ hg.hKV_small hg.hjets_V)
  have hS_lim := fctS_extUc_eq (c := c) (û := û) hc0 hf_cont
  have hin_eq : ((warpN0 c : ℝ) : ℂ) * ∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
      ((warpNuK kind K4 ε c L α : ℝ) : ℂ) *
        fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u)) := by
    rw [hS_lim.fctS_eq, fctInner_split_integral hc0 hT_mono hT_img hT_lo.1 hT_deriv,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hT_lt : fctInnerT c V u < 2 * c ^ (-(1 / 4 : ℝ)) :=
      lt_trans (hT_mono (Ioo_subset_Icc_self hu) ⟨(fctUc_pos hc0).le, le_rfl⟩ hu.2) hb2.2.1
    have hT_pos : 0 < fctInnerT c V u := (hT_img ▸ mem_image_of_mem (fctInnerT c V) hu).1
    have hVjets' : FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α) := hg.hjets_V
    have hVeq' : ∀ Y ∈ Icc (0 : ℝ) 3.5, concreteInnerVK kind K4 ε c L α Y =
        (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), Y) := hg.heq_V
    have hph := fctInnerT_phase_eqK kind (α := α) hvalid (hg.hdom_all L (right_mem_Icc.mpr hg.hL1_le))
      hg.hKV_small hVjets' hVeq' (Ioo_subset_Icc_self hu) hT_lt.le
    have hα_τ₁ : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [show (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num]; exact hg.hα
    have hamp := concreteEdgeAmpK_inner kind (L1 := L1) hK4 hc0 hg.hτD hα_τ₁ hT_pos hT_lt.le
    have hjac := fctInner_edge_jac_eqK kind (K4 := K4) (ε := ε) (c := c) (L1 := L) (α := α) (u := u)
      hc0 hg.hτ1_14 hg.hKV_small hg.hjets_V hg.heq_V hu hT_lt
    have hjac_c := congrArg (fun r : ℝ => (r : ℂ)) hjac
    have hpk : phiKill (c ^ (-(1 / 12 : ℝ))) ((fctInnerT c V u : ℂ) * Complex.I) / (uctM (fctInnerT c V u) : ℂ) =
        phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u) := by
      unfold phiKillDivM; simp only [hT_pos.ne', ↓reduceIte]
    rw [mellin_fctWarpA_eq_edgeK kind hε hc0 hT_pos, outerPhi_eq_concretePhiTildeK kind hT_pos, hph, hamp]
    simp_rw [mul_div_assoc, hpk]
    have hexp_eq : Complex.exp (Complex.I * ((-(û * u + u ^ 3 / 12) - π / 4 : ℝ) : ℂ)) =
        Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [winMuMixK, V, S, û, winUhatK]
    rw [show -fctKappa c * fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, fctWarpAlphaK kind h ε c) =
        winUhatK kind K4 ε c α L from rfl]
    rw [show winUhatK kind K4 ε c α L = û from rfl]
    rw [hexp_eq]
    set T' : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) *
      (V (fctInnerY c u) + 2 * fctInnerY c u * fderiv ℝ S.V ((concreteEll1 ε c L, 1, α), fctInnerY c u) (0, 1))
    have h1 : ((warpN0 c * (π ^ 2 / 12) * Real.sqrt (uctMderiv (fctInnerT c V u) / (2 * uctM (fctInnerT c V u))) * T' : ℝ) : ℂ) =
        ((warpNuK kind K4 ε c L α * u ^ (-(1 / 2 : ℝ)) * Jfun S.V fctH ((c ^ (-(1 / 4 : ℝ))) ^ 2)
          ((concreteEll1 ε c L, 1, α), fctInnerY c u) : ℝ) : ℂ) := hjac_c
    calc ((warpN0 c : ℝ) : ℂ) *
          (((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
            (Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
              ((((π ^ 2 / 12 * Real.sqrt (uctMderiv (fctInnerT c V u) / (2 * uctM (fctInnerT c V u))) : ℝ) : ℂ)) *
                Complex.exp (-((K4 * fctInnerT c V u ^ 4 : ℝ) : ℂ) +
                  (v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V u) : ℂ) +
                  ((α * fctInnerT c V u ^ 2 : ℝ) : ℂ) + binetDiff c (Complex.I * (fctInnerT c V u : ℂ))) *
                ((1 : ℂ) - (L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)))) * ((T' : ℝ) : ℂ))
        = Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) *
            ((warpN0 c * (π ^ 2 / 12) * Real.sqrt (uctMderiv (fctInnerT c V u) / (2 * uctM (fctInnerT c V u))) * T' : ℝ) : ℂ) *
            ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
            Complex.exp (-((K4 * fctInnerT c V u ^ 4 : ℝ) : ℂ) +
              (v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V u) : ℂ) +
              ((α * fctInnerT c V u ^ 2 : ℝ) : ℂ) + binetDiff c (Complex.I * (fctInnerT c V u : ℂ))) *
            ((1 : ℂ) - (L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)) := by push_cast; ring
      _ = _ := by rw [h1]; push_cast; ring
  have hN0_pos : 0 < warpN0 c := by unfold warpN0; have := warpTauStar_ge; positivity
  have hin_div : (c ^ (1 / 3 : ℝ) / π) * (∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) *
        (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I))).re =
      ((c ^ (1 / 3 : ℝ) / π) / warpN0 c * warpNuK kind K4 ε c L α) *
        (fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u))).re := by
    have hI := congrArg (fun z : ℂ => ((warpN0 c)⁻¹ : ℂ) * z) hin_eq
    have hI2 : ∫ τ in Ioi (0 : ℝ), ((1 - outerChiOut c τ : ℝ) : ℂ) *
          (mellinK0 c ((τ : ℂ) * Complex.I) (fctXi1 L) * fctWarpAK kind K4 ε c L1 α ((τ : ℂ) * Complex.I)) =
        (((warpNuK kind K4 ε c L α / warpN0 c : ℝ) : ℂ)) *
          fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * winMuMixK kind K4 ε c L1 L α u)) := by
      calc ∫ τ in Ioi (0 : ℝ), _ = ((warpN0 c)⁻¹ : ℂ) * (((warpN0 c : ℝ) : ℂ) * ∫ τ in Ioi (0 : ℝ), _) := by
            rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hN0_pos.ne',
              Complex.ofReal_one, one_mul]
        _ = ((warpN0 c)⁻¹ : ℂ) * (((warpNuK kind K4 ε c L α : ℝ) : ℂ) * fctS û _) := hI
        _ = _ := by push_cast; ring
    have hre := congrArg Complex.re hI2
    rw [Complex.re_ofReal_mul] at hre
    rw [hre]; ring
  have hS1_re : (fctS û (fun _ => (1 : ℂ))).re = 2 * π ^ (3 / 2 : ℝ) * (airyAi (-v)) ^ 2 := by
    rw [(fctInnerSymbolsG0 û).fctS_eq]; unfold fctG0
    simp [Complex.sub_re, Complex.mul_re, v]
    left; norm_cast
  have hwarpSq_eq : warpSqDensityK kind K4 ε c L1 α (fctXi1 L) =
      winP0K kind K4 ε c L α * (airyAi (-v)) ^ 2 + winRSqInK kind K4 ε c L1 α L + warpSqOutK kind K4 ε c L1 α L := by
    unfold warpSqDensityK
    rw [hsplit, Complex.add_re, mul_add, hin_div]
    unfold winP0K winRSqInK warpSqOutK
    dsimp only []
    have hV_eq : concreteInnerVK kind K4 ε c L α = V := rfl
    have hS_eq : concreteBoxSK kind K4 ε c = S := rfl
    have hû_eq : -fctKappa c * fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α) = û := rfl
    rw [hV_eq, hS_eq, hû_eq, Complex.sub_re, hS1_re]
    ring
  -- Now prove the `κL` and `n_c` bounds
  have hτ₁_sq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hSV_bd : ∀ q' ∈ S.Ω, ∀ y ∈ Yint, |S.V (q', y) - warpTauStar| ≤ pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) := by
    intro q' hq' y hy
    have h0 := (S.out.2.2.2.2.2.2.2.2.2.1).2 0 (by norm_num) (q', y) ⟨hq', hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hScV, hSε, hτ₁_sq] at h0
    simpa only [ChartSetup.V, ChartSetup.D, tauStar_eq_dStar_inv, warpTauStar, mul_assoc] using h0
  have hV0_bd : |V 0 - warpTauStar| ≤ pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ)) := by
    have hq : V 0 = S.V ((concreteEll1 ε c L, (1 : ℝ), α), 0) := hg.heq_V 0 ⟨le_rfl, by norm_num⟩
    rw [hq]; exact hSV_bd _ hqΩ 0 ⟨by norm_num, by norm_num⟩
  have hnuL := warpNu_sub_one_leK kind (K4 := K4) (ε := ε) (L1 := L) (α := α) hc0 hV0_bd (by linarith only [hV0_sm])
  have hP0_eq : winP0K kind K4 ε c L α = (1 / 2 * Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) * warpNuK kind K4 ε c L α := by
    unfold winP0K
    rw [show (c ^ (1 / 3 : ℝ) / π) / warpN0 c * warpNuK kind K4 ε c L α * (2 * π ^ (3 / 2 : ℝ)) =
        ((c ^ (1 / 3 : ℝ) / π) / warpN0 c * (2 * π ^ (3 / 2 : ℝ))) * warpNuK kind K4 ε c L α by ring,
      win_pref_simp hc0]
  have hnorm_prod : |uctCAi| * c ^ (-(5 / 6 : ℝ)) * (1 / 2 * Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) *
      c ^ (1 / 6 : ℝ) * (fctKappa c * warpTauStar) = ceK / ceCs := by
    have hc_tot : c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 6 : ℝ) * c ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    have h2_tot : (2 : ℝ) ^ (5 / 3 : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]; norm_num
    have hτs_eq : warpTauStar = ceK / ceCs := by
      unfold warpTauStar ceK ceCs
      have h12 : (12 : ℝ) / π ^ 2 = (2 : ℝ) ^ 2 / (π ^ 2 / 3) := by ring
      rw [h12, Real.div_rpow (by positivity) (by have := Real.pi_pos; positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]; norm_num
    have huct_abs : |uctCAi| = (2 : ℝ) ^ (5 / 3 : ℝ) / (Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) := by
      unfold uctCAi
      have hden : 0 < Real.sqrt π * ceCs ^ (5 / 2 : ℝ) := by
        have := Real.pi_pos; have := ceCs_pos; positivity
      rw [neg_div, abs_neg, abs_of_pos (div_pos (by positivity) hden)]
    rw [huct_abs, hτs_eq]; unfold fctKappa
    have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have hcs : 0 < ceCs := ceCs_pos
    calc ((2 : ℝ) ^ (5 / 3 : ℝ) / (Real.sqrt π * ceCs ^ (5 / 2 : ℝ))) * c ^ (-(5 / 6 : ℝ)) *
          (1 / 2 * Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) *
          ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (ceK / ceCs))
        = ((2 : ℝ) ^ (5 / 3 : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) *
            (c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 6 : ℝ) * c ^ (2 / 3 : ℝ)) *
            ((Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) / (Real.sqrt π * ceCs ^ (5 / 2 : ℝ))) * (ceK / ceCs) := by ring
      _ = ceK / ceCs := by rw [h2_tot, hc_tot, div_self (by positivity)]; ring
  set fA : ℝ → ℝ := fun x => fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (x, α)
  have hcont_A : ContinuousOn fA (Icc L1 L) := fun x hx =>
    (((hPB.atil_contDiffAt (hg.hdom_all x hx)).differentiableAt (by simp)).continuousAt.comp_of_eq
      ((continuous_id.prodMk continuous_const).continuousAt (x := x)) rfl).continuousWithinAt
  have hderiv_A : ∀ x ∈ Ioo L1 L,
      HasDerivAt fA (S.V ((concreteEll1 ε c x, (1 : ℝ), α), S.A (concreteEll1 ε c x, (1 : ℝ), α))) x := by
    intro x hx
    have hx_dom : (x, α) ∈ concretePhaseDom (pbellMinK kind) ε c := hg.hdom_all x (Ioo_subset_Icc_self hx)
    have hfa := ((hPB.atil_contDiffAt hx_dom).differentiableAt (by simp)).hasFDerivAt
    have hγ : HasDerivAt (fun t : ℝ => (t, α)) (1, 0) x := by
      simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x α)
    have hc' := hfa.comp_hasDerivAt x hγ
    rw [((concreteBox_specK kind hvalid).2.2.2.2.2.2.2.2.2 (x, α) hx_dom).2.2.2.1] at hc'
    exact hc'
  obtain ⟨ξm, hξm, hmvt⟩ := exists_hasDerivAt_eq_slope fA _ hg.hL1_lt hcont_A hderiv_A
  have hξm_dom : (ξm, α) ∈ concretePhaseDom (pbellMinK kind) ε c := hg.hdom_all ξm (Ioo_subset_Icc_self hξm)
  have hqξ_Ω : (concreteEll1 ε c ξm, (1 : ℝ), α) ∈ S.Ω := by
    rw [hSΩ]; exact concreteEll1_mem_OmT hc0 (pbellMin_posK kind).le hξm_dom
  have hSA_mem : S.A (concreteEll1 ε c ξm, (1 : ℝ), α) ∈ Yint := S.A_mem hqξ_Ω
  have hSVξ_bd := hSV_bd _ hqξ_Ω _ hSA_mem
  have hτs_pos : 0 < warpTauStar := by have := warpTauStar_ge; linarith
  have hV_ratio : |S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar - 1| ≤
      pbcVK kind * pbC0K kind / warpTauStar * c ^ (-(1 / 2 : ℝ)) := by
    rw [show S.V _ / warpTauStar - 1 = (S.V _ - warpTauStar) / warpTauStar by field_simp [hτs_pos.ne'],
      abs_div, abs_of_pos hτs_pos]
    calc _ ≤ (pbcVK kind * pbC0K kind * c ^ (-(1 / 2 : ℝ))) / warpTauStar := div_le_div_of_nonneg_right hSVξ_bd hτs_pos.le
      _ = _ := by ring
  have hv_slope : fA L - fA L1 =
      (L - L1) * S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) := by
    have hne : L - L1 ≠ 0 := (sub_pos.mpr hg.hL1_lt).ne'
    calc fA L - fA L1 = (fA L - fA L1) / (L - L1) * (L - L1) := by field_simp [hne]
      _ = _ := by
        have hm : (fA L - fA L1) / (L - L1) = _ := hmvt.symm
        rw [hm]; ring
  set v1 : ℝ := -winUhatK kind K4 ε c α L1
  have hv_v1 : v - v1 = fctKappa c * (fA L - fA L1) := by
    dsimp only [v, û, v1, fA, S]; unfold winUhatK; ring
  have hv_v1_pos : 0 < v - v1 := by
    rw [hv_v1, hv_slope]
    have hV_lo : 0.95 * warpTauStar ≤ S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) := by
      have h1 := (abs_le.mp hV_ratio).1
      have h2 : 0.95 ≤ S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar := by
        linarith only [h1, hVτ_lo]
      exact (le_div_iff₀ hτs_pos).mp h2
    exact mul_pos (fctKappa_pos hc0) (mul_pos (sub_pos.mpr hg.hL1_lt) (by linarith only [hV_lo, hτs_pos]))
  have hv1_a1 : |v1 - abs (airyZero 1)| ≤ 1 := by
    have ha1 := airyZero_one
    have h1 : |winUhatK kind K4 ε c α L1 - airyZero 1| ≤ C_u * c ^ (-(4 / 3 : ℝ)) := (hu_err hε hcu).1
    have heq : v1 - |airyZero 1| = -(winUhatK kind K4 ε c α L1 - airyZero 1) := by
      rw [abs_of_neg (by linarith only [ha1.2])]; dsimp only [v1]; ring
    rw [heq, abs_neg]; exact h1.trans hCu_1
  have h100v : (100 : ℝ) ≤ v := hg.hv_lo
  have ha1_24 : |airyZero 1| ≤ 2.4 := by
    have := airyZero_one
    rw [abs_of_neg (by linarith only [this.2])]; linarith only [this.1]
  have hvasub_pos : 0 < v - |airyZero 1| := by linarith only [h100v, ha1_24]
  have hratio_v : (0.98 : ℝ) ≤ (v - v1) / (v - |airyZero 1|) ∧ (v - v1) / (v - |airyZero 1|) ≤ 1.02 := by
    have hdiff : |(v - v1) - (v - |airyZero 1|)| ≤ 1 := by
      rw [show (v - v1) - (v - |airyZero 1|) = -(v1 - |airyZero 1|) by ring, abs_neg]; exact hv1_a1
    have hsub : |(v - v1) / (v - |airyZero 1|) - 1| ≤ 1 / 97 := by
      rw [show (v - v1) / (v - |airyZero 1|) - 1 = ((v - v1) - (v - |airyZero 1|)) / (v - |airyZero 1|) by
        field_simp [hvasub_pos.ne'], abs_div, abs_of_pos hvasub_pos]
      exact div_le_div₀ zero_le_one hdiff (by norm_num) (by linarith only [h100v, ha1_24])
    have := abs_le.mp hsub
    constructor <;> linarith only [this.1, this.2]
  set κL := fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * winP0K kind K4 ε c L α / (L - L1)
  have hNc_bd : |fctNcK kind h ε c - 1| ≤ 0.1 := by
    have h' := hCN ε c hε hcN
    have hcinv : c⁻¹ ≤ c ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    calc |fctNcK kind h ε c - 1| ≤ C_N * c⁻¹ := h'
      _ ≤ |C_N| * c ^ (-1 : ℝ) := mul_le_mul (le_abs_self _) hcinv (inv_nonneg.mpr hc0.le) (abs_nonneg _)
      _ ≤ 0.1 := hCN_sm
  have hNc_pos : 0.9 ≤ fctNcK kind h ε c ∧ fctNcK kind h ε c ≤ 1.1 := by
    have := abs_le.mp hNc_bd; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  obtain ⟨_, hRC_hi, hRC_sub⟩ := fctRightConstK_facts kind hc1
  have hRC_lo99 : (0.99 : ℝ) ≤ fctRightConstK kind c := by
    have hci : 1 / c ≤ 0.01 := by rw [div_le_iff₀ hc0]; linarith only [hg.hc15000]
    linarith only [hRC_sub, hci]
  have hκ_id : κL * (v - v1) = (ceK / ceCs) * fctNinvK kind h ε c * warpNuK kind K4 ε c L α *
      (S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar) := by
    dsimp only [κL]
    rw [hv_v1, hv_slope, hP0_eq]
    have hLne : L - L1 ≠ 0 := (sub_pos.mpr hg.hL1_lt).ne'
    calc fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) *
          ((1 / 2 * Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) * warpNuK kind K4 ε c L α) / (L - L1) *
          (fctKappa c * ((L - L1) * S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α))))
        = (|uctCAi| * c ^ (-(5 / 6 : ℝ)) * (1 / 2 * Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) *
            (fctKappa c * warpTauStar)) * fctNinvK kind h ε c * warpNuK kind K4 ε c L α *
            (S.V _ / warpTauStar) * ((L - L1) / (L - L1)) := by field_simp [hτs_pos.ne', hLne]
      _ = _ := by rw [hnorm_prod, div_self hLne, mul_one]
  have hκ_eq : κL * (v - |airyZero 1|) = (ceK / ceCs) * fctNinvK kind h ε c * warpNuK kind K4 ε c L α *
      (S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar) /
      ((v - v1) / (v - |airyZero 1|)) := by
    calc κL * (v - |airyZero 1|) = (κL * (v - v1)) / ((v - v1) / (v - |airyZero 1|)) := by
          field_simp [hvasub_pos.ne', hv_v1_pos.ne']
      _ = _ := by rw [hκ_id]
  have hnu_bnd : 0.98 ≤ warpNuK kind K4 ε c L α ∧ warpNuK kind K4 ε c L α ≤ 1.02 := by
    have := abs_le.mp (hnuL.1.trans hV0_sm); exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hVr_bnd : 0.95 ≤ S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar ∧
      S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar ≤ 1.05 := by
    have := abs_le.mp hV_ratio
    exact ⟨by linarith only [this.1, hVτ_lo], by linarith only [this.2, hVτ_hi]⟩
  have hNc_inv : (0.99 / 1.1 : ℝ) ≤ fctNinvK kind h ε c ∧ fctNinvK kind h ε c ≤ 1 / 0.9 := by
    unfold fctNinvK
    exact ⟨div_le_div₀ (by linarith only [hRC_lo99]) hRC_lo99 (by linarith only [hNc_pos.1]) hNc_pos.2,
           div_le_div₀ (by norm_num) hRC_hi (by norm_num) hNc_pos.1⟩
  have hce_nn : 0 ≤ ceK / ceCs := div_nonneg ceK_pos.le ceCs_pos.le
  have hNc_inv_nn : 0 ≤ fctNinvK kind h ε c := by linarith only [hNc_inv.1]
  have hnu_nn : 0 ≤ warpNuK kind K4 ε c L α := by linarith only [hnu_bnd.1]
  have hVr_nn : 0 ≤ S.V ((concreteEll1 ε c ξm, (1 : ℝ), α), S.A (concreteEll1 ε c ξm, (1 : ℝ), α)) / warpTauStar := by
    linarith only [hVr_bnd.1]
  have hκ_lo : (2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) ≤ κL := by
    rw [div_le_iff₀ hvasub_pos, hκ_eq, le_div_iff₀ (div_pos hv_v1_pos hvasub_pos)]
    have hnum : (2 / 3 : ℝ) * 1.02 ≤ (0.99 / 1.1) * 0.98 * 0.95 := by norm_num
    calc (2 / 3 : ℝ) * (ceK / ceCs) * ((v - v1) / (v - |airyZero 1|))
        ≤ (ceK / ceCs) * ((2 / 3 : ℝ) * 1.02) := by
          rw [show (2 / 3 : ℝ) * (ceK / ceCs) * ((v - v1) / (v - |airyZero 1|)) =
            (ceK / ceCs) * ((2 / 3 : ℝ) * ((v - v1) / (v - |airyZero 1|))) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_v.2 (by norm_num)) hce_nn
      _ ≤ (ceK / ceCs) * ((0.99 / 1.1) * 0.98 * 0.95) := mul_le_mul_of_nonneg_left hnum hce_nn
      _ ≤ (ceK / ceCs) * fctNinvK kind h ε c * warpNuK kind K4 ε c L α *
            (S.V _ / warpTauStar) := by
          rw [mul_assoc (ceK / ceCs), mul_assoc (ceK / ceCs)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hNc_inv.1 hnu_bnd.1 (by norm_num) hNc_inv_nn)
              hVr_bnd.1 (by norm_num) (mul_nonneg hNc_inv_nn hnu_nn)) hce_nn
  have hκ_hi : κL ≤ (4 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) := by
    rw [le_div_iff₀ hvasub_pos, hκ_eq, div_le_iff₀ (div_pos hv_v1_pos hvasub_pos)]
    have hnum : (1 / 0.9 : ℝ) * 1.02 * 1.05 ≤ (4 / 3 : ℝ) * 0.98 := by norm_num
    calc (ceK / ceCs) * fctNinvK kind h ε c * warpNuK kind K4 ε c L α * (S.V _ / warpTauStar)
        ≤ (ceK / ceCs) * ((1 / 0.9) * 1.02 * 1.05) := by
          rw [mul_assoc (ceK / ceCs), mul_assoc (ceK / ceCs)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hNc_inv.2 hnu_bnd.2 hnu_nn (by norm_num))
              hVr_bnd.2 hVr_nn (by norm_num)) hce_nn
      _ ≤ (ceK / ceCs) * ((4 / 3 : ℝ) * 0.98) := mul_le_mul_of_nonneg_left hnum hce_nn
      _ ≤ (4 / 3 : ℝ) * (ceK / ceCs) * ((v - v1) / (v - |airyZero 1|)) := by
          rw [show (4 / 3 : ℝ) * (ceK / ceCs) * ((v - v1) / (v - |airyZero 1|)) =
            (ceK / ceCs) * ((4 / 3 : ℝ) * ((v - v1) / (v - |airyZero 1|))) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_v.1 (by norm_num)) hce_nn
  have hv_pos : 0 < v := by linarith only [h100v]
  have hL_pos : 0 < L := lt_trans hg.hL1_pos hg.hL1_lt
  have hv_m32_eq : v⁻¹ * v ^ (-(1 / 2 : ℝ)) = v ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hv_pos]; congr 1; norm_num
  have hc23_L_pos : 0 < c ^ (2 / 3 : ℝ) * L := by positivity
  have hIfl_eq : (c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ)) = (uctAlphaFl)⁻¹ * (c⁻¹ * uctIfl L) := by
    unfold uctIfl
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le hL_pos.le,
      ← Real.rpow_mul hc0.le, show (2 / 3 : ℝ) * -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hα_ne : uctAlphaFl ≠ 0 := uctAlphaFl_pos.ne'
    field_simp [hα_ne]
  have hv_m32_hi : v ^ (-(3 / 2 : ℝ)) ≤ c_v_lo ^ (-(3 / 2 : ℝ)) * ((uctAlphaFl)⁻¹ * (c⁻¹ * uctIfl L)) := by
    have h1 := hg.hv_comp.1
    change c_v_lo * c ^ (2 / 3 : ℝ) * L ≤ v at h1
    calc v ^ (-(3 / 2 : ℝ)) ≤ (c_v_lo * (c ^ (2 / 3 : ℝ) * L)) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [h1]) (by norm_num)
      _ = c_v_lo ^ (-(3 / 2 : ℝ)) * (c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ)) :=
          Real.mul_rpow hcvlo_pos.le hc23_L_pos.le
      _ = _ := by rw [hIfl_eq]
  have hv_m32_lo : c_v_hi ^ (-(3 / 2 : ℝ)) * ((uctAlphaFl)⁻¹ * (c⁻¹ * uctIfl L)) ≤ v ^ (-(3 / 2 : ℝ)) := by
    have h1 := hg.hv_comp.2
    change v ≤ c_v_hi * c ^ (2 / 3 : ℝ) * L at h1
    calc c_v_hi ^ (-(3 / 2 : ℝ)) * ((uctAlphaFl)⁻¹ * (c⁻¹ * uctIfl L))
        = (c_v_hi * (c ^ (2 / 3 : ℝ) * L)) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow hcvhi_pos.le hc23_L_pos.le, hIfl_eq]
      _ ≤ v ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hv_pos (by linarith only [h1]) (by norm_num)
  have hvm12_nn : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv_pos.le _
  have hκ_v_lo : c_fl_lo * (c⁻¹ * uctIfl L) ≤ κL * v ^ (-(1 / 2 : ℝ)) := by
    have h1 : v⁻¹ ≤ (v - |airyZero 1|)⁻¹ := inv_anti₀ hvasub_pos (by linarith only [abs_nonneg (airyZero 1)])
    calc c_fl_lo * (c⁻¹ * uctIfl L)
        = (2 / 3 : ℝ) * (ceK / ceCs) * (c_v_hi ^ (-(3 / 2 : ℝ)) * ((uctAlphaFl)⁻¹ * (c⁻¹ * uctIfl L))) := by
          dsimp only [c_fl_lo]; ring
      _ ≤ (2 / 3 : ℝ) * (ceK / ceCs) * v ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_m32_lo (mul_nonneg (by norm_num) hce_nn)
      _ = ((2 / 3 : ℝ) * (ceK / ceCs) * v⁻¹) * v ^ (-(1 / 2 : ℝ)) := by rw [← hv_m32_eq]; ring
      _ ≤ ((2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|)) * v ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hce_nn)) hvm12_nn
      _ ≤ κL * v ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hκ_lo hvm12_nn
  have hκ_v_hi : κL * v ^ (-(1 / 2 : ℝ)) ≤ c_fl_hi * (c⁻¹ * uctIfl L) := by
    have hsub_ge : 0.97 * v ≤ v - |airyZero 1| := by linarith only [h100v, ha1_24]
    have hinv : (v - |airyZero 1|)⁻¹ ≤ (0.97 * v)⁻¹ := inv_anti₀ (by positivity) hsub_ge
    calc κL * v ^ (-(1 / 2 : ℝ))
        ≤ ((4 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|)) * v ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hκ_hi hvm12_nn
      _ = (4 / 3 : ℝ) * (ceK / ceCs) * (v - |airyZero 1|)⁻¹ * v ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (4 / 3 : ℝ) * (ceK / ceCs) * (0.97 * v)⁻¹ * v ^ (-(1 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) hce_nn)) hvm12_nn
      _ = ((4 / 3 : ℝ) * (ceK / ceCs) / 0.97) * v ^ (-(3 / 2 : ℝ)) := by
          rw [mul_inv, ← hv_m32_eq]; ring
      _ ≤ ((4 / 3 : ℝ) * (ceK / ceCs) / 0.97) *
            (c_v_lo ^ (-(3 / 2 : ℝ)) * ((uctAlphaFl)⁻¹ * (c⁻¹ * uctIfl L))) :=
          mul_le_mul_of_nonneg_left hv_m32_hi (by positivity)
      _ = c_fl_hi * (c⁻¹ * uctIfl L) := by dsimp only [c_fl_hi]; ring
  have hpre_raw : fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1) ≤
      4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * L⁻¹ := by
    have hLdiff_pos : 0 < L - L1 := sub_pos.mpr hg.hL1_lt
    have hLinv : (L - L1)⁻¹ ≤ 2 * L⁻¹ := by
      rw [← one_div, div_le_iff₀ hLdiff_pos]
      calc (1 : ℝ) = 2 * L⁻¹ * (L / 2) := by field_simp [hL_pos.ne']
        _ ≤ 2 * L⁻¹ * (L - L1) := mul_le_mul_of_nonneg_left hg.hL_frac (by positivity)
    have hfac_nn : 0 ≤ |uctCAi| * c ^ (-(5 / 6 : ℝ)) := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hc0.le _)
    have h1Nc : fctNinvK kind h ε c ≤ 2 := by linarith only [hNc_inv.2]
    calc fctNinvK kind h ε c * |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1)
        = fctNinvK kind h ε c * (|uctCAi| * c ^ (-(5 / 6 : ℝ))) * (L - L1)⁻¹ := by ring
      _ ≤ (2 * (|uctCAi| * c ^ (-(5 / 6 : ℝ)))) * (L - L1)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1Nc hfac_nn) (inv_nonneg.mpr hLdiff_pos.le)
      _ ≤ (2 * (|uctCAi| * c ^ (-(5 / 6 : ℝ)))) * (2 * L⁻¹) :=
          mul_le_mul_of_nonneg_left hLinv (mul_nonneg (by norm_num) hfac_nn)
      _ = 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * L⁻¹ := by ring
  exact ⟨hwarpSq_eq, hout_bd, hκ_lo, hκ_hi, hκ_v_lo, hκ_v_hi, hpre_raw⟩

/-- Middle-band splitting of `warpSqDensity` and prefactor comparisons (`fct:warp-mid`). -/
theorem mid_warpSqDensity_split {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (hSw : 900 ≤ Sw) :
    ∃ (c_fl_lo c_fl_hi C_out c₀ : ℝ), 0 < c_fl_lo ∧ c_fl_lo ≤ c_fl_hi ∧ 0 ≤ C_out ∧ 15000 ≤ c₀ ∧
      ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * physDelta c →
        MidBandGeom h ε c L Sw ∧
        let L1 := fctWarpL1 h ε c
        let α := fctWarpAlpha h ε c
        let v := -winUhat K4 ε c α L
        let κL := (1 / fctNc h ε c) * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * winP0 K4 ε c L α / (L - L1)
        warpSqDensity K4 ε c L1 α (fctXi1 L) =
          winP0 K4 ε c L α * (airyAi (-v)) ^ 2 + winRSqIn K4 ε c L1 α L + warpSqOut K4 ε c L1 α L ∧
        |warpSqOut K4 ε c L1 α L| ≤ C_out * c ^ (-(85 / 24 : ℝ)) ∧
        (2 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) ≤ κL ∧
        κL ≤ (4 / 3 : ℝ) * (ceK / ceCs) / (v - |airyZero 1|) ∧
        c_fl_lo * (c⁻¹ * uctIfl L) ≤ κL * v ^ (-(1 / 2 : ℝ)) ∧
        κL * v ^ (-(1 / 2 : ℝ)) ≤ c_fl_hi * (c⁻¹ * uctIfl L) ∧
        (1 / fctNc h ε c) * |uctCAi| * c ^ (-(5 / 6 : ℝ)) / (L - L1) ≤ 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * L⁻¹ := by
  obtain ⟨c_fl_lo, c_fl_hi, C_out, c₀, h1, h2, h3, h4, hS⟩ :=
    mid_warpSqDensity_splitK StripKernelChoice.star hK4 h hSw
  refine ⟨c_fl_lo, c_fl_hi, C_out, c₀, h1, h2, h3, h4, fun {ε c L} hε hc hlo hhi => ?_⟩
  obtain ⟨hG, hEq, hOut, hKlo, hKhi, hVlo, hVhi, hPre⟩ := hS hε hc hlo hhi
  have hN : fctNinvK StripKernelChoice.star h ε c = 1 / fctNc h ε c := fctNinvK_star h ε c
  dsimp only at hEq hOut hKlo hKhi hVlo hVhi hPre ⊢
  rw [hN] at hKlo hKhi hVlo hVhi hPre
  exact ⟨hG, hEq, hOut, hKlo, hKhi, hVlo, hVhi, hPre⟩

/-- info: 'FormalResearch.SignUncertainty.mid_warpSqDensity_splitK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_warpSqDensity_splitK

/-- info: 'FormalResearch.SignUncertainty.mid_warpSqDensity_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_warpSqDensity_split

end FormalResearch.SignUncertainty
