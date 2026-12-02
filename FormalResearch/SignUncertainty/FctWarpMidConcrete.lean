/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidPieces

/-!
# Middle band: the concrete decomposition of `winMuMix` into seven symbol pieces (`fct:warp-mid`)

Leaf module for `fct:warp-asymp` (2), step (ii-a).  `mid_pieces_concrete`: for the concrete amplitude
`winMuMix K₄ ε c L₁ L α` (`|L₁| ≤ 1`, `0 ≤ ℓ(L) ≤ S_w c^{-1/6}`, `c ≥ c₀(K₄)`) there are `s₀, q ∈ ℝ` and
`f : Fin 7 → ℝ → ℂ` with `μ = e^{s₀}(1 + q u² + Σ f_i)`, `f_i(0) = 0`, `f_i ∈ 𝒮^{p_i}(B_i)` on `[0, U_c]`
(`n = 4`, `p = (8,4,2,2,8,4,6)`), the stiff piece `f₀` (`p = 8`, `B = Cu c^{-17/12}`) with `Cu` independent of `K₄`.
Built from `mid_factor_classes` (exponent pieces and kill factor), `win_J0_sub_one_and_diff_p4`,
`win_J1_sub_J0_and_diff_unif`, `mid_alpha_rho` and the algebra `pcs_classes` of `FctWarpMidPieces`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
  FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctPhiKill

namespace FormalResearch.SignUncertainty
namespace MidPieces

/-! ### The concrete factor classes (exponent part and kill factor) -/

lemma fctInnerT_zero (c : ℝ) (V : ℝ → ℝ) : fctInnerT c V 0 = 0 := by
  simp [fctInnerT]

/-- Kind-indexed four exponent pieces and kill factor of `winMuMixK` in the small-`p` form (`n = 4`). -/
theorem mid_factor_classesK (kind : StripKernelChoice) :
    ∃ CT Cb Cv Cr Ck c₀ : ℝ, 0 ≤ CT ∧ 0 ≤ Cb ∧ 0 ≤ Cv ∧ 0 ≤ Cr ∧ 0 ≤ Ck ∧ 1 ≤ c₀ ∧
      ∀ {K4 c α L1 : ℝ} {V : ℝ → ℝ}, 1 ≤ K4 → c₀ ≤ c → K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 →
        pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        FctVJets (pbKVK kind) c V →
        FctSymClsOn (Icc 0 (fctUc c)) 4 4 (CT * K4 * c ^ (-(4 / 3 : ℝ)))
          (fun u => ((-(K4 * (fctInnerT c V u) ^ 4) : ℝ) : ℂ)) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 1 (Cb * c ^ (-(4 / 3 : ℝ)))
          (fun u => FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ))) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 8 (2 * Cv * c ^ (-(17 / 12 : ℝ)))
          (fun u => ((v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V u) : ℝ) : ℂ) -
            ((v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V 0) : ℝ) : ℂ)) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 2 (Cr * c ^ (-(5 / 3 : ℝ)))
          (fun u => (((α * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * u ^ 2 *
            (V (fctInnerY c u) ^ 2 - V 0 ^ 2) : ℝ) : ℂ)) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 6 (Ck * c ^ (-(4 / 3 : ℝ)))
          (fun u => -(L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)) ∧
        |v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V 0)| ≤
          Cv * c ^ (-(17 / 12 : ℝ)) := by
  have hKV0 : 0 ≤ pbKVK kind := pbKV_nonnegK kind
  obtain ⟨CT, hCT0, hT4⟩ := fctInner_T4_sym hKV0
  obtain ⟨Cb, hCb0, hbin⟩ := fctInner_binet_sym hKV0
  obtain ⟨Cv, cv, hCv0, hcv, hv1⟩ := fctInner_v1_symK kind hKV0
  obtain ⟨Cr, hCr0, hρ⟩ := mid_alpha_rho hKV0
  obtain ⟨Ck, ck, hCk0, hck, hphi⟩ := fctInner_phiKillDivM_sym hKV0
  refine ⟨CT, Cb, Cv, Cr, Ck, max cv ck, hCT0, hCb0, hCv0, hCr0, hCk0,
    (hcv.trans (le_max_left _ _)), fun {K4 c α L1 V} hK4 hc hK4c hKV hα hL1 hV => ?_⟩
  have hc1 : 1 ≤ c := (hcv.trans (le_max_left _ _)).trans hc
  have hc0 : 0 < c := by linarith
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hD0 : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0 := Icc_subset_Ici_self
  have hDu := uniqueDiffOn_Icc hUc0
  have h0D : (0 : ℝ) ∈ Icc (0 : ℝ) (fctUc c) := ⟨le_rfl, hUc0.le⟩
  have h8 := (hv1 hK4 ((le_max_left _ _).trans hc) hK4c hKV hα hV).mono_n (by norm_num : 4 ≤ 8)
  have hz : ‖((v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V 0) : ℝ) : ℂ)‖ ≤
      Cv * c ^ (-(17 / 12 : ℝ)) := by
    have := sym_zero_norm_le h8 h0D
    simpa using this
  refine ⟨(hT4 hK4 hc1 hKV hV).mono_n (by norm_num), (hbin hc1 hKV hV).mono_n (by norm_num), ?_,
    (hρ hc1 hKV hα hV).mono_n (by norm_num), ?_, by simpa using hz⟩
  ·
    have hconst := (FctSymClsOn.const hD0 4
      (((v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V 0) : ℝ) : ℂ))).mono_p hD0
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    refine (h8.sub hDu hconst).mono_B hD0 ?_
    linarith only [hz]
  · have h6 := (hphi ((le_max_right _ _).trans hc) hV).mono_n (by norm_num : 4 ≤ 8)
    have := h6.const_mul hDu (-(L1 : ℂ))
    refine this.mono_B hD0 ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ Ck * c ^ (-(4 / 3 : ℝ)) := by positivity
    nlinarith only [hL1, hnn]

/-- The four exponent pieces and the kill factor of `winMuMix` in the small-`p` form (`n = 4`). -/
theorem mid_factor_classes :
    ∃ CT Cb Cv Cr Ck c₀ : ℝ, 0 ≤ CT ∧ 0 ≤ Cb ∧ 0 ≤ Cv ∧ 0 ≤ Cr ∧ 0 ≤ Ck ∧ 1 ≤ c₀ ∧
      ∀ {K4 c α L1 : ℝ} {V : ℝ → ℝ}, 1 ≤ K4 → c₀ ≤ c → K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 →
        pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        FctVJets pbKV c V →
        FctSymClsOn (Icc 0 (fctUc c)) 4 4 (CT * K4 * c ^ (-(4 / 3 : ℝ)))
          (fun u => ((-(K4 * (fctInnerT c V u) ^ 4) : ℝ) : ℂ)) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 1 (Cb * c ^ (-(4 / 3 : ℝ)))
          (fun u => FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ))) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 8 (2 * Cv * c ^ (-(17 / 12 : ℝ)))
          (fun u => ((v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V u) : ℝ) : ℂ) -
            ((v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V 0) : ℝ) : ℂ)) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 2 (Cr * c ^ (-(5 / 3 : ℝ)))
          (fun u => (((α * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) * u ^ 2 *
            (V (fctInnerY c u) ^ 2 - V 0 ^ 2) : ℝ) : ℂ)) ∧
        FctSymClsOn (Icc 0 (fctUc c)) 4 6 (Ck * c ^ (-(4 / 3 : ℝ)))
          (fun u => -(L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)) ∧
        |v1 StripKernelChoice.star K4 c (c ^ (-(1 / 4 : ℝ))) (fctInnerT c V 0)| ≤
          Cv * c ^ (-(17 / 12 : ℝ)) :=
  mid_factor_classesK .star

/-! ### The Jacobian pieces -/

lemma tauStar_ge_one : 1 ≤ (12 / π ^ 2) ^ (1 / 3 : ℝ) := by
  apply Real.one_le_rpow _ (by norm_num)
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < π := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hpi, hpi0]

/-- `Jfun` vanishes-to-one at `Y = 0` (the chart value `V((ell,1,α),0)` is nonzero). -/
lemma Jfun_at_zero {S : ChartSetup (ℝ × ℝ × ℝ)} {τ2 : ℝ} {p : ℝ × ℝ × ℝ} (hV : S.V (p, 0) ≠ 0) :
    Jfun S.V fctH τ2 (p, 0) = 1 := by
  unfold Jfun
  simp only [zero_mul, mul_zero, mul_inv_cancel₀ hV, Real.one_rpow]
  simpa using fctH_zero

/-- `V((ell,1,α),0) ≠ 0` for the concrete window `V` (from `FctVJets`). -/
lemma concreteInnerV_zero_pos {K4 ε c α L : ℝ} (h : WinVProps K4 ε c α L L) :
    0 < concreteInnerV K4 ε c L α 0 := by
  have h0 := h.hjets_lo.2 0 (by norm_num) 0 ⟨le_rfl, by norm_num⟩
  simp only [iteratedDerivWithin_zero] at h0
  have hs := h.hKV_small
  have hτ := tauStar_ge_one
  have := (abs_le.mp (h0.trans hs)).1
  linarith

lemma fctInnerT_sq {c : ℝ} (hc : 0 < c) (V : ℝ → ℝ) (u : ℝ) :
    fctInnerT c V u ^ 2 = 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * u ^ 2 * V (fctInnerY c u) ^ 2 := by
  unfold fctInnerT fctInnerY
  have h2 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = 2 ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (c ^ (-(1 / 3 : ℝ))) ^ 2 = c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  calc (2 ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u *
        V (2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u ^ 2)) ^ 2
      = ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 * (c ^ (-(1 / 3 : ℝ))) ^ 2 * u ^ 2 *
        V (2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 2 := by ring
    _ = _ := by rw [h2, h3]

lemma binetDiff_zero' (c : ℝ) : FormalResearch.Asymptotics.binetDiff c 0 = 0 := by
  simp [FormalResearch.Asymptotics.binetDiff]

lemma eventually_const_rpow_le (M : ℝ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ c : ℝ in atTop, M * c ^ (-y) ≤ 1 := by
  have h0 : Tendsto (fun c : ℝ => M * c ^ (-y)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hy).const_mul M
  exact (h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun c h => h.le

/-- The concrete decomposition `μ = e^{s0} (1 + q u² + Σ f_i)` of `winMuMix` on `[0, U_c]`
(pieces classes as in `pcs_classes`; the stiff piece `f 0` has a `K₄`-independent constant `Cu`). -/
theorem mid_pieces_concrete {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
      ∀ {ε c α L L1 : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ Sw * c ^ (-(1 / 6 : ℝ)) →
        ∃ (s0 q : ℝ) (f : Fin 7 → ℝ → ℂ),
          (∀ u : ℝ, winMuMix K4 ε c L1 L α u =
            ((Real.exp s0 : ℝ) : ℂ) * (1 + (q : ℂ) * (u : ℂ) ^ 2 + ∑ i, f i u)) ∧
          (∀ i, f i 0 = 0) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 8 (Cu * c ^ (-(17 / 12 : ℝ))) (f 0) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 4 (C * c ^ (-(4 / 3 : ℝ))) (f 1) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 2 (C * c ^ (-(4 / 3 : ℝ))) (f 2) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 2 (C * c ^ (-(5 / 3 : ℝ))) (f 3) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 8 (C * c ^ (-(5 / 3 : ℝ))) (f 4) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 4 (C * c ^ (-(4 / 3 : ℝ))) (f 5) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 6 (C * c ^ (-(4 / 3 : ℝ))) (f 6) := by
  obtain ⟨CT, Cb, Cv, Cr, Ck, cF, hCT0, hCb0, hCv0, hCr0, hCk0, hcF1, hF⟩ := mid_factor_classes
  obtain ⟨CJ1, cJ1, hCJ10, hcJ1, hJ1⟩ := win_J1_sub_J0_and_diff_unif hSw
  refine ⟨2 * Cv + 64 * CJ1, by positivity, fun {K4} hK4 => ?_⟩
  obtain ⟨cV, hcV, hVP⟩ := winVProps_of_window hK4 hSw
  obtain ⟨CJ0, cJ0, hCJ00, hcJ0, hJ0⟩ := win_J0_sub_one_and_diff_p4 hK4 hSw
  set Csum : ℝ := CT * K4 + 2 * Cv + Cb + Cr + 4 with hCsum
  have hCsum0 : 0 ≤ Csum := by positivity
  set C : ℝ := CT * K4 + Cb + Cr + 1152 * 4 ^ 8 * Csum ^ 2 + 32 * (CJ0 + CJ1) + 1024 * Ck with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨t1, ht1⟩ := eventually_atTop.mp (eventually_const_rpow_le (72 * 4 ^ 8 * Csum)
    (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨t2, ht2⟩ := eventually_atTop.mp (eventually_const_rpow_le (2 * (CJ0 * 4 ^ 4))
    (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t3, ht3⟩ := eventually_atTop.mp (eventually_const_rpow_le (2 * (CJ1 * 4 ^ 8))
    (by norm_num : (0 : ℝ) < 3 / 4))
  refine ⟨C, max (max (max cV cF) (max cJ0 cJ1)) (max (max t1 (max t2 t3)) 10000), hC0,
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro ε c α L L1 hε hc hτ hK4t hα hL1 hℓ0 hℓ1
  have hcV' : cV ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcF' : cF ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcJ0' : cJ0 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hcJ1' : cJ1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hr := (le_max_right _ _).trans hc
  have hct1 : t1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hct2 : t2 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hr)
  have hct3 : t3 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hr)
  have hc10000 : (10000 : ℝ) ≤ c := (le_max_right _ _).trans hr
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have hc0 : 0 < c := by linarith only [hc10000]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hVPc := hVP hε hcV' hτ hK4t hα hℓ0 le_rfl hℓ1
  set V : ℝ → ℝ := concreteInnerV K4 ε c L α with hVdef
  have hτsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hK4c : K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [← hτsq]; exact hK4t
  obtain ⟨hXa, hXb, hXv, hRα, hκ, -⟩ := hF (V := V) hK4 hcF' hK4c hVPc.hKV_small hα hL1 hVPc.hjets_lo
  obtain ⟨hJ0a, -⟩ := hJ0 hε hcJ0' hτ hK4t hα hℓ0 le_rfl hℓ1
  obtain ⟨hJ1a, -⟩ := hJ1 hK4 hε hcJ1' hτ hK4t hα hℓ0 le_rfl hℓ1
  set ell : ℝ := concreteEll1 ε c L with hell
  set k : ℝ := α * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) with hk
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  set S := concreteBoxS K4 ε c with hS
  have hV0 : 0 < V 0 := concreteInnerV_zero_pos hVPc
  have hV0le : V 0 ≤ 1.1 := (hVPc.hbd_lo 0 zero_mem_Yint).2
  set q : ℝ := k * V 0 ^ 2 with hq
  set s0 : ℝ := v1 StripKernelChoice.star K4 c τ₁ (fctInnerT c V 0) with hs0
  -- the seven ingredient functions
  set Xa : ℝ → ℂ := fun u => ((-(K4 * (fctInnerT c V u) ^ 4) : ℝ) : ℂ) with hXadef
  set Xb : ℝ → ℂ := fun u =>
    FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ)) with hXbdef
  set Xv : ℝ → ℂ := fun u =>
    ((v1 StripKernelChoice.star K4 c τ₁ (fctInnerT c V u) : ℝ) : ℂ) - ((s0 : ℝ) : ℂ) with hXvdef
  set Rα : ℝ → ℂ := fun u => (((k) * u ^ 2 * (V (fctInnerY c u) ^ 2 - V 0 ^ 2) : ℝ) : ℂ) with hRαdef
  set J0m : ℝ → ℂ := fun u =>
    ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) - 1 : ℝ) : ℂ) with hJ0mdef
  set δJ : ℝ → ℂ := fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) -
    Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) : ℝ) : ℂ) with hδJdef
  set κ : ℝ → ℂ := fun u => -(L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)
    with hκdef
  -- zero values
  have hY0 : fctInnerY c 0 = 0 := by simp [fctInnerY]
  have hT0 : fctInnerT c V 0 = 0 := fctInnerT_zero c V
  have hVS : S.V ((ell, (1 : ℝ), α), 0) = V 0 := by
    have := hVPc.heq_lo 0 ⟨le_rfl, by norm_num⟩
    exact this.symm
  have hJq1 : Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c 0) = 1 := by
    rw [hY0]
    exact Jfun_at_zero (by rw [hVS]; exact hV0.ne')
  have hza : Xa 0 = 0 := by simp [hXadef, hT0]
  have hzb : Xb 0 = 0 := by simp [hXbdef, hT0, binetDiff_zero']
  have hzv : Xv 0 = 0 := by simp [hXvdef, hs0, hT0]
  have hzr : Rα 0 = 0 := by simp [hRαdef]
  have hzk : κ 0 = 0 := by simp [hκdef, hT0, phiKillDivM]
  have hzj : J0m 0 + δJ 0 = 0 := by
    simp only [hJ0mdef, hδJdef]
    rw [← Complex.ofReal_add]
    have : (Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c 0) - 1) +
        (Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c 0) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c 0)) = 0 := by
      rw [hJq1]; ring
    rw [this]; simp
  -- sizes
  have hk_le : |k| ≤ c ^ (-(7 / 6 : ℝ)) := by
    rw [hk, abs_mul, abs_mul]
    have h1 : |(2 : ℝ) ^ (-(4 / 3 : ℝ))| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h2 : |c ^ (-(2 / 3 : ℝ))| = c ^ (-(2 / 3 : ℝ)) := abs_of_pos (by positivity)
    have h3 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(7 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [h2]
    calc |α| * |(2 : ℝ) ^ (-(4 / 3 : ℝ))| * c ^ (-(2 / 3 : ℝ))
        ≤ c ^ (-(1 / 2 : ℝ)) * 1 * c ^ (-(2 / 3 : ℝ)) := by gcongr
      _ = c ^ (-(7 / 6 : ℝ)) := by rw [mul_one, h3]
  have hq_le : |q| ≤ 2 * c ^ (-(7 / 6 : ℝ)) := by
    rw [hq, abs_mul, abs_of_nonneg (sq_nonneg (V 0))]
    have hV2 : V 0 ^ 2 ≤ 2 := by nlinarith only [hV0le, hV0]
    have hc76 : 0 ≤ c ^ (-(7 / 6 : ℝ)) := by positivity
    calc |k| * V 0 ^ 2 ≤ c ^ (-(7 / 6 : ℝ)) * 2 := by gcongr
      _ = _ := by ring
  -- numerics
  have e43 : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(7 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e1712 : c ^ (-(17 / 12 : ℝ)) ≤ c ^ (-(7 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e53 : c ^ (-(5 / 3 : ℝ)) ≤ c ^ (-(7 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e1712' : c ^ (-(17 / 12 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e53' : c ^ (-(5 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hsum : CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) + Cb * c ^ (-(4 / 3 : ℝ)) +
      Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q| ≤ Csum * c ^ (-(7 / 6 : ℝ)) := by
    have a1 : CT * K4 * c ^ (-(4 / 3 : ℝ)) ≤ CT * K4 * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43 (by positivity)
    have a2 : 2 * Cv * c ^ (-(17 / 12 : ℝ)) ≤ 2 * Cv * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e1712 (by positivity)
    have a3 : Cb * c ^ (-(4 / 3 : ℝ)) ≤ Cb * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43 hCb0
    have a4 : Cr * c ^ (-(5 / 3 : ℝ)) ≤ Cr * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e53 hCr0
    have a5 : 2 * |q| ≤ 4 * c ^ (-(7 / 6 : ℝ)) := by linarith only [hq_le]
    calc _ ≤ CT * K4 * c ^ (-(7 / 6 : ℝ)) + 2 * Cv * c ^ (-(7 / 6 : ℝ)) + Cb * c ^ (-(7 / 6 : ℝ)) +
          Cr * c ^ (-(7 / 6 : ℝ)) + 4 * c ^ (-(7 / 6 : ℝ)) := by linarith only [a1, a2, a3, a4, a5]
      _ = Csum * c ^ (-(7 / 6 : ℝ)) := by rw [hCsum]; ring
  have hU8 : (1 + fctUc c) ^ (8 : ℝ) ≤ 4 ^ 8 * c ^ (2 / 3 : ℝ) := by
    have := one_add_Uc_rpow_le hc1 8 (by norm_num)
    have h4 : (4 : ℝ) ^ (8 : ℝ) = 4 ^ 8 := by norm_num
    have h8 : (8 : ℝ) / 12 = 2 / 3 := by norm_num
    rwa [h4, h8] at this
  have hU4 : (1 + fctUc c) ^ (4 : ℝ) ≤ 4 ^ 4 * c ^ (1 / 3 : ℝ) := by
    have := one_add_Uc_rpow_le hc1 4 (by norm_num)
    have h4 : (4 : ℝ) ^ (4 : ℝ) = 4 ^ 4 := by norm_num
    have h8 : (4 : ℝ) / 12 = 1 / 3 := by norm_num
    rwa [h4, h8] at this
  have hΛ : 72 * (CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) + Cb * c ^ (-(4 / 3 : ℝ)) +
      Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q|) * (1 + fctUc c) ^ (8 : ℝ) ≤ 1 := by
    have h1 : c ^ (-(7 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hnn : 0 ≤ CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
        Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q| := by positivity
    calc _ ≤ 72 * (Csum * c ^ (-(7 / 6 : ℝ))) * (4 ^ 8 * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = (72 * 4 ^ 8 * Csum) * (c ^ (-(7 / 6 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
      _ = (72 * 4 ^ 8 * Csum) * c ^ (-(1 / 2 : ℝ)) := by rw [h1]
      _ ≤ 1 := ht1 c hct1
  have hJs : CJ0 * c ^ (-(4 / 3 : ℝ)) * (1 + fctUc c) ^ (4 : ℝ) +
      CJ1 * c ^ (-(17 / 12 : ℝ)) * (1 + fctUc c) ^ (8 : ℝ) ≤ 1 := by
    have h1 : c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have h2 : c ^ (-(17 / 12 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have i1 : CJ0 * c ^ (-(4 / 3 : ℝ)) * (1 + fctUc c) ^ (4 : ℝ) ≤ (CJ0 * 4 ^ 4) * c ^ (-(1 : ℝ)) := by
      calc _ ≤ CJ0 * c ^ (-(4 / 3 : ℝ)) * (4 ^ 4 * c ^ (1 / 3 : ℝ)) := by gcongr
        _ = (CJ0 * 4 ^ 4) * (c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) := by ring
        _ = _ := by rw [h1]
    have i2 : CJ1 * c ^ (-(17 / 12 : ℝ)) * (1 + fctUc c) ^ (8 : ℝ) ≤ (CJ1 * 4 ^ 8) * c ^ (-(3 / 4 : ℝ)) := by
      calc _ ≤ CJ1 * c ^ (-(17 / 12 : ℝ)) * (4 ^ 8 * c ^ (2 / 3 : ℝ)) := by gcongr
        _ = (CJ1 * 4 ^ 8) * (c ^ (-(17 / 12 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [h2]
    have j2 := ht2 c hct2
    have j3 := ht3 c hct3
    linarith only [i1, i2, j2, j3]
  have hD0 : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0 := Icc_subset_Ici_self
  have hJ0c : FctSymClsOn (Icc 0 (fctUc c)) 4 4 (CJ0 * c ^ (-(4 / 3 : ℝ))) J0m :=
    hJ0a.mono_n (by norm_num)
  have hJ1c : FctSymClsOn (Icc 0 (fctUc c)) 4 8 (CJ1 * c ^ (-(17 / 12 : ℝ))) δJ :=
    hJ1a.mono_n (by norm_num)
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := pcs_classes hUc0 hXa hXv hXb hRα hJ0c hJ1c hκ hΛ hJs
  have hcn : ∀ e : ℝ, 0 ≤ c ^ e := fun e => by positivity
  refine ⟨s0, q, pcs Xa Xv Xb Rα J0m δJ κ q, ?_, pcs_zero hza hzv hzb hzr hzk hzj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have hmu := muOne_decomp Xa Xv Xb Rα J0m δJ κ q u
    rw [← hmu]
    have hT2 := fctInnerT_sq hc0 V u
    have hαid : α * (fctInnerT c V u) ^ 2 =
        q * u ^ 2 + k * u ^ 2 * (V (fctInnerY c u) ^ 2 - V 0 ^ 2) := by
      rw [hT2, hq, hk]; ring
    have hαC : (((α * (fctInnerT c V u) ^ 2 : ℝ)) : ℂ) =
        ((q : ℝ) : ℂ) * (u : ℂ) ^ 2 + (((k * u ^ 2 * (V (fctInnerY c u) ^ 2 - V 0 ^ 2) : ℝ)) : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hαid
      push_cast at this ⊢
      linear_combination this
    have hexp : Complex.exp (-((K4 * (fctInnerT c V u) ^ 4 : ℝ) : ℂ) +
        ((v1 StripKernelChoice.star K4 c τ₁ (fctInnerT c V u) : ℝ) : ℂ) +
        ((α * (fctInnerT c V u) ^ 2 : ℝ) : ℂ) +
        FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ))) =
        ((Real.exp s0 : ℝ) : ℂ) * Complex.exp (lamE Xa Xv Xb Rα q u) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [lamE, hXadef, hXbdef, hXvdef, hRαdef]
      rw [hαC]
      push_cast
      ring
    have hJe : (1 + J0m u + δJ u) =
        ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) : ℝ) : ℂ) := by
      simp only [hJ0mdef, hδJdef]; push_cast; ring
    have hKe : (1 + κ u) = 1 - (L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u) := by
      simp only [hκdef]; ring
    unfold muOne
    rw [hJe, hKe]
    simp only [winMuMix]
    rw [hexp]
    ring
  · exact k0.mono_B hD0 (le_of_eq (by ring))
  · have hs0 : 0 ≤ CT * K4 := by positivity
    have hs1 : 0 ≤ 1152 * 4 ^ 8 * Csum ^ 2 := by positivity
    have hs2 : 0 ≤ 32 * (CJ0 + CJ1) := by positivity
    have hs3 : 0 ≤ 1024 * Ck := by positivity
    refine k1.mono_B hD0 (mul_le_mul_of_nonneg_right ?_ (hcn _))
    rw [hC]; linarith only [hs0, hs1, hs2, hs3, hCb0, hCr0]
  · have hs0 : 0 ≤ CT * K4 := by positivity
    have hs1 : 0 ≤ 1152 * 4 ^ 8 * Csum ^ 2 := by positivity
    have hs2 : 0 ≤ 32 * (CJ0 + CJ1) := by positivity
    have hs3 : 0 ≤ 1024 * Ck := by positivity
    refine k2.mono_B hD0 (mul_le_mul_of_nonneg_right ?_ (hcn _))
    rw [hC]; linarith only [hs0, hs1, hs2, hs3, hCb0, hCr0]
  · have hs0 : 0 ≤ CT * K4 := by positivity
    have hs1 : 0 ≤ 1152 * 4 ^ 8 * Csum ^ 2 := by positivity
    have hs2 : 0 ≤ 32 * (CJ0 + CJ1) := by positivity
    have hs3 : 0 ≤ 1024 * Ck := by positivity
    refine k3.mono_B hD0 (mul_le_mul_of_nonneg_right ?_ (hcn _))
    rw [hC]; linarith only [hs0, hs1, hs2, hs3, hCb0, hCr0]
  · have hs0 : 0 ≤ CT * K4 := by positivity
    have hs2 : 0 ≤ 32 * (CJ0 + CJ1) := by positivity
    have hs3 : 0 ≤ 1024 * Ck := by positivity
    refine k4.mono_B hD0 ?_
    have hnn : 0 ≤ CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
        Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q| := by positivity
    have hsq := pow_le_pow_left₀ hnn hsum 2
    have h1 : (c ^ (-(7 / 6 : ℝ))) ^ 2 * c ^ (2 / 3 : ℝ) = c ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have e24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e24]
    calc 3 * 2 ^ 4 * 24 * (CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
          Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q|) ^ 2 * (1 + fctUc c) ^ (8 : ℝ)
        ≤ 3 * 2 ^ 4 * 24 * (Csum * c ^ (-(7 / 6 : ℝ))) ^ 2 * (4 ^ 8 * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = (1152 * 4 ^ 8 * Csum ^ 2) * ((c ^ (-(7 / 6 : ℝ))) ^ 2 * c ^ (2 / 3 : ℝ)) := by ring
      _ = (1152 * 4 ^ 8 * Csum ^ 2) * c ^ (-(5 / 3 : ℝ)) := by rw [h1]
      _ ≤ C * c ^ (-(5 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (hcn _)
          rw [hC]; linarith only [hs0, hs2, hs3, hCb0, hCr0]
  · have hs0 : 0 ≤ CT * K4 := by positivity
    have hs1 : 0 ≤ 1152 * 4 ^ 8 * Csum ^ 2 := by positivity
    have hs3 : 0 ≤ 1024 * Ck := by positivity
    refine k5.mono_B hD0 ?_
    calc 32 * (CJ0 * c ^ (-(4 / 3 : ℝ)) + CJ1 * c ^ (-(17 / 12 : ℝ)))
        ≤ 32 * (CJ0 * c ^ (-(4 / 3 : ℝ)) + CJ1 * c ^ (-(4 / 3 : ℝ))) := by
          have := mul_le_mul_of_nonneg_left e1712' hCJ10
          linarith only [this]
      _ = (32 * (CJ0 + CJ1)) * c ^ (-(4 / 3 : ℝ)) := by ring
      _ ≤ C * c ^ (-(4 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (hcn _)
          rw [hC]; linarith only [hs0, hs1, hs3, hCb0, hCr0]
  · have hs0 : 0 ≤ CT * K4 := by positivity
    have hs1 : 0 ≤ 1152 * 4 ^ 8 * Csum ^ 2 := by positivity
    have hs2 : 0 ≤ 32 * (CJ0 + CJ1) := by positivity
    refine k6.mono_B hD0 ?_
    calc 2 ^ 4 * 64 * (Ck * c ^ (-(4 / 3 : ℝ))) = (1024 * Ck) * c ^ (-(4 / 3 : ℝ)) := by ring
      _ ≤ C * c ^ (-(4 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (hcn _)
          rw [hC]; linarith only [hs0, hs1, hs2, hCb0, hCr0]

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_pieces_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_pieces_concrete

/-- **The Newton remainder of the concrete amplitude** (`fct:warp-mid`, `fct:newton-rem`; proved):
`μ = e^{s₀}(1 + q u² + Σ f_i)` on `[0, U_c]`, and with the cut-off `χ` and the model
`M₀ = 1 + a u² + i g u` matching `μ₁ = μ e^{-s₀}` at `u₀ = 2√v` (the remainder `cutRem = χ(μ₁ - M₀)`),
the Abel limit exists and `‖𝒮_{-v}[cutRem]‖ ≤ Cn (Cu c^{-17/12} u₀⁴ + C c^{-4/3} u₀² + C c^{-5/3} u₀⁴)`,
`u₀ = 2√v`; `Cu`, `Cn` are absolute, `C` depends on `K₄` only. -/
theorem mid_newton_concrete {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ Cu Cn : ℝ, 0 ≤ Cu ∧ 0 ≤ Cn ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
      ∀ {ε c α L L1 v : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ Sw * c ^ (-(1 / 6 : ℝ)) →
        100 ≤ v → 2 * Real.sqrt v ≤ fctUstar c → 2.1 * Real.sqrt v ≤ 2.95 * c ^ ((1 : ℝ) / 12) →
        ∃ (s0 q : ℝ) (f : Fin 7 → ℝ → ℂ),
          (∀ u : ℝ, winMuMix K4 ε c L1 L α u =
            ((Real.exp s0 : ℝ) : ℂ) * (1 + (q : ℂ) * (u : ℂ) ^ 2 + ∑ i, f i u)) ∧
          (∃ L', FctSLimit (-v) (cutRem c v (concreteInnerV K4 ε c L α) f) L') ∧
          ‖fctS (-v) (cutRem c v (concreteInnerV K4 ε c L α) f)‖ ≤
            Cn * (Cu * c ^ (-(17 / 12 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ) +
              C * c ^ (-(4 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (2 : ℝ) +
              C * c ^ (-(5 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ)) := by
  obtain ⟨Cχ0, cχ, hχall⟩ := fctInnerB2 (χin := outerChiIn) outerChiIn_cutoff (K := pbKV) pbKV_nonneg
  set Cχ : ℝ := max Cχ0 0 with hCχ
  have hCχ0 : 0 ≤ Cχ := le_max_right _ _
  obtain ⟨CN, hCN0, hCN⟩ := mid_cut_newton Cχ hCχ0
  obtain ⟨Cu, hCu0, hP⟩ := mid_pieces_concrete hSw
  refine ⟨Cu, 10 * CN, hCu0, by positivity, fun {K4} hK4 => ?_⟩
  obtain ⟨C, c₁, hC0, hc₁, hQ⟩ := hP hK4
  obtain ⟨cV, hcV, hVP⟩ := winVProps_of_window hK4 hSw
  refine ⟨C, max (max c₁ cV) (max cχ 10000), hC0, le_max_of_le_right (le_max_right _ _), ?_⟩
  intro ε c α L L1 v hε hc hτ hK4t hα hL1 hℓ0 hℓ1 hv hu0s hU
  have hc₁' : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcV' : cV ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcχ' : cχ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc10000 : (10000 : ℝ) ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have hc0 : 0 < c := by linarith only [hc10000]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hD0 : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨s0, q, f, hid, hz, k0, k1, k2, k3, k4, k5, k6⟩ :=
    hQ hε hc₁' hτ hK4t hα hL1 hℓ0 hℓ1
  have hVPc := hVP hε hcV' hτ hK4t hα hℓ0 le_rfl hℓ1
  obtain ⟨hz2, -, hs, -, h1⟩ := hχall c hcχ' _ hVPc.hjets_lo
  have hχs : FctSymClsOn (Icc 0 (fctUc c)) 4 0 Cχ
      (fun u => ((fctInnerChi outerChiIn c (concreteInnerV K4 ε c L α) u : ℝ) : ℂ)) :=
    (hs.mono_n (by norm_num : 4 ≤ 8)).mono_B hD0 (le_max_left _ _)
  have hχ1 : ∀ u ∈ Icc 0 (fctUstar c),
      fctInnerChi outerChiIn c (concreteInnerV K4 ε c L α) u = 1 := fun u hu => by
    have := h1 u hu
    linarith only [this]
  have hf : ∀ i, f i 0 = 0 ∧ FctSymClsOn (Icc 0 (fctUc c)) 4 (pcsP i)
      (![Cu * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(4 / 3 : ℝ))] i) (f i) := by
    intro i
    refine ⟨hz i, ?_⟩
    fin_cases i
    · simpa [pcsP] using k0
    · simpa [pcsP] using k1
    · simpa [pcsP] using k2
    · simpa [pcsP] using k3
    · simpa [pcsP] using k4
    · simpa [pcsP] using k5
    · simpa [pcsP] using k6
  obtain ⟨hlim, hbd⟩ := hCN (c := c) (v := v) (V := concreteInnerV K4 ε c L α) (f := f)
    hc1 hv hU hu0s hχs hz2 hχ1 hf
  refine ⟨s0, q, f, hid, hlim, hbd.trans ?_⟩
  -- size bookkeeping
  have hsv : 10 ≤ Real.sqrt v := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hv
  set u0 : ℝ := 2 * Real.sqrt v with hu0def
  have hu01 : 1 ≤ u0 := by rw [hu0def]; linarith
  have hu0pos : 0 < u0 := by linarith
  have r4 : u0 ^ (-4 : ℝ) ≤ u0 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu01 (by norm_num)
  have r6 : u0 ^ (-6 : ℝ) ≤ u0 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu01 (by norm_num)
  have e43 : c ^ (-(5 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hcn : ∀ e : ℝ, 0 ≤ c ^ e := fun e => by positivity
  have hun : ∀ e : ℝ, 0 ≤ u0 ^ e := fun e => (Real.rpow_pos_of_pos hu0pos e).le
  have hsum : (∑ i, ![Cu * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(4 / 3 : ℝ))] i * u0 ^ (pcsP i - 8)) ≤
      Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
        C * c ^ (-(5 / 3 : ℝ)) := by
    simp only [Fin.sum_univ_seven, pcsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    norm_num
    have w4 : (u0 ^ 4)⁻¹ ≤ (u0 ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hu01 (by norm_num))
    have w6 : (u0 ^ 6)⁻¹ ≤ (u0 ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hu01 (by norm_num))
    have hC4 : 0 ≤ C * c ^ (-(4 / 3 : ℝ)) := by positivity
    have t1 : C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 4)⁻¹ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left w4 hC4
    have t2 : C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 6)⁻¹ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left w6 hC4
    have t3 : C * c ^ (-(5 / 3 : ℝ)) * (u0 ^ 6)⁻¹ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 2)⁻¹ := by
      calc _ ≤ C * c ^ (-(4 / 3 : ℝ)) * (u0 ^ 6)⁻¹ := by gcongr
        _ ≤ _ := t2
    linarith only [t1, t2, t3]
  have hsum0 : 0 ≤ ∑ i, ![Cu * c ^ (-(17 / 12 : ℝ)), C * c ^ (-(4 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(5 / 3 : ℝ)), C * c ^ (-(4 / 3 : ℝ)),
        C * c ^ (-(4 / 3 : ℝ))] i * u0 ^ (pcsP i - 8) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hun _)
    fin_cases i <;> simp <;> positivity
  have hP4 : 1 ≤ u0 ^ (4 : ℝ) := Real.one_le_rpow hu01 (by norm_num)
  have hP4' : 0 ≤ u0 ^ (4 : ℝ) := by linarith only [hP4]
  have hX : u0 ^ (4 : ℝ) + (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * u0 ^ (4 : ℝ) := by
    have : (2.95 * c ^ ((1 : ℝ) / 12) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by have := hcn ((1 : ℝ) / 12); linarith only [this])
        (by norm_num)
    linarith only [this, hP4]
  have h24 : u0 ^ (-2 : ℝ) * u0 ^ (4 : ℝ) = u0 ^ (2 : ℝ) := by
    rw [← Real.rpow_add hu0pos]; norm_num
  have hCu' : 0 ≤ Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) := by
    have := hcn (-(17 / 12 : ℝ)); positivity
  have hC' : 0 ≤ C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ) := by
    have := hcn (-(5 / 3 : ℝ)); positivity
  have hC2 : 0 ≤ C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ) := by
    have := hcn (-(4 / 3 : ℝ)); have := hun (2 : ℝ); positivity
  have hS1 : (Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
        C * c ^ (-(5 / 3 : ℝ))) * u0 ^ (4 : ℝ) ≤
      5 * (Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) + C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ) +
        C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ)) := by
    have e : (Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
        C * c ^ (-(5 / 3 : ℝ))) * u0 ^ (4 : ℝ) =
        Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ)) +
          C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ) := by
      rw [← h24]; ring
    rw [e]; linarith only [hCu', hC', hC2]
  have hS1p : 0 ≤ Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
        C * c ^ (-(5 / 3 : ℝ)) := by
    have := hcn (-(17 / 12 : ℝ)); have := hcn (-(4 / 3 : ℝ)); have := hcn (-(5 / 3 : ℝ))
    have := hun (-2 : ℝ); positivity
  calc _ ≤ CN * (Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
        C * c ^ (-(5 / 3 : ℝ))) * (2 * u0 ^ (4 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum hCN0) hX (by positivity)
          (mul_nonneg hCN0 hS1p)
    _ = 2 * CN * ((Cu * c ^ (-(17 / 12 : ℝ)) + 5 * (C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (-2 : ℝ)) +
        C * c ^ (-(5 / 3 : ℝ))) * u0 ^ (4 : ℝ)) := by ring
    _ ≤ 2 * CN * (5 * (Cu * c ^ (-(17 / 12 : ℝ)) * u0 ^ (4 : ℝ) +
        C * c ^ (-(4 / 3 : ℝ)) * u0 ^ (2 : ℝ) + C * c ^ (-(5 / 3 : ℝ)) * u0 ^ (4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_newton_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_newton_concrete

end MidPieces
end FormalResearch.SignUncertainty
