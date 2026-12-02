/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidConcrete
public import FormalResearch.SignUncertainty.FctWarpMidBandAlg
public import FormalResearch.SignUncertainty.FctWarpMidDJ
public import FormalResearch.SignUncertainty.FctWarpMidJ0

/-!
# Middle band: the concrete decomposition of `winMuMix` on the whole band (`fct:warp-mid`)

Leaf module for `fct:warp-asymp` (2).  `mid_band_pieces`: for the concrete amplitude `winMuMix K₄ ε c L₁ L α`
(`|L₁| ≤ 1`, `0 ≤ ℓ(L) ≤ 13/5`, `c ≥ c₀(K₄)`) there are `s₀, q ∈ ℝ`, seven pieces `f_i` and the two-scale part `δ W` with

`μ = e^{s₀}(1 + q u² + Σ_{i<7} f_i + δ W)` on `[0, U_c]`,

`f_i(0) = 0`, `f_i ∈ 𝒮^{p_i}(B_i)` (`p = (8,4,2,2,8,4,6)`, the stiff piece with the `K₄`-independent
`B₀ = 2 C_v c^{-17/12}`), `|s₀| ≤ C_v c^{-17/12}`, `W ∈ 𝒮⁰(64)`, and `δ = J₁ - J₀` with the two-scale jets of `mid_dJ_jets`.
The linear part `κ_J u²` of `J₀ - 1` is absorbed into `q` (`J0new`, `mid_band_split`).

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

lemma innerV_zero_pos_of_jetsK (kind : StripKernelChoice) {K4 ε c α L : ℝ}
    (hj : FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α)) (hs : pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001) :
    0 < concreteInnerVK kind K4 ε c L α 0 := by
  have h0 := hj.2 0 (by norm_num) 0 ⟨le_rfl, by norm_num⟩
  simp only [iteratedDerivWithin_zero] at h0
  have hτ := tauStar_ge_one
  have := (abs_le.mp (h0.trans hs)).1
  linarith

lemma innerV_zero_pos_of_jets {K4 ε c α L : ℝ}
    (hj : FctVJets pbKV c (concreteInnerV K4 ε c L α)) (hs : pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001) :
    0 < concreteInnerV K4 ε c L α 0 :=
  innerV_zero_pos_of_jetsK .star hj hs

/-- Kind-indexed **Concrete decomposition of `winMuMixK` on the whole middle band** (see the module docstring). -/
theorem mid_band_piecesK (kind : StripKernelChoice) :
    ∃ Cv CD : ℝ, 0 ≤ Cv ∧ 0 ≤ CD ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
      ∀ {ε c α L L1 : ℝ}, kindEps kind ε → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ 13 / 5 →
        pbKVK kind * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
        FctVJets (pbKVK kind) c (concreteInnerVK kind K4 ε c L α) →
        concreteInnerVK kind K4 ε c L α 0 ≤ 1.1 →
        (concreteBoxSK kind K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), 0) = concreteInnerVK kind K4 ε c L α 0 →
        ∃ (s0 q : ℝ) (f : Fin 7 → ℝ → ℂ) (δ W : ℝ → ℂ), |s0| ≤ Cv * c ^ (-(17 / 12 : ℝ)) ∧
          (∀ u : ℝ, winMuMixK kind K4 ε c L1 L α u =
            ((Real.exp s0 : ℝ) : ℂ) * (1 + (q : ℂ) * (u : ℂ) ^ 2 + ∑ i, f i u + δ u * W u)) ∧
          (∀ i, f i 0 = 0) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 8 (2 * Cv * c ^ (-(17 / 12 : ℝ))) (f 0) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 4 (C * c ^ (-(4 / 3 : ℝ))) (f 1) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 2 (C * c ^ (-(4 / 3 : ℝ))) (f 2) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 2 (C * c ^ (-(5 / 3 : ℝ))) (f 3) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 8 (C * c ^ (-(5 / 3 : ℝ))) (f 4) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 4 (C * c ^ (-(4 / 3 : ℝ))) (f 5) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 6 (C * c ^ (-(4 / 3 : ℝ))) (f 6) ∧
          ContDiffOn ℝ 4 δ (Icc 0 (fctUc c)) ∧ δ 0 = 0 ∧
          (∀ r : ℕ, r ≤ 4 → ∀ u ∈ Icc 0 (fctUc c), 0 < u →
            ‖iteratedDerivWithin r δ (Icc 0 (fctUc c)) u‖ ≤
              CD * c ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 6 : ℝ)) *
                max (max (8 * c ^ (-(1 / 6 : ℝ))) (2 * concreteEll1 ε c L)) (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 *
                u ^ ((2 : ℝ) - r)) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 0 64 W := by
  obtain ⟨CT, Cb, Cv, Cr, Ck, cF, hCT0, hCb0, hCv0, hCr0, hCk0, hcF1, hF⟩ := mid_factor_classesK kind
  obtain ⟨CD, cD, hCD0, hcD, hDJ⟩ := mid_dJ_jetsK kind
  refine ⟨Cv, CD, hCv0, hCD0, fun {K4} hK4 => ?_⟩
  obtain ⟨CJ, cJ, hCJ0, hcJ, hJ0⟩ := mid_J0_decompK kind hK4
  set CJ' : ℝ := 9216 * CJ ^ 2 + 32 * CJ with hCJ'
  have hCJ'0 : 0 ≤ CJ' := by positivity
  set Csum : ℝ := CT * K4 + 2 * Cv + Cb + Cr + 4 + 2 * CJ with hCsum
  have hCsum0 : 0 ≤ Csum := by positivity
  set C : ℝ := CT * K4 + Cb + Cr + 1152 * 4 ^ 8 * Csum ^ 2 + 32 * CJ' + 1024 * Ck with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨t1, ht1⟩ := eventually_atTop.mp (eventually_const_rpow_le (72 * 4 ^ 8 * Csum)
    (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨t2, ht2⟩ := eventually_atTop.mp (eventually_const_rpow_le (2304 * CJ)
    (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t3, ht3⟩ := eventually_atTop.mp (eventually_const_rpow_le (256 * CJ')
    (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t4, ht4⟩ := eventually_atTop.mp (eventually_const_rpow_le (4096 * Ck)
    (by norm_num : (0 : ℝ) < 5 / 6))
  refine ⟨C, max (max (max cF cJ) (max cD (max t1 t2))) (max (max t3 t4) 10000), hC0,
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro ε c α L L1 hε hc hτ hK4t hα hL1 hℓ0 hℓ1 hKV hVj hV0le hVeq
  have hcF' : cF ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcJ' : cJ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcD' : cD ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hr := (le_max_right _ _).trans hc
  have hct1 : t1 ≤ c := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
    ((le_max_left _ _).trans hc)
  have hct2 : t2 ≤ c := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
    ((le_max_left _ _).trans hc)
  have hct3 : t3 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hct4 : t4 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hc10000 : (10000 : ℝ) ≤ c := (le_max_right _ _).trans hr
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have hc0 : 0 < c := by linarith only [hc10000]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hτsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hK4c : K4 * c ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [← hτsq]; exact hK4t
  set V : ℝ → ℝ := concreteInnerVK kind K4 ε c L α with hVdef
  obtain ⟨hXa, hXb, hXv, hRα, hκ, hs0b⟩ := hF (V := V) hK4 hcF' hK4c hKV hα hL1 hVj
  obtain ⟨κJ, hκJ, hR0⟩ := hJ0 hε hcJ' hτ hK4t hα hℓ0 hℓ1
  obtain ⟨hδcd, hδ0, hδb⟩ := hDJ hK4 hε hcD' hτ hK4t hα hℓ0 hℓ1
  set ell : ℝ := concreteEll1 ε c L with hell
  set k : ℝ := α * 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) with hk
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  set S := concreteBoxSK kind K4 ε c with hS
  have hV0 : 0 < V 0 := innerV_zero_pos_of_jetsK kind hVj hKV
  set q : ℝ := k * V 0 ^ 2 with hq
  set s0 : ℝ := v1 kind K4 c τ₁ (fctInnerT c V 0) with hs0
  set Xa : ℝ → ℂ := fun u => ((-(K4 * (fctInnerT c V u) ^ 4) : ℝ) : ℂ) with hXadef
  set Xb : ℝ → ℂ := fun u =>
    FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ)) with hXbdef
  set Xv : ℝ → ℂ := fun u =>
    ((v1 kind K4 c τ₁ (fctInnerT c V u) : ℝ) : ℂ) - ((s0 : ℝ) : ℂ) with hXvdef
  set Rα : ℝ → ℂ := fun u => (((k) * u ^ 2 * (V (fctInnerY c u) ^ 2 - V 0 ^ 2) : ℝ) : ℂ) with hRαdef
  set J0o : ℝ → ℂ := fun u =>
    ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) - 1 : ℝ) : ℂ) with hJ0odef
  set δ : ℝ → ℂ := fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) -
    Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) : ℝ) : ℂ) with hδdef
  set κ : ℝ → ℂ := fun u => -(L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u)
    with hκdef
  set R0 : ℝ → ℂ := fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) - 1 - κJ * u ^ 2 : ℝ) : ℂ)
    with hR0def
  -- zero values
  have hY0 : fctInnerY c 0 = 0 := by simp [fctInnerY]
  have hT0 : fctInnerT c V 0 = 0 := fctInnerT_zero c V
  have hza : Xa 0 = 0 := by simp [hXadef, hT0]
  have hzb : Xb 0 = 0 := by simp [hXbdef, hT0, binetDiff_zero']
  have hzv : Xv 0 = 0 := by simp [hXvdef, hs0, hT0]
  have hzr : Rα 0 = 0 := by simp [hRαdef]
  have hzk : κ 0 = 0 := by simp [hκdef, hT0, phiKillDivM]
  -- the Jacobian is `1` at `Y = 0`
  have hp20 : (ell, (0 : ℝ), α) ∈ S.Ω := by
    obtain ⟨_, _, _, hSΩ, _, _, hSε, _, _, _⟩ := concreteBox_specK kind ⟨hK4, hε, hc0, hτ, hK4t⟩
    have hα_om : |α| < 2 * τ₁ ^ 2 := by
      rw [hτsq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
    rw [hSΩ]
    exact ⟨⟨by linarith only [hℓ0], by linarith only [hℓ1]⟩, ⟨by norm_num, by norm_num⟩,
      abs_lt.mp hα_om⟩
  have hp21 : (ell, (1 : ℝ), α) ∈ S.Ω := by
    obtain ⟨_, _, _, hSΩ, _, _, hSε, _, _, _⟩ := concreteBox_specK kind ⟨hK4, hε, hc0, hτ, hK4t⟩
    have hα_om : |α| < 2 * τ₁ ^ 2 := by
      rw [hτsq]; linarith only [hα, Real.rpow_pos_of_pos hc0 (-(1 / 2 : ℝ))]
    rw [hSΩ]
    exact ⟨⟨by linarith only [hℓ0], by linarith only [hℓ1]⟩, ⟨by norm_num, by norm_num⟩,
      abs_lt.mp hα_om⟩
  have hJ1z : Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c 0) = 1 := by
    rw [hY0]
    exact Jfun_at_zero (by
      have := (S.V_bounds (q := ((ell, (1 : ℝ), α), 0)) ⟨hp21, zero_mem_Yint⟩).1; linarith only [this])
  have hJ0z : Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c 0) = 1 := by
    rw [hY0]
    exact Jfun_at_zero (by
      have := (S.V_bounds (q := ((ell, (0 : ℝ), α), 0)) ⟨hp20, zero_mem_Yint⟩).1; linarith only [this])
  have hR00 : R0 0 = 0 := by
    simp only [hR0def, hJ0z]; simp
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
  have hq'_le : 2 * |q + κJ| ≤ (4 + 2 * CJ) * c ^ (-(7 / 6 : ℝ)) := by
    have h1 : |q + κJ| ≤ |q| + |κJ| := abs_add_le _ _
    nlinarith only [h1, hq_le, hκJ]
  have e43 : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(7 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e1712 : c ^ (-(17 / 12 : ℝ)) ≤ c ^ (-(7 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e53 : c ^ (-(5 / 3 : ℝ)) ≤ c ^ (-(7 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have e43' : c ^ (-(7 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hcn : ∀ e : ℝ, 0 ≤ c ^ e := fun e => by positivity
  have hsum : CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) + Cb * c ^ (-(4 / 3 : ℝ)) +
      Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q + κJ| ≤ Csum * c ^ (-(7 / 6 : ℝ)) := by
    have a1 : CT * K4 * c ^ (-(4 / 3 : ℝ)) ≤ CT * K4 * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43 (by positivity)
    have a2 : 2 * Cv * c ^ (-(17 / 12 : ℝ)) ≤ 2 * Cv * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e1712 (by positivity)
    have a3 : Cb * c ^ (-(4 / 3 : ℝ)) ≤ Cb * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43 hCb0
    have a4 : Cr * c ^ (-(5 / 3 : ℝ)) ≤ Cr * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e53 hCr0
    calc _ ≤ CT * K4 * c ^ (-(7 / 6 : ℝ)) + 2 * Cv * c ^ (-(7 / 6 : ℝ)) + Cb * c ^ (-(7 / 6 : ℝ)) +
          Cr * c ^ (-(7 / 6 : ℝ)) + (4 + 2 * CJ) * c ^ (-(7 / 6 : ℝ)) := by
          linarith only [a1, a2, a3, a4, hq'_le]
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
  have hU2 : (1 + fctUc c) ^ (2 : ℝ) ≤ 4 ^ 2 * c ^ (1 / 6 : ℝ) := by
    have := one_add_Uc_rpow_le hc1 2 (by norm_num)
    have h4 : (4 : ℝ) ^ (2 : ℝ) = 4 ^ 2 := by norm_num
    have h8 : (2 : ℝ) / 12 = 1 / 6 := by norm_num
    rwa [h4, h8] at this
  have hU6 : (1 + fctUc c) ^ (6 : ℝ) ≤ 4 ^ 6 * c ^ (1 / 2 : ℝ) := by
    have := one_add_Uc_rpow_le hc1 6 (by norm_num)
    have h4 : (4 : ℝ) ^ (6 : ℝ) = 4 ^ 6 := by norm_num
    have h8 : (6 : ℝ) / 12 = 1 / 2 := by norm_num
    rwa [h4, h8] at this
  have hΛ : 72 * (CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) + Cb * c ^ (-(4 / 3 : ℝ)) +
      Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q + κJ|) * (1 + fctUc c) ^ (8 : ℝ) ≤ 1 := by
    have h1 : c ^ (-(7 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hnn : 0 ≤ CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
        Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q + κJ| := by positivity
    calc _ ≤ 72 * (Csum * c ^ (-(7 / 6 : ℝ))) * (4 ^ 8 * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = (72 * 4 ^ 8 * Csum) * (c ^ (-(7 / 6 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
      _ = (72 * 4 ^ 8 * Csum) * c ^ (-(1 / 2 : ℝ)) := by rw [h1]
      _ ≤ 1 := ht1 c hct1
  have hD0 : Icc (0 : ℝ) (fctUc c) ⊆ Ici 0 := Icc_subset_Ici_self
  have hR0c : FctSymClsOn (Icc 0 (fctUc c)) 4 4 (CJ * c ^ (-(4 / 3 : ℝ))) R0 :=
    (hR0.mono_n (by norm_num : 4 ≤ 8))
  have hκJ2 : 2 * |κJ| ≤ 2 * CJ * c ^ (-(7 / 6 : ℝ)) := by nlinarith only [hκJ]
  have hBU : 3 * 24 * (2 * |κJ|) * (1 + fctUc c) ^ (2 : ℝ) ≤ 1 := by
    have h1 : c ^ (-(7 / 6 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc 3 * 24 * (2 * |κJ|) * (1 + fctUc c) ^ (2 : ℝ)
        ≤ 3 * 24 * (2 * CJ * c ^ (-(7 / 6 : ℝ))) * (4 ^ 2 * c ^ (1 / 6 : ℝ)) := by
          gcongr
      _ = (2304 * CJ) * (c ^ (-(7 / 6 : ℝ)) * c ^ (1 / 6 : ℝ)) := by ring
      _ = (2304 * CJ) * c ^ (-(1 : ℝ)) := by rw [h1]
      _ ≤ 1 := ht2 c hct2
  have hJ0n := mid_J0new_class hUc0 hR0c hBU
  have hB0n : 2304 * (2 * |κJ|) ^ 2 + 32 * (CJ * c ^ (-(4 / 3 : ℝ))) ≤ CJ' * c ^ (-(4 / 3 : ℝ)) := by
    have h1 : (2 * |κJ|) ^ 2 ≤ (2 * CJ * c ^ (-(7 / 6 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hκJ2 2
    have h2 : (2 * CJ * c ^ (-(7 / 6 : ℝ))) ^ 2 = 4 * CJ ^ 2 * c ^ (-(7 / 3 : ℝ)) := by
      have : (c ^ (-(7 / 6 : ℝ))) ^ 2 = c ^ (-(7 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      calc (2 * CJ * c ^ (-(7 / 6 : ℝ))) ^ 2 = 4 * CJ ^ 2 * (c ^ (-(7 / 6 : ℝ))) ^ 2 := by ring
        _ = _ := by rw [this]
    have h3 : 4 * CJ ^ 2 * c ^ (-(7 / 3 : ℝ)) ≤ 4 * CJ ^ 2 * c ^ (-(4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43' (by positivity)
    have : 2304 * (2 * |κJ|) ^ 2 ≤ 9216 * CJ ^ 2 * c ^ (-(4 / 3 : ℝ)) := by nlinarith only [h1, h2, h3]
    rw [hCJ']; nlinarith only [this]
  have hJs : (CJ' * c ^ (-(4 / 3 : ℝ))) * (1 + fctUc c) ^ (4 : ℝ) +
      0 * (1 + fctUc c) ^ (8 : ℝ) ≤ 1 := by
    have h1 : c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = c ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc (CJ' * c ^ (-(4 / 3 : ℝ))) * (1 + fctUc c) ^ (4 : ℝ) + 0 * (1 + fctUc c) ^ (8 : ℝ)
        ≤ (CJ' * c ^ (-(4 / 3 : ℝ))) * (4 ^ 4 * c ^ (1 / 3 : ℝ)) + 0 := by
          rw [zero_mul]; gcongr
      _ = (256 * CJ') * (c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 3 : ℝ)) := by ring
      _ = (256 * CJ') * c ^ (-(1 : ℝ)) := by rw [h1]
      _ ≤ 1 := ht3 c hct3
  have hδ0c : FctSymClsOn (Icc 0 (fctUc c)) 4 8 0 (fun _ : ℝ => (0 : ℂ)) := by
    have := (FctSymClsOn.const hD0 4 (0 : ℂ)).mono_p hD0 (by simp) (by norm_num : (0 : ℝ) ≤ 8)
    simpa using this
  have hJ0n' : FctSymClsOn (Icc 0 (fctUc c)) 4 4 (CJ' * c ^ (-(4 / 3 : ℝ))) (J0new κJ R0) :=
    hJ0n.mono_B hD0 hB0n
  have hΛgen : ∀ q0 : ℝ, 2 * |q0| ≤ (4 + 2 * CJ) * c ^ (-(7 / 6 : ℝ)) →
      72 * (CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) + Cb * c ^ (-(4 / 3 : ℝ)) +
        Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q0|) * (1 + fctUc c) ^ (8 : ℝ) ≤ 1 := by
    intro q0 hq0
    have a1 : CT * K4 * c ^ (-(4 / 3 : ℝ)) ≤ CT * K4 * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43 (by positivity)
    have a2 : 2 * Cv * c ^ (-(17 / 12 : ℝ)) ≤ 2 * Cv * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e1712 (by positivity)
    have a3 : Cb * c ^ (-(4 / 3 : ℝ)) ≤ Cb * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e43 hCb0
    have a4 : Cr * c ^ (-(5 / 3 : ℝ)) ≤ Cr * c ^ (-(7 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left e53 hCr0
    have hs : CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) + Cb * c ^ (-(4 / 3 : ℝ)) +
        Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q0| ≤ Csum * c ^ (-(7 / 6 : ℝ)) := by
      calc _ ≤ CT * K4 * c ^ (-(7 / 6 : ℝ)) + 2 * Cv * c ^ (-(7 / 6 : ℝ)) + Cb * c ^ (-(7 / 6 : ℝ)) +
            Cr * c ^ (-(7 / 6 : ℝ)) + (4 + 2 * CJ) * c ^ (-(7 / 6 : ℝ)) := by
            linarith only [a1, a2, a3, a4, hq0]
        _ = Csum * c ^ (-(7 / 6 : ℝ)) := by rw [hCsum]; ring
    have h1 : c ^ (-(7 / 6 : ℝ)) * c ^ (2 / 3 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    have hnn : 0 ≤ CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
        Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q0| := by positivity
    calc _ ≤ 72 * (Csum * c ^ (-(7 / 6 : ℝ))) * (4 ^ 8 * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = (72 * 4 ^ 8 * Csum) * (c ^ (-(7 / 6 : ℝ)) * c ^ (2 / 3 : ℝ)) := by ring
      _ = (72 * 4 ^ 8 * Csum) * c ^ (-(1 / 2 : ℝ)) := by rw [h1]
      _ ≤ 1 := ht1 c hct1
  have hΛ' := hΛgen (q + κJ) hq'_le
  have hΛq := hΛgen q (by nlinarith only [hq_le, hCJ0, hcn (-(7 / 6 : ℝ))])
  have hκU : Ck * c ^ (-(4 / 3 : ℝ)) * (1 + fctUc c) ^ (6 : ℝ) ≤ 1 := by
    have h1 : c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 2 : ℝ) = c ^ (-(5 / 6 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc Ck * c ^ (-(4 / 3 : ℝ)) * (1 + fctUc c) ^ (6 : ℝ)
        ≤ Ck * c ^ (-(4 / 3 : ℝ)) * (4 ^ 6 * c ^ (1 / 2 : ℝ)) := by gcongr
      _ = (4096 * Ck) * (c ^ (-(4 / 3 : ℝ)) * c ^ (1 / 2 : ℝ)) := by ring
      _ = (4096 * Ck) * c ^ (-(5 / 6 : ℝ)) := by rw [h1]
      _ ≤ 1 := ht4 c hct4
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := pcs_classes hUc0 (δJ := fun _ : ℝ => (0 : ℂ)) hXa hXv hXb hRα
    hJ0n' hδ0c hκ hΛ' hJs
  have hW := mid_W_class hUc0 hXa hXv hXb hRα hκ hΛq hκU
  have hzj : J0new κJ R0 0 + (fun _ : ℝ => (0 : ℂ)) 0 = 0 := by
    simp [J0new, hR00]
  -- the identity
  have hid : ∀ u : ℝ, winMuMixK kind K4 ε c L1 L α u = ((Real.exp s0 : ℝ) : ℂ) *
      (1 + ((q + κJ : ℝ) : ℂ) * (u : ℂ) ^ 2 +
        ∑ i, pcs Xa Xv Xb Rα (J0new κJ R0) (fun _ => 0) κ (q + κJ) i u +
        δ u * (Complex.exp (lamE Xa Xv Xb Rα q u) * (1 + κ u))) := by
    intro u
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
        ((v1 kind K4 c τ₁ (fctInnerT c V u) : ℝ) : ℂ) +
        ((α * (fctInnerT c V u) ^ 2 : ℝ) : ℂ) +
        FormalResearch.Asymptotics.binetDiff c (Complex.I * ((fctInnerT c V u : ℝ) : ℂ))) =
        ((Real.exp s0 : ℝ) : ℂ) * Complex.exp (lamE Xa Xv Xb Rα q u) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [lamE, hXadef, hXbdef, hXvdef, hRαdef]
      rw [hαC]
      push_cast
      ring
    have hJe : (1 + J0o u + δ u) =
        ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) : ℝ) : ℂ) := by
      simp only [hJ0odef, hδdef]; push_cast; ring
    have hKe : (1 + κ u) = 1 - (L1 : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u) := by
      simp only [hκdef]; ring
    have hold : winMuMixK kind K4 ε c L1 L α u = ((Real.exp s0 : ℝ) : ℂ) *
        muOne Xa Xv Xb Rα J0o δ κ q u := by
      unfold muOne
      rw [hJe, hKe]
      simp only [winMuMixK]
      rw [hexp]
      ring
    have hspl := mid_band_split Xa Xv Xb Rα J0o δ κ R0 q κJ (fun u => by
      simp only [hJ0odef, hR0def]; push_cast; ring) u
    have hdec := muOne_decomp Xa Xv Xb Rα (J0new κJ R0) (fun _ => 0) κ (q + κJ) u
    rw [hold, hspl, hdec]
  have hp1 : 0 ≤ CT * K4 := by positivity
  have hp2 : 0 ≤ 1152 * 4 ^ 8 * Csum ^ 2 := by positivity
  have hp3 : 0 ≤ 32 * CJ' := by positivity
  have hp4 : 0 ≤ 1024 * Ck := by positivity
  have hCa : CT * K4 * c ^ (-(4 / 3 : ℝ)) ≤ C * c ^ (-(4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith only [hp2, hp3, hp4, hCb0, hCr0]) (hcn _)
  have hCb : Cb * c ^ (-(4 / 3 : ℝ)) ≤ C * c ^ (-(4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith only [hp1, hp2, hp3, hp4, hCr0]) (hcn _)
  have hCr : Cr * c ^ (-(5 / 3 : ℝ)) ≤ C * c ^ (-(5 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith only [hp1, hp2, hp3, hp4, hCb0]) (hcn _)
  have hCsq : 1152 * 4 ^ 8 * Csum ^ 2 ≤ C := by rw [hC]; linarith only [hp1, hp3, hp4, hCb0, hCr0]
  have hCJ5 : 32 * CJ' ≤ C := by rw [hC]; linarith only [hp1, hp2, hp4, hCb0, hCr0]
  have hCk : 1024 * Ck ≤ C := by rw [hC]; linarith only [hp1, hp2, hp3, hCb0, hCr0]
  refine ⟨s0, q + κJ, pcs Xa Xv Xb Rα (J0new κJ R0) (fun _ => 0) κ (q + κJ), δ,
    fun u => Complex.exp (lamE Xa Xv Xb Rα q u) * (1 + κ u), ?_, hid,
    pcs_zero hza hzv hzb hzr hzk hzj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hδcd, hδ0, hδb, hW⟩
  · exact hs0b
  · exact k0.mono_B hD0 (le_of_eq (by ring))
  · exact k1.mono_B hD0 hCa
  · exact k2.mono_B hD0 hCb
  · exact k3.mono_B hD0 hCr
  · refine k4.mono_B hD0 ?_
    have hnn : 0 ≤ CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
        Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q + κJ| := by positivity
    have hsq := pow_le_pow_left₀ hnn hsum 2
    have h1 : (c ^ (-(7 / 6 : ℝ))) ^ 2 * c ^ (2 / 3 : ℝ) = c ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have e24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e24]
    calc 3 * 2 ^ 4 * 24 * (CT * K4 * c ^ (-(4 / 3 : ℝ)) + 2 * Cv * c ^ (-(17 / 12 : ℝ)) +
          Cb * c ^ (-(4 / 3 : ℝ)) + Cr * c ^ (-(5 / 3 : ℝ)) + 2 * |q + κJ|) ^ 2 * (1 + fctUc c) ^ (8 : ℝ)
        ≤ 3 * 2 ^ 4 * 24 * (Csum * c ^ (-(7 / 6 : ℝ))) ^ 2 * (4 ^ 8 * c ^ (2 / 3 : ℝ)) := by gcongr
      _ = (1152 * 4 ^ 8 * Csum ^ 2) * ((c ^ (-(7 / 6 : ℝ))) ^ 2 * c ^ (2 / 3 : ℝ)) := by ring
      _ = (1152 * 4 ^ 8 * Csum ^ 2) * c ^ (-(5 / 3 : ℝ)) := by rw [h1]
      _ ≤ C * c ^ (-(5 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hCsq (hcn _)
  · refine k5.mono_B hD0 ?_
    calc 32 * (CJ' * c ^ (-(4 / 3 : ℝ)) + 0) = (32 * CJ') * c ^ (-(4 / 3 : ℝ)) := by ring
      _ ≤ C * c ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hCJ5 (hcn _)
  · refine k6.mono_B hD0 ?_
    calc 2 ^ 4 * 64 * (Ck * c ^ (-(4 / 3 : ℝ))) = (1024 * Ck) * c ^ (-(4 / 3 : ℝ)) := by ring
      _ ≤ C * c ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hCk (hcn _)

/-- **Concrete decomposition of `winMuMix` on the whole middle band** (see the module docstring). -/
theorem mid_band_pieces :
    ∃ Cv CD : ℝ, 0 ≤ Cv ∧ 0 ≤ CD ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
      ∀ {ε c α L L1 : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
        0 ≤ concreteEll1 ε c L → concreteEll1 ε c L ≤ 13 / 5 →
        pbKV * c ^ (-(1 / 2 : ℝ)) ≤ 0.001 →
        FctVJets pbKV c (concreteInnerV K4 ε c L α) →
        concreteInnerV K4 ε c L α 0 ≤ 1.1 →
        (concreteBoxS K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α), 0) = concreteInnerV K4 ε c L α 0 →
        ∃ (s0 q : ℝ) (f : Fin 7 → ℝ → ℂ) (δ W : ℝ → ℂ), |s0| ≤ Cv * c ^ (-(17 / 12 : ℝ)) ∧
          (∀ u : ℝ, winMuMix K4 ε c L1 L α u =
            ((Real.exp s0 : ℝ) : ℂ) * (1 + (q : ℂ) * (u : ℂ) ^ 2 + ∑ i, f i u + δ u * W u)) ∧
          (∀ i, f i 0 = 0) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 8 (2 * Cv * c ^ (-(17 / 12 : ℝ))) (f 0) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 4 (C * c ^ (-(4 / 3 : ℝ))) (f 1) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 2 (C * c ^ (-(4 / 3 : ℝ))) (f 2) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 2 (C * c ^ (-(5 / 3 : ℝ))) (f 3) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 8 (C * c ^ (-(5 / 3 : ℝ))) (f 4) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 4 (C * c ^ (-(4 / 3 : ℝ))) (f 5) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 6 (C * c ^ (-(4 / 3 : ℝ))) (f 6) ∧
          ContDiffOn ℝ 4 δ (Icc 0 (fctUc c)) ∧ δ 0 = 0 ∧
          (∀ r : ℕ, r ≤ 4 → ∀ u ∈ Icc 0 (fctUc c), 0 < u →
            ‖iteratedDerivWithin r δ (Icc 0 (fctUc c)) u‖ ≤
              CD * c ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 6 : ℝ)) *
                max (max (8 * c ^ (-(1 / 6 : ℝ))) (2 * concreteEll1 ε c L)) (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 *
                u ^ ((2 : ℝ) - r)) ∧
          FctSymClsOn (Icc 0 (fctUc c)) 4 0 64 W :=
  mid_band_piecesK .star

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_band_piecesK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_band_piecesK

/-- info: 'FormalResearch.SignUncertainty.MidPieces.mid_band_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_band_pieces

end MidPieces
end FormalResearch.SignUncertainty
