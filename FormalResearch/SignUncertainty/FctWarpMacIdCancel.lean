/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdEst
public import FormalResearch.SignUncertainty.FctWarpMacIdTau
public import FormalResearch.SignUncertainty.FctWarpMacIdCross
public import FormalResearch.SignUncertainty.FctWarpMacIdTheta0
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete

/-!
# Macroscopic band `fct:warp-asymp` (3): the first-order cancellation (`Δ_curv` against the saddle shifts)

`macCancel`: at the saddle `s` (`τ₁ ≤ s ≤ 1/10`), with `u = R̃(s) - θ₁/c`, `M = m(s)`, `M' = m'(s)`, `R' = R̃'(s)` and `τ = τ₀(u)`:
`τ ∈ (3s/4, 5s/4)`, `|s - τ| ≤ K τ₁⁴ (s + τ₁²/s²)`, the relative shifts `(u-M)/M`, `(R'-M')/M'` and `Δ_curv(τ)` are `O(τ₁³)`, and

`|((u - M)/M - (R' - M')/M')/2 - Δ_curv(τ)| ≤ K τ₁⁴ = K c⁻¹`

(the first-order terms `c⁻¹ ϑ_{D₀}'/m` and `c⁻¹ ϑ_{D₀}''/m'` cancel exactly).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 1600000 in
lemma macCancel (K4 : ℝ) (hK4 : 1 ≤ K4) : ∃ K c₀ : ℝ, 0 ≤ K ∧ 16 ≤ c₀ ∧
    ∀ {ε c α s u τ R' : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      c ^ (-(1 / 4 : ℝ)) ≤ s → s ≤ 1 / 10 →
      u = farRt StripKernelChoice.star K4 ε c α s - ctTheta1 ε / c → τ = tau0 u → R' = deriv (farRt StripKernelChoice.star K4 ε c α) s →
      (3 * s / 4 < τ ∧ τ < 5 * s / 4 ∧
        |s - τ| ≤ K * (c ^ (-(1 / 4 : ℝ))) ^ 4 * (s + (c ^ (-(1 / 4 : ℝ))) ^ 2 / s ^ 2)) ∧
      (|u - uctM s| ≤ uctM s / 2 ∧ |R' - uctMderiv s| ≤ uctMderiv s / 2 ∧
        |(u - uctM s) / uctM s| ≤ K * (c ^ (-(1 / 4 : ℝ))) ^ 3 ∧
        |(R' - uctMderiv s) / uctMderiv s| ≤ K * (c ^ (-(1 / 4 : ℝ))) ^ 3 ∧
        |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ| ≤
          K * (c ^ (-(1 / 4 : ℝ))) ^ 3) ∧
      |((u - uctM s) / uctM s - (R' - uctMderiv s) / uctMderiv s) / 2 -
        stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ| ≤
          K * (c ^ (-(1 / 4 : ℝ))) ^ 4 := by
  obtain ⟨C1, c1, hC10, hc116, hest⟩ := sad_est1 StripKernelChoice.star K4 hK4
  obtain ⟨m0t, hm0t, htau⟩ := tau_close
  obtain ⟨m0p, Bp, hm0p, hmB, hpb⟩ := prof_bounds
  obtain ⟨Lm, hLm0, hLm⟩ := lip_mprime
  obtain ⟨Bs, hBs0, hBs⟩ := mid_outerTheta_small
  obtain ⟨M0, hM00, hM0⟩ := thetaD0_sharp StripKernelChoice.star
  obtain ⟨Mr, hMr0, hMr⟩ := thetaD_rest_sharp StripKernelChoice.star
  obtain ⟨Kv, hKv0, hsmooth⟩ := theta0_smooth StripKernelChoice.star
  obtain ⟨c0s, hc0s1, hc0s⟩ := sad_rel StripKernelChoice.star
  set m0 : ℝ := min m0t m0p with hm0def
  have hm0 : 0 < m0 := lt_min hm0t hm0p
  have hm0t' : m0 ≤ m0t := min_le_left _ _
  have hm0p' : m0 ≤ m0p := min_le_right _ _
  have hK4n : 0 ≤ K4 := by linarith only [hK4]
  set A : ℝ := (1 + K4) * (M0 1 + 2 * M0 2 + 3 * M0 3) with hA
  have hA0 : 0 ≤ A := by have := hM00 1; have := hM00 2; have := hM00 3; positivity
  set Aw : ℝ := (1 + K4) * (Mr 1 + Mr 2) with hAw
  have hAw0 : 0 ≤ Aw := by have := hMr0 1; have := hMr0 2; positivity
  set Kd : ℝ := 4 / (3 * m0) * C1 with hKd
  have hKd0 : 0 ≤ Kd := by positivity
  set Cx : ℝ := C1 + Kd with hCx
  have hCx0 : 0 ≤ Cx := by positivity
  set K1 : ℝ := (Bs + 1 / 12 + Aw) / m0 with hK1
  set K2 : ℝ := (Bs + 1 / 6 + Aw) / m0 with hK2
  set K3 : ℝ := 4 * A * Cx / m0 ^ 2 + 4 * A * Cx / m0 with hK3
  set K4' : ℝ := 4 * A * Lm * Cx / m0 ^ 2 + 4 * A * Cx / m0 with hK4'
  set Kfin : ℝ := (K1 + K2 + K3 + K4') / 2 with hKfin
  have hKfin0 : 0 ≤ Kfin := by positivity
  set η : ℝ := min (min (3 * m0 / (64 * (C1 + 1))) (m0 / (4 * (C1 + 1)))) (m0 / (4 * (Lm * Kd + 1))) with hη
  have hη0 : 0 < η := by
    have : 0 < Lm * Kd + 1 := by positivity
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨c2, hc2_1, hc2⟩ := FctSym.exists_rpow_neg_le (p := 3 / 4) (η := η) (by norm_num) hη0
  refine ⟨2 * C1 / m0 + 3 * A / m0 + Kd + Kfin, max (max c1 c0s) (max 16 c2), by positivity, ?_, ?_⟩
  · exact (le_max_left 16 c2).trans (le_max_right _ _)
  intro ε c α s u τ R' hε hc hτD hK4τ hα hτs hs hu hτ hR'
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc0 : c0s ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc16 : 16 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := by linarith only [hcc16]
  have hc0 : 0 < c := by linarith only [hc1]
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcτ : t ^ 4 * c = 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc0.ne'
  have hcinv : c⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have ht3 : t ^ 3 ≤ η := by
    have : t ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [this]; exact hc2 c hcc2
  have hη1 : η ≤ 3 * m0 / (64 * (C1 + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ m0 / (4 * (C1 + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ m0 / (4 * (Lm * Kd + 1)) := min_le_right _ _
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hτs
  have hs8 : s ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hs0, by linarith⟩
  -- the estimates at the saddle
  obtain ⟨he1, he2⟩ := hest hε hcc1 hτD hK4τ hα hτs hs
  rw [← hu, hcinv] at he1
  rw [← hR', hcinv] at he2
  obtain ⟨hr0, hr1⟩ := hc0s hK4 hε hcc0 hτD hK4τ hα hs0
  -- lower bounds of `m`, `m'`
  obtain ⟨hq1, -, hd1, -, -⟩ := hpb hs8
  have hM : m0 * s ^ 2 ≤ uctM s := by
    rw [uctM_eq_sq_mul_mQ hs0]
    have : m0 ≤ mQ s := hm0p'.trans hq1
    nlinarith only [sq_nonneg s, this]
  have hM' : m0 * s ≤ uctMderiv s := by
    rw [uctMderiv_eq_mul_mD hs0 (by linarith)]
    have : m0 ≤ mD s := hm0p'.trans hd1
    nlinarith only [hs0, this]
  have hMpos : 0 < uctM s := lt_of_lt_of_le (by positivity) hM
  have hM'pos : 0 < uctMderiv s := lt_of_lt_of_le (by positivity) hM'
  -- smallness constants
  have hC1p : 0 < C1 + 1 := by linarith
  have k1 : 2 * C1 * t ^ 3 ≤ 3 / 32 * m0 := by
    have h1 : t ^ 3 * (64 * (C1 + 1)) ≤ 3 * m0 := by
      have := ht3.trans hη1
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith only [h1, pow_pos ht0 3, hC10, hm0]
  have k2 : 4 * C1 * t ^ 3 ≤ m0 := by
    have h1 : t ^ 3 * (4 * (C1 + 1)) ≤ m0 := by
      have := ht3.trans hη2
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith only [h1, pow_pos ht0 3, hC10]
  have k3 : 4 * Lm * Kd * t ^ 3 ≤ m0 := by
    have h1 : t ^ 3 * (4 * (Lm * Kd + 1)) ≤ m0 := by
      have := ht3.trans hη3
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith only [h1, pow_pos ht0 3, mul_nonneg hLm0 hKd0]
  have hDle : C1 * t ^ 4 * (s ^ 2 + t ^ 2 / s) ≤ 2 * C1 * t ^ 3 * s ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (mono1 ht0 hτs ht1) hC10]
  have hDle' : C1 * t ^ 4 * (s + t ^ 2 / s ^ 2) ≤ 2 * C1 * t ^ 3 * s := by
    nlinarith only [mul_le_mul_of_nonneg_left (mono2 ht0 hτs ht1) hC10]
  have hD32 : C1 * t ^ 4 * (s ^ 2 + t ^ 2 / s) ≤ 3 / 32 * m0t * s ^ 2 := by
    have : 2 * C1 * t ^ 3 * s ^ 2 ≤ 3 / 32 * m0 * s ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg s)
    nlinarith only [mul_le_mul_of_nonneg_right hm0t' (by positivity : (0 : ℝ) ≤ 3 / 32 * s ^ 2), hDle, this]
  obtain ⟨hτ1, hτ2, hτd⟩ := htau hs0 hs he1 hD32
  rw [← hτ] at hτ1 hτ2 hτd
  have hdle : |s - τ| ≤ Kd * t ^ 4 * (s + t ^ 2 / s ^ 2) := by
    refine hτd.trans ?_
    have e : 4 / (3 * m0t) * (C1 * t ^ 4 * (s ^ 2 + t ^ 2 / s) / s) = 4 / (3 * m0t) * C1 * t ^ 4 * (s + t ^ 2 / s ^ 2) := by
      field_simp
    rw [e, hKd]
    have : 4 / (3 * m0t) ≤ 4 / (3 * m0) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
    have h5 : 0 ≤ C1 * t ^ 4 * (s + t ^ 2 / s ^ 2) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right this h5]
  -- half-size relations
  have hD2 : C1 * t ^ 4 * (s ^ 2 + t ^ 2 / s) ≤ 3 / 32 * m0 * s ^ 2 :=
    hDle.trans (mul_le_mul_of_nonneg_right k1 (sq_nonneg s))
  have hm0s2 : 0 ≤ m0 * s ^ 2 := by positivity
  have hu_half : |u - uctM s| ≤ uctM s / 2 := he1.trans (hD2.trans (by nlinarith only [hM, hm0s2]))
  have hR_half : |R' - uctMderiv s| ≤ uctMderiv s / 2 := by
    refine he2.trans (hDle'.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right k2 hs0.le, hM']
  have huM : uctM s / 2 ≤ u := by linarith only [(abs_le.mp hu_half).1]
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) huM
  have hτ0 : 0 < τ := by linarith only [hτ1, hs0]
  have hτ8 : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ0, by linarith only [hτ2, hs]⟩
  have hmτ : uctM τ = u := by rw [hτ]; exact ceEll_tau0 hupos
  obtain ⟨hqτ, -, hdτ, -, -⟩ := hpb hτ8
  have hMτ : m0 * τ ^ 2 ≤ u := by
    rw [← hmτ, uctM_eq_sq_mul_mQ hτ0]
    have : m0 ≤ mQ τ := hm0p'.trans hqτ
    nlinarith only [sq_nonneg τ, this]
  have hMτ' : m0 * τ ≤ uctMderiv τ := by
    rw [uctMderiv_eq_mul_mD hτ0 (by linarith [hτ8.2])]
    have : m0 ≤ mD τ := hm0p'.trans hdτ
    nlinarith only [hτ0, this]
  have hdN : |uctMderiv τ - uctMderiv s| ≤ Lm * |s - τ| := by
    rcases le_total τ s with h | h
    · have := hLm hτ8 hs8 h
      rwa [abs_sub_comm] at this
    · have := hLm hs8 hτ8 h
      rwa [abs_sub_comm τ s] at this
  have hdle2 : |s - τ| ≤ 2 * Kd * t ^ 3 * s := by
    refine hdle.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (mono2 ht0 hτs ht1) hKd0]
  have hN_half : uctMderiv s / 2 ≤ uctMderiv τ := by
    have h1 : |uctMderiv τ - uctMderiv s| ≤ m0 * s / 2 := by
      refine hdN.trans ?_
      have := mul_le_mul_of_nonneg_left hdle2 hLm0
      nlinarith only [this, mul_le_mul_of_nonneg_right k3 hs0.le]
    linarith only [(abs_le.mp h1).1, hM']
  -- relative sizes
  have hpp1 := rel_small1 ht0 hτs ht1 hm0 hC10 hM he1
  have hqq1 := rel_small2 ht0 hτs ht1 hm0 hC10 hM' he2
  -- the phase `ϑ_{D₀}`
  obtain ⟨hθcd, -, -⟩ := hsmooth hK4 hc0 hτD hK4τ hα
  set θ : ℝ → ℝ := fctThetaD (v0 StripKernelChoice.star K4 t) with hθdef
  have hθk : ∀ k : ℕ, ∀ x : ℝ, 0 < x → |iteratedDeriv k θ x| ≤ M0 k * (1 + K4) * t ^ 2 * (x ^ k)⁻¹ :=
    fun k x hx => hM0 hK4 hc0 hτD hK4τ hα k x hx
  have hX1 : 0 ≤ (1 + K4) * M0 1 := mul_nonneg (by linarith only [hK4n]) (hM00 1)
  have hX2 : 0 ≤ (1 + K4) * M0 2 := mul_nonneg (by linarith only [hK4n]) (hM00 2)
  have hX3 : 0 ≤ (1 + K4) * M0 3 := mul_nonneg (by linarith only [hK4n]) (hM00 3)
  have hAe : A = (1 + K4) * M0 1 + 2 * ((1 + K4) * M0 2) + 3 * ((1 + K4) * M0 3) := by rw [hA]; ring
  have hwin : ∀ k : ℕ, (4 / 3 : ℝ) ^ k * (M0 k * (1 + K4)) ≤ A → ∀ z ∈ Icc (3 * s / 4) (5 * s / 4),
      |iteratedDeriv k θ z| ≤ A * t ^ 2 / s ^ k := by
    intro k hk z hz
    have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz.1
    refine (hθk k z hz0).trans ?_
    have h1 := invpow_win hs0 hz.1 k
    have h2 : 0 ≤ M0 k * (1 + K4) * t ^ 2 := mul_nonneg (mul_nonneg (hM00 k) (by linarith only [hK4n])) (sq_nonneg t)
    calc M0 k * (1 + K4) * t ^ 2 * (z ^ k)⁻¹ ≤ M0 k * (1 + K4) * t ^ 2 * ((4 / 3) ^ k * (s ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ((4 / 3 : ℝ) ^ k * (M0 k * (1 + K4))) * t ^ 2 * (s ^ k)⁻¹ := by ring
      _ ≤ A * t ^ 2 * (s ^ k)⁻¹ := by gcongr
      _ = A * t ^ 2 / s ^ k := by rw [div_eq_mul_inv]
  have hsw : s ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨by linarith only [hs0], by linarith only [hs0]⟩
  have hτw : τ ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨hτ1.le, hτ2.le⟩
  have hab1 : |iteratedDeriv 1 θ s - iteratedDeriv 1 θ τ| ≤ A * t ^ 2 / s ^ 2 * |s - τ| :=
    mvt_iter2 hθcd 1 hsw hτw (hwin 2 (by rw [hAe]; norm_num; nlinarith only [hX1, hX2, hX3]))
  have hab2 : |iteratedDeriv 2 θ s - iteratedDeriv 2 θ τ| ≤ A * t ^ 2 / s ^ 3 * |s - τ| :=
    mvt_iter2 hθcd 2 hsw hτw (hwin 3 (by rw [hAe]; norm_num; nlinarith only [hX1, hX2, hX3]))
  have hpt : ∀ k : ℕ, M0 k * (1 + K4) ≤ A → ∀ x : ℝ, 0 < x → |iteratedDeriv k θ x| ≤ A * t ^ 2 / x ^ k := by
    intro k hk x hx
    refine (hθk k x hx).trans ?_
    calc M0 k * (1 + K4) * t ^ 2 * (x ^ k)⁻¹ = (M0 k * (1 + K4)) * (t ^ 2 * (x ^ k)⁻¹) := by ring
      _ ≤ A * (t ^ 2 * (x ^ k)⁻¹) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = A * t ^ 2 / x ^ k := by rw [div_eq_mul_inv]; ring
  have hA1 : M0 1 * (1 + K4) ≤ A := by rw [hAe]; nlinarith only [hX1, hX2, hX3]
  have hA2 : M0 2 * (1 + K4) ≤ A := by rw [hAe]; nlinarith only [hX1, hX2, hX3]
  have ha1s : |iteratedDeriv 1 θ s| ≤ A * t ^ 2 / s := by simpa using hpt 1 hA1 s hs0
  have ha2s : |iteratedDeriv 2 θ s| ≤ A * t ^ 2 / s ^ 2 := hpt 2 hA2 s hs0
  have ha1τ : |iteratedDeriv 1 θ τ| ≤ A * t ^ 2 / τ := by simpa using hpt 1 hA1 τ hτ0
  have ha2τ : |iteratedDeriv 2 θ τ| ≤ A * t ^ 2 / τ ^ 2 := hpt 2 hA2 τ hτ0
  -- the Δ_curv value
  have hΔeq : stripDeltaCurv c θ τ = t ^ 4 / 2 * (iteratedDeriv 2 θ τ / uctMderiv τ - iteratedDeriv 1 θ τ / u) := by
    unfold stripDeltaCurv
    rw [← iteratedDeriv_one, hmτ, show 1 / (2 * c) = t ^ 4 / 2 by rw [← hcinv]; field_simp]
  have hΔ : |stripDeltaCurv c θ τ| ≤ 3 * A / m0 * t ^ 3 := by
    rw [hΔeq]
    exact delta_size ht0 (by linarith only [hτ1, hτs]) hm0 hA0 hMτ' hMτ ha1τ ha2τ
  -- phase and Binet pieces at the saddle
  rw [← ht] at hr0 hr1
  have hB1 : |deriv (binetPhase c) s| ≤ t ^ 4 / 12 := by
    have := iteratedDeriv_binetPhase_le StripKernelChoice.star hc1 (k := 1) le_rfl s
    rw [iteratedDeriv_one] at this
    have e : ((Nat.factorial 1 : ℕ) : ℝ) / (12 * c) = t ^ 4 / 12 := by
      rw [← hcinv]; norm_num [Nat.factorial]; field_simp
    rwa [e] at this
  have hB2 : |iteratedDeriv 2 (binetPhase c) s| ≤ t ^ 4 / 6 := by
    have := iteratedDeriv_binetPhase_le StripKernelChoice.star hc1 (k := 2) (by norm_num) s
    have e : ((Nat.factorial 2 : ℕ) : ℝ) / (12 * c) = t ^ 4 / 6 := by
      rw [← hcinv]; norm_num [Nat.factorial]; field_simp; ring
    rwa [e] at this
  obtain ⟨hp1, hp2⟩ := hBs hε hs0 (by linarith only [hs])
  have hw1 : |iteratedDeriv 1 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - iteratedDeriv 1 θ s| ≤
      Aw * t ^ 3 / s := by
    have := hMr hK4 hc0 hτD hK4τ hα 1 s hs0
    refine this.trans ?_
    have h5 : Mr 1 * (1 + K4) ≤ Aw := by
      rw [hAw]; nlinarith only [mul_nonneg (hMr0 2) (by linarith only [hK4n] : (0 : ℝ) ≤ 1 + K4), hMr0 1, hK4n]
    calc Mr 1 * (1 + K4) * t ^ 3 * (s ^ 1)⁻¹ = (Mr 1 * (1 + K4)) * (t ^ 3 / s) := by rw [pow_one]; ring
      _ ≤ Aw * (t ^ 3 / s) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have hw2 : |iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - iteratedDeriv 2 θ s| ≤
      Aw * t ^ 3 / s ^ 2 := by
    have := hMr hK4 hc0 hτD hK4τ hα 2 s hs0
    refine this.trans ?_
    have h5 : Mr 2 * (1 + K4) ≤ Aw := by
      rw [hAw]; nlinarith only [mul_nonneg (hMr0 1) (by linarith only [hK4n] : (0 : ℝ) ≤ 1 + K4), hMr0 2, hK4n]
    calc Mr 2 * (1 + K4) * t ^ 3 * (s ^ 2)⁻¹ = (Mr 2 * (1 + K4)) * (t ^ 3 / s ^ 2) := by ring
      _ ≤ Aw * (t ^ 3 / s ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have hpp : u - uctM s = t ^ 4 * ((deriv (outerTheta ε) s - ctTheta1 ε) -
      deriv (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - deriv (binetPhase c) s) := by
    rw [hu, hr0, ← hcinv]; ring
  have hqq : R' - uctMderiv s = t ^ 4 * (iteratedDeriv 2 (outerTheta ε) s -
      iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s -
      iteratedDeriv 2 (binetPhase c) s) := by
    rw [hR', hr1, ← hcinv]; ring
  rw [← iteratedDeriv_one (f := fctThetaD (vTotal StripKernelChoice.star K4 c α t))] at hpp
  have hX1b := xbound1 ht0 hτs ht1 hm0 hBs0 hAw0 hM hp1 hB1 hw1
  have hX2b := xbound2 ht0 hτs ht1 hm0 hBs0 hAw0 hM' hp2 hB2 hw2
  have hdleC : |s - τ| ≤ Cx * t ^ 4 * (s + t ^ 2 / s ^ 2) := by
    refine hdle.trans ?_
    have h5 : 0 ≤ t ^ 4 * (s + t ^ 2 / s ^ 2) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (show Kd ≤ Cx by rw [hCx]; linarith only [hC10]) h5]
  have hdu1 : |u - uctM s| ≤ Cx * t ^ 4 * (s ^ 2 + t ^ 2 / s) := by
    refine he1.trans ?_
    have h5 : 0 ≤ t ^ 4 * (s ^ 2 + t ^ 2 / s) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (show C1 ≤ Cx by rw [hCx]; linarith only [hKd0]) h5]
  have hc1b := cross1 ht0 hτs ht1 hm0 hA0 hCx0 hM huM hdu1 ha1s hab1 hdleC
  have hc2b := cross2 ht0 hτs ht1 hm0 hA0 hCx0 hLm0 hM' hN_half hdN ha2s hab2 hdleC
  have hNpos : 0 < uctMderiv τ := lt_of_lt_of_le (by positivity) hMτ'
  have hid : ((u - uctM s) / uctM s - (R' - uctMderiv s) / uctMderiv s) / 2 - stripDeltaCurv c θ τ =
      t ^ 4 / 2 * ((((deriv (outerTheta ε) s - ctTheta1 ε) - deriv (binetPhase c) s -
          (iteratedDeriv 1 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - iteratedDeriv 1 θ s)) / uctM s -
        (iteratedDeriv 2 (outerTheta ε) s - iteratedDeriv 2 (binetPhase c) s -
          (iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - iteratedDeriv 2 θ s)) / uctMderiv s) -
        (iteratedDeriv 1 θ s / uctM s - iteratedDeriv 1 θ τ / u) +
        (iteratedDeriv 2 θ s / uctMderiv s - iteratedDeriv 2 θ τ / uctMderiv τ)) := by
    rw [hpp, hqq, hΔeq]
    field_simp
    ring
  rw [hid]
  have hZ : |(((deriv (outerTheta ε) s - ctTheta1 ε) - deriv (binetPhase c) s -
          (iteratedDeriv 1 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - iteratedDeriv 1 θ s)) / uctM s -
        (iteratedDeriv 2 (outerTheta ε) s - iteratedDeriv 2 (binetPhase c) s -
          (iteratedDeriv 2 (fctThetaD (vTotal StripKernelChoice.star K4 c α t)) s - iteratedDeriv 2 θ s)) / uctMderiv s) -
        (iteratedDeriv 1 θ s / uctM s - iteratedDeriv 1 θ τ / u) +
        (iteratedDeriv 2 θ s / uctMderiv s - iteratedDeriv 2 θ τ / uctMderiv τ)| ≤ K1 + K2 + K3 + K4' := by
    have key : ∀ x1 x2 c3 c4 : ℝ, |x1| ≤ K1 → |x2| ≤ K2 → |c3| ≤ K3 → |c4| ≤ K4' →
        |x1 - x2 - c3 + c4| ≤ K1 + K2 + K3 + K4' := by
      intro x1 x2 c3 c4 h1 h2 h3 h4
      have := abs_le.mp h1
      have := abs_le.mp h2
      have := abs_le.mp h3
      have := abs_le.mp h4
      rw [abs_le]; constructor <;> linarith
    exact key _ _ _ _ hX1b hX2b hc1b hc2b
  have hfin : t ^ 4 / 2 * (K1 + K2 + K3 + K4') = Kfin * t ^ 4 := by rw [hKfin]; ring
  have hKle : Kfin ≤ 2 * C1 / m0 + 3 * A / m0 + Kd + Kfin := by
    have : 0 ≤ 2 * C1 / m0 + 3 * A / m0 + Kd := by positivity
    linarith only [this]
  refine ⟨⟨hτ1, hτ2, ?_⟩, ⟨hu_half, hR_half, ?_, ?_, ?_⟩, ?_⟩
  · refine hdle.trans ?_
    have h5 : 0 ≤ t ^ 4 * (s + t ^ 2 / s ^ 2) := by positivity
    have : Kd ≤ 2 * C1 / m0 + 3 * A / m0 + Kd + Kfin := by
      have : 0 ≤ 2 * C1 / m0 + 3 * A / m0 + Kfin := by positivity
      linarith only [this]
    nlinarith only [mul_le_mul_of_nonneg_right this h5]
  · refine hpp1.trans ?_
    have : 2 * C1 / m0 ≤ 2 * C1 / m0 + 3 * A / m0 + Kd + Kfin := by
      have : 0 ≤ 3 * A / m0 + Kd + Kfin := by positivity
      linarith only [this]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · refine hqq1.trans ?_
    have : 2 * C1 / m0 ≤ 2 * C1 / m0 + 3 * A / m0 + Kd + Kfin := by
      have : 0 ≤ 3 * A / m0 + Kd + Kfin := by positivity
      linarith only [this]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · refine hΔ.trans ?_
    have : 3 * A / m0 ≤ 2 * C1 / m0 + 3 * A / m0 + Kd + Kfin := by
      have : 0 ≤ 2 * C1 / m0 + Kd + Kfin := by positivity
      linarith only [this]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < t ^ 4 / 2)]
    calc t ^ 4 / 2 * _ ≤ t ^ 4 / 2 * (K1 + K2 + K3 + K4') := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = Kfin * t ^ 4 := hfin
      _ ≤ _ := mul_le_mul_of_nonneg_right hKle (by positivity)

/-- info: 'FormalResearch.SignUncertainty.macCancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macCancel

end FormalResearch.SignUncertainty
