/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdCancel
public import FormalResearch.SignUncertainty.FctWarpMacIdZeta
public import FormalResearch.SignUncertainty.FctWarpMidCoeffA

/-!
# Macroscopic band `fct:warp-asymp` (3): the saddle modulus against the datum, to relative `O(c⁻¹)`

`ratio_assembly` (pure algebra) and `macRatioA`: with `u = R̃(s) - θ₁/c`, `τ = τ₀(u)`, `1 + Δ = 1 + Δ_curv(τ)`,

`√(2π/c) 𝒵(s) m(s)^{-1/2} √(m'(s)/R̃'(s)) e^{X(s)} ‖1+ζ(s)‖ ≤ (1 + C c⁻¹) √(2π/c) 𝒵(τ) u^{-1/2} e^{v(τ)} (1 + Δ) ‖1+ζ(τ)‖`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

lemma ratio_assembly {S Zs Zt Ms u Mp R ex1 ex2 d1 Ns Nt X V : ℝ} (hS : 0 ≤ S) (hZs : 0 < Zs) (hZt : 0 < Zt)
    (hMs : 0 < Ms) (hu : 0 < u) (hMp : 0 < Mp) (hR : 0 < R) (hd1 : 0 < d1) (hNs : 0 < Ns) (hNt : 0 < Nt)
    (hex1 : ex1 = Real.exp X) (hex2 : ex2 = Real.exp V)
    (hl : |Real.log (Zs / Zt) + (Real.log (Real.sqrt (u / Ms) * Real.sqrt (Mp / R)) - Real.log d1) + (X - V) +
      Real.log (Ns / Nt)| ≤ 1) :
    S * Zs * (Real.sqrt Ms)⁻¹ * Real.sqrt (Mp / R) * ex1 * Ns ≤
      (1 + 2 * |Real.log (Zs / Zt) + (Real.log (Real.sqrt (u / Ms) * Real.sqrt (Mp / R)) - Real.log d1) + (X - V) +
        Real.log (Ns / Nt)|) * (S * Zt * (Real.sqrt u)⁻¹ * ex2 * d1 * Nt) := by
  set ℓ := Real.log (Zs / Zt) + (Real.log (Real.sqrt (u / Ms) * Real.sqrt (Mp / R)) - Real.log d1) + (X - V) +
    Real.log (Ns / Nt) with hℓ
  have hJ : 0 < Real.sqrt (u / Ms) * Real.sqrt (Mp / R) := by positivity
  have hexp : Real.exp ℓ = (Zs / Zt) * (Real.sqrt (u / Ms) * Real.sqrt (Mp / R)) / d1 * (Real.exp X / Real.exp V) *
      (Ns / Nt) := by
    rw [hℓ, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub,
      Real.exp_log (by positivity), Real.exp_log hJ, Real.exp_log hd1, Real.exp_log (by positivity)]
    ring
  have hsq : Real.sqrt (u / Ms) = Real.sqrt u / Real.sqrt Ms := Real.sqrt_div hu.le _
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsM : 0 < Real.sqrt Ms := Real.sqrt_pos.mpr hMs
  have hR' : S * Zs * (Real.sqrt Ms)⁻¹ * Real.sqrt (Mp / R) * ex1 * Ns =
      (S * Zt * (Real.sqrt u)⁻¹ * ex2 * d1 * Nt) * Real.exp ℓ := by
    rw [hexp, hsq, hex1, hex2]
    field_simp
  rw [hR']
  have hRHS : 0 ≤ S * Zt * (Real.sqrt u)⁻¹ * ex2 * d1 * Nt := by rw [hex2]; positivity
  have h1 : Real.exp ℓ ≤ 1 + 2 * |ℓ| := by
    have := Real.abs_exp_sub_one_le hl
    have := (abs_le.mp this).2
    linarith only [this]
  calc (S * Zt * (Real.sqrt u)⁻¹ * ex2 * d1 * Nt) * Real.exp ℓ
      ≤ (S * Zt * (Real.sqrt u)⁻¹ * ex2 * d1 * Nt) * (1 + 2 * |ℓ|) := mul_le_mul_of_nonneg_left h1 hRHS
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem macRatioA (K4 : ℝ) (hK4 : 1 ≤ K4) (KL : ℝ) (hKL : 0 ≤ KL) :
    ∃ C s₀ c₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧ s₀ ≤ 1 / 10 ∧ 16 ≤ c₀ ∧
      ∀ {ε c α L1 s u τ R' : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ s₀ →
        u = farRt StripKernelChoice.star K4 ε c α s - ctTheta1 ε / c → τ = tau0 u → R' = deriv (farRt StripKernelChoice.star K4 ε c α) s →
        0 < u ∧ 0 < R' ∧
        Real.sqrt (2 * π / c) * zBar s * (Real.sqrt (uctM s))⁻¹ * Real.sqrt (uctMderiv s / R') *
            Real.exp (ampX K4 c α s) * ‖1 + zetaM c L1 s‖ ≤
          (1 + C * c⁻¹) * (Real.sqrt (2 * π / c) * zBar τ * (Real.sqrt u)⁻¹ *
            Real.exp (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) τ) *
            (1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
            ‖1 + zetaM c L1 τ‖) := by
  obtain ⟨Kc, cc, hKc0, hcc16, hcancel⟩ := macCancel StripKernelChoice.star K4 hK4
  obtain ⟨s₀, Kz, cz, hs₀0, hs₀1, hKz0, hcz1, hzeta⟩ := zeta_ratio KL hKL
  obtain ⟨z0, Zmax, hz0, hzb⟩ := zBar_bounds
  obtain ⟨Kzb, hKzb0, hlipz⟩ := lip_zBar
  obtain ⟨Kv, hKv0, hsmooth⟩ := theta0_smooth StripKernelChoice.star
  set E1 : ℝ := 5 * Kzb * Kc / (8 * z0) with hE1
  set E2 : ℝ := Kc + 4 * Kc ^ 2 with hE2
  set E3 : ℝ := 1 / 12 + 5 * Kv * Kc with hE3
  set E4 : ℝ := 10 * Kz * Kc with hE4
  set Etot : ℝ := 2 * E1 + E2 + E3 + E4 with hEtot
  have hE10 : 0 ≤ E1 := by positivity
  have hEtot0 : 0 ≤ Etot := by positivity
  set Sg : ℝ := Kc + E1 + 2 * Kz * Kc + Etot with hSg
  have hSg0 : 0 ≤ Sg := by positivity
  set η0 : ℝ := 1 / (2 * Sg + 2) with hη0
  have hη0p : 0 < η0 := by positivity
  obtain ⟨c3, hc31, hc3⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := η0) (by norm_num) hη0p
  refine ⟨2 * Etot, s₀, max (max cc cz) (max 16 c3), by positivity, hs₀0, hs₀1,
    (le_max_left 16 c3).trans (le_max_right _ _), ?_⟩
  intro ε c α L1 s u τ R' hε hc hL1 hτD hK4τ hα hτs hs hu hτ hR'
  have hcc : cc ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcz' : cz ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc16 : 16 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc3' : c3 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := by linarith only [hc16]
  have hc0 : 0 < c := by linarith only [hc1]
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcτ : t ^ 4 * c = 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc0.ne'
  have hcinv : c⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have htη : t ≤ η0 := hc3 c hc3'
  have hs10 : s ≤ 1 / 10 := hs.trans hs₀1
  have hs0 : 0 < s := by linarith only [ht0, hτs]
  have hs8 : s ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hs0, by linarith⟩
  obtain ⟨⟨hτ1, hτ2, hd⟩, ⟨hu_half, hR_half, hpM, hqM, hΔ⟩, hcan⟩ :=
    hcancel hε hcc hτD hK4τ hα hτs hs10 hu hτ hR'
  have ht4 : t ^ 4 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
  have ht3 : t ^ 3 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
  have hSgt : Sg * t ≤ 1 / 2 := by
    have : Sg * η0 ≤ 1 / 2 := by
      rw [hη0, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith only [hSg0]
    nlinarith only [mul_le_mul_of_nonneg_left htη hSg0, this]
  -- positivity of the data
  have hMpos : 0 < uctM s := uctM_pos hs0
  have hM'pos : 0 < uctMderiv s := uctMderiv_pos hs0
  have huM : uctM s / 2 ≤ u := by linarith only [(abs_le.mp hu_half).1]
  have hRM : uctMderiv s / 2 ≤ R' := by linarith only [(abs_le.mp hR_half).1]
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) huM
  have hRpos : 0 < R' := lt_of_lt_of_le (by positivity) hRM
  refine ⟨hupos, hRpos, ?_⟩
  have hτ0 : 0 < τ := by linarith only [hτ1, hs0]
  have hτ8 : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ0, by linarith only [hτ2, hs10]⟩
  have hd2 : |s - τ| ≤ 5 * Kc * t ^ 4 := by
    refine hd.trans ?_
    have h1 : s + t ^ 2 / s ^ 2 ≤ 5 := by
      have : t ^ 2 / s ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [pow_le_pow_left₀ ht0.le hτs 2]
      linarith only [this, hs10]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Kc * t ^ 4)]
  have hSgE1 : E1 ≤ Sg := by linarith only [hSg, hKc0, hEtot0, mul_nonneg hKz0 hKc0]
  have hSgKc : Kc ≤ Sg := by linarith only [hSg, hE10, hEtot0, mul_nonneg hKz0 hKc0]
  have hSgEt : Etot ≤ Sg := by linarith only [hSg, hE10, hKc0, mul_nonneg hKz0 hKc0]
  have hSgKz : 5 * Kz * Kc ≤ Sg := by
    have hE20 : 0 ≤ E2 := by rw [hE2]; positivity
    have hE30 : 0 ≤ E3 := by rw [hE3]; positivity
    have hzk := mul_nonneg hKz0 hKc0
    rw [hSg, hEtot, hE4]
    nlinarith only [hE10, hE20, hE30, hKc0, hzk]
  have hΔ' : |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 t)) τ| ≤ 1 / 2 := by
    refine hΔ.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left ht3 hKc0, hSgt, hKc0, hE10, hKz0, hEtot0, ht0, hSgKc]
  -- (1) the profile `zBar`
  have hlz : |zBar s - zBar τ| ≤ Kzb * |s - τ| / 8 := by
    rcases le_total s τ with h | h
    · have h1 := hlipz hs8 hτ8 h
      have e1 : |zBar s - zBar τ| = |zBar τ - zBar s| := abs_sub_comm _ _
      have e2 : |τ - s| = |s - τ| := abs_sub_comm _ _
      rw [e1]
      refine h1.trans ?_
      rw [e2]
      have hb : τ ≤ 1 / 8 := hτ8.2
      nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hKzb0 (abs_nonneg (s - τ)))]
    · have h1 := hlipz hτ8 hs8 h
      refine h1.trans ?_
      have hb : s ≤ 1 / 8 := hs8.2
      nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hKzb0 (abs_nonneg (s - τ)))]
  obtain ⟨hzs, -⟩ := hzb hs8
  obtain ⟨hzt, -⟩ := hzb hτ8
  have hZs : 0 < zBar s := zBar_pos hs0 (by linarith)
  have hZt : 0 < zBar τ := zBar_pos hτ0 (by linarith [hτ8.2])
  have hrat1 : |zBar s / zBar τ - 1| ≤ E1 * t ^ 4 := by
    have e : zBar s / zBar τ - 1 = (zBar s - zBar τ) / zBar τ := by field_simp
    rw [e, abs_div, abs_of_pos hZt, div_le_iff₀ hZt]
    have h1 : |zBar s - zBar τ| ≤ 5 * Kzb * Kc * t ^ 4 / 8 := by
      refine hlz.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hd2 hKzb0]
    have h2 : E1 * t ^ 4 * zBar τ ≥ E1 * t ^ 4 * z0 := mul_le_mul_of_nonneg_left hzt (by positivity)
    have h3 : E1 * t ^ 4 * z0 = 5 * Kzb * Kc * t ^ 4 / 8 := by rw [hE1]; field_simp
    linarith only [h1, h2, h3]
  have hrat1' : |zBar s / zBar τ - 1| ≤ 1 / 2 := by
    refine hrat1.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left ht4 hE10, mul_le_mul_of_nonneg_right hSgE1 ht0.le, hSgt]
  have hlog1 : |Real.log (zBar s / zBar τ)| ≤ 2 * (E1 * t ^ 4) :=
    (abs_log_le_two hrat1').trans (by linarith only [hrat1])
  -- (2) the cancellation term
  have hp12 : |(u - uctM s) / uctM s| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]; linarith only [hu_half]
  have hq12 : |(R' - uctMderiv s) / uctMderiv s| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hM'pos, div_le_iff₀ hM'pos]; linarith only [hR_half]
  have hcl := mid_logJ_cancel hMpos hM'pos hp12 hq12
  rw [show uctM s + (u - uctM s) = u by ring, show uctMderiv s + (R' - uctMderiv s) = R' by ring] at hcl
  set Δ : ℝ := stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 t)) τ with hΔdef
  have hΔ1 : |Δ| < 1 := by linarith only [hΔ']
  have hlogΔ : |Real.log (1 + Δ) - Δ| ≤ 2 * Δ ^ 2 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -Δ) (by rw [abs_neg]; exact hΔ1) 1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add] at h
    have h2 : |Δ| ^ 2 / (1 - |Δ|) ≤ 2 * Δ ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hΔ'])]
      nlinarith only [hΔ', sq_abs Δ, sq_nonneg Δ, abs_nonneg Δ]
    rw [abs_neg] at h
    have : |Real.log (1 + Δ) - Δ| = |-Δ + Real.log (1 + Δ)| := by congr 1; ring
    rw [this]
    exact h.trans (by rw [pow_succ, pow_one] at *; exact h2)
  have hsqp : ((u - uctM s) / uctM s) ^ 2 ≤ Kc ^ 2 * t ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hpM 2
    rw [sq_abs] at this
    refine this.trans ?_
    have : (Kc * t ^ 3) ^ 2 = Kc ^ 2 * t ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)) (sq_nonneg _)
  have hsqq : ((R' - uctMderiv s) / uctMderiv s) ^ 2 ≤ Kc ^ 2 * t ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hqM 2
    rw [sq_abs] at this
    refine this.trans ?_
    have : (Kc * t ^ 3) ^ 2 = Kc ^ 2 * t ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)) (sq_nonneg _)
  have hsqΔ : Δ ^ 2 ≤ Kc ^ 2 * t ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    rw [sq_abs] at this
    refine this.trans ?_
    have : (Kc * t ^ 3) ^ 2 = Kc ^ 2 * t ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)) (sq_nonneg _)
  have hlog2 : |Real.log (Real.sqrt (u / uctM s) * Real.sqrt (uctMderiv s / R')) - Real.log (1 + Δ)| ≤ E2 * t ^ 4 := by
    set J := Real.log (Real.sqrt (u / uctM s) * Real.sqrt (uctMderiv s / R')) with hJ
    set P := ((u - uctM s) / uctM s - (R' - uctMderiv s) / uctMderiv s) / 2 with hP
    have a1 : |J - P| ≤ ((u - uctM s) / uctM s) ^ 2 + ((R' - uctMderiv s) / uctMderiv s) ^ 2 := hcl
    have a2 : |P - Δ| ≤ Kc * t ^ 4 := hcan
    have a3 : |Real.log (1 + Δ) - Δ| ≤ 2 * Δ ^ 2 := hlogΔ
    have e : J - Real.log (1 + Δ) = (J - P) + (P - Δ) - (Real.log (1 + Δ) - Δ) := by ring
    rw [e]
    have b1 := abs_sub ((J - P) + (P - Δ)) (Real.log (1 + Δ) - Δ)
    have b2 := abs_add_le (J - P) (P - Δ)
    rw [hE2]
    nlinarith only [b1, b2, a1, a2, a3, hsqp, hsqq, hsqΔ]
  -- (3) the exponent
  have hX : |ampX K4 c α s - vTotal StripKernelChoice.star K4 c α t τ| ≤ E3 * t ^ 4 := by
    obtain ⟨-, hv_cd, hvder⟩ := hsmooth hK4 hc0 hτD hK4τ hα
    have hsw : s ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨by linarith only [hs0], by linarith only [hs0]⟩
    have hτw : τ ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨hτ1.le, hτ2.le⟩
    have hv := mvt_iter2 hv_cd 0 hsw hτw (Λ := Kv * t) (fun z _ => by
      rw [iteratedDeriv_one]; exact hvder z)
    simp only [iteratedDeriv_zero] at hv
    have hre : |(binetDiff c (Complex.I * (s : ℂ))).re| ≤ t ^ 4 / 12 := by
      have := (binetRe_symW StripKernelChoice.star hc1).bound 0 s hs8
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, inv_one, mul_one] at this
      rwa [hcinv, one_div, ← div_eq_inv_mul] at this
    have e : ampX K4 c α s - vTotal StripKernelChoice.star K4 c α t τ =
        (binetDiff c (Complex.I * (s : ℂ))).re + (vTotal StripKernelChoice.star K4 c α t s -
          vTotal StripKernelChoice.star K4 c α t τ) := by
      unfold ampX ampXK; rw [← ht]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h5 : Kv * t * |s - τ| ≤ 5 * Kv * Kc * t ^ 4 := by
      have := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hKv0 ht0.le)
      have h6 : Kv * t * (5 * Kc * t ^ 4) ≤ 5 * Kv * Kc * t ^ 4 := by
        have : Kv * Kc * t ^ 4 * t ≤ Kv * Kc * t ^ 4 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
        nlinarith only [this]
      linarith only [this, h6]
    rw [hE3]
    nlinarith only [hre, hv, h5]
  -- (4) the `ζ`-factor
  obtain ⟨hN1, -, hN2⟩ := hzeta hcz' hL1 hs0 hs hτ1 hτ2
  have hKzd : Kz * |s - τ| ≤ 5 * Kz * Kc * t ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hd2 hKz0]
  have hKzd2 : 5 * Kz * Kc * t ^ 4 ≤ 1 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ 5 * Kz * Kc), mul_le_mul_of_nonneg_right hSgKz ht0.le, hSgt]
  have hN2' : |‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖ - 1| ≤ 1 / 2 := hN2.trans (by linarith only [hKzd, hKzd2])
  have hNt : 0 < ‖1 + zetaM c L1 τ‖ := lt_of_lt_of_le (by norm_num) hN1
  have hNs : 0 < ‖1 + zetaM c L1 s‖ := by
    have h := (abs_le.mp hN2').1
    have : 0 < ‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖ := by linarith only [h]
    exact (div_pos_iff_of_pos_right hNt).mp this
  have hlog4 : |Real.log (‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖)| ≤ E4 * t ^ 4 := by
    refine (abs_log_le_two hN2').trans ?_
    rw [hE4]
    nlinarith only [hN2, hKzd]
  -- assembly
  have hlz4 : |Real.log (zBar s / zBar τ)| ≤ 2 * E1 * t ^ 4 := by linarith only [hlog1]
  have tri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    have h1 := abs_add_le (a + b + c) d
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le a b
    linarith only [h1, h2, h3]
  have hd1pos : 0 < 1 + Δ := by linarith only [(abs_lt.mp hΔ1).1]
  have hℓ : |Real.log (zBar s / zBar τ) +
      (Real.log (Real.sqrt (u / uctM s) * Real.sqrt (uctMderiv s / R')) - Real.log (1 + Δ)) +
      (ampX K4 c α s - vTotal StripKernelChoice.star K4 c α t τ) +
      Real.log (‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖)| ≤ Etot * t ^ 4 := by
    refine (tri4 _ _ _ _).trans ?_
    rw [hEtot]
    nlinarith only [hlz4, hlog2, hX, hlog4]
  have hEt : Etot * t ^ 4 ≤ 1 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht4 hEtot0, mul_le_mul_of_nonneg_right hSgEt ht0.le, hSgt]
  have hmain := ratio_assembly (S := Real.sqrt (2 * π / c)) (Zs := zBar s) (Zt := zBar τ) (Ms := uctM s)
    (u := u) (Mp := uctMderiv s) (R := R') (ex1 := Real.exp (ampX K4 c α s))
    (ex2 := Real.exp (vTotal StripKernelChoice.star K4 c α t τ)) (d1 := 1 + Δ)
    (Ns := ‖1 + zetaM c L1 s‖) (Nt := ‖1 + zetaM c L1 τ‖) (X := ampX K4 c α s)
    (V := vTotal StripKernelChoice.star K4 c α t τ) (Real.sqrt_nonneg _) hZs hZt hMpos hupos hM'pos hRpos
    hd1pos hNs hNt rfl rfl (hℓ.trans (hEt.trans (by norm_num)))
  refine hmain.trans ?_
  have hfac : 0 ≤ Real.sqrt (2 * π / c) * zBar τ * (Real.sqrt u)⁻¹ *
      Real.exp (vTotal StripKernelChoice.star K4 c α t τ) * (1 + Δ) * ‖1 + zetaM c L1 τ‖ := by
    have := hd1pos
    positivity
  have hcoef : 1 + 2 * |Real.log (zBar s / zBar τ) +
      (Real.log (Real.sqrt (u / uctM s) * Real.sqrt (uctMderiv s / R')) - Real.log (1 + Δ)) +
      (ampX K4 c α s - vTotal StripKernelChoice.star K4 c α t τ) +
      Real.log (‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖)| ≤ 1 + 2 * Etot * c⁻¹ := by
    rw [hcinv]; nlinarith only [hℓ]
  exact mul_le_mul_of_nonneg_right hcoef hfac

/-- info: 'FormalResearch.SignUncertainty.macRatioA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms macRatioA

end FormalResearch.SignUncertainty
