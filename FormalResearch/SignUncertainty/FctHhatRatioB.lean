/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatRatioA
public import FormalResearch.SignUncertainty.FctWarpMacBId5

/-!
# The `ĥ` saddle modulus against the datum, regime B (`fct:hhat-mac`)

`hhat_ratio_tail`: the algebraic tail shared by the saddle-modulus comparisons: from `‖a‖ ≤ q · (pf s^{-1/2})`, `q m'(τ) ≤ E_v cosh^{-2}(πτ/2) m'(s) e^{S₁}`
and `m'(s) ≤ R̃'(s) e^{S₂}` it follows that `(π|C_Ai|/4) c^{-1/2} s‖a‖√(2π/μ) ≤ (1 + 2(2S₁+S₂)) |C_Ai| (π²/4) √(π/3) c⁻¹ E_v cosh^{-2}(πτ/2)/m'(τ)`.
`hhatRatioB`: the regime-B saddle modulus (`τ_a ≤ s ≤ 2c^{1/4}`) is the datum `e^{v} I_osc^{ĥ,D}` up to the relative error `O((1+s)²/c)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- **The algebraic tail of the saddle-modulus comparison** (see the module docstring). -/
lemma hhat_ratio_tail {c s μ R' Ms Mt cs cst Evt q pf nrm S1 S2 CA : ℝ} (hc0 : 0 < c) (hs0 : 0 < s) (hMs : 0 < Ms) (hR' : 0 < R')
    (hMt : 0 < Mt) (hCA : 0 ≤ CA) (hpf0 : 0 ≤ pf) (hg2 : (pf * s ^ (-(1 / 2 : ℝ))) ^ 2 = π ^ 2 / (6 * Ms)) (hμ : μ = c * s ^ 2 * R')
    (hq0 : 0 ≤ q) (hN : nrm ≤ q * (pf * s ^ (-(1 / 2 : ℝ)))) (hEvt : 0 < Evt) (hcst : 0 < cst)
    (hb : q * Mt ≤ Evt * cst * Ms * Real.exp S1) (hMsR : Ms ≤ R' * Real.exp S2) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2)
    (hE : 2 * S1 + S2 ≤ 1) :
    π * CA / 4 * c ^ (-(1 / 2 : ℝ)) * (s * nrm * Real.sqrt (2 * π / μ)) ≤
      CA * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ * ((1 + 2 * (2 * S1 + S2)) * Evt * cst / Mt) := by
  have hsr0 : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs0 _
  have hμpos : 0 < μ := by rw [hμ]; positivity
  have hE0 : 0 ≤ 2 * S1 + S2 := by linarith only [hS1, hS2]
  have hexp_bd : Real.exp (2 * S1 + S2) ≤ (1 + (2 * S1 + S2)) ^ 2 := by
    have h1 : |2 * S1 + S2| ≤ 1 := by rw [abs_of_nonneg hE0]; exact hE
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_le h1)).2
    rw [abs_of_nonneg (by linarith only [hE0])] at h2
    nlinarith only [h2, hE0]
  have hkey : q ^ 2 * Mt ^ 2 ≤ ((1 + (2 * S1 + S2)) * Evt * cst) ^ 2 * (Ms * R') := by
    calc q ^ 2 * Mt ^ 2 = (q * Mt) ^ 2 := by ring
      _ ≤ (Evt * cst * Ms * Real.exp S1) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = Evt ^ 2 * cst ^ 2 * (Ms * Ms) * Real.exp (2 * S1) := by
          rw [mul_pow, mul_pow, mul_pow, _root_.sq (Real.exp S1), ← Real.exp_add]; ring_nf
      _ ≤ Evt ^ 2 * cst ^ 2 * (Ms * (R' * Real.exp S2)) * Real.exp (2 * S1) := by gcongr
      _ = Evt ^ 2 * cst ^ 2 * (Ms * R') * Real.exp (2 * S1 + S2) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          rw [mul_pow, mul_pow]
          have : 0 ≤ Evt ^ 2 * cst ^ 2 * (Ms * R') := by positivity
          nlinarith only [mul_le_mul_of_nonneg_left hexp_bd this]
  have hZ : s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ) =
      π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹ := by
    have hZ0 : 0 ≤ s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ) := by positivity
    have hR0 : 0 ≤ π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹ := by positivity
    refine (sq_eq_sq₀ hZ0 hR0).mp ?_
    rw [mul_pow, mul_pow, hg2, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hμ]
    field_simp
    norm_num
  have hT1 : q * (Real.sqrt (Ms * R'))⁻¹ ≤ (1 + (2 * S1 + S2)) * Evt * cst / Mt := by
    have hP0 : 0 ≤ q * (Real.sqrt (Ms * R'))⁻¹ := by positivity
    have hR0 : 0 ≤ (1 + (2 * S1 + S2)) * Evt * cst / Mt := by positivity
    refine (pow_le_pow_iff_left₀ hP0 hR0 (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), div_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact hkey
  have hsq : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc0.le]
  have hcr : c ^ (-(1 / 2 : ℝ)) = (Real.sqrt c)⁻¹ := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hc0.le]
  have h1E : 1 + (2 * S1 + S2) ≤ 1 + 2 * (2 * S1 + S2) := by linarith only [hE0]
  calc π * CA / 4 * c ^ (-(1 / 2 : ℝ)) * (s * nrm * Real.sqrt (2 * π / μ))
      ≤ π * CA / 4 * c ^ (-(1 / 2 : ℝ)) * (s * (q * (pf * s ^ (-(1 / 2 : ℝ)))) * Real.sqrt (2 * π / μ)) := by
        gcongr
    _ = π * CA / 4 * c ^ (-(1 / 2 : ℝ)) * q * (s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ)) := by ring
    _ = π * CA / 4 * c ^ (-(1 / 2 : ℝ)) * q *
          (π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹) := by rw [hZ]
    _ = CA * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ * (q * (Real.sqrt (Ms * R'))⁻¹) := by
        rw [hcr, ← hsq]; ring
    _ ≤ CA * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ * ((1 + (2 * S1 + S2)) * Evt * cst / Mt) := by gcongr
    _ ≤ _ := by
        gcongr

set_option maxHeartbeats 6400000 in
/-- **The `ĥ` saddle modulus against the datum, regime B**: for `τ_a ≤ s ≤ 2c^{1/4}` with `R̃(s) = L`, `u = L - θ₁⁻/c`,
`(π|C_Ai|/4) c^{-1/2} √(2π/(c R̃'(s))) ‖hhatMacAmp(s)‖ ≤ (1 + K_η (1+s)²/c) c⁻¹ e^{v(τ₀(u))} I_osc^{ĥ,D}(u)`. -/
theorem hhatRatioB {K4 τa : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (hτa : 0 < τa) :
    ∃ Kη c₀ : ℝ, 0 ≤ Kη ∧ 16 ≤ c₀ ∧ ∀ {c α L1 L s : ℝ}, Zp .ce K4 (-1) c α → c₀ ≤ c → hhatAdm h K4 c L1 α → τa ≤ s →
      s ≤ 2 * c ^ (1 / 4 : ℝ) → farRK .ce K4 (-1) c α s = L →
      0 < L - ctTheta1 (-1) / c ∧ 0 < deriv (farRK .ce K4 (-1) c α) s ∧
      s / 2 < tau0 (L - ctTheta1 (-1) / c) ∧ tau0 (L - ctTheta1 (-1) / c) < 2 * s ∧
      π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt (2 * π / (c * deriv (farRK .ce K4 (-1) c α) s)) * ‖hhatMacAmp K4 c L1 α s‖) ≤
        (1 + Kη * ((1 + s) ^ 2 / c)) *
          (c⁻¹ * (Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) (tau0 (L - ctTheta1 (-1) / c))) *
            uctIoscH (L - ctTheta1 (-1) / c))) := by
  obtain ⟨C0, c1, hC0, hc1, hsub⟩ := uctM_sub_u .ce hK4 hτa
  obtain ⟨K1, δ0, hK1, hδ0, hst⟩ := s_tau_close .ce hτa
  obtain ⟨Km, hKm0, hKm⟩ := mprime_ratio_lip hτa
  obtain ⟨K5, hK50, hK5⟩ := Rp_close .ce hK4 hτa
  obtain ⟨τv, hτv0, hvb⟩ := vTotal_bounds .ce
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  obtain ⟨M, cM, hM0, hcM16, hPhi⟩ := hhatPhi_norm_le hK4 h
  have hm0 : 0 < uctM τa := uctM_pos hτa
  set m0 := uctM τa with hm0def
  set Eκ : ℝ := 2 * (8 + M + π * (K1 * C0) + 2 * (Km * K1 * C0)) + 2 * K5 / τa with hEκ
  have hEκ0 : 0 ≤ Eκ := by rw [hEκ]; positivity
  set Ssum : ℝ := 1 + Eκ + Km * K1 * C0 + 2 * K5 / τa with hSsum
  have hSpos : 0 < Ssum := by rw [hSsum]; positivity
  obtain ⟨M1, -, hM1⟩ := exists_rpow_le (p := 1 / 2) (η := 1 / (18 * Ssum)) (by norm_num) (by positivity)
  obtain ⟨M2, -, hM2⟩ := exists_rpow_le (p := 1 / 4) (η := min τv (τa / 20)) (by norm_num) (lt_min hτv0 (by positivity))
  refine ⟨2 * Eκ, max (max (max c1 cM) (max 16 M1)) (max M2 (max (2 * C0 / m0 + 1) (C0 / δ0 + 1))), by positivity, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_right (le_max_left 16 M1))
  intro c α L1 L s hZ hc hadm hs hs2 hsL
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcc1, hcM⟩, ⟨hc16, hcM1⟩⟩, ⟨hcM2, hcA, hcB⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1' : 1 ≤ c := by linarith only [hc16]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  have hmd := hsub hZ hcc1 hs hsL
  set u : ℝ := L - ctTheta1 (-1) / c with hu
  have hC0c : C0 / c ≤ m0 / 2 := by
    rw [div_le_iff₀ hc0]
    have : 2 * C0 / m0 < c := by linarith only [hcA]
    rw [div_lt_iff₀ hm0] at this
    linarith only [this]
  have hms : m0 ≤ uctM s := uctM_strictMonoOn.monotoneOn (mem_Ioi.mpr hτa) (mem_Ioi.mpr hs0) hs
  have hu2 : m0 / 2 ≤ u := by
    have := (abs_le.mp hmd).2
    linarith only [this, hC0c, hms]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu2
  -- the size parameter w
  set w : ℝ := (1 + s) ^ 2 / c with hw
  have hw1 : 1 / c ≤ w := by
    rw [hw]; apply div_le_div_of_nonneg_right _ hc0.le; nlinarith only [hs0]
  set r : ℝ := c ^ (1 / 4 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hc1' (by norm_num)
  have hr4 : r ^ 4 = c := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hrc : c ^ (-(1 / 2 : ℝ)) = (r ^ 2)⁻¹ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one, ← Real.rpow_mul hc0.le]
    norm_num
  have hw9 : w ≤ 9 * c ^ (-(1 / 2 : ℝ)) := by
    rw [hw, hrc, div_le_iff₀ hc0, ← hr4]
    have h1 : 1 + s ≤ 3 * r := by linarith only [hs2, hr1]
    have h2 : (1 + s) ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hrp : 0 < r ^ 2 := by positivity
    have : 9 * (r ^ 2)⁻¹ * r ^ 4 = 9 * r ^ 2 := by field_simp
    rw [this]; nlinarith only [h2]
  have hwS : Ssum * w ≤ 1 / 2 := by
    have h1 := hM1 c hcM1
    have h2 : Ssum * (9 * c ^ (-(1 / 2 : ℝ))) ≤ 1 / 2 := by
      calc Ssum * (9 * c ^ (-(1 / 2 : ℝ))) ≤ Ssum * (9 * (1 / (18 * Ssum))) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1]) hSpos.le
        _ = 1 / 2 := by field_simp; ring
    nlinarith only [mul_le_mul_of_nonneg_left hw9 hSpos.le, h2]
  have hw0 : 0 ≤ w := by positivity
  have hKw : ∀ K : ℝ, 0 ≤ K → K ≤ Ssum → K * w ≤ 1 / 2 := by
    intro K hK0 hKS
    nlinarith only [mul_le_mul_of_nonneg_right hKS hw0, hwS]
  have hδ : C0 / c ≤ δ0 := by
    rw [div_le_iff₀ hc0]
    have : C0 / δ0 < c := by linarith only [hcB]
    rw [div_lt_iff₀ hδ0] at this
    linarith only [this]
  obtain ⟨hτ1, hτ2, hd0⟩ := hst hs hu0 hmd hδ
  set τ : ℝ := tau0 u with hτdef
  have hmτ : uctM τ = u := ceEll_tau0 hu0
  have hτa2 : τa / 2 ≤ τ := by linarith only [hτ1, hs]
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτa2
  set dB : ℝ := K1 * C0 * w with hdB
  have hdB0 : 0 ≤ dB := by rw [hdB]; positivity
  have hd : |s - τ| ≤ dB := by
    refine hd0.trans ?_
    rw [hdB, hw]; field_simp; exact le_refl _
  -- `m'` ratio
  have hKd1 : Km * |s - τ| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hd hKm0
    have h2 := hKw (Km * (K1 * C0)) (by positivity) (by rw [hSsum]; nlinarith only [hEκ0, hK50, hKm0, hK1, hC0, mul_nonneg hKm0 (mul_nonneg hK1.le hC0), div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK50) hτa.le])
    have e : Km * dB = Km * (K1 * C0) * w := by rw [hdB]; ring
    linarith only [this, h2, e]
  have e4 : |uctMderiv τ / uctMderiv s - 1| ≤ 2 * (Km * dB) := by
    have := hKm (x := τ) (y := s) hτa2 (by linarith only [hs, hτa]) (by rw [abs_sub_comm]; exact hKd1)
    refine this.trans ?_
    rw [abs_sub_comm] at hd
    have := mul_le_mul_of_nonneg_left hd hKm0
    nlinarith only [this]
  have hm'0 : 0 < uctMderiv s := uctMderiv_pos hs0
  have hmτ0 : 0 < uctMderiv τ := uctMderiv_pos hτ0
  have hm'lb : τa / (1 + s) ^ 2 ≤ uctMderiv s := by
    have h1 := deriv_uctM_ge hs0
    rw [deriv_uctM_eq hs0, ← FctSym.uctMderiv_eq_mPrime hs0] at h1
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs, hτa, hs0, mul_nonneg hs0.le (sq_nonneg s)]
  have hK5w : K5 * w ≤ τa / 4 := by
    have := hKw (2 * K5 / τa) (by positivity) (by rw [hSsum]; nlinarith only [hEκ0, hK50, hKm0, hK1, hC0, mul_nonneg hKm0 (mul_nonneg hK1.le hC0)])
    have h2 : 2 * K5 / τa * w = 2 * (K5 * w) / τa := by ring
    rw [h2, div_le_iff₀ hτa] at this
    linarith only [this]
  have hK5c : K5 / c ≤ τa / (4 * (1 + s) ^ 2) := by
    have : K5 / c = K5 * w / (1 + s) ^ 2 := by rw [hw]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hK5w, sq_nonneg (1 + s)]
  have hRp : 3 / 4 * uctMderiv s ≤ deriv (farRK .ce K4 (-1) c α) s := by
    have h1 := (abs_le.mp (hK5 hZ hs)).1
    have h2 : τa / (4 * (1 + s) ^ 2) ≤ uctMderiv s / 4 := by
      have : τa / (4 * (1 + s) ^ 2) = τa / (1 + s) ^ 2 / 4 := by field_simp
      rw [this]; linarith only [hm'lb]
    linarith only [h1, hK5c, h2]
  have hRp0 : 0 < deriv (farRK .ce K4 (-1) c α) s := by linarith only [hRp, hm'0]
  refine ⟨hu0, hRp0, hτ1, hτ2, ?_⟩
  set R' := deriv (farRK .ce K4 (-1) c α) s with hR'
  have e5 : |uctMderiv s / R' - 1| ≤ (2 * K5 / τa) * w := by
    have : uctMderiv s / R' - 1 = (uctMderiv s - R') / R' := by field_simp
    rw [this, abs_div, abs_of_pos hRp0, div_le_iff₀ hRp0, abs_sub_comm]
    have h1 := hK5 hZ hs
    have h4 : 3 / 4 * (τa / (1 + s) ^ 2) ≤ R' := by linarith only [hRp, hm'lb]
    have hkey : 2 * K5 / τa * w * (3 / 4 * (τa / (1 + s) ^ 2)) = 3 / 2 * (K5 / c) := by
      rw [hw]; field_simp; ring
    have h5 : 2 * K5 / τa * w * (3 / 4 * (τa / (1 + s) ^ 2)) ≤ 2 * K5 / τa * w * R' :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 0 ≤ K5 / c := by positivity
    linarith only [h1, hkey, h5, h6]
  -- the vanishing of `v`
  have hτ1c : c ^ (-(1 / 4 : ℝ)) ≤ min τv (τa / 20) := hM2 c hcM2
  have hτ1pos : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hct : (c ^ (-(1 / 4 : ℝ))) ^ 4 * c = 1 := by
    have : (c ^ (-(1 / 4 : ℝ))) ^ 4 = c⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
    rw [this, inv_mul_cancel₀ hc0.ne']
  have hv0 := (hvbd hc0 hτ1pos (hτ1c.trans (min_le_left _ _)) hct hZ.hα).2.2
  have hvs : vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) s = 0 :=
    hv0 s (by have := hτ1c.trans (min_le_right _ _); linarith only [this, hs, hτa])
  have hvt : vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ = 0 :=
    hv0 τ (by have := hτ1c.trans (min_le_right _ _); linarith only [this, hτa2])
  -- the exponents
  set Re1 : ℝ := (binetDiff c (Complex.I * (s : ℂ))).re with hRe1
  have e1 : Re1 ≤ 8 * w := by
    refine (le_abs_self _).trans ((binet_re_small hc1' hs0.le).trans ?_)
    have : (1 + 8 * s) / c ≤ 8 * ((1 + s) ^ 2 / c) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hc0.le; nlinarith only [hs0, sq_nonneg s]
    exact this
  have hPhiN : ‖fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (s : ℂ) * Complex.I)‖ ≤ 1 + M * w := by
    refine (hPhi hcM hadm (s := s)).trans ?_
    rw [hw]
    have : M * c⁻¹ * s ^ 2 ≤ M * ((1 + s) ^ 2 / c) := by
      rw [show M * ((1 + s) ^ 2 / c) = M * c⁻¹ * (1 + s) ^ 2 by ring]
      refine mul_le_mul_of_nonneg_left (by nlinarith only [hs0]) (by positivity)
    linarith only [this]
  have hrn : ‖regSqrt (1 / c) s‖ ≤ s ^ (-(1 / 2 : ℝ)) := by
    have := norm_regSqrt_le_abs_rpow (lam := 1 / c) (by positivity) hs0.ne'
    rwa [abs_of_pos hs0] at this
  have hcs : (Real.cosh (π * s / 2) ^ 2)⁻¹ ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.exp (π * dB) := by
    have h1 := cosh_add_le_mul_exp_abs (π * s / 2) (π * τ / 2 - π * s / 2)
    rw [show π * s / 2 + (π * τ / 2 - π * s / 2) = π * τ / 2 by ring] at h1
    have e : |π * τ / 2 - π * s / 2| = π / 2 * |s - τ| := by
      rw [show π * τ / 2 - π * s / 2 = -(π / 2 * (s - τ)) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    rw [e] at h1
    have h2 : Real.exp (π / 2 * |s - τ|) ≤ Real.exp (π / 2 * dB) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (by positivity))
    have hcs0 : 0 < Real.cosh (π * s / 2) := Real.cosh_pos _
    have hct0 : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
    have h3 : Real.cosh (π * τ / 2) ≤ Real.cosh (π * s / 2) * Real.exp (π / 2 * dB) := h1.trans (by gcongr)
    have h4 : Real.cosh (π * τ / 2) ^ 2 ≤ Real.cosh (π * s / 2) ^ 2 * Real.exp (π * dB) := by
      calc Real.cosh (π * τ / 2) ^ 2 ≤ (Real.cosh (π * s / 2) * Real.exp (π / 2 * dB)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, _root_.sq (Real.exp _), ← Real.exp_add]; ring_nf
    calc (Real.cosh (π * s / 2) ^ 2)⁻¹ = (Real.cosh (π * τ / 2) ^ 2)⁻¹ * (Real.cosh (π * τ / 2) ^ 2 / Real.cosh (π * s / 2) ^ 2) := by
          field_simp
      _ ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.exp (π * dB) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith only [h4]
  have hpf0 : 0 ≤ hhatSqrtProfile s := by
    unfold hhatSqrtProfile
    split_ifs
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  have hsr0 : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs0 _
  have hsrsq : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num [Real.rpow_neg_one]
  have hg2 : (hhatSqrtProfile s * s ^ (-(1 / 2 : ℝ))) ^ 2 = π ^ 2 / (6 * uctMderiv s) := by
    rw [mul_pow, hsrsq, hhatSqrtProfile_sq hs0]; field_simp
  set Ms := uctMderiv s with hMsdef
  set Mt := uctMderiv τ with hMtdef
  set cs := (Real.cosh (π * s / 2) ^ 2)⁻¹ with hcsdef
  set cst := (Real.cosh (π * τ / 2) ^ 2)⁻¹ with hcstdef
  have hcst0 : 0 < cst := by positivity
  have hcs0 : 0 < cs := by positivity
  set pf := hhatSqrtProfile s with hpf
  set q : ℝ := Real.exp Re1 * (1 + M * w) * cs with hq
  have hq0 : 0 ≤ q := by positivity
  have hN : ‖hhatMacAmp K4 c L1 α s‖ ≤ q * (pf * s ^ (-(1 / 2 : ℝ))) := by
    rw [hhatMacAmp_norm, hvs, add_zero]
    calc Real.exp Re1 * ‖fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (s : ℂ) * Complex.I)‖ * cs * pf * ‖regSqrt (1 / c) s‖
        ≤ Real.exp Re1 * (1 + M * w) * cs * pf * s ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = _ := by rw [hq]; ring
  -- exponents
  set S1 : ℝ := 8 * w + M * w + π * dB + 2 * (Km * dB) with hS1
  set S2 : ℝ := (2 * K5 / τa) * w with hS2
  have hS10 : 0 ≤ S1 := by rw [hS1]; positivity
  have hS20 : 0 ≤ S2 := by rw [hS2]; positivity
  have hb : q * Mt ≤ 1 * cst * Ms * Real.exp S1 := by
    have a1 : Real.exp Re1 ≤ Real.exp (8 * w) := Real.exp_le_exp.mpr e1
    have a2 : 1 + M * w ≤ Real.exp (M * w) := by linarith only [Real.add_one_le_exp (M * w)]
    have a3 : Mt ≤ Ms * Real.exp (2 * (Km * dB)) := by
      have h1 := (abs_le.mp e4).2
      have : Mt / Ms ≤ 1 + 2 * (Km * dB) := by linarith only [h1]
      rw [div_le_iff₀ hm'0] at this
      calc Mt ≤ (1 + 2 * (Km * dB)) * Ms := this
        _ ≤ Real.exp (2 * (Km * dB)) * Ms := by gcongr; linarith only [Real.add_one_le_exp (2 * (Km * dB))]
        _ = _ := by ring
    calc q * Mt = (Real.exp Re1 * (1 + M * w) * cs) * Mt := rfl
      _ ≤ (Real.exp (8 * w) * Real.exp (M * w) * (cst * Real.exp (π * dB))) * (Ms * Real.exp (2 * (Km * dB))) := by
          gcongr
      _ = 1 * cst * Ms * Real.exp S1 := by
          rw [hS1, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hMsR : Ms ≤ R' * Real.exp S2 := by
    have h1 := (abs_le.mp e5).2
    have : Ms / R' ≤ 1 + S2 := by rw [hS2]; linarith only [h1]
    rw [div_le_iff₀ hRp0] at this
    calc Ms ≤ (1 + S2) * R' := this
      _ ≤ Real.exp S2 * R' := by gcongr; linarith only [Real.add_one_le_exp S2]
      _ = _ := by ring
  have hEw : 2 * S1 + S2 ≤ Eκ * w := by
    rw [hS1, hS2, hdB, hEκ]; nlinarith only [hw0, hK1, hC0, mul_nonneg hK1.le hC0, mul_nonneg (mul_nonneg hK1.le hC0) hw0]
  have hE : 2 * S1 + S2 ≤ 1 := by
    have := hKw Eκ hEκ0 (by rw [hSsum]; nlinarith only [hEκ0, hK50, hKm0, hK1, hC0, mul_nonneg hKm0 (mul_nonneg hK1.le hC0), div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK50) hτa.le])
    linarith only [this, hEw]
  have htail := hhat_ratio_tail (c := c) (s := s) (μ := c * s ^ 2 * R') (R' := R') (Ms := Ms) (Mt := Mt) (cs := cs) (cst := cst)
    (Evt := 1) (q := q) (pf := pf) (nrm := ‖hhatMacAmp K4 c L1 α s‖) (S1 := S1) (S2 := S2) (CA := |uctCAi|) hc0 hs0 hm'0 hRp0 hmτ0
    (abs_nonneg _) hpf0 hg2 rfl hq0 hN one_pos hcst0 hb hMsR hS10 hS20 hE
  -- the datum
  have hu' : uctIoscH u = |uctCAi| * Real.sqrt (π / 3) * (π ^ 2 / 4) * cst / Mt := by
    unfold uctIoscH uctAlphaOsc
    rw [← hτdef, uctHCE_one_add_re]
    rw [hcstdef, ← hMtdef]
    field_simp
  have hsc : s * Real.sqrt (2 * π / (c * s ^ 2 * R')) = Real.sqrt (2 * π / (c * R')) := by
    rw [show s * Real.sqrt (2 * π / (c * s ^ 2 * R')) = Real.sqrt (s ^ 2 * (2 * π / (c * s ^ 2 * R'))) by
      rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]]
    congr 1; field_simp
  have hcoef : (1 + 2 * (2 * S1 + S2)) ≤ 1 + 2 * Eκ * w := by linarith only [hEw]
  have hrhs : |uctCAi| * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ * ((1 + 2 * (2 * S1 + S2)) * 1 * cst / Mt) =
      (1 + 2 * (2 * S1 + S2)) * (c⁻¹ * (Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ) * uctIoscH u)) := by
    rw [hvt, Real.exp_zero, hu']; field_simp
  have hlhs : π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / (c * s ^ 2 * R'))) =
      π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * π / (c * R')) * ‖hhatMacAmp K4 c L1 α s‖) := by
    rw [← hsc]; ring
  rw [hlhs, hrhs] at htail
  refine htail.trans ?_
  have hD0 : 0 ≤ c⁻¹ * (Real.exp (vTotal .ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ) * uctIoscH u) := by
    have : 0 ≤ uctIoscH u := by
      rw [hu']; positivity
    positivity
  have hwe : 2 * Eκ * w = 2 * Eκ * ((1 + s) ^ 2 / c) := by rw [hw]
  exact mul_le_mul_of_nonneg_right (by rw [← hwe]; exact hcoef) hD0

/-- info: 'FormalResearch.SignUncertainty.hhatRatioB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatRatioB

end FormalResearch.SignUncertainty
