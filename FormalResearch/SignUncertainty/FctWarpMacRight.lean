/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacGeo
public import FormalResearch.SignUncertainty.FctWarpMacSplit
public import FormalResearch.SignUncertainty.FctWarpMacSurgeryGen
public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctWarpMacAmpFam
public import FormalResearch.SignUncertainty.FctWarpFarShoulder
public import FormalResearch.SignUncertainty.FctWarpFarReduce

/-!
# Macroscopic band `fct:warp-asymp` (3): the right piece

`macRight`: for the cutoff `ρR = cutR s ρ` (supported on `τ ≥ s(1 + w)`), the right piece `∫₀^∞ ρR e^{i(cΦ_L - π/4)} a dτ` is `O(c^{-3/2})`:
on `τ ≥ s(1 + w)` the phase satisfies `|Φ_L'| = R - L ≥ w' L` (`saddle_geo`) with `edgeW`-symbol bounds, so the half-line shoulder
IBP `halfline_shoulder` applies (error `(c L)^{-81} r^{-80.5}`, negligible).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma macRight_arith {c s L r : ℝ} (hc : 1 ≤ c) (hτs : c ^ (-(1 / 4 : ℝ)) ≤ 2 * s) (hL : 0.8 * s ^ 2 ≤ L) (hr : s ≤ r) :
    ((c * L) ^ 81)⁻¹ * r ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) ≤ 10 ^ 81 * c ^ (-(3 / 2 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hS : c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hc0.le (by norm_num)]; norm_num
  have hS0 : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hs0 : 0 < s := by linarith only [hτ₁0, hτs]
  have hcL : 1 / 5 * c ^ (1 / 2 : ℝ) ≤ c * L := by
    have h1 : τ₁ ^ 2 ≤ 4 * s ^ 2 := by nlinarith only [pow_le_pow_left₀ hτ₁0.le hτs 2]
    rw [← hS, ← hτ₁2]
    nlinarith only [hL, h1, hc0, mul_le_mul_of_nonneg_left h1 hc0.le]
  have hr0 : 0 < r := lt_of_lt_of_le hs0 hr
  have h1 : ((c * L) ^ 81)⁻¹ ≤ 5 ^ 81 * ((c ^ (1 / 2 : ℝ)) ^ 81)⁻¹ := by
    have h2 : (1 / 5 * c ^ (1 / 2 : ℝ)) ^ 81 ≤ (c * L) ^ 81 := pow_le_pow_left₀ (by positivity) hcL 81
    have h3 := inv_anti₀ (by positivity) h2
    refine h3.trans (le_of_eq ?_)
    rw [mul_pow, mul_inv]
    congr 1
    rw [← inv_pow]; norm_num
  have h4 : r ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) ≤ (τ₁ / 2) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hτs, hr]) (by norm_num)
  have h5 : (τ₁ / 2) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) ≤ 2 ^ 81 * c ^ (161 / 8 : ℝ) := by
    rw [Real.div_rpow hτ₁0.le (by norm_num), div_eq_mul_inv, hτ₁, ← Real.rpow_mul hc0.le]
    have e1 : c ^ (-(1 / 4 : ℝ) * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ))) = c ^ (161 / 8 : ℝ) := by norm_num
    rw [e1]
    have e2 : ((2 : ℝ) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)))⁻¹ ≤ 2 ^ 81 := by
      rw [← Real.rpow_neg (by norm_num)]
      calc (2 : ℝ) ^ (-((1 / 2 : ℝ) - ((81 : ℕ) : ℝ))) ≤ 2 ^ ((81 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 ^ 81 := Real.rpow_natCast 2 81
    have hp : 0 ≤ c ^ (161 / 8 : ℝ) := Real.rpow_nonneg hc0.le _
    nlinarith only [e2, hp]
  have h6 : ((c ^ (1 / 2 : ℝ)) ^ 81)⁻¹ = c ^ (-(81 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le]; norm_num
  have h7 : c ^ (-(81 / 2 : ℝ)) * c ^ (161 / 8 : ℝ) ≤ c ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hc0]
    exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have h8 : (5 : ℝ) ^ 81 * 2 ^ 81 = 10 ^ 81 := by rw [← mul_pow]; norm_num
  have hn1 : 0 ≤ ((c * L) ^ 81)⁻¹ := by
    have : 0 < L := by nlinarith only [hL, sq_nonneg s, hs0]
    positivity
  calc ((c * L) ^ 81)⁻¹ * r ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ))
      ≤ (5 ^ 81 * ((c ^ (1 / 2 : ℝ)) ^ 81)⁻¹) * (2 ^ 81 * c ^ (161 / 8 : ℝ)) :=
        mul_le_mul h1 (h4.trans h5) (Real.rpow_nonneg hr0.le _) (by positivity)
    _ = (5 ^ 81 * 2 ^ 81) * (c ^ (-(81 / 2 : ℝ)) * c ^ (161 / 8 : ℝ)) := by rw [h6]; ring
    _ ≤ 10 ^ 81 * c ^ (-(3 / 2 : ℝ)) := by
        rw [h8]; exact mul_le_mul_of_nonneg_left h7 (by positivity)

set_option maxHeartbeats 3200000 in
theorem macRight (kind : StripKernelChoice) (amp : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ) (adm : ℝ → ℝ → ℝ → ℝ → Prop) (hamp : EdgeAmpFamily kind 81 adm amp) (K4 : ℝ) (hK4 : 1 ≤ K4) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 48) (Kρ : ℕ → ℝ)
    (hKρ : ∀ j, 0 ≤ Kρ j) (KL : ℝ) :
    ∃ C sB c₀ : ℝ, 0 ≤ C ∧ 0 < sB ∧ sB ≤ 1 / 10 ∧ 16 ≤ c₀ ∧
      ∀ {ε c L1 α s L : ℝ} {ρ : ℝ → ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → adm K4 c L1 α →
        |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sB → L = farRt kind K4 ε c α s →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) →
        (∀ τ, s / 8 < |τ - s| → ρ τ = 0) → (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
        ‖∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                amp K4 c L1 α τ)‖ ≤ C * c ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := hamp
  obtain ⟨KR, D, cD, hKR0, hD0, hcD16, hRrel⟩ := farR_rel_bounds kind 81
  obtain ⟨KRb, cR, hKRb0, hcR16, hRb⟩ := farR_boundsK kind 81
  have hwg0 : 0 < 8 * w ^ 2 := by positivity
  have hwg1 : 8 * w ^ 2 ≤ 1 / 48 := by nlinarith only [hw0, hw1]
  obtain ⟨sB, cG, hsB0, hsB1, hcG16, hgeo⟩ := saddle_geo kind K4 hK4 (8 * w ^ 2) hwg0 hwg1
  have hK3 : ∀ k, 0 ≤ 3 * KR k / (8 * w ^ 2) := fun k => by have := hKR0 k; positivity
  obtain ⟨Chs, hChs0, hhs⟩ := halfline_shoulder (n := 81) (by norm_num) (κ := 8 * w ^ 2) hwg0 hK3
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 6 : ℝ)) (η := 3 / (|KL| + 1)) (by norm_num) (by positivity)
  set A' : ℝ := ((2 : ℝ) ^ 81 * ∑ j ∈ range (81 + 1), ((9 / 8 : ℝ) ^ j * (Kρ j + 1))) * A with hA'
  have hA'0 : 0 ≤ A' := by
    have : 0 ≤ ∑ j ∈ range (81 + 1), ((9 / 8 : ℝ) ^ j * (Kρ j + 1)) :=
      Finset.sum_nonneg fun j _ => by have := hKρ j; positivity
    positivity
  refine ⟨Chs * A' * 10 ^ 81, sB, max (max (max cA cD) (max cR cG)) (max M1 (max M2 M3)), by positivity, hsB0, hsB1,
    le_trans hcA16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro ε c L1 α s L ρ hε hc hadm hL1 hα hτs hsB' hL hρcd hρ01 hρ1 hρ0 hρb
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcAc, hcDc⟩, hcRc, hcGc⟩, hM1c, hM2c, hM3c⟩ := hc
  have hc16 : 16 ≤ c := le_trans hcA16 hcAc
  have hc0' : 0 < c := by linarith only [hc16]
  have hc1' : 1 ≤ c := by linarith only [hc16]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0' _
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hτD : τ₁ ≤ (fct_comp_D_part1 kind).choose := hM1 c hM1c
  have hK4τ : K4 * τ₁ ^ 2 ≤ 1 := by
    have := hM2 c hM2c
    rw [← hτ₁2] at this
    calc K4 * τ₁ ^ 2 ≤ K4 * (1 / K4) := mul_le_mul_of_nonneg_left this hK40.le
      _ = 1 := by field_simp
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by nlinarith only [hα, sq_nonneg τ₁]
  have hL1' : |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) := by
    have h1 := hM3 c hM3c
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0']; norm_num
    have h2 : |KL| * c ^ (-(1 / 6 : ℝ)) ≤ 3 := by
      have : |KL| * c ^ (-(1 / 6 : ℝ)) ≤ |KL| * (3 / (|KL| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      refine this.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [abs_nonneg KL]
    have h3 := hL1.trans (mul_le_mul_of_nonneg_right (le_abs_self KL) (Real.rpow_nonneg hc0'.le _))
    rw [e] at h3
    have hp : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0'.le _
    nlinarith only [h3, h2, hp, mul_nonneg hp (sub_nonneg.mpr h2)]
  have hs0 : 0 < s := by linarith only [hτ₁0, hτs]
  have hs1 : s ≤ 1 / 10 := hsB'.trans hsB1
  obtain ⟨⟨hL08, hL084⟩, -, hright⟩ := hgeo hε hcGc hα hτs hsB'
  rw [← hL] at hL08 hL084 hright
  have hLpos : 0 < L := by nlinarith only [hL08, sq_nonneg s, hs0]
  obtain ⟨hR_cd, -, -⟩ := hRb hK4 hε hcRc hτD hK4τ hα2
  obtain ⟨-, hRsym⟩ := hRrel hK4 hε hcDc hτD hK4τ hα2
  obtain ⟨hQcd, hQder⟩ := macP_deriv kind (L1 := L1) (L := L) (T := 1) (Λ := fun _ => (0 : ℝ)) hK4 hc0' hτD one_pos
    contDiff_const (fun _ _ => rfl) hR_cd
  set Q : ℝ → ℝ := macP kind (fun _ => (0 : ℝ)) K4 ε c L1 α L with hQ
  have hQeq : ∀ t, Q t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t := by
    intro t; simp [hQ, macP]
  have hQd : ∀ t : ℝ, 0 < t → deriv Q t = L - farRK kind K4 ε c α t := by
    intro t ht; rw [hQder t ht]; ring
  set Φe : ℝ → ℝ := fun τ => if 0 ≤ τ then Q τ else Q (-τ) with hΦe
  have hr0 : 0 < s * (1 + w) := by positivity
  have hr1 : s * (1 + w) ≤ 1 := by nlinarith only [hs1, hs0, hw1, hw0, mul_le_mul hs1 hw1 hw0.le (by norm_num)]
  have hrg : s * (1 + 8 * w ^ 2) ≤ s * (1 + w) := by
    nlinarith only [mul_nonneg (mul_nonneg hs0.le hw0.le) (by linarith only [hw1] : (0 : ℝ) ≤ 1 - 8 * w)]
  -- amplitude class
  obtain ⟨haCd, haBd⟩ := hAmp (K4 := K4) (c := c) (L1 := L1) (α := α) hadm hK4 hcAc hτD hK4τ hL1' hα2
  have hcutcd := cutR_contDiff hρcd hw0 hs0 hρ1
  obtain ⟨hacd, habd⟩ := shoulder_class_mul (n := 81) (f := cutR s ρ) (Bf := fun j => (9 / 8 : ℝ) ^ j * (Kρ j + 1))
    (a := amp K4 c L1 α) (A := A) hcutcd (fun k => by have := hKρ k; positivity)
    (fun k _ t ht => cutR_bounds hs0 hw0 hKρ hρ01 hρ1 hρ0 hρb k ht) haCd hA0 haBd
  have hP_deriv_abs : ∀ τ : ℝ, τ ≠ 0 → |deriv Φe τ| = |deriv Q (|τ|)| := by
    intro τ hτ
    have := farEven_deriv_abs (P := Q) 1 hτ
    rw [iteratedDeriv_one, iteratedDeriv_one] at this
    exact this
  have hw_abs : ∀ τ : ℝ, edgeW |τ| = edgeW τ := fun τ => by
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, edgeW_neg]
  -- the phase lower bound on `|τ| > s (1 + w)`
  have hlb : ∀ t : ℝ, s * (1 + w) < t → 8 * w ^ 2 * L ≤ farRK kind K4 ε c α t - L ∧
      uctM t + τ₁ ^ 3 ≤ 3 / (8 * w ^ 2) * (farRK kind K4 ε c α t - L) := fun t ht =>
    hright t (hrg.trans ht.le)
  have hhs' := hhs (c := c) (u := L) (r := s * (1 + w)) (A := A')
    (a := fun τ => ((cutR s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ) (Φ := Φe)
    hc0' hLpos hr0 hr1 hA'0 hacd
    (fun τ hτ hτr => by
      have : cutR s ρ τ = 0 := by
        unfold cutR
        by_cases hlt : τ < s
        · simp [hlt]
        · have : ρ τ = 1 := hρ1 τ (by rw [abs_of_nonneg (by linarith only [not_lt.mp hlt])]; nlinarith only [hτr])
          simp [hlt, this]
      simp [this])
    (fun k hk τ hτ => habd k hk τ (hr0.trans hτ))
    ((farEven_contDiffOnK kind (hQcd.of_le (WithTop.coe_le_coe.mpr le_top))).mono
      (fun τ hτ => abs_pos.mp (hr0.trans hτ)))
    (fun τ hτ => by
      have hτ0 : τ ≠ 0 := abs_pos.mp (hr0.trans hτ)
      rw [hP_deriv_abs τ hτ0, hQd |τ| (abs_pos.mpr hτ0)]
      have := (hlb |τ| hτ).1
      rw [abs_sub_comm]
      exact this.trans (le_abs_self _))
    (fun k hk1 hkn τ hτ => by
      have hτ0 : τ ≠ 0 := abs_pos.mp (hr0.trans hτ)
      have hτ' : 0 < |τ| := abs_pos.mpr hτ0
      rw [farEven_deriv_abs (P := Q) (k + 1) hτ0, hP_deriv_abs τ hτ0, hQd |τ| hτ', ← hw_abs τ]
      have hPk : iteratedDeriv (k + 1) Q |τ| = -iteratedDeriv k (farRK kind K4 ε c α) |τ| := by
        have hderiv_ev : deriv Q =ᶠ[𝓝 |τ|] fun x => L - farRK kind K4 ε c α x := by
          filter_upwards [isOpen_Ioi.mem_nhds hτ'] with x hx
          exact hQd x hx
        have hRcd : ContDiffAt ℝ k (farRK kind K4 ε c α) |τ| :=
          (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ')).of_le (WithTop.coe_le_coe.mpr le_top)
        rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
        have hcd0 : ContDiffAt ℝ k (fun _ : ℝ => L) |τ| := contDiffAt_const
        change iteratedDeriv k ((fun _ : ℝ => L) - farRK kind K4 ε c α) |τ| = _
        rw [iteratedDeriv_sub hcd0 hRcd, iteratedDeriv_const]
        simp [show k ≠ 0 by omega]
      rw [hPk, abs_neg]
      refine (hRsym k hkn |τ| hτ').trans ?_
      have hw' : 0 ≤ edgeW |τ| ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ'.ne').le _
      have hh := hlb |τ| hτ
      have hpos : 0 ≤ farRK kind K4 ε c α |τ| - L := by nlinarith only [hh.1, hwg0, hLpos]
      have h1 := mul_le_mul_of_nonneg_left hh.2 (hKR0 k)
      have e : 3 * KR k / (8 * w ^ 2) * edgeW |τ| ^ (-(k : ℤ)) * abs (L - farRK kind K4 ε c α |τ|) =
          KR k * (3 / (8 * w ^ 2) * (farRK kind K4 ε c α |τ| - L)) * edgeW |τ| ^ (-(k : ℤ)) := by
        rw [abs_sub_comm, abs_of_nonneg hpos]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 hw')
  obtain ⟨-, hnorm⟩ := hhs'
  set E : ℂ := Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) with hE
  have hunit : ‖E‖ = 1 := by rw [hE, Complex.norm_exp]; simp
  have hJ : (∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                amp K4 c L1 α τ)) =
      E * ∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) * amp K4 c L1 α τ *
        Complex.exp (Complex.I * ((c * Φe τ : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
    have hΦτ : Φe τ = concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ := by
      simp only [hΦe, hτ0, ite_true]; exact hQeq τ
    rw [hΦτ, show Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      E * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) by
      rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  rw [hJ, norm_mul, hunit, one_mul]
  refine hnorm.trans ?_
  have hA := macRight_arith (L := L) hc1' hτs hL08 (le_refl s |>.trans (by nlinarith only [hs0, hw0] : s ≤ s * (1 + w)))
  calc Chs * A' * ((c * L) ^ 81)⁻¹ * (s * (1 + w)) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ))
      = Chs * A' * (((c * L) ^ 81)⁻¹ * (s * (1 + w)) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ))) := by ring
    _ ≤ Chs * A' * (10 ^ 81 * c ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = Chs * A' * 10 ^ 81 * c ^ (-(3 / 2 : ℝ)) := by ring

/-- info: 'FormalResearch.SignUncertainty.macRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macRight

end FormalResearch.SignUncertainty
