/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacGeo
public import FormalResearch.SignUncertainty.FctWarpMacSplit
public import FormalResearch.SignUncertainty.FctWarpMacEndK
public import FormalResearch.SignUncertainty.FctWarpMacSurgeryGen
public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctWarpFarReduce

/-!
# Macroscopic band `fct:warp-asymp` (3): the amplitude-free geometry of the left piece

`macLeft_geom`: for the cutoff `ρL = cutL s ρ` (supported on `τ ≤ s(1 - w)`) at a saddle `s` (`L = R̃(s)`, `u = L - θ₁^ε/c`), the phase surgery
`macP_surgery` on the transition `Λ = lamCut` followed by even extension produces `Φh` with `Φh = Φ_L` on `0 < t ≤ s(1 - 3w/4)`, `|Φh'| ≥ λu/4`
(`λ = 8w²`) and the symbol bounds of order `81` away from `|τ| ≤ c^{-4/5} u^{-7/10}`; together with the size facts `2c^{-1/2} ≤ u ≤ 1`,
`|L₁| ≤ 3c^{-1/2}`, `|α| ≤ 2c^{-1/2}` and `2 c^{-4/5} u^{-7/10} ≤ s/2`.  None of this depends on the amplitude, so it serves the `-h` left piece
(`macLeft`) and the `ĥ` left piece alike.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
/-- **Amplitude-free geometry of the left piece** (see the module docstring). -/
theorem macLeft_geom (kind : StripKernelChoice) (K4 : ℝ) (hK4 : 1 ≤ K4) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 48) (Kρ : ℕ → ℝ)
    (hKρ : ∀ j, 0 ≤ Kρ j) (KL : ℝ) :
    ∃ Kφ : ℕ → ℝ, (∀ k, 0 ≤ Kφ k) ∧ ∃ sB c₀ : ℝ, 0 < sB ∧ sB ≤ 1 / 10 ∧ 1048576 ≤ c₀ ∧
      ∀ {ε c L1 α s L u : ℝ} {ρ : ℝ → ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sB → L = farRt kind K4 ε c α s → 3 / 4 * physDelta c ≤ L →
        u = L - ctTheta1 ε / c →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) →
        (∀ τ, s / 8 < |τ - s| → ρ τ = 0) → (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose ∧ K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 ∧
        |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) ∧ |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ∧
        c ^ (-(1 / 2 : ℝ)) / 2 ≤ u ∧ u ≤ 1 ∧ 2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ≤ s / 2 ∧
        ∃ Φh : ℝ → ℝ,
          ContDiffOn ℝ ((81 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ|} ∧
          (∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| → (1 / 4) * ((8 * w ^ 2) * u) ≤ |deriv Φh τ|) ∧
          (∀ k, 1 ≤ k → k ≤ 81 → ∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| →
            |iteratedDeriv (k + 1) Φh τ| ≤ Kφ k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) ∧
          (∀ t : ℝ, 0 < t → t ≤ s * (1 - 3 * w / 4) →
            Φh t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t) := by
  obtain ⟨KR, D, cD, hKR0, hD0, hcD16, hRrel⟩ := farR_rel_bounds kind 81
  obtain ⟨KRb, cR, hKRb0, hcR16, hRb⟩ := farR_boundsK kind 81
  have hwg0 : 0 < 8 * w ^ 2 := by positivity
  have hwg1 : 8 * w ^ 2 ≤ 1 / 48 := by nlinarith only [hw0, hw1]
  obtain ⟨sB, cG, hsB0, hsB1, hcG16, hgeo⟩ := saddle_geo kind K4 hK4 (8 * w ^ 2) hwg0 hwg1
  have hKR'0 : ∀ k, 0 ≤ KR k / (8 * w ^ 2) := fun k => div_nonneg (hKR0 k) hwg0.le
  have hB0 : ∀ j, 0 ≤ (1 / (4 * w)) ^ j * Kρ j + 1 := fun j => by
    have := hKρ j; positivity
  obtain ⟨Ks, hKs0, hsurg⟩ := macP_surgery kind 81 hKR'0 hB0
  obtain ⟨Kq, hKq⟩ := uctM_sub_quad_symW
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 6 : ℝ)) (η := 3 / (|KL| + 1)) (by norm_num) (by positivity)
  obtain ⟨M4, -, hM4⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / 100 / (|Kq 0| + 1)) (by norm_num) (by positivity)
  obtain ⟨M5, -, hM5⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / 20 / (|Kθ| + 1)) (by norm_num) (by positivity)
  obtain ⟨M6, -, hM6⟩ := FctSym.exists_rpow_neg_le (p := (1 / 5 : ℝ)) (η := 1 / 16) (by norm_num) (by norm_num)
  refine ⟨Ks, hKs0, sB, max 1048576 (max (max cD cR) (max cG (max (max M1 M2) (max (max M3 M4) (max M5 M6))))),
    hsB0, hsB1, le_max_left _ _, ?_⟩
  intro ε c L1 α s L u ρ hε hc hL1 hα hτs hsB' hL hL3 hu hρcd hρ01 hρ1 hρ0 hρb
  simp only [max_le_iff] at hc
  obtain ⟨hc1, ⟨hcDc, hcRc⟩, hcGc, ⟨hM1c, hM2c⟩, ⟨hM3c, hM4c⟩, hM5c, hM6c⟩ := hc
  have hc0' : 0 < c := by linarith only [hc1]
  have hc1' : 1 ≤ c := by linarith only [hc1]
  have hc16 : 16 ≤ c := by linarith only [hc1]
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
  have hτ₁1 : τ₁ ≤ 1 / 10 := by
    by_contra hcon
    push_neg at hcon
    have h4 : τ₁ ^ 4 = c⁻¹ := by
      rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le, ← Real.rpow_neg_one]; norm_num
    have h5 : (1 / 10 : ℝ) ^ 4 < τ₁ ^ 4 := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
    have h6 : c⁻¹ ≤ 1 / 1048576 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hc1
    linarith only [h4, h5, h6]
  obtain ⟨⟨hL08, hL084⟩, hleft, hright⟩ := hgeo hε hcGc hα hτs hsB'
  rw [← hL] at hL08 hL084 hleft hright
  -- size of `u`
  have hpi1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hK0τ : |Kq 0| * τ₁ ^ 2 ≤ 1 / 100 := by
    have h := hM4 c hM4c
    rw [← hτ₁2] at h
    calc |Kq 0| * τ₁ ^ 2 ≤ |Kq 0| * (1 / 100 / (|Kq 0| + 1)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ 1 / 100 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith only [abs_nonneg (Kq 0)]
  have hδ : (81 / 100 : ℝ) * τ₁ ^ 2 ≤ physDelta c := by
    have hq := hKq.bound 0 τ₁ ⟨hτ₁0, by linarith only [hτ₁1]⟩
    simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at hq
    have h1 := (abs_le.mp (hq.trans (le_abs_self _ |> fun h => mul_le_mul_of_nonneg_right h (by positivity)))).1
    have h4 : |Kq 0| * τ₁ ^ 4 ≤ 1 / 100 * τ₁ ^ 2 := by
      have : τ₁ ^ 4 = τ₁ ^ 2 * τ₁ ^ 2 := by ring
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK0τ (sq_nonneg τ₁)
    have ha : 0.8216 ≤ π ^ 2 / 12 := by nlinarith only [hpi1]
    have hδdef : physDelta c = uctM τ₁ := rfl
    rw [hδdef]
    nlinarith only [h1, h4, ha, sq_nonneg τ₁]
  have hθc : c⁻¹ = (τ₁ ^ 2) ^ 2 := by
    rw [hτ₁2, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le, ← Real.rpow_neg_one]; norm_num
  have hθ : |ctTheta1 ε / c| ≤ 1 / 20 * τ₁ ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hc0'), hθc]
    have h := hM5 c hM5c
    rw [← hτ₁2] at h
    have hKθ' : |ctTheta1 ε| ≤ |Kθ| := (hKθ ε).trans (le_abs_self _)
    have h2 : |Kθ| * τ₁ ^ 2 ≤ 1 / 20 := by
      calc |Kθ| * τ₁ ^ 2 ≤ |Kθ| * (1 / 20 / (|Kθ| + 1)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ ≤ 1 / 20 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith only [abs_nonneg Kθ]
    have h3 : |ctTheta1 ε| * (τ₁ ^ 2) ^ 2 ≤ 1 / 20 * τ₁ ^ 2 := by
      have : |ctTheta1 ε| * τ₁ ^ 2 ≤ 1 / 20 := (mul_le_mul_of_nonneg_right hKθ' (sq_nonneg _)).trans h2
      nlinarith only [this, sq_nonneg τ₁]
    exact h3
  have hθ' := abs_le.mp hθ
  have hLpos : 0 < L := by nlinarith only [hL3, hδ, sq_nonneg τ₁, hτ₁0]
  have hu2 : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u := by
    rw [← hτ₁2, hu]; nlinarith only [hL3, hδ, hθ'.2, sq_nonneg τ₁]
  have hu1 : u ≤ 1 := by
    rw [hu]
    have : τ₁ ^ 2 ≤ 1 / 100 := by nlinarith only [hτ₁1, hτ₁0]
    have hs2 : s ^ 2 ≤ 1 / 100 := by nlinarith only [hs1, hs0]
    nlinarith only [hL084, hθ'.1, this, hs2]
  have hu0 : 0 < u := by nlinarith only [hu2, sq_nonneg τ₁, hτ₁2, hτ₁0]
  have huL : u ≤ 2 * L := by
    rw [hu]; nlinarith only [hL3, hδ, hθ'.1, sq_nonneg τ₁]
  -- the phase surgery
  obtain ⟨hΛcd, hΛ0, hΛ1, hΛ01, hΛb⟩ := lamCut_props hs0 hw0 hKρ hρ01 hρcd hρ1 hρ0 hρb
  set Λ : ℝ → ℝ := fun t => 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t with hΛ
  obtain ⟨hR_cd, -, -⟩ := hRb hK4 hε hcRc hτD hK4τ hα2
  obtain ⟨-, hRsym⟩ := hRrel hK4 hε hcDc hτD hK4τ hα2
  have hs34 : 0 < s * (1 - 3 * w / 4) := by
    have : 0 < 1 - 3 * w / 4 := by linarith only [hw1]
    positivity
  have hwg2 : (8 * w ^ 2) / 2 = 4 * w ^ 2 := by ring
  obtain ⟨hPcd, hPeq, hPlb, hPrel⟩ := hsurg (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L)
    (T := s * (1 - 3 * w / 4)) (T' := s * (1 - 4 * w ^ 2)) (Lm := 2 * (8 * w ^ 2) * L) (Λ := Λ)
    hK4 hc0' hτD hs34 (by positivity) (by nlinarith only [hLpos, hwg0, hwg1]) hΛcd hΛ0 hΛ1 hΛ01
    (fun j _ t ht => hΛb j t ht) hR_cd
    (fun i hi t ht htT => by
      have hm := (hleft t ht (by rw [← hwg2] at htT; exact htT)).2
      refine (hRsym i hi t ht).trans ?_
      have hw' : 0 ≤ edgeW t ^ (-(i : ℤ)) := zpow_nonneg (edgeW_pos ht.ne').le _
      have h1 := mul_le_mul_of_nonneg_left hm (hKR0 i)
      have e : KR i / (8 * w ^ 2) * (2 * (8 * w ^ 2) * L) = KR i * (2 * L) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 hw')
    (fun t ht htT => by
      have := (hleft t ht (by rw [← hwg2] at htT; exact htT)).1
      nlinarith only [this])
  -- even extension and the endpoint comparison
  set P : ℝ → ℝ := macP kind Λ K4 ε c L1 α L with hP
  set Φh : ℝ → ℝ := fun τ => if 0 ≤ τ then P τ else P (-τ) with hΦh
  set r : ℝ := c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  have hr9 : r ≤ 2 * c ^ (-(9 / 20 : ℝ)) := by
    have h1 := upow_le hc1' hu2 (b := -(7 / 10 : ℝ)) (by norm_num)
    have h2p : (2 : ℝ) ^ (-(-(7 / 10 : ℝ))) ≤ 2 := by
      calc (2 : ℝ) ^ (-(-(7 / 10 : ℝ))) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc r ≤ c ^ (-(4 / 5 : ℝ)) * (2 * c ^ (-(-(7 / 10 : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hc0'.le _))) (Real.rpow_nonneg hc0'.le _)
      _ = 2 * c ^ (-(4 / 5 : ℝ) + -(-(7 / 10 : ℝ)) / 2) := by rw [Real.rpow_add hc0']; ring
      _ = 2 * c ^ (-(9 / 20 : ℝ)) := by congr 2; norm_num
  have h2r : 2 * r ≤ s / 2 := by
    have e : c ^ (-(9 / 20 : ℝ)) = c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 5 : ℝ)) := by
      rw [← Real.rpow_add hc0']; norm_num
    have h6 := hM6 c hM6c
    have : c ^ (-(9 / 20 : ℝ)) ≤ τ₁ * (1 / 16) := by
      rw [e]; exact mul_le_mul_of_nonneg_left h6 hτ₁0.le
    linarith only [hr9, this, hτs, hs0]
  have hP_deriv_abs : ∀ τ : ℝ, τ ≠ 0 → |deriv Φh τ| = |deriv P (|τ|)| := by
    intro τ hτ
    have := farEven_deriv_abs (P := P) 1 hτ
    rw [iteratedDeriv_one, iteratedDeriv_one] at this
    exact this
  have hw_abs : ∀ τ : ℝ, edgeW |τ| = edgeW τ := fun τ => by
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, edgeW_neg]
  refine ⟨hτD, hK4τ, hL1', hα2, hu2, hu1, h2r, Φh, ?_, ?_, ?_, ?_⟩
  · exact (farEven_contDiffOnK kind (hPcd.of_le (WithTop.coe_le_coe.mpr le_top))).mono
      (fun τ hτ => abs_pos.mp (hr0.trans hτ))
  · intro τ hτ
    have hτ0 : τ ≠ 0 := abs_pos.mp (hr0.trans hτ)
    rw [hP_deriv_abs τ hτ0]
    have := hPlb |τ| (abs_pos.mpr hτ0)
    have h2 : (1 / 4) * ((8 * w ^ 2) * u) ≤ 2 * (8 * w ^ 2) * L / 4 := by nlinarith only [huL, hwg0]
    exact h2.trans (this.trans (le_abs_self _))
  · intro k hk1 hkn τ hτ
    have hτ0 : τ ≠ 0 := abs_pos.mp (hr0.trans hτ)
    rw [farEven_deriv_abs (P := P) (k + 1) hτ0, hP_deriv_abs τ hτ0, ← hw_abs τ]
    exact hPrel k hk1 hkn |τ| (abs_pos.mpr hτ0)
  · intro t ht htT
    simp only [hΦh, ht.le, ite_true]
    exact hPeq t ht htT

/-- info: 'FormalResearch.SignUncertainty.macLeft_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macLeft_geom

end FormalResearch.SignUncertainty
