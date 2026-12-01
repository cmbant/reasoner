/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndAbs

/-!
# Macroscopic band `fct:warp-asymp` (3): the endpoint comparison with a weak phase lower bound

`macEnd_cut_estimate_lam` is `macEnd_cut_estimate` with the non-stationarity bound `|Φh'| ≥ λ u/4` (`0 < λ ≤ 1`) in place of `|Φh'| ≥ u/4`
(`cusp_halfline_estimate_gen` already separates the two: `u' = λ u`).  The error is multiplied by `λ^{-81}`.  This is the form needed for the left
piece of the saddle partition, where the phase surgery can only reach the saddle window, so that `λ ≈ w₁` (the window width).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
/-- **Endpoint comparison for the macroscopic band, `u ≤ 1`, with the weak non-stationarity bound `|Φh'| ≥ λ u / 4`.** -/
theorem macEnd_cut_estimate_lam (kind : StripKernelChoice) {Kφ : ℕ → ℝ} (hKφ : ∀ k, 0 ≤ Kφ k) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1048576 ≤ c₀ ∧
      ∀ {K4 ε c L1 α L u lam A T Et : ℝ} {a : ℝ → ℂ} {Φh : ℝ → ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        u = L - ctTheta1 ε / c → c ^ (-(1 / 2 : ℝ)) / 2 ≤ u → u ≤ 1 → 0 < lam → lam ≤ 1 → 0 ≤ A → 0 ≤ T → 0 ≤ Et →
        ContDiffOn ℝ ((81 : ℕ) : ℕ) a (Ioi 0) →
        (∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
          ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        (∀ τ : ℝ, 0 < τ → τ ≤ 2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) → a τ = concreteEdgeAmpK kind K4 c L1 α τ) →
        ContDiffOn ℝ ((81 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ|} →
        (∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| → (1 / 4) * (lam * u) ≤ |deriv Φh τ|) →
        (∀ k, 1 ≤ k → k ≤ 81 → ∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| →
          |iteratedDeriv (k + 1) Φh τ| ≤ Kφ k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) →
        (∀ t : ℝ, 0 < t → t ≤ T → Φh t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t) →
        ∫ τ in Ioi T, ‖a τ‖ ≤ Et →
        ‖(∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))) -
            ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * u)) : ℂ)) *
              (1 - ((5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ) : ℝ) : ℂ))‖ ≤
          C * (1 + K4) * (1 + A) * ((lam ^ 81)⁻¹ * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹))) + 2 * Et := by
  obtain ⟨AGm, hAGm0, hGm⟩ := macEndAmp_symbol 81
  obtain ⟨Cp, c0p, hCp0, hc0p, hpt⟩ := macEnd_pointwise kind
  obtain ⟨Km, hKm0, hmod⟩ := macEndAmp_integral_close
  obtain ⟨Cs, hCs0, habs⟩ := macEnd_cut_abstract kind hKφ
  refine ⟨1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2, max 1099511627776 c0p, by positivity, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro K4 ε c L1 α L u lam A T Et a Φh hK4 hε hc hτD hK4τ hL1 hα hu hu2 hu1 hlam0 hlam1 hA hT hEt ha_cd ha_bd ha_eq hΦh_cd hΦh_lb hΦh_bd
    hΦeq htail
  have hc1 : 1099511627776 ≤ c := (le_max_left _ _).trans hc
  have hcp : c0p ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc1]
  have hc1' : 1 ≤ c := by linarith only [hc1]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu2
  set r : ℝ := c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  have hr9 : r ≤ 2 * c ^ (-(9 / 20 : ℝ)) := by
    have h1 := upow_le hc1' hu2 (b := -(7 / 10 : ℝ)) (by norm_num)
    have h2p : (2 : ℝ) ^ (-(-(7 / 10 : ℝ))) ≤ 2 := by
      calc (2 : ℝ) ^ (-(-(7 / 10 : ℝ))) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc r ≤ c ^ (-(4 / 5 : ℝ)) * (2 * c ^ (-(-(7 / 10 : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hc0.le _))) (Real.rpow_nonneg hc0.le _)
      _ = 2 * c ^ (-(4 / 5 : ℝ) + -(-(7 / 10 : ℝ)) / 2) := by rw [Real.rpow_add hc0]; ring
      _ = 2 * c ^ (-(9 / 20 : ℝ)) := by congr 2; norm_num
  have hc20 : 4 ≤ c ^ (1 / 20 : ℝ) := by
    have h1 : ((4 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) ≤ c ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num; linarith only [hc1]) (by norm_num)
    have h2 : ((4 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have h2r : 2 * r ≤ c ^ (-(2 / 5 : ℝ)) := by
    have e : c ^ (-(2 / 5 : ℝ)) = c ^ (1 / 20 : ℝ) * c ^ (-(9 / 20 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [e]
    have : 0 ≤ c ^ (-(9 / 20 : ℝ)) := Real.rpow_nonneg hc0.le _
    nlinarith only [hr9, hc20, this]
  have hr1 : r ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hc1' (show -(2 / 5 : ℝ) ≤ 0 by norm_num)
    linarith only [h2r, this, hr0]
  have hpt' : ∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
      ‖a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          macEndAmp c τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (Cp * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + c ^ (-(1 / 4 : ℝ)) * τ ^ 2)) := by
    intro τ hτ0 hτR
    have hτc : τ ≤ c ^ (-(2 / 5 : ℝ)) := hτR.trans h2r
    have h := hpt hK4 hε hcp hτD hK4τ hL1 hα τ hτ0 hτc (L := L)
    rw [← hu] at h
    rw [ha_eq τ hτ0 hτR]
    exact h
  have hmain := habs (G := macEndAmp c) (ε := ε) hK4 hc1 hτD hu2 hu1 hlam0 hlam1 hA hT hEt hCp0 hAGm0 ha_cd ha_bd (hGm c).1
    (fun k hk τ hτ => (hGm c).2 k hk τ hτ) hpt' hΦh_cd hΦh_lb hΦh_bd hΦeq htail
  have hy : 0 < c * u := by positivity
  have hmod' := hmod (c := c) hy
  have hI : (∫ τ in Ioi (0 : ℝ), macEndAmp c τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))) =
      ∫ τ in Ioi (0 : ℝ), macEndAmp c τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) := by
    congr 1; ext τ; rw [mul_assoc]
  rw [hI] at hmain
  set P := ∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))
    with hP
  set N := ∫ τ in Ioi (0 : ℝ), macEndAmp c τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) with hN
  set Mn := ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * u)) : ℂ)) *
    (1 - ((5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ) : ℝ) : ℂ)) with hMn
  have htri : ‖P - Mn‖ ≤ ‖P - N‖ + ‖N - Mn‖ := norm_sub_le_norm_sub_add_norm_sub P N Mn
  -- sizes
  set y : ℝ := c * u with hydef
  set ym : ℝ := y ^ (-(1 / 2 : ℝ)) with hym
  set y2 : ℝ := y ^ (1 / 2 : ℝ) with hy2
  have hym0 : 0 < ym := Real.rpow_pos_of_pos hy _
  have hy20 : 0 < y2 := Real.rpow_pos_of_pos hy _
  have hymy : ym * y2 = 1 := by
    rw [hym, hy2, ← Real.rpow_add hy]; norm_num
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  have hy2i : 0 < (y ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  set Q : ℝ := (1 + K4) * (1 + A) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) with hQ
  have hK0 : 1 ≤ 1 + K4 := by linarith only [hK4]
  have hA1 : 1 ≤ 1 + A := by linarith only [hA]
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set ℓ : ℝ := (lam ^ 81)⁻¹ with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]; exact (one_le_inv₀ (pow_pos hlam0 81)).mpr (pow_le_one₀ hlam0.le hlam1)
  have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ1]
  -- (E3) the model transform
  have hE3 : ‖N - Mn‖ ≤ 128 * Km * Q := by
    refine hmod'.trans ?_
    obtain ⟨m4, m6⟩ := model_pow_le hc1' hu2
    rw [← hydef] at m4 m6
    have y52 : y ^ (-(5 / 2 : ℝ)) = ym * (y ^ 2)⁻¹ := by
      rw [hym, ← Real.rpow_two, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]; norm_num
    have y92 : y ^ (-(9 / 2 : ℝ)) = ym * y ^ (-4 : ℝ) := by
      rw [hym, ← Real.rpow_add hy]; norm_num
    have y132 : y ^ (-(13 / 2 : ℝ)) = ym * y ^ (-6 : ℝ) := by
      rw [hym, ← Real.rpow_add hy]; norm_num
    rw [y52, y92, y132, abs_of_pos hc0]
    have a1 : c * (ym * y ^ (-4 : ℝ)) ≤ 64 * (ym * c⁻¹) := by
      calc c * (ym * y ^ (-4 : ℝ)) = ym * (c * y ^ (-4 : ℝ)) := by ring
        _ ≤ ym * (64 * c⁻¹) := mul_le_mul_of_nonneg_left m4 hym0.le
        _ = 64 * (ym * c⁻¹) := by ring
    have a2 : c ^ 2 * (ym * y ^ (-6 : ℝ)) ≤ 64 * (ym * c⁻¹) := by
      calc c ^ 2 * (ym * y ^ (-6 : ℝ)) = ym * (c ^ 2 * y ^ (-6 : ℝ)) := by ring
        _ ≤ ym * (64 * c⁻¹) := mul_le_mul_of_nonneg_left m6 hym0.le
        _ = 64 * (ym * c⁻¹) := by ring
    have hsum : ym * (y ^ 2)⁻¹ + c * (ym * y ^ (-4 : ℝ)) + c ^ 2 * (ym * y ^ (-6 : ℝ)) ≤ 128 * (ym * (c⁻¹ + (y ^ 2)⁻¹)) := by
      nlinarith only [a1, a2, mul_nonneg hym0.le hci.le, mul_nonneg hym0.le hy2i.le]
    have hQ2 : ym * (c⁻¹ + (y ^ 2)⁻¹) ≤ Q := by
      rw [hQ]
      have h0 : 0 ≤ ym * (c⁻¹ + (y ^ 2)⁻¹) := by positivity
      have h11 : 1 ≤ (1 + K4) * (1 + A) := by nlinarith only [hK0, hA1]
      nlinarith only [h0, h11]
    calc Km * (ym * (y ^ 2)⁻¹ + c * (ym * y ^ (-4 : ℝ)) + c ^ 2 * (ym * y ^ (-6 : ℝ)))
        ≤ Km * (128 * (ym * (c⁻¹ + (y ^ 2)⁻¹))) := mul_le_mul_of_nonneg_left hsum hKm0
      _ ≤ Km * (128 * Q) := mul_le_mul_of_nonneg_left (by linarith only [hQ2]) hKm0
      _ = 128 * Km * Q := by ring
  have hfin : ‖P - Mn‖ ≤ (1310720 * Cp + 67108864 * Cs * (AGm + 1) * ℓ + 128 * Km) * Q + 2 * Et := by
    have := hmain
    nlinarith only [htri, hE3, this]
  refine hfin.trans ?_
  have hC : (1310720 * Cp + 67108864 * Cs * (AGm + 1) * ℓ + 128 * Km) * Q ≤
      (1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2) * (1 + K4) * (1 + A) * (ℓ * (ym * (c⁻¹ + (y ^ 2)⁻¹))) := by
    have h1 : (1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2) * (1 + K4) * (1 + A) * (ℓ * (ym * (c⁻¹ + (y ^ 2)⁻¹))) =
        ((1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2) * ℓ) * Q := by rw [hQ]; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have hCs' : 0 ≤ Cs * (AGm + 1) := mul_nonneg hCs0 (by linarith only [hAGm0])
    nlinarith only [hCp0, hKm0, hℓ1, hCs', mul_nonneg hCp0 (sub_nonneg.mpr hℓ1), mul_nonneg hKm0 (sub_nonneg.mpr hℓ1)]
  linarith only [hC]

/-- info: 'FormalResearch.SignUncertainty.macEnd_cut_estimate_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_cut_estimate_lam

end FormalResearch.SignUncertainty
