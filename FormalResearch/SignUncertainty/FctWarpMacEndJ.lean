/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndH
public import FormalResearch.SignUncertainty.FctWarpFarCore

/-!
# Macroscopic band `fct:warp-asymp` (3), `u < 1`: the endpoint comparison

`macEnd_cut_estimate`: for `2 c^{-1/2} ≤ u ≤ 1` (`u = L - θ₁^ε/c`), an amplitude `a` equal to the concrete edge amplitude on the endpoint zone
`0 < τ ≤ 2r`, `r = c^{-4/5} u^{-7/10}`, in the shoulder class of order `81`, and a phase surgery `Φh` of `Φ(τ) = Φ̃(τ; L₁, α) + (L - L₁)τ`
(`|Φh'| ≥ u/4`, symbol bounds, `Φh = Φ` on `(0, T]`, tail `∫_{Ioi T} ‖a‖ ≤ E_t`):

`‖∫₀^∞ a e^{icΦ} - (π²/12) e^{iπ/4} √(π/(cu)) (1 - (5π²/96) c (cu)^{-3})‖ ≤ C (1+K₄)(1+A) (cu)^{-1/2} (c⁻¹ + (cu)^{-2}) + 2 E_t`.

Proof: `cusp_halfline_estimate_gen` (`n = 81`) against `macEndAmp` (`macEndAmp_symbol`), with the endpoint expansion `macEnd_pointwise`, the exact model
transform `macEndAmp_integral_close`, and the exponent arithmetic of `FctWarpMacEndH`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- `c⁻¹ / 4 ≤ u²` for `u ≥ c^{-1/2} / 2`. -/
lemma four_inv_le_sq {c u : ℝ} (hc : 0 < c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) : c⁻¹ / 4 ≤ u ^ 2 := by
  have h0 : 0 ≤ c ^ (-(1 / 2 : ℝ)) / 2 := by positivity
  have h1 : (c ^ (-(1 / 2 : ℝ)) / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h0 hu 2
  have h2 : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg_one]; norm_num
  calc c⁻¹ / 4 = (c ^ (-(1 / 2 : ℝ)) / 2) ^ 2 := by rw [div_pow, h2]; norm_num
    _ ≤ u ^ 2 := h1

/-- The model remainder terms `c (cu)^{-4}`, `c² (cu)^{-6}` are `≤ 64 c⁻¹`. -/
lemma model_pow_le {c u : ℝ} (hc : 1 ≤ c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) :
    c * (c * u) ^ (-4 : ℝ) ≤ 64 * c⁻¹ ∧ c ^ 2 * (c * u) ^ (-6 : ℝ) ≤ 64 * c⁻¹ := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hsq := four_inv_le_sq hc0 hu
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  have hu4 : (c⁻¹ / 4) ^ 2 ≤ u ^ 4 := by
    calc (c⁻¹ / 4) ^ 2 ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
      _ = u ^ 4 := by ring
  have hu6 : (c⁻¹ / 4) ^ 3 ≤ u ^ 6 := by
    calc (c⁻¹ / 4) ^ 3 ≤ (u ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hsq 3
      _ = u ^ 6 := by ring
  have e4 : (c * u) ^ (-4 : ℝ) = (c ^ 4 * u ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  have e6 : (c * u) ^ (-6 : ℝ) = (c ^ 6 * u ^ 6)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  constructor
  · rw [e4]
    have : c ^ 4 * (c⁻¹ / 4) ^ 2 ≤ c ^ 4 * u ^ 4 := mul_le_mul_of_nonneg_left hu4 (by positivity)
    have hp : 0 < c ^ 4 * (c⁻¹ / 4) ^ 2 := by positivity
    have := inv_anti₀ hp this
    calc c * (c ^ 4 * u ^ 4)⁻¹ ≤ c * (c ^ 4 * (c⁻¹ / 4) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left this hc0.le
      _ = 16 * c⁻¹ := by field_simp; norm_num
      _ ≤ 64 * c⁻¹ := by nlinarith only [hci]
  · rw [e6]
    have : c ^ 6 * (c⁻¹ / 4) ^ 3 ≤ c ^ 6 * u ^ 6 := mul_le_mul_of_nonneg_left hu6 (by positivity)
    have hp : 0 < c ^ 6 * (c⁻¹ / 4) ^ 3 := by positivity
    have := inv_anti₀ hp this
    calc c ^ 2 * (c ^ 6 * u ^ 6)⁻¹ ≤ c ^ 2 * (c ^ 6 * (c⁻¹ / 4) ^ 3)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 64 * c⁻¹ := by field_simp; norm_num

set_option maxHeartbeats 3200000 in
/-- **Endpoint comparison for the macroscopic band, `u ≤ 1`.** -/
theorem macEnd_cut_estimate (kind : StripKernelChoice) {Kφ : ℕ → ℝ} (hKφ : ∀ k, 0 ≤ Kφ k) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1048576 ≤ c₀ ∧
      ∀ {K4 ε c L1 α L u A T Et : ℝ} {a : ℝ → ℂ} {Φh : ℝ → ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        u = L - ctTheta1 ε / c → c ^ (-(1 / 2 : ℝ)) / 2 ≤ u → u ≤ 1 → 0 ≤ A → 0 ≤ T → 0 ≤ Et →
        ContDiffOn ℝ ((81 : ℕ) : ℕ) a (Ioi 0) →
        (∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
          ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        (∀ τ : ℝ, 0 < τ → τ ≤ 2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) → a τ = concreteEdgeAmpK kind K4 c L1 α τ) →
        ContDiffOn ℝ ((81 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ|} →
        (∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| → (1 / 4) * u ≤ |deriv Φh τ|) →
        (∀ k, 1 ≤ k → k ≤ 81 → ∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| →
          |iteratedDeriv (k + 1) Φh τ| ≤ Kφ k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) →
        (∀ t : ℝ, 0 < t → t ≤ T → Φh t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t) →
        ∫ τ in Ioi T, ‖a τ‖ ≤ Et →
        ‖(∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))) -
            ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * u)) : ℂ)) *
              (1 - ((5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ) : ℝ) : ℂ))‖ ≤
          C * (1 + K4) * (1 + A) * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) + 2 * Et := by
  obtain ⟨AGm, hAGm0, hGm⟩ := macEndAmp_symbol 81
  obtain ⟨Cp, c0p, hCp0, hc0p, hpt⟩ := macEnd_pointwise kind
  obtain ⟨Km, hKm0, hmod⟩ := macEndAmp_integral_close
  obtain ⟨Cs, hCs0, hcusp⟩ := cusp_halfline_estimate_gen (n := 81) (by norm_num) hKφ
  refine ⟨1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2, max 1099511627776 c0p, by positivity, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro K4 ε c L1 α L u A T Et a Φh hK4 hε hc hτD hK4τ hL1 hα hu hu2 hu1 hA hT hEt ha_cd ha_bd ha_eq hΦh_cd hΦh_lb hΦh_bd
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
  have hΦc := farPhi_continuousOnK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) hK4 hc0 hτD
  -- the endpoint bound
  set R : ℝ := 2 * r with hRdef
  set Ke : ℝ := Cp * ((1 + K4) * R ^ 3 + c * R ^ 5 + c ^ 3 * R ^ 9 + R / c + c ^ (-(1 / 4 : ℝ)) * R ^ 2) with hKe
  have hR0 : 0 < R := by positivity
  have hKe0 : 0 ≤ Ke := by rw [hKe]; positivity
  have hend : ∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
      ‖a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          macEndAmp c τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤ τ ^ (-(1 / 2 : ℝ)) * Ke := by
    intro τ hτ0 hτR
    have hτc : τ ≤ c ^ (-(2 / 5 : ℝ)) := hτR.trans h2r
    have h := hpt hK4 hε hcp hτD hK4τ hL1 hα τ hτ0 hτc (L := L)
    rw [← hu] at h
    rw [ha_eq τ hτ0 hτR]
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ0.le _)
    rw [hKe]
    refine mul_le_mul_of_nonneg_left ?_ hCp0
    have h3 : τ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hτ0.le hτR 3
    have h5 : τ ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ hτ0.le hτR 5
    have h9 : τ ^ 9 ≤ R ^ 9 := pow_le_pow_left₀ hτ0.le hτR 9
    have h2' : τ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hτ0.le hτR 2
    have hτR' : τ / c ≤ R / c := div_le_div_of_nonneg_right hτR hc0.le
    have hK0 : 0 ≤ 1 + K4 := by linarith only [hK4]
    have hq : 0 ≤ c ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hc0.le _
    have := mul_le_mul_of_nonneg_left h3 hK0
    have := mul_le_mul_of_nonneg_left h5 hc0.le
    have := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ c ^ 3)
    have := mul_le_mul_of_nonneg_left h2' hq
    linarith only [this, ‹(1 + K4) * τ ^ 3 ≤ (1 + K4) * R ^ 3›, ‹c * τ ^ 5 ≤ c * R ^ 5›,
      ‹c ^ 3 * τ ^ 9 ≤ c ^ 3 * R ^ 9›, hτR']
  -- the cusp comparison
  have hmain := hcusp (c := c) (u := u) (u' := u) (r := r) (T := T) (A := A) (AG := AGm * (1 + c ^ 2)) (Ke := Ke)
    (Et := Et) (a := a) (G := macEndAmp c)
    (Φ := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) (Φh := Φh)
    hc0 hu0 hu0 hr0 hr1 hT hA (by positivity) hKe0 ha_cd ha_bd (hGm c).1
    (fun k hk τ hτ => (hGm c).2 k hk τ hτ) hΦc hΦh_cd hΦh_lb hΦh_bd hΦeq hend htail
  -- the model transform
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
  -- (E1) the endpoint zone
  have hE1 : Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) ≤ 1310720 * Cp * Q := by
    have h := endzone_bound hc1' hu2 (K4 := K4) (Cp := Cp) (by linarith only [hK4]) hCp0
    rw [← hr] at h
    have h' : Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) * y2 ≤ 1310720 * Cp * (1 + K4) * c⁻¹ := by
      simpa only [hKe, hRdef] using h
    have h'' : Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) ≤ 1310720 * Cp * (1 + K4) * c⁻¹ * ym := by
      calc Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) = Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) * (y2 * ym) := by
            rw [mul_comm y2 ym, hymy, mul_one]
        _ = (Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) * y2) * ym := by ring
        _ ≤ 1310720 * Cp * (1 + K4) * c⁻¹ * ym := mul_le_mul_of_nonneg_right h' hym0.le
    refine h''.trans ?_
    have : (1 + K4) * c⁻¹ * ym ≤ Q := by
      rw [hQ]
      have hh : c⁻¹ ≤ c⁻¹ + (y ^ 2)⁻¹ := by linarith only [hy2i]
      calc (1 + K4) * c⁻¹ * ym = (1 + K4) * 1 * (ym * c⁻¹) := by ring
        _ ≤ (1 + K4) * (1 + A) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hA1 (by linarith only [hK4])) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hh hym0.le
    calc 1310720 * Cp * (1 + K4) * c⁻¹ * ym = 1310720 * Cp * ((1 + K4) * c⁻¹ * ym) := by ring
      _ ≤ 1310720 * Cp * Q := mul_le_mul_of_nonneg_left this (by positivity)
  -- (E2) the shoulder remainder
  have hE2 : Cs * (A * ((c * u) ^ 81)⁻¹ + AGm * (1 + c ^ 2) * ((c * u) ^ 81)⁻¹) * r ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤
      67108864 * Cs * (AGm + 1) * Q := by
    have hib := ibp_bound hc1' hu2
    rw [← hr] at hib
    set Y : ℝ := ((c * u) ^ 81)⁻¹ with hY
    have hY0 : 0 < Y := by positivity
    set rp : ℝ := r ^ (1 / 2 - ((81 : ℕ) : ℝ)) with hrp
    have hrp0 : 0 < rp := by positivity
    have hsum : A + AGm * (1 + c ^ 2) ≤ (AGm + 1) * (1 + A) * (1 + c ^ 2) := by
      have hc2 : 1 ≤ 1 + c ^ 2 := by nlinarith only [sq_nonneg c]
      nlinarith only [hA, hAGm0, hc2, mul_nonneg hA hAGm0, mul_nonneg (mul_nonneg hA hAGm0) (sq_nonneg c),
        mul_nonneg hA (sq_nonneg c), mul_nonneg hAGm0 (sq_nonneg c)]
    have hmid : Y * rp * (1 + c ^ 2) * y2 ≤ 67108864 * c⁻¹ := hib
    have h1 : (A * Y + AGm * (1 + c ^ 2) * Y) * rp ≤ (AGm + 1) * (1 + A) * ((Y * rp * (1 + c ^ 2)) ) := by
      have : (A * Y + AGm * (1 + c ^ 2) * Y) * rp = (A + AGm * (1 + c ^ 2)) * (Y * rp) := by ring
      rw [this]
      calc (A + AGm * (1 + c ^ 2)) * (Y * rp) ≤ ((AGm + 1) * (1 + A) * (1 + c ^ 2)) * (Y * rp) :=
            mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = _ := by ring
    have h2 : (A * Y + AGm * (1 + c ^ 2) * Y) * rp * y2 ≤ (AGm + 1) * (1 + A) * (67108864 * c⁻¹) := by
      calc (A * Y + AGm * (1 + c ^ 2) * Y) * rp * y2 ≤ (AGm + 1) * (1 + A) * (Y * rp * (1 + c ^ 2)) * y2 :=
            mul_le_mul_of_nonneg_right h1 hy20.le
        _ = (AGm + 1) * (1 + A) * (Y * rp * (1 + c ^ 2) * y2) := by ring
        _ ≤ (AGm + 1) * (1 + A) * (67108864 * c⁻¹) := mul_le_mul_of_nonneg_left hmid (by positivity)
    have h3 : (A * Y + AGm * (1 + c ^ 2) * Y) * rp ≤ (AGm + 1) * (1 + A) * (67108864 * c⁻¹) * ym := by
      calc (A * Y + AGm * (1 + c ^ 2) * Y) * rp = (A * Y + AGm * (1 + c ^ 2) * Y) * rp * (y2 * ym) := by
            rw [mul_comm y2 ym, hymy, mul_one]
        _ = ((A * Y + AGm * (1 + c ^ 2) * Y) * rp * y2) * ym := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 hym0.le
    have h4 : (1 + A) * (c⁻¹ * ym) ≤ Q := by
      rw [hQ]
      have hh : c⁻¹ ≤ c⁻¹ + (y ^ 2)⁻¹ := by linarith only [hy2i]
      calc (1 + A) * (c⁻¹ * ym) = 1 * (1 + A) * (ym * c⁻¹) := by ring
        _ ≤ (1 + K4) * (1 + A) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hK0 (by linarith only [hA])) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hh hym0.le
    calc Cs * (A * Y + AGm * (1 + c ^ 2) * Y) * rp = Cs * ((A * Y + AGm * (1 + c ^ 2) * Y) * rp) := by ring
      _ ≤ Cs * ((AGm + 1) * (1 + A) * (67108864 * c⁻¹) * ym) := mul_le_mul_of_nonneg_left h3 hCs0
      _ = 67108864 * Cs * (AGm + 1) * ((1 + A) * (c⁻¹ * ym)) := by ring
      _ ≤ 67108864 * Cs * (AGm + 1) * Q := mul_le_mul_of_nonneg_left h4 (by positivity)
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
  have hfin : ‖P - Mn‖ ≤ (1310720 * Cp + 67108864 * Cs * (AGm + 1) + 128 * Km) * Q + 2 * Et := by
    have := hmain
    nlinarith only [htri, hE1, hE2, hE3, this]
  refine hfin.trans ?_
  have hC : (1310720 * Cp + 67108864 * Cs * (AGm + 1) + 128 * Km) * Q ≤
      (1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2) * (1 + K4) * (1 + A) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) := by
    have : (1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2) * (1 + K4) * (1 + A) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) =
        (1310720 * Cp + Cs * (AGm + 1) * 67108864 + 129 * Km + 2) * Q := by rw [hQ]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    nlinarith only [hKm0]
  linarith only [hC]

/-- info: 'FormalResearch.SignUncertainty.macEnd_cut_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_cut_estimate

end FormalResearch.SignUncertainty
