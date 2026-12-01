/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndJ

/-!
# Macroscopic band: the abstract endpoint-cut comparison (shoulder and endpoint-zone errors)

`macEnd_cut_abstract`: the part of `macEnd_cut_estimate_lam` that does not depend on the model amplitude.  For an arbitrary model `G` in the
shoulder class (constant `AGm (1 + c²)`) which approximates the amplitude on the endpoint zone (`hpt`, with constant `Cp`), the half-line phase
integral differs from `∫_{(0,∞)} G e^{icuτ}` by `(1310720 Cp + 2 Cs (AGm+1) λ^{-81}) Q + 2 Et`, `Q = (1+K₄)(1+A) (cu)^{-1/2}(c⁻¹ + (cu)^{-2})`.
It is shared by the `-h` model `macEndAmp` (`macEnd_cut_estimate_lam`) and the `ĥ` cut model (`hhatModelAmp`).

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
/-- **Abstract endpoint-cut comparison** (see the module docstring). -/
theorem macEnd_cut_abstract (kind : StripKernelChoice) {Kφ : ℕ → ℝ} (hKφ : ∀ k, 0 ≤ Kφ k) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧
      ∀ {K4 ε c L1 α L u lam A T Et Cp AGm : ℝ} {a G : ℝ → ℂ} {Φh : ℝ → ℝ}, 1 ≤ K4 → 1099511627776 ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose → c ^ (-(1 / 2 : ℝ)) / 2 ≤ u → u ≤ 1 →
        0 < lam → lam ≤ 1 → 0 ≤ A → 0 ≤ T → 0 ≤ Et → 0 ≤ Cp → 0 ≤ AGm →
        ContDiffOn ℝ ((81 : ℕ) : ℕ) a (Ioi 0) →
        (∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
          ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        ContDiffOn ℝ ((81 : ℕ) : ℕ) G (Ioi 0) →
        (∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
          ‖iteratedDeriv k G τ‖ ≤ AGm * (1 + c ^ 2) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        (∀ τ : ℝ, 0 < τ → τ ≤ 2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) →
          ‖a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
              G τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
            τ ^ (-(1 / 2 : ℝ)) * (Cp * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + c ^ (-(1 / 4 : ℝ)) * τ ^ 2))) →
        ContDiffOn ℝ ((81 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ|} →
        (∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| → (1 / 4) * (lam * u) ≤ |deriv Φh τ|) →
        (∀ k, 1 ≤ k → k ≤ 81 → ∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| →
          |iteratedDeriv (k + 1) Φh τ| ≤ Kφ k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) →
        (∀ t : ℝ, 0 < t → t ≤ T → Φh t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t) →
        ∫ τ in Ioi T, ‖a τ‖ ≤ Et →
        ‖(∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))) -
            ∫ τ in Ioi (0 : ℝ), G τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
          (1310720 * Cp + 67108864 * Cs * (AGm + 1) * (lam ^ 81)⁻¹) *
              ((1 + K4) * (1 + A) * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹))) + 2 * Et := by
  obtain ⟨Cs, hCs0, hcusp⟩ := cusp_halfline_estimate_gen (n := 81) (by norm_num) hKφ
  refine ⟨Cs, hCs0, ?_⟩
  intro K4 ε c L1 α L u lam A T Et Cp AGm a G Φh hK4 hc1 hτD hu2 hu1 hlam0 hlam1 hA hT hEt hCp0 hAGm0 ha_cd ha_bd hG_cd hG_bd hpt hΦh_cd hΦh_lb hΦh_bd
    hΦeq htail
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
          G τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤ τ ^ (-(1 / 2 : ℝ)) * Ke := by
    intro τ hτ0 hτR
    refine (hpt τ hτ0 hτR).trans ?_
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
  have hmain := hcusp (c := c) (u := u) (u' := lam * u) (r := r) (T := T) (A := A) (AG := AGm * (1 + c ^ 2)) (Ke := Ke)
    (Et := Et) (a := a) (G := G)
    (Φ := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) (Φh := Φh)
    hc0 hu0 (mul_pos hlam0 hu0) hr0 hr1 hT hA (by positivity) hKe0 ha_cd ha_bd hG_cd
    (fun k hk τ hτ => hG_bd k hk τ hτ) hΦc hΦh_cd hΦh_lb hΦh_bd hΦeq hend htail
  -- the model transform
  have hy : 0 < c * u := by positivity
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
  have hE20 : Cs * (A * ((c * u) ^ 81)⁻¹ + AGm * (1 + c ^ 2) * ((c * u) ^ 81)⁻¹) * r ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤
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
  -- (E2') the weak non-stationarity bound costs `λ^{-81}`
  set ℓ : ℝ := (lam ^ 81)⁻¹ with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]; exact (one_le_inv₀ (pow_pos hlam0 81)).mpr (pow_le_one₀ hlam0.le hlam1)
  have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ1]
  have hYl : ((c * (lam * u)) ^ 81)⁻¹ = ℓ * ((c * u) ^ 81)⁻¹ := by
    rw [hℓ, show c * (lam * u) = lam * (c * u) by ring, mul_pow, mul_inv]
  have hE2 : Cs * (A * ((c * (lam * u)) ^ 81)⁻¹ + AGm * (1 + c ^ 2) * ((c * u) ^ 81)⁻¹) *
      r ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤ ℓ * (67108864 * Cs * (AGm + 1) * Q) := by
    rw [hYl]
    set Y : ℝ := ((c * u) ^ 81)⁻¹ with hY
    set rp : ℝ := r ^ (1 / 2 - ((81 : ℕ) : ℝ)) with hrp
    have hY0 : 0 ≤ Y := by positivity
    have hrp0 : 0 ≤ rp := by positivity
    have h1 : A * (ℓ * Y) + AGm * (1 + c ^ 2) * Y ≤ ℓ * (A * Y + AGm * (1 + c ^ 2) * Y) := by
      have : 0 ≤ AGm * (1 + c ^ 2) * Y := by positivity
      nlinarith only [this, hℓ1]
    calc Cs * (A * (ℓ * Y) + AGm * (1 + c ^ 2) * Y) * rp
        ≤ Cs * (ℓ * (A * Y + AGm * (1 + c ^ 2) * Y)) * rp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCs0) hrp0
      _ = ℓ * (Cs * (A * Y + AGm * (1 + c ^ 2) * Y) * rp) := by ring
      _ ≤ ℓ * (67108864 * Cs * (AGm + 1) * Q) := mul_le_mul_of_nonneg_left hE20 hℓ0
  have := hmain
  nlinarith only [hE1, hE2, this]

/-- info: 'FormalResearch.SignUncertainty.macEnd_cut_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macEnd_cut_abstract

end FormalResearch.SignUncertainty
