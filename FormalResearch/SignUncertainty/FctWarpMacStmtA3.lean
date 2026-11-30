/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacStmtA2

/-!
# Macroscopic band `fct:warp-asymp` (3): the assembly inequality

`mac_assemble`: from `R ≥ X_γ - Q B - Err` (`R = Re J_L`), `Q ≤ (1 + C_r c⁻¹) π c^{-1/2} T/|C_Ai|`,
`B ≤ γ + C_b Λ` and `T ≤ C_o u^{-1/2}` to `c⁻¹ n γ (F - T/m) - C c⁻¹ I_fl(L) Λ ≤ h_warp`.

Class: proved.
-/

@[expose] public section

open Real
open scoped Real

namespace FormalResearch.SignUncertainty

lemma rpow_three_half {r : ℝ} (hr : 0 < r) : (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma rpow_two_neg {L : ℝ} (hL : 0 < L) : L ^ (-(2 : ℝ)) = (L ^ 2)⁻¹ := by
  rw [Real.rpow_neg hL.le, Real.rpow_two]

theorem mac_assemble {c t n A α L L1 u Cm Cr Cb Co T Qs Bk R warp : ℝ} (hc : 0 < c) (hc1 : 1 ≤ c)
    (ht : t = c ^ (-(1 / 4 : ℝ))) (hA : 0 < A) (hα : α = A * (π * Real.sqrt π) / 12) (hα0 : 0 < α)
    (hn0 : 0 < n) (hn2 : n ≤ 2) (hL : 0 < L) (hL1 : L ≤ 1) (hm : L / 2 ≤ L - L1) (hu : L / 2 ≤ u)
    (hwarp : warp = n * (A * c ^ (-(5 / 6 : ℝ)) / (L - L1)) * ((c ^ (1 / 3 : ℝ) / π) * R))
    (hR : (π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) - Qs * Bk -
      Cm * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ))) ≤ R)
    (hCm : 0 ≤ Cm) (hCr : 0 ≤ Cr) (hCb : 0 ≤ Cb) (hCo : 0 ≤ Co)
    (hQ0 : 0 ≤ Qs) (hQ : Qs ≤ (1 + Cr * c⁻¹) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) (hT0 : 0 ≤ T)
    (hT : T ≤ Co * (Real.sqrt u)⁻¹)
    (hB : Bk ≤ (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) + Cb * (c⁻¹ + (c⁻¹) ^ 2 * (L ^ 2)⁻¹))
    (hγ0 : 0 ≤ 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) :
    c⁻¹ * n * (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) *
          (u / (L - L1) * (α * u ^ (-(3 / 2 : ℝ))) - T / (L - L1)) -
        ((8 * Co * (Cr + (1 + Cr) * Cb) + 132 * A * Cm / π) / α) *
          (c⁻¹ * (α * L ^ (-(3 / 2 : ℝ))) * (c⁻¹ + c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)))) ≤ warp := by
  obtain ⟨h2, h6, h8, hci, -⟩ := mac_rpow hc ht
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hc _
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  set m : ℝ := L - L1 with hmdef
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  set r : ℝ := Real.sqrt L with hrdef
  set q : ℝ := Real.sqrt u with hqdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL
  have hq0 : 0 < q := Real.sqrt_pos.mpr hu0
  have hrL : r ^ 2 = L := Real.sq_sqrt hL.le
  have hqu : q ^ 2 = u := Real.sq_sqrt hu0.le
  have hr1 : r ≤ 1 := by
    have := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at this
  have hrq : r / 2 ≤ q := by
    refine (Real.le_sqrt' (by positivity)).mpr ?_
    nlinarith only [hrL, hu]
  have hmr : r ^ 2 / 2 ≤ m := by rw [hrL]; exact hm
  -- the prefactor
  set K0 : ℝ := n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π) with hK0
  have hK0n : 0 ≤ K0 := by
    have : 0 ≤ c ^ (-(5 / 6 : ℝ)) := Real.rpow_nonneg hc.le _
    have : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc.le _
    positivity
  have hwarp' : warp = K0 * R := by rw [hwarp, hK0]; ring
  have hmain := kap_X (n := n) (A := A) (α := α) hc ht hu0 hm0 hα
  have hkW := kap_W (n := n) (A := A) (m := m) (T := T) hc ht hA hm0
  have hmain' : K0 * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ))) =
      c⁻¹ * n * (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) * (u / m * (α * u ^ (-(3 / 2 : ℝ)))) := by
    rw [← hmain, hK0]; ring
  have hkW' : K0 * (π * c ^ (-(1 / 2 : ℝ)) / A * T) = c⁻¹ * n * (T / m) := by rw [← hkW, hK0]; ring
  -- the saddle term
  set γu : ℝ := 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ with hγu
  set Λ : ℝ := c⁻¹ + (c⁻¹) ^ 2 * (L ^ 2)⁻¹ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hcΛ : c⁻¹ ≤ Λ := by
    have : 0 ≤ (c⁻¹) ^ 2 * (L ^ 2)⁻¹ := by positivity
    linarith only [this, hΛ]
  have hQB : Qs * Bk ≤ ((1 + Cr * c⁻¹) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) * (γu + Cb * Λ) := by
    have h1 : Qs * Bk ≤ Qs * (γu + Cb * Λ) := mul_le_mul_of_nonneg_left hB hQ0
    have h2' : Qs * (γu + Cb * Λ) ≤ ((1 + Cr * c⁻¹) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) * (γu + Cb * Λ) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    exact h1.trans h2'
  have hK0QB : K0 * (Qs * Bk) ≤ (1 + Cr * c⁻¹) * (c⁻¹ * n * (T / m)) * (γu + Cb * Λ) := by
    calc K0 * (Qs * Bk) ≤ K0 * (((1 + Cr * c⁻¹) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) * (γu + Cb * Λ)) :=
          mul_le_mul_of_nonneg_left hQB hK0n
      _ = (1 + Cr * c⁻¹) * (K0 * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) * (γu + Cb * Λ) := by ring
      _ = _ := by rw [hkW']
  -- the error term
  have hErr : K0 * (Cm * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ)))) ≤
      (132 * A * Cm / π) * (t ^ 4 * (r ^ 3)⁻¹ * (t ^ 4 + t ^ 8 * ((r ^ 2) ^ 2)⁻¹)) := by
    have hcu : (c * u) ^ (-(1 / 2 : ℝ)) = t ^ 2 * q⁻¹ := by
      rw [Real.mul_rpow hc.le hu0.le, h2, hqdef, Real.sqrt_eq_rpow, ← Real.rpow_neg hu0.le]
    have hcu2 : c⁻¹ + ((c * u) ^ 2)⁻¹ = t ^ 4 + t ^ 8 * ((q ^ 2) ^ 2)⁻¹ := by
      rw [hqu, hci, mul_pow, mul_inv]
      have : (c⁻¹) ^ 2 = t ^ 8 := by rw [hci]; ring
      rw [← inv_pow, this]
    rw [hcu, hcu2, h6, hK0, kap_eq hc ht]
    exact err_bound ht0 hr0 hr1 hrq hmr hn2 hA hCm
  -- bound of `n T / m`
  have hG : n * (T / m) ≤ 8 * Co * (r ^ 3)⁻¹ := by
    have hTq : T ≤ Co * (2 * r⁻¹) := by
      refine hT.trans (mul_le_mul_of_nonneg_left ?_ hCo)
      have : q⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hrq
      rwa [inv_div, div_eq_mul_inv] at this
    have h1 : T / m ≤ T / (r ^ 2 / 2) := div_le_div_of_nonneg_left hT0 (by positivity) hmr
    have h2' : T / (r ^ 2 / 2) ≤ Co * (2 * r⁻¹) / (r ^ 2 / 2) := by
      apply div_le_div_of_nonneg_right hTq (by positivity)
    have h3 : n * (T / m) ≤ 2 * (T / m) := mul_le_mul_of_nonneg_right hn2 (div_nonneg hT0 hm0.le)
    calc n * (T / m) ≤ 2 * (Co * (2 * r⁻¹) / (r ^ 2 / 2)) := by linarith only [h1, h2', h3]
      _ = 8 * Co * (r ^ 3)⁻¹ := by field_simp; ring
  have hcinv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hγ1 : γu ≤ 1 := by
    have : 0 ≤ 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by positivity
    rw [hγu]; linarith only [this]
  have hGc0 : 0 ≤ c⁻¹ * n * (T / m) := by positivity
  have hGc : c⁻¹ * n * (T / m) ≤ c⁻¹ * (8 * Co * (r ^ 3)⁻¹) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hG (by positivity)
  have hB2 : Cr * c⁻¹ * γu + (1 + Cr * c⁻¹) * Cb * Λ ≤ (Cr + (1 + Cr) * Cb) * Λ := by
    have a1 : Cr * c⁻¹ * γu ≤ Cr * Λ := by
      calc Cr * c⁻¹ * γu ≤ Cr * c⁻¹ * 1 := mul_le_mul_of_nonneg_left hγ1 (by positivity)
        _ ≤ Cr * Λ := by nlinarith only [hcΛ, hCr]
    have a2 : (1 + Cr * c⁻¹) * Cb * Λ ≤ (1 + Cr) * Cb * Λ := by
      have : 1 + Cr * c⁻¹ ≤ 1 + Cr := by nlinarith only [hcinv1, hCr]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hCb) hΛ0.le
    nlinarith only [a1, a2]
  have hfirst : (1 + Cr * c⁻¹) * (c⁻¹ * n * (T / m)) * (γu + Cb * Λ) - c⁻¹ * n * γu * (T / m) ≤
      (8 * Co * (Cr + (1 + Cr) * Cb)) * (c⁻¹ * (r ^ 3)⁻¹ * Λ) := by
    have e : (1 + Cr * c⁻¹) * (c⁻¹ * n * (T / m)) * (γu + Cb * Λ) - c⁻¹ * n * γu * (T / m) =
        (c⁻¹ * n * (T / m)) * (Cr * c⁻¹ * γu + (1 + Cr * c⁻¹) * Cb * Λ) := by ring
    rw [e]
    have hB20 : 0 ≤ Cr * c⁻¹ * γu + (1 + Cr * c⁻¹) * Cb * Λ := by positivity
    calc (c⁻¹ * n * (T / m)) * (Cr * c⁻¹ * γu + (1 + Cr * c⁻¹) * Cb * Λ)
        ≤ (c⁻¹ * (8 * Co * (r ^ 3)⁻¹)) * ((Cr + (1 + Cr) * Cb) * Λ) :=
          mul_le_mul hGc hB2 hB20 (by positivity)
      _ = _ := by ring
  -- convert the error term of the goal
  have hLr : L ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by rw [← hrL]; exact rpow_three_half hr0
  have hcl : c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) = (c⁻¹) ^ 2 * (L ^ 2)⁻¹ := by
    rw [h8, rpow_two_neg hL, hci]; ring
  have hΛ' : t ^ 4 + t ^ 8 * ((r ^ 2) ^ 2)⁻¹ = Λ := by
    rw [hΛ, hrL, hci]; ring
  rw [hΛ', ← hci] at hErr
  have hCf : ((8 * Co * (Cr + (1 + Cr) * Cb) + 132 * A * Cm / π) / α) * (c⁻¹ * (α * (r ^ 3)⁻¹) * Λ) =
      (8 * Co * (Cr + (1 + Cr) * Cb) + 132 * A * Cm / π) * (c⁻¹ * (r ^ 3)⁻¹ * Λ) := by
    field_simp
  have hΛc : c⁻¹ + c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) = Λ := by rw [hcl]
  rw [hLr, hΛc, hCf]
  have hw : K0 * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) - Qs * Bk -
      Cm * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ)))) ≤ warp := by
    rw [hwarp']; exact mul_le_mul_of_nonneg_left hR hK0n
  have hexp : K0 * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) - Qs * Bk -
      Cm * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ)))) =
      K0 * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ))) -
        K0 * (Qs * Bk) - K0 * (Cm * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹) + c ^ (-(3 / 2 : ℝ)))) := by
    ring
  rw [hexp, hmain'] at hw
  have hgoal : c⁻¹ * n * γu * (u / m * (α * u ^ (-(3 / 2 : ℝ))) - T / m) =
      c⁻¹ * n * γu * (u / m * (α * u ^ (-(3 / 2 : ℝ)))) - c⁻¹ * n * γu * (T / m) := by ring
  rw [hgoal]
  linarith only [hw, hK0QB, hErr, hfirst]


/-- info: 'FormalResearch.SignUncertainty.mac_assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mac_assemble

end FormalResearch.SignUncertainty
