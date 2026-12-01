/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBAsm2

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the assembly inequality

`mac_assembleB`: from the lower bound `R ≥ X₀ - Q - Err` of the phase integral (`X₀ = (π²/12) √(π/(c u))`), the modulus bound
`Q ≤ (1 + η (1+s)²/c) π c^{-1/2} T/A` and `(1+s)² √u T ≤ K_T` (`L₀ ≤ L ≤ ¼ log c`, `s ≥ κ √L`) to
`c⁻¹ n γ (F - T/m) - C c⁻¹ I_fl(L) Λ ≤ h_warp`.

Class: proved.
-/

@[expose] public section

open Real
open scoped Real

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
theorem mac_assembleB {c n A α L L1 u s Cm η KT κ L0 T Qs R warp : ℝ} (hc : 16 ≤ c) (hA : 0 < A)
    (hα : α = A * (π * Real.sqrt π) / 12) (hα0 : 0 < α) (hn0 : 0 < n) (hn2 : n ≤ 2) (hL0 : 0 < L0) (hL : L0 ≤ L)
    (hLc : L ≤ 1 / 4 * Real.log c) (hm : L / 2 ≤ L - L1) (hu : L / 2 ≤ u)
    (hwarp : warp = n * (A * c ^ (-(5 / 6 : ℝ)) / (L - L1)) * ((c ^ (1 / 3 : ℝ) / π) * R))
    (hR : (π ^ 2 / 12) * Real.sqrt (π / (c * u)) -
      (Qs + Cm * (c ^ (-(8 / 5 : ℝ)) + (c * u) ^ (-(3 / 2 : ℝ)) + (c ^ 2)⁻¹ + c ^ (-(3 / 2 : ℝ)) / s)) ≤ R)
    (hCm : 0 ≤ Cm) (hη : 0 ≤ η) (hκ : 0 < κ) (hs : κ * Real.sqrt L ≤ s)
    (hQ : Qs ≤ (1 + η * ((1 + s) ^ 2 / c)) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) (hT0 : 0 ≤ T)
    (hT : (1 + s) ^ 2 * Real.sqrt u * T ≤ KT) :
    c⁻¹ * n * (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) * (u / (L - L1) * (α * u ^ (-(3 / 2 : ℝ))) - T / (L - L1)) -
      ((4 * A * Cm / π * (3 + 8 / (Real.sqrt L0) ^ 2 + 3 + 1 / κ) + 8 * η * KT +
          10 * π ^ 2 / 3 * KT / (Real.sqrt L0) ^ 6) / α) *
        (c⁻¹ * (α * L ^ (-(3 / 2 : ℝ))) * (c⁻¹ + c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)))) ≤ warp := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  obtain ⟨ρ, hρ1, hρc, hρ2, hρ8, hρ32, hρi, hρ20, hρlog⟩ := rpow_tenth hc1
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  obtain ⟨h2, -, -, hci, -⟩ := mac_rpow hc0 ht
  have hL00 : 0 < L := lt_of_lt_of_le hL0 hL
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  set m : ℝ := L - L1 with hmdef
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  set r : ℝ := Real.sqrt L with hrdef
  set q : ℝ := Real.sqrt u with hqdef
  set r0 : ℝ := Real.sqrt L0 with hr0def
  have hr0p : 0 < r0 := Real.sqrt_pos.mpr hL0
  have hrr0 : r0 ≤ r := Real.sqrt_le_sqrt hL
  have hr : 0 < r := lt_of_lt_of_le hr0p hrr0
  have hrL : r ^ 2 = L := Real.sq_sqrt hL00.le
  have hqu : q ^ 2 = u := Real.sq_sqrt hu0.le
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hr3 : r ≤ 3 * ρ := by
    have hlog : L ≤ 5 * ρ ^ 2 := by
      have : 0 ≤ Real.log c := Real.log_nonneg hc1
      linarith only [hLc, hρlog, this]
    by_contra hcon
    push Not at hcon
    nlinarith only [hcon, hrL, hlog, hρ0, hr]
  have hrq : r / 2 ≤ q := by
    refine (Real.le_sqrt' (by positivity)).mpr ?_
    nlinarith only [hrL, hu, hL00]
  have hmr : r ^ 2 / 2 ≤ m := by rw [hrL]; exact hm
  have hur : r ^ 2 / 2 ≤ u := by rw [hrL]; exact hu
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  -- the prefactor
  set K0 : ℝ := n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π) with hK0
  have hK0n : 0 ≤ K0 := by
    have : 0 ≤ c ^ (-(5 / 6 : ℝ)) := Real.rpow_nonneg hc0.le _
    have : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc0.le _
    positivity
  have hwarp' : warp = K0 * R := by rw [hwarp, hK0]; ring
  have ht2 : t ^ 2 = (ρ ^ 5)⁻¹ := h2.symm.trans hρ2
  have hκeq : K0 = n * A * (ρ ^ 5)⁻¹ / (π * m) := by rw [hK0, kap_eq hc0 ht, ht2]
  set X0 : ℝ := (π ^ 2 / 12) * Real.sqrt (π / (c * u)) with hX0
  set F : ℝ := c⁻¹ * n * (u / m * (α * u ^ (-(3 / 2 : ℝ)))) with hF
  set G : ℝ := c⁻¹ * n * (T / m) with hG
  have hmain : K0 * X0 = F := by
    have := kap_X0 (n := n) (A := A) (α := α) (u := u) (m := m) hc0 ht hu0 hm0 hα
    rw [hK0, hX0, hF]; rw [← this]; ring
  have hkW : K0 * (π * c ^ (-(1 / 2 : ℝ)) / A * T) = G := by
    have := kap_W (n := n) (A := A) (m := m) (T := T) hc0 ht hA hm0
    rw [hK0, hG]; rw [← this]; ring
  have hKQ : K0 * Qs ≤ (1 + η * ((1 + s) ^ 2 / c)) * G := by
    calc K0 * Qs ≤ K0 * ((1 + η * ((1 + s) ^ 2 / c)) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) :=
          mul_le_mul_of_nonneg_left hQ hK0n
      _ = (1 + η * ((1 + s) ^ 2 / c)) * (K0 * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) := by ring
      _ = _ := by rw [hkW]
  -- the error term
  have hq0 : 0 < q := Real.sqrt_pos.mpr hu0
  have e1 : (c * u) ^ (-(3 / 2 : ℝ)) = (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ := by
    rw [Real.mul_rpow hc0.le hu0.le, hρ32, ← hqu, rpow_three_half hq0]
  have e3 : (c ^ 2)⁻¹ = (ρ ^ 20)⁻¹ := by rw [hρc, ← pow_mul]
  rw [e1, hρ8, hρ32, e3] at hR
  have hErr := errB (ρ := ρ) (r := r) (q := q) (m := m) (n := n) (A := A) (Cm := Cm) (κ := κ) (s := s) (r0 := r0)
    hρ1 hr0p hrr0 hr3 hrq hmr hn2 hA hCm hκ hs
  rw [← hκeq] at hErr
  have hGs := G_side (c := c) (n := n) (m := m) (T := T) (u := u) (r := r) (η := η) (KT := KT) (r0 := r0) (s := s)
    hc1 hn0.le hn2 hr0p hrr0 hmr hrq hu0 hur hη hT0 hs0.le hT
  have hU : (c⁻¹) ^ 2 = (ρ ^ 20)⁻¹ := by rw [hρi]; ring
  -- the warp bound
  have hw : K0 * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) -
      (Qs + Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s))) ≤ warp := by
    rw [hwarp']; exact mul_le_mul_of_nonneg_left hR hK0n
  have hexp : K0 * ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) -
      (Qs + Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s))) =
      K0 * X0 - K0 * Qs - K0 * (Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s)) := by
    rw [hX0]; ring
  rw [hexp, hmain] at hw
  -- the budget
  have hLr : L ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by rw [← hrL]; exact rpow_three_half hr
  have hLc2 : 0 ≤ c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hL00.le _)
  have hBud : α * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) ≤ c⁻¹ * (α * L ^ (-(3 / 2 : ℝ))) * (c⁻¹ + c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ))) := by
    rw [hLr]
    have h1 : c⁻¹ * (α * (r ^ 3)⁻¹) * c⁻¹ ≤ c⁻¹ * (α * (r ^ 3)⁻¹) * (c⁻¹ + c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hLc2]) (by positivity)
    have h2 : α * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) = c⁻¹ * (α * (r ^ 3)⁻¹) * c⁻¹ := by
      rw [← hU]; ring
    linarith only [h1, h2]
  set Cerr : ℝ := 4 * A * Cm / π * (3 + 8 / r0 ^ 2 + 3 + 1 / κ) with hCerr
  set CG : ℝ := 8 * η * KT + 10 * π ^ 2 / 3 * KT / r0 ^ 6 with hCG
  have hCerr0 : 0 ≤ Cerr := by rw [hCerr]; positivity
  have hKT0 : 0 ≤ KT := le_trans (by positivity) hT
  have hCG0 : 0 ≤ CG := by rw [hCG]; positivity
  set Cp : ℝ := (Cerr + CG) / α with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  have hCpα : Cp * α = Cerr + CG := by rw [hCp]; field_simp
  have hbud2 : (Cerr + CG) * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) ≤
      Cp * (c⁻¹ * (α * L ^ (-(3 / 2 : ℝ))) * (c⁻¹ + c ^ (-(2 : ℝ)) * L ^ (-(2 : ℝ)))) := by
    rw [← hCpα]
    calc Cp * α * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) = Cp * (α * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBud hCp0
  -- the final comparison
  set Γ : ℝ := 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  have hF0 : 0 ≤ F := by
    have : 0 ≤ u ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
    rw [hF]; positivity
  have hgoal : c⁻¹ * n * (1 - Γ) * (u / m * (α * u ^ (-(3 / 2 : ℝ))) - T / m) = (1 - Γ) * F - (1 - Γ) * G := by
    rw [hF, hG]; ring
  have hCpe : (Cerr + 8 * η * KT + 10 * π ^ 2 / 3 * KT / r0 ^ 6) / α = Cp := by rw [hCp, hCG]; ring_nf
  rw [hgoal, hCpe]
  have hGs' : (Γ + η * ((1 + s) ^ 2 / c)) * G ≤ CG * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) := by rw [← hU]; exact hGs
  have hΓF : 0 ≤ Γ * F := mul_nonneg hΓ0 hF0
  have hE : K0 * (Cm * ((ρ ^ 16)⁻¹ + (ρ ^ 15)⁻¹ * (q ^ 3)⁻¹ + (ρ ^ 20)⁻¹ + (ρ ^ 15)⁻¹ / s)) ≤
      Cerr * ((ρ ^ 20)⁻¹ * (r ^ 3)⁻¹) := hErr
  nlinarith only [hw, hKQ, hGs', hΓF, hE, hbud2]

/-- info: 'FormalResearch.SignUncertainty.mac_assembleB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mac_assembleB

end FormalResearch.SignUncertainty
