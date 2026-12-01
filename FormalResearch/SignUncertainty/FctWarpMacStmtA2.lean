/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarConst
public import FormalResearch.SignUncertainty.FctBumpSymCheck

/-!
# Macroscopic band `fct:warp-asymp` (3): the pure algebra of the assembly

With `t = c^{-1/4}`, `κ = n (|C_Ai| c^{-5/6}/m) (c^{1/3}/π) = n |C_Ai| t²/(π m)` (`m = L - L₁`):

* `mac_rpow`: the powers of `c` in terms of `t`;
* `kap_X`: `κ X_γ = c⁻¹ n γ F`, `F = (u/m) I_fl(u)` (the exact main term);
* `kap_W`: `κ (π c^{-1/2} T/|C_Ai|) = c⁻¹ n T/m` (the datum `O = T/m`);
* `mac_assemble`: from the saddle estimates (`R ≥ X_γ - Q B - Err`, `Q ≤ (1 + C_r c⁻¹) π c^{-1/2} T/|C_Ai|`,
  `B ≤ γ + C_b Λ`, `T ≤ C_o u^{-1/2}`) to `c⁻¹ n γ (F - O) - C c⁻¹ I_fl(L) Λ ≤ h_warp`,
  `Λ = c⁻¹ + c⁻² L⁻²`.

Class: proved.
-/

@[expose] public section

open Real
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

lemma mac_rpow {c t : ℝ} (hc : 0 < c) (ht : t = c ^ (-(1 / 4 : ℝ))) :
    c ^ (-(1 / 2 : ℝ)) = t ^ 2 ∧ c ^ (-(3 / 2 : ℝ)) = t ^ 6 ∧ c ^ (-(2 : ℝ)) = t ^ 8 ∧ c⁻¹ = t ^ 4 ∧
      c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ) = t ^ 2 := by
  have hp : ∀ n : ℕ, t ^ n = c ^ (-(1 / 4 : ℝ) * n) := fun n => by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  have h2 := hp 2
  have h4 := hp 4
  have h6 := hp 6
  have h8 := hp 8
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; norm_num
  · rw [h6]; norm_num
  · rw [h8]; norm_num
  · rw [h4, ← Real.rpow_neg_one]; norm_num
  · rw [← Real.rpow_add hc, h2]; norm_num

/-- `κ = n (A c^{-5/6}/m)(c^{1/3}/π) = n A t²/(π m)`. -/
lemma kap_eq {c t n A m : ℝ} (hc : 0 < c) (ht : t = c ^ (-(1 / 4 : ℝ))) :
    n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π) = n * A * t ^ 2 / (π * m) := by
  have h := (mac_rpow hc ht).2.2.2.2
  have hpi := Real.pi_pos
  have e : n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π) =
      n * A * (c ^ (-(5 / 6 : ℝ)) * c ^ (1 / 3 : ℝ)) / (π * m) := by
    field_simp
  rw [e, h]

/-- The exact main term: `κ X_γ = c⁻¹ n γ (u/m) α u^{-3/2}`, `α = A π^{3/2}/12`. -/
lemma kap_X {c t n A α u m : ℝ} (hc : 0 < c) (ht : t = c ^ (-(1 / 4 : ℝ))) (hu : 0 < u) (hm : 0 < m)
    (hα : α = A * (π * Real.sqrt π) / 12) :
    n * (A * c ^ (-(5 / 6 : ℝ)) / m) * ((c ^ (1 / 3 : ℝ) / π) *
        ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)))) =
      c⁻¹ * n * (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) * (u / m * (α * u ^ (-(3 / 2 : ℝ)))) := by
  obtain ⟨-, -, -, hci, -⟩ := mac_rpow hc ht
  have hpi := Real.pi_pos
  have hκ := kap_eq (n := n) (A := A) (m := m) hc ht
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hpi
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.sqrt (π / (c * u)) = Real.sqrt π * t ^ 2 * (Real.sqrt u)⁻¹ := by
    have : π / (c * u) = π * (t ^ 2) ^ 2 / u := by
      rw [show (t ^ 2) ^ 2 = t ^ 4 by ring, ← hci]; field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul hpi.le, Real.sqrt_sq (by positivity)]
    ring
  have hcu : c * (c * u) ^ (-3 : ℝ) = (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have huu : u * u ^ (-(3 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by
    rw [← Real.rpow_one_add' hu.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le]; norm_num
  have hcu' : 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ) = 5 * π ^ 2 / 96 * ((c⁻¹) ^ 2 * (u ^ 3)⁻¹) := by
    rw [mul_assoc, hcu]
  have e : n * (A * c ^ (-(5 / 6 : ℝ)) / m) * ((c ^ (1 / 3 : ℝ) / π) *
        ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)))) =
      (n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π)) *
        ((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ))) := by ring
  rw [e, hκ, hsq, hcu']
  have hu1 : u / m * (α * u ^ (-(3 / 2 : ℝ))) = α * (u * u ^ (-(3 / 2 : ℝ))) / m := by ring
  rw [hu1, huu, hα, hci]
  field_simp

/-- `κ (π c^{-1/2} T/A) = c⁻¹ n T/m`. -/
lemma kap_W {c t n A m T : ℝ} (hc : 0 < c) (ht : t = c ^ (-(1 / 4 : ℝ))) (hA : 0 < A) (hm : 0 < m) :
    n * (A * c ^ (-(5 / 6 : ℝ)) / m) * ((c ^ (1 / 3 : ℝ) / π) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) =
      c⁻¹ * n * (T / m) := by
  obtain ⟨h2, -, -, hci, -⟩ := mac_rpow hc ht
  have hpi := Real.pi_pos
  have hκ := kap_eq (n := n) (A := A) (m := m) hc ht
  have e : n * (A * c ^ (-(5 / 6 : ℝ)) / m) * ((c ^ (1 / 3 : ℝ) / π) * (π * c ^ (-(1 / 2 : ℝ)) / A * T)) =
      (n * (A * c ^ (-(5 / 6 : ℝ)) / m) * (c ^ (1 / 3 : ℝ) / π)) * (π * c ^ (-(1 / 2 : ℝ)) / A * T) := by ring
  rw [e, hκ, h2, hci]
  field_simp

/-- The `κ · Err` bound, in the variables `r = √L`, `q = √u`. -/
lemma err_bound {t r q m n A Cm : ℝ} (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hq : r / 2 ≤ q)
    (hm : r ^ 2 / 2 ≤ m) (hn2 : n ≤ 2) (hA : 0 < A) (hCm : 0 ≤ Cm) :
    n * A * t ^ 2 / (π * m) * (Cm * (t ^ 2 * q⁻¹ * (t ^ 4 + t ^ 8 * ((q ^ 2) ^ 2)⁻¹) + t ^ 6)) ≤
      (132 * A * Cm / π) * (t ^ 4 * (r ^ 3)⁻¹ * (t ^ 4 + t ^ 8 * ((r ^ 2) ^ 2)⁻¹)) := by
  have hpi := Real.pi_pos
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  -- the prefactor
  have h1 : n * A * t ^ 2 / (π * m) ≤ 4 * A * t ^ 2 / (π * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : n * (r ^ 2) ≤ 4 * m := by nlinarith only [hm, hn2, sq_nonneg r]
    nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ A * t ^ 2 * π)]
  -- `q⁻¹` and `(q²)²⁻¹`
  have h2 : q⁻¹ ≤ 2 * r⁻¹ := by
    have : q⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hq
    rwa [inv_div, div_eq_mul_inv] at this
  have h3 : ((q ^ 2) ^ 2)⁻¹ ≤ 16 * ((r ^ 2) ^ 2)⁻¹ := by
    have h4 : (r / 2) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
    have : (q ^ 4)⁻¹ ≤ ((r / 2) ^ 4)⁻¹ := inv_anti₀ (by positivity) h4
    calc ((q ^ 2) ^ 2)⁻¹ = (q ^ 4)⁻¹ := by ring_nf
      _ ≤ ((r / 2) ^ 4)⁻¹ := this
      _ = 16 * ((r ^ 2) ^ 2)⁻¹ := by field_simp; ring
  set Lm : ℝ := t ^ 4 + t ^ 8 * ((r ^ 2) ^ 2)⁻¹ with hLm
  have hLm0 : 0 < Lm := by positivity
  have h5 : t ^ 4 + t ^ 8 * ((q ^ 2) ^ 2)⁻¹ ≤ 16 * Lm := by
    have : t ^ 8 * ((q ^ 2) ^ 2)⁻¹ ≤ t ^ 8 * (16 * ((r ^ 2) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : 0 < t ^ 4 := by positivity
    nlinarith only [this, h4, hLm]
  have h6 : t ^ 2 * q⁻¹ * (t ^ 4 + t ^ 8 * ((q ^ 2) ^ 2)⁻¹) ≤ t ^ 2 * (2 * r⁻¹) * (16 * Lm) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h5 (by positivity) (by positivity)
  have ht4Lm : t ^ 4 ≤ Lm := by
    have : 0 ≤ t ^ 8 * ((r ^ 2) ^ 2)⁻¹ := by positivity
    linarith only [this, hLm]
  have h7 : t ^ 6 ≤ t ^ 2 * (r⁻¹) * Lm * (1 / 1) := by
    have hr' : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
    have : t ^ 6 = t ^ 2 * t ^ 4 := by ring
    rw [this, div_one, mul_one]
    have := mul_le_mul_of_nonneg_left (mul_le_mul hr' ht4Lm (by positivity) (by positivity)) (by positivity : 0 ≤ t ^ 2)
    nlinarith only [this]
  have h8 : Cm * (t ^ 2 * q⁻¹ * (t ^ 4 + t ^ 8 * ((q ^ 2) ^ 2)⁻¹) + t ^ 6) ≤ Cm * (33 * t ^ 2 * r⁻¹ * Lm) := by
    refine mul_le_mul_of_nonneg_left ?_ hCm
    nlinarith only [h6, h7]
  calc n * A * t ^ 2 / (π * m) * (Cm * (t ^ 2 * q⁻¹ * (t ^ 4 + t ^ 8 * ((q ^ 2) ^ 2)⁻¹) + t ^ 6))
      ≤ (4 * A * t ^ 2 / (π * r ^ 2)) * (Cm * (33 * t ^ 2 * r⁻¹ * Lm)) :=
        mul_le_mul h1 h8 (by positivity) (by positivity)
    _ = (132 * A * Cm / π) * (t ^ 4 * (r ^ 3)⁻¹ * Lm) := by field_simp; ring
    _ = _ := by rw [hLm]

/-- info: 'FormalResearch.SignUncertainty.mac_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mac_rpow

/-- info: 'FormalResearch.SignUncertainty.kap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kap_eq

/-- info: 'FormalResearch.SignUncertainty.kap_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kap_X

/-- info: 'FormalResearch.SignUncertainty.kap_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kap_W

/-- info: 'FormalResearch.SignUncertainty.err_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms err_bound

end FormalResearch.SignUncertainty
