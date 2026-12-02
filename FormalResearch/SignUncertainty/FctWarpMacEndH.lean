/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndG
public import FormalResearch.SignUncertainty.FctWarpMacEndI
public import FormalResearch.SignUncertainty.FctWarpFarCuspGen

/-!
# Macroscopic band `fct:warp-asymp` (3), `u < 1`: the endpoint-zone exponent arithmetic

For `c ≥ 1` and `2 c^{-1/2} ≤ u` (the macroscopic band starts at `u ≈ 2.05 c^{-1/2}`), with the endpoint radius `r = c^{-4/5} u^{-7/10}`
(`= (cu)^{-1} μ^{1/5}`, `μ = c u^{3/2}`), every monomial `c^α u^β r^x` with `β ≤ 7x/10` is bounded by `c^{α - 4x/5 - (β - 7x/10)/2}`
(`zone_gen`).  This gives the five endpoint error terms and the shoulder remainder of `macEnd_cut_estimate` the size `c^{-1} (cu)^{-1/2}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- `u^b ≤ 2^{-b} c^{-b/2}` for `b ≤ 0`, `c ≥ 1`, `u ≥ c^{-1/2}/2`. -/
lemma upow_le {c u : ℝ} (hc : 1 ≤ c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) {b : ℝ} (hb : b ≤ 0) :
    u ^ b ≤ 2 ^ (-b) * c ^ (-b / 2) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hp : 0 < c ^ (-(1 / 2 : ℝ)) / 2 := by positivity
  calc u ^ b ≤ (c ^ (-(1 / 2 : ℝ)) / 2) ^ b := Real.rpow_le_rpow_of_nonpos hp hu hb
    _ = 2 ^ (-b) * c ^ (-b / 2) := by
        rw [Real.div_rpow (Real.rpow_nonneg hc0.le _) (by norm_num), ← Real.rpow_mul hc0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [div_eq_mul_inv, mul_comm]; congr 2; ring

/-- **Zone monomials.**  For `β ≤ 7x/10`: `c^α u^β (c^{-4/5} u^{-7/10})^x ≤ 2^{7x/10-β} c^{α - 4x/5 - (β - 7x/10)/2}` (`u ≥ c^{-1/2}/2`). -/
lemma zone_gen {c u : ℝ} (hc : 1 ≤ c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) {α β x : ℝ} (hβ : β - 7 * x / 10 ≤ 0) :
    c ^ α * u ^ β * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x ≤
      2 ^ (7 * x / 10 - β) * c ^ (α - 4 * x / 5 - (β - 7 * x / 10) / 2) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have e : (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x = c ^ (-(4 / 5) * x) * u ^ (-(7 / 10) * x) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hu0.le _), ← Real.rpow_mul hc0.le,
      ← Real.rpow_mul hu0.le]
  have e2 : c ^ α * u ^ β * (c ^ (-(4 / 5) * x) * u ^ (-(7 / 10) * x)) =
      c ^ (α + -(4 / 5) * x) * u ^ (β + -(7 / 10) * x) := by
    rw [Real.rpow_add hc0, Real.rpow_add hu0]; ring
  rw [e, e2]
  have h1 := upow_le hc hu (b := β + -(7 / 10) * x) (by linarith only [hβ])
  calc c ^ (α + -(4 / 5) * x) * u ^ (β + -(7 / 10) * x) ≤
        c ^ (α + -(4 / 5) * x) * (2 ^ (-(β + -(7 / 10) * x)) * c ^ (-(β + -(7 / 10) * x) / 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc0.le _)
    _ = 2 ^ (-(β + -(7 / 10) * x)) * c ^ (α + -(4 / 5) * x + -(β + -(7 / 10) * x) / 2) := by
        rw [Real.rpow_add hc0 (α + -(4 / 5) * x) (-(β + -(7 / 10) * x) / 2)]; ring
    _ = _ := by congr 2 <;> ring

/-- One endpoint-zone term: `c^α R^x (cu)^{1/2} ≤ 131072 c⁻¹` for `R = 2 c^{-4/5} u^{-7/10}`. -/
lemma zone_term {c u : ℝ} (hc : 1 ≤ c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) {α x : ℝ} (hx : 5 / 7 ≤ x) (hx10 : x ≤ 10)
    (hE : α - 9 * x / 20 + 1 / 4 ≤ -1) :
    c ^ α * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ x * (c * u) ^ (1 / 2 : ℝ) ≤ 131072 * c⁻¹ := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have h2x : (2 : ℝ) ^ x ≤ 1024 := by
    calc (2 : ℝ) ^ x ≤ 2 ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx10
      _ = 1024 := by norm_num
  have e : c ^ α * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ x * (c * u) ^ (1 / 2 : ℝ) =
      2 ^ x * (c ^ (α + 1 / 2) * u ^ (1 / 2 : ℝ) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hc0.le hu0.le, Real.rpow_add hc0]
    ring
  rw [e]
  have hz := zone_gen hc hu (α := α + 1 / 2) (β := 1 / 2) (x := x) (by linarith only [hx])
  have hexp : 2 ^ (7 * x / 10 - 1 / 2) * c ^ (α + 1 / 2 - 4 * x / 5 - (1 / 2 - 7 * x / 10) / 2) ≤ 128 * c⁻¹ := by
    have h1 : c ^ (α + 1 / 2 - 4 * x / 5 - (1 / 2 - 7 * x / 10) / 2) ≤ c⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hc (by linarith only [hE])
    have h2 : (2 : ℝ) ^ (7 * x / 10 - 1 / 2) ≤ 128 := by
      calc (2 : ℝ) ^ (7 * x / 10 - 1 / 2) ≤ 2 ^ (7 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx10])
        _ = 128 := by norm_num
    exact mul_le_mul h2 h1 (Real.rpow_nonneg hc0.le _) (by norm_num) |>.trans_eq (by ring)
  calc 2 ^ x * (c ^ (α + 1 / 2) * u ^ (1 / 2 : ℝ) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x)
      ≤ 131072 * c⁻¹ := by
        have hnn : 0 ≤ c ^ (α + 1 / 2) * u ^ (1 / 2 : ℝ) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x := by positivity
        calc 2 ^ x * (c ^ (α + 1 / 2) * u ^ (1 / 2 : ℝ) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x)
            ≤ 1024 * (c ^ (α + 1 / 2) * u ^ (1 / 2 : ℝ) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ x) :=
              mul_le_mul_of_nonneg_right h2x hnn
          _ ≤ 1024 * (128 * c⁻¹) := mul_le_mul_of_nonneg_left (hz.trans hexp) (by norm_num)
          _ = 131072 * c⁻¹ := by ring
    _ = _ := rfl

/-- **The endpoint-zone error** `Ke · 2 (2r)^{1/2} ≲ (1+K₄) c⁻¹ (cu)^{-1/2}` for the bracket of `macEnd_pointwise` at `τ = 2r`. -/
lemma endzone_bound {c u K4 Cp : ℝ} (hc : 1 ≤ c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) (hK4 : 0 ≤ K4) (hCp : 0 ≤ Cp) :
    Cp * ((1 + K4) * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ 3 +
        c * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ 5 + c ^ 3 * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ 9 +
        (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) / c +
        c ^ (-(1 / 4 : ℝ)) * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ 2) *
      (2 * (2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)))) ^ (1 / 2 : ℝ)) * (c * u) ^ (1 / 2 : ℝ) ≤
      1310720 * Cp * (1 + K4) * c⁻¹ := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  set R : ℝ := 2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) with hRdef
  have hR : 0 < R := by positivity
  set y2 : ℝ := (c * u) ^ (1 / 2 : ℝ) with hy2
  have hy20 : 0 ≤ y2 := by positivity
  have hp : ∀ m : ℕ, R ^ m * R ^ (1 / 2 : ℝ) = R ^ ((m : ℝ) + 1 / 2) := fun m => by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
  have t1 := zone_term hc hu (α := 0) (x := 7 / 2) (by norm_num) (by norm_num) (by norm_num)
  have t2 := zone_term hc hu (α := 1) (x := 11 / 2) (by norm_num) (by norm_num) (by norm_num)
  have t3 := zone_term hc hu (α := 3) (x := 19 / 2) (by norm_num) (by norm_num) (by norm_num)
  have t4 := zone_term hc hu (α := -1) (x := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have t5 := zone_term hc hu (α := -(1 / 4)) (x := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [← hRdef, ← hy2] at t1 t2 t3 t4 t5
  rw [Real.rpow_zero, one_mul] at t1
  rw [Real.rpow_one] at t2
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at t3
  rw [Real.rpow_neg_one] at t4
  have e1 : R ^ 3 * R ^ (1 / 2 : ℝ) = R ^ (7 / 2 : ℝ) := by rw [hp 3]; norm_num
  have e2 : R ^ 5 * R ^ (1 / 2 : ℝ) = R ^ (11 / 2 : ℝ) := by rw [hp 5]; norm_num
  have e3 : R ^ 9 * R ^ (1 / 2 : ℝ) = R ^ (19 / 2 : ℝ) := by rw [hp 9]; norm_num
  have e4 : R ^ 2 * R ^ (1 / 2 : ℝ) = R ^ (5 / 2 : ℝ) := by rw [hp 2]; norm_num
  have e5 : R / c * R ^ (1 / 2 : ℝ) = c⁻¹ * R ^ (3 / 2 : ℝ) := by
    have : R ^ (3 / 2 : ℝ) = R * R ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR, Real.rpow_one]
    rw [this]; ring
  have hK : 0 ≤ 1 + K4 := by linarith only [hK4]
  have a1 : (1 + K4) * (R ^ 3 * R ^ (1 / 2 : ℝ) * y2) ≤ (1 + K4) * (131072 * c⁻¹) := by
    rw [e1]; exact mul_le_mul_of_nonneg_left t1 hK
  have a2 : c * (R ^ 5 * R ^ (1 / 2 : ℝ) * y2) ≤ 131072 * c⁻¹ := by rw [e2]; linarith only [t2]
  have a3 : c ^ 3 * (R ^ 9 * R ^ (1 / 2 : ℝ) * y2) ≤ 131072 * c⁻¹ := by rw [e3]; linarith only [t3]
  have a4 : c⁻¹ * (R ^ (3 / 2 : ℝ) * y2) ≤ 131072 * c⁻¹ := by linarith only [t4]
  have a5 : c ^ (-(1 / 4 : ℝ)) * (R ^ 2 * R ^ (1 / 2 : ℝ) * y2) ≤ 131072 * c⁻¹ := by rw [e4]; linarith only [t5]
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have lhs : Cp * ((1 + K4) * R ^ 3 + c * R ^ 5 + c ^ 3 * R ^ 9 + R / c + c ^ (-(1 / 4 : ℝ)) * R ^ 2) *
        (2 * R ^ (1 / 2 : ℝ)) * y2 =
      2 * Cp * ((1 + K4) * (R ^ 3 * R ^ (1 / 2 : ℝ) * y2) + c * (R ^ 5 * R ^ (1 / 2 : ℝ) * y2) +
        c ^ 3 * (R ^ 9 * R ^ (1 / 2 : ℝ) * y2) + (R / c * R ^ (1 / 2 : ℝ) * y2) +
        c ^ (-(1 / 4 : ℝ)) * (R ^ 2 * R ^ (1 / 2 : ℝ) * y2)) := by ring
  rw [lhs, e5]
  have a4' : c⁻¹ * R ^ (3 / 2 : ℝ) * y2 ≤ 131072 * c⁻¹ := by rw [mul_assoc]; exact a4
  have hsum : (1 + K4) * (R ^ 3 * R ^ (1 / 2 : ℝ) * y2) + c * (R ^ 5 * R ^ (1 / 2 : ℝ) * y2) +
        c ^ 3 * (R ^ 9 * R ^ (1 / 2 : ℝ) * y2) + c⁻¹ * R ^ (3 / 2 : ℝ) * y2 +
        c ^ (-(1 / 4 : ℝ)) * (R ^ 2 * R ^ (1 / 2 : ℝ) * y2) ≤ 5 * ((1 + K4) * (131072 * c⁻¹)) := by
    have h1K : 1 ≤ 1 + K4 := by linarith only [hK4]
    have : 131072 * c⁻¹ ≤ (1 + K4) * (131072 * c⁻¹) := by nlinarith only [h1K, hci]
    linarith only [a1, a2, a3, a4', a5, this]
  have h2Cp : 0 ≤ 2 * Cp := by linarith only [hCp]
  calc 2 * Cp * _ ≤ 2 * Cp * (5 * ((1 + K4) * (131072 * c⁻¹))) := mul_le_mul_of_nonneg_left hsum h2Cp
    _ = 1310720 * Cp * (1 + K4) * c⁻¹ := by ring

/-- **The shoulder remainder** `(1+c²) (cu)^{-81} r^{1/2-81} ≲ c⁻¹ (cu)^{-1/2}`. -/
lemma ibp_bound {c u : ℝ} (hc : 1 ≤ c) (hu : c ^ (-(1 / 2 : ℝ)) / 2 ≤ u) :
    ((c * u) ^ 81)⁻¹ * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) * (1 + c ^ 2) *
      (c * u) ^ (1 / 2 : ℝ) ≤ 67108864 * c⁻¹ := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have e1 : ((c * u) ^ 81)⁻¹ = c ^ (-(81 : ℝ)) * u ^ (-(81 : ℝ)) := by
    rw [mul_pow, mul_inv, Real.rpow_neg hc0.le, Real.rpow_neg hu0.le,
      show (81 : ℝ) = ((81 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have e2 : (1 + c ^ 2) ≤ 2 * c ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith only [hc]
  have e3 : (c * u) ^ (1 / 2 : ℝ) = c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := Real.mul_rpow hc0.le hu0.le
  have hz := zone_gen hc hu (α := -(81 : ℝ) + 2 + 1 / 2) (β := -(81 : ℝ) + 1 / 2)
    (x := (1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) (by norm_num)
  have hexp : 2 ^ (7 * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) / 10 - (-(81 : ℝ) + 1 / 2)) *
      c ^ (-(81 : ℝ) + 2 + 1 / 2 - 4 * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) / 5 -
        (-(81 : ℝ) + 1 / 2 - 7 * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) / 10) / 2) ≤ 2 ^ (25 : ℝ) * c⁻¹ := by
    have h1 : c ^ (-(81 : ℝ) + 2 + 1 / 2 - 4 * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) / 5 -
        (-(81 : ℝ) + 1 / 2 - 7 * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) / 10) / 2) ≤ c⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
    have h2 : (2 : ℝ) ^ (7 * ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) / 10 - (-(81 : ℝ) + 1 / 2)) ≤ 2 ^ (25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact mul_le_mul h2 h1 (Real.rpow_nonneg hc0.le _) (by positivity)
  have hpos : 0 ≤ c ^ (-(81 : ℝ) + 2 + 1 / 2) * u ^ (-(81 : ℝ) + 1 / 2) *
      (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) := by positivity
  have e4 : c ^ (-(81 : ℝ) + 2 + 1 / 2) * u ^ (-(81 : ℝ) + 1 / 2) =
      c ^ (-(81 : ℝ)) * u ^ (-(81 : ℝ)) * c ^ (2 : ℝ) * (c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by
    rw [show -(81 : ℝ) + 2 + 1 / 2 = -(81 : ℝ) + 2 + 1 / 2 from rfl, Real.rpow_add hc0, Real.rpow_add hc0,
      Real.rpow_add hu0]
    ring
  rw [e1, e3]
  have hR0 : 0 ≤ (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) := by positivity
  calc c ^ (-(81 : ℝ)) * u ^ (-(81 : ℝ)) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) *
        (1 + c ^ 2) * (c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ))
      ≤ c ^ (-(81 : ℝ)) * u ^ (-(81 : ℝ)) * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ)) *
        (2 * c ^ (2 : ℝ)) * (c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = 2 * (c ^ (-(81 : ℝ) + 2 + 1 / 2) * u ^ (-(81 : ℝ) + 1 / 2) *
          (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) ^ ((1 / 2 : ℝ) - ((81 : ℕ) : ℝ))) := by rw [e4]; ring
    _ ≤ 67108864 * c⁻¹ := by
        have := hz.trans hexp
        have e25 : (2 : ℝ) * 2 ^ (25 : ℝ) = 67108864 := by
          rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        nlinarith only [this, e25, inv_nonneg.mpr hc0.le]

/-- info: 'FormalResearch.SignUncertainty.ibp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ibp_bound

end FormalResearch.SignUncertainty
