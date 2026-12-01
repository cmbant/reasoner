/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarCusp

/-!
# Far band `fct:warp-asymp` (4): the error arithmetic of the cusp estimate

With `z = c u`, `r = z^{-4/5}` and `L/2 ≤ u ≤ 2L`, `c, u ≥ 1`, the error of `cusp_halfline_estimate`

`Ke (2 (2r)^{1/2}) + Cs (A ((c L)^6)⁻¹ + ((c u)^6)⁻¹) r^{1/2-6}`,  `Ke = Ce (c (2r)³ + (2r)² + 2r/c)`,

is at most `(112 Ce + Cs (64 A + 2)) c^{-3/2} L⁻¹`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.SignUncertainty

private lemma rp_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) : (x * y) ^ a = x ^ a * y ^ a :=
  Real.mul_rpow hx hy

lemma farArith {c u L Ce Cs A : ℝ} (hc : 1 ≤ c) (hu : 1 ≤ u) (hL1 : 1 ≤ L) (hLu : L / 2 ≤ u) (huL : u ≤ 2 * L)
    (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hA : 0 ≤ A) :
    (Ce * (c * (2 * (c * u) ^ (-(4 / 5 : ℝ))) ^ 3 + (2 * (c * u) ^ (-(4 / 5 : ℝ))) ^ 2 +
        2 * (c * u) ^ (-(4 / 5 : ℝ)) / c)) * (2 * (2 * (c * u) ^ (-(4 / 5 : ℝ))) ^ (1 / 2 : ℝ)) +
      Cs * (A * ((c * L) ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) * ((c * u) ^ (-(4 / 5 : ℝ))) ^ (1 / 2 - (6 : ℝ)) ≤
    (112 * Ce + Cs * (64 * A + 2)) * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by
  have hc0 : 0 < c := by linarith
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hz0 : 0 < c * u := mul_pos hc0 hu0
  set r : ℝ := (c * u) ^ (-(4 / 5 : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hz0 _
  have hrpow : ∀ s : ℝ, r ^ s = c ^ (-(4 / 5) * s) * u ^ (-(4 / 5) * s) := by
    intro s
    rw [hr, ← Real.rpow_mul hz0.le, rp_mul hc0.le hu0.le]
  have hcm : ∀ a b : ℝ, a ≤ b → c ^ a ≤ c ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le hc hab
  have hum : ∀ a b : ℝ, a ≤ b → u ^ a ≤ u ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le hu hab
  have hcp : ∀ a : ℝ, 0 < c ^ a := fun a => Real.rpow_pos_of_pos hc0 a
  have hup : ∀ a : ℝ, 0 < u ^ a := fun a => Real.rpow_pos_of_pos hu0 a
  have huinv : u ^ (-(1 : ℝ)) ≤ 2 * L⁻¹ := by
    rw [Real.rpow_neg_one]
    have h1 : L⁻¹ * 2⁻¹ ≤ u⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ hu0 (by linarith)
    have h2 : u⁻¹ ≤ 2 * L⁻¹ := by
      rw [inv_eq_one_div, div_le_iff₀ hu0]
      have : L⁻¹ * L = 1 := inv_mul_cancel₀ hL0.ne'
      nlinarith [inv_pos.mpr hL0, this]
    exact h2
  have key : ∀ a b : ℝ, a ≤ -(3 / 2) → b ≤ -1 → c ^ a * u ^ b ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := fun a b ha hb =>
    mul_le_mul (hcm _ _ ha) ((hum _ _ hb).trans huinv) (hup _).le (hcp _).le
  have hX0 : 0 ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := by positivity
  -- the five pieces
  have t1 : c * (r ^ 3 * r ^ (1 / 2 : ℝ)) ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := by
    have e : r ^ 3 * r ^ (1 / 2 : ℝ) = r ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; norm_num
    rw [e, hrpow, ← mul_assoc, show c * c ^ (-(4 / 5) * (7 / 2 : ℝ)) = c ^ (1 + -(4 / 5) * (7 / 2 : ℝ)) by
      rw [Real.rpow_add hc0, Real.rpow_one]]
    exact key _ _ (by norm_num) (by norm_num)
  have t2 : r ^ 2 * r ^ (1 / 2 : ℝ) ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := by
    have e : r ^ 2 * r ^ (1 / 2 : ℝ) = r ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; norm_num
    rw [e, hrpow]
    exact key _ _ (by norm_num) (by norm_num)
  have t3 : r * r ^ (1 / 2 : ℝ) / c ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := by
    have e : r * r ^ (1 / 2 : ℝ) = r ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hr0.le (by norm_num)]; norm_num
    rw [e, hrpow, div_eq_mul_inv, ← Real.rpow_neg_one, mul_comm, ← mul_assoc,
      show c ^ (-1 : ℝ) * c ^ (-(4 / 5) * (3 / 2 : ℝ)) = c ^ (-1 + -(4 / 5) * (3 / 2 : ℝ)) by rw [Real.rpow_add hc0]]
    exact key _ _ (by norm_num) (by norm_num)
  have t5 : ((c * u) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := by
    have e6 : ((c * u) ^ 6)⁻¹ = (c * u) ^ (-(6 : ℝ)) := by
      rw [Real.rpow_neg hz0.le, ← Real.rpow_natCast]; norm_num
    rw [e6, hrpow, rp_mul hc0.le hu0.le, mul_mul_mul_comm, ← Real.rpow_add hc0, ← Real.rpow_add hu0]
    exact key _ _ (by norm_num) (by norm_num)
  have t4 : ((c * L) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) ≤ 32 * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹)) := by
    have e6 : ((c * L) ^ 6)⁻¹ = c ^ (-(6 : ℝ)) * L ^ (-(6 : ℝ)) := by
      rw [← rp_mul hc0.le hL0.le, Real.rpow_neg (mul_pos hc0 hL0).le, ← Real.rpow_natCast]; norm_num
    rw [e6, hrpow, mul_mul_mul_comm, ← Real.rpow_add hc0]
    have hu22 : u ^ (-(4 / 5) * (1 / 2 - (6 : ℝ))) ≤ 32 * L ^ (22 / 5 : ℝ) := by
      have h1 : u ^ (22 / 5 : ℝ) ≤ (2 * L) ^ (22 / 5 : ℝ) := Real.rpow_le_rpow hu0.le huL (by norm_num)
      rw [rp_mul (by norm_num) hL0.le] at h1
      have h2 : (2 : ℝ) ^ (22 / 5 : ℝ) ≤ 32 := by
        calc (2 : ℝ) ^ (22 / 5 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 32 := by norm_num
      have : -(4 / 5) * (1 / 2 - (6 : ℝ)) = 22 / 5 := by norm_num
      rw [this]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL0.le _))
    have hLL : L ^ (-(6 : ℝ)) * L ^ (22 / 5 : ℝ) ≤ L ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hcc : c ^ (-(6 : ℝ) + -(4 / 5) * (1 / 2 - (6 : ℝ))) ≤ c ^ (-(3 / 2 : ℝ)) := hcm _ _ (by norm_num)
    calc c ^ (-(6 : ℝ) + -(4 / 5) * (1 / 2 - (6 : ℝ))) * (L ^ (-(6 : ℝ)) * u ^ (-(4 / 5) * (1 / 2 - (6 : ℝ)))) ≤
          c ^ (-(3 / 2 : ℝ)) * (L ^ (-(6 : ℝ)) * (32 * L ^ (22 / 5 : ℝ))) :=
          mul_le_mul hcc (mul_le_mul_of_nonneg_left hu22 (Real.rpow_nonneg hL0.le _)) (by positivity) (hcp _).le
      _ = 32 * (c ^ (-(3 / 2 : ℝ)) * (L ^ (-(6 : ℝ)) * L ^ (22 / 5 : ℝ))) := by ring
      _ ≤ 32 * (c ^ (-(3 / 2 : ℝ)) * L ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL (hcp _).le) (by norm_num)
      _ ≤ 32 * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹)) := by
          rw [Real.rpow_neg_one]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (hcp _).le
          have : 0 ≤ L⁻¹ := inv_nonneg.mpr hL0.le
          linarith
  -- assemble: `(2r)^{1/2} ≤ 2 r^{1/2}`
  have h2r : (2 * r) ^ (1 / 2 : ℝ) ≤ 2 * r ^ (1 / 2 : ℝ) := by
    rw [rp_mul (by norm_num) hr0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hrh : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
  have hT1 : (Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) * (2 * (2 * r) ^ (1 / 2 : ℝ)) ≤
      Ce * (32 * (c * (r ^ 3 * r ^ (1 / 2 : ℝ))) + 16 * (r ^ 2 * r ^ (1 / 2 : ℝ)) + 8 * (r * r ^ (1 / 2 : ℝ) / c)) := by
    have hb : 0 ≤ c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c := by positivity
    calc (Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) * (2 * (2 * r) ^ (1 / 2 : ℝ)) ≤
          (Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) * (2 * (2 * r ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCe hb)
      _ = Ce * (32 * (c * (r ^ 3 * r ^ (1 / 2 : ℝ))) + 16 * (r ^ 2 * r ^ (1 / 2 : ℝ)) +
            8 * (r * r ^ (1 / 2 : ℝ) / c)) := by ring
  have hT2 : Cs * (A * ((c * L) ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) ≤
      Cs * (A * (32 * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹))) + c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹)) := by
    have : Cs * (A * ((c * L) ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) =
        Cs * (A * (((c * L) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ))) + ((c * u) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left t4 hA) t5) hCs
  have hfin1 : Ce * (32 * (c * (r ^ 3 * r ^ (1 / 2 : ℝ))) + 16 * (r ^ 2 * r ^ (1 / 2 : ℝ)) +
      8 * (r * r ^ (1 / 2 : ℝ) / c)) ≤ Ce * (56 * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹))) :=
    mul_le_mul_of_nonneg_left (by linarith only [t1, t2, t3]) hCe
  calc _ ≤ Ce * (56 * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹))) +
        Cs * (A * (32 * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹))) + c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹)) :=
        add_le_add (hT1.trans hfin1) hT2
    _ = (112 * Ce + Cs * (64 * A + 2)) * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by ring


/-- `e^{-T} ≤ 4 · 32! · c^{-3/2} L⁻¹` for `T = e^{L/4}`, `L ≥ 1`, `L ≥ (log c)/4`, `c ≥ 1`. -/
lemma farTailArith {c L : ℝ} (hc : 1 ≤ c) (hL1 : 1 ≤ L) (hL : 1 / 4 * Real.log c ≤ L) :
    Real.exp (-Real.exp (L / 4)) ≤ 4 * (Nat.factorial 32 : ℝ) * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by
  have hc0 : 0 < c := by linarith
  have hL0 : 0 < L := by linarith
  set T := Real.exp (L / 4) with hT
  have hT0 : 0 < T := Real.exp_pos _
  have hT1 : 1 ≤ T := Real.one_le_exp (by linarith)
  have hLT : L ≤ 4 * T := by
    have h1 : L / 4 ≤ T := by
      have := Real.add_one_le_exp (L / 4); linarith
    linarith
  have hexp : T ^ 32 / (Nat.factorial 32 : ℝ) ≤ Real.exp T := Real.pow_div_factorial_le_exp T hT0.le 32
  have hcT : c ^ (1 / 16 : ℝ) ≤ T := by
    rw [hT, Real.rpow_def_of_pos hc0]
    apply Real.exp_le_exp.mpr
    linarith
  have hT31 : c ^ (3 / 2 : ℝ) ≤ T ^ 31 := by
    calc c ^ (3 / 2 : ℝ) ≤ c ^ (31 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
      _ = (c ^ (1 / 16 : ℝ)) ^ 31 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      _ ≤ T ^ 31 := pow_le_pow_left₀ (Real.rpow_nonneg hc0.le _) hcT 31
  have hf0 : (0 : ℝ) < Nat.factorial 32 := by positivity
  -- `e^{-T} L ≤ 4 · 32! · T^{-31} ≤ 4 · 32! · c^{-3/2}`
  have hinv : Real.exp (-T) ≤ (Nat.factorial 32 : ℝ) / T ^ 32 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ hf0] at hexp
    linarith
  have h1 : Real.exp (-T) * L ≤ 4 * (Nat.factorial 32 : ℝ) * (c ^ (-(3 / 2 : ℝ))) := by
    calc Real.exp (-T) * L ≤ ((Nat.factorial 32 : ℝ) / T ^ 32) * (4 * T) :=
          mul_le_mul hinv hLT hL0.le (by positivity)
      _ = 4 * (Nat.factorial 32 : ℝ) / T ^ 31 := by field_simp
      _ ≤ 4 * (Nat.factorial 32 : ℝ) / c ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hc0 _) hT31
      _ = 4 * (Nat.factorial 32 : ℝ) * c ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hc0.le, div_eq_mul_inv]
  have hLi : 0 ≤ L⁻¹ := inv_nonneg.mpr hL0.le
  calc Real.exp (-T) = Real.exp (-T) * L * L⁻¹ := by field_simp
    _ ≤ 4 * (Nat.factorial 32 : ℝ) * (c ^ (-(3 / 2 : ℝ))) * L⁻¹ := mul_le_mul_of_nonneg_right h1 hLi
    _ = 4 * (Nat.factorial 32 : ℝ) * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by ring

end FormalResearch.SignUncertainty
