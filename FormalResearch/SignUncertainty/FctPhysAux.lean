/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Elementary size calculus for the physical positivity bands

* `eventually_const_mul_rpow_le`: `K c^{-η} ≤ δ` eventually;
* `Lpow_le`, `err_le_Phi`: on `L ≤ 2.468 c^{-1/2}` a monomial error `K c^a L^b` is `≤ K' c^{a'} · (c^{-7/3} L^{-3/2})`;
* `young_absorb`: Young's inequality in the form used for the weighted AM-GM step of `fct:physical-positive` (ii).

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.SignUncertainty

/-- `K c^{-η} ≤ δ` for large `c` (`η, δ > 0`). -/
lemma eventually_const_mul_rpow_le (K : ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ c : ℝ in atTop, K * c ^ (-η) ≤ δ := by
  have ht := (tendsto_rpow_neg_atTop hη).const_mul K
  rw [mul_zero] at ht
  exact ht.eventually (Iic_mem_nhds hδ)

/-- Power bound for `L ≤ 2.468 c^{-1/2}`. -/
lemma Lpow_le {c L s : ℝ} (hc : 0 < c) (hL0 : 0 < L) (hLub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)))
    (hs : 0 ≤ s) : L ^ s ≤ (2.468 : ℝ) ^ s * c ^ (-(s / 2)) := by
  calc L ^ s ≤ (2.468 * c ^ (-(1 / 2 : ℝ))) ^ s := Real.rpow_le_rpow hL0.le hLub hs
    _ = (2.468 : ℝ) ^ s * c ^ (-(s / 2)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hc.le]
        congr 2; ring

/-- A monomial error `K c^a L^b` against the scale `Φ = c^{-7/3} L^{-3/2}`. -/
lemma err_le_Phi {K a b c L : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b + 3 / 2) (hc : 0 < c) (hL0 : 0 < L)
    (hLub : L ≤ 2.468 * c ^ (-(1 / 2 : ℝ))) :
    K * c ^ a * L ^ b ≤
      (K * (2.468 : ℝ) ^ (b + 3 / 2) * c ^ (a + 7 / 3 - (b + 3 / 2) / 2)) * (c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
  have h1 := Lpow_le hc hL0 hLub hb
  have e1 : L ^ b = L ^ (b + 3 / 2) * L ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have e2 : c ^ a = c ^ (a + 7 / 3) * c ^ (-(7 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have e3 : c ^ (a + 7 / 3 - (b + 3 / 2) / 2) = c ^ (a + 7 / 3) * c ^ (-((b + 3 / 2) / 2)) := by
    rw [← Real.rpow_add hc]; congr 1
  rw [e3, e1, e2]
  have h2 : K * c ^ (a + 7 / 3) * L ^ (b + 3 / 2) ≤
      K * c ^ (a + 7 / 3) * ((2.468 : ℝ) ^ (b + 3 / 2) * c ^ (-((b + 3 / 2) / 2))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpos : 0 ≤ c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by positivity
  calc K * (c ^ (a + 7 / 3) * c ^ (-(7 / 3 : ℝ))) * (L ^ (b + 3 / 2) * L ^ (-(3 / 2 : ℝ)))
      = (K * c ^ (a + 7 / 3) * L ^ (b + 3 / 2)) * (c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ (K * c ^ (a + 7 / 3) * ((2.468 : ℝ) ^ (b + 3 / 2) * c ^ (-((b + 3 / 2) / 2)))) *
          (c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_right h2 hpos
    _ = _ := by ring

/-- Eventually, a monomial error `K c^a L^b` (with `a + 7/3 - (b + 3/2)/2 = -η < 0`) is at most `δ₀ · c^{-7/3} L^{-3/2}`
on every `0 < L ≤ 2.468 c^{-1/2}`. -/
lemma err_small {K a b η δ₀ : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b + 3 / 2) (hexp : a + 7 / 3 - (b + 3 / 2) / 2 = -η)
    (hη : 0 < η) (hδ : 0 < δ₀) :
    ∀ᶠ c : ℝ in atTop, 1 ≤ c ∧ ∀ {L : ℝ}, 0 < L → L ≤ 2.468 * c ^ (-(1 / 2 : ℝ)) →
      K * c ^ a * L ^ b ≤ δ₀ * (c ^ (-(7 / 3 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le (K * (2.468 : ℝ) ^ (b + 3 / 2)) hη hδ] with c hc1 hsmall
  refine ⟨hc1, fun {L} hL0 hLub => ?_⟩
  have hc0 : 0 < c := by linarith only [hc1]
  refine (err_le_Phi hK hb hc0 hL0 hLub).trans ?_
  rw [hexp]
  exact mul_le_mul_of_nonneg_right hsmall (by positivity)

/-- Young's inequality `4 X³ r ≤ 3 X⁴ + r⁴`. -/
lemma young_4_1 {X r : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) : 4 * X ^ 3 * r ≤ 3 * X ^ 4 + r ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (X - r)) (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg X))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hX hr))) (sq_nonneg r))]

/-- Absorption: for `A, B, C ≥ 0`, `q, m > 0`, a large `K₀` gives
`A t³ r + B t² r² + C t⁴ ≤ (q K₀ / 2) t⁴ + m r⁴` for all `t, r ≥ 0`. -/
lemma young_absorb {A B C q m : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C) (hq : 0 < q) (hm : 0 < m) :
    ∃ K0min : ℝ, 1 ≤ K0min ∧ ∀ {K0 t r : ℝ}, K0min ≤ K0 → 0 ≤ t → 0 ≤ r →
      A * t ^ 3 * r + B * t ^ 2 * r ^ 2 + C * t ^ 4 ≤ q * K0 / 2 * t ^ 4 + m * r ^ 4 := by
  set σ : ℝ := 1 + 2 * (A + B) / m with hσ
  have hσ1 : 1 ≤ σ := by have : 0 ≤ 2 * (A + B) / m := by positivity
                         linarith only [this]
  have hσ0 : 0 < σ := by linarith only [hσ1]
  refine ⟨max 1 (2 / q * ((3 / 4) * A * σ + (1 / 2) * B * σ + C)), le_max_left _ _, fun {K0 t r} hK0 ht hr => ?_⟩
  have hK0' : 2 / q * ((3 / 4) * A * σ + (1 / 2) * B * σ + C) ≤ K0 := (le_max_right _ _).trans hK0
  have hcoef : (3 / 4) * A * σ + (1 / 2) * B * σ + C ≤ q * K0 / 2 := by
    have := mul_le_mul_of_nonneg_left hK0' (by positivity : 0 ≤ q / 2)
    have e : q / 2 * (2 / q * ((3 / 4) * A * σ + (1 / 2) * B * σ + C)) =
        (3 / 4) * A * σ + (1 / 2) * B * σ + C := by field_simp
    rw [e] at this; linarith only [this]
  -- two Young inequalities
  have y1 : t ^ 3 * r ≤ (3 / 4) * σ * t ^ 4 + (1 / 4) * σ⁻¹ ^ 3 * r ^ 4 := by
    have h := young_4_1 (mul_nonneg hσ0.le ht) hr
    have hi : 0 < σ⁻¹ ^ 3 := by positivity
    have h2 : 4 * (σ * t) ^ 3 * r ≤ 3 * (σ * t) ^ 4 + r ^ 4 := h
    have h3 : 4 * σ ^ 3 * (t ^ 3 * r) ≤ 3 * σ ^ 4 * t ^ 4 + r ^ 4 := by nlinarith only [h2]
    have hs3 : 0 < σ ^ 3 := by positivity
    have : t ^ 3 * r ≤ (3 * σ ^ 4 * t ^ 4 + r ^ 4) / (4 * σ ^ 3) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h3]
    calc t ^ 3 * r ≤ (3 * σ ^ 4 * t ^ 4 + r ^ 4) / (4 * σ ^ 3) := this
      _ = (3 / 4) * σ * t ^ 4 + (1 / 4) * σ⁻¹ ^ 3 * r ^ 4 := by field_simp
  have y2 : t ^ 2 * r ^ 2 ≤ (1 / 2) * σ * t ^ 4 + (1 / 2) * σ⁻¹ * r ^ 4 := by
    have : 0 ≤ (σ * t ^ 2 - r ^ 2) ^ 2 := sq_nonneg _
    have h3 : 2 * σ * (t ^ 2 * r ^ 2) ≤ σ ^ 2 * t ^ 4 + r ^ 4 := by nlinarith only [this]
    have : t ^ 2 * r ^ 2 ≤ (σ ^ 2 * t ^ 4 + r ^ 4) / (2 * σ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h3]
    calc t ^ 2 * r ^ 2 ≤ (σ ^ 2 * t ^ 4 + r ^ 4) / (2 * σ) := this
      _ = (1 / 2) * σ * t ^ 4 + (1 / 2) * σ⁻¹ * r ^ 4 := by field_simp
  have hσi : σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hσ1
  have hσi3 : σ⁻¹ ^ 3 ≤ σ⁻¹ := by
    have h0 : 0 ≤ σ⁻¹ := by positivity
    calc σ⁻¹ ^ 3 = σ⁻¹ * σ⁻¹ ^ 2 := by ring
      _ ≤ σ⁻¹ * 1 := by gcongr; exact pow_le_one₀ h0 hσi
      _ = σ⁻¹ := mul_one _
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hAB : (1 / 4 * A * σ⁻¹ ^ 3 + 1 / 2 * B * σ⁻¹) ≤ m := by
    have hAB1 : (A + B) * σ⁻¹ ≤ m / 2 := by
      have : (A + B) ≤ m / 2 * σ := by
        have : σ = 1 + 2 * (A + B) / m := hσ
        have hm2 : (A + B) = m / 2 * (2 * (A + B) / m) := by field_simp
        have : m / 2 * (2 * (A + B) / m) ≤ m / 2 * σ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [hσ]
        linarith only [this, hm2]
      calc (A + B) * σ⁻¹ ≤ (m / 2 * σ) * σ⁻¹ := by gcongr
        _ = m / 2 := by field_simp
    have h1 : 1 / 4 * A * σ⁻¹ ^ 3 ≤ A * σ⁻¹ := by
      have := mul_le_mul_of_nonneg_left hσi3 hA
      nlinarith only [this, hA, mul_nonneg hA (inv_nonneg.mpr hσ0.le)]
    have h2 : 1 / 2 * B * σ⁻¹ ≤ B * σ⁻¹ := by
      nlinarith only [mul_nonneg hB (inv_nonneg.mpr hσ0.le)]
    nlinarith only [h1, h2, hAB1, hm]
  calc A * t ^ 3 * r + B * t ^ 2 * r ^ 2 + C * t ^ 4
      = A * (t ^ 3 * r) + B * (t ^ 2 * r ^ 2) + C * t ^ 4 := by ring
    _ ≤ A * ((3 / 4) * σ * t ^ 4 + (1 / 4) * σ⁻¹ ^ 3 * r ^ 4) +
        B * ((1 / 2) * σ * t ^ 4 + (1 / 2) * σ⁻¹ * r ^ 4) + C * t ^ 4 := by gcongr
    _ = ((3 / 4) * A * σ + (1 / 2) * B * σ + C) * t ^ 4 +
        (1 / 4 * A * σ⁻¹ ^ 3 + 1 / 2 * B * σ⁻¹) * r ^ 4 := by ring
    _ ≤ q * K0 / 2 * t ^ 4 + m * r ^ 4 := by
        gcongr

end FormalResearch.SignUncertainty
