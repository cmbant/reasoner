/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacPhaseF

/-!
# Macroscopic band `fct:warp-asymp` (3): the normalised saddle amplitude

For the amplitude `G(y) = g(sy)/g(s)` (`G(1) = 1`) of the saddle integral, close to the model `y^{-1/2}` of the cubic model in every
derivative on the Morse window `win0 = [3/4, 5/4]`, `|G^{(j)} - (y^{-1/2})^{(j)}| ≤ δ K_j`:

* `tc_model_amp`: the Taylor coefficients of `y^{-1/2}` at `1` are the `gm k` of `saddle_cubic`;
* `ampG_props`: then `G ∈ SymW win0 1 K'` with `K'` depending only on `K`, and the Taylor coefficients of `G` at `1` (orders `≤ 4`) are
  `δ K_c`-close to `gm` -- the amplitude hypotheses of `saddle_cubic`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- The Taylor coefficients of the model amplitude `y^{-1/2}` at `1` (orders `≤ 4`) are `gm`. -/
lemma tc_model_amp : ∀ k ≤ 4, tc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) k = gm k := by
  intro k hk
  have hfun : (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) = fun y : ℝ => (y - 0) ^ (-(1 / 2 : ℝ)) := by
    funext t; simp
  have hd : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) 1 =
      ∏ i ∈ range j, (-(1 / 2 : ℝ) - (i : ℝ)) := by
    intro j
    rw [hfun, SymW.iteratedDeriv_rpow_sub (-(1 / 2 : ℝ)) 0 j (by norm_num)]
    simp
  unfold tc
  rw [hd k]
  interval_cases k <;> simp [gm, Finset.prod_range_succ, Nat.factorial] <;> norm_num

/-- `y^{-1/2} ≤ 2` on `win0`. -/
lemma rpow_neg_half_le {y : ℝ} (hy : y ∈ win0) : y ^ (-(1 / 2 : ℝ)) ≤ 2 := by
  have hy0 : 0 ≤ y := by linarith [hy.1]
  rw [Real.rpow_neg hy0, ← Real.sqrt_eq_rpow]
  have h12 : (1 / 2 : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by nlinarith [hy.1])
  rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) h12) (by norm_num)]
  linarith

/-- **The normalised amplitude satisfies the hypotheses of `saddle_cubic`** (see the module docstring). -/
theorem ampG_props (Kg : ℕ → ℝ) (hKg : ∀ j, 0 ≤ Kg j) :
    ∃ (Kg' : ℕ → ℝ) (Kc : ℝ), (∀ r, 0 ≤ Kg' r) ∧ 0 ≤ Kc ∧
      ∀ {G : ℝ → ℝ} {δ : ℝ}, ContDiff ℝ ∞ G → G 1 = 1 → 0 ≤ δ → δ ≤ 1 →
        (∀ j : ℕ, ∀ y ∈ win0,
          |iteratedDeriv j G y - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| ≤ δ * Kg j) →
        SymW win0 (fun _ => (1 : ℝ)) Kg' G ∧
        ∀ k ≤ 4, |tc G k| ≤ 1 + Kc ∧ |tc G k - gm k| ≤ δ * Kc := by
  have hM0 : ∀ j : ℕ, 0 ≤ ∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)| := fun j =>
    Finset.prod_nonneg fun i _ => abs_nonneg _
  refine ⟨fun j => 2 * (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) + Kg j * (5 / 4) ^ j,
    Kg 0 + Kg 1 + Kg 2 + Kg 3 + Kg 4, fun j => by have := hM0 j; have := hKg j; positivity,
    by have := hKg 0; have := hKg 1; have := hKg 2; have := hKg 3; have := hKg 4; positivity, ?_⟩
  intro G δ hG hG1 hδ0 hδ1 hGb
  have hmodel : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| ≤
      2 * (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (y ^ j)⁻¹ := by
    intro j y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hfun : (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) = fun y : ℝ => (y - 0) ^ (-(1 / 2 : ℝ)) := by
      funext t; simp
    rw [hfun, SymW.iteratedDeriv_rpow_sub (-(1 / 2 : ℝ)) 0 j (by simpa using hy0), abs_mul, Finset.abs_prod]
    simp only [sub_zero]
    have hpow : y ^ (-(1 / 2 : ℝ) - (j : ℝ)) = y ^ (-(1 / 2 : ℝ)) * (y ^ j)⁻¹ := by
      rw [Real.rpow_sub hy0, Real.rpow_natCast, div_eq_mul_inv]
    rw [abs_of_pos (Real.rpow_pos_of_pos hy0 _), hpow]
    have h2 := rpow_neg_half_le hy
    have hP := hM0 j
    have hI : 0 ≤ (y ^ j)⁻¹ := by positivity
    have : (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (y ^ (-(1 / 2 : ℝ)) * (y ^ j)⁻¹) ≤
        (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (2 * (y ^ j)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hI) hP
    linarith only [this]
  have hGtc : ∀ k ≤ 4, |tc G k - gm k| ≤ δ * (Kg 0 + Kg 1 + Kg 2 + Kg 3 + Kg 4) := by
    intro k hk
    have h1win : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
    rw [← tc_model_amp k hk]
    unfold tc
    have hfac : (1 : ℝ) ≤ (k ! : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    rw [← sub_div, abs_div, abs_of_pos (lt_of_lt_of_le one_pos hfac)]
    have h := hGb k 1 h1win
    have hnn : 0 ≤ |iteratedDeriv k G 1 - iteratedDeriv k (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) 1| := abs_nonneg _
    have hKk : Kg k ≤ Kg 0 + Kg 1 + Kg 2 + Kg 3 + Kg 4 := by
      have := hKg 0; have := hKg 1; have := hKg 2; have := hKg 3; have := hKg 4
      interval_cases k <;> linarith
    calc _ ≤ |iteratedDeriv k G 1 - iteratedDeriv k (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) 1| := div_le_self hnn hfac
      _ ≤ δ * Kg k := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hKk hδ0
  refine ⟨⟨fun x hx => by linarith [hx.1], ⟨univ, isOpen_univ, subset_univ _, hG.contDiffOn⟩,
    fun j => by have := hM0 j; have := hKg j; positivity, fun x _ => zero_le_one, ?_⟩, ?_⟩
  · intro j x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxr : ((5 / 4 : ℝ) ^ j)⁻¹ ≤ (x ^ j)⁻¹ :=
      inv_anti₀ (pow_pos hx0 _) (pow_le_pow_left₀ hx0.le hx.2 j)
    have hxr' : (4 / 5 : ℝ) ^ j ≤ (x ^ j)⁻¹ := by
      have : ((5 / 4 : ℝ) ^ j)⁻¹ = (4 / 5 : ℝ) ^ j := by
        rw [← inv_pow]; norm_num
      rwa [this] at hxr
    have hmod := hmodel j x hx
    have hdiff := hGb j x hx
    have hsplit : |iteratedDeriv j G x| ≤
        |iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) x| +
          |iteratedDeriv j G x - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) x| := by
      have := abs_add_le (iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) x)
        (iteratedDeriv j G x - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) x)
      rw [add_sub_cancel] at this
      linarith only [this]
    have hδKj : δ * Kg j ≤ Kg j * (5 / 4) ^ j * (x ^ j)⁻¹ := by
      have h54 : (1 : ℝ) ≤ (5 / 4) ^ j * (4 / 5) ^ j := by
        rw [← mul_pow]; norm_num
      have hKj := hKg j
      calc δ * Kg j ≤ 1 * Kg j := mul_le_mul_of_nonneg_right hδ1 hKj
        _ ≤ ((5 / 4) ^ j * (4 / 5) ^ j) * Kg j := mul_le_mul_of_nonneg_right h54 hKj
        _ = Kg j * (5 / 4) ^ j * (4 / 5) ^ j := by ring
        _ ≤ Kg j * (5 / 4) ^ j * (x ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_left hxr' (by positivity)
    calc |iteratedDeriv j G x| ≤ 2 * (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (x ^ j)⁻¹ +
          Kg j * (5 / 4) ^ j * (x ^ j)⁻¹ := by linarith only [hsplit, hmod, hdiff, hδKj]
      _ = _ := by ring
  · intro k hk
    refine ⟨?_, hGtc k hk⟩
    have h1 := hGtc k hk
    have hgm : |gm k| ≤ 1 := by unfold gm; split_ifs <;> norm_num
    have h3 : |tc G k| ≤ |tc G k - gm k| + |gm k| := by
      have := abs_add_le (tc G k - gm k) (gm k)
      rwa [sub_add_cancel] at this
    have hKc : 0 ≤ Kg 0 + Kg 1 + Kg 2 + Kg 3 + Kg 4 := by
      have := hKg 0; have := hKg 1; have := hKg 2; have := hKg 3; have := hKg 4; positivity
    have : δ * (Kg 0 + Kg 1 + Kg 2 + Kg 3 + Kg 4) ≤ Kg 0 + Kg 1 + Kg 2 + Kg 3 + Kg 4 := by
      nlinarith only [hKc, hδ0, hδ1]
    linarith only [h1, hgm, h3, this]

/-- info: 'FormalResearch.SignUncertainty.FctSym.tc_model_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tc_model_amp

/-- info: 'FormalResearch.SignUncertainty.FctSym.ampG_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampG_props

end FormalResearch.SignUncertainty.FctSym
