/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarCutoff

/-!
# Macroscopic band `fct:warp-asymp` (3): the partition of unity around the saddle

For a smooth cutoff `ρ` (`0 ≤ ρ ≤ 1`, `ρ = 1` on `|τ - s| ≤ w s`, `ρ = 0` off `|τ - s| ≤ s/8`, `|ρ^{(j)}| ≤ Kρ_j s^{-j}`), the left and right
pieces `ρL = 1_{τ<s}(1 - ρ)`, `ρR = 1_{τ ≥ s}(1 - ρ)` are smooth, `ρ + ρL + ρR = 1`, `ρL = 1` for `τ ≤ 7s/8` and `0` for `τ ≥ s(1-w)`,
`ρR = 0` for `τ ≤ s(1+w)` and `1` for `τ ≥ 9s/8`, with `edgeW`-symbol bounds on `(0, ∞)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- The left piece `ρL = 1_{τ<s} (1 - ρ)`. -/
noncomputable def cutL (s : ℝ) (ρ : ℝ → ℝ) (τ : ℝ) : ℝ := if τ < s then 1 - ρ τ else 0

/-- The right piece `ρR = 1_{τ ≥ s} (1 - ρ)`. -/
noncomputable def cutR (s : ℝ) (ρ : ℝ → ℝ) (τ : ℝ) : ℝ := if τ < s then 0 else 1 - ρ τ

lemma cutL_add_cutR (s : ℝ) (ρ : ℝ → ℝ) (τ : ℝ) : ρ τ + cutL s ρ τ + cutR s ρ τ = 1 := by
  unfold cutL cutR
  split_ifs <;> ring

lemma cutL_contDiff {ρ : ℝ → ℝ} {s w : ℝ} (hρ : ContDiff ℝ ∞ ρ) (hw : 0 < w) (hs : 0 < s)
    (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1) : ContDiff ℝ ∞ (cutL s ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  rcases lt_or_ge τ s with h | h
  · have hev : cutL s ρ =ᶠ[𝓝 τ] fun x => 1 - ρ x := by
      filter_upwards [isOpen_Iio.mem_nhds h] with x hx
      simp [cutL, mem_Iio.mp hx]
    exact (contDiffAt_const.sub hρ.contDiffAt).congr_of_eventuallyEq hev
  · have hev : cutL s ρ =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
      have hws : 0 < w * s := mul_pos hw hs
      filter_upwards [Ioo_mem_nhds (show s - w * s < τ by linarith) (show τ < τ + 1 by linarith)] with x hx
      by_cases hxs : x < s
      · have : ρ x = 1 := h1 x (by rw [abs_le]; constructor <;> linarith [hx.1])
        simp [cutL, hxs, this]
      · simp [cutL, hxs]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma cutR_contDiff {ρ : ℝ → ℝ} {s w : ℝ} (hρ : ContDiff ℝ ∞ ρ) (hw : 0 < w) (hs : 0 < s)
    (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1) : ContDiff ℝ ∞ (cutR s ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  have hws : 0 < w * s := mul_pos hw hs
  rcases le_or_gt τ s with h | h
  · have hev : cutR s ρ =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show τ - 1 < τ by linarith) (show τ < s + w * s by linarith)] with x hx
      by_cases hxs : x < s
      · simp [cutR, hxs]
      · have : ρ x = 1 := h1 x (by rw [abs_le]; constructor <;> linarith [hx.2, not_lt.mp hxs])
        simp [cutR, hxs, this]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : cutR s ρ =ᶠ[𝓝 τ] fun x => 1 - ρ x := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with x hx
      have : ¬ x < s := not_lt.mpr (le_of_lt hx)
      simp [cutR, this]
    exact (contDiffAt_const.sub hρ.contDiffAt).congr_of_eventuallyEq hev

lemma cutL_bounds {ρ : ℝ → ℝ} {s w : ℝ} {Kρ : ℕ → ℝ} (hs : 0 < s) (hw0 : 0 < w) (hK : ∀ j, 0 ≤ Kρ j)
    (hρ01 : ∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1)
    (hρb : ∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv k (cutL s ρ) t| ≤ (Kρ k + 1) * edgeW t ^ (-(k : ℤ)) := by
  have hw : 0 < edgeW t := edgeW_pos ht.ne'
  have hz : 0 ≤ edgeW t ^ (-(k : ℤ)) := zpow_nonneg hw.le _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have : |cutL s ρ t| ≤ 1 := by
      unfold cutL
      split_ifs
      · rw [abs_le]; constructor <;> linarith [hρ01 t]
      · simp
    linarith [hK 0]
  · rcases lt_or_ge t s with h | h
    · have hev : cutL s ρ =ᶠ[𝓝 t] fun x => 1 - ρ x := by
        filter_upwards [isOpen_Iio.mem_nhds h] with x hx
        simp [cutL, mem_Iio.mp hx]
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_sub hk, iteratedDeriv_neg, abs_neg]
      refine (hρb k t).trans ?_
      have h1' : edgeW t ≤ s := (edgeW_le_abs t).trans (by rw [abs_of_pos ht]; exact h.le)
      have h2 : (s ^ k)⁻¹ ≤ edgeW t ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos hw k) (pow_le_pow_left₀ hw.le h1' k)
      nlinarith only [h2, hK k, hz, mul_le_mul_of_nonneg_left h2 (hK k)]
    · have hev : cutL s ρ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hws : 0 < w * s := mul_pos hw0 hs
        filter_upwards [Ioi_mem_nhds (show s - w * s < t by linarith)] with x hx
        by_cases hxs : x < s
        · have : ρ x = 1 := h1 x (by rw [abs_le]; constructor <;> linarith [mem_Ioi.mp hx])
          simp [cutL, hxs, this]
        · simp [cutL, hxs]
      rw [hev.iteratedDeriv_eq]
      have h0' : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := iteratedDeriv_const_zero
      rw [h0', abs_zero]
      nlinarith only [hK k, hz]

lemma cutR_bounds {ρ : ℝ → ℝ} {s w : ℝ} {Kρ : ℕ → ℝ} (hs : 0 < s) (hw0 : 0 < w) (hK : ∀ j, 0 ≤ Kρ j)
    (hρ01 : ∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1)
    (h0 : ∀ τ, s / 8 < |τ - s| → ρ τ = 0)
    (hρb : ∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv k (cutR s ρ) t| ≤ ((9 / 8 : ℝ) ^ k * (Kρ k + 1)) * edgeW t ^ (-(k : ℤ)) := by
  have hw : 0 < edgeW t := edgeW_pos ht.ne'
  have hz : 0 ≤ edgeW t ^ (-(k : ℤ)) := zpow_nonneg hw.le _
  have hws : 0 < w * s := mul_pos hw0 hs
  have h98 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, pow_zero, one_mul]
    have : |cutR s ρ t| ≤ 1 := by
      unfold cutR
      split_ifs
      · simp
      · rw [abs_le]; constructor <;> linarith [hρ01 t]
    linarith [hK 0]
  · have hnn : 0 ≤ (9 / 8 : ℝ) ^ k * (Kρ k + 1) := by have := hK k; positivity
    rcases lt_or_ge t (s + w * s) with h | h
    · have hev : cutR s ρ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with x hx
        by_cases hxs : x < s
        · simp [cutR, hxs]
        · have : ρ x = 1 := h1 x (by rw [abs_le]; constructor <;> linarith [mem_Iio.mp hx, not_lt.mp hxs])
          simp [cutR, hxs, this]
      rw [hev.iteratedDeriv_eq]
      have h0' : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := iteratedDeriv_const_zero
      rw [h0', abs_zero]
      nlinarith only [hnn, hz]
    · have hev : cutR s ρ =ᶠ[𝓝 t] fun x => 1 - ρ x := by
        filter_upwards [Ioi_mem_nhds (show s < t by linarith)] with x hx
        have : ¬ x < s := not_lt.mpr (le_of_lt hx)
        simp [cutR, this]
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_sub hk, iteratedDeriv_neg, abs_neg]
      rcases le_or_gt t (9 * s / 8) with h98t | h98t
      · refine (hρb k t).trans ?_
        have h1' : edgeW t ≤ 9 * s / 8 := (edgeW_le_abs t).trans (by rw [abs_of_pos ht]; exact h98t)
        have h2 : (s ^ k)⁻¹ ≤ (9 / 8 : ℝ) ^ k * edgeW t ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have h3 : edgeW t ^ k ≤ (9 / 8 : ℝ) ^ k * s ^ k := by
            rw [← mul_pow]; exact pow_le_pow_left₀ hw.le (by linarith only [h1']) k
          have h4 := inv_anti₀ (pow_pos hw k) h3
          have h5 : (s ^ k)⁻¹ = (9 / 8 : ℝ) ^ k * (((9 / 8 : ℝ) ^ k * s ^ k)⁻¹) := by
            field_simp
          rw [h5]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
        have h6 := mul_le_mul_of_nonneg_left h2 (hK k)
        nlinarith only [h6, hz, hK k, h98, mul_nonneg (hK k) hz, mul_nonneg (sub_nonneg.mpr h98) hz]
      · have hρ0 : iteratedDeriv k ρ t = 0 := by
          have hev2 : ρ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds h98t] with x hx
            exact h0 x (by rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; linarith [mem_Ioi.mp hx])
          rw [hev2.iteratedDeriv_eq]
          exact iteratedDeriv_const_zero
        rw [hρ0, abs_zero]
        nlinarith only [hnn, hz]

/-- Affine change of variable in an iterated derivative. -/
lemma iteratedDeriv_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun τ => f (a * τ + b)) t = a ^ k * iteratedDeriv k f (a * t + b) := by
  have h1 : (fun τ => f (a * τ + b)) = fun τ => (fun x => f (x + b)) (a * τ) := rfl
  have hg : ContDiff ℝ k (fun x => f (x + b)) :=
    (hf.of_le (by exact_mod_cast le_top)).comp (contDiff_id.add contDiff_const)
  rw [h1, iteratedDeriv_comp_const_mul hg a, iteratedDeriv_comp_add_const]

/-- The transition cutoff `Λ = 1 - 1_{τ<s}(1 - ρ̃)`, `ρ̃(τ) = ρ(s + (τ - s)/(4w))`: `Λ = 0` for `τ ≤ s(1 - 3w/4)`, `Λ = 1` for `τ ≥ s(1 - 4w²)`,
with `edgeW`-symbol bounds. -/
theorem lamCut_props {ρ : ℝ → ℝ} {s w : ℝ} {Kρ : ℕ → ℝ} (hs : 0 < s) (hw0 : 0 < w) (hK : ∀ j, 0 ≤ Kρ j)
    (hρ01 : ∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) (hρcd : ContDiff ℝ ∞ ρ) (h1 : ∀ τ, |τ - s| ≤ w * s → ρ τ = 1)
    (h0 : ∀ τ, s / 8 < |τ - s| → ρ τ = 0)
    (hρb : ∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) :
    ContDiff ℝ ∞ (fun t => 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t) ∧
    (∀ t, t ≤ s * (1 - 3 * w / 4) → 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t = 0) ∧
    (∀ t, s * (1 - 4 * w ^ 2) ≤ t → 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t = 1) ∧
    (∀ t, 0 ≤ 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t ∧
      1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t ≤ 1) ∧
    ∀ j : ℕ, ∀ t : ℝ, 0 < t →
      |iteratedDeriv j (fun t => 1 - cutL s (fun τ => ρ (s + (τ - s) / (4 * w))) t) t| ≤
        ((1 / (4 * w)) ^ j * Kρ j + 1) * edgeW t ^ (-(j : ℤ)) := by
  set ρt : ℝ → ℝ := fun τ => ρ (s + (τ - s) / (4 * w)) with hρt
  have hρt' : ρt = fun τ => ρ ((1 / (4 * w)) * τ + (s - s / (4 * w))) := by
    funext τ; simp only [hρt]; congr 1; field_simp; ring
  have hρtcd : ContDiff ℝ ∞ ρt := by
    rw [hρt']; exact hρcd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hρt01 : ∀ τ, 0 ≤ ρt τ ∧ ρt τ ≤ 1 := fun τ => hρ01 _
  have hw2 : 0 < 4 * w ^ 2 := by positivity
  have h1t : ∀ τ, |τ - s| ≤ 4 * w ^ 2 * s → ρt τ = 1 := by
    intro τ hτ
    apply h1
    simp only [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hτ]
  have hρtb : ∀ j τ, |iteratedDeriv j ρt τ| ≤ ((1 / (4 * w)) ^ j * Kρ j) * (s ^ j)⁻¹ := by
    intro j τ
    rw [hρt', iteratedDeriv_affine hρcd, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) j)]
    have := hρb j ((1 / (4 * w)) * τ + (s - s / (4 * w)))
    calc (1 / (4 * w)) ^ j * |iteratedDeriv j ρ ((1 / (4 * w)) * τ + (s - s / (4 * w)))| ≤
        (1 / (4 * w)) ^ j * (Kρ j * (s ^ j)⁻¹) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hKt : ∀ j, 0 ≤ (1 / (4 * w)) ^ j * Kρ j := fun j => mul_nonneg (by positivity) (hK j)
  refine ⟨contDiff_const.sub (cutL_contDiff hρtcd hw2 hs h1t), ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hts : t < s := by nlinarith only [ht, hs, hw0]
    have : ρt t = 0 := by
      apply h0
      simp only [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * w)]
      rw [abs_of_neg (by linarith only [hts]), lt_div_iff₀ (by positivity)]
      nlinarith only [ht, hs, hw0]
    simp [cutL, hts, this]
  · intro t ht
    by_cases hts : t < s
    · have : ρt t = 1 := h1t t (by rw [abs_of_neg (by linarith only [hts])]; nlinarith only [ht, hs])
      simp [cutL, hts, this]
    · simp [cutL, hts]
  · intro t
    unfold cutL
    split_ifs
    · constructor <;> linarith [hρt01 t]
    · constructor <;> norm_num
  · intro j t ht
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, pow_zero, one_mul]
      have : |1 - cutL s ρt t| ≤ 1 := by
        unfold cutL
        split_ifs
        · rw [abs_le]; constructor <;> linarith [hρt01 t]
        · norm_num
      linarith [hK 0]
    · rw [iteratedDeriv_const_sub hj, iteratedDeriv_neg, abs_neg]
      exact cutL_bounds hs hw2 hKt hρt01 h1t hρtb j ht

end FormalResearch.SignUncertainty
