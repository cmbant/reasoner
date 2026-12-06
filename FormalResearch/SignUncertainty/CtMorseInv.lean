/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The chart window and the inverse of the Morse coordinate

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone.

`chartW P m₁ = min (1/4) (1/(2 Kd))`, `Kd = (4/3) |K_{X'}(1)| + 1`: on `W = [1-w, 1+w]` the chart derivative satisfies
`1/2 ≤ X' ≤ 3/2` (`X'(1) = 1`, mean value with `|X''| ≤ Kd`).  Hence `X` has an inverse `T` on `(-w/2, w/2)` with
`T' = 1/X'(T)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace FormalResearch.SignUncertainty.FctSym

/-- The Lipschitz constant of the chart derivative. -/
noncomputable def chartKd (P : ℕ → ℝ) (m₁ : ℝ) : ℝ := (4 / 3) * |chartKXp P m₁ 1| + 1

/-- The chart window radius (depends only on `P`, `m₁`). -/
noncomputable def chartW (P : ℕ → ℝ) (m₁ : ℝ) : ℝ := min (1 / 4) (1 / (2 * chartKd P m₁))

lemma chartKd_pos (P : ℕ → ℝ) (m₁ : ℝ) : 0 < chartKd P m₁ := by unfold chartKd; positivity

lemma chartW_pos (P : ℕ → ℝ) (m₁ : ℝ) : 0 < chartW P m₁ := by
  have := chartKd_pos P m₁
  unfold chartW; exact lt_min (by norm_num) (by positivity)

lemma chartW_le_quarter (P : ℕ → ℝ) (m₁ : ℝ) : chartW P m₁ ≤ 1 / 4 := min_le_left _ _

lemma chartW_mul_Kd_le (P : ℕ → ℝ) (m₁ : ℝ) : chartW P m₁ * chartKd P m₁ ≤ 1 / 2 := by
  have hK := chartKd_pos P m₁
  have h1 : chartW P m₁ ≤ 1 / (2 * chartKd P m₁) := min_le_right _ _
  calc chartW P m₁ * chartKd P m₁ ≤ 1 / (2 * chartKd P m₁) * chartKd P m₁ :=
        mul_le_mul_of_nonneg_right h1 hK.le
    _ = 1 / 2 := by field_simp

/-- The window `[1 - w, 1 + w]` lies in the outer window when `w ≤ 1/4`. -/
lemma Icc_sub_win0 {w : ℝ} (hw : w ≤ 1 / 4) : Icc (1 - w) (1 + w) ⊆ win0 :=
  fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- On the window the chart derivative lies in `[1/2, 3/2]`. -/
theorem chart_deriv_bounds {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} (hp : ContDiff ℝ ∞ p)
    (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁)
    (h2 : iteratedDeriv 2 p 1 = -1) {y : ℝ} (hy : y ∈ Icc (1 - chartW P m₁) (1 + chartW P m₁)) :
    1 / 2 ≤ deriv (XcOf p) y ∧ deriv (XcOf p) y ≤ 3 / 2 := by
  obtain ⟨_, _, hXp⟩ := chart_symbols hp hpS hm₁ hm
  obtain ⟨_, hd1⟩ := chart_at_one hp hpS hm₁ hm h2
  have hw := chartW_le_quarter P m₁
  have hyw : y ∈ win0 := Icc_sub_win0 hw hy
  have h1w : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hdiff : ∀ x ∈ win0, DifferentiableAt ℝ (deriv (XcOf p)) x := fun x hx => hXp.differentiableAt' hx
  have hbd : ∀ x ∈ win0, ‖deriv (deriv (XcOf p)) x‖ ≤ chartKd P m₁ := by
    intro x hx
    have h := hXp.bound 1 x hx
    rw [iteratedDeriv_one] at h
    rw [Real.norm_eq_abs]
    have hxi := mem_win0_inv_le hx
    have hK1 : 0 ≤ chartKXp P m₁ 1 := hXp.K_nonneg 1
    calc |deriv (deriv (XcOf p)) x| ≤ chartKXp P m₁ 1 * 1 * (x ^ 1)⁻¹ := h
      _ = chartKXp P m₁ 1 * x⁻¹ := by ring
      _ ≤ chartKXp P m₁ 1 * (4 / 3) := mul_le_mul_of_nonneg_left hxi hK1
      _ ≤ chartKd P m₁ := by unfold chartKd; rw [abs_of_nonneg hK1]; linarith
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (XcOf p)) (C := chartKd P m₁)
    hdiff hbd (convex_Icc (3 / 4 : ℝ) (5 / 4)) h1w hyw
  rw [hd1, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hyw' : |y - 1| ≤ chartW P m₁ := by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hK := chartKd_pos P m₁
  have hprod : chartKd P m₁ * |y - 1| ≤ 1 / 2 := by
    calc chartKd P m₁ * |y - 1| ≤ chartKd P m₁ * chartW P m₁ := mul_le_mul_of_nonneg_left hyw' hK.le
      _ = chartW P m₁ * chartKd P m₁ := by ring
      _ ≤ 1 / 2 := chartW_mul_Kd_le P m₁
  have := (abs_le.mp (hmv.trans hprod))
  constructor <;> linarith [this.1, this.2]

section Inverse

variable {X Xp : ℝ → ℝ} {w : ℝ}

lemma chart_monoOn (hd : ∀ y ∈ Icc (1 - w) (1 + w), HasDerivAt X (Xp y) y)
    (hlo : ∀ y ∈ Icc (1 - w) (1 + w), 1 / 2 ≤ Xp y) : StrictMonoOn X (Icc (1 - w) (1 + w)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  have hy' : y ∈ Icc (1 - w) (1 + w) := interior_subset hy
  rw [(hd y hy').deriv]; linarith [hlo y hy']

lemma chart_ge_pos (hd : ∀ y ∈ Icc (1 - w) (1 + w), HasDerivAt X (Xp y) y)
    (hlo : ∀ y ∈ Icc (1 - w) (1 + w), 1 / 2 ≤ Xp y) {a b : ℝ} (ha : a ∈ Icc (1 - w) (1 + w))
    (hb : b ∈ Icc (1 - w) (1 + w)) (hab : a ≤ b) : (b - a) / 2 ≤ X b - X a := by
  have hd2 : ∀ y ∈ Icc (1 - w) (1 + w), HasDerivAt (fun y => X y - y / 2) (Xp y - 1 / 2) y := by
    intro y hy
    simpa using (hd y hy).fun_sub ((hasDerivAt_id y).div_const 2)
  have hm : MonotoneOn (fun y => X y - y / 2) (Icc (1 - w) (1 + w)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy => (hd2 y hy).continuousAt.continuousWithinAt) ?_ ?_
    · intro y hy
      exact (hd2 y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Icc (1 - w) (1 + w) := interior_subset hy
      rw [(hd2 y hy').deriv]
      linarith [hlo y hy']
  have := hm ha hb hab
  simp only at this
  linarith

/-- **The inverse chart.** -/
theorem exists_inv_chart (hw : 0 < w) (hd : ∀ y ∈ Icc (1 - w) (1 + w), HasDerivAt X (Xp y) y)
    (hcont : ContinuousOn Xp (Icc (1 - w) (1 + w))) (hlo : ∀ y ∈ Icc (1 - w) (1 + w), 1 / 2 ≤ Xp y) (h0 : X 1 = 0) :
    ∃ T : ℝ → ℝ, (∀ Z ∈ Ioo (-(w / 2)) (w / 2), T Z ∈ Ioo (1 - w) (1 + w) ∧ X (T Z) = Z) ∧
      (∀ y ∈ Ioo (1 - w) (1 + w), X y ∈ Ioo (-(w / 2)) (w / 2) → T (X y) = y) ∧
      ∀ Z ∈ Ioo (-(w / 2)) (w / 2), HasDerivAt T (Xp (T Z))⁻¹ Z := by
  classical
  have hmono := chart_monoOn hd hlo
  have hI1 : (1 : ℝ) ∈ Icc (1 - w) (1 + w) := ⟨by linarith, by linarith⟩
  have hIl : (1 - w) ∈ Icc (1 - w) (1 + w) := ⟨le_rfl, by linarith⟩
  have hIr : (1 + w) ∈ Icc (1 - w) (1 + w) := ⟨by linarith, le_rfl⟩
  have hr := chart_ge_pos hd hlo hI1 hIr (by linarith)
  have hl := chart_ge_pos hd hlo hIl hI1 (by linarith)
  rw [h0] at hr hl
  have hsurj : ∀ Z ∈ Ioo (-(w / 2)) (w / 2), ∃ t ∈ Ioo (1 - w) (1 + w), X t = Z := by
    intro Z hZ
    have hcontX : ContinuousOn X (Icc (1 - w) (1 + w)) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
    have := intermediate_value_Icc (by linarith : 1 - w ≤ 1 + w) hcontX
      (show Z ∈ Icc (X (1 - w)) (X (1 + w)) from ⟨by linarith [hZ.1], by linarith [hZ.2]⟩)
    obtain ⟨t, ht, hXt⟩ := this
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hXt⟩
    · intro h; rw [← h] at hXt; linarith [hZ.1]
    · intro h; rw [h] at hXt; linarith [hZ.2]
  set T : ℝ → ℝ := fun Z => if hZ : Z ∈ Ioo (-(w / 2)) (w / 2) then (hsurj Z hZ).choose else 0 with hT
  have h1 : ∀ Z ∈ Ioo (-(w / 2)) (w / 2), T Z ∈ Ioo (1 - w) (1 + w) ∧ X (T Z) = Z := fun Z hZ => by
    simp only [hT, dite_eq_left hZ]; exact (hsurj Z hZ).choose_spec
  have h2 : ∀ y ∈ Ioo (1 - w) (1 + w), X y ∈ Ioo (-(w / 2)) (w / 2) → T (X y) = y := fun y hy hXy => by
    obtain ⟨hI, hs⟩ := h1 _ hXy
    exact hmono.injOn (Ioo_subset_Icc_self hI) (Ioo_subset_Icc_self hy) hs
  refine ⟨T, h1, h2, fun Z hZ => ?_⟩
  obtain ⟨ht0, hs0⟩ := h1 Z hZ
  set t0 := T Z with ht0def
  have hnhd : Ioo (1 - w) (1 + w) ∈ 𝓝 t0 := Ioo_mem_nhds ht0.1 ht0.2
  have hstrict : HasStrictDerivAt X (Xp t0) t0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (by filter_upwards [hnhd] with y hy using hd y (Ioo_subset_Icc_self hy))
      (hcont.continuousAt (Icc_mem_nhds ht0.1 ht0.2))
  have hJ : Ioo (-(w / 2)) (w / 2) ∈ 𝓝 (X t0) := by rw [hs0]; exact Ioo_mem_nhds hZ.1 hZ.2
  have hg : ∀ᶠ x in 𝓝 t0, T (X x) = x := by
    filter_upwards [hnhd, (hd t0 (Ioo_subset_Icc_self ht0)).continuousAt.preimage_mem_nhds hJ] with x hx hxJ using h2 x hx hxJ
  have hne : Xp t0 ≠ 0 := by
    have := hlo t0 (Ioo_subset_Icc_self ht0); linarith
  have := (hstrict.to_local_left_inverse hne hg).hasDerivAt
  rw [hs0] at this
  exact this

end Inverse

end FormalResearch.SignUncertainty.FctSym
