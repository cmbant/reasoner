module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Kernel

/-!
# `ctu:tip-kernel` (3): the regularised mass `F_reg` (piece 3b)

`P0 v = -(π⁻¹ v^{-1/2} + α (3π)⁻¹ v^{-3/2})`, `P1 v = √v/π - α π⁻¹ v^{-1/2}` (`α = |a_1|`) are the affine primitives of `airyWindowFinitePart`
(`P0' = ρ`, `P1' = v ρ`, `ρ = airyWindowDensity`).  With `M = airyWindowMass` and a shift `|δ| ≤ ε ≤ 1/4`, the regularised mass `M(w + δ) - P0(w)`
(the function `F_reg` of `ctu:tip-kernel` (3), with `w = κσ`, `δ = κ s_0`) obeys `≤ C w^{-3/2}` on `(0, 1]` and `≤ C (w^{-2} + ε w^{-3/2})` on `[1, ∞)`
(`freg_bounds`); likewise `|P0(w + δ) - P0(w)| ≤ C ε w^{-3/2}` and `|P1(w + δ) - P1(w)| ≤ C ε w^{-1/2}` for `w ≥ 12` (`shift_bounds`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Freg

open UpperA5WindowAiry UpperA5WindowFinitePart FormalResearch.Special UpperDesign

noncomputable def P0 (v : ℝ) : ℝ := -(1 / π * v ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * v ^ (-(3 / 2) : ℝ))

noncomputable def P1 (v : ℝ) : ℝ := √v / π - (-airyZero 1) / π * v ^ (-(1 / 2) : ℝ)

lemma windowAffinePrimitive_eq (A₀ A₁ v : ℝ) : windowAffinePrimitive A₀ A₁ v = A₀ * P0 v + A₁ * P1 v := rfl

lemma finitePart_eq (A : ℝ → ℝ) (A₀ A₁ S : ℝ) : airyWindowFinitePart A A₀ A₁ S =
    A₀ * P0 S + A₁ * P1 S + ∫ v in (0 : ℝ)..S, (A v - A₀ - A₁ * v) * airyWindowDensity v := rfl

lemma P0_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt P0 (airyWindowDensity v) v := by
  have h1 := (Real.hasDerivAt_rpow_const (x := v) (p := -(1 / 2 : ℝ)) (Or.inl hv.ne')).const_mul (1 / π)
  have h3 := (Real.hasDerivAt_rpow_const (x := v) (p := -(3 / 2 : ℝ)) (Or.inl hv.ne')).const_mul ((-airyZero 1) / (3 * π))
  refine (h1.add h3).neg.congr_deriv ?_
  rw [airyWindowDensity, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma P1_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt P1 (v * airyWindowDensity v) v := by
  have h5 := ((hasDerivAt_id v).sqrt hv.ne').div_const π
  have h7 := (Real.hasDerivAt_rpow_const (x := v) (p := -(1 / 2 : ℝ)) (Or.inl hv.ne')).const_mul ((-airyZero 1) / π)
  refine (h5.sub h7).congr_deriv ?_
  simp only [id_eq, airyWindowDensity, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
  have hs : (2 * √v)⁻¹ = v ^ (-(1 / 2) : ℝ) / 2 := by
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]; ring
  have e1 : v ^ (-(1 / 2) : ℝ) = v * v ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  have e2 : v * v ^ (-(5 / 2) : ℝ) = v ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hv.le (by norm_num)]; norm_num
  rw [one_div (2 * √v), hs]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e3 : v * (1 / (2 * π) * v ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * v ^ (-(5 / 2) : ℝ)) =
      1 / (2 * π) * (v * v ^ (-(3 / 2) : ℝ)) + (-airyZero 1) / (2 * π) * (v * v ^ (-(5 / 2) : ℝ)) := by ring
  rw [e3, e2, ← e1]
  field_simp
  ring

lemma density_bounds : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ w ξ : ℝ, 12 ≤ w → w / 2 ≤ ξ →
    airyWindowDensity ξ ≤ C₀ * w ^ (-(3 / 2) : ℝ) ∧ ξ * airyWindowDensity ξ ≤ C₀ * w ^ (-(1 / 2) : ℝ) := by
  obtain ⟨hα0, hα1⟩ := UpperE8.alpha_bounds
  refine ⟨4 * (1 + (-airyZero 1)), by positivity, fun w ξ hw hξ => ?_⟩
  have hw0 : 0 < w := by linarith
  have hξ6 : 6 ≤ ξ := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hξ1 : 1 ≤ ξ := by linarith
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hα := hα0.le
  have r1 : ξ ^ (-(5 / 2) : ℝ) ≤ ξ ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ1 (by norm_num)
  have r2 : ξ ^ (-(3 / 2) : ℝ) ≤ ξ ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ1 (by norm_num)
  have h2p : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have h2q : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have m1 : ξ ^ (-(3 / 2) : ℝ) ≤ 4 * w ^ (-(3 / 2) : ℝ) := by
    calc ξ ^ (-(3 / 2) : ℝ) ≤ (w / 2) ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hξ (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * w ^ (-(3 / 2) : ℝ) := by
          rw [Real.div_rpow hw0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hw0.le]
          field_simp
      _ ≤ 4 * w ^ (-(3 / 2) : ℝ) := mul_le_mul_of_nonneg_right h2p (by positivity)
  have m2 : ξ ^ (-(1 / 2) : ℝ) ≤ 2 * w ^ (-(1 / 2) : ℝ) := by
    calc ξ ^ (-(1 / 2) : ℝ) ≤ (w / 2) ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hξ (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * w ^ (-(1 / 2) : ℝ) := by
          rw [Real.div_rpow hw0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hw0.le]
          field_simp
      _ ≤ 2 * w ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_right h2q (by positivity)
  have p1 : 0 ≤ ξ ^ (-(3 / 2) : ℝ) := by positivity
  have p2 : 0 ≤ ξ ^ (-(5 / 2) : ℝ) := by positivity
  have e2 : ξ * ξ ^ (-(5 / 2) : ℝ) = ξ ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hξ0.le (by norm_num)]; norm_num
  have e1 : ξ * ξ ^ (-(3 / 2) : ℝ) = ξ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hξ0.le (by norm_num)]; norm_num
  have hc1 : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hc2 : (-airyZero 1) / (2 * π) ≤ (-airyZero 1) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold airyWindowDensity
  constructor
  · calc 1 / (2 * π) * ξ ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * ξ ^ (-(5 / 2) : ℝ)
        ≤ 1 * ξ ^ (-(3 / 2) : ℝ) + (-airyZero 1) * ξ ^ (-(3 / 2) : ℝ) := by
          apply add_le_add (mul_le_mul_of_nonneg_right hc1 p1)
          exact (mul_le_mul_of_nonneg_right hc2 p2).trans (mul_le_mul_of_nonneg_left r1 hα)
      _ = (1 + (-airyZero 1)) * ξ ^ (-(3 / 2) : ℝ) := by ring
      _ ≤ (1 + (-airyZero 1)) * (4 * w ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left m1 (by positivity)
      _ = _ := by ring
  · have : ξ * (1 / (2 * π) * ξ ^ (-(3 / 2) : ℝ) + (-airyZero 1) / (2 * π) * ξ ^ (-(5 / 2) : ℝ)) =
        1 / (2 * π) * ξ ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (2 * π) * ξ ^ (-(3 / 2) : ℝ) := by
      rw [← e1, ← e2]; ring
    rw [this]
    calc 1 / (2 * π) * ξ ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (2 * π) * ξ ^ (-(3 / 2) : ℝ)
        ≤ 1 * ξ ^ (-(1 / 2) : ℝ) + (-airyZero 1) * ξ ^ (-(1 / 2) : ℝ) := by
          apply add_le_add (mul_le_mul_of_nonneg_right hc1 (by positivity))
          exact (mul_le_mul_of_nonneg_right hc2 p1).trans (mul_le_mul_of_nonneg_left r2 hα)
      _ = (1 + (-airyZero 1)) * ξ ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ (1 + (-airyZero 1)) * (2 * w ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left m2 (by positivity)
      _ ≤ 4 * (1 + (-airyZero 1)) * w ^ (-(1 / 2) : ℝ) := by
          have : 0 ≤ (1 + (-airyZero 1)) * w ^ (-(1 / 2) : ℝ) := by positivity
          nlinarith only [this]

/-- The shift of the affine primitives: `|P0(w + δ) - P0(w)| ≤ C ε w^{-3/2}`, `|P1(w + δ) - P1(w)| ≤ C ε w^{-1/2}` for `w ≥ 12`. -/
theorem shift_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ w δ ε : ℝ, 12 ≤ w → |δ| ≤ ε → ε ≤ 1 / 4 →
    |P0 (w + δ) - P0 w| ≤ C * ε * w ^ (-(3 / 2) : ℝ) ∧ |P1 (w + δ) - P1 w| ≤ C * ε * w ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C₀, hC₀, hρ⟩ := density_bounds
  refine ⟨C₀, hC₀, fun w δ ε hw hδ hε => ?_⟩
  have hs : Convex ℝ (Icc (w - 1 / 4) (w + 1 / 4)) := convex_Icc _ _
  have hδ1 := abs_le.mp (hδ.trans hε)
  have hwm : w ∈ Icc (w - 1 / 4) (w + 1 / 4) := ⟨by linarith, by linarith⟩
  have hwd : w + δ ∈ Icc (w - 1 / 4) (w + 1 / 4) := ⟨by linarith [hδ1.1], by linarith [hδ1.2]⟩
  have hpos : ∀ ξ ∈ Icc (w - 1 / 4) (w + 1 / 4), 0 < ξ ∧ w / 2 ≤ ξ := fun ξ hξ =>
    ⟨by linarith [hξ.1], by linarith [hξ.1]⟩
  have hdist : ‖(w + δ) - w‖ ≤ ε := by rw [Real.norm_eq_abs, add_sub_cancel_left]; exact hδ
  constructor
  · have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := P0) (f' := airyWindowDensity)
      (C := C₀ * w ^ (-(3 / 2) : ℝ))
      (fun ξ hξ => (P0_deriv (hpos ξ hξ).1).hasDerivWithinAt)
      (fun ξ hξ => by
        have h1 := (hρ w ξ hw (hpos ξ hξ).2).1
        have h2 : 0 ≤ airyWindowDensity ξ := by
          unfold airyWindowDensity
          have := (hpos ξ hξ).1
          obtain ⟨hα0, -⟩ := UpperE8.alpha_bounds
          positivity
        rwa [Real.norm_eq_abs, abs_of_nonneg h2]) hwm hwd
    rw [Real.norm_eq_abs] at this
    calc |P0 (w + δ) - P0 w| ≤ C₀ * w ^ (-(3 / 2) : ℝ) * ‖(w + δ) - w‖ := by
          rw [← Real.norm_eq_abs]; exact this
      _ ≤ C₀ * w ^ (-(3 / 2) : ℝ) * ε := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = _ := by ring
  · have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := P1) (f' := fun v => v * airyWindowDensity v)
      (C := C₀ * w ^ (-(1 / 2) : ℝ))
      (fun ξ hξ => (P1_deriv (hpos ξ hξ).1).hasDerivWithinAt)
      (fun ξ hξ => by
        have h1 := (hρ w ξ hw (hpos ξ hξ).2).2
        have h2 : 0 ≤ ξ * airyWindowDensity ξ := by
          unfold airyWindowDensity
          have := (hpos ξ hξ).1
          obtain ⟨hα0, -⟩ := UpperE8.alpha_bounds
          positivity
        rwa [Real.norm_eq_abs, abs_of_nonneg h2]) hwm hwd
    rw [Real.norm_eq_abs] at this
    calc |P1 (w + δ) - P1 w| ≤ C₀ * w ^ (-(1 / 2) : ℝ) * ‖(w + δ) - w‖ := by
          rw [← Real.norm_eq_abs]; exact this
      _ ≤ C₀ * w ^ (-(1 / 2) : ℝ) * ε := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = _ := by ring

lemma continuous_mass : Continuous airyWindowMass :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_airyWindowMass v).continuousAt

/-- **Bounds on the regularised mass** `F_reg(w) = M(w + δ) - P0(w)` (`M = airyWindowMass`, `|δ| ≤ ε ≤ 1/4`). -/
theorem freg_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε δ w : ℝ, 0 ≤ ε → ε ≤ 1 / 4 → |δ| ≤ ε → 0 < w →
    (w ≤ 1 → |airyWindowMass (w + δ) - P0 w| ≤ C * w ^ (-(3 / 2) : ℝ)) ∧
    (1 ≤ w → |airyWindowMass (w + δ) - P0 w| ≤ C * (w ^ (-(2) : ℝ) + ε * w ^ (-(3 / 2) : ℝ))) := by
  obtain ⟨CM, hCM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 13)).exists_bound_of_continuousOn
    continuous_mass.continuousOn
  have hP0c : ContinuousOn P0 (Icc 1 12) := fun v hv =>
    (P0_deriv (by linarith [hv.1])).continuousAt.continuousWithinAt
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 12)).exists_bound_of_continuousOn hP0c
  obtain ⟨Cp, hCp, hprim⟩ := airy_window_primitive_estimates
  obtain ⟨Cs, hCs, hshift⟩ := shift_bounds
  obtain ⟨hα0, -⟩ := UpperE8.alpha_bounds
  set CM0 := max CM 0 with hCM0
  set CP0 := max CP 0 with hCP0
  have hCM0' : 0 ≤ CM0 := le_max_right _ _
  have hCP0' : 0 ≤ CP0 := le_max_right _ _
  refine ⟨(CM0 + 1 + (-airyZero 1)) + 144 * (CM0 + CP0) + 4 * Cp + Cs, by positivity, fun ε δ w hε0 hε hδ hw => ?_⟩
  have hδ1 := abs_le.mp (hδ.trans hε)
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hpw : ∀ p : ℝ, 0 ≤ w ^ p := fun p => Real.rpow_nonneg hw.le p
  have hCnn : 0 ≤ (CM0 + 1 + (-airyZero 1)) := by positivity
  have hC2 : 0 ≤ 144 * (CM0 + CP0) := by positivity
  constructor
  · intro hw1
    have hM : |airyWindowMass (w + δ)| ≤ CM0 := by
      have := hCM (w + δ) ⟨by linarith [hδ1.1], by linarith [hδ1.2]⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    have hr1 : w ^ (-(1 / 2) : ℝ) ≤ w ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
    have hr0 : 1 ≤ w ^ (-(3 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw1 (by norm_num)
    have hP : |P0 w| ≤ (1 + (-airyZero 1)) * w ^ (-(3 / 2) : ℝ) := by
      unfold P0
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have h1 : 1 / π ≤ 1 := by rw [div_le_one (by positivity)]; exact hπ
      have h2 : (-airyZero 1) / (3 * π) ≤ (-airyZero 1) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc 1 / π * w ^ (-(1 / 2) : ℝ) + (-airyZero 1) / (3 * π) * w ^ (-(3 / 2) : ℝ)
          ≤ 1 * w ^ (-(3 / 2) : ℝ) + (-airyZero 1) * w ^ (-(3 / 2) : ℝ) := by
            apply add_le_add
            · calc 1 / π * w ^ (-(1 / 2) : ℝ) ≤ 1 * w ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_right h1 (hpw _)
                _ ≤ 1 * w ^ (-(3 / 2) : ℝ) := by linarith
            · exact mul_le_mul_of_nonneg_right h2 (hpw _)
        _ = _ := by ring
    calc |airyWindowMass (w + δ) - P0 w| ≤ |airyWindowMass (w + δ)| + |P0 w| := abs_sub _ _
      _ ≤ CM0 + (1 + (-airyZero 1)) * w ^ (-(3 / 2) : ℝ) := add_le_add hM hP
      _ ≤ (CM0 + 1 + (-airyZero 1)) * w ^ (-(3 / 2) : ℝ) := by nlinarith only [hr0, hCM0', hpw (-(3 / 2))]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hpw _)
          have : 0 ≤ 144 * (CM0 + CP0) + 4 * Cp + Cs := by positivity
          linarith
  · intro hw1
    rcases le_or_gt w 12 with hw12 | hw12
    · have hM : |airyWindowMass (w + δ)| ≤ CM0 := by
        have := hCM (w + δ) ⟨by linarith [hδ1.1], by linarith [hδ1.2]⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hP : |P0 w| ≤ CP0 := by
        have := hCP w ⟨hw1, hw12⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hw2 : 1 / 144 ≤ w ^ (-(2) : ℝ) := by
        rw [Real.rpow_neg hw.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hεw : 0 ≤ ε * w ^ (-(3 / 2) : ℝ) := mul_nonneg hε0 (hpw _)
      calc |airyWindowMass (w + δ) - P0 w| ≤ |airyWindowMass (w + δ)| + |P0 w| := abs_sub _ _
        _ ≤ CM0 + CP0 := add_le_add hM hP
        _ ≤ 144 * (CM0 + CP0) * w ^ (-(2) : ℝ) := by nlinarith only [hw2, hCM0', hCP0']
        _ ≤ _ := by
          have h0 : 0 ≤ 4 * Cp + Cs + (CM0 + 1 + (-airyZero 1)) := by positivity
          nlinarith only [hw2, hCM0', hCP0', hεw, hpw (-(2)), h0, hC2, hCnn, hCp, hCs]
    · have hŵ : w / 2 ≤ w + δ := by linarith [hδ1.1]
      have hŵ10 : 10 ≤ w + δ := by linarith [hδ1.1]
      have hŵ0 : 0 < w + δ := by linarith
      obtain ⟨hp1, -⟩ := hprim (w + δ) hŵ10
      have e1 : |airyWindowMass (w + δ) - P0 (w + δ)| ≤ Cp * (w + δ) ^ (-(2) : ℝ) := by
        unfold P0
        have : airyWindowMass (w + δ) - -(1 / π * (w + δ) ^ (-(1 / 2) : ℝ) +
            (-airyZero 1) / (3 * π) * (w + δ) ^ (-(3 / 2) : ℝ)) =
            airyWindowMass (w + δ) + (1 / π * (w + δ) ^ (-(1 / 2) : ℝ) +
            (-airyZero 1) / (3 * π) * (w + δ) ^ (-(3 / 2) : ℝ)) := by ring
        rw [this]; exact hp1
      have e2 : (w + δ) ^ (-(2) : ℝ) ≤ 4 * w ^ (-(2) : ℝ) := by
        calc (w + δ) ^ (-(2) : ℝ) ≤ (w / 2) ^ (-(2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hŵ (by norm_num)
          _ = (2 : ℝ) ^ (2 : ℝ) * w ^ (-(2) : ℝ) := by
            rw [Real.div_rpow hw.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hw.le]
            field_simp
          _ = 4 * w ^ (-(2) : ℝ) := by norm_num
      obtain ⟨h0s, -⟩ := hshift w δ ε (by linarith) hδ hε
      calc |airyWindowMass (w + δ) - P0 w|
          ≤ |airyWindowMass (w + δ) - P0 (w + δ)| + |P0 (w + δ) - P0 w| := abs_sub_le _ _ _
        _ ≤ Cp * (4 * w ^ (-(2) : ℝ)) + Cs * ε * w ^ (-(3 / 2) : ℝ) :=
          add_le_add (e1.trans (mul_le_mul_of_nonneg_left e2 hCp.le)) h0s
        _ ≤ _ := by
          have hεw : 0 ≤ ε * w ^ (-(3 / 2) : ℝ) := mul_nonneg hε0 (hpw _)
          have h0 : 0 ≤ (CM0 + 1 + (-airyZero 1)) + 144 * (CM0 + CP0) := by positivity
          nlinarith only [hpw (-(2)), hεw, hCp, hCs, h0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Freg.freg_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms freg_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Freg.shift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_bounds

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Freg
