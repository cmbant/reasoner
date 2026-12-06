module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A5 defect, structural route: from a smooth `Q` to the pointwise bound `ε` of `fp_matching`

The I1/macro part of the defect is `a w^{-5/2} Q(w)` (`UpperA5FPMacro.defect_algebra`) with `Q` smooth.  Its odd-Laurent constants are
`c1 = a Q(0)`, `c2 = a Q'(0)`.  Near the tip (`w ≤ w1`) a second-derivative bound `|Q''| ≤ M` gives remainder `a M w^{-1/2}`; on the band
(`w ≥ w1`) a bound `|Q - Q(0) - Q'(0) w| ≤ K w + K' w²` gives `a (K w^{-3/2} + K' w^{-1/2})`.  `defectEps` is the piecewise majorant:
integrable on `[0, W]` with `∫ ≤ 2 a M √w1 + 2 a K w1^{-1/2} + 2 a K' √W`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect

open UpperA5FPRho

/-- The piecewise majorant. -/
noncomputable def defectEps (a M K K' w1 w : ℝ) : ℝ :=
  if w ≤ w1 then a * M * w ^ (-(1 / 2) : ℝ) else a * (K * w ^ (-(3 / 2) : ℝ) + K' * w ^ (-(1 / 2) : ℝ))

theorem near_bound {Q : ℝ → ℝ} (hQ : ContDiff ℝ 2 Q) {a M w1 w : ℝ} (ha : 0 ≤ a)
    (hM : ∀ z ∈ Icc (0 : ℝ) w1, |deriv (deriv Q) z| ≤ M) (hw : w ∈ Ioc (0 : ℝ) w1) :
    |a * w ^ (-(5 / 2) : ℝ) * Q w - a * Q 0 * w ^ (-(5 / 2) : ℝ) - a * deriv Q 0 * w ^ (-(3 / 2) : ℝ)| ≤
      a * M * w ^ (-(1 / 2) : ℝ) := by
  have hw0 : 0 < w := hw.1
  have ht := (taylor_two hQ (M := M) (t := w) (fun z hz => hM z (by
    rw [uIcc_of_le hw0.le] at hz; exact ⟨hz.1, hz.2.trans hw.2⟩))).2
  have h5 : 0 < w ^ (-(5 / 2) : ℝ) := Real.rpow_pos_of_pos hw0 _
  have h3 : w ^ (-(3 / 2) : ℝ) = w ^ (-(5 / 2) : ℝ) * w := by
    rw [show (-(3 / 2) : ℝ) = -(5 / 2) + 1 by norm_num, Real.rpow_add hw0, Real.rpow_one]
  have h1 : w ^ (-(1 / 2) : ℝ) = w ^ (-(5 / 2) : ℝ) * w ^ 2 := by
    rw [show (-(1 / 2) : ℝ) = -(5 / 2) + (2 : ℕ) by norm_num, Real.rpow_add hw0, Real.rpow_natCast]
  rw [h1, h3]
  have : a * w ^ (-(5 / 2) : ℝ) * Q w - a * Q 0 * w ^ (-(5 / 2) : ℝ) - a * deriv Q 0 * (w ^ (-(5 / 2) : ℝ) * w) =
      a * w ^ (-(5 / 2) : ℝ) * (Q w - Q 0 - deriv Q 0 * w) := by ring
  rw [this, abs_mul, abs_of_nonneg (mul_nonneg ha h5.le)]
  calc a * w ^ (-(5 / 2) : ℝ) * |Q w - Q 0 - deriv Q 0 * w| ≤ a * w ^ (-(5 / 2) : ℝ) * (M * w ^ 2) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg ha h5.le)
    _ = a * M * (w ^ (-(5 / 2) : ℝ) * w ^ 2) := by ring

theorem far_bound {Q : ℝ → ℝ} {a K K' w : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    (hR : |Q w - Q 0 - deriv Q 0 * w| ≤ K * w + K' * w ^ 2) :
    |a * w ^ (-(5 / 2) : ℝ) * Q w - a * Q 0 * w ^ (-(5 / 2) : ℝ) - a * deriv Q 0 * w ^ (-(3 / 2) : ℝ)| ≤
      a * (K * w ^ (-(3 / 2) : ℝ) + K' * w ^ (-(1 / 2) : ℝ)) := by
  have h5 : 0 < w ^ (-(5 / 2) : ℝ) := Real.rpow_pos_of_pos hw _
  have h3 : w ^ (-(3 / 2) : ℝ) = w ^ (-(5 / 2) : ℝ) * w := by
    rw [show (-(3 / 2) : ℝ) = -(5 / 2) + 1 by norm_num, Real.rpow_add hw, Real.rpow_one]
  have h1 : w ^ (-(1 / 2) : ℝ) = w ^ (-(5 / 2) : ℝ) * w ^ 2 := by
    rw [show (-(1 / 2) : ℝ) = -(5 / 2) + (2 : ℕ) by norm_num, Real.rpow_add hw, Real.rpow_natCast]
  rw [h1, h3]
  have : a * w ^ (-(5 / 2) : ℝ) * Q w - a * Q 0 * w ^ (-(5 / 2) : ℝ) - a * deriv Q 0 * (w ^ (-(5 / 2) : ℝ) * w) =
      a * w ^ (-(5 / 2) : ℝ) * (Q w - Q 0 - deriv Q 0 * w) := by ring
  rw [this, abs_mul, abs_of_nonneg (mul_nonneg ha h5.le)]
  calc a * w ^ (-(5 / 2) : ℝ) * |Q w - Q 0 - deriv Q 0 * w| ≤ a * w ^ (-(5 / 2) : ℝ) * (K * w + K' * w ^ 2) :=
        mul_le_mul_of_nonneg_left hR (mul_nonneg ha h5.le)
    _ = a * (K * (w ^ (-(5 / 2) : ℝ) * w) + K' * (w ^ (-(5 / 2) : ℝ) * w ^ 2)) := by ring

/-- The pointwise defect bound of `fp_matching` for the `a w^{-5/2} Q` part on all of `(0, W]`. -/
theorem defect_pointwise {Q : ℝ → ℝ} (hQ : ContDiff ℝ 2 Q) {a M K K' w1 W : ℝ} (ha : 0 ≤ a)
    (hM : ∀ z ∈ Icc (0 : ℝ) w1, |deriv (deriv Q) z| ≤ M)
    (hR : ∀ w ∈ Icc w1 W, |Q w - Q 0 - deriv Q 0 * w| ≤ K * w + K' * w ^ 2) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) W) :
    |a * w ^ (-(5 / 2) : ℝ) * Q w - a * Q 0 * w ^ (-(5 / 2) : ℝ) - a * deriv Q 0 * w ^ (-(3 / 2) : ℝ)| ≤
      defectEps a M K K' w1 w := by
  unfold defectEps
  split_ifs with h
  · exact near_bound hQ ha hM ⟨hw.1, h⟩
  · exact far_bound ha hw.1 (hR w ⟨(not_le.mp h).le, hw.2⟩)

/-! ### Integral of the majorant -/

theorem defectEps_integral {a M K K' w1 W : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hw1 : 0 < w1) (hW : w1 ≤ W) :
    IntervalIntegrable (defectEps a M K K' w1) volume 0 W ∧
      ∫ w in (0 : ℝ)..W, defectEps a M K K' w1 w ≤
        2 * a * M * Real.sqrt w1 + 2 * a * K * (w1 ^ (-(1 / 2) : ℝ)) + 2 * a * K' * Real.sqrt W := by
  have hW0 : 0 < W := hw1.trans_le hW
  have hr12 : ∀ t : ℝ, IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2) : ℝ)) volume 0 t := fun t =>
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr32 : IntervalIntegrable (fun w : ℝ => w ^ (-(3 / 2) : ℝ)) volume w1 W :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le hW]; exact fun h => absurd h.1 (not_le.mpr hw1)))
  have hr12' : IntervalIntegrable (fun w : ℝ => w ^ (-(1 / 2) : ℝ)) volume w1 W :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le hW]; exact fun h => absurd h.1 (not_le.mpr hw1)))
  set g1 : ℝ → ℝ := fun w => a * M * w ^ (-(1 / 2) : ℝ) with hg1
  set g2 : ℝ → ℝ := fun w => a * (K * w ^ (-(3 / 2) : ℝ) + K' * w ^ (-(1 / 2) : ℝ)) with hg2
  have hi1 : IntervalIntegrable g1 volume 0 w1 := (hr12 w1).const_mul (a * M)
  have hi2 : IntervalIntegrable g2 volume w1 W :=
    ((hr32.const_mul K).add (hr12'.const_mul K')).const_mul a
  have he1 : (uIoo (0 : ℝ) w1).EqOn (defectEps a M K K' w1) g1 := by
    intro w hw
    rw [uIoo_of_le hw1.le] at hw
    simp only [defectEps, hw.2.le, ite_true, hg1]
  have he2 : (uIoo w1 W).EqOn (defectEps a M K K' w1) g2 := by
    intro w hw
    rw [uIoo_of_le hW] at hw
    simp only [defectEps, not_le.mpr hw.1, ite_false, hg2]
  have hI1 : IntervalIntegrable (defectEps a M K K' w1) volume 0 w1 :=
    hi1.congr_uIoo (fun w hw => (he1 hw).symm)
  have hI2 : IntervalIntegrable (defectEps a M K K' w1) volume w1 W :=
    hi2.congr_uIoo (fun w hw => (he2 hw).symm)
  refine ⟨hI1.trans hI2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
    intervalIntegral.integral_congr_uIoo he1, intervalIntegral.integral_congr_uIoo he2]
  have n12 : -1 < (-(1 / 2) : ℝ) := by norm_num
  have e1 : ∫ w in (0 : ℝ)..w1, g1 w = 2 * a * M * Real.sqrt w1 := by
    simp only [hg1]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl n12)]
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    ring
  have e2 : ∫ w in w1..W, g2 w = a * (K * (2 * (w1 ^ (-(1 / 2) : ℝ) - W ^ (-(1 / 2) : ℝ))) +
      K' * (2 * (Real.sqrt W - Real.sqrt w1))) := by
    simp only [hg2]
    have h0 : (0 : ℝ) ∉ Set.uIcc w1 W := by
      rw [uIcc_of_le hW]; exact fun h => absurd h.1 (not_le.mpr hw1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hr32.const_mul K) (hr12'.const_mul K'),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, h0⟩), integral_rpow (Or.inl n12)]
    rw [show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num, show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [e1, e2]
  have hWp : 0 ≤ W ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hW0.le _
  have hs : 0 ≤ Real.sqrt w1 := Real.sqrt_nonneg _
  have : 0 ≤ a * K * W ^ (-(1 / 2) : ℝ) := by positivity
  have : 0 ≤ a * K' * Real.sqrt w1 := by positivity
  nlinarith only [this, ‹0 ≤ a * K * W ^ (-(1 / 2) : ℝ)›]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect.near_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect.far_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect.defect_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_pointwise

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect.defectEps_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defectEps_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPDefect
