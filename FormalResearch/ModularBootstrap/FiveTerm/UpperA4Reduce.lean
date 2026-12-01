module

public import Mathlib
public import FormalResearch.ModularBootstrap.Upper.Membership.DecayIntegrability

/-!
# FIVE-U assembly A4, prologue: the `t`-window of `c13_regionI` in the variable `x` (Lemma C13 (3))

`c13_regionI` asks `g(t) ≥ 0` for `c x_1²/3 + C_1 c^{-1} log c ≤ t ≤ c x_split²/3`.  The TeX proves the positivity
for `x ∈ [χ'_1 + C c^{-2} log c, x_split]` and passes to `t` ("hence for all `t ∈ [t(χ'_1) + C'_1 c^{-1} log c, ...]`").
This module is that passage: `x = xOf c t = √(3t/c)` lies in `[x_1 + (3 C_1/(2 x_s)) c^{-2} log c, x_s]`.
Class: proved.
-/

@[expose] public section

open Real
open FormalResearch.ModularBootstrap.Upper.Membership

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4

/-- The `t`-window of `c13_regionI` is the `x`-window `[x_1 + (3 C_1/(2 x_s)) c^{-2} log c, x_s]`, `x = √(3t/c)`
(`C_1 ≥ 0`, `0 < x_1`, `c > 0`, `log c ≥ 0`). -/
theorem x_window {c x1 xs C1 t : ℝ} (hc : 0 < c) (hx1 : 0 < x1) (hlog : 0 ≤ Real.log c) (hC1 : 0 ≤ C1)
    (hlo : c / 3 * x1 ^ 2 + C1 * c ^ (-1 : ℝ) * Real.log c ≤ t) (hhi : t ≤ c / 3 * xs ^ 2) :
    x1 ≤ xOf c t ∧ xOf c t ≤ |xs| ∧
      x1 + 3 * C1 / (2 * |xs|) * (c ^ (-2 : ℝ) * Real.log c) ≤ xOf c t := by
  have hl : 0 ≤ C1 * c ^ (-1 : ℝ) * Real.log c := by
    have : 0 ≤ c ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hc _).le
    positivity
  have ht0 : 0 ≤ t := le_trans (by positivity) hlo
  set x : ℝ := xOf c t with hxd
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 3 * t / c := Real.sq_sqrt (by positivity)
  have hx1x : x1 ≤ x := by
    refine le_of_sq_le_sq ?_ hx0
    rw [hx2, le_div_iff₀ hc]; nlinarith only [hlo, hl]
  have hxxs : x ≤ |xs| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [hx2, sq_abs, div_le_iff₀ hc]; nlinarith only [hhi]
  refine ⟨hx1x, hxxs, ?_⟩
  have hxs0 : 0 < |xs| := lt_of_lt_of_le hx1 (hx1x.trans hxxs)
  have hr : c ^ (-1 : ℝ) = c⁻¹ := Real.rpow_neg_one c
  have hr2 : c ^ (-2 : ℝ) = c⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast, inv_pow]
  rw [hr] at hlo
  rw [hr2]
  -- x² - x1² ≥ 3 C1 c⁻¹ log c / c
  have h1 : x1 ^ 2 + 3 * (C1 * c⁻¹ * Real.log c) / c ≤ x ^ 2 := by
    rw [hx2, ← sub_nonneg]
    have : 3 * t / c - (x1 ^ 2 + 3 * (C1 * c⁻¹ * Real.log c) / c) = 3 * (t - (c / 3 * x1 ^ 2 +
        C1 * c⁻¹ * Real.log c)) / c := by field_simp
    rw [this]; exact div_nonneg (by linarith only [hlo]) hc.le
  have h2 : (x + x1) * (x - x1) ≥ 3 * (C1 * c⁻¹ * Real.log c) / c := by nlinarith only [h1]
  have h3 : 3 * (C1 * c⁻¹ * Real.log c) / c = 3 * C1 * (c⁻¹ ^ 2 * Real.log c) := by
    field_simp
  have hxm : x + x1 ≤ 2 * |xs| := by linarith only [hx1x, hxxs]
  have hxm0 : 0 < x + x1 := by linarith only [hx1, hx1x]
  have hq : 0 ≤ c⁻¹ ^ 2 * Real.log c := by positivity
  have h4 : 2 * |xs| * (x - x1) ≥ 3 * C1 * (c⁻¹ ^ 2 * Real.log c) := by
    have hd : 0 ≤ x - x1 := by linarith only [hx1x]
    nlinarith only [h2, h3, hxm, hd]
  rw [← sub_nonneg]
  have : x - (x1 + 3 * C1 / (2 * |xs|) * (c⁻¹ ^ 2 * Real.log c)) =
      (2 * |xs| * (x - x1) - 3 * C1 * (c⁻¹ ^ 2 * Real.log c)) / (2 * |xs|) := by
    field_simp; ring
  rw [this]
  exact div_nonneg (by linarith only [h4]) (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.x_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms x_window

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4
