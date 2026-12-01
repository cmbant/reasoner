module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# FIVE-U package E6, S5 calculus: two elementary integrals

* `int_abs_inv_le`: `∫_u^v (|a - ã| + ρ)⁻¹ da ≤ 2 log(1 + (v - u)/ρ)` (the harmonic-type tail of the shifted-log estimate);
* `int_abs_log_le`: `∫_{ã-r}^{ã+r} |log|a - ã|| da = 2r(1 + |log r|)` for `0 < r ≤ 1`.

Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma int_inv_left {ρ u v ã : ℝ} (hρ : 0 < ρ) (huv : u ≤ v) (h : ã ≤ u) :
    ∫ a in u..v, (|a - ã| + ρ)⁻¹ ≤ Real.log (1 + (v - u) / ρ) := by
  have e : ∫ a in u..v, (|a - ã| + ρ)⁻¹ = ∫ a in u..v, (a - (ã - ρ))⁻¹ := by
    refine integral_congr (fun a ha => ?_)
    rw [uIcc_of_le huv] at ha
    rw [abs_of_nonneg (by linarith [ha.1])]; ring_nf
  rw [e, integral_comp_sub_right (fun x : ℝ => x⁻¹) (ã - ρ), integral_inv_of_pos (by linarith) (by linarith)]
  have h1 : 0 < u - (ã - ρ) := by linarith
  have h2 : 0 < v - (ã - ρ) := by linarith
  refine Real.log_le_log (div_pos h2 h1) ?_
  rw [div_le_iff₀ h1]
  have : (v - u) * (u - (ã - ρ)) / ρ ≥ v - u := by
    rw [ge_iff_le, le_div_iff₀ hρ]
    nlinarith only [h, huv, hρ]
  nlinarith only [this, mul_add (1 : ℝ) ((v - u) / ρ) (u - (ã - ρ)), mul_div_assoc (v - u) (u - (ã - ρ)) ρ,
    show (1 + (v - u) / ρ) * (u - (ã - ρ)) = (u - (ã - ρ)) + (v - u) * (u - (ã - ρ)) / ρ by ring]

lemma int_inv_right {ρ u v ã : ℝ} (hρ : 0 < ρ) (huv : u ≤ v) (h : v ≤ ã) :
    ∫ a in u..v, (|a - ã| + ρ)⁻¹ ≤ Real.log (1 + (v - u) / ρ) := by
  have e : ∫ a in u..v, (|a - ã| + ρ)⁻¹ = ∫ a in u..v, ((ã + ρ) - a)⁻¹ := by
    refine integral_congr (fun a ha => ?_)
    rw [uIcc_of_le huv] at ha
    rw [abs_of_nonpos (by linarith [ha.2])]; ring_nf
  rw [e, integral_comp_sub_left (fun x : ℝ => x⁻¹) (ã + ρ), integral_inv_of_pos (by linarith) (by linarith)]
  have h1 : 0 < (ã + ρ) - v := by linarith
  have h2 : 0 < (ã + ρ) - u := by linarith
  refine Real.log_le_log (div_pos h2 h1) ?_
  rw [div_le_iff₀ h1]
  have : (v - u) * ((ã + ρ) - v) / ρ ≥ v - u := by
    rw [ge_iff_le, le_div_iff₀ hρ]
    nlinarith only [h, huv, hρ]
  nlinarith only [this, show (1 + (v - u) / ρ) * ((ã + ρ) - v) = ((ã + ρ) - v) + (v - u) * ((ã + ρ) - v) / ρ by ring]

lemma int_abs_inv_le {ρ u v ã : ℝ} (hρ : 0 < ρ) (huv : u ≤ v) :
    ∫ a in u..v, (|a - ã| + ρ)⁻¹ ≤ 2 * Real.log (1 + (v - u) / ρ) := by
  have hL : 0 ≤ Real.log (1 + (v - u) / ρ) :=
    Real.log_nonneg (by have : 0 ≤ (v - u) / ρ := div_nonneg (by linarith) hρ.le; linarith)
  have hcont : ∀ u' v' : ℝ, IntervalIntegrable (fun a : ℝ => (|a - ã| + ρ)⁻¹) volume u' v' := by
    intro u' v'
    refine Continuous.intervalIntegrable ?_ _ _
    exact (Continuous.inv₀ ((continuous_id.sub continuous_const).abs.add continuous_const)
      (fun a => by positivity))
  by_cases h1 : ã ≤ u
  · have := int_inv_left hρ huv h1; linarith
  by_cases h2 : v ≤ ã
  · have := int_inv_right hρ huv h2; linarith
  push Not at h1 h2
  rw [← integral_add_adjacent_intervals (hcont u ã) (hcont ã v)]
  have a1 := int_inv_right hρ h1.le le_rfl (ã := ã)
  have a2 := int_inv_left hρ h2.le le_rfl (ã := ã)
  have b1 : Real.log (1 + (ã - u) / ρ) ≤ Real.log (1 + (v - u) / ρ) := by
    refine Real.log_le_log (by have : 0 ≤ (ã - u) / ρ := div_nonneg (by linarith) hρ.le; linarith) ?_
    have : (ã - u) / ρ ≤ (v - u) / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
    linarith
  have b2 : Real.log (1 + (v - ã) / ρ) ≤ Real.log (1 + (v - u) / ρ) := by
    refine Real.log_le_log (by have : 0 ≤ (v - ã) / ρ := div_nonneg (by linarith) hρ.le; linarith) ?_
    have : (v - ã) / ρ ≤ (v - u) / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
    linarith
  linarith

lemma int_abs_log_aux {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ∫ t in (0 : ℝ)..r, |Real.log t| = r - r * Real.log r := by
  have : ∫ t in (0 : ℝ)..r, |Real.log t| = ∫ t in (0 : ℝ)..r, -Real.log t := by
    refine integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hr.le] at ht
    rw [abs_of_nonpos (Real.log_nonpos ht.1 (ht.2.trans hr1))]
  rw [this, intervalIntegral.integral_neg, integral_log]
  simp

lemma int_abs_log_le {r ã : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫ a in (ã - r)..(ã + r), |Real.log (|a - ã|)| = 2 * (r - r * Real.log r) := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun a : ℝ => |Real.log (|a - ã|)|) volume u v := by
    intro u v
    have := (intervalIntegrable_log' (a := u - ã) (b := v - ã)).abs
    have h2 := this.comp_sub_right ã
    simpa [Real.log_abs] using h2
  rw [← integral_add_adjacent_intervals (hi (ã - r) ã) (hi ã (ã + r))]
  have e1 : ∫ a in (ã - r)..ã, |Real.log (|a - ã|)| = ∫ t in (0 : ℝ)..r, |Real.log t| := by
    have : ∫ a in (ã - r)..ã, |Real.log (|a - ã|)| = ∫ a in (ã - r)..ã, |Real.log (ã - a)| := by
      refine integral_congr (fun a ha => ?_)
      show |Real.log (|a - ã|)| = |Real.log (ã - a)|
      rw [Real.log_abs, ← Real.log_neg_eq_log (a - ã)]
      ring_nf
    rw [this, integral_comp_sub_left (fun t : ℝ => |Real.log t|) ã]
    simp
  have e2 : ∫ a in ã..(ã + r), |Real.log (|a - ã|)| = ∫ t in (0 : ℝ)..r, |Real.log t| := by
    have : ∫ a in ã..(ã + r), |Real.log (|a - ã|)| = ∫ a in ã..(ã + r), |Real.log (a - ã)| := by
      refine integral_congr (fun a ha => ?_)
      show |Real.log (|a - ã|)| = |Real.log (a - ã)|
      rw [Real.log_abs]
    rw [this, integral_comp_sub_right (fun t : ℝ => |Real.log t|) ã]
    simp
  rw [e1, e2, int_abs_log_aux hr hr1]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.int_abs_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_abs_inv_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.int_abs_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_abs_log_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
