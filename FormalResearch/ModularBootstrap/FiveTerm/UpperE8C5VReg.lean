module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5PhiReg

/-!
# FIVE-U package E8, part 43: the numerator `cosh πx - √2` of `v_x` is tip-gauge regular (step C5.2d)

`N(x) = cosh(πx) - √2` vanishes at `ξ_*` with `N' = π sinh(πx) ≥ π` there, so `N(x) ≥ π (x - ξ_*)` (`cosh_sub_ge`), and
`RegX ξ_* r N N' N''` (`N_regX`, constant `sinh(π(ξ_*+r)) + π cosh(π(ξ_*+r)) r`).  Then `v = N/(cosh πx + √2)` and `y³ = v^{3/2}` follow from
`RegX.toWeightOn`, `WeightOn.mul`, `WeightOn.rpow`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign OuterStrip

lemma sinh_pi_xiStar : Real.sinh (π * xiStar) = 1 := by
  have h := Real.cosh_sq (π * xiStar)
  rw [cosh_pi_xiStar] at h
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sinh (π * xiStar) := Real.sinh_nonneg_iff.mpr (by have := Real.pi_pos; have := xiStar_pos; positivity)
  nlinarith only [h, h2, h0]

/-- `cosh πx - √2 ≥ π (x - ξ_*)` for `x ≥ ξ_*`. -/
lemma cosh_sub_ge {x : ℝ} (hx : xiStar ≤ x) : π * (x - xiStar) ≤ Real.cosh (π * x) - √2 := by
  set h : ℝ → ℝ := fun x => Real.cosh (π * x) - √2 - π * (x - xiStar) with hh
  have hd : ∀ x : ℝ, HasDerivAt h (Real.sinh (π * x) * π - π) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => π * x) π x := by simpa using (hasDerivAt_id x).const_mul π
    have := (((Real.hasDerivAt_cosh (π * x)).comp x h1).sub_const √2).sub (((hasDerivAt_id x).sub_const xiStar).const_mul π)
    refine this.congr_deriv ?_
    simp
  have hmono : MonotoneOn h (Ici xiStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(hd x).deriv]
    have hx' : xiStar < x := by simpa using hx
    have : Real.sinh (π * xiStar) ≤ Real.sinh (π * x) :=
      Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hx'.le Real.pi_pos.le)
    rw [sinh_pi_xiStar] at this
    nlinarith only [this, Real.pi_pos]
  have h0 : h xiStar = 0 := by simp [hh, cosh_pi_xiStar]
  have := hmono (show xiStar ∈ Ici xiStar from le_rfl) (show x ∈ Ici xiStar from hx) hx
  rw [h0] at this
  simp only [hh] at this
  linarith only [this]

/-- **`N = cosh πx - √2` is tip-gauge regular.** -/
theorem N_regX {r : ℝ} (hr : 0 < r) :
    RegX xiStar r (fun x => Real.cosh (π * x) - √2) (fun x => π * Real.sinh (π * x))
      (fun x => π ^ 2 * Real.cosh (π * x))
      (Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r) := by
  have hpi := Real.pi_pos
  have hxi := xiStar_pos
  have hK1 : 0 ≤ Real.sinh (π * (xiStar + r)) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hK2 := Real.cosh_pos (π * (xiStar + r))
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => π * x) π x := fun x => by simpa using (hasDerivAt_id x).const_mul π
  refine ⟨by positivity, fun x _ _ => ?_, fun x _ _ => ?_, fun x h1' _ => ?_, fun x h1' h2 => ?_, fun x h1' h2 => ?_⟩
  · have := ((Real.hasDerivAt_cosh (π * x)).comp x (h1 x)).sub_const √2
    exact this.congr_deriv (by ring)
  · have := ((Real.hasDerivAt_sinh (π * x)).comp x (h1 x)).const_mul π
    exact this.congr_deriv (by ring)
  · have := cosh_sub_ge h1'.le
    have : 0 < π * (x - xiStar) := mul_pos hpi (by linarith)
    linarith only [‹π * (x - xiStar) ≤ _›, this]
  · have hρ : 0 < x - xiStar := by linarith
    have hN := cosh_sub_ge h1'.le
    have hx0 : 0 < x := hxi.trans h1'
    have hs0 : 0 ≤ Real.sinh (π * x) := Real.sinh_nonneg_iff.mpr (mul_nonneg hpi.le hx0.le)
    have hs1 : Real.sinh (π * x) ≤ Real.sinh (π * (xiStar + r)) :=
      Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left h2 hpi.le)
    rw [abs_of_nonneg (mul_nonneg hpi.le hs0), le_div_iff₀ hρ]
    have hr' : 0 < Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r + 0 := by positivity
    have hC : 0 ≤ Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r := by positivity
    calc π * Real.sinh (π * x) * (x - xiStar) ≤ Real.sinh (π * (xiStar + r)) * (π * (x - xiStar)) := by
          nlinarith only [mul_le_mul_of_nonneg_right hs1 (mul_pos hpi hρ).le]
      _ ≤ (Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r) * (π * (x - xiStar)) := by
          nlinarith only [mul_nonneg (mul_nonneg hpi.le hK2.le) hr.le, mul_pos hpi hρ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hN hC
  · have hρ : 0 < x - xiStar := by linarith
    have hN := cosh_sub_ge h1'.le
    have hx0 : 0 < x := hxi.trans h1'
    have hc1 : Real.cosh (π * x) ≤ Real.cosh (π * (xiStar + r)) := by
      rw [Real.cosh_le_cosh, abs_of_pos (mul_pos hpi hx0), abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left h2 hpi.le
    have hr2 : x - xiStar ≤ r := by linarith
    rw [abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
    have hC : 0 ≤ Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r := by positivity
    have e1 : π ^ 2 * Real.cosh (π * x) * (x - xiStar) ^ 2 ≤ π * Real.cosh (π * (xiStar + r)) * r * (π * (x - xiStar)) := by
      have a1 : π ^ 2 * Real.cosh (π * x) ≤ π ^ 2 * Real.cosh (π * (xiStar + r)) :=
        mul_le_mul_of_nonneg_left hc1 (sq_nonneg π)
      have a2 : (x - xiStar) ^ 2 ≤ r * (x - xiStar) := by nlinarith only [hr2, hρ]
      calc π ^ 2 * Real.cosh (π * x) * (x - xiStar) ^ 2 ≤ π ^ 2 * Real.cosh (π * (xiStar + r)) * (r * (x - xiStar)) :=
            mul_le_mul a1 a2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    calc π ^ 2 * Real.cosh (π * x) * (x - xiStar) ^ 2 ≤ π * Real.cosh (π * (xiStar + r)) * r * (π * (x - xiStar)) := e1
      _ ≤ (Real.sinh (π * (xiStar + r)) + π * Real.cosh (π * (xiStar + r)) * r) * (π * (x - xiStar)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.sinh_nonneg_iff.mpr (show 0 ≤ π * (xiStar + r) by positivity)]) (mul_pos hpi hρ).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hN hC

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.N_regX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms N_regX

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
