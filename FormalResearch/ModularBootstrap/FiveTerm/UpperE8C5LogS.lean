module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogReg

/-!
# FIVE-U package E8, part 88: `log S` is `π`-Lipschitz (step C5.3 (1c) / cell algebra)

`logS_lip`: for `a, b > 0`, `S(x) = sinh(π x)/(π x)`: `|log S(a) - log S(b)| ≤ π |a - b|`.  The derivative of `log S` is
`π coth(π x) - 1/x ∈ [0, π]` (`y coth y ≥ 1` and `y e^{-y} ≤ sinh y`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma logS_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (Real.sinh (π * y) / (π * y)))
      (π * Real.cosh (π * x) / Real.sinh (π * x) - 1 / x) x := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
  have h1 : HasDerivAt (fun y : ℝ => π * y) π x := by simpa using (hasDerivAt_id x).const_mul π
  have h2 : HasDerivAt (fun y : ℝ => Real.sinh (π * y)) (Real.cosh (π * x) * π) x :=
    (Real.hasDerivAt_sinh (π * x)).comp x h1
  have h3 := (h2.div h1 (by positivity)).log (by simp only [Pi.div_apply]; positivity)
  refine h3.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

lemma logS_deriv_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ π * Real.cosh (π * x) / Real.sinh (π * x) - 1 / x ∧
      π * Real.cosh (π * x) / Real.sinh (π * x) - 1 / x ≤ π := by
  have hpi := Real.pi_pos
  have hy : 0 < π * x := by positivity
  have hs : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr hy
  have hsc := sinh_le_mul_cosh hy.le
  have hex : π * x ≤ Real.exp (π * x) * Real.sinh (π * x) := by
    have e : Real.exp (π * x) * Real.sinh (π * x) = (Real.exp (2 * (π * x)) - 1) / 2 := by
      rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]; simp [two_mul]
    rw [e]
    have := Real.add_one_le_exp (2 * (π * x))
    linarith only [this]
  have hcs : Real.cosh (π * x) = Real.sinh (π * x) + Real.exp (-(π * x)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hee : Real.exp (π * x) * Real.exp (-(π * x)) = 1 := by rw [← Real.exp_add]; simp
  have hep := Real.exp_pos (-(π * x))
  have e1 : π * Real.cosh (π * x) / Real.sinh (π * x) - 1 / x =
      (π * x * Real.cosh (π * x) - Real.sinh (π * x)) / (x * Real.sinh (π * x)) := by
    field_simp
  rw [e1]
  constructor
  · exact div_nonneg (by nlinarith only [hsc]) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    rw [hcs]
    have : π * x * Real.exp (-(π * x)) ≤ Real.sinh (π * x) := by
      have h := mul_le_mul_of_nonneg_left hex hep.le
      have e : Real.exp (-(π * x)) * (Real.exp (π * x) * Real.sinh (π * x)) = Real.sinh (π * x) := by
        rw [← mul_assoc, mul_comm (Real.exp (-(π * x))), hee, one_mul]
      linarith only [h, e, mul_comm (Real.exp (-(π * x))) (π * x)]
    nlinarith only [this, hs]

lemma logS_lip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (Real.sinh (π * a) / (π * a)) - Real.log (Real.sinh (π * b) / (π * b))| ≤ π * |a - b| := by
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => Real.log (Real.sinh (π * y) / (π * y)))
      (π * Real.cosh (π * z) / Real.sinh (π * z) - 1 / z) (Ioi 0) z := fun z hz =>
    (logS_deriv (mem_Ioi.mp hz)).hasDerivWithinAt
  have hbd : ∀ z ∈ Ioi (0 : ℝ), ‖π * Real.cosh (π * z) / Real.sinh (π * z) - 1 / z‖ ≤ π := fun z hz => by
    obtain ⟨h0, h1⟩ := logS_deriv_bounds (mem_Ioi.mp hz)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Ioi 0) (mem_Ioi.mpr hb) (mem_Ioi.mpr ha)
  simpa only [Real.norm_eq_abs] using this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.logS_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logS_lip

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
