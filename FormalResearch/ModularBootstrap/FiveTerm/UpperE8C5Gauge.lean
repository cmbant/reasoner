module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Pw

/-!
# FIVE-U package E8, part 38: tip-gauge regularity in `x` and its transfer to `WeightOn` (step C5.2d)

`RegX x0 r f f1 f2 C`: on `x0 < x ≤ x0 + r` the function `f` is positive with `|f'| ≤ C f/(x - x0)`, `|f''| ≤ C f/(x - x0)²`
(regularity relative to the tip gauge `ρ = x - ξ_*`, the form of `logRdel_deriv_bound`, `tau_window`).

`RegX.toWeightOn`: in the variable `s = r/(x - x0) ∈ [1, ∞)` the same function is a `WeightOn` function (constant `3C`).  So
the calculus of `WeightOn` (`mul`, `add`, `rpow`, `perturb`) is a calculus of tip-gauge regular functions, and the final composition with
the site curve `a ↦ s(a) = r/(χ̃(a) - ξ_*)` is `weightOn_comp` with the gauge `ρ(s) = s`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- Tip-gauge regularity on `(x0, x0 + r]`. -/
structure RegX (x0 r : ℝ) (f f1 f2 : ℝ → ℝ) (C : ℝ) : Prop where
  c0 : 0 ≤ C
  d0 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → HasDerivAt f (f1 x) x
  d1 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → HasDerivAt f1 (f2 x) x
  pos : ∀ x : ℝ, x0 < x → x ≤ x0 + r → 0 < f x
  b1 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → |f1 x| ≤ C * f x / (x - x0)
  b2 : ∀ x : ℝ, x0 < x → x ≤ x0 + r → |f2 x| ≤ C * f x / (x - x0) ^ 2

/-- **Transfer to the variable `s = r/(x - x0)`.** -/
theorem RegX.toWeightOn {x0 r : ℝ} {f f1 f2 : ℝ → ℝ} {C : ℝ} (hr : 0 < r) (h : RegX x0 r f f1 f2 C) (A : ℝ) :
    WeightOn A (fun s => f (x0 + r / s)) (fun s => -(f1 (x0 + r / s)) * r / s ^ 2)
      (fun s => f2 (x0 + r / s) * r ^ 2 / s ^ 4 + 2 * f1 (x0 + r / s) * r / s ^ 3) (3 * C) := by
  have hC := h.c0
  have hx : ∀ s : ℝ, 1 ≤ s → x0 < x0 + r / s ∧ x0 + r / s ≤ x0 + r := fun s hs => by
    have hs0 : 0 < s := by linarith
    refine ⟨by have : 0 < r / s := by positivity
               linarith, ?_⟩
    have : r / s ≤ r := div_le_self hr.le hs
    linarith
  have hxd : ∀ s : ℝ, 1 ≤ s → HasDerivAt (fun s => x0 + r / s) (-r / s ^ 2) s := fun s hs => by
    have hs0 : 0 < s := by linarith
    have := ((hasDerivAt_inv hs0.ne').const_mul r).const_add x0
    refine this.congr_deriv ?_
    field_simp
  have hd0 : ∀ s : ℝ, 1 ≤ s → HasDerivAt (fun s => f (x0 + r / s)) (-(f1 (x0 + r / s)) * r / s ^ 2) s :=
    fun s hs => by
    have := (h.d0 _ (hx s hs).1 (hx s hs).2).comp s (hxd s hs)
    refine this.congr_deriv ?_
    ring
  refine ⟨by positivity, fun s hs _ => hd0 s hs, fun s hs _ => ?_, fun s hs _ => h.pos _ (hx s hs).1 (hx s hs).2,
    fun s hs _ => ?_, fun s hs _ => ?_⟩
  · have hs0 : 0 < s := by linarith
    have h1 : HasDerivAt (fun s => f1 (x0 + r / s)) (f2 (x0 + r / s) * (-r / s ^ 2)) s :=
      (h.d1 _ (hx s hs).1 (hx s hs).2).comp s (hxd s hs)
    have h4 : HasDerivAt (fun s => -(f1 (x0 + r / s)) * r) (-(f2 (x0 + r / s) * (-r / s ^ 2)) * r) s :=
      h1.neg.mul_const r
    have h3 := h4.div (hasDerivAt_pow 2 s) (by positivity)
    refine h3.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp
    ring
  · have hs0 : 0 < s := by linarith
    obtain ⟨hx1, hx2⟩ := hx s hs
    have e1 := h.b1 _ hx1 hx2
    have hρ : x0 + r / s - x0 = r / s := by ring
    rw [hρ] at e1
    have hfp := h.pos _ hx1 hx2
    rw [le_div_iff₀ (by positivity)] at e1
    have e1' : |f1 (x0 + r / s)| * r ≤ C * f (x0 + r / s) * s := by
      have := mul_le_mul_of_nonneg_right e1 hs0.le
      have h5 : |f1 (x0 + r / s)| * (r / s) * s = |f1 (x0 + r / s)| * r := by field_simp
      linarith only [this, h5]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2)]
    rw [le_div_iff₀ hs0]
    calc |f1 (x0 + r / s)| * r / s ^ 2 * s = |f1 (x0 + r / s)| * r / s := by field_simp
      _ ≤ C * f (x0 + r / s) * s / s := by gcongr
      _ = C * f (x0 + r / s) := by field_simp
      _ ≤ 3 * C * f (x0 + r / s) := by nlinarith only [mul_nonneg hC hfp.le]
  · have hs0 : 0 < s := by linarith
    obtain ⟨hx1, hx2⟩ := hx s hs
    have e1 := h.b1 _ hx1 hx2
    have e2 := h.b2 _ hx1 hx2
    have hρ : x0 + r / s - x0 = r / s := by ring
    rw [hρ] at e1 e2
    have hfp := h.pos _ hx1 hx2
    set F := f (x0 + r / s) with hF
    set g1 := f1 (x0 + r / s) with hg1
    set g2 := f2 (x0 + r / s) with hg2
    have e1' : |g1| * r ≤ C * F * s := by
      rw [le_div_iff₀ (by positivity)] at e1
      have := mul_le_mul_of_nonneg_right e1 hs0.le
      have h5 : |g1| * (r / s) * s = |g1| * r := by field_simp
      linarith only [this, h5]
    have e2' : |g2| * r ^ 2 ≤ C * F * s ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at e2
      have := mul_le_mul_of_nonneg_right e2 (sq_nonneg s)
      have h5 : |g2| * (r / s) ^ 2 * s ^ 2 = |g2| * r ^ 2 := by field_simp
      linarith only [this, h5]
    rw [le_div_iff₀ (by positivity)]
    have hs4 : (0 : ℝ) < s ^ 4 := by positivity
    have hs3 : (0 : ℝ) < s ^ 3 := by positivity
    have t1 : |g2 * r ^ 2 / s ^ 4| ≤ C * F / s ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2), abs_of_pos hs4, div_le_div_iff₀ hs4 (by positivity)]
      nlinarith only [e2', hs0, mul_nonneg (mul_nonneg hC hfp.le) (sq_nonneg s)]
    have t2 : |2 * g1 * r / s ^ 3| ≤ 2 * (C * F) / s ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hs3, abs_of_pos (two_pos : (0 : ℝ) < 2),
        div_le_div_iff₀ hs3 (by positivity)]
      nlinarith only [e1', hs0, mul_nonneg (mul_nonneg hC hfp.le) hs0.le]
    have hsplit : g2 * r ^ 2 / s ^ 4 + 2 * g1 * r / s ^ 3 = g2 * r ^ 2 / s ^ 4 + 2 * g1 * r / s ^ 3 := rfl
    calc |g2 * r ^ 2 / s ^ 4 + 2 * g1 * r / s ^ 3| * s ^ 2
        ≤ (C * F / s ^ 2 + 2 * (C * F) / s ^ 2) * s ^ 2 := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add t1 t2)
      _ = 3 * C * F := by field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.RegX.toWeightOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegX.toWeightOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
