module

public import FormalResearch.ModularBootstrap.Mixtures.JetsOuter
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA1Amp

/-!
# The arc modulus `W_edge^{(w,A)}` of `G_outer^{(w,A)}` (`ctu:jets`, `ctu:moduli`)

`constant_term_universality.tex`, `ctu:moduli`: `|G_outer^{(w,A)}(e^{-iψ})| = W_edge^{(w,A)}(y)` with
`W_edge = (|b_x|/ξ_*)^{w-1/2} (A(x)/A(ξ_*)) √y (1+y²)^{3/2} / (2√2 (1-y²) √(1+6y²+y⁴))`, `|b_x| = √(v_x² + 1/4)`.
It follows from the slit modulus `goutWA_modulus` and the coupling `goutWA_coupling` with the explicit edge kernel.
Proved.
-/

@[expose] public section

open Complex Set
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.Mixtures

lemma sqrt_alg_edge {x ξ β y : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (hβ : 0 < β) (hy : 0 < y) :
    √(x / ξ) * √(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2) =
      √(β / ξ) * √y * ((1 + y ^ 2) * √(1 + y ^ 2)) / (2 * √2) := by
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have lhs_nn : 0 ≤ √(x / ξ) * √(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2) := by
    positivity
  have rhs_nn : 0 ≤ √(β / ξ) * √y * ((1 + y ^ 2) * √(1 + y ^ 2)) / (2 * √2) := by positivity
  refine (sq_eq_sq₀ lhs_nn rhs_nn).1 ?_
  have s1 : √(x / ξ) ^ 2 = x / ξ := Real.sq_sqrt (by positivity)
  have s2 : √(β / (x * (2 * y / (1 + y ^ 2)))) ^ 2 = β / (x * (2 * y / (1 + y ^ 2))) :=
    Real.sq_sqrt (by positivity)
  have s3 : √(β / ξ) ^ 2 = β / ξ := Real.sq_sqrt (by positivity)
  have s4 : √y ^ 2 = y := Real.sq_sqrt hy.le
  have s5 : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt hy2.le
  have s6 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 : (√(x / ξ) * √(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2)) ^ 2 =
      √(x / ξ) ^ 2 * √(β / (x * (2 * y / (1 + y ^ 2)))) ^ 2 * y ^ 6 * (1 + y ^ 2) ^ 2 / (2 * y ^ 2) ^ 2 := by
    field_simp
  have e2 : (√(β / ξ) * √y * ((1 + y ^ 2) * √(1 + y ^ 2)) / (2 * √2)) ^ 2 =
      √(β / ξ) ^ 2 * √y ^ 2 * ((1 + y ^ 2) ^ 2 * √(1 + y ^ 2) ^ 2) / (2 ^ 2 * √2 ^ 2) := by
    field_simp
  rw [e1, e2, s1, s2, s3, s4, s5, s6]
  field_simp

/-- **`ctu:moduli`, the arc modulus** `|G_outer^{(w,A)}(e^{-iψ})| = W_edge^{(w,A)}(y)`, `0 < y < 1`, `e^{-iψ} = conj (wPt y)`. -/
theorem goutWA_edge_modulus (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖GoutWA w A (starRingEnd ℂ (wPt y))‖ =
      (√(vOf y ^ 2 + 1 / 4) / xiStar) ^ ((w : ℝ) - 1 / 2) * (A (xOf y) / A xiStar) *
        (√y * (1 + y ^ 2) ^ (3 / 2 : ℝ)) / (2 * √2 * (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) := by
  obtain ⟨hy0, hy1⟩ := hy
  have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  have hx : 0 < xOf y := xOf_pos hyI
  have hξ : 0 < xiStar := xiStar_pos
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hy3 : 0 < 1 - y ^ 2 := by nlinarith
  have hP : 0 < 1 + 6 * y ^ 2 + y ^ 4 := by positivity
  set β : ℝ := √(vOf y ^ 2 + 1 / 4) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.mpr (by positivity)
  set x : ℝ := xOf y with hxdef
  have hbn : ‖(vOf y : ℂ) + Complex.I / 2‖ = β := by
    rw [show ((vOf y : ℝ) : ℂ) + Complex.I / 2 = ((vOf y : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_add_mul_I]
    congr 2; ring
  -- norm of the kernel
  have hKW : ‖KedgeW w y‖ = (β / (x * (2 * y / (1 + y ^ 2)))) ^ (1 / 2 : ℝ) * y ^ 3 * (β / x) ^ (w - 1) := by
    unfold KedgeW
    rw [norm_mul, UpperA1.norm_Kedge hyI, norm_pow, UpperE3.slitVal_eq_negI_b hyI, norm_div, norm_mul, norm_neg,
      Complex.norm_I, one_mul, hbn, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hcoup := congrArg norm (goutWA_coupling w hA hyI)
  rw [norm_mul, norm_mul, norm_mul, goutWA_modulus w hw hA hyI, hKW, norm_wPt, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * y ^ 2 / (1 + y ^ 2))] at hcoup
  have hnorm : ‖GoutWA w A (starRingEnd ℂ (wPt y))‖ =
      WslitWA w A y * ((β / (x * (2 * y / (1 + y ^ 2)))) ^ (1 / 2 : ℝ) * y ^ 3 * (β / x) ^ (w - 1)) *
        (1 + y ^ 2) / (2 * y ^ 2) := by
    rw [eq_div_iff (by positivity), ← div_eq_iff (by positivity)] at *
    field_simp at hcoup ⊢
    linarith
  rw [hnorm]
  unfold WslitWA
  rw [← hxdef]
  have hn : ((w : ℝ) - 1 / 2) = ((w - 1 : ℕ) : ℝ) + 1 / 2 := by
    have : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by simp [Nat.cast_sub hw]
    rw [this]; ring
  rw [hn, Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hy2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have key := sqrt_alg_edge hx hξ hβ0 hy0
  have hpow : (x / xiStar) ^ (w - 1) * (β / x) ^ (w - 1) = (β / xiStar) ^ (w - 1) := by
    rw [← mul_pow]; congr 1; field_simp
  set Ar : ℝ := A x / A xiStar
  set K : ℝ := Ar / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) with hK
  have hGoal : (x / xiStar) ^ (w - 1) * √(x / xiStar) * Ar / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) *
      (√(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (β / x) ^ (w - 1)) * (1 + y ^ 2) / (2 * y ^ 2) =
      (β / xiStar) ^ (w - 1) * √(β / xiStar) * Ar * (√y * ((1 + y ^ 2) * √(1 + y ^ 2))) /
        (2 * √2 * (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) := by
    have e1 : (x / xiStar) ^ (w - 1) * √(x / xiStar) * Ar / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) *
        (√(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (β / x) ^ (w - 1)) * (1 + y ^ 2) / (2 * y ^ 2) =
        ((x / xiStar) ^ (w - 1) * (β / x) ^ (w - 1)) * K *
          (√(x / xiStar) * √(β / (x * (2 * y / (1 + y ^ 2)))) * y ^ 3 * (1 + y ^ 2) / (2 * y ^ 2)) := by
      rw [hK]; ring
    rw [e1, hpow, key, hK]
    field_simp
  convert hGoal using 2

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.goutWA_edge_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.goutWA_edge_modulus
