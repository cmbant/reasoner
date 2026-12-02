module

public import Mathlib.Analysis.Complex.Basic

/-!
# SPIN-Z: the exact algebraic identities `isl:eq-H10` (route 2.3e, `spinning_integer_multipliers.tex` `isl:H1`(2))

Parameters: `b_L = p + i v` (so `b_L^2 = (u + i/2)^2 + Delta` with `b = u + i/2`, `Delta = j/(2a)`), `v > 0`, `y` real.

* `eqH10_re`: the exact square identity
  `Re(v + i y - b_L^2/(v + i y)) - 1 = -(1 - 2v) - v (y + p)^2/(v^2 + y^2)` (`v^2 + y^2 != 0`).
* `eqH10_cancel`: the cancellation-free identity `1 - 2v = 4 v^2 Delta/((1 + 2v)(u^2 + v^2))`.

Both are exact rational identities in the real and imaginary parts; the hypothesis `b_L^2 = (u + i/2)^2 + Delta` is
split into `2 p v = u` and `p^2 - v^2 = u^2 - 1/4 + Delta` (`eqH10_cancel_of_sq`).
-/

@[expose] public section

open Complex

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`isl:eq-H10`, exact square identity.** -/
theorem eqH10_re (p v y : ℝ) (hz : v ^ 2 + y ^ 2 ≠ 0) :
    ((v : ℂ) + y * I - ((p : ℂ) + v * I) ^ 2 / ((v : ℂ) + y * I)).re - 1 =
      -(1 - 2 * v) - v * (y + p) ^ 2 / (v ^ 2 + y ^ 2) := by
  simp only [Complex.sub_re, Complex.div_re, Complex.normSq_apply, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
    zero_add, sub_self, mul_re, mul_im]
  have hz' : v * v + y * y ≠ 0 := by
    intro h; apply hz; linarith
  field_simp
  ring

/-- **`isl:eq-H10`, cancellation-free identity.** Given `2 p v = u` and `p^2 - v^2 = u^2 - 1/4 + Delta`
(the real and imaginary parts of `(p + i v)^2 = (u + i/2)^2 + Delta`) and `v > 0`:
`1 - 2v = 4 v^2 Delta / ((1 + 2v)(u^2 + v^2))`. -/
theorem eqH10_cancel (u p v Δ : ℝ) (hv : 0 < v) (h1 : 2 * p * v = u)
    (h2 : p ^ 2 - v ^ 2 = u ^ 2 - 1 / 4 + Δ) :
    1 - 2 * v = 4 * v ^ 2 * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) := by
  have hden : (1 + 2 * v) * (u ^ 2 + v ^ 2) ≠ 0 :=
    mul_ne_zero (show (0 : ℝ) < 1 + 2 * v by linarith).ne'
      (add_pos_of_nonneg_of_pos (sq_nonneg u) (pow_pos hv 2)).ne'
  rw [eq_div_iff hden]
  linear_combination (4 * v ^ 2) * h2 - (u + 2 * p * v) * h1

/-- **`isl:eq-H10`, cancellation-free identity from `b_L = p + i v`.** If `(p + i v)^2 = (u + i/2)^2 + Delta`
(the defining relation `b_L = sqrt((u + i/2)^2 + Delta)` with `b_L = p + i v`) and `v > 0`, then
`1 - 2v = 4 v^2 Delta/((1 + 2v)(u^2 + v^2))`. -/
theorem eqH10_cancel_of_sq (u p v Δ : ℝ) (hv : 0 < v)
    (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) :
    1 - 2 * v = 4 * v ^ 2 * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) := by
  have hre := congrArg Complex.re hb
  have him := congrArg Complex.im hb
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_re,
    Complex.div_im] at hre him
  norm_num at hre him
  exact eqH10_cancel u p v Δ hv (by linarith) (by linarith)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH10_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH10_re

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH10_cancel_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH10_cancel_of_sq

end FormalResearch.ModularBootstrap.Spin.SpinZ
