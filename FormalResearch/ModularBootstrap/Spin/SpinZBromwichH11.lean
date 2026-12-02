module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# SPIN-Z: the exact strip-edge identity `isl:eq-H11` (route 2.3e, `spinning_integer_multipliers.tex` `isl:H1`(2))

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2), eq. `isl:eq-H11`.  Parameters: `a > 0`, `t_L > 0`,
`u` real, `Delta` real, `b_L = p + i v` with `v > 0` and `b_L^2 = (u + i/2)^2 + Delta` (the defining relation of `b_L`).
Put `rho := sqrt(t_L/(2a))`, `z := (v + i y)/rho` (so `Re z = v/rho` and `y` is free in `R`), `t_L^* := 2 a b_L^2`,
`rtilde := 2 pi rho/(u^2 + 1/4)`, `theta := arctan(y/v)` (`= arg z`), `theta_* := arctan(-p/v)`, `R_L^2 := p^2 + v^2`.
Then

  `(Re(2 pi t_L z - 2 pi t_L^*/z) - 2 pi sqrt(2 a t_L))/a
     = -rtilde [8 v^2 (u^2 + 1/4) Delta/((1 + 2v)(u^2 + v^2)) + 2 (u^2 + 1/4) R_L^2/v sin^2(theta - theta_*)]`

(`eqH11`, the paper's eq. `isl:eq-H11`, stated with the paper's definitions unfolded).

Proof: `t_L = 2 a rho^2` turns `2 pi t_L z - 2 pi t_L^*/z` into `4 pi a rho (v + i y - b_L^2/(v + i y))` and
`2 pi sqrt(2 a t_L) = 4 pi a rho`, so the left side is `4 pi rho (Re(...) - 1)`, which is `eqH10_re`.  On the right,
`rtilde (u^2 + 1/4) = 2 pi rho` and the cancellation identity `eqH10_cancel_of_sq` turns the first bracket term into
`4 pi rho (1 - 2v)`; the trigonometric identity `sin^2(arctan x - arctan x') = (x - x')^2/((1 + x^2)(1 + x'^2))`
(`sin_sq_arctan_sub_arctan`) turns the second into `4 pi rho v (y + p)^2/(v^2 + y^2)`, which matches.

Scope: exact identity, for all `a > 0`, `t_L > 0`, `v > 0`, `y` and `u`, `Delta` as in the hypothesis; no bound.
Class: exact (proved).
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `rho = sqrt(t_L/(2a))` of `isl:H1`(2). -/
noncomputable def spinZRho (a t : ℝ) : ℝ := Real.sqrt (t / (2 * a))

/-- `rtilde = 2 pi rho/(u^2 + 1/4)` of `isl:H1`(2). -/
noncomputable def spinZRtilde (u a t : ℝ) : ℝ := 2 * π * spinZRho a t / (u ^ 2 + 1 / 4)

/-- `sin^2(arctan x - arctan x') = (x - x')^2/((1 + x^2)(1 + x'^2))`, the trigonometric input of `isl:eq-H11`. -/
lemma sin_sq_arctan_sub_arctan (x x' : ℝ) :
    Real.sin (Real.arctan x - Real.arctan x') ^ 2 = (x - x') ^ 2 / ((1 + x ^ 2) * (1 + x' ^ 2)) := by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hx' : (0 : ℝ) < 1 + x' ^ 2 := by positivity
  rw [Real.sin_sub, Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
  have hs : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hx.le
  have hs' : Real.sqrt (1 + x' ^ 2) ^ 2 = 1 + x' ^ 2 := Real.sq_sqrt hx'.le
  have h0 : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h0' : Real.sqrt (1 + x' ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx').ne'
  have key : x / Real.sqrt (1 + x ^ 2) * (1 / Real.sqrt (1 + x' ^ 2)) -
      1 / Real.sqrt (1 + x ^ 2) * (x' / Real.sqrt (1 + x' ^ 2)) =
      (x - x') / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x' ^ 2)) := by
    field_simp
  rw [key, div_pow, mul_pow, hs, hs']

/-- **`isl:eq-H11`** (exact strip-edge identity), as stated in `spinning_integer_multipliers.tex`, with
`z = (v + i y)/rho`, `b_L = p + i v`, `t_L^* = 2 a b_L^2`, `rtilde = spinZRtilde u a t`, `theta = arctan(y/v)`,
`theta_* = arctan(-p/v)`, `R_L^2 = p^2 + v^2`. -/
theorem eqH11 {a t u Δ p v y : ℝ} (ha : 0 < a) (ht : 0 < t) (hv : 0 < v)
    (hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ)) :
    ((2 * π * t * (((v : ℂ) + y * I) / (spinZRho a t : ℂ)) -
        2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / (((v : ℂ) + y * I) / (spinZRho a t : ℂ))).re -
      2 * π * Real.sqrt (2 * a * t)) / a =
    -(spinZRtilde u a t) *
      (8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) +
        2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v *
          Real.sin (Real.arctan (y / v) - Real.arctan (-p / v)) ^ 2) := by
  have ha0 : a ≠ 0 := ha.ne'
  have h2a : (0 : ℝ) < 2 * a := by linarith
  have hρpos : 0 < spinZRho a t := Real.sqrt_pos.mpr (div_pos ht h2a)
  have hρ2 : spinZRho a t ^ 2 = t / (2 * a) := Real.sq_sqrt (div_pos ht h2a).le
  have ht2 : t = 2 * a * spinZRho a t ^ 2 := by
    rw [hρ2]; field_simp
  have hu : u ^ 2 + 1 / 4 ≠ 0 := by positivity
  have hD : (1 + 2 * v) * (u ^ 2 + v ^ 2) ≠ 0 :=
    (mul_pos (by linarith) (add_pos_of_nonneg_of_pos (sq_nonneg u) (pow_pos hv 2))).ne'
  have hvy : (v : ℂ) + y * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz : v ^ 2 + y ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hv 2) (sq_nonneg y)).ne'
  have hp : p ^ 2 + v ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg p) (pow_pos hv 2)).ne'
  have hp' : v ^ 2 + p ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hv 2) (sq_nonneg p)).ne'
  have hX : ((v : ℂ) + y * I - ((p : ℂ) + v * I) ^ 2 / ((v : ℂ) + y * I)).re =
      1 - (1 - 2 * v) - v * (y + p) ^ 2 / (v ^ 2 + y ^ 2) := by
    have := eqH10_re p v y hz
    linarith
  have hc := eqH10_cancel_of_sq u p v Δ hv hb
  unfold spinZRtilde
  generalize spinZRho a t = ρ at hρpos ht2 ⊢
  have hsq : Real.sqrt (2 * a * t) = 2 * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg h2a.le hρpos.le)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
  have hcomplex :
      2 * π * t * (((v : ℂ) + y * I) / (ρ : ℂ)) -
        2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / (((v : ℂ) + y * I) / (ρ : ℂ)) =
      ((4 * π * a * ρ : ℝ) : ℂ) *
        ((v : ℂ) + y * I - ((p : ℂ) + v * I) ^ 2 / ((v : ℂ) + y * I)) := by
    rw [ht2]
    push_cast
    field_simp
    ring
  rw [hcomplex, Complex.re_ofReal_mul, hsq]
  -- the trigonometric term equals the square-identity term
  have htrig : 2 * (u ^ 2 + 1 / 4) * (p ^ 2 + v ^ 2) / v *
      Real.sin (Real.arctan (y / v) - Real.arctan (-p / v)) ^ 2 =
      2 * (u ^ 2 + 1 / 4) * (v * (y + p) ^ 2 / (v ^ 2 + y ^ 2)) := by
    rw [sin_sq_arctan_sub_arctan]
    have hv0 : v ≠ 0 := hv.ne'
    field_simp
    ring
  have hD' : 8 * v ^ 2 * (u ^ 2 + 1 / 4) * Δ / ((1 + 2 * v) * (u ^ 2 + v ^ 2)) =
      (u ^ 2 + 1 / 4) * (2 * (1 - 2 * v)) := by
    rw [hc]
    field_simp
    ring
  rw [htrig, hD', hX]
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH11

end FormalResearch.ModularBootstrap.Spin.SpinZ
