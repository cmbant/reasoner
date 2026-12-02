module

public import FormalResearch.ModularBootstrap.Spin.SpinZAuxTangent
public import FormalResearch.ModularBootstrap.Spin.SpinZAuxPoisson
public import FormalResearch.ModularBootstrap.Spin.SpinZAuxIntegrable

/-!
# SPIN-Z: the auxiliary-measure margin `eq:K-aux` from the endpoint bounds `eq:K-aux3`

Paper II `spinning_integer_exact_slope.tex`, Section K ("Auxiliary measure").  The folded Poisson
formula bounds `-12 U_orig^{(b)}(b')` below by
`I = (2/pi) int_0^1 4 pi (x(v) + sqrt(x(v)^2 + Delta)) xi/(xi^2 + v^2) dv`.  This module proves the
analytic chain `eq:K-aux1 -> eq:K-aux2 -> endpoint minimum -> eq:K-aux3`:

* `aux_margin_core`: if `thr < d_0(b)` and `thr < P_b(X)` and `0 < xi <= X`, then `thr < I`;
* `aux_margin_plus`, `aux_margin_minus`: with `SpinZAuxEnclosure` (the 16 endpoint inequalities,
  assumed) this gives `2 pi e + 2 gamma + 1/20 < I` for `xi <= X_+(b) = sinh(pi b)`,
  `e <= kappa_*` and for `xi <= X_-(b)`, `e <= kappa_* - 4 b^2` (the margin `eq:K-aux`).
Integrability of the integrand on `(0, 1)` is proved (`SpinZAuxIntegrable`); the folded Poisson formula identifying `I` with `-12 U_orig` is not in Lean.
-/

@[expose] public section

open Real MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The Poisson integral `I(b, Delta, xi)` of `4 pi (x + sqrt(x^2 + Delta))` against `(2/pi) xi/(xi^2 + v^2)`. -/
noncomputable def auxIntegral (b Δ ξ : ℝ) : ℝ :=
  2 / π * ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) *
    (4 * π * (slitX (Real.sinh (π * b) ^ 2) v + √(slitX (Real.sinh (π * b) ^ 2) v ^ 2 + Δ)))

/-- `eq:K-aux1`-`eq:K-aux2`-endpoint minimum: `I >= min(d_0(b), P_b(X))` for `0 < xi <= X`. -/
theorem aux_margin_core {b Δ ξ X thr : ℝ} (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hξ : 0 < ξ) (hξX : ξ ≤ X)
    (hlm : √((kappaStar - 1 / 10000) / 2 - b ^ 2) ≤ √(b ^ 2 + Δ))
    (hlp : b = 0 ∨ √(b ^ 2 + Δ) ≤ √(kappaStar / 2 - b ^ 2))
    (hd0 : thr < auxD0 b) (hX : thr < auxPoisson b X) :
    thr < auxIntegral b Δ ξ := by
  have hπ : 0 < π := Real.pi_pos
  have hint := aux_integrand_intervalIntegrable (A := Real.sinh (π * b) ^ 2) (sq_nonneg _) hΔ hξ
  have hd2 : 0 ≤ auxD2 b := by
    unfold auxD2
    have : 0 ≤ b / √(kappaStar / 2 - b ^ 2) := div_nonneg hb (Real.sqrt_nonneg _)
    linarith
  set Q : ℝ → ℝ := fun v => auxD0 b + auxD2 b * v ^ 2 with hQ
  have hQint : IntervalIntegrable (fun v : ℝ => ξ / (ξ ^ 2 + v ^ 2) * Q v) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, ξ ^ 2 + x ^ 2 ≠ 0 := fun x => by positivity
    simp only [hQ]
    fun_prop (disch := exact this _)
  have hmono : ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) * Q v ≤
      ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) *
        (4 * π * (slitX (Real.sinh (π * b) ^ 2) v + √(slitX (Real.sinh (π * b) ^ 2) v ^ 2 + Δ))) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hQint hint ?_
    intro v hv
    have hw : 0 ≤ ξ / (ξ ^ 2 + v ^ 2) := by positivity
    apply mul_le_mul_of_nonneg_left _ hw
    exact aux_tangent_bound hb hΔ hv.1.le hv.2 hlm hlp
  have hG := auxPoissonG_eq_integral (auxD0 b) (auxD2 b) hξ
  have hmin := auxPoissonG_endpoint_min (d0 := auxD0 b) hd2 hξ.le hξX
  have hG0 : auxPoissonG (auxD0 b) (auxD2 b) 0 = auxD0 b := by
    unfold auxPoissonG acotS
    simp only [Real.arctan_zero, sub_zero, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero,
      sub_self]
    field_simp
  have hGX : auxPoissonG (auxD0 b) (auxD2 b) X = auxPoisson b X :=
    (auxPoisson_eq_G b X (hξ.le.trans hξX)).symm
  have hlow : thr < auxPoissonG (auxD0 b) (auxD2 b) ξ := by
    refine lt_of_lt_of_le ?_ hmin
    rw [hG0, hGX]; exact lt_min hd0 hX
  unfold auxIntegral
  calc thr < auxPoissonG (auxD0 b) (auxD2 b) ξ := hlow
    _ = 2 / π * ∫ v in (0 : ℝ)..1, ξ / (ξ ^ 2 + v ^ 2) * Q v := hG.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

/-- `eq:K-aux` for `xi <= X_+(b) = sinh(pi b)` and `e <= kappa_*`. -/
theorem aux_margin_plus (E : SpinZAuxEnclosure) {b Δ ξ e : ℝ} (hb : b ∈ Icc (0 : ℝ) xiStar)
    (hΔ : 0 ≤ Δ) (hξ : 0 < ξ) (hξX : ξ ≤ Real.sinh (π * b)) (he : e ≤ kappaStar)
    (hlm : √((kappaStar - 1 / 10000) / 2 - b ^ 2) ≤ √(b ^ 2 + Δ))
    (hlp : b = 0 ∨ √(b ^ 2 + Δ) ≤ √(kappaStar / 2 - b ^ 2)) :
    2 * π * e + 2 * gammaK + 1 / 20 < auxIntegral b Δ ξ := by
  have h1 : 2 * π * e ≤ 2 * π * kappaStar := by
    have := Real.pi_pos
    exact mul_le_mul_of_nonneg_left he (by positivity)
  apply aux_margin_core hb.1 hΔ hξ hξX hlm hlp
  · linarith [E.aux_d0 b hb]
  · linarith [E.aux_plus b hb]

/-- `eq:K-aux` for `xi <= X_-(b)` and `e <= kappa_* - 4 b^2`. -/
theorem aux_margin_minus (E : SpinZAuxEnclosure) {b Δ ξ e : ℝ} (hb : b ∈ Icc (0 : ℝ) xiStar)
    (hΔ : 0 ≤ Δ) (hξ : 0 < ξ) (hξX : ξ ≤ auxXMinus b) (he : e ≤ kappaStar - 4 * b ^ 2)
    (hlm : √((kappaStar - 1 / 10000) / 2 - b ^ 2) ≤ √(b ^ 2 + Δ))
    (hlp : b = 0 ∨ √(b ^ 2 + Δ) ≤ √(kappaStar / 2 - b ^ 2)) :
    2 * π * e + 2 * gammaK + 1 / 20 < auxIntegral b Δ ξ := by
  have hπ := Real.pi_pos
  have h1 : 2 * π * e ≤ 2 * π * (kappaStar - 4 * b ^ 2) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  apply aux_margin_core hb.1 hΔ hξ hξX hlm hlp
  · have := E.aux_d0 b hb
    nlinarith [sq_nonneg b]
  · linarith [E.aux_minus b hb]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.aux_margin_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aux_margin_plus

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.aux_margin_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aux_margin_minus

end FormalResearch.ModularBootstrap.Spin.SpinZ
