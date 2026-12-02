module

public import FormalResearch.ModularBootstrap.Spin.SpinZSlitChart
public import FormalResearch.ModularBootstrap.Spin.SpinZRhpPoisson

/-!
# SPIN-Z: the Poisson formula `isl:eq-H2` on the slit strip

Paper II, `spinning_integer_multipliers.tex`, `isl:H0`, formula `isl:eq-H2`.  For `b_t > 0`,
`A = sinh^2(pi b_t)`, and a function `h = Re (Ghat o zeta_{b_t})` with `Ghat` bounded, continuous on
`{Re zeta >= 0}`, holomorphic on `{Re zeta > 0}` and real-symmetric, at a real point `0 <= b < b_t`
(`xi = zeta_{b_t}(b) = sqrt(A - sinh^2(pi b))/cosh(pi b) > 0`):

`h(b) = (2/pi) int_0^1 h_slit(v) xi/(xi^2 + v^2) dv + (2/pi) int_0^1 h_edge(s) xi/(1 + xi^2 s^2) ds`,

`h_slit(v) = Re Ghat(-i v)` the boundary value on the upper slit edge (`zetaB_slit_tendsto`:
`zeta(x(v) + i eps) -> -i v`; `eq_H2_slit_value` below), `h_edge(s) = h(u(s) + i/2)` the value on the
upper strip edge (`= Re Ghat(-i/s)` by `zetaB_edge`).

Scope.  Here `h` is a pull-back `Re (Ghat o zeta)`.  The paper's general statement, for every bounded
even real-symmetric holomorphic `G` on `Omega_{b_t}`, follows from this one through the bijectivity
of `zeta_{b_t}` on the quarter strip (`SpinZChartBij`), its covering of the right half-plane
(`SpinZChartCover`) and the descent `G = Ghat o zeta` (`SpinZChartDescent`); it is `eq_H2_slit`
in `SpinZEqH2Slit`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- `A = sinh^2(pi b_t)`. -/
noncomputable def aOfBt (bt : ℝ) : ℝ := Real.sinh (π * bt) ^ 2

/-- `xi = zeta_{b_t}(b)` on the interior segment `0 <= b < b_t`. -/
noncomputable def zetaReal (bt b : ℝ) : ℝ :=
  √(aOfBt bt - Real.sinh (π * b) ^ 2) / Real.cosh (π * b)

lemma sinh_sq_lt_aOfBt {bt b : ℝ} (hb0 : 0 ≤ b) (hb : b < bt) :
    Real.sinh (π * b) ^ 2 < aOfBt bt := by
  unfold aOfBt
  have h1 : Real.sinh (π * b) < Real.sinh (π * bt) :=
    Real.sinh_lt_sinh.mpr (by nlinarith [Real.pi_pos])
  have h0 : 0 ≤ Real.sinh (π * b) := Real.sinh_nonneg_iff.mpr (by positivity)
  nlinarith

/-- **`isl:eq-H2`**, Poisson formula on the slit strip at a point `0 <= b < b_t` of the interior segment. -/
theorem eq_H2 {bt : ℝ} (hbt : 0 < bt) {Ghat : ℂ → ℂ}
    (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re}) (hd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re})
    {C : ℝ} (hC : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ghat ζ‖ ≤ C)
    (hsymm : ∀ ζ : ℂ, 0 ≤ ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ))
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b < bt) :
    (Ghat (zetaB (aOfBt bt) (b : ℂ))).re =
      2 / π * (∫ v in (0 : ℝ)..1, (Ghat (-Complex.I * (v : ℂ))).re *
          (zetaReal bt b / (zetaReal bt b ^ 2 + v ^ 2))) +
      2 / π * (∫ s in (0 : ℝ)..1,
          (Ghat (zetaB (aOfBt bt) ((edgeU (aOfBt bt) s : ℂ) + Complex.I / 2))).re *
          (zetaReal bt b / (1 + zetaReal bt b ^ 2 * s ^ 2))) := by
  have hlt := sinh_sq_lt_aOfBt hb0 hb
  have hA : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
  have hξ : 0 < zetaReal bt b := by
    unfold zetaReal
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cosh_pos _)
  have h0 := rhp_poisson_folded hc hd hC hsymm hξ
  rw [zetaB_real hlt.le]
  refine h0.trans ?_
  congr 1
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ, s ≠ 1 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hs hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hs1 : s < 1 := lt_of_le_of_ne hmem.2 hs
  rw [zetaB_edge hA hmem.1 hs1 (sinh_edgeU hA hmem.1 hs1)]

/-- The slit boundary value `h_slit(v) = lim_{eps -> 0+} h(x(v) + i eps) = Re Ghat(-i v)` of `eq_H2`
(for `Ghat` continuous at `-i v`). -/
theorem eq_H2_slit_value {A : ℝ} (hA : 0 < A) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) {Ghat : ℂ → ℂ}
    (hcont : ContinuousAt Ghat (-Complex.I * (v : ℂ))) :
    Tendsto (fun ε : ℝ => (Ghat (zetaB A ((slitX A v : ℂ) + (ε : ℂ) * Complex.I))).re) (𝓝[>] 0)
      (𝓝 (Ghat (-Complex.I * (v : ℂ))).re) :=
  (Complex.continuous_re.tendsto _).comp (hcont.tendsto.comp (zetaB_slit_tendsto hA hv0 hv1))

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2

end FormalResearch.ModularBootstrap.Spin.SpinZ
