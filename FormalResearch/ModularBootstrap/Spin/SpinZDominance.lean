module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceHigh

/-!
# SPIN-Z Part A: dominance `eq:L11` and `eq:L12` (`spinnotes:L2`(2)), all `Y`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(2).  For `a >= 100` (the explicit `a_0`; the
exponent inequalities used are `4 pi sqrt(2a) <= 2 gamma a` for the `(1,0)` floor, `E > 2` on
`{Y > gamma a}`, and `(3/5) gamma a - (7/10) Y_R >= 51` for the singular fibre, all valid from `a = 100`
because `gamma > 9/10`), all `E > |J|`, all `b` with `|Im b| <= 1/2`, `j`, all `N, M >= 1` with `6 | N`,
and any density `rho_B` dominating the Narain fibre densities (`NarainDominates`, discharged by the
Narain measure `B` in `SpinZNarainMeasure`):

* `eq:L11`, `c = 1`: `|rho^{(8,N,M,1)}| <= C_c N^2 a (rho_V + rho_B)`, `C_c = 2304 pi^4` (`N >= 1` only);
* `eq:L11`, `c >= 2`: `sum_{c >= 2} |rho^{(8,N,M,c)}| <= C_1 (N^2 + M) a^2 e^{-gamma a} (rho_V + rho_B)`,
  `C_1 = 102400 pi^2/3` (both regimes `Y <= gamma a`, `Y > gamma a`);
* `eq:L12` on `{Y <= gamma a}`: `|rho_{sigma,>=2}| <= C_1 a^4 e^{-gamma a} rho_B`.
All three constants are `<= C_1' := 102400 pi^2/3` (`2304 pi^4 <= C_1'`).
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`eq:L11`** (both lines) for `a >= 100`, all `E > |J|`. -/
theorem spinZ_L11 {a E : ℝ} {J : ℤ} (ha : 100 ≤ a) {N : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) {M : ℕ}
    (hM : 1 ≤ M) (j : ℕ) {b : ℂ} (hb : |b.im| ≤ 1 / 2) (hEJ : |(J : ℝ)| < E)
    {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    ‖rhoC a N M 1 j b E J‖ ≤ 102400 * π ^ 2 / 3 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J) ∧
      rhoGe2 a N M j b E J ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 *
        Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J) := by
  have ha2 : 2 ≤ a := by linarith
  have hV := rhoV_pos ha2 hEJ
  have hB := rhoB_pos hEJ hd
  constructor
  · refine (rhoC_one_le ha hN1 M j hb hEJ hd).trans ?_
    have hp := Real.pi_lt_d2
    have hπ2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_pos]
    have hπ4 : π ^ 4 = π ^ 2 * π ^ 2 := by ring
    have hC : 2304 * π ^ 4 ≤ 102400 * π ^ 2 / 3 := by
      rw [hπ4]; nlinarith [sq_nonneg π]
    have hQ : 0 ≤ (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J) := by positivity
    calc 2304 * π ^ 4 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J)
        = 2304 * π ^ 4 * ((N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J)) := by ring
      _ ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J)) :=
          mul_le_mul_of_nonneg_right hC hQ
      _ = _ := by ring
  · by_cases hY : yExp a E J ≤ gammaK * a
    · exact rhoGe2_le_low ha2 hN hN1 hM j hb hEJ hY hd
    · exact rhoGe2_le_high ha hN hN1 hM j hb hEJ (not_le.mp hY) hd

/-- **`eq:L11` and `eq:L12`** (`spinnotes:L2`(2)): `eq:L11` for all `E > |J|`, and `eq:L12` on
`{Y <= gamma a}`, for `a >= 100`. -/
theorem spinZ_L11_L12 {a : ℝ} (ha : 100 ≤ a) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    (∀ {E : ℝ} {J : ℤ} {N M : ℕ} {j : ℕ} {b : ℂ}, 6 ∣ N → 1 ≤ N → 1 ≤ M → |b.im| ≤ 1 / 2 →
      |(J : ℝ)| < E →
      ‖rhoC a N M 1 j b E J‖ ≤ 102400 * π ^ 2 / 3 * (N : ℝ) ^ 2 * a * (rhoV a E J + ρB E J) ∧
        rhoGe2 a N M j b E J ≤ 102400 * π ^ 2 / 3 * ((N : ℝ) ^ 2 + M) * a ^ 2 *
          Real.exp (-(gammaK * a)) * (rhoV a E J + ρB E J)) ∧
    (∀ {E : ℝ} {J : ℤ}, |(J : ℝ)| < E → yExp a E J ≤ gammaK * a →
      ‖rhoSigTail a 0 E J‖ ≤ 102400 * π ^ 2 / 3 * a ^ 4 * Real.exp (-(gammaK * a)) * ρB E J) :=
  ⟨fun hN hN1 hM hb hEJ => spinZ_L11 ha hN hN1 hM _ hb hEJ hd,
    fun hEJ hY => rhoSigma_le_B_low (by linarith) hEJ hY hd⟩

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L11_L12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L11_L12

end FormalResearch.ModularBootstrap.Spin.SpinZ
