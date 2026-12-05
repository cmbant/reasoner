module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZChartSqrt
public import FormalResearch.ModularBootstrap.Spin.SpinZMaxMod

/-!
# SPIN-Z Part L (L6): the circle step of `tip_average` in norm form

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Lemma L.3a, the
paragraph "On the circle `|b-b_t| = r`": `eq:L-MM` in `x = (b - b_t)/r` with `e = 1`,
`y = Re ζ`, `η = c₀√r/2` (`c₀ = √v₀/2` for the concrete chart), `D = aσ`, `θ = 1/4`.

`tip_mm_zetaB` and `tip_mm_scaled_zetaB` replace the logarithmic circle hypothesis `hcirc` of
`tip_average_zetaB` / `tip_average_scaled_zetaB` (`Spin/SpinZTipAverageChart`) by a norm bound.
The logarithmic form is not dischargeable at a zero of `Φ`, since `Real.log 0 = 0`; the norm form
has no such defect. The circle bound `hcirc` itself remains an input (the Poisson–Jensen
estimate of L4/L5 is not formalised). The chart input is `zetaB_chart`
(`Spin/SpinZChartSqrt`); the disc step is `max_modulus_bound_disc` (`Spin/SpinZMaxMod`).

Class: proved, conditional only on the hypothesis `hcirc` (norm form), which is stated as an
input and not discharged here.
-/

@[expose] public section

open Real Complex Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`eq:L-tip-average` in norm form, for the concrete chart.** `Φ` is differentiable on the
closed disc of radius `r` about `b_t`, and on its circle `|b - b_t| = r` (away from the slit point
`b_t + r`) it satisfies the norm bound `hcirc` with `ζ = zeta_{b_t}`. Then for `|b' - b_t| ≤ r/4`,
`‖Φ b'‖ ≤ B ((2 + η⁻¹)/(3/4))^m exp(a(D₃(√M√r)³ + D₂(√M√r)²) - aσ η (3/4))` with
`η = √v₀/2 · √r/2`. -/
theorem tip_mm_zetaB {bt M v0 r a σ P D3 D2 B : ℝ} {m : ℕ} {Φ : ℂ → ℂ}
    (hbt : 0 < bt) (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) (hr : 0 < r) (hr0 : r ≤ v0 / (64 * M))
    (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2) (hB : 0 ≤ B)
    (hm : max 1 P ≤ (m : ℝ))
    (hΦ : DifferentiableOn ℂ Φ (closedBall (bt : ℂ) r))
    (hcirc : ∀ b : ℂ, ‖b - bt‖ = r → b ≠ (bt : ℂ) + r →
      ‖Φ b‖ ≤ B * (1 + ((zetaB (aOfBt bt) b).re)⁻¹) ^ P *
        Real.exp (a * (-σ * (zetaB (aOfBt bt) b).re + D3 * ‖zetaB (aOfBt bt) b‖ ^ 3 +
          D2 * ‖zetaB (aOfBt bt) b‖ ^ 2)))
    {b' : ℂ} (hb' : ‖b' - bt‖ ≤ r / 4) :
    ‖Φ b'‖ ≤ B * ((2 + (√v0 / 2 * √r / 2)⁻¹) / (1 - 1 / 4)) ^ m *
      Real.exp (a * (D3 * (√M * √r) ^ 3 + D2 * (√M * √r) ^ 2) -
        a * σ * (√v0 / 2 * √r / 2) * (1 - 1 / 4)) := by
  obtain ⟨hre, hnorm⟩ := zetaB_chart hbt hv0 hv hM hr hr0
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hη : 0 < √v0 / 2 * √r / 2 :=
    div_pos (mul_pos (div_pos (Real.sqrt_pos.2 hv0) two_pos) (Real.sqrt_pos.2 hr)) two_pos
  have hsq : √r * √r = r := Real.mul_self_sqrt hr.le
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hscale : ∀ N : ℝ, √v0 / 2 * (r * N) / (2 * √r) = √v0 / 2 * √r / 2 * N := by
    intro N
    rw [div_eq_iff (mul_pos two_pos hsr).ne']
    linear_combination (-(√v0 / 2 * N)) * hsq
  have hbd : ∀ b : ℂ, ‖b - bt‖ = r → 1 * ((b - bt) / r) ≠ 1 →
      √v0 / 2 * √r / 2 * ‖1 - 1 * ((b - bt) / r)‖ ≤ (zetaB (aOfBt bt) b).re ∧
      ‖Φ b‖ ≤ B * (1 + ((zetaB (aOfBt bt) b).re)⁻¹) ^ P *
        Real.exp (a * (D3 * (√M * √r) ^ 3 + D2 * (√M * √r) ^ 2) -
          a * σ * (zetaB (aOfBt bt) b).re) := by
    intro b hb hne
    have hb1 : b ≠ (bt : ℂ) + r := by
      intro h
      apply hne
      rw [h, add_sub_cancel_left, div_self hrc, one_mul]
    have hx1 : (1 : ℂ) - 1 * ((b - bt) / r) ≠ 0 := by
      intro h
      apply hne
      linear_combination -h
    have hN : 0 < ‖1 - 1 * ((b - bt) / r)‖ := norm_pos_iff.2 hx1
    -- `b - (b_t + r) = -r (1 - x)` with `x = (b - b_t)/r`
    have hdx : b - ((bt : ℂ) + r) = (r : ℂ) * (-(1 - 1 * ((b - bt) / r))) := by
      field_simp
      ring
    have hnb : ‖b - ((bt : ℂ) + r)‖ = r * ‖1 - 1 * ((b - bt) / r)‖ := by
      rw [hdx, norm_mul, norm_neg, hrn]
    have hchart := hre b hb
    rw [hnb] at hchart
    have hy : √v0 / 2 * √r / 2 * ‖1 - 1 * ((b - bt) / r)‖ ≤ (zetaB (aOfBt bt) b).re := by
      rw [hscale] at hchart
      exact hchart
    have hy0 : 0 < (zetaB (aOfBt bt) b).re := lt_of_lt_of_le (mul_pos hη hN) hy
    have hn3 : ‖zetaB (aOfBt bt) b‖ ^ 3 ≤ (√M * √r) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm b hb) 3
    have hn2 : ‖zetaB (aOfBt bt) b‖ ^ 2 ≤ (√M * √r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm b hb) 2
    have hexp : a * (-σ * (zetaB (aOfBt bt) b).re + D3 * ‖zetaB (aOfBt bt) b‖ ^ 3 +
        D2 * ‖zetaB (aOfBt bt) b‖ ^ 2) ≤
        a * (D3 * (√M * √r) ^ 3 + D2 * (√M * √r) ^ 2) - a * σ * (zetaB (aOfBt bt) b).re := by
      nlinarith [mul_le_mul_of_nonneg_left hn3 (mul_nonneg ha hD3),
        mul_le_mul_of_nonneg_left hn2 (mul_nonneg ha hD2)]
    refine ⟨hy, ?_⟩
    have hnn : 0 ≤ B * (1 + ((zetaB (aOfBt bt) b).re)⁻¹) ^ P :=
      mul_nonneg hB (Real.rpow_nonneg (by have := inv_pos.2 hy0; linarith) P)
    exact (hcirc b hb hb1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hnn)
  have key := max_modulus_bound_disc (f := Φ) (c := (bt : ℂ)) (e := 1) (R := r) (B := B)
    (D := a * σ) (P := P) (η := √v0 / 2 * √r / 2)
    (U := a * (D3 * (√M * √r) ^ 3 + D2 * (√M * √r) ^ 2))
    (y := fun b => (zetaB (aOfBt bt) b).re) (m := m) (θ := 1 / 4) hr norm_one hΦ hB
    (mul_nonneg ha hσ) hη hm hbd (by norm_num) (by norm_num) b' (by linarith [hb'])
  exact key

/-- **`eq:L-scaled-tip` in norm form, for the concrete chart** (`r = ε² d`). With `σ ≥ c_s d`
the exponent is bounded with `σ` replaced by `c_s d`. `√(ε² d) = ε √d`. -/
theorem tip_mm_scaled_zetaB {bt M v0 a σ P D3 D2 B d ε cs : ℝ} {m : ℕ} {Φ : ℂ → ℂ}
    (hbt : 0 < bt) (hv0 : 0 < v0) (hv : v0 ≤ 2 * π * Real.tanh (π * bt))
    (hM : 24 * π * (1 + aOfBt bt) ≤ M) (hεd : ε ^ 2 * d ≤ v0 / (64 * M))
    (hd : 0 < d) (hε : 0 < ε) (ha : 0 ≤ a) (hcs : 0 ≤ cs) (hσ : cs * d ≤ σ)
    (hD3 : 0 ≤ D3) (hD2 : 0 ≤ D2) (hB : 0 ≤ B) (hm : max 1 P ≤ (m : ℝ))
    (hΦ : DifferentiableOn ℂ Φ (closedBall (bt : ℂ) (ε ^ 2 * d)))
    (hcirc : ∀ b : ℂ, ‖b - bt‖ = ε ^ 2 * d → b ≠ (bt : ℂ) + (ε ^ 2 * d : ℝ) →
      ‖Φ b‖ ≤ B * (1 + ((zetaB (aOfBt bt) b).re)⁻¹) ^ P *
        Real.exp (a * (-σ * (zetaB (aOfBt bt) b).re + D3 * ‖zetaB (aOfBt bt) b‖ ^ 3 +
          D2 * ‖zetaB (aOfBt bt) b‖ ^ 2)))
    {b' : ℂ} (hb' : ‖b' - bt‖ ≤ ε ^ 2 * d / 4) :
    ‖Φ b'‖ ≤ B * ((2 + (√v0 / 2 * (ε * √d) / 2)⁻¹) / (1 - 1 / 4)) ^ m *
      Real.exp (a * (D3 * (√M * (ε * √d)) ^ 3 + D2 * (√M * (ε * √d)) ^ 2) -
        a * cs * d * (√v0 / 2 * (ε * √d) / 2) * (1 - 1 / 4)) := by
  have hr : 0 < ε ^ 2 * d := mul_pos (pow_pos hε 2) hd
  have hsr : √(ε ^ 2 * d) = ε * √d := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  have hσ0 : 0 ≤ σ := le_trans (mul_nonneg hcs hd.le) hσ
  have main := tip_mm_zetaB hbt hv0 hv hM hr hεd ha hσ0 hD3 hD2 hB hm hΦ hcirc hb'
  rw [hsr] at main
  have hη0 : 0 ≤ √v0 / 2 * (ε * √d) / 2 :=
    div_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) two_pos.le)
      (mul_nonneg hε.le (Real.sqrt_nonneg _))) two_pos.le
  have hnn : 0 ≤ B * ((2 + (√v0 / 2 * (ε * √d) / 2)⁻¹) / (1 - 1 / 4)) ^ m :=
    mul_nonneg hB (pow_nonneg (div_nonneg (by linarith [inv_nonneg.2 hη0]) (by norm_num)) m)
  have hex : a * cs * d * (√v0 / 2 * (ε * √d) / 2) * (1 - 1 / 4) ≤
      a * σ * (√v0 / 2 * (ε * √d) / 2) * (1 - 1 / 4) := by
    have h0 : 0 ≤ a * (√v0 / 2 * (ε * √d) / 2) * (1 - 1 / 4) :=
      mul_nonneg (mul_nonneg ha hη0) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hσ h0]
  exact main.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hex])) hnn)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_mm_zetaB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_mm_zetaB

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tip_mm_scaled_zetaB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_mm_scaled_zetaB

end FormalResearch.ModularBootstrap.Spin.SpinZ
