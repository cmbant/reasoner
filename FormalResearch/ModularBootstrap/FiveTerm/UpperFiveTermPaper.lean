module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir
public import FormalResearch.ModularBootstrap.Crossing.MehlerOddMoment

/-! # FIVE-U: the paper-facing form of the spinless Virasoro expansion

Paper II `modular_bootstrap_gap_proof.tex`, `thm:spinless-expansion` (both inequalities, unconditional).
In the paper the variable is `c' = c - 1`; in Lean it is `n`, and `virasoroProblem.Delta_best n` is the
paper's `Δ_best(n + 1)` (Lean `Delta_best n = n/12 + T_V n`, `Crossing/Setup`).  The five-term expression is
`P5 n = n/Λ_V + A_opt n^{1/3} + c₀* + c₁^Langer n^{-1/3} + d₂* n^{-2/3}`.

The statements here are the forms the paper uses, read off the unconditional `UpperFiveTermVir.spinless_expansion`
(which combines the lower half `UpperFiveTermVir`'s `spinless_lower_of_inputs` and the upper half
`five_term_upper_vir_uncond`):

* `spinless_expansion_paper`: the two-sided expansion with explicit `n₀ ≥ 24`, positive constants.
* `spinless_spectral_gap`: every admissible Virasoro spectrum at `n/12` has a state below `P5 n + (Cp + 1) log n / n`.
* `spinless_expansion_physical` is in `UpperFiveTermPhysical` (the `c`-centred form with `c = n + 1`).

Class: proved. -/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPaper

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.Crossing

/-- The five-term expression of `thm:spinless-expansion` (Lean's variable `n` is the paper's `c'`). -/
noncomputable def P5 (n : ℝ) : ℝ :=
  n / lambdaV + Aopt * n ^ (1 / 3 : ℝ) + c0Star + c1Langer * n ^ (-(1 / 3) : ℝ) +
    d2Star * n ^ (-(2 / 3) : ℝ)

/-- **`thm:spinless-expansion`** (Paper II), two-sided form with explicit constants:
for `n ≥ n₀ ≥ 24`, `-C₋ / n ≤ Δ_best(n) - P5 n ≤ C₊ log n / n`.  Source: `UpperFiveTermVir.spinless_expansion`. -/
theorem spinless_expansion_paper : ∃ Cm Cp n₀ : ℝ, 0 < Cm ∧ 0 < Cp ∧ 24 ≤ n₀ ∧
    ∀ n : ℝ, n₀ ≤ n → -Cm / n ≤ virasoroProblem.Delta_best n - P5 n ∧
      virasoroProblem.Delta_best n - P5 n ≤ Cp / n * Real.log n := by
  obtain ⟨Cm, Cp, c₀, h⟩ := UpperFiveTermVir.spinless_expansion
  refine ⟨max 1 Cm, max 1 Cp, max 24 c₀, lt_of_lt_of_le one_pos (le_max_left _ _),
    lt_of_lt_of_le one_pos (le_max_left _ _), le_max_left _ _, ?_⟩
  intro n hn
  have hn24 : (24 : ℝ) ≤ n := le_trans (le_max_left _ _) hn
  have hc₀ : c₀ ≤ n := le_trans (le_max_right _ _) hn
  have hpos : 0 < n := by linarith
  have hinv : 0 ≤ n⁻¹ := inv_nonneg.mpr hpos.le
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  obtain ⟨hL, hU⟩ := h n hc₀
  simp only [Real.rpow_neg_one] at hL hU
  unfold P5
  have hm : Cm * n⁻¹ ≤ max 1 Cm * n⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) hinv
  have hp : Cp * n⁻¹ * Real.log n ≤ max 1 Cp * n⁻¹ * Real.log n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hinv) hlog
  have e₁ : -max 1 Cm / n = -(max 1 Cm * n⁻¹) := by ring
  have e₂ : max 1 Cp / n * Real.log n = max 1 Cp * n⁻¹ * Real.log n := by ring
  constructor
  · rw [e₁]
    linarith only [hL, hm]
  · rw [e₂]
    linarith only [hU, hp]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPaper.spinless_expansion_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinless_expansion_paper

/-- **Spectral gap form of `thm:spinless-expansion`.**  For `n ≥ n₀` and every admissible Virasoro spectrum
`spec` at `n/12`, some state satisfies `n/12 + t_i < P5 n + (C₊ + 1) log n / n`.  Proof: if not, every `t_i` is
at least `T_gap := P5 n + (C₊+1) log n / n - n/12`, so `theorem_fwC_le_T_V_unconditional` gives
`T_gap ≤ T_V n`, i.e. `P5 n + (C₊+1) log n / n ≤ Δ_best n`, contradicting the upper half. -/
theorem spinless_spectral_gap : ∃ Cp n₀ : ℝ, 0 < Cp ∧ 24 ≤ n₀ ∧
    ∀ n : ℝ, n₀ ≤ n → ∀ spec : AdmissibleSpectrum virasoroProblem (n / 12),
      ∃ i : spec.ι, n / 12 + spec.t i < P5 n + (Cp + 1) / n * Real.log n := by
  obtain ⟨Cm, Cp, n₀, hCm, hCp, hn₀, hexp⟩ := spinless_expansion_paper
  refine ⟨Cp, max n₀ (12 * virasoroProblem.totalShift), hCp,
    le_trans hn₀ (le_max_left _ _), ?_⟩
  intro n hn spec
  have hn₁ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : 12 * virasoroProblem.totalShift ≤ n := le_trans (le_max_right _ _) hn
  have hn24 : (24 : ℝ) ≤ n := le_trans hn₀ hn₁
  have hpos : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hup := (hexp n hn₁).2
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hgap : ∀ i : spec.ι,
      P5 n + (Cp + 1) / n * Real.log n - n / 12 ≤ spec.t i := fun i => by
    have := hcon i
    linarith only [this]
  have hT := theorem_fwC_le_T_V_unconditional virasoroProblem hn₂ hpos spec hgap
  have hD : virasoroProblem.Delta_best n = n / 12 + virasoroProblem.T_V n := rfl
  have hsplit : (Cp + 1) / n * Real.log n = Cp / n * Real.log n + (1 / n) * Real.log n := by ring
  have hextra : 0 < (1 / n) * Real.log n := mul_pos (by positivity) hlog
  linarith only [hT, hD, hup, hsplit, hextra]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPaper.spinless_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinless_spectral_gap

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir.five_term_upper_vir_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UpperFiveTermVir.five_term_upper_vir_uncond

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermVir.spinless_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UpperFiveTermVir.spinless_expansion

/-- info: 'FormalResearch.ModularBootstrap.Crossing.theorem_fwC_le_T_V_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Crossing.theorem_fwC_le_T_V_unconditional

end FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPaper
