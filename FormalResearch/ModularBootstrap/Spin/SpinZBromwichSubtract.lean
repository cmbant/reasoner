module

public import FormalResearch.ModularBootstrap.Spin.SpinZBromwichZeroMean

/-!
# SPIN-Z: the subtracted Bromwich identity `isl:eq-H9`, `N`-step form

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(1), eq. `isl:eq-H9`; `spinning_integer_liouville.tex` L.0b.
With `M(q) = sum_n m_n q^n`, `q = e^{-2 pi/z}`, `S in C` (`S = t_L^* + k`), `c > 0`, `t > 0`, `N : ℕ` and
`sum |m_n| < infinity`, `sum_n m_n (C_1(S+n,t) - C_1(S+n+N,t))` equals the subtracted Bromwich integral
`(pi sqrt(2t)) (1/(2 pi i)) int dz z^{-1/2} (e^{2 pi t z} - 1) e^{-2 pi S/z} M(q) (1 - e^{-2 pi N/z})`
(`bromwich_subtracted_N`).  The case `N = 1` is `bromwich_subtracted` (`isl:eq-H9`), with the factor `1 - q` and the
differences `C_1(S+n) - C_1(S+n+1)`; for `S = 2 a w^2 + k` the right side is `K_1^{(M,k)}(w; 2t)`.

Proof: `bromwich_series_N` minus the zero-mean integral `int f_0 = 0` of
`SpinZBromwichZeroMean.integral_bromG_line_eq_zero`.  Both integrals converge absolutely on `Re z = c`, since
`|e^{2 pi t z}| = e^{2 pi t c}` there.

Scope: the paper states `isl:eq-H9` for small `t_L > 0`.  The argument uses only `c > 0` and `t > 0`, so the
identity holds for every `t > 0` and the statement here is the general one.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- **`isl:eq-H9`, `N`-step form** (subtracted Bromwich identity), for every `c > 0`, `t > 0`, `N : ℕ`:
`pi sqrt(2t) (1/(2 pi i)) int_{Re z = c} z^{-1/2} (e^{2 pi t z} - 1) e^{-2 pi S/z} M(q) (1 - e^{-2 pi N/z}) dz
  = sum_n m_n (C_1(S+n,t) - C_1(S+n+N,t))`, with `z = c + i y`, `dz = i dy`, `q = e^{-2 pi/z}`,
`M(q) = sum_n m_n q^n`, `sum |m_n| < infinity`. -/
theorem bromwich_subtracted_N {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (N : ℕ) (m : ℕ → ℂ)
    (hm : Summable fun n => ‖m n‖) (S : ℂ) :
    ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ y : ℝ,
      ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        ((cexp (2 * π * t * ((c : ℂ) + y * I)) - 1) * cexp (-(2 * π * S) / ((c : ℂ) + y * I))) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I)))) =
      ∑' n : ℕ, m n * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + N) (t : ℂ)) := by
  have hB := bromwich_series_N hc ht N m hm S
  have hGint := integrable_bromG_line hm S N hc
  have hGzero := integral_bromG_line_eq_zero hm S N hc
  -- `|e^{2 pi t z}| = e^{2 pi t c}` on the line, so `e^{2 pi t z} f_0` is integrable
  have hBint : Integrable fun y : ℝ =>
      cexp (2 * π * t * ((c : ℂ) + y * I)) * bromG m S N ((c : ℂ) + y * I) := by
    refine Integrable.bdd_mul (c := Real.exp (2 * π * t * c)) hGint
      (by fun_prop : Continuous fun y : ℝ => cexp (2 * π * t * ((c : ℂ) + y * I))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Complex.norm_exp]
    apply le_of_eq
    congr 1
    simp
  -- the Bromwich integrand of `bromwich_series_N` is `e^{2 pi t z} f_0(z)`
  have hpt : ∀ z : ℂ, z ^ (-(1 / 2 : ℂ)) * cexp (2 * π * t * z - 2 * π * S / z) *
      (∑' n : ℕ, m n * cexp (-(2 * π) / z) ^ n) * (1 - cexp (-(2 * π * (N : ℂ)) / z)) =
      cexp (2 * π * t * z) * bromG m S N z := by
    intro z
    unfold bromG
    rw [show 2 * π * t * z - 2 * π * S / z = 2 * π * t * z + -(2 * π * S) / z by ring,
      Complex.exp_add]
    ring
  have hBeq : ∫ y : ℝ, ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        cexp (2 * π * t * ((c : ℂ) + y * I) - 2 * π * S / ((c : ℂ) + y * I)) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I))) =
      ∫ y : ℝ, cexp (2 * π * t * ((c : ℂ) + y * I)) * bromG m S N ((c : ℂ) + y * I) := by
    simp only [hpt]
  -- the subtracted integrand is `e^{2 pi t z} f_0 - f_0`
  have hA : ∀ z : ℂ, z ^ (-(1 / 2 : ℂ)) * ((cexp (2 * π * t * z) - 1) * cexp (-(2 * π * S) / z)) *
      (∑' n : ℕ, m n * cexp (-(2 * π) / z) ^ n) * (1 - cexp (-(2 * π * (N : ℂ)) / z)) =
      cexp (2 * π * t * z) * bromG m S N z - bromG m S N z := by
    intro z
    unfold bromG
    ring
  have hAint : ∫ y : ℝ, ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        ((cexp (2 * π * t * ((c : ℂ) + y * I)) - 1) * cexp (-(2 * π * S) / ((c : ℂ) + y * I))) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / ((c : ℂ) + y * I))) =
      ∫ y : ℝ, cexp (2 * π * t * ((c : ℂ) + y * I)) * bromG m S N ((c : ℂ) + y * I) := by
    simp only [hA]
    rw [integral_sub hBint hGint, hGzero, sub_zero]
  rw [hBeq] at hB
  rw [hAint]
  exact hB

/-- **`isl:eq-H9`** (subtracted Bromwich identity), the case `N = 1` of `bromwich_subtracted_N`: the factor `1 - q`
and the differences `C_1(S+n,t) - C_1(S+n+1,t)`. -/
theorem bromwich_subtracted {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (m : ℕ → ℂ)
    (hm : Summable fun n => ‖m n‖) (S : ℂ) :
    ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ y : ℝ,
      ((c : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
        ((cexp (2 * π * t * ((c : ℂ) + y * I)) - 1) * cexp (-(2 * π * S) / ((c : ℂ) + y * I))) *
        (∑' n : ℕ, m n * cexp (-(2 * π) / ((c : ℂ) + y * I)) ^ n) *
        (1 - cexp (-(2 * π) / ((c : ℂ) + y * I)))) =
      ∑' n : ℕ, m n * (chiC 1 (S + n) (t : ℂ) - chiC 1 (S + n + 1) (t : ℂ)) := by
  have h := bromwich_subtracted_N hc ht 1 m hm S
  simp only [Nat.cast_one, mul_one] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_subtracted_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_subtracted_N

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_subtracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.bromwich_subtracted

end FormalResearch.ModularBootstrap.Spin.SpinZ
