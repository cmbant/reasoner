module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.Exponential

/-!
# Even exponential-series tail

Used in the proof of (int:K-bound2) (Lemma INT-5A): the even series `∑ (rs)^{2n}/(2n)!` is
`cosh(rs)`, and its tail from index `m` is controlled by `r^{-2m}` once `r ≥ 1`. The weight
`q^n` with `0 ≤ q ≤ 1` is the factor `(E/U)^n` of the paper; `q = 1` is the unweighted tail.

Proved: for `0 ≤ q ≤ 1`, `1 ≤ r`, `s ∈ ℝ`, `m ∈ ℕ`,
`∑_{n ≥ m} q^n s^{2n}/(2n)! ≤ q^m r^{-2m} cosh(rs)`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra

/-- **Exponential-series tail** (Lemma INT-5A, `int:poinc`, proof of `int:K-bound2`). For `0 ≤ q ≤ 1`,
`1 ≤ r`, real `s` and `m ∈ ℕ`:
`∑_{n ≥ m} q^n s^{2n}/(2n)! ≤ q^m (r^{2m})^{-1} cosh(r s)`.
The sum is written with an indicator `if m ≤ n` over all `n : ℕ`. -/
theorem exp_tail_le (q r s : ℝ) (m : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r) :
    ∑' n : ℕ, (if m ≤ n then q ^ n * s ^ (2 * n) / ((2 * n) ! : ℝ) else 0)
      ≤ q ^ m * (r ^ (2 * m))⁻¹ * Real.cosh (r * s) := by
  have hr0 : 0 < r := by linarith
  have hg : HasSum (fun n : ℕ => (r * s) ^ (2 * n) / ((2 * n) ! : ℝ)) (Real.cosh (r * s)) :=
    Real.hasSum_cosh (r * s)
  have hgnn : ∀ n : ℕ, 0 ≤ (r * s) ^ (2 * n) / ((2 * n) ! : ℝ) := fun n => by
    apply div_nonneg
    · rw [pow_mul]
      positivity
    · positivity
  have hc : 0 ≤ q ^ m * (r ^ (2 * m))⁻¹ := by positivity
  set f : ℕ → ℝ := fun n => if m ≤ n then q ^ n * s ^ (2 * n) / ((2 * n) ! : ℝ) else 0 with hf
  have hfnn : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]
    split_ifs
    · apply div_nonneg
      · apply mul_nonneg (pow_nonneg hq0 n)
        rw [pow_mul]
        positivity
      · positivity
    · exact le_refl 0
  have hfle : ∀ n, f n ≤ q ^ m * (r ^ (2 * m))⁻¹ * ((r * s) ^ (2 * n) / ((2 * n) ! : ℝ)) := by
    intro n
    simp only [hf]
    split_ifs with hmn
    · have hqn : q ^ n ≤ q ^ m := pow_le_pow_of_le_one hq0 hq1 hmn
      have hr2 : r ^ (2 * m) ≤ r ^ (2 * n) := pow_le_pow_right₀ hr (by omega)
      have hpos : 0 < r ^ (2 * m) := by positivity
      have key : 1 ≤ r ^ (2 * n) * (r ^ (2 * m))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact hr2
      have hs : s ^ (2 * n) ≤ (r * s) ^ (2 * n) * (r ^ (2 * m))⁻¹ := by
        have hss : (0 : ℝ) ≤ s ^ (2 * n) := by
          rw [pow_mul]
          positivity
        calc s ^ (2 * n) = 1 * s ^ (2 * n) := (one_mul _).symm
          _ ≤ (r ^ (2 * n) * (r ^ (2 * m))⁻¹) * s ^ (2 * n) :=
              mul_le_mul_of_nonneg_right key hss
          _ = (r * s) ^ (2 * n) * (r ^ (2 * m))⁻¹ := by rw [mul_pow]; ring
      have hnum : q ^ n * s ^ (2 * n) ≤ q ^ m * ((r * s) ^ (2 * n) * (r ^ (2 * m))⁻¹) :=
        mul_le_mul hqn hs (by rw [pow_mul]; positivity) (by positivity)
      have hfac : (0 : ℝ) < ((2 * n) ! : ℝ) := by positivity
      calc q ^ n * s ^ (2 * n) / ((2 * n) ! : ℝ)
          ≤ q ^ m * ((r * s) ^ (2 * n) * (r ^ (2 * m))⁻¹) / ((2 * n) ! : ℝ) :=
            div_le_div_of_nonneg_right hnum hfac.le
        _ = q ^ m * (r ^ (2 * m))⁻¹ * ((r * s) ^ (2 * n) / ((2 * n) ! : ℝ)) := by ring
    · have := hgnn n
      exact mul_nonneg hc this
  have hfsum : Summable f :=
    Summable.of_nonneg_of_le hfnn (fun n => hfle n) (hg.summable.mul_left _)
  have hbound : ∑' n, f n ≤ ∑' n, q ^ m * (r ^ (2 * m))⁻¹ * ((r * s) ^ (2 * n) / ((2 * n) ! : ℝ)) :=
    hfsum.tsum_le_tsum hfle (hg.summable.mul_left _)
  rw [tsum_mul_left, hg.tsum_eq] at hbound
  exact hbound

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.exp_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.exp_tail_le

end FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra
