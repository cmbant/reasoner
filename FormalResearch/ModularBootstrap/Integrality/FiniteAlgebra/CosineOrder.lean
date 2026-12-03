module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Even-binomial bound for the order-`n` cosine product

Used in the proof of (int:K-bound2) (Lemma INT-5A). Writing the two real cosine arguments as
`A` and `D`, the product `cos A · cos D = ∑_{a,b} (-1)^{a+b} A^{2a} D^{2b} / ((2a)!(2b)!)` is
grouped by order `n = a + b`. Its order-`n` part is `cosProductOrder n A D` below. Since
`A^{2a} D^{2b}` is a polynomial in the energy `E'` of degree `a + b`, this is the term that the
moment cancellation kills for `n < m`.

Proved: `|cosProductOrder n A D| ≤ (|A| + |D|)^{2n}/(2n)!`, the exact form used in the proof.
-/

@[expose] public section

open Finset
open scoped Nat

namespace FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra

/-- The order-`n` part of `cos A · cos D` in the powers `A^2`, `D^2`:
`∑_{a=0}^{n} (-1)^n A^{2a} D^{2(n-a)} / ((2a)! (2(n-a))!)`. -/
noncomputable def cosProductOrder (n : ℕ) (A D : ℝ) : ℝ :=
  ∑ a ∈ range (n + 1),
    (-1 : ℝ) ^ n * (A ^ (2 * a) * D ^ (2 * (n - a))) / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ))

/-- The binomial identity behind the bound: `(x+y)^{2n}/(2n)! = ∑_{k ≤ 2n} x^k y^{2n-k}/(k!(2n-k)!)`
for nonnegative `x, y`, the sum of the absolute values of all even and odd powers. -/
lemma add_pow_two_mul_div_factorial (x y : ℝ) (n : ℕ) :
    (x + y) ^ (2 * n) / ((2 * n) ! : ℝ) =
      ∑ k ∈ range (2 * n + 1), x ^ k * y ^ (2 * n - k) / ((k ! : ℝ) * ((2 * n - k) ! : ℝ)) := by
  rw [add_pow]
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hle : k ≤ 2 * n := by
    have := mem_range.mp hk
    omega
  have h := Nat.choose_mul_factorial_mul_factorial hle
  have h' : ((2 * n).choose k : ℝ) * (k ! : ℝ) * ((2 * n - k) ! : ℝ) = ((2 * n) ! : ℝ) := by
    exact_mod_cast h
  have hch : ((2 * n).choose k : ℝ) ≠ 0 := by
    have : 0 < (2 * n).choose k := Nat.choose_pos hle
    positivity
  have hk0 : (k ! : ℝ) ≠ 0 := by positivity
  have hj0 : ((2 * n - k) ! : ℝ) ≠ 0 := by positivity
  rw [← h']
  field_simp

/-- **Even-binomial coefficient bound** (Lemma INT-5A, `int:poinc`, proof of `int:K-bound2`). For real `A, D` and `n ∈ ℕ`,
the order-`n` part of `cos A · cos D` is bounded by `(|A|+|D|)^{2n}/(2n)!`. -/
theorem cosProductOrder_abs_le (n : ℕ) (A D : ℝ) :
    |cosProductOrder n A D| ≤ (|A| + |D|) ^ (2 * n) / ((2 * n) ! : ℝ) := by
  unfold cosProductOrder
  let g : ℕ → ℝ := fun k => |A| ^ k * |D| ^ (2 * n - k) / ((k ! : ℝ) * ((2 * n - k) ! : ℝ))
  have hgnn : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]
    positivity
  have hterm : ∀ a ∈ range (n + 1),
      |(-1 : ℝ) ^ n * (A ^ (2 * a) * D ^ (2 * (n - a))) / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ))|
        = |A| ^ (2 * a) * |D| ^ (2 * (n - a)) /
            (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ)) := by
    intro a _
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  have hinj : Set.InjOn (fun a : ℕ => 2 * a) (↑(range (n + 1)) : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc |cosProductOrder n A D|
      ≤ ∑ a ∈ range (n + 1),
          |(-1 : ℝ) ^ n * (A ^ (2 * a) * D ^ (2 * (n - a))) / (((2 * a) ! : ℝ) * ((2 * (n - a)) ! : ℝ))| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ range (n + 1), g (2 * a) := by
        apply sum_congr rfl
        intro a ha
        have h2 : 2 * n - 2 * a = 2 * (n - a) := by
          have := mem_range.mp ha
          omega
        rw [hterm a ha]
        simp only [g]
        rw [h2]
    _ = ∑ k ∈ (range (n + 1)).image (fun a : ℕ => 2 * a), g k := by
        rw [sum_image hinj]
    _ ≤ ∑ k ∈ range (2 * n + 1), g k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [mem_image, mem_range] at hk
          obtain ⟨a, ha, rfl⟩ := hk
          simp only [mem_range]
          omega
        · intro k _ _
          exact hgnn k
    _ = (|A| + |D|) ^ (2 * n) / ((2 * n) ! : ℝ) := by
        rw [add_pow_two_mul_div_factorial]

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.cosProductOrder_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.cosProductOrder_abs_le

end FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra
