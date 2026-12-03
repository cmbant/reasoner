module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Lagrange weights on the paper's shifted integer nodes

Finite algebra behind the band inversion of Lemma INT-5C (`int:lat-repair`).

For `m ≥ 1` and `θ ∈ [0,1]` the nodes are `x_j = (j + θ)/m`, `0 ≤ j < m`. In the
scaled variable `y = m x` the Lagrange basis at a point `v` is
`ℓ_i(v,θ) = ∏_{j ≠ i} (m v - j - θ)/(i - j)`, which is the weight of the paper.

Proved here (no CFT input):
* `latBasis_moment`: `∑ ℓ_i p(x_i) = p(v)` for real polynomials of degree `< m`;
* `latBasis_abs_sum_le`: `∑ |ℓ_i| ≤ (4m)^(m-1)/(m-1)!` for `|v| ≤ 1`;
* `latBasis_abs_sum_le_exp`: the same sum is `≤ exp(4m)`.
-/

@[expose] public section

open Polynomial Finset
open scoped Nat

namespace FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra

/-- The interpolation nodes `x_j = (j + θ)/m` of Lemma INT-5C. -/
noncomputable def latNode (m : ℕ) (θ : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + θ) / m

/-- The Lagrange basis polynomial of the nodes `latNode m θ` on `range m`. -/
noncomputable def latBasis (m : ℕ) (θ : ℝ) (i : ℕ) : ℝ[X] :=
  Lagrange.basis (range m) (latNode m θ) i

lemma latNode_injOn {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    Set.InjOn (latNode m θ) (↑(range m) : Set ℕ) := by
  intro a _ b _ h
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact this.ne'
  unfold latNode at h
  rw [div_left_inj₀ hm0] at h
  exact_mod_cast (by linarith : (a : ℝ) = b)

/-- Evaluation of the basis polynomial in the paper's product form
`∏_{j ≠ i} (m v - j - θ)/(i - j)`. -/
lemma latBasis_eval {m : ℕ} (hm : 1 ≤ m) (θ v : ℝ) {i : ℕ} (_hi : i ∈ range m) :
    (latBasis m θ i).eval v =
      ∏ j ∈ (range m).erase i, ((m : ℝ) * v - j - θ) / ((i : ℝ) - j) := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact this.ne'
  unfold latBasis Lagrange.basis
  rw [eval_prod]
  apply prod_congr rfl
  intro j hj
  have hji : (i : ℝ) - j ≠ 0 := by
    have : j ≠ i := (mem_erase.mp hj).1
    have : (j : ℝ) ≠ i := by exact_mod_cast this
    exact sub_ne_zero.mpr (Ne.symm this)
  unfold Lagrange.basisDivisor latNode
  have e1 : ((i : ℝ) + θ) / m - ((j : ℝ) + θ) / m = ((i : ℝ) - j) / m := by ring
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [e1, inv_div]
  field_simp
  ring

/-- **Moment reproduction** (Lemma INT-5C, `int:lat-repair`, the interpolation step). For `m ≥ 1` distinct nodes
`x_j = (j+θ)/m`, `0 ≤ j < m`, the weights `ℓ_i(v,θ)` reproduce every real polynomial `p` of
degree `< m`: `∑_i ℓ_i(v,θ) p(x_i) = p(v)`. -/
theorem latBasis_moment {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) (p : ℝ[X]) (hp : p.degree < m) (v : ℝ) :
    ∑ i ∈ range m, (latBasis m θ i).eval v * p.eval (latNode m θ i) = p.eval v := by
  have hdeg : p.degree < (range m).card := by
    rw [card_range]; exact hp
  have hpe := Lagrange.eq_interpolate (latNode_injOn hm θ) hdeg
  have h := congrArg (fun q : ℝ[X] => q.eval v) hpe
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  simp only [latBasis]
  ring

/-- The order-`(m-1)` binomial identity `∑_i 1/(i!(m-1-i)!) = 2^(m-1)/(m-1)!`. -/
lemma sum_inv_factorial_mul (n : ℕ) :
    ∑ i ∈ range (n + 1), (1 : ℝ) / ((i ! : ℝ) * ((n - i)! : ℝ)) = 2 ^ n / (n ! : ℝ) := by
  have key : ∀ i ∈ range (n + 1),
      (1 : ℝ) / ((i ! : ℝ) * ((n - i)! : ℝ)) = ((n.choose i : ℕ) : ℝ) / (n ! : ℝ) := by
    intro i hi
    have hle : i ≤ n := by
      have := mem_range.mp hi
      omega
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have h' : ((n.choose i : ℕ) : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast h
    have hi0 : (i ! : ℝ) ≠ 0 := by positivity
    have hj0 : ((n - i)! : ℝ) ≠ 0 := by positivity
    have hn0 : (n ! : ℝ) ≠ 0 := by positivity
    rw [← h']
    have hc : ((n.choose i : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n.choose i := Nat.choose_pos hle
      positivity
    field_simp
  rw [sum_congr rfl key]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  have := Nat.sum_range_choose n
  exact_mod_cast this

/-- Product of the factors `|i - j|`, `j ≠ i` in `range m`, equals `i! (m-1-i)!`. -/
lemma prod_erase_abs_sub (m i : ℕ) (hi : i ∈ range m) :
    ∏ j ∈ (range m).erase i, |(i : ℝ) - j| = (i ! : ℝ) * ((m - 1 - i)! : ℝ) := by
  have hi' : i < m := mem_range.mp hi
  have hsplit : (range m).erase i = range i ∪ Ico (i + 1) m := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range i) (Ico (i + 1) m) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [mem_range, mem_Ico] at hj hj'
    omega
  rw [hsplit, prod_union hdisj]
  congr 1
  · -- the left block: ∏_{j<i} (i - j) = i!
    rw [← prod_range_reflect]
    have : ∀ j ∈ range i, |(i : ℝ) - ((i - 1 - j : ℕ) : ℝ)| = ((j : ℝ) + 1) := by
      intro j hj
      have hj' : j < i := mem_range.mp hj
      have hcast : ((i - 1 - j : ℕ) : ℝ) = (i : ℝ) - ((j : ℝ) + 1) := by
        have h1 : i - 1 - j + (j + 1) = i := by omega
        have h2 : ((i - 1 - j : ℕ) : ℝ) + ((j : ℝ) + 1) = (i : ℝ) := by
          exact_mod_cast h1
        linarith
      rw [hcast, sub_sub_cancel, abs_of_nonneg (by positivity)]
    rw [prod_congr rfl this]
    have hfac : ∏ j ∈ range i, ((j : ℝ) + 1) = (i ! : ℝ) := by
      have := Finset.prod_range_add_one_eq_factorial i
      exact_mod_cast this
    exact hfac
  · -- the right block: ∏_{j=i+1}^{m-1} (j - i) = (m-1-i)!
    rw [prod_Ico_eq_prod_range]
    have hlen : m - (i + 1) = m - 1 - i := by omega
    rw [hlen]
    have : ∀ k ∈ range (m - 1 - i), |(i : ℝ) - ((i + 1 + k : ℕ) : ℝ)| = (k : ℝ) + 1 := by
      intro k _
      have hcast : ((i + 1 + k : ℕ) : ℝ) = (i : ℝ) + ((k : ℝ) + 1) := by push_cast; ring
      rw [hcast, show (i : ℝ) - ((i : ℝ) + ((k : ℝ) + 1)) = -((k : ℝ) + 1) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    rw [prod_congr rfl this]
    have := Finset.prod_range_add_one_eq_factorial (m - 1 - i)
    exact_mod_cast this

/-- **Weight bound** (Lemma INT-5C, `int:lat-repair`). For `m ≥ 1`, nodes `x_j = (j+θ)/m` with `θ ∈ [0,1]` and a
point `|v| ≤ 1`: `∑_i |ℓ_i(v,θ)| ≤ (4m)^(m-1)/(m-1)!`. -/
theorem latBasis_abs_sum_le {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (v : ℝ) (hv : |v| ≤ 1) :
    ∑ i ∈ range m, |(latBasis m θ i).eval v| ≤ (4 * (m : ℝ)) ^ (m - 1) / ((m - 1)! : ℝ) := by
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have term : ∀ i ∈ range m,
      |(latBasis m θ i).eval v| ≤ (2 * (m : ℝ)) ^ (m - 1) * (1 / ((i ! : ℝ) * ((m - 1 - i)! : ℝ))) := by
    intro i hi
    rw [latBasis_eval hm θ v hi, abs_prod]
    have hnum : ∀ j ∈ (range m).erase i,
        |((m : ℝ) * v - j - θ) / ((i : ℝ) - j)| ≤ (2 * (m : ℝ)) / |(i : ℝ) - j| := by
      intro j hj
      have hj' : j < m := mem_range.mp (mem_of_mem_erase hj)
      have hj1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj'
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have habs : |(m : ℝ) * v - j - θ| ≤ 2 * (m : ℝ) := by
        rw [abs_le]
        constructor
        · nlinarith only [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ v + 1), hθ1, hj1, hθ0]
        · nlinarith only [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ 1 - v), hθ0, hj0]
      rw [abs_div]
      gcongr
    calc ∏ j ∈ (range m).erase i, |((m : ℝ) * v - j - θ) / ((i : ℝ) - j)|
        ≤ ∏ j ∈ (range m).erase i, (2 * (m : ℝ)) / |(i : ℝ) - j| :=
          by
            gcongr with j hj
            exact hnum j hj
      _ = (2 * (m : ℝ)) ^ (m - 1) / ∏ j ∈ (range m).erase i, |(i : ℝ) - j| := by
          rw [prod_div_distrib, prod_const, card_erase_of_mem hi, card_range]
      _ = (2 * (m : ℝ)) ^ (m - 1) * (1 / ((i ! : ℝ) * ((m - 1 - i)! : ℝ))) := by
          rw [prod_erase_abs_sub m i hi, div_eq_mul_one_div]
  calc ∑ i ∈ range m, |(latBasis m θ i).eval v|
      ≤ ∑ i ∈ range m, (2 * (m : ℝ)) ^ (m - 1) * (1 / ((i ! : ℝ) * ((m - 1 - i)! : ℝ))) :=
        sum_le_sum term
    _ = (2 * (m : ℝ)) ^ (m - 1) * (∑ i ∈ range m, (1 : ℝ) / ((i ! : ℝ) * ((m - 1 - i)! : ℝ))) := by
        rw [mul_sum]
    _ = (2 * (m : ℝ)) ^ (m - 1) * (2 ^ (m - 1) / ((m - 1)! : ℝ)) := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [show n + 1 - 1 = n by omega, sum_inv_factorial_mul n]
    _ = (4 * (m : ℝ)) ^ (m - 1) / ((m - 1)! : ℝ) := by
        rw [show (4 * (m : ℝ)) ^ (m - 1) = (2 * (m : ℝ)) ^ (m - 1) * 2 ^ (m - 1) by
          rw [← mul_pow]; congr 1; ring]
        ring

/-- **Exponential bound** (Lemma INT-5C, `int:lat-repair`). The weight sum is at most `e^{4m}`, using
`x^k/k! ≤ e^x` with `x = 4m` and `k = m-1`. -/
theorem latBasis_abs_sum_le_exp {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (v : ℝ) (hv : |v| ≤ 1) :
    ∑ i ∈ range m, |(latBasis m θ i).eval v| ≤ Real.exp (4 * (m : ℝ)) :=
  have hx : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
  (latBasis_abs_sum_le hm θ hθ0 hθ1 v hv).trans (Real.pow_div_factorial_le_exp (4 * (m : ℝ)) hx (m - 1))

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.latBasis_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.latBasis_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.latBasis_abs_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.latBasis_abs_sum_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.latBasis_abs_sum_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.latBasis_abs_sum_le_exp

end FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra
