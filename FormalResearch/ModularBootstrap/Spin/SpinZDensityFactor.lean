module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDensity

/-!
# SPIN-Z Part A: Kloosterman factorisation `eq:L5`

Paper II, `spinning_integer_liouville.tex`, `spinnotes:L1`(1).  For `c | N` the Kloosterman phase in
`eq:L4` does not depend on `(eps_L, eps_R)` (`kloo_add_mul_of_dvd`) and the four-term sum factors into
products of the chiral shifts `K_N^{(c)}`:

`rho^{(8,N,M,c)}_{b,j}(E,J) = 2 S(j,J;c)/(c sqrt(E^2-J^2)) [K_N^{(c)}(beta_j;E+J) K_N^{(c)}(beta_0;E-J)
   - K_N^{(c)}(beta_{j+M};E+J) K_N^{(c)}(beta_M;E-J)]`   (`rhoC_factor`),

with `K_N^{(c)}(beta_k; u) = chiS a c k N b u`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.NumberTheory

/-- **`eq:L5`** (`c | N`). -/
theorem rhoC_factor {a : ℝ} (N M : ℕ) (c : ℕ+) (hc : (c : ℕ) ∣ N) (j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ) :
    rhoC a N M c j b E J =
      ((2 / ((c : ℝ) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) : ℝ) : ℂ) * kloo (c : ℕ) j J *
        (chiS a (c : ℕ) j N b (E + J) * chiS a (c : ℕ) 0 N b (E - J)
          - chiS a (c : ℕ) ((j : ℝ) + M) N b (E + J) * chiS a (c : ℕ) M N b (E - J)) := by
  have hk : ∀ eL eR : ℕ, kloo (c : ℕ) ((j : ℤ) + N * ((eL : ℤ) - eR)) J = kloo (c : ℕ) j J :=
    fun eL eR => kloo_add_mul_of_dvd hc _ _ _
  unfold rhoC
  simp only [hk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, deltaC, deltaA, chiS]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero, zero_add, pow_zero,
    pow_one, zero_add]
  push_cast
  simp only [← add_assoc, add_zero]
  have h1 : (2 * (a : ℂ) * b ^ 2 + j + N + M : ℂ) = 2 * a * b ^ 2 + j + M + N := by ring
  have h2 : (2 * (a : ℂ) * b ^ 2 + N + M : ℂ) = 2 * a * b ^ 2 + M + N := by ring
  rw [h1, h2]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_factor

end FormalResearch.ModularBootstrap.Spin.SpinZ
