module

public import Mathlib

/-!
# Kloosterman sums

`kloo c m J = S(m, J; c) = sum_{d in (Z/cZ)^x} e((m d^{-1} + J d)/c)`, defined with `ZMod.stdAddChar`
(no `Weil` bound is needed or proved).  Proved: the trivial bound `|S(m, J; c)| <= c`
(`norm_kloo_le`), periodicity in the first argument modulo `c` (`kloo_add_mul_of_dvd`: `c | N` gives
`S(m + N k, J; c) = S(m, J; c)`), the same in the second argument, and the value at `c = 1`
(`kloo_one`).

The sum is over the unit group, so the modulus carries a `NeZero` instance; for a positive natural
number `n : ℕ+` the instance is available as `kloo n`.
-/

@[expose] public section

open scoped BigOperators

namespace FormalResearch.NumberTheory

/-- The Kloosterman sum `S(m, J; c) = sum_{d in (Z/cZ)^x} e((m d^{-1} + J d)/c)`. -/
noncomputable def kloo (c : ℕ) [NeZero c] (m J : ℤ) : ℂ :=
  ∑ d : (ZMod c)ˣ,
    ZMod.stdAddChar ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c) + (J : ZMod c) * (d : ZMod c))

/-- **Trivial bound** `|S(m, J; c)| <= c`. -/
theorem norm_kloo_le (c : ℕ) [NeZero c] (m J : ℤ) : ‖kloo c m J‖ ≤ c := by
  unfold kloo
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ d : (ZMod c)ˣ,
      ‖(ZMod.stdAddChar ((m : ZMod c) * ((d⁻¹ : (ZMod c)ˣ) : ZMod c)
        + (J : ZMod c) * (d : ZMod c)) : ℂ)‖ = 1 := by
    intro d
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ : Finset (ZMod c)ˣ).card ≤ c := by
    rw [← Fintype.card, ZMod.card_units_eq_totient]
    exact Nat.totient_le c
  exact_mod_cast this

/-- Periodicity in `m` modulo `c`: `c | N` gives `S(m + N k, J; c) = S(m, J; c)`. -/
theorem kloo_add_mul_of_dvd {c N : ℕ} [NeZero c] (h : c ∣ N) (m J k : ℤ) :
    kloo c (m + N * k) J = kloo c m J := by
  unfold kloo
  have : ((N : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff N c).mpr h
  simp [Int.cast_add, Int.cast_mul, this]

/-- Periodicity in `J` modulo `c`: `c | N` gives `S(m, J + N k; c) = S(m, J; c)`. -/
theorem kloo_add_mul_right_of_dvd {c N : ℕ} [NeZero c] (h : c ∣ N) (m J k : ℤ) :
    kloo c m (J + N * k) = kloo c m J := by
  unfold kloo
  have : ((N : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff N c).mpr h
  simp [Int.cast_add, Int.cast_mul, this]

/-- `S(m, J; 1) = 1`. -/
theorem kloo_one (m J : ℤ) : kloo 1 m J = 1 := by
  unfold kloo
  have : ∀ x : ZMod 1, x = 0 := fun x => Subsingleton.elim _ _
  simp [this]

/-- info: 'FormalResearch.NumberTheory.norm_kloo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.NumberTheory.norm_kloo_le

/-- info: 'FormalResearch.NumberTheory.kloo_add_mul_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.NumberTheory.kloo_add_mul_of_dvd

end FormalResearch.NumberTheory
