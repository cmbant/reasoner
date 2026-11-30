module

public import FormalResearch.ModularBootstrap.Mixtures.FloorLarge
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# PM-S0 sufficiency: the first nonzero moment (`positive_mixtures.tex` Proposition PM-S0)

Generic atomic data `λ = ∑ c_i δ_{r_i}`, `0 ≤ r_i ≤ R`, with `λ({0}) > 0` (`zmass`) and `g > 0` on `(0, ∞)`
(`gfun`, `g(y) = ∑ c_i e^{-r_i y}`).

* `exists_first_mom`: there is a first nonzero moment `m` (`mom j = 0` for `j < m`, `mom m ≠ 0`). The paper
  appeals to analyticity of `A`; here the elementary route: if all moments vanished, then
  `∑ c_i P(r_i) = 0` for `P = ∏_{s > 0 a shift} (X - s)`, but `∑ c_i P(r_i) = λ({0}) P(0) ≠ 0`.
* `first_mom_sign`: `(-1)^m mom m ≥ 0` (from `g > 0` near `0`: `g(y) = y^m b_m/m! + O(y^{m+1})`).
* `exists_first_mom_pos`: so `b_m = (-1)^m mom m > 0`.

All proved; atomic scope.
-/

@[expose] public section

open Finset Filter Topology Polynomial
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

variable {ι : Type*} [Fintype ι]

/-- If `λ({0}) > 0` then some moment is nonzero (no analyticity needed: a polynomial vanishing at the
positive shifts but not at `0` separates the atom at `0`). -/
theorem exists_nonzero_mom {c r : ι → ℝ} (hZ : 0 < zmass c r) :
    ∃ j, mom c r j ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set S : Finset ℝ := (univ.image r).filter fun s => s ≠ 0 with hS
  set P : ℝ[X] := ∏ s ∈ S, (X - C s) with hP
  have hev : ∀ x : ℝ, P.eval x = ∏ s ∈ S, (x - s) := by
    intro x; simp [hP, Polynomial.eval_prod]
  have hP0 : P.eval 0 ≠ 0 := by
    rw [hev]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have : s ≠ 0 := (Finset.mem_filter.mp hs).2
    simpa using this
  have hPr : ∀ i, r i ≠ 0 → P.eval (r i) = 0 := by
    intro i hi
    rw [hev]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem r (Finset.mem_univ i), hi⟩)
      (sub_self _)
  have h1 : ∑ i, c i * P.eval (r i) = zmass c r * P.eval 0 := by
    unfold zmass
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => r i = 0), Finset.sum_mul]
    have hz : ∑ i ∈ univ.filter (fun i => ¬ r i = 0), c i * P.eval (r i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hPr i (Finset.mem_filter.mp hi).2, mul_zero]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have h2 : ∑ i, c i * P.eval (r i) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, c i * (P.coeff j * r i ^ j) = P.coeff j * mom c r j := by
      unfold mom; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hall j, mul_zero]
  rw [h2] at h1
  exact mul_ne_zero hZ.ne' hP0 h1.symm

/-- A first nonzero moment exists. -/
theorem exists_first_mom {c r : ι → ℝ} (hZ : 0 < zmass c r) :
    ∃ m : ℕ, (∀ j < m, mom c r j = 0) ∧ mom c r m ≠ 0 := by
  classical
  have h := exists_nonzero_mom hZ
  exact ⟨Nat.find h, fun j hj => by
    have := Nat.find_min h hj; push Not at this; exact this, Nat.find_spec h⟩

/-- **Sign of the first nonzero moment**: if `g > 0` on `(0, ∞)` and the first `m` moments vanish, then
`(-1)^m mom m ≥ 0`. -/
theorem first_mom_sign {c r : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R)
    (hg : ∀ y : ℝ, 0 < y → 0 < gfun c r y) {m : ℕ} (hm : ∀ j < m, mom c r j = 0) :
    0 ≤ (-1) ^ m * mom c r m := by
  by_contra hneg
  push Not at hneg
  set b : ℝ := (-1) ^ m * mom c r m with hb
  set TV := tvOf c with hTVd
  have hTV : 0 ≤ TV := tvOf_nonneg c
  set κ : ℝ := 2 * TV * R ^ (m + 1) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set β : ℝ := -b / (m.factorial : ℝ) with hβ
  have hβ0 : 0 < β := by
    have : (0 : ℝ) < m.factorial := by positivity
    rw [hβ]; exact div_pos (by linarith) this
  set y : ℝ := min (1 / (R + 1)) (β / (κ + 1)) with hy
  have hy0 : 0 < y := lt_min (by positivity) (by positivity)
  have hy1 : y ≤ 1 / (R + 1) := min_le_left _ _
  have hy2 : y ≤ β / (κ + 1) := min_le_right _ _
  have hRy : R * y ≤ 1 := by
    have : y * (R + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hy1
    nlinarith
  -- Taylor remainder per atom
  have hrem : ∀ i, |Real.exp (-r i * y) - ∑ j ∈ range (m + 1), (-r i * y) ^ j / (j.factorial : ℝ)|
      ≤ 2 * (R * y) ^ (m + 1) := by
    intro i
    have hri := hr i
    have hru : r i * y ≤ R * y := mul_le_mul_of_nonneg_right hri.2 hy0.le
    have habs : |-r i * y| ≤ 1 := by
      rw [abs_of_nonpos (by nlinarith [mul_nonneg hri.1 hy0.le])]
      nlinarith
    have hb' := Real.exp_bound habs (n := m + 1) (by omega)
    refine hb'.trans ?_
    have hcoef : ((m + 1).succ : ℝ) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hf : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 1))
      have hs : ((m + 1).succ : ℝ) = m + 2 := by push_cast [Nat.succ_eq_add_one]; ring
      rw [hs]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hf (show (0 : ℝ) ≤ m + 1 by positivity)]
    have hpow : |-r i * y| ^ (m + 1) ≤ (R * y) ^ (m + 1) := by
      rw [abs_of_nonpos (by nlinarith [mul_nonneg hri.1 hy0.le])]
      exact pow_le_pow_left₀ (by nlinarith [mul_nonneg hri.1 hy0.le]) (by nlinarith) _
    calc |-r i * y| ^ (m + 1) * (((m + 1).succ : ℝ) / (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)))
        ≤ (R * y) ^ (m + 1) * 2 :=
          mul_le_mul hpow hcoef (by positivity) (by positivity)
      _ = _ := by ring
  -- g(y) = main + remainder
  have hmain : ∑ i, c i * ∑ j ∈ range (m + 1), (-r i * y) ^ j / (j.factorial : ℝ)
      = y ^ m * b / (m.factorial : ℝ) := by
    have : ∀ i, c i * ∑ j ∈ range (m + 1), (-r i * y) ^ j / (j.factorial : ℝ) =
        ∑ j ∈ range (m + 1), ((-y) ^ j / (j.factorial : ℝ)) * (c i * r i ^ j) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show -r i * y = (-y) * r i by ring, mul_pow]; ring
    simp_rw [this]
    rw [Finset.sum_comm]
    have h2 : ∀ j ∈ range (m + 1), ∑ i, ((-y) ^ j / (j.factorial : ℝ)) * (c i * r i ^ j) =
        ((-y) ^ j / (j.factorial : ℝ)) * mom c r j := fun j _ => by
      rw [← Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_range_succ]
    have h3 : ∑ j ∈ range m, ((-y) ^ j / (j.factorial : ℝ)) * mom c r j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hm j (Finset.mem_range.mp hj), mul_zero]
    rw [h3, zero_add, hb, neg_pow]
    ring
  have hgbound : gfun c r y ≤ y ^ m * b / (m.factorial : ℝ) + TV * (2 * (R * y) ^ (m + 1)) := by
    have : gfun c r y - ∑ i, c i * ∑ j ∈ range (m + 1), (-r i * y) ^ j / (j.factorial : ℝ)
        = ∑ i, c i * (Real.exp (-r i * y) -
          ∑ j ∈ range (m + 1), (-r i * y) ^ j / (j.factorial : ℝ)) := by
      unfold gfun; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : |gfun c r y - ∑ i, c i * ∑ j ∈ range (m + 1), (-r i * y) ^ j / (j.factorial : ℝ)|
        ≤ TV * (2 * (R * y) ^ (m + 1)) := by
      rw [this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hTVd]
      unfold tvOf
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hrem i) (abs_nonneg _)
    rw [← hmain]
    linarith [(abs_le.mp h4).2]
  have hpos := hg y hy0
  have hyR : TV * (2 * (R * y) ^ (m + 1)) = κ * y * y ^ m := by
    rw [hκ, mul_pow, pow_succ y m]; ring
  have hmf : (0 : ℝ) < m.factorial := by positivity
  have hkey : 0 < y ^ m * (b / (m.factorial : ℝ) + κ * y) := by
    have : y ^ m * (b / (m.factorial : ℝ) + κ * y) = y ^ m * b / (m.factorial : ℝ) + κ * y * y ^ m := by
      ring
    rw [this]; linarith
  have hlt : κ * y < β := by
    have : κ * y ≤ κ * (β / (κ + 1)) := mul_le_mul_of_nonneg_left hy2 hκ0
    have h5 : κ * (β / (κ + 1)) < β := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hb2 : b / (m.factorial : ℝ) = -β := by rw [hβ]; ring
  rw [hb2] at hkey
  have := (mul_pos_iff_of_pos_left (pow_pos hy0 m)).mp hkey
  linarith

/-- **First nonzero moment, with sign**: under `λ({0}) > 0` and `g > 0` on `(0, ∞)` there is `m` with
`mom j = 0` for `j < m` and `b_m = (-1)^m mom m > 0`. -/
theorem exists_first_mom_pos {c r : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R)
    (hZ : 0 < zmass c r) (hg : ∀ y : ℝ, 0 < y → 0 < gfun c r y) :
    ∃ m : ℕ, (∀ j < m, mom c r j = 0) ∧ 0 < (-1) ^ m * mom c r m := by
  obtain ⟨m, hm, hne⟩ := exists_first_mom hZ
  refine ⟨m, hm, lt_of_le_of_ne (first_mom_sign hR hr hg hm) ?_⟩
  intro h
  exact hne (by
    have : ((-1 : ℝ) ^ m) * mom c r m = 0 := h.symm
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
    · exact h1)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorCriterion.exists_first_mom_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorCriterion.exists_first_mom_pos

end FormalResearch.ModularBootstrap.Mixtures.FloorCriterion
