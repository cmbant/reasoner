module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidEuler

/-!
# FIVE-U assembly A4: from the log-sums to the window product

`prod_erase_exp`: `∏_{k ∈ [2,L]}(1 + a_k) = (1 + a_n) exp(∑_{k ≠ n} log(1 + a_k))` for `a_k ≥ 0`.
`exp_sum_pair`: `exp(∑_{m=1}^M [log(1+W/(m+ς)²) + log(1+W/(m-ς)²)]) = ∏_{j<M}(1+W/(ς+j+1)²)(1+W/(ς-j-1)²)`.
`euler_glue`: `Eul · exp(-2W/(M-3/4)) ≤ (1 + W/ς²) exp(P)` for the pair sum `P` of the equispaced comb (`pairProd_gap`).
Class: proved.
-/

@[expose] public section

open Finset
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGlue

open UpperA4Euler

lemma prod_erase_exp {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {L n : ℕ} (hn : n ∈ Icc 2 L) :
    ∏ k ∈ Icc 2 L, (1 + a k) = (1 + a n) * Real.exp (∑ k ∈ (Icc 2 L).erase n, Real.log (1 + a k)) := by
  rw [← Finset.mul_prod_erase _ _ hn, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [Real.exp_log (by linarith [ha k])]

lemma exp_sum_pair {ς W : ℝ} (hW : 0 ≤ W) (_hς : ∀ m : ℤ, ς ≠ m) (M : ℕ) :
    Real.exp (∑ m ∈ Icc 1 M, (Real.log (1 + W / ((m : ℝ) + ς) ^ 2) + Real.log (1 + W / ((m : ℝ) - ς) ^ 2))) =
      ∏ j ∈ range M, ((1 + W / (ς + ((j : ℝ) + 1)) ^ 2) * (1 + W / (ς - ((j : ℝ) + 1)) ^ 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Real.exp_add, ih, Finset.prod_range_succ, Real.exp_add]
    have p1 : 0 < 1 + W / (((M + 1 : ℕ) : ℝ) + ς) ^ 2 := by positivity
    have p2 : 0 < 1 + W / (((M + 1 : ℕ) : ℝ) - ς) ^ 2 := by positivity
    rw [Real.exp_log p1, Real.exp_log p2]
    push_cast
    have e1 : ((M : ℝ) + 1 + ς) = ς + ((M : ℝ) + 1) := by ring
    have e2 : ((M : ℝ) + 1 - ς) ^ 2 = (ς - ((M : ℝ) + 1)) ^ 2 := by ring
    rw [e1, e2]

lemma euler_glue {ς W : ℝ} (hς : ∀ m : ℤ, ς ≠ m) (hςb : |ς| ≤ 3 / 4) (hW : 0 ≤ W) {M : ℕ} (hM : 1 ≤ M) {P : ℝ}
    (hP : P = ∑ m ∈ Icc 1 M, (Real.log (1 + W / ((m : ℝ) + ς) ^ 2) + Real.log (1 + W / ((m : ℝ) - ς) ^ 2))) :
    (Real.sin (π * ς) ^ 2 + Real.sinh (π * Real.sqrt W) ^ 2) / Real.sin (π * ς) ^ 2 *
        Real.exp (-(2 * W / ((M : ℝ) - 3 / 4))) ≤ (1 + W / ς ^ 2) * Real.exp P := by
  have hg := pairProd_gap hς hςb hW hM
  have e : pairProd ς W M = (1 + W / ς ^ 2) * Real.exp P := by
    rw [hP, exp_sum_pair hW hς M, pairProd]
  rw [e] at hg
  have h1 : 0 < Real.exp (2 * W / ((M : ℝ) - 3 / 4)) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h1]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGlue.euler_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_glue

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGlue
