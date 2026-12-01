module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FIVE-U package E7, tail sums: telescoping bound for `∑ k^{-4/3}`

For `n > 0` with `p = n^{-1/3}`, `q = (n+1)^{-1/3}`, one has `q^4 ≤ 3 (p - q)` (`tail_tele4`).
Summing over `k = f+1+m` telescopes, so for `f ≥ 1` and every finite set `s` of indices,
`∑_{m ∈ s} ((f+1+m)^{-1/3})^4 ≤ 3 f^{-1/3}` (`tail_sum_t4_le`).  This is the only analytic
input in the tail estimate `log wTail = O(1/c)`.  Class: proved.
-/

@[expose] public section

open Finset

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- `(x^{-1/3})^3 · x = 1` for `x > 0`. -/
lemma tail_cube_rpow {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 3 : ℝ))) ^ 3 * x = 1 := by
  have h : (x ^ (-(1 / 3 : ℝ))) ^ 3 = x ^ (-1 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [h, Real.rpow_neg_one, inv_mul_cancel₀ hx.ne']

/-- One-step estimate: `q^4 ≤ 3 (p - q)` where `p = n^{-1/3}`, `q = (n+1)^{-1/3}`. -/
lemma tail_tele4 {n : ℝ} (hn : 0 < n) :
    ((n + 1) ^ (-(1 / 3 : ℝ))) ^ 4 ≤ 3 * (n ^ (-(1 / 3 : ℝ)) - (n + 1) ^ (-(1 / 3 : ℝ))) := by
  have hn1 : 0 < n + 1 := by linarith
  have hp : 0 < n ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hn _
  have hq : 0 < (n + 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hn1 _
  have h1 := tail_cube_rpow hn
  have h2 := tail_cube_rpow hn1
  set p := n ^ (-(1 / 3 : ℝ)) with hp_def
  set q := (n + 1) ^ (-(1 / 3 : ℝ)) with hq_def
  -- `p^3 - q^3 = p^3 q^3`, from `p^3 n = 1`, `q^3 (n+1) = 1`
  have hkey : (p ^ 3 - q ^ 3) * (n * (n + 1)) = p ^ 3 * q ^ 3 * (n * (n + 1)) := by
    linear_combination (n - (q ^ 3 * (n + 1) - 1)) * h1 - (n + 1) * h2
  have hpq3 : p ^ 3 - q ^ 3 = p ^ 3 * q ^ 3 :=
    mul_right_cancel₀ (by positivity : n * (n + 1) ≠ 0) hkey
  have hqp : q ≤ p := by
    by_contra h
    have h' : p < q := not_le.1 h
    have hpos : 0 < p ^ 3 * q ^ 3 := by positivity
    have hm := mul_pos (sub_pos.2 h') (show (0 : ℝ) < q ^ 2 + q * p + p ^ 2 by positivity)
    nlinarith [hm, hpos, hpq3]
  set Q := p ^ 2 + p * q + q ^ 2 with hQ
  have hQpos : 0 < Q := by positivity
  have hdiff : (p - q) * Q = p ^ 3 - q ^ 3 := by rw [hQ]; ring
  have hmain : (3 * (p - q) - q ^ 4) * Q = q ^ 3 * ((p - q) * (3 * p ^ 2 + 2 * p * q + q ^ 2)) := by
    linear_combination 3 * hdiff + 3 * hpq3
  have hnonneg : 0 ≤ q ^ 3 * ((p - q) * (3 * p ^ 2 + 2 * p * q + q ^ 2)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 hqp) (by positivity))
  have h5 : 0 ≤ (3 * (p - q) - q ^ 4) * Q := hmain ▸ hnonneg
  have h6 : 0 ≤ 3 * (p - q) - q ^ 4 := (mul_nonneg_iff_of_pos_right hQpos).1 h5
  linarith

/-- Telescoped partial sums: `∑_{m<N} ((f+1+m)^{-1/3})^4 ≤ 3 (f^{-1/3} - (f+N)^{-1/3})`. -/
lemma tail_sum_t4_telescope {f : ℕ} (hf : 1 ≤ f) (N : ℕ) :
    ∑ m ∈ range N, (((f + 1 + m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 ≤
      3 * ((f : ℝ) ^ (-(1 / 3 : ℝ)) - ((f : ℝ) + N) ^ (-(1 / 3 : ℝ))) := by
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) < (f : ℝ) + N := by positivity
    have h := tail_tele4 hn
    have e1 : ((f + 1 + N : ℕ) : ℝ) = (f : ℝ) + N + 1 := by push_cast; ring
    have e2 : ((f : ℝ) + ((N + 1 : ℕ) : ℝ)) = (f : ℝ) + N + 1 := by push_cast; ring
    rw [e1, e2]
    linarith

/-- The uniform bound `∑_{m ∈ s} ((f+1+m)^{-1/3})^4 ≤ 3 f^{-1/3}` over every finite `s`. -/
lemma tail_sum_t4_le {f : ℕ} (hf : 1 ≤ f) (s : Finset ℕ) :
    ∑ m ∈ s, (((f + 1 + m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 ≤
      3 * (f : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  have hsub : ∑ m ∈ s, (((f + 1 + m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 ≤
      ∑ m ∈ range N, (((f + 1 + m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg hN (fun m _ _ => by positivity)
  have htel := tail_sum_t4_telescope hf N
  have hnn : 0 ≤ ((f : ℝ) + N) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by positivity) _
  linarith

/-- `((f+1+m)^{-1/3})^6 = ((f+1+m : ℝ))⁻¹ ^ 2`: the cube of `x^{-1/3}` is `x⁻¹`. -/
lemma tail_pow6 {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 3 : ℝ))) ^ 6 = (x⁻¹) ^ 2 := by
  have h := tail_cube_rpow hx
  have h3 : (x ^ (-(1 / 3 : ℝ))) ^ 3 = x⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_sum_t4_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_sum_t4_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
