module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler

/-!
# FIVE-U assembly A4: the tail of the shifted Euler product

`pairProd_gap`: for `|ς| ≤ 3/4`, `ς ∉ ℤ`, `W ≥ 0`, `M ≥ 1`:
`(sin²πς + sinh²π√W)/sin²πς ≤ pairProd ς W M · exp(2W/(M - 3/4))`.  (The partial products increase to the limit; the factors
beyond `M` are `≤ exp(2W/(j+1/4)²)` and `1/(j+1/4)² ≤ 1/(j-3/4) - 1/(j+1/4)` telescopes.)  Class: proved.
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler

lemma pairProd_succ (ς W : ℝ) (N : ℕ) :
    pairProd ς W (N + 1) = pairProd ς W N *
      ((1 + W / (ς + ((N : ℝ) + 1)) ^ 2) * (1 + W / (ς - ((N : ℝ) + 1)) ^ 2)) := by
  simp only [pairProd, Finset.prod_range_succ]; ring

lemma pairProd_pos {ς W : ℝ} (hW : 0 ≤ W) (N : ℕ) : 0 ≤ pairProd ς W N := by
  induction N with
  | zero => simp only [pairProd, Finset.range_zero, Finset.prod_empty, mul_one]; positivity
  | succ N ih => rw [pairProd_succ]; positivity

lemma pairProd_step {ς W : ℝ} (hς : |ς| ≤ 3 / 4) (hW : 0 ≤ W) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    pairProd ς W N ≤ pairProd ς W M * Real.exp (2 * W * (1 / ((M : ℝ) - 3 / 4) - 1 / ((N : ℝ) - 3 / 4))) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [pairProd_succ]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (hM.trans hN)
    have hab := abs_le.1 hς
    have h1 : (N : ℝ) + 1 / 4 ≤ |ς + ((N : ℝ) + 1)| := by
      rw [le_abs]; left; linarith
    have h2 : (N : ℝ) + 1 / 4 ≤ |ς - ((N : ℝ) + 1)| := by
      rw [le_abs]; right; linarith
    have hq : 0 < (N : ℝ) + 1 / 4 := by linarith
    have e1 : W / (ς + ((N : ℝ) + 1)) ^ 2 ≤ W / ((N : ℝ) + 1 / 4) ^ 2 := by
      apply div_le_div_of_nonneg_left hW (by positivity)
      rw [← sq_abs (ς + ((N : ℝ) + 1))]; exact pow_le_pow_left₀ hq.le h1 2
    have e2 : W / (ς - ((N : ℝ) + 1)) ^ 2 ≤ W / ((N : ℝ) + 1 / 4) ^ 2 := by
      apply div_le_div_of_nonneg_left hW (by positivity)
      rw [← sq_abs (ς - ((N : ℝ) + 1))]; exact pow_le_pow_left₀ hq.le h2 2
    have tel : 1 / ((N : ℝ) + 1 / 4) ^ 2 ≤ 1 / ((N : ℝ) - 3 / 4) - 1 / (((N + 1 : ℕ) : ℝ) - 3 / 4) := by
      push_cast
      have h3 : 0 < (N : ℝ) - 3 / 4 := by linarith
      rw [div_sub_div _ _ h3.ne' (by linarith : (N : ℝ) + 1 - 3 / 4 ≠ 0), div_le_div_iff₀ (by positivity) (mul_pos h3 (by linarith))]
      nlinarith
    have hf : (1 + W / (ς + ((N : ℝ) + 1)) ^ 2) * (1 + W / (ς - ((N : ℝ) + 1)) ^ 2) ≤
        Real.exp (2 * W * (1 / ((N : ℝ) - 3 / 4) - 1 / (((N + 1 : ℕ) : ℝ) - 3 / 4))) := by
      have a1 := Real.add_one_le_exp (W / (ς + ((N : ℝ) + 1)) ^ 2)
      have a2 := Real.add_one_le_exp (W / (ς - ((N : ℝ) + 1)) ^ 2)
      have p1 : 0 ≤ W / (ς + ((N : ℝ) + 1)) ^ 2 := by positivity
      have p2 : 0 ≤ W / (ς - ((N : ℝ) + 1)) ^ 2 := by positivity
      calc _ ≤ Real.exp (W / (ς + ((N : ℝ) + 1)) ^ 2) * Real.exp (W / (ς - ((N : ℝ) + 1)) ^ 2) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
        _ = Real.exp (W / (ς + ((N : ℝ) + 1)) ^ 2 + W / (ς - ((N : ℝ) + 1)) ^ 2) := (Real.exp_add _ _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_left tel hW
          have e3 : W * (1 / ((N : ℝ) + 1 / 4) ^ 2) = W / ((N : ℝ) + 1 / 4) ^ 2 := by ring
          nlinarith
    calc pairProd ς W N * _ ≤ (pairProd ς W M * Real.exp (2 * W * (1 / ((M : ℝ) - 3 / 4) - 1 / ((N : ℝ) - 3 / 4)))) *
          Real.exp (2 * W * (1 / ((N : ℝ) - 3 / 4) - 1 / (((N + 1 : ℕ) : ℝ) - 3 / 4))) :=
          mul_le_mul ih hf (by positivity) (by have := pairProd_pos (ς := ς) hW M; positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem pairProd_gap {ς W : ℝ} (hς : ∀ m : ℤ, ς ≠ m) (hςb : |ς| ≤ 3 / 4) (hW : 0 ≤ W) {M : ℕ} (hM : 1 ≤ M) :
    (Real.sin (π * ς) ^ 2 + Real.sinh (π * Real.sqrt W) ^ 2) / Real.sin (π * ς) ^ 2 ≤
      pairProd ς W M * Real.exp (2 * W / ((M : ℝ) - 3 / 4)) := by
  refine le_of_tendsto (euler_shift_tendsto hς hW) (eventually_atTop.2 ⟨M, fun N hN => ?_⟩)
  refine (pairProd_step hςb hW hM hN).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pairProd_pos hW M)
  apply Real.exp_le_exp.2
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : 0 < (N : ℝ) - 3 / 4 := by
    have : (M : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have : 0 ≤ 2 * W * (1 / ((N : ℝ) - 3 / 4)) := by positivity
  have e : 2 * W / ((M : ℝ) - 3 / 4) = 2 * W * (1 / ((M : ℝ) - 3 / 4)) := by ring
  rw [e]; nlinarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler.pairProd_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairProd_gap

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Euler
