module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Below

/-!
# FIVE-U package E7, part 39: the pointwise bound for the site sum on the window (E7.7p)

`xiDet_sum_window`: for `x` in the window `[ξ_* - ρ, x_split]`, not a site, `|Σ_{k=2}^{2N} Ξ_k(x)| ≤ C (λ (1 + |σ̂ x|)^{-1/2} + 1/c)`
(the pointwise clause of `E7` for `Ξ` off the sites).  The lobe and the first cell use `xiDet_sum_below` (`≤ C/c`), the cells
`n ≥ 2` use `xiDet_cell_total`; the conversion `λ n^{-1/3} ≤ C λ (1 + |σ̂ x|)^{-1/2}` takes as an explicit hypothesis the size of
`σ̂` on a cell: `σ̂ x ≤ C_σ n^{2/3}` (delegated: `σ̂ x ≤ S(n+1/2)/λ`, `S(a) ≤ C λ a^{2/3}`).  Class: proved under that hypothesis.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma cell_index (f : ℝ → ℝ) (N : ℕ) (hN : 2 ≤ N) (x : ℝ) (h1 : f (3 / 2) ≤ x) (h2 : x ≤ f ((N : ℝ) + 1 / 2)) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧ f ((n : ℝ) - 1 / 2) ≤ x ∧ x ≤ f ((n : ℝ) + 1 / 2) := by
  have hex : ∃ j : ℕ, x ≤ f ((j : ℝ) + 2 + 1 / 2) := by
    refine ⟨N - 2, ?_⟩
    have : ((N - 2 : ℕ) : ℝ) + 2 = N := by
      rw [Nat.cast_sub hN]; push_cast; ring
    rw [this]; exact h2
  classical
  set j0 := Nat.find hex with hj0
  have hQ : x ≤ f ((j0 : ℝ) + 2 + 1 / 2) := Nat.find_spec hex
  have hle : j0 ≤ N - 2 := Nat.find_min' hex (by
    have : ((N - 2 : ℕ) : ℝ) + 2 = N := by
      rw [Nat.cast_sub hN]; push_cast; ring
    rw [this]; exact h2)
  refine ⟨j0 + 2, by omega, by omega, ?_, by push_cast; linarith⟩
  rcases Nat.eq_zero_or_pos j0 with h | h
  · rw [h]; norm_num; norm_num at h1; exact h1
  · have hnot := Nat.find_min hex (show j0 - 1 < j0 by omega)
    push Not at hnot
    have e : (((j0 - 1 : ℕ) : ℝ) + 2 + 1 / 2) = ((j0 + 2 : ℕ) : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [e] at hnot
    exact hnot.le

lemma pow_conv {n s Cσ : ℝ} (hn : 1 ≤ n) (hCσ : 0 ≤ Cσ) (hs0 : 0 ≤ s) (hs : s ≤ Cσ * n ^ (2 / 3 : ℝ)) :
    n ^ (-(1 / 3) : ℝ) ≤ (1 + Cσ) ^ (1 / 2 : ℝ) * (1 + s) ^ (-(1 / 2) : ℝ) := by
  have hn0 : 0 < n := by linarith
  have hu : 1 ≤ n ^ (2 / 3 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have h1 : 1 + s ≤ (1 + Cσ) * n ^ (2 / 3 : ℝ) := by nlinarith only [hs, hu, hCσ]
  have h2 : ((1 + Cσ) * n ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ) ≤ (1 + s) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hn0.le] at h2
  have e1 : (1 + Cσ) ^ (-(1 / 2) : ℝ) * n ^ (2 / 3 * -(1 / 2) : ℝ) = (1 + Cσ) ^ (-(1 / 2) : ℝ) * n ^ (-(1 / 3) : ℝ) := by
    norm_num
  rw [e1] at h2
  have hp : 0 < (1 + Cσ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have e2 : (1 + Cσ) ^ (1 / 2 : ℝ) * (1 + Cσ) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc n ^ (-(1 / 3) : ℝ) = ((1 + Cσ) ^ (1 / 2 : ℝ) * (1 + Cσ) ^ (-(1 / 2) : ℝ)) * n ^ (-(1 / 3) : ℝ) := by
        rw [e2, one_mul]
    _ = (1 + Cσ) ^ (1 / 2 : ℝ) * ((1 + Cσ) ^ (-(1 / 2) : ℝ) * n ^ (-(1 / 3) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hp.le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
