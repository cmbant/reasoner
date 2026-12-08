module

public import FormalResearch.MatrixAnalysis.JacobiOpSchur

/-!
# One-sided variation bound for Schur multipliers

Paper J, `lem:thb-schur1` (`thmB.tex`; proof in `app_thmB.tex`, section `app:thb-lemmas`): for a real
matrix `Φ` whose rows are indexed `0, …, r`,
`‖Φ‖_S ≤ sup_k |Φ_{0k}| + ∑_{n=1}^r sup_k |Φ_{nk} - Φ_{n-1,k}|`.

* `jop_schur_oneSided`: the Schur multiplier norm predicate `jop_IsSchurBdd` with bound `A + ∑ D n`,
  where `|Φ 0 k| ≤ A` and `|Φ (n+1) k - Φ n k| ≤ D n` for all columns `k` (the paper's suprema are
  the uniform bounds `A`, `D n`).
* `jop_sum_telescope_fin`: the row telescoping identity used in the proof.

Scope. Rows are `Fin (r+1)`, columns form an arbitrary finite type, entries are real; no ordering or
regularity of the columns is used, as in the paper. More general than the paper only in that the
column index is an arbitrary finite type. The extra hypothesis `[Nonempty κ]` is the paper's implicit
assumption that the supremum over `k` is taken over a nonempty set: `jop_IsSchurBdd` requires
`0 ≤ K`, and for empty `κ` the claim fails (`r = 0`, `A = -1`). The continuous (absolutely
continuous rows) corollary in the paper's `lem:thb-schur1` is not formalised.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Row telescoping: `g m = g 0 + ∑_{n<r} [n+1 ≤ m] (g (n+1) - g n)` for `g : Fin (r+1) → ℝ`. -/
lemma jop_sum_telescope_fin {r : ℕ} (g : Fin (r + 1) → ℝ) (m : Fin (r + 1)) :
    g m = g 0 + ∑ n : Fin r, (if n.succ ≤ m then g n.succ - g n.castSucc else 0) := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ j : Fin (r + 1), h j = g j :=
    ⟨fun j => if hj : j < r + 1 then g ⟨j, hj⟩ else 0, fun j => by simp [j.isLt]⟩
  have hm : (m : ℕ) < r + 1 := m.isLt
  have hsum : ∑ n : Fin r, (if n.succ ≤ m then g n.succ - g n.castSucc else 0)
      = ∑ j ∈ Finset.range r, (if j + 1 ≤ (m : ℕ) then h (j + 1) - h j else 0) := by
    refine (Finset.sum_congr rfl fun n _ => ?_).trans
      (Fin.sum_univ_eq_sum_range (fun j => if j + 1 ≤ (m : ℕ) then h (j + 1) - h j else 0) r)
    have h1 : h ((n : ℕ) + 1) = g n.succ := by
      have := hh n.succ
      rwa [Fin.val_succ] at this
    have h2 : h (n : ℕ) = g n.castSucc := by
      have := hh n.castSucc
      rwa [Fin.val_castSucc] at this
    have hc : n.succ ≤ m ↔ (n : ℕ) + 1 ≤ (m : ℕ) := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ]
    simp only [hc, h1, h2]
  have hfilt : (Finset.range r).filter (fun j => j + 1 ≤ (m : ℕ)) = Finset.range (m : ℕ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hR : ∑ j ∈ Finset.range r, (if j + 1 ≤ (m : ℕ) then h (j + 1) - h j else 0)
      = ∑ j ∈ Finset.range (m : ℕ), (h (j + 1) - h j) := by
    rw [← hfilt, Finset.sum_filter]
  have h0 : h 0 = g 0 := by simpa using hh 0
  rw [hsum, hR, Finset.sum_range_sub h (m : ℕ), hh m, h0]
  ring

/-- **One-sided variation of Schur multipliers** (Paper J `lem:thb-schur1`).
If `|Φ_{0k}| ≤ A` and `|Φ_{n+1,k} - Φ_{nk}| ≤ D n` for all columns `k` and all `n < r`, then the
Schur multiplier norm of `Φ` is at most `A + ∑_n D n`. Proved from the telescoping decomposition
`Φ ⊙ Y = Y diag(Φ_{0·}) + ∑_n P_{≥n+1} Y diag(Φ_{n+1,·} - Φ_{n,·})`, with `P_{≥n+1}` the coordinate
projection onto the rows `≥ n+1`. Columns are an arbitrary finite type; `[Nonempty κ]` is needed only
to make the bound nonnegative, as `jop_IsSchurBdd` requires. -/
theorem jop_schur_oneSided {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (Φ : Matrix (Fin (r + 1)) κ ℝ) (A : ℝ) (D : Fin r → ℝ)
    (hA : ∀ k, |Φ 0 k| ≤ A) (hD : ∀ (n : Fin r) k, |Φ n.succ k - Φ n.castSucc k| ≤ D n) :
    jop_IsSchurBdd Φ (A + ∑ n, D n) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA k₀)
  have hD0 : ∀ n, 0 ≤ D n := fun n => (abs_nonneg _).trans (hD n k₀)
  refine ⟨add_nonneg hA0 (Finset.sum_nonneg fun n _ => hD0 n), fun Y => ?_⟩
  have hdecomp : Φ ⊙ Y = Y * diagonal (fun k => Φ 0 k) +
      ∑ n : Fin r, diagonal (fun m : Fin (r + 1) => if n.succ ≤ m then (1 : ℝ) else 0) * Y *
        diagonal (fun k => Φ n.succ k - Φ n.castSucc k) := by
    ext m k
    have htel : Φ m k = Φ 0 k +
        ∑ n : Fin r, (if n.succ ≤ m then Φ n.succ k - Φ n.castSucc k else 0) :=
      jop_sum_telescope_fin (fun j => Φ j k) m
    simp only [hadamard_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rw [htel, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
  have hP1 : ∀ n : Fin r, ‖(diagonal (fun m : Fin (r + 1) => if n.succ ≤ m then (1 : ℝ) else 0)
      : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)‖ ≤ 1 :=
    fun n => jop_norm_proj_le (fun m : Fin (r + 1) => n.succ ≤ m)
  have hQ1 : ∀ n : Fin r, ‖(diagonal (fun k => Φ n.succ k - Φ n.castSucc k)
      : Matrix κ κ ℝ)‖ ≤ D n :=
    fun n => jop_norm_diagonal_le _ (hD0 n) fun k => hD n k
  have h1 : ‖Y * (diagonal (fun k => Φ 0 k) : Matrix κ κ ℝ)‖ ≤ ‖Y‖ * A :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (jop_norm_diagonal_le _ hA0 hA)
      (norm_nonneg _))
  have h2 : ‖∑ n : Fin r, diagonal (fun m : Fin (r + 1) => if n.succ ≤ m then (1 : ℝ) else 0) * Y *
        diagonal (fun k => Φ n.succ k - Φ n.castSucc k)‖ ≤ (∑ n, D n) * ‖Y‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    refine (jop_norm_mul3_le _ _ _).trans ?_
    calc _ ≤ 1 * ‖Y‖ * D n :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hP1 n) (norm_nonneg _)) (hQ1 n)
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = D n * ‖Y‖ := by ring
  rw [hdecomp]
  calc _ ≤ ‖Y * (diagonal (fun k => Φ 0 k) : Matrix κ κ ℝ)‖ + _ := norm_add_le _ _
    _ ≤ ‖Y‖ * A + (∑ n, D n) * ‖Y‖ := add_le_add h1 h2
    _ = (A + ∑ n, D n) * ‖Y‖ := by ring

/-- info: 'FormalResearch.MatrixAnalysis.jop_schur_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.jop_schur_oneSided

end FormalResearch.MatrixAnalysis
