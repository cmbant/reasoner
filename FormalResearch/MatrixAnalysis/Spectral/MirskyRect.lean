module

public import FormalResearch.MatrixAnalysis.Spectral.Mirsky

/-!
# Mirsky's inequality for singular values, rectangular Frobenius form

Namespace `FormalResearch.MatrixAnalysis.Spectral`.  Claim class: **proved** (no hypothesis, no new axiom).

Paper: `rem:thb-entropy` of Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`), where the
singular-value Frobenius inequality is applied to the `2D × D` maps `Z`, `Z̃`.  Source of the square
case: `Mirsky.lean` (`mirsky_frobenius`).

Scope: for finite types `m`, `n` of arbitrary, possibly different, sizes and `A B : Matrix m n 𝕜`
(`𝕜` any `RCLike`), with singular values `σ_i = matSingularValues` (decreasing, Mathlib's
`LinearMap.singularValues` of `toEuclideanLin`),
`∑_{i < min (card m) (card n)} (σ_i A − σ_i B)² ≤ ∑_{j,k} ‖(A − B)_{jk}‖²`.
For `card m = card n` this is the square `mirsky_frobenius` verbatim, and the paper's `2D × D` case is
`card m = 2D`, `card n = D` (sum over `i < D`).

Route: zero-padding `A ↦ [[0, A], [0, 0]]` to a square matrix on `m ⊕ n` (`padM`).  The padded matrix
has the same singular values, `σ_i(padM A) = σ_i(A)` for every `i`: its Gram matrix is `0 ⊕ Aᴴ A`, so the
sorted Gram spectra are those of `Aᴴ A` followed by zeros (`gramEig_padM_list`), and both sides of the
statement are unchanged by the padding (`matSingularValues_padM`, `sum_norm_sq_padM`).  Then
`mirsky_frobenius` on `m ⊕ n` gives the sum over `i < card m + card n`, which dominates the sum over
`i < min (card m) (card n)` because its terms are nonnegative.

Not formalised here: the equality case, and Mirsky's inequality for general unitarily invariant norms.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis.Spectral

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Zero-padding of a rectangular matrix `X : Matrix m n 𝕜` to the square matrix
`[[0, X], [0, 0]] : Matrix (m ⊕ n) (m ⊕ n) 𝕜`. -/
def padM {m n : Type*} (X : Matrix m n 𝕜) : Matrix (m ⊕ n) (m ⊕ n) 𝕜 :=
  Matrix.fromBlocks 0 X 0 0

theorem padM_sub {m n : Type*} (A B : Matrix m n 𝕜) : padM (A - B) = padM A - padM B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [padM]

/-- The Frobenius sum is unchanged by zero-padding. -/
theorem sum_norm_sq_padM {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n 𝕜) :
    ∑ j : m ⊕ n, ∑ k : m ⊕ n, ‖padM X j k‖ ^ 2 = ∑ j, ∑ k, ‖X j k‖ ^ 2 := by
  simp [Fintype.sum_sum_type, padM]

theorem padM_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    (padM A)ᴴ * padM A = Matrix.fromBlocks 0 0 0 (Aᴴ * A) := by
  simp [padM, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

theorem charpoly_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜) :
    (Matrix.toEuclideanLin M).charpoly = M.charpoly := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]

theorem adjoint_comp_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
      Matrix.toEuclideanLin (Aᴴ * A) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (Matrix.toLpLin_mul 2 2 2 Aᴴ A).symm

/-- The sorted (decreasing) eigenvalues of the Gram operator `Mᴴ M`, indexed by the columns `κ`.
Their square roots are the singular values of `M`. -/
noncomputable def gramEig {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) : Fin (Fintype.card κ) → ℝ :=
  (LinearMap.isSymmetric_adjoint_comp_self (Matrix.toEuclideanLin M)).eigenvalues
    finrank_euclideanSpace

theorem gramEig_antitone {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) : Antitone (gramEig M) :=
  (LinearMap.isSymmetric_adjoint_comp_self (Matrix.toEuclideanLin M)).eigenvalues_antitone
    finrank_euclideanSpace

theorem gramEig_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) (i : Fin (Fintype.card κ)) : 0 ≤ gramEig M i :=
  (LinearMap.isPositive_adjoint_comp_self (Matrix.toEuclideanLin M)).nonneg_eigenvalues
    finrank_euclideanSpace i

theorem gramEig_roots {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) :
    (Mᴴ * M).charpoly.roots = Multiset.map (RCLike.ofReal ∘ gramEig M) Finset.univ.val := by
  have h := (LinearMap.isSymmetric_adjoint_comp_self (Matrix.toEuclideanLin M)).roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace
  have hq : (LinearMap.adjoint (Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin M).charpoly =
      (Mᴴ * M).charpoly := by
    rw [adjoint_comp_toEuclideanLin, charpoly_toEuclideanLin]
  rw [hq] at h
  exact h

/-- The Gram polynomial of the padded matrix: `X^m` times that of `Aᴴ A`. -/
theorem roots_padM {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    ((padM A)ᴴ * padM A).charpoly.roots =
      Fintype.card m • ({0} : Multiset 𝕜) + (Aᴴ * A).charpoly.roots := by
  have hne : (Polynomial.X ^ Fintype.card m * (Aᴴ * A).charpoly : Polynomial 𝕜) ≠ 0 :=
    ((Polynomial.monic_X_pow _).mul (Matrix.charpoly_monic _)).ne_zero
  rw [padM_conjTranspose_mul, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero,
    Polynomial.roots_mul hne, Polynomial.roots_X_pow]

/-- Sorted Gram eigenvalues of the padded matrix: those of `Aᴴ A`, followed by `card m` zeros. -/
theorem gramEig_padM_list {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    List.ofFn (gramEig (padM A)) = List.ofFn (gramEig A) ++ List.replicate (Fintype.card m) 0 := by
  have h1 := gramEig_roots (padM A)
  rw [roots_padM A, gramEig_roots A] at h1
  have h2 := congrArg (Multiset.map (RCLike.re : 𝕜 → ℝ)) h1
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, RCLike.zero_re,
    Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at h2
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.nsmul_singleton] at h2
  have hperm : (List.ofFn (gramEig (padM A))).Perm
      (List.ofFn (gramEig A) ++ List.replicate (Fintype.card m) 0) := by
    have hcoe : ((List.ofFn (gramEig A) ++ List.replicate (Fintype.card m) (0 : ℝ) : List ℝ) :
        Multiset ℝ) = ((List.ofFn (gramEig A) : List ℝ) : Multiset ℝ) +
          Multiset.replicate (Fintype.card m) (0 : ℝ) := by
      rw [← Multiset.coe_replicate, ← Multiset.coe_add]
    apply Multiset.coe_eq_coe.mp
    rw [hcoe, add_comm]
    exact h2.symm
  have hsorted : (List.ofFn (gramEig A) ++ List.replicate (Fintype.card m) 0).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨(gramEig_antitone A).sortedGE_ofFn.pairwise, List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun a ha b hb => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rw [List.eq_of_mem_replicate hb]
    exact gramEig_nonneg A i
  exact List.Perm.eq_of_sortedGE (gramEig_antitone (padM A)).sortedGE_ofFn hsorted hperm

/-- Pointwise form of `gramEig_padM_list`. -/
theorem gramEig_padM_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (k : ℕ) (hk : k < Fintype.card (m ⊕ n)) :
    gramEig (padM A) ⟨k, hk⟩ = if h : k < Fintype.card n then gramEig A ⟨k, h⟩ else 0 := by
  have h := congrArg (fun l : List ℝ => l[k]?) (gramEig_padM_list A)
  have hk' : k < Fintype.card m + Fintype.card n := by simpa [Fintype.card_sum] using hk
  by_cases hkn : k < Fintype.card n
  · simp [List.getElem?_append, hkn, hk'] at h
    simp [hkn, h]
  · have hlt' : k - Fintype.card n < Fintype.card m := by omega
    simp [List.getElem?_append, hkn, hk', hlt'] at h
    simp [hkn, h]

theorem sv_eq_gramEig_nat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) (i : ℕ) (hi : i < Fintype.card κ) :
    matSingularValues M i = √(gramEig M ⟨i, hi⟩) := by
  unfold matSingularValues gramEig
  exact LinearMap.singularValues_of_lt (Matrix.toEuclideanLin M)
    (finrank_euclideanSpace (𝕜 := 𝕜)) hi

theorem sv_eq_zero_nat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) (i : ℕ) (hi : Fintype.card κ ≤ i) : matSingularValues M i = 0 := by
  unfold matSingularValues
  exact LinearMap.singularValues_of_finrank_le (Matrix.toEuclideanLin M)
    (by rw [finrank_euclideanSpace]; exact hi)

/-- Zero-padding preserves the singular values: `σ_i([[0, A], [0, 0]]) = σ_i(A)` for all `i`. -/
theorem matSingularValues_padM {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (i : ℕ) :
    matSingularValues (padM A) i = matSingularValues A i := by
  by_cases hi : i < Fintype.card n
  · have hlt : i < Fintype.card (m ⊕ n) := by rw [Fintype.card_sum]; omega
    rw [sv_eq_gramEig_nat (padM A) i hlt, sv_eq_gramEig_nat A i hi, gramEig_padM_apply A i hlt]
    simp [hi]
  · rw [sv_eq_zero_nat A i (by omega)]
    by_cases hlt : i < Fintype.card (m ⊕ n)
    · rw [sv_eq_gramEig_nat (padM A) i hlt, gramEig_padM_apply A i hlt]
      simp [hi]
    · exact sv_eq_zero_nat (padM A) i (not_lt.mp hlt)

/-- **Mirsky's inequality, rectangular Frobenius form.**  For complex (or `RCLike`) matrices
`A B : Matrix m n 𝕜` with `m`, `n` finite (of arbitrary, possibly different, sizes), the singular
values satisfy `∑_{i < min (card m) (card n)} (σ_i A - σ_i B)² ≤ ‖A - B‖_F²`. -/
theorem mirsky_frobenius_rect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) :
    ∑ i ∈ Finset.range (min (Fintype.card m) (Fintype.card n)),
      (matSingularValues A i - matSingularValues B i) ^ 2 ≤ ∑ j, ∑ k, ‖(A - B) j k‖ ^ 2 := by
  classical
  have hM := mirsky_frobenius (padM A) (padM B)
  simp only [matSingularValues_padM] at hM
  rw [← padM_sub, sum_norm_sq_padM, Fintype.card_sum] at hM
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => sq_nonneg _) hM
  exact Finset.range_mono (le_trans (min_le_left _ _) (Nat.le_add_right _ _))

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.mirsky_frobenius_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.mirsky_frobenius_rect

end FormalResearch.MatrixAnalysis.Spectral
