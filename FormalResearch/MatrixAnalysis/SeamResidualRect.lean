module

public import Mathlib
public import FormalResearch.MatrixAnalysis.HilbertWeighted
public import FormalResearch.MatrixAnalysis.JacobiOpSchur
public import FormalResearch.MatrixAnalysis.MaskedFrobenius

/-!
# Rectangular residual identities for a block of columns (helpers for Paper J `lem:thb-seams`)

Generic real-matrix helpers used by `FormalResearch.JacobiEigenvectors.TheoremB.ThbSeams`; none is specific to the paper.

Setting: `U` real orthogonal (`Uᵀ U = 1`), `J U = U diag X`, a block of columns indexed by a `Finset S ⊆ Fin (N+1)`
(the subtype `↥S`), `G : Matrix (Fin (N+1)) S ℝ`, column energies `Y : S → ℝ`.

* `sylvester_rect`: `(Uᵀ (J G - G diag Y))_{jk} = (X_j - Y_k) (Uᵀ G)_{jk}` (rectangular `G`).
* `matchDiag V`: the rectangular matching diagonal of `V` (`V_{jk}` at `j = k`, zero elsewhere).
* `resKR X Y`: the multiplier `K_{jk} = (X_j - Y_k)⁻¹` (`j ≠ k`), `K_{kk} = 0`, and
  `offdiag_eq_resKR`: `Uᵀ G - matchDiag (Uᵀ G) = K ⊙ Uᵀ (J G - G diag Y)`.
* `coordEmb S`: the coordinate embedding `I_S`; `norm_diagEmb_le`: `‖diag(v) I_S‖ ≤ sup |v|`.
* `norm_rankOne_le`: Frobenius bound `‖(K_{jk} x_j y_k)‖ ≤ κ ‖x‖₂ ‖y‖₂` for `|K| ≤ κ` entrywise.
* `norm_orthogonal_eq_one`, `norm_orthogonal_transpose`: operator norm of a real orthogonal matrix.

Claim class: proved.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace FormalResearch.MatrixAnalysis

open Matrix

noncomputable section

/-! ### Orthogonal matrices -/

lemma norm_orthogonal_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {U : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ = 1 := by
  have hU' : U ∈ Matrix.unitaryGroup n ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact mul_eq_one_comm.1 hU
  exact CStarRing.norm_of_mem_unitary hU'

lemma norm_orthogonal_transpose {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {U : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) : ‖Uᵀ‖ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact norm_orthogonal_eq_one hU

/-- Row sums of squares of an orthogonal matrix: `∑_j U_{ij}² = 1`. -/
lemma sum_sq_row_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (i : n) : ∑ j, U i j ^ 2 = 1 := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have h := congrFun (congrFun hUU i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => sq (U i j)

/-- Column sums of squares of an orthogonal matrix: `∑_i U_{ik}² = 1`. -/
lemma sum_sq_col_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (k : n) : ∑ i, U i k ^ 2 = 1 := by
  have h := congrFun (congrFun hU k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => sq (U j k)

/-! ### The Sylvester identity for a block of columns -/

section Block

variable {N : ℕ}

/-- **Rectangular Sylvester identity.** For `Uᵀ U = 1`, `J U = U diag X`, any `G` with column index type `ι`
and any column energies `Y`: `(Uᵀ (J G - G diag Y))_{jk} = (X_j - Y_k) (Uᵀ G)_{jk}`. -/
lemma sylvester_rect {ι : Type*} [Fintype ι] [DecidableEq ι] {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {X : Fin (N + 1) → ℝ} (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (G : Matrix (Fin (N + 1)) ι ℝ) (Y : ι → ℝ) (j : Fin (N + 1)) (k : ι) :
    (Uᵀ * (J * G - G * diagonal Y)) j k = (X j - Y k) * (Uᵀ * G) j k := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.2 hU
  have h1 : Uᵀ * J = diagonal X * Uᵀ := by
    calc Uᵀ * J = Uᵀ * J * (U * Uᵀ) := by rw [hUU, Matrix.mul_one]
      _ = (Uᵀ * U) * diagonal X * Uᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc J U, hJ]
          simp only [Matrix.mul_assoc]
      _ = diagonal X * Uᵀ := by rw [hU, Matrix.one_mul]
  have h2 : Uᵀ * (J * G - G * diagonal Y) = diagonal X * (Uᵀ * G) - (Uᵀ * G) * diagonal Y := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h1, Matrix.mul_assoc Uᵀ G, Matrix.mul_assoc]
  rw [h2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

variable {S : Finset (Fin (N + 1))}

/-- The rectangular *matching diagonal* of `V`: `V_{jk}` at `j = k` (the column label `k ∈ S`), zero elsewhere. -/
def matchDiag (V : Matrix (Fin (N + 1)) S ℝ) : Matrix (Fin (N + 1)) S ℝ :=
  Matrix.of fun j k => if j = (k : Fin (N + 1)) then V j k else 0

/-- The multiplier `K_{jk} = (X_j - Y_k)⁻¹` for `j ≠ k`, `K_{kk} = 0` (columns labelled by `S`). -/
def resKR (X : Fin (N + 1) → ℝ) (Y : S → ℝ) : Matrix (Fin (N + 1)) S ℝ :=
  Matrix.of fun j k => if j = (k : Fin (N + 1)) then 0 else (X j - Y k)⁻¹

/-- `Uᵀ G - matchDiag (Uᵀ G) = K ⊙ Uᵀ (J G - G diag Y)`, given `X_j ≠ Y_k` for `j ≠ k`. -/
lemma offdiag_eq_resKR {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Y : S → ℝ}
    (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X) (G : Matrix (Fin (N + 1)) S ℝ)
    (hsep : ∀ (j : Fin (N + 1)) (k : S), j ≠ (k : Fin (N + 1)) → X j ≠ Y k) :
    Uᵀ * G - matchDiag (Uᵀ * G) = resKR X Y ⊙ (Uᵀ * (J * G - G * diagonal Y)) := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.hadamard, matchDiag, resKR, Matrix.of_apply,
    sylvester_rect hU hJ G Y j k]
  by_cases hjk : j = (k : Fin (N + 1))
  · simp [hjk]
  · have : X j - Y k ≠ 0 := sub_ne_zero.2 (hsep j k hjk)
    simp only [hjk, ite_false, sub_zero]
    field_simp

/-! ### Coordinate embedding and diagonal multiples -/

/-- The coordinate embedding `I_S : ℝ^S → ℝ^{N+1}`, `(I_S)_{jk} = [j = k]`. -/
def coordEmb (S : Finset (Fin (N + 1))) : Matrix (Fin (N + 1)) S ℝ :=
  Matrix.of fun j k => if j = (k : Fin (N + 1)) then 1 else 0

lemma norm_coordEmb_le (S : Finset (Fin (N + 1))) : ‖coordEmb S‖ ≤ 1 := by
  have : coordEmb S = (diagonal (fun _ : Fin (N + 1) => (1 : ℝ))).submatrix id
      (fun k : S => (k : Fin (N + 1))) := by
    ext j k; simp [coordEmb, Matrix.one_apply]
  rw [this]
  exact (norm_submatrix_le_of_injective _ _ _ Function.injective_id Subtype.val_injective).trans
    (jop_norm_diagonal_le _ zero_le_one fun _ => by simp)

/-- `diag(v) I_S`: the entries `v_j` at `j = k`, zero elsewhere. -/
def diagEmb (S : Finset (Fin (N + 1))) (v : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) S ℝ :=
  diagonal v * coordEmb S

lemma norm_diagEmb_le (S : Finset (Fin (N + 1))) {v : Fin (N + 1) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ j, |v j| ≤ C) : ‖diagEmb S v‖ ≤ C := by
  calc ‖diagEmb S v‖ ≤ ‖(diagonal v : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ * ‖coordEmb S‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ C * 1 := mul_le_mul (jop_norm_diagonal_le v hC hv) (norm_coordEmb_le S) (norm_nonneg _) hC
    _ = C := mul_one C

lemma matchDiag_eq_diagEmb (V : Matrix (Fin (N + 1)) S ℝ) :
    matchDiag V = diagEmb S (fun j => if h : j ∈ S then V j ⟨j, h⟩ else 0) := by
  ext j k
  simp only [matchDiag, diagEmb, coordEmb, Matrix.of_apply, Matrix.diagonal_mul]
  by_cases hjk : j = (k : Fin (N + 1))
  · subst hjk
    simp
  · simp [hjk]

lemma diagEmb_sub_coordEmb (v : Fin (N + 1) → ℝ) :
    diagEmb S v - coordEmb S = diagEmb S (fun j => v j - 1) := by
  ext j k
  by_cases hjk : j = (k : Fin (N + 1)) <;>
    simp [diagEmb, coordEmb, Matrix.diagonal_mul, hjk]

end Block

/-! ### A Frobenius bound for rank-one patterns -/

/-- `‖(K_{jk} x_j y_k)‖ ≤ κ ‖x‖₂ ‖y‖₂` when `|K_{jk}| ≤ κ` entrywise. -/
lemma norm_rankOne_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (K : Matrix ι κ ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hK : ∀ j k, |K j k| ≤ c) (x : ι → ℝ) (y : κ → ℝ) :
    ‖(Matrix.of fun j k => K j k * x j * y k : Matrix ι κ ℝ)‖ ≤
      c * √(∑ j, x j ^ 2) * √(∑ k, y k ^ 2) := by
  refine (l2_opNorm_le_sqrt_frobSq _).trans ?_
  have hsq : frobSq (Matrix.of fun j k => K j k * x j * y k : Matrix ι κ ℝ) ≤
      c ^ 2 * ((∑ j, x j ^ 2) * ∑ k, y k ^ 2) := by
    unfold frobSq
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Matrix.of_apply]
    have h1 : K j k ^ 2 ≤ c ^ 2 := by
      have := hK j k
      nlinarith only [this, abs_nonneg (K j k), sq_abs (K j k), hc]
    calc (K j k * x j * y k) ^ 2 = K j k ^ 2 * (x j ^ 2 * y k ^ 2) := by ring
      _ ≤ c ^ 2 * (x j ^ 2 * y k ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
  calc √(frobSq _) ≤ √(c ^ 2 * ((∑ j, x j ^ 2) * ∑ k, y k ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = c * √(∑ j, x j ^ 2) * √(∑ k, y k ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        ring

end

/-- info: 'FormalResearch.MatrixAnalysis.offdiag_eq_resKR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offdiag_eq_resKR

/-- info: 'FormalResearch.MatrixAnalysis.norm_rankOne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_rankOne_le

end FormalResearch.MatrixAnalysis
