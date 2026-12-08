module

public import Mathlib
public import FormalResearch.JB.JBGlueTwoRow
public import FormalResearch.MatrixAnalysis.SchurOneSided
public import FormalResearch.JacobiEigenvectors.Engine.Defect
public import FormalResearch.JacobiEigenvectors.Charts.LadderChain
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSeams

/-!
# Paper J, Theorem B, Track B: local residual core (`lem:thb-glue` + `lem:thb-schur1` + `thm:eng-defect`)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Section `sec:thb-proof` (*Local residual*),
using `lem:thb-glue` (`JB/JBGlueTwoRow.lean`), `lem:thb-schur1` (`MatrixAnalysis/SchurOneSided.lean`), and
`thm:eng-defect` (`Engine/Defect.lean`).

This module proves the abstract single-chart-piece local residual estimate:
for any consecutive interval of lattice rows `n_lo .. n_hi` (`n_lo < n_hi`, so `R = (n_hi - n_lo + 1) ≥ 2`)
and any finite column set `κ`, if a chart piece carries a `SymplecticLadder` on patch `p` with common lattice
bond factor `dd_fn` (independent of column `k`: `√s` for Weber, `1` for PC), `Valid`-style Casoratian lower
bound `|F_cas| ≥ c_-`, uniform row bounds and `O(h)` row-variation on `A, Π_+`, uniform bound on `B`, and
`O(h^{m+1})` defect bounds with `O(h^{m+2})` row-variation (`PieceRowReg`), then:
1. **Carrier bound** (`twoRow_carriers_bound`): the normalised carriers `(Y, Yt)` satisfy
   `‖Y‖ + ‖Yt‖ ≤ glueConst ... * ‖F‖` via `jb_glue_two_row` and `jop_schur_oneSided` (taking forward steps on
   `0 .. R - 2` and one backward step on `R - 1`).
2. **Local defect bound** (`local_defect_piece_bound`): the defect matrix
   `(R_loc)_{ik} = 𝔄^tot_{ik} Y_{ik} + 𝔅^tot_{ik} Yt_{ik}` satisfies
   `‖R_loc‖ ≤ (CD0 + L * CD1) * glueConst ... * h^{m+1} * ‖F‖`.
3. **Exact Jacobi-seam decomposition** (`jacobi_splice_decomp`): for a matrix `G` equal to `fL` on
   `0 .. r` and `fR` on `r + 1 .. N`, `J G - G diag X = R_0 + seamMat r a_r d_r d_{r+1}`, where `R_0`
   equals `Lop fL` on `0 .. r` and `Lop fR` on `r + 1 .. N`, and `d_i = fL(i) - fR(i)`.

## Named analytic input

* `PieceRowReg` (per chart piece): records the `O(h)` row-variation of `A`, `Π_+`, the `O(1)` bounds on
  `P_h`, `A`, `B`, `Π_+`, and the `O(h^{m+1})` / `O(h^{m+2})` defect bounds (`defectRow` and its one-step
  row difference).  In the paper (`thmB.tex`, *Local residual*) these follow from `lem:smo-budget` (e)
  at `M = q_m - 1`, `thm:eng-corr`, and the `O(h^{m+2})` lattice remainders (an `O(h^{m+2})` remainder
  automatically has one-step row difference `O(h^{m+2})` without differentiating it).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset Matrix FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine
  FormalResearch.JacobiEigenvectors.Charts FormalResearch.MatrixAnalysis FormalResearch.JB
open scoped Matrix.Norms.L2Operator

/-! ### Algebraic identities for `2×2` matrices and `jbTwoRowM` -/

section Alg

/-- `rowDet a (rowMul b (adjugate M)) = - rowDet b (rowMul a M)` for `2×2` real matrices.
This is the paper's `det M^+_n = - det M^-_{n+1}` (`thmB.tex`, after `lem:thb-glue`). -/
lemma rowDet_rowMul_adjugate (a b : V2) (M : M2) :
    rowDet a (rowMul b (Matrix.adjugate M)) = -rowDet b (rowMul a M) := by
  simp only [rowDet, rowMul, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- `adjugate (adjugate M) = M` for `2×2` real matrices. -/
lemma adjugate_adjugate_two (M : M2) : Matrix.adjugate (Matrix.adjugate M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Left inverse of a `2×2` matrix `M` with nonzero determinant is `(det M)⁻¹ • adjugate M`. -/
lemma inv2_mul_eq_one (M : M2) (hdet : M.det ≠ 0) :
    (M.det⁻¹ • Matrix.adjugate M) * M = 1 := by
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Explicit `2×2` inverse `(det M)⁻¹ • adjugate M`. -/
def inv2 (M : M2) : M2 := M.det⁻¹ • Matrix.adjugate M

lemma inv2_apply (M : M2) :
    inv2 M 0 0 = M 1 1 / M.det ∧ inv2 M 0 1 = -M 0 1 / M.det ∧
    inv2 M 1 0 = -M 1 0 / M.det ∧ inv2 M 1 1 = M 0 0 / M.det := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [inv2, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_inv_mul]

/-- Difference of quotients: `|a1/d1 - a0/d0| ≤ (|a1 - a0| * |d0| + |a0| * |d1 - d0|) / cD^2`. -/
lemma abs_div_sub_div_le {a0 a1 d0 d1 cD : ℝ} (hcD : 0 < cD) (hd0 : cD ≤ |d0|) (hd1 : cD ≤ |d1|) :
    |a1 / d1 - a0 / d0| ≤ (|a1 - a0| * |d0| + |a0| * |d1 - d0|) / (cD ^ 2) := by
  have hd0' : d0 ≠ 0 := abs_pos.mp (hcD.trans_le hd0)
  have hd1' : d1 ≠ 0 := abs_pos.mp (hcD.trans_le hd1)
  have h1 : a1 / d1 - a0 / d0 = ((a1 - a0) * d0 - a0 * (d1 - d0)) / (d1 * d0) := by
    field_simp; ring
  rw [h1, abs_div, abs_mul]
  have hnum : |(a1 - a0) * d0 - a0 * (d1 - d0)| ≤ |a1 - a0| * |d0| + |a0| * |d1 - d0| := by
    calc |(a1 - a0) * d0 - a0 * (d1 - d0)|
        ≤ |(a1 - a0) * d0| + |a0 * (d1 - d0)| := abs_sub _ _
      _ = |a1 - a0| * |d0| + |a0| * |d1 - d0| := by rw [abs_mul, abs_mul]
  have hden : cD ^ 2 ≤ |d1| * |d0| := by
    rw [sq]; exact mul_le_mul hd1 hd0 hcD.le (abs_nonneg _)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

/-- Difference of products: `|a1 * b1 - a0 * b0| ≤ |a1 - a0| * |b1| + |a0| * |b1 - b0|`. -/
lemma abs_mul_sub_mul_le (a0 a1 b0 b1 : ℝ) :
    |a1 * b1 - a0 * b0| ≤ |a1 - a0| * |b1| + |a0| * |b1 - b0| := by
  have e : a1 * b1 - a0 * b0 = (a1 - a0) * b1 + a0 * (b1 - b0) := by ring
  rw [e]
  calc |(a1 - a0) * b1 + a0 * (b1 - b0)|
      ≤ |(a1 - a0) * b1| + |a0 * (b1 - b0)| := abs_add_le _ _
    _ = |a1 - a0| * |b1| + |a0| * |b1 - b0| := by rw [abs_mul, abs_mul]

/-- Entrywise bound on `inv2 M` from `|M i j| ≤ CM` and `|M.det| ≥ cD > 0`. -/
lemma inv2_entry_le (M : M2) {CM cD : ℝ} (hcD : 0 < cD) (hM : ∀ i j, |M i j| ≤ CM) (hd : cD ≤ |M.det|) :
    ∀ a b : Fin 2, |inv2 M a b| ≤ CM / cD := by
  obtain ⟨e00, e01, e10, e11⟩ := inv2_apply M
  have hCM : 0 ≤ CM := (abs_nonneg _).trans (hM 0 0)
  intro a b
  fin_cases a <;> fin_cases b
  · change |inv2 M 0 0| ≤ _; rw [e00, abs_div]
    exact (div_le_div_of_nonneg_right (hM 1 1) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hCM hcD hd)
  · change |inv2 M 0 1| ≤ _; rw [e01, abs_div, abs_neg]
    exact (div_le_div_of_nonneg_right (hM 0 1) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hCM hcD hd)
  · change |inv2 M 1 0| ≤ _; rw [e10, abs_div, abs_neg]
    exact (div_le_div_of_nonneg_right (hM 1 0) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hCM hcD hd)
  · change |inv2 M 1 1| ≤ _; rw [e11, abs_div]
    exact (div_le_div_of_nonneg_right (hM 0 0) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hCM hcD hd)

/-- Entrywise difference bound on `inv2 M1 - inv2 M0`. -/
lemma inv2_entry_sub_le (M0 M1 : M2) {CM dM cD : ℝ} (hcD : 0 < cD) (hCM : 0 ≤ CM) (hdM : 0 ≤ dM)
    (hM0 : ∀ i j, |M0 i j| ≤ CM) (hM1 : ∀ i j, |M1 i j| ≤ CM)
    (hstep : ∀ i j, |M1 i j - M0 i j| ≤ dM)
    (hd0 : cD ≤ |M0.det|) (hd1 : cD ≤ |M1.det|) :
    ∀ a b : Fin 2, |inv2 M1 a b - inv2 M0 a b| ≤ (dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2) := by
  have hdet0_le : |M0.det| ≤ 2 * CM ^ 2 := by
    rw [Matrix.det_fin_two]
    calc |M0 0 0 * M0 1 1 - M0 0 1 * M0 1 0|
        ≤ |M0 0 0 * M0 1 1| + |M0 0 1 * M0 1 0| := abs_sub _ _
      _ = |M0 0 0| * |M0 1 1| + |M0 0 1| * |M0 1 0| := by rw [abs_mul, abs_mul]
      _ ≤ CM * CM + CM * CM := add_le_add
          (mul_le_mul (hM0 0 0) (hM0 1 1) (abs_nonneg _) hCM)
          (mul_le_mul (hM0 0 1) (hM0 1 0) (abs_nonneg _) hCM)
      _ = 2 * CM ^ 2 := by ring
  have hdet_step : |M1.det - M0.det| ≤ 4 * CM * dM := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    have e : (M1 0 0 * M1 1 1 - M1 0 1 * M1 1 0) - (M0 0 0 * M0 1 1 - M0 0 1 * M0 1 0) =
        (M1 0 0 * M1 1 1 - M0 0 0 * M0 1 1) - (M1 0 1 * M1 1 0 - M0 0 1 * M0 1 0) := by ring
    rw [e]
    have t1 := abs_mul_sub_mul_le (M0 0 0) (M1 0 0) (M0 1 1) (M1 1 1)
    have t2 := abs_mul_sub_mul_le (M0 0 1) (M1 0 1) (M0 1 0) (M1 1 0)
    have b1 : |M1 0 0 - M0 0 0| * |M1 1 1| + |M0 0 0| * |M1 1 1 - M0 1 1| ≤ dM * CM + CM * dM :=
      add_le_add (mul_le_mul (hstep 0 0) (hM1 1 1) (abs_nonneg _) hdM)
        (mul_le_mul (hM0 0 0) (hstep 1 1) (abs_nonneg _) hCM)
    have b2 : |M1 0 1 - M0 0 1| * |M1 1 0| + |M0 0 1| * |M1 1 0 - M0 1 0| ≤ dM * CM + CM * dM :=
      add_le_add (mul_le_mul (hstep 0 1) (hM1 1 0) (abs_nonneg _) hdM)
        (mul_le_mul (hM0 0 1) (hstep 1 0) (abs_nonneg _) hCM)
    calc |(M1 0 0 * M1 1 1 - M0 0 0 * M0 1 1) - (M1 0 1 * M1 1 0 - M0 0 1 * M0 1 0)|
        ≤ |M1 0 0 * M1 1 1 - M0 0 0 * M0 1 1| + |M1 0 1 * M1 1 0 - M0 0 1 * M0 1 0| := abs_sub _ _
      _ ≤ (dM * CM + CM * dM) + (dM * CM + CM * dM) := add_le_add (t1.trans b1) (t2.trans b2)
      _ = 4 * CM * dM := by ring
  obtain ⟨e00, e01, e10, e11⟩ := inv2_apply M0
  obtain ⟨f00, f01, f10, f11⟩ := inv2_apply M1
  have core : ∀ x0 x1 : ℝ, |x0| ≤ CM → |x1 - x0| ≤ dM →
      |x1 / M1.det - x0 / M0.det| ≤ (dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2) := by
    intro x0 x1 hx0 hdx
    calc |x1 / M1.det - x0 / M0.det|
        ≤ (|x1 - x0| * |M0.det| + |x0| * |M1.det - M0.det|) / (cD ^ 2) :=
          abs_div_sub_div_le hcD hd0 hd1
      _ ≤ (dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2) := by
          gcongr
  intro a b
  fin_cases a <;> fin_cases b
  · change |inv2 M1 0 0 - inv2 M0 0 0| ≤ _; rw [f00, e00]; exact core _ _ (hM0 1 1) (hstep 1 1)
  · change |inv2 M1 0 1 - inv2 M0 0 1| ≤ _; rw [f01, e01]; exact core _ _ (by rw [abs_neg]; exact hM0 0 1)
      (by rw [show -M1 0 1 - -M0 0 1 = -(M1 0 1 - M0 0 1) by ring, abs_neg]; exact hstep 0 1)
  · change |inv2 M1 1 0 - inv2 M0 1 0| ≤ _; rw [f10, e10]; exact core _ _ (by rw [abs_neg]; exact hM0 1 0)
      (by rw [show -M1 1 0 - -M0 1 0 = -(M1 1 0 - M0 1 0) by ring, abs_neg]; exact hstep 1 0)
  · change |inv2 M1 1 1 - inv2 M0 1 1| ≤ _; rw [f11, e11]; exact core _ _ (hM0 0 0) (hstep 0 0)

end Alg

/-! ### Schur multiplier helpers -/

section SchurHelpers

variable {R : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A matrix supported on a single row `n0` has Schur bound `A` whenever `|Φ n0 k| ≤ A` for all `k`. -/
lemma schur_single_row (n0 : Fin R) (Φ : Matrix (Fin R) κ ℝ) {A : ℝ} (hA0 : 0 ≤ A)
    (hsupp : ∀ n k, n ≠ n0 → Φ n k = 0) (hA : ∀ k, |Φ n0 k| ≤ A) :
    FormalResearch.JB.IsSchurBdd Φ A := by
  refine ⟨hA0, fun Y => ?_⟩
  set P : Matrix (Fin R) (Fin R) ℝ := Matrix.diagonal (fun n => if n = n0 then (1 : ℝ) else 0)
  set Q : Matrix κ κ ℝ := Matrix.diagonal (fun k => Φ n0 k)
  have hdecomp : Φ ⊙ Y = P * Y * Q := by
    ext n k
    simp only [hadamard_apply, P, Q, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hn : n = n0
    · subst hn; simp [mul_comm]
    · simp [hn, hsupp n k hn]
  rw [hdecomp]
  calc ‖P * Y * Q‖ ≤ ‖P‖ * ‖Y‖ * ‖Q‖ := jop_norm_mul3_le P Y Q
    _ ≤ 1 * ‖Y‖ * A := by
        have hP : ‖P‖ ≤ 1 := jop_norm_proj_le (fun n : Fin R => n = n0)
        have hQ : ‖Q‖ ≤ A := jop_norm_diagonal_le (fun k => Φ n0 k) hA0 hA
        exact mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) hQ
          (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
    _ = A * ‖Y‖ := by ring

/-- One-sided variation Schur bound on `Fin (r + 1)` without requiring `[Nonempty κ]`. -/
lemma schur_oneSided_nonneg {r : ℕ} (Φ : Matrix (Fin (r + 1)) κ ℝ) {A : ℝ} {D : Fin r → ℝ}
    (hA0 : 0 ≤ A) (hD0 : ∀ n, 0 ≤ D n)
    (hA : ∀ k, |Φ 0 k| ≤ A) (hD : ∀ (n : Fin r) k, |Φ n.succ k - Φ n.castSucc k| ≤ D n) :
    FormalResearch.JB.IsSchurBdd Φ (A + ∑ n, D n) := by
  by_cases hne : Nonempty κ
  · exact jop_schur_oneSided Φ A D hA hD
  · have hE : IsEmpty κ := not_nonempty_iff.mp hne
    refine ⟨add_nonneg hA0 (Finset.sum_nonneg fun n _ => hD0 n), fun Y => ?_⟩
    have e : Φ ⊙ Y = 0 := Subsingleton.elim _ _
    rw [e, norm_zero]
    exact mul_nonneg (add_nonneg hA0 (Finset.sum_nonneg fun n _ => hD0 n)) (norm_nonneg _)

/-- Zeroing out the last row of a matrix preserves a Schur bound `K` of its top `r + 1` rows. -/
lemma schur_mask_init {r : ℕ} (Φ : Matrix (Fin (r + 2)) κ ℝ) {K : ℝ}
    (h : FormalResearch.JB.IsSchurBdd (Matrix.of fun (n : Fin (r + 1)) k => Φ n.castSucc k) K) :
    FormalResearch.JB.IsSchurBdd (Matrix.of fun (n : Fin (r + 2)) k => if n.val < r + 1 then Φ n k else 0) K := by
  refine ⟨h.1, fun Y => ?_⟩
  set Φ' : Matrix (Fin (r + 1)) κ ℝ := Matrix.of fun n k => Φ n.castSucc k
  set Y' : Matrix (Fin (r + 1)) κ ℝ := Matrix.of fun n k => Y n.castSucc k
  set E : Matrix (Fin (r + 2)) (Fin (r + 1)) ℝ :=
    Matrix.of fun i j => if i = j.castSucc then (1 : ℝ) else 0
  have hE_norm : ‖E‖ ≤ 1 := by
    have hE_sub : E = (Matrix.diagonal (fun _ : Fin (r + 2) => (1 : ℝ))).submatrix id Fin.castSucc := by
      ext i j; simp [E, Matrix.diagonal]
    rw [hE_sub]
    exact (norm_submatrix_le_of_injective _ _ _ Function.injective_id (Fin.castSucc_injective (r + 1))).trans
      (jop_norm_diagonal_le _ zero_le_one fun _ => by simp)
  have hEt_norm : ‖Eᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hE_norm
  have hY' : Y' = Eᵀ * Y := by
    ext n k
    simp only [Y', Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, E]
    rw [Finset.sum_eq_single n.castSucc]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hM : (Matrix.of fun (n : Fin (r + 2)) k => if n.val < r + 1 then Φ n k else 0) ⊙ Y =
      E * (Φ' ⊙ Y') := by
    ext n k
    simp only [hadamard_apply, Matrix.of_apply, Matrix.mul_apply, E, Φ', Y']
    by_cases hn : n.val < r + 1
    · rw [Finset.sum_eq_single ⟨n.val, hn⟩]
      · simp [hn]
      · intro b _ hb
        have : n ≠ b.castSucc := fun e => hb (Fin.ext (by simpa using congrArg Fin.val e.symm))
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hn, ↓reduceIte, zero_mul]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have : n ≠ b.castSucc := fun e => hn (by rw [e]; exact b.isLt)
      simp [this]
  rw [hM]
  calc ‖E * (Φ' ⊙ Y')‖ ≤ ‖E‖ * ‖Φ' ⊙ Y'‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (K * ‖Y'‖) := mul_le_mul hE_norm (h.2 Y') (norm_nonneg _) zero_le_one
    _ = K * ‖Eᵀ * Y‖ := by rw [one_mul, hY']
    _ ≤ K * (‖Eᵀ‖ * ‖Y‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) h.1
    _ ≤ K * (1 * ‖Y‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEt_norm (norm_nonneg _)) h.1
    _ = K * ‖Y‖ := by ring

lemma schur_mono {Φ : Matrix (Fin R) κ ℝ} {K1 K2 : ℝ} (h : FormalResearch.JB.IsSchurBdd Φ K1) (hle : K1 ≤ K2) :
    FormalResearch.JB.IsSchurBdd Φ K2 :=
  ⟨h.1.trans hle, fun Y => (h.2 Y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

/-- Transporting `schur_mask_init` across an equality `hR : R = r + 2`. -/
lemma schur_mask_init_cast {r : ℕ} (hR : R = r + 2) (Φ : Matrix (Fin R) κ ℝ) {K : ℝ}
    (h : FormalResearch.JB.IsSchurBdd (Matrix.of fun (n : Fin (r + 1)) k => Φ (n.castSucc.cast hR.symm) k) K) :
    FormalResearch.JB.IsSchurBdd (Matrix.of fun (n : Fin R) k => if n.val < R - 1 then Φ n k else 0) K := by
  subst hR
  exact schur_mask_init Φ h

end SchurHelpers

/-! ### Named analytic input: `PieceRowReg` and the single-chart local residual theorem -/

section Piece

/-- **Minimal row-variation and defect bounds for one chart piece** (Paper J `thmB.tex`, Section `sec:thb-proof`,
*Local residual*, `lem:thb-glue` and `lem:thb-schur1`).

For a fixed step `h > 0`, order `m`, patch `p`, row window `n_lo .. n_hi` (`n_lo < n_hi`, `0 ≤ n_lo`),
a common bond factor `dd_fn` (independent of column `k`: `√s` for Weber, `1` for PC), and a family of
ladder data `D : κ → LadderData`, this records:
* `ladder`: `SymplecticLadder (1/2)` on patch `p` for every column `k`;
* `dd_eq`: `(D k).dd p = dd_fn` for all `k`;
* `cas_lb`: `|F_cas(s_n, h)| ≥ c_- > 0` for `n_lo ≤ n < n_hi`;
* `pp_bd`: `|P_h(s_n, h)| ≤ C_p` for `n_lo ≤ n < n_hi` (so `|det M^±| ≥ c_- / C_p > 0`);
* `dd_up`, `dd_dn_last`: `0 < D_+(u_n) ≤ ω_max` for `n_lo ≤ n < n_hi` and `0 < D_-(u_{n_hi}) ≤ ω_max`;
* `d2_ne`: `D_+(d2, u_n, h) ≠ 0` for `n_lo ≤ n < n_hi` (so `Π_+ = adj Π_-` on interior bonds);
* `A_bd`, `A_step`: `|A(u_n)| ≤ C_A`, `|A(u_{n+1}) - A(u_n)| ≤ C_A h`;
* `B_bd`: `|B(u_n)| ≤ C_B` (since `v_2 = h B`, its row step is automatically `≤ 2 C_B h`);
* `PiP_bd`, `PiP_step`: `|Π_+(u_n) i j| ≤ C_Pi`, `|Π_+(u_{n+1}) i j - Π_+(u_n) i j| ≤ C_Pi h`;
* `def_bd`, `def_step`: `|defectRow(u_n) α| ≤ C_D0 h^{m+1}` and `|defectRow(u_{n+1}) α - defectRow(u_n) α| ≤ C_D1 h^{m+2}`.
  Note that an `O(h^{m+2})` lattice remainder in `defectRow` satisfies `def_step` automatically without differentiating it. -/
structure PieceRowReg {κ : Type*} (D : κ → LadderData) (p : ℕ) (dd_fn : ℝ → ℝ → ℝ) (h : ℝ) (m : ℕ)
    (n_lo n_hi : ℤ) (cm Cp ωmax CA CB CPi CD0 CD1 : ℝ) : Prop where
  hh : 0 < h
  hlo_nonneg : 0 ≤ n_lo
  hspan : n_lo < n_hi
  hcm : 0 < cm
  hCp : 0 < Cp
  hω : 0 < ωmax
  hCA : 0 ≤ CA
  hCB : 0 ≤ CB
  hCPi : 0 ≤ CPi
  hCD0 : 0 ≤ CD0
  hCD1 : 0 ≤ CD1
  ladder : ∀ k, SymplecticLadder (1 / 2) ((D k).dd p) ((D k).d2 p) ((D k).pp p) ((D k).qq p)
    ((D k).PiP p) ((D k).PiM p) ((D k).wf p) ((D k).ω p)
  dd_eq : ∀ k, (D k).dd p = dd_fn
  cas_lb : ∀ k, ∀ n : ℤ, n_lo ≤ n → n < n_hi →
    cm ≤ |Fcas ((D k).pp p) ((D k).AA p) ((D k).BB p) ((D k).PiM p) (uNode h n + h / 2) h|
  pp_bd : ∀ k, ∀ n : ℤ, n_lo ≤ n → n < n_hi →
    |(D k).pp p (uNode h n + h / 2) h| ≤ Cp
  dd_up : ∀ n : ℤ, n_lo ≤ n → n < n_hi →
    0 < Dp dd_fn (uNode h n) h ∧ Dp dd_fn (uNode h n) h ≤ ωmax
  dd_dn_last :
    0 < Dm dd_fn (uNode h n_hi) h ∧ Dm dd_fn (uNode h n_hi) h ≤ ωmax
  d2_ne : ∀ k, ∀ n : ℤ, n_lo ≤ n → n < n_hi →
    Dp ((D k).d2 p) (uNode h n) h ≠ 0
  A_bd : ∀ k, ∀ n : ℤ, n_lo ≤ n → n ≤ n_hi → |(D k).AA p (uNode h n) h| ≤ CA
  A_step : ∀ k, ∀ n : ℤ, n_lo ≤ n → n < n_hi →
    |(D k).AA p (uNode h (n + 1)) h - (D k).AA p (uNode h n) h| ≤ CA * h
  B_bd : ∀ k, ∀ n : ℤ, n_lo ≤ n → n ≤ n_hi → |(D k).BB p (uNode h n) h| ≤ CB
  PiP_bd : ∀ k, ∀ n : ℤ, n_lo ≤ n → n < n_hi → ∀ i j : Fin 2,
    |(D k).PiP p (uNode h n) h i j| ≤ CPi
  PiP_step : ∀ k, ∀ n : ℤ, n_lo ≤ n → n + 1 < n_hi → ∀ i j : Fin 2,
    |(D k).PiP p (uNode h (n + 1)) h i j - (D k).PiP p (uNode h n) h i j| ≤ CPi * h
  def_bd : ∀ k, ∀ n : ℤ, n_lo ≤ n → n ≤ n_hi → ∀ α : Fin 2,
    |defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h n) h α|
      ≤ CD0 * h ^ (m + 1)
  def_step : ∀ k, ∀ n : ℤ, n_lo ≤ n → n < n_hi → ∀ α : Fin 2,
    |defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (n + 1)) h α
      - defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h n) h α|
      ≤ CD1 * h ^ (m + 2)

/-- Uniform constant for the two-row reconstruction bound `‖Y‖ + ‖Yt‖ ≤ glueConst ... * ‖F‖`. -/
def glueConst (L cm Cp ωmax CA CB CPi : ℝ) : ℝ :=
  let cD := cm / Cp
  let CM := max (CA + CB) (2 * (CA + CB) * CPi)
  let dM := max (CA + 2 * CB) (2 * ((CA + 2 * CB) * CPi + (CA + CB) * CPi))
  let KN := CM / cD + L * ((dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2))
  4 * KN * (1 + ωmax)

lemma glueConst_nonneg {L cm Cp ωmax CA CB CPi : ℝ}
    (hL : 0 ≤ L) (hcm : 0 < cm) (hCp : 0 < Cp) (hω : 0 < ωmax)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (_hCPi : 0 ≤ CPi) :
    0 ≤ glueConst L cm Cp ωmax CA CB CPi := by
  unfold glueConst
  dsimp only
  have hcD : 0 < cm / Cp := div_pos hcm hCp
  have hCM : 0 ≤ max (CA + CB) (2 * (CA + CB) * CPi) := le_max_of_le_left (by positivity)
  have hdM : 0 ≤ max (CA + 2 * CB) (2 * ((CA + 2 * CB) * CPi + (CA + CB) * CPi)) :=
    le_max_of_le_left (by positivity)
  positivity

/-- Helper: `uNode h (n + 1) = uNode h n + h`. -/
lemma uNode_add_one (h : ℝ) (n : ℤ) : uNode h (n + 1) = uNode h n + h := by
  unfold uNode; push_cast; ring

/-- Helper: `uNode h (n - 1) = uNode h n - h`. -/
lemma uNode_sub_one (h : ℝ) (n : ℤ) : uNode h (n - 1) = uNode h n - h := by
  unfold uNode; push_cast; ring

/-- Helper: `IsSite (1/2) h (uNode h n)` for `0 ≤ n`. -/
lemma isSite_uNode {h : ℝ} {n : ℤ} (hn : 0 ≤ n) : IsSite (1 / 2) h (uNode h n) :=
  ⟨n.toNat, by
    unfold uNode
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast]⟩

/-- Helper: `IsSitePos (1/2) h (uNode h n)` for `1 ≤ n`. -/
lemma isSitePos_uNode {h : ℝ} {n : ℤ} (hn : 1 ≤ n) : IsSitePos (1 / 2) h (uNode h n) :=
  ⟨n.toNat, by omega, by
    unfold uNode
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
    rw [hcast]⟩

/-- **Two-row carrier reconstruction on one chart piece** (`lem:thb-glue` + `lem:thb-schur1`, Paper J `thmB.tex`
*Local residual*).

Given `PieceRowReg` on `n_lo .. n_hi` (`R = (n_hi - n_lo).toNat + 1 ≥ 2`, `(n_hi - n_lo) * h ≤ L`, `h ≤ 1`),
and any column scalars `s : κ → ℝ`, the normalised carriers `Y_{ik} = s_k w^{(0)}_0(u_{n_lo+i})`,
`Yt_{ik} = s_k w^{(0)}_1(u_{n_lo+i})` and profile `F_{ik} = A_{ik} Y_{ik} + h B_{ik} Yt_{ik}` satisfy
`‖Y‖ + ‖Yt‖ ≤ glueConst L ... * ‖F‖`. -/
theorem twoRow_carriers_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : κ → LadderData} {p : ℕ} {dd_fn : ℝ → ℝ → ℝ} {h : ℝ} {m : ℕ} {n_lo n_hi : ℤ}
    {L cm Cp ωmax CA CB CPi CD0 CD1 : ℝ}
    (hreg : PieceRowReg D p dd_fn h m n_lo n_hi cm Cp ωmax CA CB CPi CD0 CD1)
    (hh1 : h ≤ 1) (hL : ((n_hi - n_lo : ℤ) : ℝ) * h ≤ L) (hL0 : 0 ≤ L)
    (s : κ → ℝ) :
    let R := (n_hi - n_lo).toNat + 1
    let row : Fin R → ℤ := fun i => n_lo + (i : ℤ)
    let Y : Matrix (Fin R) κ ℝ := Matrix.of fun i k => s k * (D k).wf p 0 (uNode h (row i)) h 0
    let Yt : Matrix (Fin R) κ ℝ := Matrix.of fun i k => s k * (D k).wf p 0 (uNode h (row i)) h 1
    let F : Matrix (Fin R) κ ℝ := Matrix.of fun i k =>
      (D k).AA p (uNode h (row i)) h * Y i k + (h * (D k).BB p (uNode h (row i)) h) * Yt i k
    ‖Y‖ + ‖Yt‖ ≤ glueConst L cm Cp ωmax CA CB CPi * ‖F‖ := by
  intro R row Y Yt F
  have hh := hreg.hh
  have hlo := hreg.hlo_nonneg
  have hspan := hreg.hspan
  set r : ℕ := (n_hi - n_lo).toNat - 1 with hr_def
  have hR_eq : R = r + 2 := by dsimp [R]; omega
  -- Work on `Fin (r + 2)` via `Fin.cast`? Even simpler: define everything on `Fin R` and cast only for `schur_mask_init`.
  have hrow_bounds : ∀ i : Fin R, n_lo ≤ row i ∧ row i ≤ n_hi := fun i => by
    have := i.isLt; dsimp [R, row] at *; omega
  have hrow_lt : ∀ i : Fin R, i.val < R - 1 → row i < n_hi := fun i hi => by
    dsimp [R, row] at *; omega
  have hrow_last : ∀ i : Fin R, ¬ (i.val < R - 1) → row i = n_hi := fun i hi => by
    have := i.isLt; dsimp [R, row] at *; omega
  let up : Fin R → Prop := fun i => i.val < R - 1
  let nb : Fin R → Fin R := fun i =>
    if hi : i.val < R - 1 then ⟨i.val + 1, by omega⟩ else ⟨R - 2, by omega⟩
  have hnb_up : ∀ i : Fin R, up i → (nb i).val = i.val + 1 := fun i hi => by
    dsimp [up] at hi; simp [nb, hi]
  have hnb_dn : ∀ i : Fin R, ¬ up i → (nb i).val + 1 = i.val := fun i hi => by
    have hi' : i.val = R - 1 := by have := i.isLt; dsimp [up] at hi; omega
    simp [nb, hi, hi']; omega
  have hrow_nb_up : ∀ i : Fin R, up i → row (nb i) = row i + 1 := fun i hi => by
    dsimp [row]; rw [hnb_up i hi]; push_cast; ring
  have hrow_nb_dn : ∀ i : Fin R, ¬ up i → row (nb i) = row i - 1 := fun i hi => by
    dsimp [row]; have := hnb_dn i hi; omega
  -- Lattice factor `ω` (independent of `k`)
  let ω : Fin R → ℝ := fun i =>
    if up i then Dp dd_fn (uNode h (row i)) h else Dm dd_fn (uNode h (row i)) h
  have hω : ∀ i : Fin R, 0 < ω i ∧ ω i ≤ ωmax := fun i => by
    by_cases hi : up i
    · simp only [ω, hi, ↓reduceIte]
      exact hreg.dd_up (row i) (hrow_bounds i).1 (hrow_lt i hi)
    · simp only [ω, hi, ↓reduceIte]
      rw [hrow_last i hi]
      exact hreg.dd_dn_last
  -- Matrix entries `v1, v2, π`
  let v1 : Matrix (Fin R) κ ℝ := Matrix.of fun i k => (D k).AA p (uNode h (row i)) h
  let v2 : Matrix (Fin R) κ ℝ := Matrix.of fun i k => h * (D k).BB p (uNode h (row i)) h
  let PiM2 : Fin R → κ → M2 := fun i k =>
    if up i then (D k).PiP p (uNode h (row i)) h else (D k).PiM p (uNode h (row i)) h
  let π11 : Matrix (Fin R) κ ℝ := Matrix.of fun i k => PiM2 i k 0 0
  let π12 : Matrix (Fin R) κ ℝ := Matrix.of fun i k => PiM2 i k 0 1
  let π21 : Matrix (Fin R) κ ℝ := Matrix.of fun i k => PiM2 i k 1 0
  let π22 : Matrix (Fin R) κ ℝ := Matrix.of fun i k => PiM2 i k 1 1
  have hF_eq : F = v1 ⊙ Y + v2 ⊙ Yt := by
    ext i k; simp [F, v1, v2, hadamard_apply]
  -- Transfer equations for `(Y, Yt)`
  have htr : ∀ i k,
      ω i * Y (nb i) k = π11 i k * Y i k + π12 i k * Yt i k ∧
      ω i * Yt (nb i) k = π21 i k * Y i k + π22 i k * Yt i k := by
    intro i k
    by_cases hi : up i
    · have hsite := isSite_uNode (h := h) ((hlo.trans (hrow_bounds i).1))
      obtain ⟨c0, c1⟩ := shift_up_comp (hreg.ladder k) 0 (uNode h (row i)) h hh hsite
      rw [hreg.dd_eq k] at c0 c1
      have hu : uNode h (row (nb i)) = uNode h (row i) + h := by
        rw [hrow_nb_up i hi, uNode_add_one]
      simp only [ω, PiM2, π11, π12, π21, π22, Y, Yt, hi, ↓reduceIte, Matrix.of_apply, hu]
      constructor
      · linear_combination s k * c0
      · linear_combination s k * c1
    · have hsite : IsSitePos (1 / 2) h (uNode h (row i)) := by
        apply isSitePos_uNode; have := hrow_last i hi; omega
      obtain ⟨c0, c1⟩ := shift_dn_comp (hreg.ladder k) 0 (uNode h (row i)) h hh hsite
      rw [hreg.dd_eq k] at c0 c1
      have hu : uNode h (row (nb i)) = uNode h (row i) - h := by
        rw [hrow_nb_dn i hi, uNode_sub_one]
      simp only [ω, PiM2, π11, π12, π21, π22, Y, Yt, hi, ↓reduceIte, Matrix.of_apply, hu]
      constructor
      · linear_combination s k * c0
      · linear_combination s k * c1
  -- Set up constants
  set cD : ℝ := cm / Cp
  set CM : ℝ := max (CA + CB) (2 * (CA + CB) * CPi)
  set dM : ℝ := max (CA + 2 * CB) (2 * ((CA + 2 * CB) * CPi + (CA + CB) * CPi))
  set KN : ℝ := CM / cD + L * ((dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2))
  have hcD : 0 < cD := div_pos hreg.hcm hreg.hCp
  have hCM : 0 ≤ CM := le_max_of_le_left (by linarith [hreg.hCA, hreg.hCB])
  have hdM : 0 ≤ dM := le_max_of_le_left (by linarith [hreg.hCA, hreg.hCB])
  -- Pointwise matrix `M i k` and its determinant lower bound
  let M : Fin R → κ → M2 := fun i k => jbTwoRowM v1 v2 π11 π12 π21 π22 nb i k
  have hdet_lb : ∀ i k, cD ≤ |(M i k).det| := by
    intro i k
    by_cases hi : up i
    · have hri := hrow_bounds i
      have hrlt := hrow_lt i hi
      have hcas := hreg.cas_lb k (row i) hri.1 hrlt
      have hpp := hreg.pp_bd k (row i) hri.1 hrlt
      have hadj := Pp_eq_adj_of_prod (hreg.ladder k) (uNode h (row i)) h (hreg.d2_ne k (row i) hri.1 hrlt)
      have hu : uNode h (row (nb i)) = uNode h (row i) + h := by
        rw [hrow_nb_up i hi, uNode_add_one]
      have he1 : uNode h (row i) + h / 2 + h / 2 = uNode h (row i) + h := by ring
      have he2 : uNode h (row i) + h / 2 - h / 2 = uNode h (row i) := by ring
      have hdet_eq : (M i k).det =
          -rowDet (vrow ((D k).AA p) ((D k).BB p) (uNode h (row i) + h) h)
            (rowMul (vrow ((D k).AA p) ((D k).BB p) (uNode h (row i)) h)
              ((D k).PiM p (uNode h (row i) + h) h)) := by
        rw [← rowDet_rowMul_adjugate, ← hadj]
        simp only [M, jbTwoRowM, Matrix.det_fin_two, v1, v2, π11, π12, π21, π22, PiM2, hi, ↓reduceIte,
          Matrix.of_apply, hu, rowDet, rowMul, vrow, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hFcas_eq : Fcas ((D k).pp p) ((D k).AA p) ((D k).BB p) ((D k).PiM p) (uNode h (row i) + h / 2) h =
          -((D k).pp p (uNode h (row i) + h / 2) h * (M i k).det) := by
        simp only [Fcas, he1, he2, hdet_eq]; ring
      rw [hFcas_eq, abs_neg, abs_mul] at hcas
      rw [div_le_iff₀ hreg.hCp]
      calc cm ≤ |(D k).pp p (uNode h (row i) + h / 2) h| * |(M i k).det| := hcas
        _ ≤ Cp * |(M i k).det| := mul_le_mul_of_nonneg_right hpp (abs_nonneg _)
        _ = |(M i k).det| * Cp := mul_comm _ _
    · have hrl := hrow_last i hi
      have hcas := hreg.cas_lb k (n_hi - 1) (by omega) (by omega)
      have hpp := hreg.pp_bd k (n_hi - 1) (by omega) (by omega)
      have hu1 : uNode h (row i) = uNode h (n_hi - 1) + h := by
        rw [hrl, ← uNode_add_one]; congr 1; omega
      have hu0 : uNode h (row (nb i)) = uNode h (n_hi - 1) := by
        rw [hrow_nb_dn i hi, hrl]
      have he1 : uNode h (n_hi - 1) + h / 2 + h / 2 = uNode h (n_hi - 1) + h := by ring
      have he2 : uNode h (n_hi - 1) + h / 2 - h / 2 = uNode h (n_hi - 1) := by ring
      have hdet_eq : (M i k).det =
          rowDet (vrow ((D k).AA p) ((D k).BB p) (uNode h (n_hi - 1) + h) h)
            (rowMul (vrow ((D k).AA p) ((D k).BB p) (uNode h (n_hi - 1)) h)
              ((D k).PiM p (uNode h (n_hi - 1) + h) h)) := by
        simp only [M, jbTwoRowM, Matrix.det_fin_two, v1, v2, π11, π12, π21, π22, PiM2, hi, ↓reduceIte,
          Matrix.of_apply, hu1, hu0, rowDet, rowMul, vrow, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hFcas_eq : Fcas ((D k).pp p) ((D k).AA p) ((D k).BB p) ((D k).PiM p) (uNode h (n_hi - 1) + h / 2) h =
          (D k).pp p (uNode h (n_hi - 1) + h / 2) h * (M i k).det := by
        simp only [Fcas, he1, he2, hdet_eq]
      rw [hFcas_eq, abs_mul] at hcas
      rw [div_le_iff₀ hreg.hCp]
      calc cm ≤ |(D k).pp p (uNode h (n_hi - 1) + h / 2) h| * |(M i k).det| := hcas
        _ ≤ Cp * |(M i k).det| := mul_le_mul_of_nonneg_right hpp (abs_nonneg _)
        _ = |(M i k).det| * Cp := mul_comm _ _
  -- Entry bounds on `PiM2 i k` and `M i k`
  have hPi_bd : ∀ i k (a b : Fin 2), |PiM2 i k a b| ≤ CPi := by
    intro i k a b
    by_cases hi : up i
    · simp only [PiM2, hi, ↓reduceIte]
      exact hreg.PiP_bd k (row i) (hrow_bounds i).1 (hrow_lt i hi) a b
    · simp only [PiM2, hi, ↓reduceIte]
      have hrl := hrow_last i hi
      have hu1 : uNode h (row i) = uNode h (n_hi - 1) + h := by
        rw [hrl, ← uNode_add_one]; congr 1; omega
      have hadj := Pp_eq_adj_of_prod (hreg.ladder k) (uNode h (n_hi - 1)) h (hreg.d2_ne k (n_hi - 1) (by omega) (by omega))
      have hPiM : (D k).PiM p (uNode h (n_hi - 1) + h) h = Matrix.adjugate ((D k).PiP p (uNode h (n_hi - 1)) h) := by
        rw [hadj, adjugate_adjugate_two]
      rw [hu1, hPiM]
      have hbd := hreg.PiP_bd k (n_hi - 1) (by omega) (by omega)
      fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_two, hbd]
  have hv1_bd : ∀ i k, |v1 i k| ≤ CA := fun i k =>
    hreg.A_bd k (row i) (hrow_bounds i).1 (hrow_bounds i).2
  have hv2_bd : ∀ i k, |v2 i k| ≤ CB := fun i k => by
    simp only [v2, Matrix.of_apply, abs_mul, abs_of_pos hh]
    calc h * |(D k).BB p (uNode h (row i)) h| ≤ 1 * CB :=
          mul_le_mul hh1 (hreg.B_bd k (row i) (hrow_bounds i).1 (hrow_bounds i).2) (abs_nonneg _) zero_le_one
      _ = CB := one_mul _
  have hM_bd : ∀ i k (a b : Fin 2), |M i k a b| ≤ CM := by
    intro i k a b
    have h1 : CA ≤ CM := (le_add_of_nonneg_right hreg.hCB).trans (le_max_left _ _)
    have h2 : CB ≤ CM := (le_add_of_nonneg_left hreg.hCA).trans (le_max_left _ _)
    have hrow1 : ∀ x y p1 p2 : ℝ, |x| ≤ CA → |y| ≤ CB → |p1| ≤ CPi → |p2| ≤ CPi →
        |x * p1 + y * p2| ≤ CM := fun x y p1 p2 hx hy hp1 hp2 => by
      calc |x * p1 + y * p2| ≤ |x * p1| + |y * p2| := abs_add_le _ _
        _ = |x| * |p1| + |y| * |p2| := by rw [abs_mul, abs_mul]
        _ ≤ CA * CPi + CB * CPi := add_le_add
            (mul_le_mul hx hp1 (abs_nonneg _) hreg.hCA) (mul_le_mul hy hp2 (abs_nonneg _) hreg.hCB)
        _ ≤ 2 * (CA + CB) * CPi := by nlinarith [hreg.hCA, hreg.hCB, hreg.hCPi]
        _ ≤ CM := le_max_right _ _
    fin_cases a <;> fin_cases b
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero]; exact (hv1_bd i k).trans h1
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact (hv2_bd i k).trans h2
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, π11, π21]
      exact hrow1 _ _ _ _ (hv1_bd (nb i) k) (hv2_bd (nb i) k) (hPi_bd i k 0 0) (hPi_bd i k 1 0)
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, π12, π22]
      exact hrow1 _ _ _ _ (hv1_bd (nb i) k) (hv2_bd (nb i) k) (hPi_bd i k 0 1) (hPi_bd i k 1 1)
  -- Step bounds on `M` for `i, i + 1` both `up` (`i.val + 1 < R - 1`)
  have hM_step : ∀ (i0 i1 : Fin R), up i0 → up i1 → i1.val = i0.val + 1 →
      ∀ k (a b : Fin 2), |M i1 k a b - M i0 k a b| ≤ dM * h := by
    intro i0 i1 hi0 hi1 hsucc k a b
    have hrow1_eq : row i1 = row i0 + 1 := by dsimp [row]; omega
    have hnb1_eq : row (nb i1) = row (nb i0) + 1 := by
      rw [hrow_nb_up i1 hi1, hrow_nb_up i0 hi0, hrow1_eq]
    have hv1_step : ∀ j0 j1 : Fin R, row j1 = row j0 + 1 → |v1 j1 k - v1 j0 k| ≤ CA * h := fun j0 j1 hj => by
      simp only [v1, Matrix.of_apply, hj]
      exact hreg.A_step k (row j0) (hrow_bounds j0).1 (by have := (hrow_bounds j1).2; omega)
    have hv2_step : ∀ j0 j1 : Fin R, |v2 j1 k - v2 j0 k| ≤ (2 * CB) * h := fun j0 j1 => by
      simp only [v2, Matrix.of_apply]
      rw [show h * (D k).BB p (uNode h (row j1)) h - h * (D k).BB p (uNode h (row j0)) h =
        h * ((D k).BB p (uNode h (row j1)) h - (D k).BB p (uNode h (row j0)) h) by ring, abs_mul, abs_of_pos hh]
      have hB1 := hreg.B_bd k (row j1) (hrow_bounds j1).1 (hrow_bounds j1).2
      have hB0 := hreg.B_bd k (row j0) (hrow_bounds j0).1 (hrow_bounds j0).2
      have hsub : |(D k).BB p (uNode h (row j1)) h - (D k).BB p (uNode h (row j0)) h| ≤ 2 * CB := by
        calc _ ≤ |(D k).BB p (uNode h (row j1)) h| + |(D k).BB p (uNode h (row j0)) h| := abs_sub _ _
          _ ≤ CB + CB := add_le_add hB1 hB0
          _ = 2 * CB := by ring
      nlinarith [hh]
    have hPi_step : ∀ c d : Fin 2, |PiM2 i1 k c d - PiM2 i0 k c d| ≤ CPi * h := fun c d => by
      simp only [PiM2, hi0, hi1, ↓reduceIte, hrow1_eq]
      have hrlt1 : row i0 + 1 < n_hi := by rw [← hrow1_eq]; exact hrow_lt i1 hi1
      exact hreg.PiP_step k (row i0) (hrow_bounds i0).1 hrlt1 c d
    have hrow1_step : ∀ x0 x1 y0 y1 p0 p1 q0 q1 : ℝ,
        |x0| ≤ CA → |y0| ≤ CB → |p1| ≤ CPi → |q1| ≤ CPi →
        |x1 - x0| ≤ CA * h → |y1 - y0| ≤ (2 * CB) * h → |p1 - p0| ≤ CPi * h → |q1 - q0| ≤ CPi * h →
        |(x1 * p1 + y1 * q1) - (x0 * p0 + y0 * q0)| ≤ dM * h := by
      intro x0 x1 y0 y1 p0 p1 q0 q1 hx0 hy0 hp1 hq1 hdx hdy hdp hdq
      have e : (x1 * p1 + y1 * q1) - (x0 * p0 + y0 * q0) =
          (x1 * p1 - x0 * p0) + (y1 * q1 - y0 * q0) := by ring
      rw [e]
      have t1 := abs_mul_sub_mul_le x0 x1 p0 p1
      have t2 := abs_mul_sub_mul_le y0 y1 q0 q1
      have hCA := hreg.hCA; have hCB := hreg.hCB; have hCPi := hreg.hCPi
      have b1 : |x1 - x0| * |p1| + |x0| * |p1 - p0| ≤ (CA * h) * CPi + CA * (CPi * h) :=
        add_le_add (mul_le_mul hdx hp1 (abs_nonneg _) (by positivity))
          (mul_le_mul hx0 hdp (abs_nonneg _) hCA)
      have b2 : |y1 - y0| * |q1| + |y0| * |q1 - q0| ≤ ((2 * CB) * h) * CPi + CB * (CPi * h) :=
        add_le_add (mul_le_mul hdy hq1 (abs_nonneg _) (by positivity))
          (mul_le_mul hy0 hdq (abs_nonneg _) hCB)
      have hdm_r : 2 * ((CA + 2 * CB) * CPi + (CA + CB) * CPi) ≤ dM := le_max_right _ _
      calc |(x1 * p1 - x0 * p0) + (y1 * q1 - y0 * q0)|
          ≤ |x1 * p1 - x0 * p0| + |y1 * q1 - y0 * q0| := abs_add_le _ _
        _ ≤ ((CA * h) * CPi + CA * (CPi * h)) + (((2 * CB) * h) * CPi + CB * (CPi * h)) :=
            add_le_add (t1.trans b1) (t2.trans b2)
        _ ≤ (2 * ((CA + 2 * CB) * CPi + (CA + CB) * CPi)) * h := by
            have hnn : 0 ≤ (2 * CA + 3 * CB) * CPi * h := by positivity
            linarith only [hnn]
        _ ≤ dM * h := mul_le_mul_of_nonneg_right hdm_r hh.le
    have hdm_l : CA + 2 * CB ≤ dM := le_max_left _ _
    fin_cases a <;> fin_cases b
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero]
      exact (hv1_step i0 i1 hrow1_eq).trans (mul_le_mul_of_nonneg_right (by linarith [hreg.hCB, hdm_l]) hh.le)
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact (hv2_step i0 i1).trans (mul_le_mul_of_nonneg_right (by linarith [hreg.hCA, hdm_l]) hh.le)
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, π11, π21]
      exact hrow1_step _ _ _ _ _ _ _ _ (hv1_bd (nb i0) k) (hv2_bd (nb i0) k) (hPi_bd i1 k 0 0) (hPi_bd i1 k 1 0)
        (hv1_step (nb i0) (nb i1) hnb1_eq) (hv2_step (nb i0) (nb i1)) (hPi_step 0 0) (hPi_step 1 0)
    · simp only [M, jbTwoRowM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, π12, π22]
      exact hrow1_step _ _ _ _ _ _ _ _ (hv1_bd (nb i0) k) (hv2_bd (nb i0) k) (hPi_bd i1 k 0 1) (hPi_bd i1 k 1 1)
        (hv1_step (nb i0) (nb i1) hnb1_eq) (hv2_step (nb i0) (nb i1)) (hPi_step 0 1) (hPi_step 1 1)
  -- Inverse matrix `N i k = inv2 (M i k)`
  let N : Fin R → κ → M2 := fun i k => inv2 (M i k)
  have hN_inv : ∀ i k, N i k * M i k = 1 := fun i k =>
    inv2_mul_eq_one (M i k) (abs_pos.mp (hcD.trans_le (hdet_lb i k)))
  -- Schur bounds on `N` for both masks
  have hSu : ∀ a b : Fin 2, FormalResearch.JB.IsSchurBdd
      (Matrix.of fun i k => if up i then N i k a b else 0) KN := by
    intro a b
    -- Transport via `Fin.cast hR_eq : Fin R ≃ Fin (r + 2)` (actually `R = r + 2` so `subst hR_eq`? No, `R` is a let).
    let Φ2 : Matrix (Fin (r + 2)) κ ℝ := Matrix.of fun i k => N (i.cast hR_eq.symm) k a b
    have hinit : FormalResearch.JB.IsSchurBdd (Matrix.of fun (i : Fin (r + 1)) k => Φ2 i.castSucc k) KN := by
      set stepC : ℝ := (dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2) * h
      have hstepC0 : 0 ≤ stepC := by positivity
      have h1 := schur_oneSided_nonneg (Matrix.of fun (i : Fin (r + 1)) k => Φ2 i.castSucc k)
        (A := CM / cD) (D := fun _ : Fin r => stepC) (by positivity) (fun _ => hstepC0)
        (fun k => inv2_entry_le (M _ k) hcD (hM_bd _ k) (hdet_lb _ k) a b)
        (fun j k => by
          simp only [Matrix.of_apply, Φ2]
          have hi0 : up ((j.castSucc.castSucc).cast hR_eq.symm) := by
            show (j : ℕ) < R - 1; omega
          have hi1 : up ((j.succ.castSucc).cast hR_eq.symm) := by
            show (j : ℕ) + 1 < R - 1; omega
          have hst := inv2_entry_sub_le (M _ k) (M _ k) hcD hCM (by positivity)
            (hM_bd _ k) (hM_bd _ k)
            (hM_step _ _ hi0 hi1 (by simp) k)
            (hdet_lb _ k) (hdet_lb _ k) a b
          refine hst.trans (le_of_eq ?_)
          dsimp [stepC]; ring)
      refine schur_mono h1 ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrL : (r : ℝ) * h ≤ L := by
        have hr_le : (r : ℝ) ≤ ((n_hi - n_lo : ℤ) : ℝ) := by
          have : (r : ℤ) ≤ n_hi - n_lo := by omega
          exact_mod_cast this
        exact (mul_le_mul_of_nonneg_right hr_le hh.le).trans hL
      have hcoeff : 0 ≤ (dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2) := by positivity
      dsimp [stepC, KN]
      have e : (r : ℝ) * ((dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / cD ^ 2 * h) =
          ((r : ℝ) * h) * ((dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / cD ^ 2) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hrL hcoeff]
    exact schur_mask_init_cast hR_eq (Matrix.of fun i k => N i k a b) hinit
  have hSd : ∀ a b : Fin 2, FormalResearch.JB.IsSchurBdd
      (Matrix.of fun i k => if up i then 0 else N i k a b) KN := by
    intro a b
    set n0 : Fin R := ⟨R - 1, by omega⟩
    have h1 := schur_single_row n0 (Matrix.of fun i k => if up i then 0 else N i k a b)
      (A := CM / cD) (by positivity)
      (fun i k hne => by
        have hi : up i := by
          dsimp [up]; have := i.isLt
          have : i.val ≠ R - 1 := fun e => hne (Fin.ext e)
          omega
        simp [hi])
      (fun k => by
        have hnot : ¬ up n0 := by dsimp [up, n0]; omega
        simp only [Matrix.of_apply, hnot, ↓reduceIte]
        exact inv2_entry_le (M n0 k) hcD (hM_bd n0 k) (hdet_lb n0 k) a b)
    refine schur_mono h1 ?_
    dsimp [KN]
    have : 0 ≤ L * ((dM * (2 * CM ^ 2) + CM * (4 * CM * dM)) / (cD ^ 2)) := by positivity
    linarith
  -- Apply `jb_glue_two_row`!
  have hglue := jb_glue_two_row up nb hnb_up hnb_dn ω hω v1 v2 Y Yt F π11 π12 π21 π22
    hF_eq (fun i k => (htr i k).1) (fun i k => (htr i k).2) N hN_inv hSu hSd
  simpa [glueConst, cD, CM, dM, KN] using hglue

/-- **Local defect bound on one chart piece** (`thm:eng-defect` + `lem:thb-schur1` + `lem:thb-glue`,
Paper J `thmB.tex`, *Local residual*).

For `R_loc i k = 𝔄^tot_{ik} Y_{ik} + 𝔅^tot_{ik} Yt_{ik}` on `n_lo .. n_hi`:
`‖R_loc‖ ≤ (CD0 + L * CD1) * glueConst L cm Cp ωmax CA CB CPi * h^{m+1} * ‖F‖`. -/
theorem local_defect_piece_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : κ → LadderData} {p : ℕ} {dd_fn : ℝ → ℝ → ℝ} {h : ℝ} {m : ℕ} {n_lo n_hi : ℤ}
    {L cm Cp ωmax CA CB CPi CD0 CD1 : ℝ}
    (hreg : PieceRowReg D p dd_fn h m n_lo n_hi cm Cp ωmax CA CB CPi CD0 CD1)
    (hh1 : h ≤ 1) (hL : ((n_hi - n_lo : ℤ) : ℝ) * h ≤ L) (hL0 : 0 ≤ L)
    (s : κ → ℝ) :
    let R := (n_hi - n_lo).toNat + 1
    let row : Fin R → ℤ := fun i => n_lo + (i : ℤ)
    let Y : Matrix (Fin R) κ ℝ := Matrix.of fun i k => s k * (D k).wf p 0 (uNode h (row i)) h 0
    let Yt : Matrix (Fin R) κ ℝ := Matrix.of fun i k => s k * (D k).wf p 0 (uNode h (row i)) h 1
    let F : Matrix (Fin R) κ ℝ := Matrix.of fun i k =>
      (D k).AA p (uNode h (row i)) h * Y i k + (h * (D k).BB p (uNode h (row i)) h) * Yt i k
    let Rloc : Matrix (Fin R) κ ℝ := Matrix.of fun i k =>
      defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (row i)) h 0 * Y i k
      + defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (row i)) h 1 * Yt i k
    ‖Rloc‖ ≤ (CD0 + L * CD1) * glueConst L cm Cp ωmax CA CB CPi * h ^ (m + 1) * ‖F‖ := by
  intro R row Y Yt F Rloc
  have hh := hreg.hh
  have hrow_bounds : ∀ i : Fin R, n_lo ≤ row i ∧ row i ≤ n_hi := fun i => by
    have := i.isLt; have := hreg.hspan; dsimp [R, row] at *; omega
  set d0 : Matrix (Fin R) κ ℝ := Matrix.of fun i k =>
    defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (row i)) h 0
  set d1 : Matrix (Fin R) κ ℝ := Matrix.of fun i k =>
    defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (row i)) h 1
  have hSchur : ∀ α : Fin 2, FormalResearch.JB.IsSchurBdd
      (Matrix.of fun (i : Fin R) k =>
        defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (row i)) h α)
      ((CD0 + L * CD1) * h ^ (m + 1)) := by
    intro α
    have h1 := schur_oneSided_nonneg (r := (n_hi - n_lo).toNat)
      (Matrix.of fun (i : Fin R) k =>
        defectRow ((D k).pp p) ((D k).qq p) ((D k).AA p) ((D k).BB p) ((D k).PiP p) ((D k).PiM p) (uNode h (row i)) h α)
      (A := CD0 * h ^ (m + 1)) (D := fun _ => CD1 * h ^ (m + 2))
      (mul_nonneg hreg.hCD0 (pow_nonneg hh.le _))
      (fun _ => mul_nonneg hreg.hCD1 (pow_nonneg hh.le _))
      (fun k => hreg.def_bd k (row 0) (hrow_bounds 0).1 (hrow_bounds 0).2 α)
      (fun j k => by
        simp only [Matrix.of_apply]
        have hr_succ : row j.succ = row j.castSucc + 1 := by dsimp [row]; omega
        have hr_lt : row j.castSucc < n_hi := by
          have := (hrow_bounds j.succ).2; omega
        rw [hr_succ]
        exact hreg.def_step k (row j.castSucc) (hrow_bounds j.castSucc).1 hr_lt α)
    refine schur_mono h1 ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hspan_cast : (((n_hi - n_lo).toNat : ℕ) : ℝ) = ((n_hi - n_lo : ℤ) : ℝ) := by
      have : 0 ≤ n_hi - n_lo := by linarith [hreg.hspan]
      exact_mod_cast Int.toNat_of_nonneg this
    rw [hspan_cast]
    have hpow : h ^ (m + 2) = h ^ (m + 1) * h := pow_succ h (m + 1)
    rw [hpow]
    have hmul : ((n_hi - n_lo : ℤ) : ℝ) * (CD1 * (h ^ (m + 1) * h)) =
        (((n_hi - n_lo : ℤ) : ℝ) * h) * (CD1 * h ^ (m + 1)) := by ring
    rw [hmul]
    have hc : 0 ≤ CD1 * h ^ (m + 1) := mul_nonneg hreg.hCD1 (pow_nonneg hh.le _)
    have hle := mul_le_mul_of_nonneg_right hL hc
    nlinarith [hle]
  have hRloc_eq : Rloc = d0 ⊙ Y + d1 ⊙ Yt := by
    ext i k; simp [Rloc, d0, d1, hadamard_apply]
  have hcar := twoRow_carriers_bound hreg hh1 hL hL0 s
  have hc0 : 0 ≤ (CD0 + L * CD1) * h ^ (m + 1) :=
    mul_nonneg (add_nonneg hreg.hCD0 (mul_nonneg hL0 hreg.hCD1)) (pow_nonneg hh.le _)
  calc ‖Rloc‖ = ‖d0 ⊙ Y + d1 ⊙ Yt‖ := by rw [hRloc_eq]
    _ ≤ ‖d0 ⊙ Y‖ + ‖d1 ⊙ Yt‖ := norm_add_le _ _
    _ ≤ (CD0 + L * CD1) * h ^ (m + 1) * ‖Y‖ + (CD0 + L * CD1) * h ^ (m + 1) * ‖Yt‖ :=
        add_le_add ((hSchur 0).2 Y) ((hSchur 1).2 Yt)
    _ = (CD0 + L * CD1) * h ^ (m + 1) * (‖Y‖ + ‖Yt‖) := by ring
    _ ≤ (CD0 + L * CD1) * h ^ (m + 1) * (glueConst L cm Cp ωmax CA CB CPi * ‖F‖) :=
        mul_le_mul_of_nonneg_left hcar hc0
    _ = (CD0 + L * CD1) * glueConst L cm Cp ωmax CA CB CPi * h ^ (m + 1) * ‖F‖ := by ring

end Piece

/-! ### Exact Jacobi–seam decomposition -/

section SeamDecomp

/-- Entrywise formula for `(J * G - G * diagonal X) i k` for a `SymbolFamily` Jacobi matrix:
it equals `Lop (F.bondA μ N) (F.diagQ μ N (X k)) (fun n => G_ext n k) i`. -/
lemma jacobiMat_mul_sub_diag_apply {Par : Type*} {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : SymbolFamily Par) (μ : Par) (G : Matrix (Fin (N + 1)) κ ℝ) (X : κ → ℝ)
    (i : Fin (N + 1)) (k : κ) :
    (F.jacobiMat μ N * G - G * Matrix.diagonal X) i k =
      Lop (F.bondA μ N) (F.diagQ μ N (X k))
        (fun n => if hn : 0 ≤ n ∧ n ≤ (N : ℤ) then G ⟨n.toNat, by omega⟩ k else 0) (i : ℤ) := by
  rw [Matrix.sub_apply, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, SymbolFamily.jacobiMat, Matrix.of_apply, Lop, SymbolFamily.diagQ]
  -- Split the sum over `j : Fin (N + 1)` into `j = i`, `j = i + 1` (if `i < N`), `j = i - 1` (if `0 < i`).
  have hsum : ∑ j : Fin (N + 1),
      (if i = j then F.entryB μ N (i : ℤ)
       else if j.val = i.val + 1 then F.bondA μ N (i : ℤ)
       else if i.val = j.val + 1 then F.bondA μ N (j : ℤ)
       else 0) * G j k =
      F.entryB μ N (i : ℤ) * G i k
      + (if hi : i.val + 1 < N + 1 then F.bondA μ N (i : ℤ) * G ⟨i.val + 1, hi⟩ k else 0)
      + (if hi : 0 < i.val then F.bondA μ N ((i.val - 1 : ℕ) : ℤ) * G ⟨i.val - 1, by omega⟩ k else 0) := by
    have hsplit : ∀ j : Fin (N + 1),
        (if i = j then F.entryB μ N (i : ℤ)
         else if j.val = i.val + 1 then F.bondA μ N (i : ℤ)
         else if i.val = j.val + 1 then F.bondA μ N (j : ℤ)
         else 0) * G j k =
        (if j = i then F.entryB μ N (i : ℤ) * G j k else 0)
        + (if j.val = i.val + 1 then F.bondA μ N (i : ℤ) * G j k else 0)
        + (if i.val = j.val + 1 then F.bondA μ N (j : ℤ) * G j k else 0) := by
      intro j
      by_cases h1 : i = j
      · subst h1
        have h2 : ¬ (i.val = i.val + 1) := by omega
        rw [if_pos rfl, if_pos rfl, if_neg h2]; ring
      · have h1' : j ≠ i := Ne.symm h1
        by_cases h2 : j.val = i.val + 1
        · have h3 : ¬ (i.val = j.val + 1) := by omega
          rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2, if_neg h3]; ring
        · by_cases h3 : i.val = j.val + 1
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1', if_neg h2, if_pos h3]; ring
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1', if_neg h2, if_neg h3]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases hi : i.val + 1 < N + 1
        · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
          · rw [if_pos rfl]
          · intro b _ hb
            have hne : b.val ≠ i.val + 1 := fun e => hb (Fin.ext e)
            rw [if_neg hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [dif_neg hi]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : b.val ≠ i.val + 1 := by omega
          rw [if_neg hne]
    · by_cases hi : 0 < i.val
      · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have hstep : i.val = (⟨i.val - 1, by omega⟩ : Fin (N + 1)).val + 1 := by dsimp; omega
          rw [if_pos hstep]
        · intro b _ hb
          have hne : i.val ≠ b.val + 1 := fun e => hb (Fin.ext (by dsimp; omega))
          rw [if_neg hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dif_neg hi]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : i.val ≠ b.val + 1 := by omega
        rw [if_neg hne]
  rw [hsum]
  -- Match the three terms with `Lop`
  have hcur : (if hn : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) then G ⟨(i : ℤ).toNat, by omega⟩ k else 0) = G i k := by
    have : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) := ⟨by positivity, by omega⟩
    simp [this]
  have hup : (if hi : i.val + 1 < N + 1 then F.bondA μ N (i : ℤ) * G ⟨i.val + 1, hi⟩ k else 0) =
      F.bondA μ N (i : ℤ) *
        (if hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then G ⟨((i : ℤ) + 1).toNat, by omega⟩ k else 0) := by
    by_cases hi : i.val + 1 < N + 1
    · have hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
      have heq : (⟨((i : ℤ) + 1).toNat, by omega⟩ : Fin (N + 1)) = ⟨i.val + 1, hi⟩ :=
        Fin.ext (by dsimp)
      simp only [hi, hn, and_self, ↓reduceDIte, heq]
    · have hbond : F.bondA μ N (i : ℤ) = 0 := by
        unfold SymbolFamily.bondA
        have hlt : ¬ ((i : ℤ) < (N : ℤ)) := by omega
        simp only [hlt, and_false, ↓reduceIte]
      simp only [hi, ↓reduceDIte, hbond, zero_mul]
  have hdn : (if hi : 0 < i.val then F.bondA μ N ((i.val - 1 : ℕ) : ℤ) * G ⟨i.val - 1, by omega⟩ k else 0) =
      F.bondA μ N ((i : ℤ) - 1) *
        (if hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then G ⟨((i : ℤ) - 1).toNat, by omega⟩ k else 0) := by
    by_cases hi : 0 < i.val
    · have hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
      have heq : (⟨((i : ℤ) - 1).toNat, by omega⟩ : Fin (N + 1)) = ⟨i.val - 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hidx : ((i.val - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      simp only [hi, hn, and_self, ↓reduceDIte, heq, hidx]
    · have hbond : F.bondA μ N ((i : ℤ) - 1) = 0 := by
        unfold SymbolFamily.bondA
        have hge : ¬ (0 ≤ (i : ℤ) - 1) := by omega
        simp only [hge, false_and, ↓reduceIte]
      simp only [hi, ↓reduceDIte, hbond, zero_mul]
  rw [hcur, hup, hdn]
  ring

/-- **Exact Jacobi–seam decomposition for a single splice** (Paper J `thmB.tex`, *Local residual*):
if `G` equals `fL k i` for `i ≤ r` and `fR k i` for `i > r`, then
`J G - G diag X = R0 + seamMat r (a_r) (fL r - fR r) (fL (r+1) - fR (r+1))`,
where `R0 i k = Lop fL i` for `i ≤ r` and `Lop fR i` for `i > r`. -/
theorem jacobi_splice_decomp {Par : Type*} {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : SymbolFamily Par) (μ : Par) (X : κ → ℝ) (r : Fin N)
    (fL fR : κ → ℤ → ℝ) :
    let G : Matrix (Fin (N + 1)) κ ℝ :=
      Matrix.of fun i k => if (i : ℕ) ≤ (r : ℕ) then fL k (i : ℤ) else fR k (i : ℤ)
    let R0 : Matrix (Fin (N + 1)) κ ℝ :=
      Matrix.of fun i k =>
        if (i : ℕ) ≤ (r : ℕ) then Lop (F.bondA μ N) (F.diagQ μ N (X k)) (fL k) (i : ℤ)
        else Lop (F.bondA μ N) (F.diagQ μ N (X k)) (fR k) (i : ℤ)
    F.jacobiMat μ N * G - G * Matrix.diagonal X =
      R0 + seamMat r (F.bondA μ N (r : ℤ))
        (fun k => fL k (r : ℤ) - fR k (r : ℤ))
        (fun k => fL k ((r : ℤ) + 1) - fR k ((r : ℤ) + 1)) := by
  intro G R0
  ext i k
  rw [jacobiMat_mul_sub_diag_apply, Matrix.add_apply]
  simp only [Lop, R0, seamMat, Matrix.of_apply]
  -- Evaluate the extended `G` at `i`, `i + 1`, `i - 1`
  have hcur : (if hn : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) then G ⟨(i : ℤ).toNat, by omega⟩ k else 0) =
      if (i : ℕ) ≤ (r : ℕ) then fL k (i : ℤ) else fR k (i : ℤ) := by
    have hn : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (N : ℤ) := ⟨by positivity, by omega⟩
    simp [hn, G]
  have hup_term : F.bondA μ N (i : ℤ) *
      (if hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then G ⟨((i : ℤ) + 1).toNat, by omega⟩ k else 0) =
      F.bondA μ N (i : ℤ) * (if (i : ℕ) + 1 ≤ (r : ℕ) then fL k ((i : ℤ) + 1) else fR k ((i : ℤ) + 1)) := by
    by_cases hi : (i : ℤ) + 1 ≤ (N : ℤ)
    · have hn : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) := ⟨by omega, hi⟩
      have hto : ((i : ℤ) + 1).toNat = (i : ℕ) + 1 := by omega
      simp [hn, G, hto]
    · have hbond : F.bondA μ N (i : ℤ) = 0 := by
        unfold SymbolFamily.bondA; simp [show ¬ ((i : ℤ) < (N : ℤ)) by omega]
      simp [hbond]
  have hdn_term : F.bondA μ N ((i : ℤ) - 1) *
      (if hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then G ⟨((i : ℤ) - 1).toNat, by omega⟩ k else 0) =
      F.bondA μ N ((i : ℤ) - 1) * (if (i : ℕ) - 1 ≤ (r : ℕ) then fL k ((i : ℤ) - 1) else fR k ((i : ℤ) - 1)) := by
    by_cases hi : 0 < (i : ℕ)
    · have hn : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
      have hto : ((i : ℤ) - 1).toNat = (i : ℕ) - 1 := by omega
      have hcast : (((i : ℕ) - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      simp only [hn, and_self, ↓reduceDIte, G, Matrix.of_apply, hto, hcast]
    · have hbond : F.bondA μ N ((i : ℤ) - 1) = 0 := by
        unfold SymbolFamily.bondA
        have hge : ¬ (0 ≤ (i : ℤ) - 1) := by omega
        simp only [hge, false_and, ↓reduceIte]
      simp only [hbond, zero_mul]
  rw [hcur, hup_term, hdn_term]
  -- Case split on `i` vs `r`
  by_cases hle : (i : ℕ) ≤ (r : ℕ)
  · by_cases heq : i = r.castSucc
    · subst heq
      have h1 : ¬ ((r : ℕ) + 1 ≤ (r : ℕ)) := by omega
      have h2 : (r : ℕ) - 1 ≤ (r : ℕ) := by omega
      have h3 : r.castSucc ≠ r.succ := by
        intro e; have := congrArg Fin.val e; simp at this
      simp only [Fin.val_castSucc, le_refl, ↓reduceIte, h1, h2, h3, add_zero]
      ring
    · have hlt : (i : ℕ) < (r : ℕ) := lt_of_le_of_ne hle (fun e => heq (Fin.ext e))
      have h1 : (i : ℕ) + 1 ≤ (r : ℕ) := by omega
      have h2 : (i : ℕ) - 1 ≤ (r : ℕ) := by omega
      have h3 : i ≠ r.succ := fun e => by have := congrArg Fin.val e; simp at this; omega
      simp [hle, h1, h2, heq, h3]
  · by_cases heq : i = r.succ
    · subst heq
      have h1 : ¬ ((r : ℕ) + 1 ≤ (r : ℕ)) := by omega
      have h2 : ¬ ((r : ℕ) + 1 + 1 ≤ (r : ℕ)) := by omega
      have h3 : (r : ℕ) + 1 - 1 ≤ (r : ℕ) := by omega
      have h4 : r.succ ≠ r.castSucc := fun e => by have := congrArg Fin.val e; simp at this
      have h5 : (((r : ℕ) + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
      simp only [Fin.val_succ, h1, h2, h3, h4, ↓reduceIte, zero_add, h5]
      ring
    · have hgt : (r : ℕ) + 1 < (i : ℕ) := by
        have : (i : ℕ) ≠ (r : ℕ) + 1 := fun e => heq (Fin.ext e)
        omega
      have h1 : ¬ ((i : ℕ) + 1 ≤ (r : ℕ)) := by omega
      have h2 : ¬ ((i : ℕ) - 1 ≤ (r : ℕ)) := by omega
      have h3 : i ≠ r.castSucc := fun e => by have := congrArg Fin.val e; simp at this; omega
      simp [hle, h1, h2, h3, heq]

end SeamDecomp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.twoRow_carriers_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.twoRow_carriers_bound

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.local_defect_piece_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.local_defect_piece_bound

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.jacobi_splice_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.jacobi_splice_decomp

end FormalResearch.JacobiEigenvectors.TheoremB

end
