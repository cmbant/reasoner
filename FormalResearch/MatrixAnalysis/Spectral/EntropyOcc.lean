module

public import FormalResearch.MatrixAnalysis.Spectral.EntropyLip

/-!
# Occupation isometries and the entropy bound for the occupation block

Namespace `FormalResearch.MatrixAnalysis.Spectral`.  Claim class: **proved** (no hypothesis beyond those
stated, no new axiom).

Paper: `rem:thb-entropy` of Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`), the matrix part.
The remark takes `Z = (U F^{1/2}; (I - F)^{1/2})` and `P' = P ⊕ 0`, and bounds the entropy of the
compressed correlation `C_P = P U F Uᵀ P` by the Frobenius distance of the isometries.

Here the square roots are replaced by real symmetric matrices `Fh`, `Gh` with `Fh² + Gh² = 1`
(`Fh = F^{1/2}`, `Gh = (I - F)^{1/2}`); no matrix square root is needed.  `U, Ũ` are real `d × d`
matrices with `Uᵀ U = 1`, `Ũᵀ Ũ = 1`.

* `zocc_transpose_mul_self` (remark step 1): `Zᵀ Z = 1` for `Z = Zocc U Fh Gh`.
* `sum_sq_mul_le` (the trace step): `‖A Fh‖_F ≤ ‖A‖_F`, via `tr (Fh Aᵀ A Fh) + tr (Gh Aᵀ A Gh) = tr (Aᵀ A)`.
* `zocc_sub_frob_le` (remark step 2): `‖Z - Z̃‖_F² ≤ ‖U - Ũ‖_F²` for `Z = Zocc U Fh Gh`, `Z̃ = Zocc Ũ Fh Gh`.
* `entropy_occ_bound` (remark step 3, the corollary): for an orthogonal projection `P` with `rank P ≤ p`,
  `P' = blockProj P = fromBlocks P 0 0 0` (a projection of rank `≤ p`, `blockProj_proj`, `rank_blockProj_le`),
  the angle-entropy sums of `P' Z` and `P' Z̃`
  (as in `entropy_angle_bound`) differ by at most `4 (π/2) √p √(∑ (U - Ũ)²)`.
* `entropy_occ_eq_charpoly` (remark step 4, identification): the angle-entropy sum of `P' Z` equals
  `∑_j h_b(λ_j(C_P))`, the sum over the roots of the characteristic polynomial of `C_P = P U (Fh Fh) Uᵀ P`
  (all `d` eigenvalues, with multiplicity; no padding is needed since `C_P` is `d × d`).

Scope: real matrices only; `d` is an arbitrary finite type with decidable equality.  The projection `P`
acts on the first block of `d ⊕ d`; the second block carries `(I - F)^{1/2}`.

Not covered: the rate `h^{m-1}` (which uses the Frobenius estimate `eq:thb-frob` and the polar-factor lemma
`lem:thb-polar`, not formalised here), the operator-norm variant, the Rényi entropies, the purity and filling
statements, and the `C̃_P` side (the polar factor `Ũ_m` enters only through the hypothesis `Ũᵀ Ũ = 1`).
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis.Spectral

open Matrix Real

section Occupation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The occupation isometry `Z = (U F^{1/2}; (I - F)^{1/2})`, with `Fh = F^{1/2}` and `Gh = (I - F)^{1/2}`
given as real symmetric matrices. -/
noncomputable def Zocc (U Fh Gh : Matrix d d ℝ) : Matrix (d ⊕ d) d ℝ := Matrix.fromRows (U * Fh) Gh

/-- The compression `P' = P ⊕ 0` of `P` to the first block of `d ⊕ d` (the remark's `P'`). -/
abbrev blockProj (P : Matrix d d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ := Matrix.fromBlocks P 0 0 0

/-- **Occupation isometry (remark step 1).**  If `Uᵀ U = 1`, `Fhᵀ = Fh`, `Ghᵀ = Gh` and `Fh² + Gh² = 1`,
then `(Zocc U Fh Gh)ᵀ (Zocc U Fh Gh) = 1`. -/
theorem zocc_transpose_mul_self (U Fh Gh : Matrix d d ℝ) (hU : Uᵀ * U = 1) (hFt : Fhᵀ = Fh)
    (hGt : Ghᵀ = Gh) (hFG : Fh * Fh + Gh * Gh = 1) :
    (Zocc U Fh Gh)ᵀ * Zocc U Fh Gh = 1 := by
  have h1 : (Zocc U Fh Gh)ᵀ * Zocc U Fh Gh = (U * Fh)ᵀ * (U * Fh) + Ghᵀ * Gh := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Zocc,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  have h2 : (U * Fh)ᵀ * (U * Fh) = Fhᵀ * (Uᵀ * U) * Fh := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, hU, Matrix.mul_one, hFt, hGt, hFG]

end Occupation

section Frobenius

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Frobenius mass splits by the trace: `tr((A Fh)ᵀ(A Fh)) + tr((A Gh)ᵀ(A Gh)) = tr(Aᵀ A)`
when `Fh² + Gh² = 1` and `Fh, Gh` are symmetric. -/
theorem trace_sq_split (A Fh Gh : Matrix d d ℝ) (hFt : Fhᵀ = Fh) (hGt : Ghᵀ = Gh)
    (hFG : Fh * Fh + Gh * Gh = 1) :
    Matrix.trace ((A * Fh)ᵀ * (A * Fh)) + Matrix.trace ((A * Gh)ᵀ * (A * Gh)) =
      Matrix.trace (Aᵀ * A) := by
  have e1 : (A * Fh)ᵀ * (A * Fh) = Fh * (Aᵀ * A) * Fh := by
    rw [Matrix.transpose_mul, hFt]
    simp only [Matrix.mul_assoc]
  have e2 : (A * Gh)ᵀ * (A * Gh) = Gh * (Aᵀ * A) * Gh := by
    rw [Matrix.transpose_mul, hGt]
    simp only [Matrix.mul_assoc]
  have f1 : Matrix.trace (Fh * (Aᵀ * A) * Fh) = Matrix.trace (Fh * Fh * (Aᵀ * A)) := by
    rw [Matrix.trace_mul_comm (Fh * (Aᵀ * A)) Fh]
    simp only [Matrix.mul_assoc]
  have f2 : Matrix.trace (Gh * (Aᵀ * A) * Gh) = Matrix.trace (Gh * Gh * (Aᵀ * A)) := by
    rw [Matrix.trace_mul_comm (Gh * (Aᵀ * A)) Gh]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, f1, f2, ← Matrix.trace_add, ← Matrix.add_mul, hFG, Matrix.one_mul]

/-- **Frobenius contraction by a symmetric factor.**  If `Fh, Gh` are symmetric with `Fh² + Gh² = 1`, then
`‖A Fh‖_F ≤ ‖A‖_F`, i.e. `∑_{jk} (A Fh)_{jk}² ≤ ∑_{jk} A_{jk}²`. -/
theorem sum_sq_mul_le (A Fh Gh : Matrix d d ℝ) (hFt : Fhᵀ = Fh) (hGt : Ghᵀ = Gh)
    (hFG : Fh * Fh + Gh * Gh = 1) :
    ∑ j, ∑ k, (A * Fh) j k ^ 2 ≤ ∑ j, ∑ k, A j k ^ 2 := by
  have hsplit := trace_sq_split A Fh Gh hFt hGt hFG
  rw [← sum_sq_eq_trace_transpose_mul (A * Fh), ← sum_sq_eq_trace_transpose_mul (A * Gh),
    ← sum_sq_eq_trace_transpose_mul A] at hsplit
  have hnn : 0 ≤ ∑ j, ∑ k, (A * Gh) j k ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

end Frobenius

section Corollary

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Frobenius bound for the occupation isometries (remark step 2).**  For `Z = Zocc U Fh Gh` and
`Z̃ = Zocc Ũ Fh Gh`, `∑_{jk} (Z - Z̃)_{jk}² ≤ ∑_{jk} (U - Ũ)_{jk}²`.  The difference is
`fromRows ((U - Ũ) Fh) 0`, and `sum_sq_mul_le` applies. -/
theorem zocc_sub_frob_le (U Ut Fh Gh : Matrix d d ℝ) (hFt : Fhᵀ = Fh) (hGt : Ghᵀ = Gh)
    (hFG : Fh * Fh + Gh * Gh = 1) :
    ∑ j, ∑ k, (Zocc U Fh Gh - Zocc Ut Fh Gh) j k ^ 2 ≤ ∑ j, ∑ k, (U - Ut) j k ^ 2 := by
  have hdiff : Zocc U Fh Gh - Zocc Ut Fh Gh = Matrix.fromRows ((U - Ut) * Fh) 0 := by
    ext i k
    rcases i with i | i <;> simp [Zocc, Matrix.sub_mul]
  have hD : ∑ j, ∑ k, (Zocc U Fh Gh - Zocc Ut Fh Gh) j k ^ 2 = ∑ j, ∑ k, ((U - Ut) * Fh) j k ^ 2 := by
    rw [hdiff, Fintype.sum_sum_type]
    simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [hD]
  exact sum_sq_mul_le (U - Ut) Fh Gh hFt hGt hFG

end Corollary

section Projection

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `P ⊕ 0` is symmetric and idempotent when `P` is. -/
theorem blockProj_proj (P : Matrix d d ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P) :
    (blockProj P)ᵀ = blockProj P ∧ blockProj P * blockProj P = blockProj P := by
  constructor
  · unfold blockProj
    rw [Matrix.fromBlocks_transpose, hPt, Matrix.transpose_zero]
  · unfold blockProj
    rw [Matrix.fromBlocks_multiply]
    simp [hP2]

/-- The rank of `P ⊕ 0` is at most the rank of `P`: `P ⊕ 0 = [1; 0] P [1, 0]`. -/
theorem rank_blockProj_le (P : Matrix d d ℝ) (p : ℕ) (hrank : P.rank ≤ p) :
    (blockProj P).rank ≤ p := by
  have hfac : blockProj P =
      Matrix.fromRows (1 : Matrix d d ℝ) (0 : Matrix d d ℝ) * P *
        Matrix.fromCols (1 : Matrix d d ℝ) (0 : Matrix d d ℝ) := by
    unfold blockProj
    ext i k
    rcases i with i | i <;> rcases k with k | k <;>
      simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hrank)

end Projection

section Bound

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Occupation entropy bound (remark step 3, corollary).**  Let `P` be an orthogonal projection of rank
`≤ p`, `P' = P ⊕ 0`, and `U, Ũ` real with `Uᵀ U = 1`, `Ũᵀ Ũ = 1`; `Z = Zocc U Fh Gh`, `Z̃ = Zocc Ũ Fh Gh`.
Then with `S(U) = ∑_{i < d} h_b(sin²(arcsin σ_i(P' Z)))`, `S(Ũ)` likewise,
`|S(U) - S(Ũ)| ≤ 4 (π/2) √p √(∑_{jk} (U - Ũ)_{jk}²)`.
Here `4 (π/2)` is the Lipschitz constant of `h_b(sin²·)` times `π/2`, and `√p` the Cauchy–Schwarz factor
(`entropy_angle_bound`); the square root on the right is the Frobenius norm of `U - Ũ`, not of `Z - Z̃`. -/
theorem entropy_occ_bound (P : Matrix d d ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P) (p : ℕ)
    (hrank : P.rank ≤ p) (U Ut Fh Gh : Matrix d d ℝ) (hU : Uᵀ * U = 1) (hUt : Utᵀ * Ut = 1)
    (hFt : Fhᵀ = Fh) (hGt : Ghᵀ = Gh) (hFG : Fh * Fh + Gh * Gh = 1) :
    |(∑ i ∈ Finset.range (Fintype.card d),
        Real.binEntropy (Real.sin (Real.arcsin (matSingularValues
          (blockProj P * Zocc U Fh Gh) i)) ^ 2)) -
      ∑ i ∈ Finset.range (Fintype.card d),
        Real.binEntropy (Real.sin (Real.arcsin (matSingularValues
          (blockProj P * Zocc Ut Fh Gh) i)) ^ 2)| ≤
      4 * (π / 2) * √(p : ℝ) * √(∑ j, ∑ k, (U - Ut) j k ^ 2) := by
  obtain ⟨hP't, hP'2⟩ := blockProj_proj P hPt hP2
  have hmn : Fintype.card d ≤ Fintype.card (d ⊕ d) := by
    rw [Fintype.card_sum]
    omega
  have hmain := entropy_angle_bound (blockProj P) hP't hP'2 p
    (rank_blockProj_le P p hrank) (Zocc U Fh Gh) (Zocc Ut Fh Gh)
    (zocc_transpose_mul_self U Fh Gh hU hFt hGt hFG)
    (zocc_transpose_mul_self Ut Fh Gh hUt hFt hGt hFG) hmn
  have hF := zocc_sub_frob_le U Ut Fh Gh hFt hGt hFG
  refine hmain.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF) (by positivity)

end Bound

section Identification

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- The Gram matrix of the top block: `((X ⊕ 0))ᵀ (X ⊕ 0) = Xᵀ X` (real case). -/
theorem gram_fromRows (X : Matrix d d ℝ) :
    (Matrix.fromRows X (0 : Matrix d d ℝ))ᵀ * Matrix.fromRows X (0 : Matrix d d ℝ) = Xᵀ * X := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

omit [DecidableEq d] in
/-- The compressed occupation: `P' Z = (P (U Fh) ; 0)`. -/
theorem blockProj_mul_zocc (P U Fh Gh : Matrix d d ℝ) :
    blockProj P * Zocc U Fh Gh = Matrix.fromRows (P * (U * Fh)) (0 : Matrix d d ℝ) := by
  ext i k
  rcases i with i | i <;> simp [blockProj, Zocc, Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Angle entropy as the entropy of `C_P` (remark step 4, identification).**  Let `P` be an orthogonal
projection, `U` with `Uᵀ U = 1`, and `C_P = P U (Fh Fh) Uᵀ P` (`Fh Fh = F`).  Then the angle-entropy sum of
`P' Z`, `Z = Zocc U Fh Gh`, over `i < d` equals `∑_j h_b(λ_j(C_P))`, the sum over the roots of the
characteristic polynomial of `C_P` (all `d` eigenvalues with multiplicity; no zero-padding is needed).
Proof: `σ_i(P' Z)² = gramEig` of `(P' Z)ᵀ(P' Z) = (P U Fh)ᵀ(P U Fh)`, whose characteristic polynomial equals that
of `(P U Fh)(P U Fh)ᵀ = C_P` (`charpoly_mul_comm`), and `sin(arcsin σ) = σ` because `σ_i ≤ 1`
(`sq_sv_add_sq_sv_complement`). -/
theorem entropy_occ_eq_charpoly (P : Matrix d d ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P) (U Fh Gh : Matrix d d ℝ)
    (hU : Uᵀ * U = 1) (hFt : Fhᵀ = Fh) (hGt : Ghᵀ = Gh) (hFG : Fh * Fh + Gh * Gh = 1) :
    ∑ i ∈ Finset.range (Fintype.card d),
        Real.binEntropy (Real.sin (Real.arcsin (matSingularValues
          (blockProj P * Zocc U Fh Gh) i)) ^ 2) =
      ((P * U * (Fh * Fh) * Uᵀ * P).charpoly.roots.map Real.binEntropy).sum := by
  obtain ⟨hP't, hP'2⟩ := blockProj_proj P hPt hP2
  have hZ := zocc_transpose_mul_self U Fh Gh hU hFt hGt hFG
  have hXX : (P * (U * Fh)) * (P * (U * Fh))ᵀ = P * U * (Fh * Fh) * Uᵀ * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt, hFt]
    simp only [Matrix.mul_assoc]
  have hroots : ((blockProj P * Zocc U Fh Gh)ᵀ *
      (blockProj P * Zocc U Fh Gh)).charpoly.roots =
      Multiset.map (gramEig (blockProj P * Zocc U Fh Gh))
        Finset.univ.val := by
    have h := gramEig_roots (blockProj P * Zocc U Fh Gh)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [h]
    rfl
  have hroots2 : ((blockProj P * Zocc U Fh Gh)ᵀ *
      (blockProj P * Zocc U Fh Gh)).charpoly.roots =
      (P * U * (Fh * Fh) * Uᵀ * P).charpoly.roots := by
    rw [blockProj_mul_zocc, gram_fromRows, Matrix.charpoly_mul_comm ((P * (U * Fh))ᵀ) (P * (U * Fh)),
      hXX]
  have hterm : ∀ i : Fin (Fintype.card d),
      Real.binEntropy (Real.sin (Real.arcsin (matSingularValues
          (blockProj P * Zocc U Fh Gh) (i : ℕ))) ^ 2) =
        Real.binEntropy (gramEig (blockProj P * Zocc U Fh Gh) i) := by
    intro i
    have hsv : matSingularValues (blockProj P * Zocc U Fh Gh) (i : ℕ) =
        √(gramEig (blockProj P * Zocc U Fh Gh) i) :=
      sv_eq_gramEig_nat _ i i.isLt
    have hc := sq_sv_add_sq_sv_complement (blockProj P) hP't hP'2
      (Zocc U Fh Gh) hZ (i : ℕ) i.isLt
    have hnn := sq_nonneg (matSingularValues ((1 - blockProj P) *
      Zocc U Fh Gh) (Fintype.card d - 1 - (i : ℕ)))
    rw [hsv, Real.sq_sqrt (gramEig_nonneg _ i)] at hc
    have hg1 : gramEig (blockProj P * Zocc U Fh Gh) i ≤ 1 := by
      linarith
    have hs1 : √(gramEig (blockProj P * Zocc U Fh Gh) i) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hg1
    have h0 : 0 ≤ √(gramEig (blockProj P * Zocc U Fh Gh) i) := Real.sqrt_nonneg _
    rw [hsv, Real.sin_arcsin (by linarith) hs1, Real.sq_sqrt (gramEig_nonneg _ i)]
  calc ∑ i ∈ Finset.range (Fintype.card d),
        Real.binEntropy (Real.sin (Real.arcsin (matSingularValues
          (blockProj P * Zocc U Fh Gh) i)) ^ 2)
      = ∑ i : Fin (Fintype.card d), Real.binEntropy
          (gramEig (blockProj P * Zocc U Fh Gh) i) := by
        rw [Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ => hterm i
    _ = (Multiset.map Real.binEntropy (Multiset.map
          (gramEig (blockProj P * Zocc U Fh Gh)) Finset.univ.val)).sum := by
        rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
        rfl
    _ = (Multiset.map Real.binEntropy (((blockProj P * Zocc U Fh Gh)ᵀ *
          (blockProj P * Zocc U Fh Gh)).charpoly.roots)).sum := by
        rw [hroots]
    _ = ((P * U * (Fh * Fh) * Uᵀ * P).charpoly.roots.map Real.binEntropy).sum := by
        rw [hroots2]

end Identification

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.entropy_occ_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.entropy_occ_bound

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.entropy_occ_eq_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.entropy_occ_eq_charpoly

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.zocc_transpose_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.zocc_transpose_mul_self

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.sum_sq_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.sum_sq_mul_le

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.zocc_sub_frob_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.zocc_sub_frob_le

end FormalResearch.MatrixAnalysis.Spectral
