module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbSoftSeam
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbGauge
public import FormalResearch.JacobiEigenvectors.TheoremB.NegColumns

/-!
# Paper J, Theorem B, proof of `thm:B`, "Soft seam": the lower soft edge

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B` (`sec:thb-proof`), paragraph **Soft seam**: "the lower one follows by spectral reversal and the staggered row gauge".
It is the lower-edge companion of `ThbSoftSeam.lean` (`softSeam_inputs`, `thb_seams_soft_of_charts`).  The lower soft charts `CL : SoftEdgeChart (negFamily Fz) ..`, `CR : SoftEdgeChart (mirrorFamily (negFamily Fz)) ..`
are the upper charts of the negated family `negFamily Fz` (matrix `-D J D`, `D = diag((-1)^n)`), so everything is derived from the upper-edge theorems by transport; the analysis is not repeated.

## Transport used (Step 0)

`IsEigenSystem.neg`: `(Xs, Um)` eigen-system of `J` gives `(negX Xs, negU Um)` of `-D J D`, `negX Xs k' = -Xs (rev k')`, `negU Um i k' = (-1)^i Um i (rev k')`.  The block of columns `S` becomes `revCols S = {k' | rev k' ∈ S}`, with
`revColEquiv S : revCols S ≃ S`; a matrix `G` with columns in `S` becomes `gaugeCols G = D G R` (`i, k' ↦ (-1)^i G i (rev k')`); `‖gaugeCols G‖ = ‖G‖` (`D` orthogonal, `R` a bijection).
`residual_gauge`: `J G - G diag Xh = R0 + ∑ seamMat r a d0 d1` becomes `(-D J D) G' - G' diag(-Xh∘R) = -R0' + ∑ seamMat r a d0' d1'` with `d0' = (-1)^r d0∘R`, `d1' = -(-1)^r d1∘R`.
The staggered gauge flips one sign between the rows `r` and `r+1`: in the **original** gauge the seam quantities are `d0 = (-1)^r D_r`, `d1 = -(-1)^r D_{r+1}` (`softSeamDLo0`, `softSeamDLo1`, `D_i = softSeamD CL CR p (-X_k) N i`),
and the upper-edge *difference* bounds become bounds for the *sum*: `|d1 + d0| = |D_{r+1} - D_r|` (`hd2`) and `|U_{r+1,j} + U_{r,j}| = |U'_{r+1,j'} - U'_{r,j'}|` (`hu2`, `j' = N - j`).  The residual equation is therefore transferred to the staggered gauge
and `thb_seams_soft_of_charts` is applied to the negated family; the conclusion is transferred back (`‖.‖` invariant, `matchDiag` and `Uᵀ G` reindexed by `(rev, rev)`).

## Statements formalised

* `softSeamLo_inputs`: the five hypotheses `hd1`, `hd2`, `hd`, `hu1`, `hu2` of `thb_seams_soft_final` for the lower edge, weights `p k = 1 + (N - k)` (`IsFwdOrRev`, reversed), `near j := |X_j - X_s^-| ≤ δ₀`; `hd2` and `hu2` in the sum form above.
* `thb_seams_softLo_of_charts`: `thb_seams_soft_of_charts` for the lower edge, in the original frame `(J, Xs, Um, G)`.

## Scope

Claim class: **proved under the explicit premise `SoftMirrorCorr CL CR`** for the negated charts (as for the upper edge), and the chart hypotheses `ParabolicCylinderFacts`, `1 ≤ m`, `SoftMirror`, `StdAssump Fz`.
More general than the paper: arbitrary seam rows within `h/2` of `u_c`, as in `ThbSoftSeam.lean`.  Less general: none.  The statement is not `thb_seams_soft_final` itself (its `hd2`, `hu2` hypotheses are difference bounds, false in the original gauge): the
conclusion is the same `‖G‖`, `‖Uᵀ G - matchDiag (Uᵀ G)‖` bound.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts
  FormalResearch.JacobiEigenvectors.TheoremA
open scoped Classical Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

/-! ### Transport lemmas -/

section Transport

variable {N : ℕ}

/-- The reversed column block `{k' | N - k' ∈ S}`. -/
def revCols (S : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun k => Fin.rev k ∈ S

lemma mem_revCols {S : Finset (Fin (N + 1))} {k : Fin (N + 1)} : k ∈ revCols S ↔ Fin.rev k ∈ S := by
  simp [revCols]

/-- The column bijection `k' ↦ N - k'` between the reversed block and the block. -/
def revColEquiv (S : Finset (Fin (N + 1))) : revCols S ≃ S where
  toFun k := ⟨Fin.rev k.1, mem_revCols.1 k.2⟩
  invFun k := ⟨Fin.rev k.1, mem_revCols.2 (by rw [Fin.rev_rev]; exact k.2)⟩
  left_inv k := Subtype.ext (Fin.rev_rev _)
  right_inv k := Subtype.ext (Fin.rev_rev _)

lemma revColEquiv_val {S : Finset (Fin (N + 1))} (k : revCols S) : (revColEquiv S k : Fin (N + 1)) = Fin.rev k.1 := rfl

lemma revColEquiv_symm_val {S : Finset (Fin (N + 1))} (k : S) : ((revColEquiv S).symm k : Fin (N + 1)) = Fin.rev k.1 := rfl

lemma abs_gsg (n : ℕ) : |gsg n| = 1 := by simp [gsg]

/-- The row gauge `D G`. -/
def signRows {κ : Type*} (W : Matrix (Fin (N + 1)) κ ℝ) : Matrix (Fin (N + 1)) κ ℝ :=
  Matrix.of fun i k => gsg i.val * W i k

/-- `D G R`: row gauge and column reversal (`i, k' ↦ (-1)^i G i (N - k')`). -/
def gaugeCols {S : Finset (Fin (N + 1))} (W : Matrix (Fin (N + 1)) S ℝ) : Matrix (Fin (N + 1)) (revCols S) ℝ :=
  (signRows W).submatrix id (revColEquiv S)

lemma gaugeCols_apply {S : Finset (Fin (N + 1))} (W : Matrix (Fin (N + 1)) S ℝ) (i : Fin (N + 1)) (k : revCols S) :
    gaugeCols W i k = gsg i.val * W i (revColEquiv S k) := rfl

lemma norm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq n]
    [DecidableEq n'] (A : Matrix m n ℝ) (f : m' ≃ m) (g : n' ≃ n) : ‖A.submatrix f g‖ = ‖A‖ := by
  refine le_antisymm (norm_submatrix_le_of_injective A f g f.injective g.injective) ?_
  have h : A = (A.submatrix f g).submatrix f.symm g.symm := by ext i j; simp
  calc ‖A‖ = ‖(A.submatrix f g).submatrix f.symm g.symm‖ := by rw [← h]
    _ ≤ _ := norm_submatrix_le_of_injective _ _ _ f.symm.injective g.symm.injective

lemma norm_signRows {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix (Fin (N + 1)) κ ℝ) :
    ‖signRows W‖ = ‖W‖ := by
  have hD : ‖(diagonal fun i : Fin (N + 1) => gsg i.val : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ ≤ 1 :=
    jop_norm_diagonal_le _ zero_le_one fun i => by rw [abs_gsg]
  have e1 : signRows W = diagonal (fun i : Fin (N + 1) => gsg i.val) * W := by
    ext i k; simp [signRows, Matrix.diagonal_mul]
  have e2 : W = diagonal (fun i : Fin (N + 1) => gsg i.val) * signRows W := by
    ext i k
    simp only [signRows, Matrix.diagonal_mul, Matrix.of_apply]
    rw [← mul_assoc, gsg_sq, one_mul]
  refine le_antisymm ?_ ?_
  · rw [e1]
    calc _ ≤ _ := l2_opNorm_mul _ _
      _ ≤ 1 * ‖W‖ := by gcongr
      _ = ‖W‖ := one_mul _
  · calc ‖W‖ = ‖diagonal (fun i : Fin (N + 1) => gsg i.val) * signRows W‖ := by rw [← e2]
      _ ≤ _ := l2_opNorm_mul _ _
      _ ≤ 1 * ‖signRows W‖ := by gcongr
      _ = _ := one_mul _

lemma norm_gaugeCols {S : Finset (Fin (N + 1))} (W : Matrix (Fin (N + 1)) S ℝ) : ‖gaugeCols W‖ = ‖W‖ :=
  (norm_submatrix_equiv (signRows W) (Equiv.refl (Fin (N + 1))) (revColEquiv S)).trans (norm_signRows W)

lemma seam_entry_gauge (i : Fin (N + 1)) (r : Fin N) (a d0 d1 : ℝ) :
    -(gsg i.val) * ((if i = r.castSucc then -a * d1 else 0) + (if i = r.succ then a * d0 else 0)) =
      (if i = r.castSucc then -a * (-(gsg r.val) * d1) else 0) + (if i = r.succ then a * (gsg r.val * d0) else 0) := by
  have hne : r.castSucc ≠ r.succ := Fin.castSucc_lt_succ.ne
  by_cases h1 : i = r.castSucc
  · subst h1
    simp only [ite_true, hne, ite_false, Fin.val_castSucc]
    ring
  · by_cases h2 : i = r.succ
    · subst h2
      have hs : gsg (r.succ : ℕ) = -gsg r.val := by rw [Fin.val_succ]; exact gsg_succ _
      simp only [h1, ite_true, ite_false, hs]
      ring
    · simp only [h1, h2, ite_false]
      ring

/-- **The residual equation in the staggered gauge**: `J G - G diag Xh = R0 + ∑ seamMat` gives
`(-D J D) (D G R) - (D G R) diag(-Xh∘R) = -(D R0 R) + ∑ seamMat` with `d0' = (-1)^r d0∘R`, `d1' = -(-1)^r d1∘R`. -/
lemma residual_gauge {S : Finset (Fin (N + 1))} {σ : Type*} [Fintype σ] (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (Xh : S → ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (d0' d1' : σ → revCols S → ℝ) (hd0 : ∀ s k, d0' s k = gsg (r s).val * d0 s (revColEquiv S k))
    (hd1 : ∀ s k, d1' s k = -(gsg (r s).val) * d1 s (revColEquiv S k))
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s)) :
    negConj J * gaugeCols G - gaugeCols G * diagonal (fun k : revCols S => -Xh (revColEquiv S k)) =
      -gaugeCols R0 + ∑ s, seamMat (r s) (a s) (d0' s) (d1' s) := by
  ext i k
  have h := congrFun (congrFun hR i) (revColEquiv S k)
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.add_apply, Matrix.sum_apply, seamMat,
    Matrix.of_apply] at h
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.add_apply, Matrix.neg_apply,
    Matrix.sum_apply, seamMat, Matrix.of_apply, gaugeCols_apply, negConj, hd0, hd1]
  simp only [Matrix.mul_apply] at h ⊢
  simp only [Matrix.of_apply, gaugeCols_apply] at h ⊢
  have hsum : ∑ l, -(gsg i.val * J i l * gsg l.val) * (gsg l.val * G l (revColEquiv S k)) =
      -(gsg i.val) * ∑ l, J i l * G l (revColEquiv S k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination (-(gsg i.val * J i l * G l (revColEquiv S k))) * gsg_sq l.val
  have hS : -(gsg i.val) * ∑ s, ((if i = (r s).castSucc then -a s * d1 s (revColEquiv S k) else 0) +
        (if i = (r s).succ then a s * d0 s (revColEquiv S k) else 0)) =
      ∑ s, ((if i = (r s).castSucc then -a s * (-(gsg (r s).val) * d1 s (revColEquiv S k)) else 0) +
        (if i = (r s).succ then a s * (gsg (r s).val * d0 s (revColEquiv S k)) else 0)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => seam_entry_gauge i (r s) (a s) _ _
  rw [hsum]
  linear_combination (-(gsg i.val)) * h + hS

lemma gauge_UtG {S : Finset (Fin (N + 1))} (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) S ℝ) :
    (negU Um)ᵀ * gaugeCols G = (Umᵀ * G).submatrix Fin.rev (revColEquiv S) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, gaugeCols_apply, negU, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (Um i (Fin.rev j) * G i (revColEquiv S k)) * gsg_sq i.val

lemma gauge_offdiag {S : Finset (Fin (N + 1))} (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (G : Matrix (Fin (N + 1)) S ℝ) :
    (negU Um)ᵀ * gaugeCols G - matchDiag ((negU Um)ᵀ * gaugeCols G) =
      (Umᵀ * G - matchDiag (Umᵀ * G)).submatrix Fin.rev (revColEquiv S) := by
  rw [gauge_UtG]
  ext j k
  simp only [Matrix.sub_apply, matchDiag, Matrix.of_apply, Matrix.submatrix_apply]
  by_cases hj : j = (k : Fin (N + 1))
  · have hj' : Fin.rev j = ((revColEquiv S k : S) : Fin (N + 1)) := by rw [hj]; rfl
    simp [hj, revColEquiv_val]
  · have hj' : ¬ Fin.rev j = ((revColEquiv S k : S) : Fin (N + 1)) := fun h => hj (Fin.rev_inj.1 h)
    simp [hj, hj']

end Transport

/-! ### The lower seam quantities -/

section Defs

variable {Par : Type*} [TopologicalSpace Par] {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart (negFamily Fz) P m q U V (fun _ => 1))
  (CR : SoftEdgeChart (mirrorFamily (negFamily Fz)) P m q U V (fun _ => 1))

/-- The lower seam differences in the original gauge, row `r`: `d0 = (-1)^r D_r`, `D_i = softSeamD` of the negated charts at the energy `-X`. -/
def softSeamDLo0 (p : Par × ℝ) (X : ℝ) (N : ℕ) (r : ℕ) : ℝ := gsg r * softSeamD CL CR p (-X) N (r : ℤ)

/-- The lower seam differences in the original gauge, row `r + 1`: `d1 = -(-1)^r D_{r+1}`. -/
def softSeamDLo1 (p : Par × ℝ) (X : ℝ) (N : ℕ) (r : ℕ) : ℝ := -(gsg r) * softSeamD CL CR p (-X) N ((r : ℤ) + 1)

end Defs

/-! ### The inputs of `lem:thb-seams` at the lower soft edge -/

section Inputs

variable {Par : Type*} [TopologicalSpace Par] {Fz : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {m q : ℕ} {U V : ℝ → ℝ → ℝ}
  (CL : SoftEdgeChart (negFamily Fz) P m q U V (fun _ => 1))
  (CR : SoftEdgeChart (mirrorFamily (negFamily Fz)) P m q U V (fun _ => 1))

lemma negX_revColEquiv {N : ℕ} {S : Finset (Fin (N + 1))} (Xs : Fin (N + 1) → ℝ) (k : revCols S) :
    negX Xs k.1 = -Xs (revColEquiv S k).1 := rfl

omit [TopologicalSpace Par] in
lemma near_neg {N : ℕ} (Xs : Fin (N + 1) → ℝ) (p : Par × ℝ) (j : Fin (N + 1)) :
    |negX Xs j - (negFamily Fz).bandHi p| = |Xs (Fin.rev j) - Fz.bandLo p| := by
  rw [Setting.negFamily_bandHi]
  show |-Xs (Fin.rev j) - -Fz.bandLo p| = _
  rw [← abs_neg]
  congr 1
  ring

lemma val_rev_eq {N : ℕ} (k : Fin (N + 1)) : ((Fin.rev k : Fin (N + 1)) : ℕ) = N - (k : ℕ) := by
  rw [Fin.val_rev]; omega

/-- **The lower soft-seam hypotheses of `lem:thb-seams`** (`hd1`, `hd2`, `hu1`, `hu2`, `hd` of `thb_seams_soft_final`, in the staggered gauge) from the charts of the negated family:
constants independent of `N`, `p ∈ P`, the block `S`, the seams and the columns.  Weights `p_k = 1 + (N - k)` (reversed), `near j := |X_j - X_s^-| ≤ δ₀`, `d0 s k = softSeamDLo0 .. = (-1)^r D_r`, `d1 s k = softSeamDLo1 .. = -(-1)^r D_{r+1}`.
Because of the staggered gauge the difference bounds `hd2`, `hu2` are bounds for sums: `|d1 + d0|` and `|U_{r+1,j} + U_{r,j}|`. -/
theorem softSeamLo_inputs {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r0 : ℕ} (hr0 : StdAssump Fz P (q / 2) r0) :
    ∃ Cu1 Cu2 Cd1 Cd2 Cd h0 : ℝ, 0 ≤ Cu1 ∧ 0 ≤ Cu2 ∧ 0 ≤ Cd1 ∧ 0 ≤ Cd2 ∧ 0 ≤ Cd ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, |Xs k - Fz.bandLo p| ≤ CL.δ0) →
      ∀ (σ : Type) (r : σ → Fin N), (∀ s, |uNode (Fz.step N) ((r s : ℕ) : ℤ) - CL.uc p| ≤ Fz.step N / 2) →
        (∀ s (k : S), |softSeamDLo0 CL CR p (Xs k) N (r s : ℕ)| + |softSeamDLo1 CL CR p (Xs k) N (r s : ℕ)| ≤
            Cd1 * (Fz.step N ^ m * Fz.step N ^ (1 / 4 : ℝ) * (((1 + (N - ((k : Fin (N + 1)) : ℕ)) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) ∧
        (∀ s (k : S), |softSeamDLo1 CL CR p (Xs k) N (r s : ℕ) + softSeamDLo0 CL CR p (Xs k) N (r s : ℕ)| ≤
            Cd2 * (Fz.step N ^ m * Fz.step N ^ (3 / 4 : ℝ) * (((1 + (N - ((k : Fin (N + 1)) : ℕ)) : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) ∧
        (∀ s, Real.sqrt (∑ k : S, softSeamDLo0 CL CR p (Xs k) N (r s : ℕ) ^ 2) +
            Real.sqrt (∑ k : S, softSeamDLo1 CL CR p (Xs k) N (r s : ℕ) ^ 2) ≤ Cd * Fz.step N ^ m) ∧
        (∀ s (j : Fin (N + 1)), |Xs j - Fz.bandLo p| ≤ CL.δ0 →
            |Um (r s).castSucc j| + |Um (r s).succ j| ≤
              Cu1 * (Fz.step N ^ (1 / 4 : ℝ) * (((1 + (N - (j : ℕ)) : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)))) ∧
        (∀ s (j : Fin (N + 1)), |Xs j - Fz.bandLo p| ≤ CL.δ0 →
            |Um (r s).succ j + Um (r s).castSucc j| ≤
              Cu2 * (Fz.step N ^ (3 / 4 : ℝ) * (((1 + (N - (j : ℕ)) : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) := by
  obtain ⟨Cu1, Cu2, Cd1, Cd2, Cd, h0, hCu1, hCu2, hCd1, hCd2, hCd, hh0, H⟩ :=
    softSeam_inputs CL CR hf hm hM hMC (stdAssump_neg hr0)
  refine ⟨Cu1, Cu2, Cd1, Cd2, Cd, h0, hCu1, hCu2, hCd1, hCd2, hCd, hh0, ?_⟩
  intro p hp N hN hs Xs Um hE S hS σ r hr
  have hS' : ∀ k ∈ revCols S, |negX Xs k - (negFamily Fz).bandHi p| ≤ CL.δ0 := fun k hk => by
    rw [near_neg]; exact hS _ (mem_revCols.1 hk)
  obtain ⟨H1, H2, H3, H4, H5⟩ := H p hp N hN hs (negX Xs) (negU Um) hE.neg (revCols S) hS' σ r hr
  have hk : ∀ k : S, negX Xs ((revColEquiv S).symm k).1 = -Xs k.1 := fun k => by
    show -Xs (Fin.rev (Fin.rev k.1)) = _
    rw [Fin.rev_rev]
  have hw : ∀ k : S, (1 + (((revColEquiv S).symm k : Fin (N + 1)) : ℕ)) = 1 + (N - ((k : Fin (N + 1)) : ℕ)) := fun k => by
    rw [revColEquiv_symm_val, val_rev_eq]
  have nr : ∀ (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i k : Fin (N + 1)),
      negU Um i (Fin.rev k) = gsg i.val * Um i k := fun Um i k => negU_rev Um i k
  refine ⟨fun s k => ?_, fun s k => ?_, fun s => ?_, fun s j hj => ?_, fun s j hj => ?_⟩
  · have := H1 s ((revColEquiv S).symm k)
    rw [hk, hw] at this
    simp only [softSeamDLo0, softSeamDLo1, abs_mul, abs_neg, abs_gsg, one_mul]
    exact this
  · have := H2 s ((revColEquiv S).symm k)
    rw [hk, hw] at this
    have e : softSeamDLo1 CL CR p (Xs k) N (r s : ℕ) + softSeamDLo0 CL CR p (Xs k) N (r s : ℕ) =
        -(gsg (r s : ℕ)) * (softSeamD CL CR p (-Xs k) N (((r s : ℕ) : ℤ) + 1) - softSeamD CL CR p (-Xs k) N ((r s : ℕ) : ℤ)) := by
      simp only [softSeamDLo0, softSeamDLo1]; ring
    rw [e, abs_mul, abs_neg, abs_gsg, one_mul]
    exact this
  · have e0 : ∑ k : S, softSeamDLo0 CL CR p (Xs k) N (r s : ℕ) ^ 2 =
        ∑ k : revCols S, softSeamD CL CR p (negX Xs k) N ((r s : ℕ) : ℤ) ^ 2 := by
      rw [← Equiv.sum_comp (revColEquiv S)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [negX_revColEquiv]
      simp only [softSeamDLo0]
      linear_combination (softSeamD CL CR p (-Xs (revColEquiv S k).1) N ((r s : ℕ) : ℤ) ^ 2) * gsg_sq (r s : ℕ)
    have e1 : ∑ k : S, softSeamDLo1 CL CR p (Xs k) N (r s : ℕ) ^ 2 =
        ∑ k : revCols S, softSeamD CL CR p (negX Xs k) N (((r s : ℕ) : ℤ) + 1) ^ 2 := by
      rw [← Equiv.sum_comp (revColEquiv S)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [negX_revColEquiv]
      simp only [softSeamDLo1]
      linear_combination (softSeamD CL CR p (-Xs (revColEquiv S k).1) N (((r s : ℕ) : ℤ) + 1) ^ 2) * gsg_sq (r s : ℕ)
    rw [e0, e1]
    exact H3 s
  · have := (H4 s (Fin.rev j) (by rw [near_neg, Fin.rev_rev]; exact hj))
    rw [nr, nr, val_rev_eq] at this
    simp only [abs_mul, abs_gsg, one_mul] at this
    exact this
  · have := (H5 s (Fin.rev j) (by rw [near_neg, Fin.rev_rev]; exact hj))
    have hs : gsg ((r s).succ : ℕ) = -gsg (r s : ℕ) := by rw [Fin.val_succ]; exact gsg_succ _
    have hc : gsg ((r s).castSucc : ℕ) = gsg (r s : ℕ) := by rw [Fin.val_castSucc]
    rw [nr, nr, hs, hc, val_rev_eq] at this
    have e : -gsg (r s : ℕ) * Um (r s).succ j - gsg (r s : ℕ) * Um (r s).castSucc j =
        -(gsg (r s : ℕ)) * (Um (r s).succ j + Um (r s).castSucc j) := by ring
    rw [e, abs_mul, abs_neg, abs_gsg, one_mul] at this
    exact this

/-- **`thb_seams_soft_of_charts` at the lower soft edge** (`lem:thb-seams`, soft case, lower end of the band): the constants come from the charts of the negated family alone; weights `p_k = 1 + (N - k)`, `near j := |X_j - X_s^-| ≤ δ₀`,
seams `r s` with `|u_{r s} - u_c| ≤ h/2`, `d0 s k = softSeamDLo0`, `d1 s k = softSeamDLo1`.  The eigen-system, `G`, `R0`, `Xh` are in the original frame; the proof transports to `negFamily Fz` (staggered gauge, column reversal) and applies
`thb_seams_soft_of_charts`.  Premise beyond the bulk case: `SoftMirrorCorr` for the negated charts. -/
theorem thb_seams_softLo_of_charts {cPC CPC : ℝ} (hf : ParabolicCylinderFacts U V cPC CPC) (hm : 1 ≤ m) (hM : SoftMirror CL CR)
    (hMC : SoftMirrorCorr CL CR) {r0 : ℕ} (hr0 : StdAssump Fz P (q / 2) r0) {c : ℝ} (hc : 0 < c) :
    ∃ Cu1 Cu2 Cd1 Cd2 Cd h0 : ℝ, 0 ≤ Cu1 ∧ 0 ≤ Cu2 ∧ 0 ≤ Cd1 ∧ 0 ≤ Cd2 ∧ 0 ≤ Cd ∧ 0 < h0 ∧
      ∀ p ∈ P, ∀ N : ℕ, max CL.N0 CR.N0 ≤ N → Fz.step N ≤ h0 →
      ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), IsEigenSystem (Fz.jacobiMat p N) Xs Um →
      (∀ j : Fin N, c * Fz.step N ≤ Xs j.castSucc - Xs j.succ) →
      ∀ (S : Finset (Fin (N + 1))), (∀ k ∈ S, |Xs k - Fz.bandLo p| ≤ CL.δ0) → ∀ (Xh : S → ℝ),
      (∀ k : S, |Xh k - Xs k| ≤ c * Fz.step N / 4) →
      ∀ (σ : Type) [Fintype σ] (r : σ → Fin N),
        (∀ s, |uNode (Fz.step N) ((r s : ℕ) : ℤ) - CL.uc p| ≤ Fz.step N / 2) →
      ∀ (G R0 : Matrix (Fin (N + 1)) S ℝ) (a : σ → ℝ),
        Fz.jacobiMat p N * G - G * Matrix.diagonal Xh = R0 + ∑ s, seamMat (r s) (a s)
          (fun k : S => softSeamDLo0 CL CR p (Xs k) N (r s : ℕ))
          (fun k : S => softSeamDLo1 CL CR p (Xs k) N (r s : ℕ)) →
      ∀ {C0 Ca cs Cg : ℝ}, 0 ≤ Ca → 0 < cs → 0 ≤ Cg → (∀ k : S, √(∑ i, G i k ^ 2) ≤ Cg) →
        ‖R0‖ ≤ C0 * Fz.step N ^ (m + 1) * (1 + ‖G‖) → (∀ s, |a s| ≤ Ca) →
        (∀ j, ¬ (|Xs j - Fz.bandLo p| ≤ CL.δ0) → ∀ k : S, cs ≤ |Xs j - Xh k|) →
        (thbCf * C0 / c + Fintype.card σ * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) *
          Fz.step N ^ m ≤ 1 / 2 →
        ‖G‖ ≤ 2 * Cg + 1 ∧ ‖Umᵀ * G - matchDiag (Umᵀ * G)‖ ≤
          (thbCf * C0 / c + Fintype.card σ * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) *
            Fz.step N ^ m * (2 * Cg + 2) := by
  obtain ⟨Cu1, Cu2, Cd1, Cd2, Cd, h0, hCu1, hCu2, hCd1, hCd2, hCd, hh0, H⟩ :=
    thb_seams_soft_of_charts CL CR hf hm hM hMC (stdAssump_neg hr0) hc
  refine ⟨Cu1, Cu2, Cd1, Cd2, Cd, h0, hCu1, hCu2, hCd1, hCd2, hCd, hh0, ?_⟩
  intro p hp N hN hs Xs Um hE hX S hS Xh hhat σ _ r hr G R0 a hR C0 Ca cs Cg hCa hcs hCg hcol hR0 ha hfar hsmall
  have hX' : ∀ j : Fin N, c * (negFamily Fz).step N ≤ negX Xs j.castSucc - negX Xs j.succ := fun j => by
    have := hX (Fin.rev j)
    show c * Fz.step N ≤ -Xs (Fin.rev j.castSucc) - -Xs (Fin.rev j.succ)
    rw [Fin.rev_castSucc, Fin.rev_succ]
    linarith
  have hS' : ∀ k ∈ revCols S, |negX Xs k - (negFamily Fz).bandHi p| ≤ CL.δ0 := fun k hk => by
    rw [near_neg]; exact hS _ (mem_revCols.1 hk)
  have hhat' : ∀ k : revCols S, |(fun k : revCols S => -Xh (revColEquiv S k)) k - negX Xs k.1| ≤ c * (negFamily Fz).step N / 4 := fun k => by
    have := hhat (revColEquiv S k)
    rw [abs_le] at this ⊢
    rw [negX_revColEquiv]
    show -(c * Fz.step N / 4) ≤ -Xh (revColEquiv S k) - -Xs (revColEquiv S k).1 ∧ -Xh (revColEquiv S k) - -Xs (revColEquiv S k).1 ≤ c * Fz.step N / 4
    constructor <;> linarith [this.1, this.2]
  have hR' := residual_gauge (Fz.jacobiMat p N) G R0 Xh r a
    (fun s k => softSeamDLo0 CL CR p (Xs k) N (r s : ℕ)) (fun s k => softSeamDLo1 CL CR p (Xs k) N (r s : ℕ))
    (fun s k => softSeamD CL CR p (negX Xs k.1) N ((r s : ℕ) : ℤ))
    (fun s k => softSeamD CL CR p (negX Xs k.1) N (((r s : ℕ) : ℤ) + 1))
    (fun s k => by
      show _ = gsg (r s).val * (gsg (r s).val * softSeamD CL CR p (-Xs (revColEquiv S k).1) N ((r s : ℕ) : ℤ))
      rw [← mul_assoc, gsg_sq, one_mul]; rfl)
    (fun s k => by
      show _ = -(gsg (r s).val) * (-(gsg (r s).val) * softSeamD CL CR p (-Xs (revColEquiv S k).1) N (((r s : ℕ) : ℤ) + 1))
      have h1 := gsg_sq (r s).val
      have : softSeamD CL CR p (negX Xs k.1) N (((r s : ℕ) : ℤ) + 1) =
          softSeamD CL CR p (-Xs (revColEquiv S k).1) N (((r s : ℕ) : ℤ) + 1) := rfl
      rw [this]
      linear_combination (-(softSeamD CL CR p (-Xs (revColEquiv S k).1) N (((r s : ℕ) : ℤ) + 1))) * h1) hR
  rw [← jacobiMat_neg] at hR'
  obtain ⟨h1, h2⟩ := H p hp N hN hs (negX Xs) (negU Um) hE.neg hX' (revCols S) hS' (fun k : revCols S => -Xh (revColEquiv S k)) hhat' σ r hr
    (gaugeCols G) (-gaugeCols R0) a hR' hCa hcs hCg
    (fun k => by
      have := hcol (revColEquiv S k)
      refine le_of_eq_of_le (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)) this
      rw [gaugeCols_apply]
      linear_combination (G i (revColEquiv S k) ^ 2) * gsg_sq i.val)
    (by rw [norm_neg, norm_gaugeCols, norm_gaugeCols]; exact hR0) ha
    (fun j hj k => by
      rw [near_neg] at hj
      have := hfar (Fin.rev j) hj (revColEquiv S k)
      show cs ≤ |-Xs (Fin.rev j) - -Xh (revColEquiv S k)|
      rw [show -Xs (Fin.rev j) - -Xh (revColEquiv S k) = -(Xs (Fin.rev j) - Xh (revColEquiv S k)) by ring, abs_neg]
      exact this) hsmall
  refine ⟨?_, ?_⟩
  · rw [norm_gaugeCols] at h1; exact h1
  · rw [gauge_offdiag] at h2
    have e := norm_submatrix_equiv (Umᵀ * G - matchDiag (Umᵀ * G)) Fin.revPerm (revColEquiv S)
    exact (le_of_eq e.symm).trans h2

end Inputs

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.residual_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.residual_gauge

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.softSeamLo_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.softSeamLo_inputs

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_softLo_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_softLo_of_charts

end FormalResearch.JacobiEigenvectors.TheoremB

end
