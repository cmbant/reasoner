module

public import Mathlib
public import FormalResearch.MatrixAnalysis.HilbertWeighted
public import FormalResearch.MatrixAnalysis.SeamResidualRect
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbResidual

/-!
# Paper J, Theorem B, `lem:thb-seams`: residuals with fixed-row seams (matrix level)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Lemma `lem:thb-seams` (`eq:thb-seam-res`,
`eq:thb-seam-mult`, `eq:thb-seam-weights`), with `lem:thb-hilbert` (`HilbertWeighted.lean`) and `lem:thb-residual`
(`ThbResidual.lean`) as inputs.  Claim class: **proved**.

## Statement formalised

`J U = U diag X` with `Uᵀ U = 1` (real), gaps `X_j - X_{j+1} ≥ c h`; a block `G : Matrix (Fin (N+1)) S ℝ` of columns
labelled by `S ⊆ Fin (N+1)`, `X̂ : S → ℝ` with `|X̂_k - X_k| ≤ c h/4`, and
`J G - G diag X̂ = R₀ + ∑_{s ∈ σ} seamMat (r s) (a s) (d0 s) (d1 s)` (`seamMat`: row `r` is `-a d_{r+1}`, row `r+1` is
`a d_r`), `‖R₀‖ ≤ C₀ h^{m+1}(1 + ‖G‖)`, `|a_s| ≤ C_a`, `‖d_r‖₂ + ‖d_{r+1}‖₂ ≤ C_d h^m`; the spectral indices split by a
predicate `near` (far `j`: `|X_j - X̂_k| ≥ c_*` for all `k ∈ S`).  `D = matchDiag (Uᵀ G)` is the rectangular matching
diagonal.

* `thb_seams_bulk` (bulk bounds `|U_{r,j}| + |U_{r+1,j}| ≤ C_U √h` for near `j`, `|d_{r,k}| + |d_{r+1,k}| ≤ C_D h^{m+1/2}`):
  `‖Uᵀ G - D‖ ≤ (c_f C₀/c) h^m (1 + ‖G‖) + #σ · C_a (2 C_U C_D C_{H,0}/c + C_d/c_*) h^m`.
* `thb_seams_soft` (the four soft bounds `eq:thb-seam-weights`, `p = 1 + i` or `1 + N - i` as `IsFwdOrRev p`):
  the same with `(C_{u2} C_{d1} + C_{u1} C_{d2}) C_{H,1/4}/c` in place of `2 C_U C_D C_{H,0}/c`.
* `thb_seams_absorb`: from `‖Uᵀ G - D‖ ≤ ε (1 + ‖G‖)`, `ε ≤ 1/2` and column norms `≤ C_g`: `‖G‖ ≤ 2 C_g + 1` and
  `‖Uᵀ G - D‖ ≤ ε (2 C_g + 2)`.
* `thb_seams_bulk_final`, `thb_seams_soft_final`: the two cases composed with absorption, `ε = K₁ h^m`, with `K₁` explicit
  (`c_f = thbCf`, `C_{H,β} = weightedConst β`, `c_f` an absolute constant of `ThbResidual`).
* `thb_seams_gauge`: `‖(G - U) e_k‖₂ ≤ δ` for all `k ∈ S` gives `‖G - U_S‖ ≤ ‖Uᵀ G - D‖ + δ` (`U_S` the columns `S` of `U`).

Proof: `Uᵀ G - D = K ⊙ Uᵀ R` (`offdiag_eq_resKR`, the rectangular Sylvester identity), `R₀` by the Schur multiplier
(`resKR_hadamard_norm_le`, via zero-padding to a square matrix and `thb_residual_multiplier`), each seam by splitting the rows
into far (Frobenius, `norm_far_seamTerm`) and near (diagonal multiples of the weighted kernel, `norm_near_term`); absorption.

## Differences from the paper

* Constants are explicit hypotheses, not "`C`": `C₀, C_a, C_d, c_*, C_U, C_D, C_{u1}, C_{u2}, C_{d1}, C_{d2}, C_g` (all `≥ 0`
  or `> 0` as appropriate); they enter the conclusion only through the displayed formulas and `Fintype.card σ` (number of
  seams), never through `N`, `h`, `m`-dependent quantities other than the explicit `h^m`.  "Sufficiently small `h`" is the
  hypothesis `K₁ h^m ≤ 1/2`.  The paper's "bounded column norms" is `C_g`.
* More general: `J` need not be symmetric and `m ≥ 1` is not used (only `J U = U diag X`, `Uᵀ U = 1`); the seam index
  type `σ` and the near predicate are arbitrary; the conclusions `‖Uᵀ G - D‖ ≤ ...` are also stated before absorption.
* The bulk and soft hypotheses are two theorems (the paper's "either ... or"); `lem:thb-hilbert` is used with
  `β = 0` (bulk) and `β = ±1/4` (soft).
* The paper's `U_Σ` is `U.submatrix id Subtype.val`; the final gauge statement is `thb_seams_gauge` (with
  `δ ≤ C h^m` it gives `‖G - U_S‖ ≤ K₁ h^m (2 C_g + 2) + δ`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix FormalResearch.MatrixAnalysis

namespace FormalResearch.JacobiEigenvectors.TheoremB

noncomputable section

variable {N : ℕ} {S : Finset (Fin (N + 1))}

/-! ### The Schur multiplier on a block of columns -/

/-- Zero-padding of a block of columns to a square matrix. -/
def padCols (W : Matrix (Fin (N + 1)) S ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k => if h : k ∈ S then W j ⟨k, h⟩ else 0

lemma padCols_eq_mul (W : Matrix (Fin (N + 1)) S ℝ) : padCols W = W * (coordEmb S)ᵀ := by
  ext j k
  simp only [padCols, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, coordEmb]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have : k ≠ (b : Fin (N + 1)) := fun e => hb (Subtype.ext e.symm)
      simp [this]
    · simp
  · simp only [hk, ↓reduceDIte]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    have : k ≠ (b : Fin (N + 1)) := fun e => hk (e ▸ b.2)
    simp [this]

lemma norm_padCols_le (W : Matrix (Fin (N + 1)) S ℝ) : ‖padCols W‖ ≤ ‖W‖ := by
  rw [padCols_eq_mul]
  have h1 : ‖(coordEmb S)ᵀ‖ = ‖coordEmb S‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc _ ≤ ‖W‖ * ‖(coordEmb S)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖W‖ * 1 := mul_le_mul_of_nonneg_left (h1 ▸ norm_coordEmb_le S) (norm_nonneg _)
    _ = ‖W‖ := mul_one _

lemma norm_le_norm_padCols (W : Matrix (Fin (N + 1)) S ℝ) : ‖W‖ ≤ ‖padCols W‖ := by
  have : W = (padCols W).submatrix id (fun k : S => (k : Fin (N + 1))) := by
    ext j k; simp [padCols]
  conv_lhs => rw [this]
  exact norm_submatrix_le_of_injective _ _ _ Function.injective_id Subtype.val_injective

/-- Column energies on all of `Fin (N+1)`: `Y_k` on `S`, `X_k` elsewhere. -/
def extEnergy (X : Fin (N + 1) → ℝ) (Y : S → ℝ) : Fin (N + 1) → ℝ :=
  fun k => if h : k ∈ S then Y ⟨k, h⟩ else X k

lemma extEnergy_apply (X : Fin (N + 1) → ℝ) (Y : S → ℝ) (k : S) : extEnergy X Y k = Y k := by
  simp [extEnergy]

lemma extEnergy_close {X : Fin (N + 1) → ℝ} {Y : S → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hhat : ∀ k : S, |Y k - X k| ≤ γ / 4) : ∀ k, |extEnergy X Y k - X k| ≤ γ / 4 := fun k => by
  by_cases hk : k ∈ S
  · have := hhat ⟨k, hk⟩
    simpa [extEnergy, hk] using this
  · simp [extEnergy, hk]; positivity

/-- **The multiplier bound for a block of columns**: `‖K ⊙ W‖ ≤ (c_f/γ) ‖W‖` for `K_{jk} = (X_j - Y_k)⁻¹`, `K_{kk} = 0`,
from `|X_j - X_k| ≥ γ` and `|Y_k - X_k| ≤ γ/4`. -/
theorem resKR_hadamard_norm_le {X : Fin (N + 1) → ℝ} {Y : S → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|) (hhat : ∀ k : S, |Y k - X k| ≤ γ / 4)
    (W : Matrix (Fin (N + 1)) S ℝ) : ‖resKR X Y ⊙ W‖ ≤ thbCf / γ * ‖W‖ := by
  have hhat' := extEnergy_close hγ.le hhat
  have key : cplx (padCols (resKR X Y ⊙ W)) =
      Matrix.hadamard (resK X (extEnergy X Y)) (cplx (padCols W)) := by
    ext j k
    simp only [cplx, padCols, Matrix.map_apply, Matrix.of_apply, Matrix.hadamard, resK]
    by_cases hk : k ∈ S
    · by_cases hjk : j = k
      · simp [hk, hjk, resKR]
      · simp [hk, hjk, resKR, extEnergy]
    · simp [hk]
  calc ‖resKR X Y ⊙ W‖ ≤ ‖padCols (resKR X Y ⊙ W)‖ := norm_le_norm_padCols _
    _ = ‖Matrix.hadamard (resK X (extEnergy X Y)) (cplx (padCols W))‖ := by rw [← norm_cplx, key]
    _ ≤ thbCf / γ * ‖cplx (padCols W)‖ := thb_residual_multiplier hγ hgap hhat' _
    _ = thbCf / γ * ‖padCols W‖ := by rw [norm_cplx]
    _ ≤ thbCf / γ * ‖W‖ :=
        mul_le_mul_of_nonneg_left (norm_padCols_le W) (div_nonneg thbCf_nonneg hγ.le)

/-! ### Seams and the exact decomposition of the off-diagonal part -/

/-- A two-row seam at rows `r, r+1` (Paper J `lem:thb-seams`): row `r` is `-a d_{r+1}`, row `r+1` is `a d_r`,
all other rows vanish; `d0 = d_r`, `d1 = d_{r+1}` are the row vectors indexed by the columns. -/
def seamMat {ι : Type*} (r : Fin N) (a : ℝ) (d0 d1 : ι → ℝ) : Matrix (Fin (N + 1)) ι ℝ :=
  Matrix.of fun i k => (if i = r.castSucc then -a * d1 k else 0) + (if i = r.succ then a * d0 k else 0)

lemma transpose_mul_seamMat {ι : Type*} [Fintype ι] (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : Fin N)
    (a : ℝ) (d0 d1 : ι → ℝ) (j : Fin (N + 1)) (k : ι) :
    (Uᵀ * seamMat r a d0 d1) j k = a * (U r.succ j * d0 k - U r.castSucc j * d1 k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, seamMat, Matrix.of_apply, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The off-diagonal entries `K_{jk} (Uᵀ seam)_{jk}` of one seam. -/
def seamTerm (X : Fin (N + 1) → ℝ) (Xh : S → ℝ) (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : Fin N) (a : ℝ)
    (d0 d1 : S → ℝ) : Matrix (Fin (N + 1)) S ℝ :=
  Matrix.of fun j k => resKR X Xh j k * (a * (U r.succ j * d0 k - U r.castSucc j * d1 k))

lemma gap_sep {X : Fin (N + 1) → ℝ} {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) :
    ∀ j k, j ≠ k → c * h ≤ |X j - X k| := fun j k hjk => by
  have h1 := fin_gap_separation X hc hh hX j k
  have h2 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
    have hne : (j : ℕ) ≠ (k : ℕ) := fun e => hjk (Fin.ext e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith only [this])]; linarith only [this]
    · have : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith only [this])]; linarith only [this]
  have hch : 0 < c * h := mul_pos hc hh
  nlinarith only [h1, h2, hch]

lemma ne_of_sep {X : Fin (N + 1) → ℝ} {Xh : S → ℝ} {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hgap : ∀ j k, j ≠ k → c * h ≤ |X j - X k|) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4) :
    ∀ (j : Fin (N + 1)) (k : S), j ≠ (k : Fin (N + 1)) → c * h / 2 ≤ |X j - Xh k| := fun j k hjk => by
  have h1 := abs_sub_le (X j) (Xh k) (X k)
  have h2 := hgap j k hjk
  have h3 := hhat k
  linarith only [h1, h2, h3, mul_pos hc hh]

section Seams

variable {σ : Type*} [Fintype σ]

/-- **Exact decomposition.** If `J U = U diag X`, `Uᵀ U = 1` and `J G - G diag X̂ = R₀ + ∑ seams`, then
`Uᵀ G - D = K ⊙ Uᵀ R₀ + ∑_s K ⊙ (Uᵀ seam_s)`. -/
lemma offdiag_decomp {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Xh : S → ℝ}
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (hgap : ∀ j k, j ≠ k → c * h ≤ |X j - X k|) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s)) :
    Uᵀ * G - matchDiag (Uᵀ * G) =
      resKR X Xh ⊙ (Uᵀ * R0) + ∑ s, seamTerm X Xh U (r s) (a s) (d0 s) (d1 s) := by
  have hsep : ∀ (j : Fin (N + 1)) (k : S), j ≠ (k : Fin (N + 1)) → X j ≠ Xh k := fun j k hjk e => by
    have := ne_of_sep hc hh hgap hhat j k hjk
    rw [e, sub_self, abs_zero] at this
    linarith only [this, mul_pos hc hh]
  rw [offdiag_eq_resKR hU hJ G hsep, hR]
  ext j k
  simp only [Matrix.hadamard, Matrix.mul_add, Matrix.add_apply, Matrix.mul_sum, Matrix.sum_apply,
    transpose_mul_seamMat, seamTerm, Matrix.of_apply, mul_add, Finset.mul_sum]

/-- Keep the rows satisfying `P`, zero the others. -/
def maskRows (P : Fin (N + 1) → Prop) [DecidablePred P] (A : Matrix (Fin (N + 1)) S ℝ) :
    Matrix (Fin (N + 1)) S ℝ :=
  Matrix.of fun j k => if P j then A j k else 0

lemma norm_le_maskRows (P : Fin (N + 1) → Prop) [DecidablePred P] (A : Matrix (Fin (N + 1)) S ℝ) :
    ‖A‖ ≤ ‖maskRows P A‖ + ‖maskRows (fun j => ¬ P j) A‖ := by
  have : A = maskRows P A + maskRows (fun j => ¬ P j) A := by
    ext j k
    by_cases hj : P j <;> simp [maskRows, hj]
  conv_lhs => rw [this]
  exact norm_add_le _ _

/-- **Far energies** (Frobenius estimate): if `|X_j - X̂_k| ≥ c_*` for all far rows `j` and all `k ∈ S`, the far rows of
a seam term have norm at most `|a| (‖d_r‖₂ + ‖d_{r+1}‖₂)/c_*`. -/
lemma norm_far_seamTerm {X : Fin (N + 1) → ℝ} {Xh : S → ℝ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : Uᵀ * U = 1) (near : Fin (N + 1) → Prop) [DecidablePred near] {cs : ℝ} (hcs : 0 < cs)
    (hfar : ∀ j, ¬ near j → ∀ k : S, cs ≤ |X j - Xh k|) (r : Fin N) (a : ℝ) (d0 d1 : S → ℝ) :
    ‖maskRows (fun j => ¬ near j) (seamTerm X Xh U r a d0 d1)‖ ≤
      |a| * (√(∑ k, d0 k ^ 2) + √(∑ k, d1 k ^ 2)) / cs := by
  set Kf : Matrix (Fin (N + 1)) S ℝ := maskRows (fun j => ¬ near j) (resKR X Xh) with hKf
  have hK : ∀ j k, |Kf j k| ≤ 1 / cs := fun j k => by
    simp only [hKf, maskRows, Matrix.of_apply]
    by_cases hj : near j
    · simp [hj]; positivity
    · simp only [hj, not_false_eq_true, ite_true, resKR, Matrix.of_apply]
      by_cases hjk : j = (k : Fin (N + 1))
      · simp [hjk]; positivity
      · simp only [hjk, ite_false, abs_inv]
        rw [one_div]
        exact inv_anti₀ hcs (hfar j hj k)
  have hrow : ∀ i, √(∑ j, (a * U i j) ^ 2) = |a| := fun i => by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, sum_sq_row_orthogonal hU i, mul_one, Real.sqrt_sq_eq_abs]
  have e : maskRows (fun j => ¬ near j) (seamTerm X Xh U r a d0 d1) =
      (Matrix.of fun j k => Kf j k * (a * U r.succ j) * d0 k) -
      (Matrix.of fun j k => Kf j k * (a * U r.castSucc j) * d1 k) := by
    ext j k
    by_cases hj : near j
    · simp [maskRows, seamTerm, hKf, hj]
    · simp [maskRows, seamTerm, hKf, hj]; ring
  rw [e]
  have h1 := norm_rankOne_le Kf (by positivity) hK (fun j => a * U r.succ j) d0
  have h2 := norm_rankOne_le Kf (by positivity) hK (fun j => a * U r.castSucc j) d1
  rw [hrow] at h1 h2
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 1 / cs * |a| * √(∑ k, d0 k ^ 2) + 1 / cs * |a| * √(∑ k, d1 k ^ 2) := add_le_add h1 h2
    _ = _ := by ring

/-- **Near energies, weighted form.**  Let `v > 0` be a weight vector with
`‖diag(v) K diag(v)⁻¹‖ ≤ B` for the kernel `K_{jk} = h/(X_j - X̂_k)` (`j ≠ k`) of `perturbedGapKernel`, and `η₁ η₂ = h`.
If `|u_j| ≤ A_u η₁ v_j` (near `j`) and `|d_k| ≤ A_d e η₂ / v_k`, then the near rows of `(K_{jk} u_j d_k)` (with
`K_{jk} = (X_j - X̂_k)⁻¹`) have norm at most `A_u A_d B e`: the matrix equals `e · diag(α) (diag(v) K diag(v)⁻¹) diag(β)`
with `|α| ≤ A_u`, `|β| ≤ A_d`. -/
lemma norm_near_term {X : Fin (N + 1) → ℝ} {Xh : S → ℝ} (near : Fin (N + 1) → Prop) [DecidablePred near]
    {h : ℝ} (v : Fin (N + 1) → ℝ) (hv : ∀ j, 0 < v j) {B Au Ad e η1 η2 : ℝ} (he : 0 < e)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hηh : η1 * η2 = h)
    (hB : ‖diagonal v * perturbedGapKernel X (extEnergy X Xh) h * diagonal (fun k => (v k)⁻¹)‖ ≤ B)
    (hAu : 0 ≤ Au) (hAd : 0 ≤ Ad) (u : Fin (N + 1) → ℝ) (d : S → ℝ)
    (hu : ∀ j, near j → |u j| ≤ Au * (η1 * v j)) (hd : ∀ k : S, |d k| ≤ Ad * (e * η2 / v (k : Fin (N + 1)))) :
    ‖maskRows near (Matrix.of fun j k => resKR X Xh j k * (u j * d k))‖ ≤ Au * Ad * B * e := by
  set Kf := perturbedGapKernel X (extEnergy X Xh) h with hKf
  set α : Fin (N + 1) → ℝ := fun j => if near j then u j / (η1 * v j) else 0 with hα
  set β : S → ℝ := fun k => d k * v (k : Fin (N + 1)) / (e * η2) with hβ
  set Ks : Matrix (Fin (N + 1)) S ℝ :=
    (diagonal v * Kf * diagonal (fun k => (v k)⁻¹)).submatrix id (fun k : S => (k : Fin (N + 1))) with hKs
  have hmat : maskRows near (Matrix.of fun j k => resKR X Xh j k * (u j * d k)) =
      e • (diagonal α * Ks * diagonal β) := by
    ext j k
    have hvj := hv j
    have hvk := hv (k : Fin (N + 1))
    simp only [maskRows, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hKs,
      Matrix.submatrix_apply, id, hKf, perturbedGapKernel, resKR, hα, hβ, smul_eq_mul,
      extEnergy_apply]
    by_cases hjk : j = (k : Fin (N + 1))
    · simp [hjk]
    · by_cases hj : near j
      · simp only [hj, hjk, ite_true, ite_false]
        rcases eq_or_ne (X j - Xh k) 0 with h0 | h0
        · simp [h0]
        · have hη : η1 * η2 = h := hηh
          rw [← hη]
          field_simp
      · simp [hj]
  have hα' : ∀ j, |α j| ≤ Au := fun j => by
    simp only [hα]
    by_cases hj : near j
    · simp only [hj, ite_true]
      rw [abs_div, abs_of_pos (mul_pos hη1 (hv j)), div_le_iff₀ (mul_pos hη1 (hv j))]
      exact hu j hj
    · simp [hj, hAu]
  have hβ' : ∀ k, |β k| ≤ Ad := fun k => by
    simp only [hβ]
    have hvk := hv (k : Fin (N + 1))
    have hee : 0 < e * η2 := mul_pos he hη2
    rw [abs_div, abs_of_pos hee, div_le_iff₀ hee, abs_mul, abs_of_pos hvk]
    have := hd k
    rw [mul_div_assoc', le_div_iff₀ hvk] at this
    calc _ ≤ Ad * (e * η2 / v k) * v k := mul_le_mul_of_nonneg_right (hd k) hvk.le
      _ = Ad * (e * η2) := by field_simp
  have hKs' : ‖Ks‖ ≤ B :=
    (norm_submatrix_le_of_injective _ _ _ Function.injective_id Subtype.val_injective).trans hB
  have hAd' : ‖(diagonal β : Matrix S S ℝ)‖ ≤ Ad := jop_norm_diagonal_le _ hAd hβ'
  have hAu' : ‖(diagonal α : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ ≤ Au := jop_norm_diagonal_le _ hAu hα'
  rw [hmat, norm_smul, Real.norm_of_nonneg he.le]
  calc e * ‖diagonal α * Ks * diagonal β‖ ≤ e * (Au * B * Ad) := by
        refine mul_le_mul_of_nonneg_left ((jop_norm_mul3_le _ _ _).trans ?_) he.le
        exact mul_le_mul (mul_le_mul hAu' hKs' (norm_nonneg _) hAu) hAd' (norm_nonneg _)
          (mul_nonneg hAu ((norm_nonneg _).trans hKs'))
    _ = Au * Ad * B * e := by ring

/-- **Bulk seam, near rows.**  With `|U_{r,j}| + |U_{r+1,j}| ≤ C_U √h` (near `j`) and
`|d_{r,k}| + |d_{r+1,k}| ≤ C_D h^m √h`, the near rows of a seam term have norm at most
`2 |a| C_U C_D (C_0/c) h^m`, `C_0 = weightedConst 0` (unweighted `lem:thb-hilbert`). -/
lemma near_seam_bulk {X : Fin (N + 1) → ℝ} {Xh : S → ℝ} {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (near : Fin (N + 1) → Prop) [DecidablePred near] {CU CD : ℝ} (hCU : 0 ≤ CU) (hCD : 0 ≤ CD)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : Fin N) (a : ℝ) (d0 d1 : S → ℝ)
    (hu : ∀ j, near j → |U r.castSucc j| + |U r.succ j| ≤ CU * √h)
    (hd : ∀ k, |d0 k| + |d1 k| ≤ CD * (h ^ m * √h)) :
    ‖maskRows near (seamTerm X Xh U r a d0 d1)‖ ≤ |a| * (2 * CU * CD * (weightedConst 0 / c) * h ^ m) := by
  have hB : ‖diagonal (fun _ : Fin (N + 1) => (1 : ℝ)) * perturbedGapKernel X (extEnergy X Xh) h *
      diagonal (fun _ : Fin (N + 1) => ((1 : ℝ))⁻¹)‖ ≤ weightedConst 0 / c := by
    simpa using perturbed_inverse_gap_norm X (extEnergy X Xh) hc hh hX (extEnergy_close (mul_pos hc hh).le hhat)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < h ^ m := pow_pos hh m
  have hηh : √h * √h = h := Real.mul_self_sqrt hh.le
  have key : ∀ (u : Fin (N + 1) → ℝ) (d : S → ℝ), (∀ j, near j → |u j| ≤ CU * √h) → (∀ k, |d k| ≤ CD * (h ^ m * √h)) →
      ‖maskRows near (Matrix.of fun j k => resKR X Xh j k * (u j * d k))‖ ≤ CU * CD * (weightedConst 0 / c) * h ^ m :=
    fun u d hu' hd' => norm_near_term near (fun _ => 1) (fun _ => one_pos) he hs hs hηh hB hCU hCD u d
      (fun j hj => by simpa using hu' j hj) (fun k => by simpa using hd' k)
  have hA := key (fun j => U r.succ j) d0 (fun j hj => by linarith only [hu j hj, abs_nonneg (U r.castSucc j)])
    (fun k => by linarith only [hd k, abs_nonneg (d1 k)])
  have hB' := key (fun j => U r.castSucc j) d1 (fun j hj => by linarith only [hu j hj, abs_nonneg (U r.succ j)])
    (fun k => by linarith only [hd k, abs_nonneg (d0 k)])
  have e : maskRows near (seamTerm X Xh U r a d0 d1) =
      a • (maskRows near (Matrix.of fun j k => resKR X Xh j k * (U r.succ j * d0 k)) -
        maskRows near (Matrix.of fun j k => resKR X Xh j k * (U r.castSucc j * d1 k))) := by
    ext j k
    by_cases hj : near j
    · simp [maskRows, seamTerm, hj]; ring
    · simp [maskRows, hj]
  rw [e, norm_smul, Real.norm_eq_abs]
  calc |a| * ‖_ - _‖ ≤ |a| * (CU * CD * (weightedConst 0 / c) * h ^ m + CU * CD * (weightedConst 0 / c) * h ^ m) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hA hB')) (abs_nonneg _)
    _ = _ := by ring

/-- **Soft seam, near rows** (`eq:thb-seam-weights`): the numerator `U_{r+1,j} d_{r,k} - U_{r,j} d_{r+1,k}` is rewritten as
`(U_{r+1,j} - U_{r,j}) d_{r,k} - U_{r,j} (d_{r+1,k} - d_{r,k})`; the two terms are bounded diagonal multiples of
`h^m diag(p^{1/4}) K diag(p^{-1/4})` and of `h^m diag(p^{-1/4}) K diag(p^{1/4})`, whose norms are at most
`weightedConst (1/4) / c` (`weighted_inverse_gap_norm`, `β = ±1/4`). -/
lemma near_seam_soft {X : Fin (N + 1) → ℝ} {Xh : S → ℝ} {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (near : Fin (N + 1) → Prop) [DecidablePred near] {p : Fin (N + 1) → ℕ} (hp : IsFwdOrRev p)
    {Cu1 Cu2 Cd1 Cd2 : ℝ} (hCu1 : 0 ≤ Cu1) (hCu2 : 0 ≤ Cu2) (hCd1 : 0 ≤ Cd1) (hCd2 : 0 ≤ Cd2)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : Fin N) (a : ℝ) (d0 d1 : S → ℝ)
    (hd1 : ∀ k : S, |d0 k| + |d1 k| ≤ Cd1 * (h ^ m * h ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (-(1 / 4 : ℝ))))
    (hd2 : ∀ k : S, |d1 k - d0 k| ≤ Cd2 * (h ^ m * h ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)))
    (hu1 : ∀ j, near j → |U r.castSucc j| + |U r.succ j| ≤ Cu1 * (h ^ (1 / 4 : ℝ) * (p j : ℝ) ^ (-(1 / 4 : ℝ))))
    (hu2 : ∀ j, near j → |U r.succ j - U r.castSucc j| ≤ Cu2 * (h ^ (3 / 4 : ℝ) * (p j : ℝ) ^ (1 / 4 : ℝ))) :
    ‖maskRows near (seamTerm X Xh U r a d0 d1)‖ ≤
      |a| * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) * h ^ m) := by
  have hX' := extEnergy_close (mul_pos hc hh).le hhat
  have hp0 : ∀ j, 0 < (p j : ℝ) := fun j => by exact_mod_cast hp.one_le j
  have he : 0 < h ^ m := pow_pos hh m
  have h14 : 0 < h ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hh _
  have h34 : 0 < h ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hh _
  have hηh : h ^ (3 / 4 : ℝ) * h ^ (1 / 4 : ℝ) = h := by
    rw [← Real.rpow_add hh]; norm_num
  have hηh' : h ^ (1 / 4 : ℝ) * h ^ (3 / 4 : ℝ) = h := by rw [mul_comm]; exact hηh
  have hB1 := weighted_inverse_gap_norm X (extEnergy X Xh) hc hh (β := 1 / 4) (by norm_num) hX hX' hp
  have hB2 := weighted_inverse_gap_norm X (extEnergy X Xh) hc hh (β := -(1 / 4)) (by norm_num) hX hX' hp
  have hW : weightedConst (-(1 / 4)) = weightedConst (1 / 4) := by simp only [weightedConst, neg_sq]
  rw [hW] at hB2
  have hneg : ∀ j, (p j : ℝ) ^ (-(1 / 4 : ℝ)) = ((p j : ℝ) ^ (1 / 4 : ℝ))⁻¹ := fun j =>
    Real.rpow_neg (hp0 j).le _
  have hA := norm_near_term near (X := X) (Xh := Xh) (fun j => (p j : ℝ) ^ (1 / 4 : ℝ))
    (fun j => Real.rpow_pos_of_pos (hp0 j) _) he h34 h14 hηh hB1 hCu2 hCd1
    (fun j => U r.succ j - U r.castSucc j) d0 (fun j hj => hu2 j hj)
    (fun k => by
      have := hd1 k
      rw [hneg, ← mul_assoc, ← div_eq_mul_inv, mul_div_assoc] at this
      linarith only [this, abs_nonneg (d1 k)])
  have hB' := norm_near_term near (X := X) (Xh := Xh) (fun j => (p j : ℝ) ^ (-(1 / 4 : ℝ)))
    (fun j => Real.rpow_pos_of_pos (hp0 j) _) he h14 h34 hηh' hB2 hCu1 hCd2
    (fun j => U r.castSucc j) (fun k => d1 k - d0 k)
    (fun j hj => by simpa using (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hu1 j hj)))
    (fun k => by
      simp only [hneg, div_inv_eq_mul]
      simpa [mul_assoc] using hd2 k)
  have e : maskRows near (seamTerm X Xh U r a d0 d1) =
      a • (maskRows near (Matrix.of fun j k => resKR X Xh j k * ((U r.succ j - U r.castSucc j) * d0 k)) -
        maskRows near (Matrix.of fun j k => resKR X Xh j k * (U r.castSucc j * (d1 k - d0 k)))) := by
    ext j k
    by_cases hj : near j
    · simp [maskRows, seamTerm, hj]; ring
    · simp [maskRows, hj]
  rw [e, norm_smul, Real.norm_eq_abs]
  calc |a| * ‖_ - _‖ ≤ |a| * (Cu2 * Cd1 * (weightedConst (1 / 4) / c) * h ^ m +
        Cu1 * Cd2 * (weightedConst (1 / 4) / c) * h ^ m) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hA hB')) (abs_nonneg _)
    _ = _ := by ring

/-- **Core estimate** (all constants explicit).  Under the standing hypotheses of `lem:thb-seams`, with `R₀` bounded by
`C₀ h^{m+1}(1 + ‖G‖)`, seams bounded by `|a_s| ≤ C_a`, `‖d_r‖₂ + ‖d_{r+1}‖₂ ≤ C_d h^m`, far energies at distance `c_*`,
and a bound `T` on the near rows of each seam term:
`‖Uᵀ G - D‖ ≤ (c_f C₀/c) h^m (1 + ‖G‖) + #seams · (T + C_a C_d h^m / c_*)`. -/
theorem seams_core {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Xh : S → ℝ}
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ) (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s))
    {C0 Ca Cd cs T : ℝ} (hCa : 0 ≤ Ca) (hcs : 0 < cs)
    (hR0 : ‖R0‖ ≤ C0 * h ^ (m + 1) * (1 + ‖G‖))
    (ha : ∀ s, |a s| ≤ Ca) (hd : ∀ s, √(∑ k, d0 s k ^ 2) + √(∑ k, d1 s k ^ 2) ≤ Cd * h ^ m)
    (near : Fin (N + 1) → Prop) [DecidablePred near]
    (hfar : ∀ j, ¬ near j → ∀ k : S, cs ≤ |X j - Xh k|)
    (hnear : ∀ s, ‖maskRows near (seamTerm X Xh U (r s) (a s) (d0 s) (d1 s))‖ ≤ T) :
    ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤
      thbCf * C0 / c * h ^ m * (1 + ‖G‖) + Fintype.card σ * (T + Ca * Cd * h ^ m / cs) := by
  have hgap := gap_sep hc hh hX
  rw [offdiag_decomp hc hh hU hJ hgap hhat G R0 r a d0 d1 hR]
  have hch : 0 < c * h := mul_pos hc hh
  have hRm : ‖resKR X Xh ⊙ (Uᵀ * R0)‖ ≤ thbCf * C0 / c * h ^ m * (1 + ‖G‖) := by
    refine (resKR_hadamard_norm_le hch hgap hhat _).trans ?_
    have h1 : ‖Uᵀ * R0‖ ≤ ‖R0‖ := by
      calc _ ≤ ‖Uᵀ‖ * ‖R0‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖R0‖ := by rw [norm_orthogonal_transpose hU, one_mul]
    calc thbCf / (c * h) * ‖Uᵀ * R0‖ ≤ thbCf / (c * h) * (C0 * h ^ (m + 1) * (1 + ‖G‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans hR0) (div_nonneg thbCf_nonneg hch.le)
      _ = thbCf * C0 / c * h ^ m * (1 + ‖G‖) := by
          rw [pow_succ]; field_simp
  have hseam : ∀ s, ‖seamTerm X Xh U (r s) (a s) (d0 s) (d1 s)‖ ≤ T + Ca * Cd * h ^ m / cs := fun s => by
    refine (norm_le_maskRows near _).trans (add_le_add (hnear s) ((norm_far_seamTerm hU near hcs hfar _ _ _ _).trans ?_))
    calc |a s| * (√(∑ k, d0 s k ^ 2) + √(∑ k, d1 s k ^ 2)) / cs ≤ Ca * (Cd * h ^ m) / cs := by
          exact div_le_div_of_nonneg_right (mul_le_mul (ha s) (hd s)
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hCa) hcs.le
      _ = Ca * Cd * h ^ m / cs := by ring
  calc _ ≤ ‖resKR X Xh ⊙ (Uᵀ * R0)‖ + ‖∑ s, seamTerm X Xh U (r s) (a s) (d0 s) (d1 s)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hRm ((norm_sum_le _ _).trans ?_)
  calc ∑ s, ‖seamTerm X Xh U (r s) (a s) (d0 s) (d1 s)‖ ≤ ∑ _s : σ, (T + Ca * Cd * h ^ m / cs) :=
        Finset.sum_le_sum fun s _ => hseam s
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma weightedConst_nonneg {β : ℝ} (hβ : |β| < 1 / 2) : 0 ≤ weightedConst β := by
  have h1 : 0 < 1 / 4 - β ^ 2 := by
    have := sq_abs β
    nlinarith only [hβ, abs_nonneg β, this]
  unfold weightedConst
  have := Real.pi_pos
  positivity

lemma le_mul_one_add_of_two_term {x g A B : ℝ} (hB : 0 ≤ B) (hg : 0 ≤ g)
    (hx : x ≤ A * (1 + g) + B) : x ≤ (A + B) * (1 + g) := by
  nlinarith only [hx, mul_nonneg hB hg]

/-- **`lem:thb-seams`, bulk case: the off-diagonal estimate.**  `J U = U diag X`, `Uᵀ U = 1`, gaps `X_j - X_{j+1} ≥ c h`,
`|X̂_k - X_k| ≤ c h/4` on `S`, `J G - G diag X̂ = R₀ + ∑_s seam_s` with `‖R₀‖ ≤ C₀ h^{m+1}(1 + ‖G‖)`,
`|a_s| ≤ C_a`, `‖d_{r}‖₂ + ‖d_{r+1}‖₂ ≤ C_d h^m`, far energies at distance `c_*`, and the bulk bounds
`|U_{r,j}| + |U_{r+1,j}| ≤ C_U √h` (near `j`), `|d_{r,k}| + |d_{r+1,k}| ≤ C_D h^{m+1/2}`. Then
`‖Uᵀ G - D‖ ≤ (c_f C₀/c) h^m (1 + ‖G‖) + #seams · C_a (2 C_U C_D C_{H,0}/c + C_d/c_*) h^m`, with `C_{H,0} = weightedConst 0`
and `c_f = thbCf`. -/
theorem thb_seams_bulk {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Xh : S → ℝ}
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ) (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s))
    {C0 Ca Cd cs CU CD : ℝ} (hCa : 0 ≤ Ca) (hCU : 0 ≤ CU) (hCD : 0 ≤ CD) (hcs : 0 < cs)
    (hR0 : ‖R0‖ ≤ C0 * h ^ (m + 1) * (1 + ‖G‖))
    (ha : ∀ s, |a s| ≤ Ca) (hd : ∀ s, √(∑ k, d0 s k ^ 2) + √(∑ k, d1 s k ^ 2) ≤ Cd * h ^ m)
    (near : Fin (N + 1) → Prop) [DecidablePred near]
    (hfar : ∀ j, ¬ near j → ∀ k : S, cs ≤ |X j - Xh k|)
    (hu : ∀ s j, near j → |U (r s).castSucc j| + |U (r s).succ j| ≤ CU * √h)
    (hd' : ∀ s k, |d0 s k| + |d1 s k| ≤ CD * (h ^ m * √h)) :
    ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤ thbCf * C0 / c * h ^ m * (1 + ‖G‖) +
      Fintype.card σ * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs)) * h ^ m := by
  have hW : 0 ≤ weightedConst 0 / c := div_nonneg (weightedConst_nonneg (by norm_num)) hc.le
  have hT : ∀ s, ‖maskRows near (seamTerm X Xh U (r s) (a s) (d0 s) (d1 s))‖ ≤
      Ca * (2 * CU * CD * (weightedConst 0 / c) * h ^ m) := fun s =>
    (near_seam_bulk hc hh m hX hhat near hCU hCD U (r s) (a s) (d0 s) (d1 s) (hu s) (hd' s)).trans
      (mul_le_mul_of_nonneg_right (ha s) (by positivity))
  refine (seams_core hc hh m hU hJ hX hhat G R0 r a d0 d1 hR hCa hcs hR0 ha hd near hfar hT).trans (le_of_eq ?_)
  ring

/-- **`lem:thb-seams`, soft case: the off-diagonal estimate** (`eq:thb-seam-weights`, weights `p_i = 1 + i` or `1 + N - i`,
that is `IsFwdOrRev p`).  Same hypotheses as `thb_seams_bulk` with the soft bounds in place of the bulk bounds; conclusion
`‖Uᵀ G - D‖ ≤ (c_f C₀/c) h^m (1 + ‖G‖) + #seams · C_a ((C_{u2} C_{d1} + C_{u1} C_{d2}) C_{H,1/4}/c + C_d/c_*) h^m`,
`C_{H,1/4} = weightedConst (1/4)`. -/
theorem thb_seams_soft {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Xh : S → ℝ}
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ) (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s))
    {C0 Ca Cd cs Cu1 Cu2 Cd1 Cd2 : ℝ} (hCa : 0 ≤ Ca) (hCu1 : 0 ≤ Cu1) (hCu2 : 0 ≤ Cu2) (hCd1 : 0 ≤ Cd1)
    (hCd2 : 0 ≤ Cd2) (hcs : 0 < cs)
    (hR0 : ‖R0‖ ≤ C0 * h ^ (m + 1) * (1 + ‖G‖))
    (ha : ∀ s, |a s| ≤ Ca) (hd : ∀ s, √(∑ k, d0 s k ^ 2) + √(∑ k, d1 s k ^ 2) ≤ Cd * h ^ m)
    (near : Fin (N + 1) → Prop) [DecidablePred near]
    (hfar : ∀ j, ¬ near j → ∀ k : S, cs ≤ |X j - Xh k|)
    {p : Fin (N + 1) → ℕ} (hp : IsFwdOrRev p)
    (hd1 : ∀ s, ∀ k : S, |d0 s k| + |d1 s k| ≤ Cd1 * (h ^ m * h ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (-(1 / 4 : ℝ))))
    (hd2 : ∀ s, ∀ k : S, |d1 s k - d0 s k| ≤ Cd2 * (h ^ m * h ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)))
    (hu1 : ∀ s j, near j → |U (r s).castSucc j| + |U (r s).succ j| ≤
      Cu1 * (h ^ (1 / 4 : ℝ) * (p j : ℝ) ^ (-(1 / 4 : ℝ))))
    (hu2 : ∀ s j, near j → |U (r s).succ j - U (r s).castSucc j| ≤
      Cu2 * (h ^ (3 / 4 : ℝ) * (p j : ℝ) ^ (1 / 4 : ℝ))) :
    ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤ thbCf * C0 / c * h ^ m * (1 + ‖G‖) +
      Fintype.card σ * (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs)) * h ^ m := by
  have hW : 0 ≤ weightedConst (1 / 4) / c := div_nonneg (weightedConst_nonneg (by norm_num)) hc.le
  have hT : ∀ s, ‖maskRows near (seamTerm X Xh U (r s) (a s) (d0 s) (d1 s))‖ ≤
      Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) * h ^ m) := fun s =>
    (near_seam_soft hc hh m hX hhat near hp hCu1 hCu2 hCd1 hCd2 U (r s) (a s) (d0 s) (d1 s) (hd1 s) (hd2 s)
      (hu1 s) (hu2 s)).trans (mul_le_mul_of_nonneg_right (ha s) (by positivity))
  refine (seams_core hc hh m hU hJ hX hhat G R0 r a d0 d1 hR hCa hcs hR0 ha hd near hfar hT).trans (le_of_eq ?_)
  ring

/-! ### Absorption and the prescribed gauge -/

lemma norm_orth_mul_le {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hU : Uᵀ * U = 1)
    (W : Matrix (Fin (N + 1)) S ℝ) : ‖U * W‖ ≤ ‖W‖ :=
  (Matrix.l2_opNorm_mul U W).trans (by rw [norm_orthogonal_eq_one hU, one_mul])

/-- Cauchy--Schwarz against a column of an orthogonal matrix: `((Uᵀ g)_j)² ≤ ∑_i g_i²`. -/
lemma sq_transpose_mul_le {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hU : Uᵀ * U = 1) (g : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : (∑ i, U i j * g i) ^ 2 ≤ ∑ i, g i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => U i j) g
  rwa [sum_sq_col_orthogonal hU j, one_mul] at this

lemma abs_transpose_mul_le {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {δ : ℝ} (hU : Uᵀ * U = 1) (hδ : 0 ≤ δ)
    (g : Fin (N + 1) → ℝ) (hg : √(∑ i, g i ^ 2) ≤ δ) (j : Fin (N + 1)) : |∑ i, U i j * g i| ≤ δ := by
  refine abs_le_of_sq_le_sq ((sq_transpose_mul_le hU g j).trans ?_) hδ
  exact (Real.sqrt_le_left hδ).1 hg

lemma matchDiag_sub_coordEmb (V : Matrix (Fin (N + 1)) S ℝ) :
    matchDiag V - coordEmb S = diagEmb S (fun j => if h : j ∈ S then V j ⟨j, h⟩ - 1 else 0) := by
  ext j k
  simp only [matchDiag, coordEmb, diagEmb, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_mul]
  by_cases hjk : j = (k : Fin (N + 1))
  · subst hjk
    simp
  · simp [hjk]

/-- **Absorption** (`lem:thb-seams`, last step).  If every column of `G` has norm at most `C_g`,
`‖Uᵀ G - D‖ ≤ ε (1 + ‖G‖)` and `ε ≤ 1/2`, then `‖G‖ ≤ 2 C_g + 1` and `‖Uᵀ G - D‖ ≤ ε (2 C_g + 2)`.
(`ε = K₁ h^m` below.) -/
theorem thb_seams_absorb {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hU : Uᵀ * U = 1)
    (G : Matrix (Fin (N + 1)) S ℝ) {Cg ε : ℝ} (hCg : 0 ≤ Cg) (hcol : ∀ k : S, √(∑ i, G i k ^ 2) ≤ Cg)
    (hVD : ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤ ε * (1 + ‖G‖)) (hε : ε ≤ 1 / 2) :
    ‖G‖ ≤ 2 * Cg + 1 ∧ ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤ ε * (2 * Cg + 2) := by
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have := (norm_nonneg (Uᵀ * G - matchDiag (Uᵀ * G))).trans hVD
    nlinarith only [this, norm_nonneg G, not_le.1 hneg]
  have hD : ‖matchDiag (Uᵀ * G)‖ ≤ Cg := by
    rw [matchDiag_eq_diagEmb]
    refine norm_diagEmb_le S hCg fun j => ?_
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte]
      have := abs_transpose_mul_le hU hCg (fun i => G i ⟨j, hj⟩) (hcol ⟨j, hj⟩) j
      simpa [Matrix.mul_apply] using this
    · simp [hj, hCg]
  have hGV : ‖G‖ ≤ ‖Uᵀ * G‖ := by
    have : G = U * (Uᵀ * G) := by
      rw [← Matrix.mul_assoc, mul_eq_one_comm.2 hU, Matrix.one_mul]
    conv_lhs => rw [this]
    calc _ ≤ ‖U‖ * ‖Uᵀ * G‖ := Matrix.l2_opNorm_mul _ _
      _ = _ := by rw [norm_orthogonal_eq_one hU, one_mul]
  have hV : ‖Uᵀ * G‖ ≤ Cg + ε * (1 + ‖G‖) := by
    calc _ = ‖matchDiag (Uᵀ * G) + (Uᵀ * G - matchDiag (Uᵀ * G))‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hD hVD)
  have hG : ‖G‖ ≤ 2 * Cg + 1 := by
    nlinarith only [hGV, hV, hε, hε0, norm_nonneg G]
  exact ⟨hG, hVD.trans (mul_le_mul_of_nonneg_left (by linarith only [hG]) hε0)⟩

/-- **Prescribed gauge** (`lem:thb-seams`, last sentence).  If `‖(G - U) e_k‖₂ ≤ δ` for every column `k ∈ S`, then
`‖G - U_S‖ ≤ ‖Uᵀ G - D‖ + δ`, where `U_S = U I_S` is the block of columns of `U`. -/
theorem thb_seams_gauge {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hU : Uᵀ * U = 1)
    (G : Matrix (Fin (N + 1)) S ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcol : ∀ k : S, √(∑ i, (G i k - U i k) ^ 2) ≤ δ) :
    ‖G - U.submatrix id (fun k : S => (k : Fin (N + 1)))‖ ≤ ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ + δ := by
  have hUS : U * coordEmb S = U.submatrix id (fun k : S => (k : Fin (N + 1))) := by
    ext j k; simp [Matrix.mul_apply, coordEmb]
  have hGe : G - U.submatrix id (fun k : S => (k : Fin (N + 1))) =
      U * ((Uᵀ * G - matchDiag (Uᵀ * G)) + (matchDiag (Uᵀ * G) - coordEmb S)) := by
    rw [sub_add_sub_cancel, Matrix.mul_sub, ← Matrix.mul_assoc, mul_eq_one_comm.2 hU, Matrix.one_mul, hUS]
  have hD : ‖matchDiag (Uᵀ * G) - coordEmb S‖ ≤ δ := by
    rw [matchDiag_sub_coordEmb]
    refine norm_diagEmb_le S hδ fun j => ?_
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte]
      have := abs_transpose_mul_le hU hδ (fun i => G i ⟨j, hj⟩ - U i j) (hcol ⟨j, hj⟩) j
      have h1 : ∑ i, U i j * (G i ⟨j, hj⟩ - U i j) = (Uᵀ * G) j ⟨j, hj⟩ - 1 := by
        have e1 : ∑ i, U i j * U i j = 1 := by
          rw [← sum_sq_col_orthogonal hU j]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
        simp only [mul_sub, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.transpose_apply, e1]
      rwa [h1] at this
    · simp [hj, hδ]
  set A := Uᵀ * G - matchDiag (Uᵀ * G) with hA
  set B := matchDiag (Uᵀ * G) - coordEmb S with hB
  have h1 : ‖U * (A + B)‖ ≤ ‖A + B‖ := norm_orth_mul_le hU _
  have h2 : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
  have h3 : ‖G - U.submatrix id (fun k : S => (k : Fin (N + 1)))‖ = ‖U * (A + B)‖ := by rw [hGe]
  linarith only [h1, h2, h3, hD]

/-- **Paper J `lem:thb-seams`, bulk case, complete.**  The hypotheses of `thb_seams_bulk` together with a bound `C_g` on the
column norms of `G` and the smallness `K₁ h^m ≤ 1/2`, where
`K₁ = c_f C₀/c + #seams · C_a (2 C_U C_D C_{H,0}/c + C_d/c_*)`, give
`‖G‖ ≤ 2 C_g + 1` and `‖Uᵀ G - D‖ ≤ K₁ h^m (2 C_g + 2)`; with `‖(G - U) e_k‖₂ ≤ δ` the gauge bound
`‖G - U_S‖ ≤ K₁ h^m (2 C_g + 2) + δ` follows from `thb_seams_gauge`. -/
theorem thb_seams_bulk_final {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Xh : S → ℝ}
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ) (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s))
    {C0 Ca Cd cs CU CD Cg : ℝ} (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd) (hCU : 0 ≤ CU) (hCD : 0 ≤ CD) (hcs : 0 < cs)
    (hCg : 0 ≤ Cg) (hcol : ∀ k : S, √(∑ i, G i k ^ 2) ≤ Cg)
    (hR0 : ‖R0‖ ≤ C0 * h ^ (m + 1) * (1 + ‖G‖))
    (ha : ∀ s, |a s| ≤ Ca) (hd : ∀ s, √(∑ k, d0 s k ^ 2) + √(∑ k, d1 s k ^ 2) ≤ Cd * h ^ m)
    (near : Fin (N + 1) → Prop) [DecidablePred near]
    (hfar : ∀ j, ¬ near j → ∀ k : S, cs ≤ |X j - Xh k|)
    (hu : ∀ s j, near j → |U (r s).castSucc j| + |U (r s).succ j| ≤ CU * √h)
    (hd' : ∀ s k, |d0 s k| + |d1 s k| ≤ CD * (h ^ m * √h))
    (hsmall : (thbCf * C0 / c + Fintype.card σ * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs))) * h ^ m
      ≤ 1 / 2) :
    ‖G‖ ≤ 2 * Cg + 1 ∧ ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤
      (thbCf * C0 / c + Fintype.card σ * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs))) * h ^ m *
        (2 * Cg + 2) := by
  have hW : 0 ≤ weightedConst 0 / c := div_nonneg (weightedConst_nonneg (by norm_num)) hc.le
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs)) * h ^ m := by positivity
  have h1 := le_mul_one_add_of_two_term (g := ‖G‖) hB (norm_nonneg G)
    (thb_seams_bulk hc hh m hU hJ hX hhat G R0 r a d0 d1 hR hCa hCU hCD hcs hR0 ha hd near hfar hu hd')
  have h2 : (thbCf * C0 / c * h ^ m + (Fintype.card σ : ℝ) * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs)) * h ^ m)
      = (thbCf * C0 / c + Fintype.card σ * (Ca * (2 * CU * CD * (weightedConst 0 / c) + Cd / cs))) * h ^ m := by ring
  rw [h2] at h1
  exact thb_seams_absorb hU G hCg hcol h1 hsmall

/-- **Paper J `lem:thb-seams`, soft case, complete** (see `thb_seams_bulk_final`), with
`K₁ = c_f C₀/c + #seams · C_a ((C_{u2} C_{d1} + C_{u1} C_{d2}) C_{H,1/4}/c + C_d/c_*)`. -/
theorem thb_seams_soft_final {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {X : Fin (N + 1) → ℝ} {Xh : S → ℝ}
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (m : ℕ) (hU : Uᵀ * U = 1) (hJ : J * U = U * diagonal X)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hhat : ∀ k : S, |Xh k - X k| ≤ c * h / 4)
    (G R0 : Matrix (Fin (N + 1)) S ℝ) (r : σ → Fin N) (a : σ → ℝ) (d0 d1 : σ → S → ℝ)
    (hR : J * G - G * diagonal Xh = R0 + ∑ s, seamMat (r s) (a s) (d0 s) (d1 s))
    {C0 Ca Cd cs Cu1 Cu2 Cd1 Cd2 Cg : ℝ} (hCa : 0 ≤ Ca) (hCd : 0 ≤ Cd) (hCu1 : 0 ≤ Cu1) (hCu2 : 0 ≤ Cu2)
    (hCd1 : 0 ≤ Cd1) (hCd2 : 0 ≤ Cd2) (hcs : 0 < cs)
    (hCg : 0 ≤ Cg) (hcol : ∀ k : S, √(∑ i, G i k ^ 2) ≤ Cg)
    (hR0 : ‖R0‖ ≤ C0 * h ^ (m + 1) * (1 + ‖G‖))
    (ha : ∀ s, |a s| ≤ Ca) (hd : ∀ s, √(∑ k, d0 s k ^ 2) + √(∑ k, d1 s k ^ 2) ≤ Cd * h ^ m)
    (near : Fin (N + 1) → Prop) [DecidablePred near]
    (hfar : ∀ j, ¬ near j → ∀ k : S, cs ≤ |X j - Xh k|)
    {p : Fin (N + 1) → ℕ} (hp : IsFwdOrRev p)
    (hd1 : ∀ s, ∀ k : S, |d0 s k| + |d1 s k| ≤ Cd1 * (h ^ m * h ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (-(1 / 4 : ℝ))))
    (hd2 : ∀ s, ∀ k : S, |d1 s k - d0 s k| ≤ Cd2 * (h ^ m * h ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)))
    (hu1 : ∀ s j, near j → |U (r s).castSucc j| + |U (r s).succ j| ≤
      Cu1 * (h ^ (1 / 4 : ℝ) * (p j : ℝ) ^ (-(1 / 4 : ℝ))))
    (hu2 : ∀ s j, near j → |U (r s).succ j - U (r s).castSucc j| ≤
      Cu2 * (h ^ (3 / 4 : ℝ) * (p j : ℝ) ^ (1 / 4 : ℝ)))
    (hsmall : (thbCf * C0 / c + Fintype.card σ *
      (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) * h ^ m ≤ 1 / 2) :
    ‖G‖ ≤ 2 * Cg + 1 ∧ ‖Uᵀ * G - matchDiag (Uᵀ * G)‖ ≤
      (thbCf * C0 / c + Fintype.card σ *
        (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) * h ^ m * (2 * Cg + 2) := by
  have hW : 0 ≤ weightedConst (1 / 4) / c := div_nonneg (weightedConst_nonneg (by norm_num)) hc.le
  have hB : 0 ≤ (Fintype.card σ : ℝ) *
      (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs)) * h ^ m := by positivity
  have h1 := le_mul_one_add_of_two_term (g := ‖G‖) hB (norm_nonneg G)
    (thb_seams_soft hc hh m hU hJ hX hhat G R0 r a d0 d1 hR hCa hCu1 hCu2 hCd1 hCd2 hcs hR0 ha hd near hfar hp
      hd1 hd2 hu1 hu2)
  have h2 : (thbCf * C0 / c * h ^ m + (Fintype.card σ : ℝ) *
      (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs)) * h ^ m)
      = (thbCf * C0 / c + Fintype.card σ *
        (Ca * ((Cu2 * Cd1 + Cu1 * Cd2) * (weightedConst (1 / 4) / c) + Cd / cs))) * h ^ m := by ring
  rw [h2] at h1
  exact thb_seams_absorb hU G hCg hcol h1 hsmall

end Seams

end

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.resKR_hadamard_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.resKR_hadamard_norm_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.offdiag_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.offdiag_decomp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.norm_far_seamTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.norm_far_seamTerm

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.norm_near_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.norm_near_term

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.near_seam_bulk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.near_seam_bulk

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.near_seam_soft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.near_seam_soft

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.seams_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.seams_core

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_bulk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_bulk

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_soft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_soft

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_absorb

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_gauge

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_bulk_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_bulk_final

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_soft_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_seams_soft_final

end FormalResearch.JacobiEigenvectors.TheoremB
