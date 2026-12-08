module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbStableWeyl
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbStableMult
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbResidual

/-!
# Paper J, Theorem B, L3.D steps 1-3: the core of `cor:thb-stable` (pointwise, over `ℂ`)

Source: Paper J `thmB.tex`, Corollary `cor:thb-stable`, proof (after Bhatia--Davis--McIntosh, 1983): Weyl, the Schur
multiplier `f_gamma`, unit columns, the phase `Δ`.

Claim class: **proved** (no hypothesis beyond the stated ones, no new axiom).

## Proved here (axiom-pinned)

* `thb_stable_core`: let `J, J'` be Hermitian with unitary eigenvector matrices `U, U'` (`J U = U diag X`,
  `J' U' = U' diag X'`), `|X_j - X'_k| ≥ γ/2` for `j ≠ k`, `|X_k - X'_k| ≤ γ/4`, `‖J - J'‖ ≤ ε`, and `η := c_f ε/γ ≤ 1/2`.
  Then `V = U^* U'` has non-zero diagonal and the diagonal unitary `Δ_k = |V_kk|/V_kk` satisfies `‖U' Δ - U‖ ≤ 2 η`.
  The case `G = U'`, `λ̂ = X'`, `δ = 0` of the dimension-free residual criterion `thb_residual_phase_explicit`
  (`ThbResidual.lean`, Paper J `lem:thb-residual`), where the Sylvester identity, the multiplier step and the phase
  estimate now live.
* `thbEig_eq_of_eigSystem`: an antitone eigenvalue list of a unitary diagonalisation is `thbEig`
  (Mathlib's sorted list), through the characteristic polynomial; `exists_eigSystem_thbEig`: a Hermitian matrix has a
  unitary eigenvector matrix with the eigenvalues `thbEig` in this order.
* `thb_stable_pointwise`: with `8 ε ≤ γ` and consecutive gaps `X_i - X_{i+1} ≥ γ` the data `|X_j - X'_k| ≥ γ/2` and
  `|X_k - X'_k| ≤ γ/4` come from Weyl's inequality (`ThbStableWeyl.lean`), the perturbed eigenvalues are simple
  (`StrictAnti X'`), and the conclusion of `thb_stable_core` holds.

## Differences from the paper

* `c_f` is the constant of `ThbStableMult` (existence; not computed).  The conditions `8 ε ≤ γ` and `η ≤ 1/2` are those of
  the paper's choice of `h'_m`.
* The statement is pointwise (one matrix pair); the family statement with `h'_m(K)` is `ThbStable.lean`.

## Not formalised

The Jacobi gauge `Δ = I` (`ThbStableGauge.lean`) and the family statement (`ThbStable.lean`).
-/

@[expose] public section

open MeasureTheory Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace FormalResearch.JacobiEigenvectors.TheoremB

variable {N : ℕ}

/-- **Core of `cor:thb-stable`** (Paper J, `thmB.tex`, proof of `cor:thb-stable`, steps 2--3).
Let `J, J'` be Hermitian with unitary eigenvector matrices `U, U'` (`J U = U diag X`, `J' U' = U' diag X'`),
`|X_j - X'_k| >= γ/2` for `j ≠ k` and `|X_k - X'_k| <= γ/4`, `‖J - J'‖ <= ε`, and `η := c_f ε / γ <= 1/2`.  Then the
diagonal unitary `Δ_k = |V_kk| / V_kk`, `V = U^* U'`, satisfies `‖U' Δ - U‖ <= 2 η`.
The case `G = U'`, `λ̂ = X'`, `δ = 0` of `thb_residual_phase_explicit` (`ThbResidual.lean`). -/
theorem thb_stable_core {J J' U U' : CMat N} {X X' : Fin (N + 1) → ℝ} {γ ε : ℝ}
    (hJ : J.IsHermitian) (hU : Uᴴ * U = 1) (hU' : U'ᴴ * U' = 1)
    (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hX' : J' * U' = U' * diagonal (fun k => (X' k : ℂ))) (hγ : 0 < γ)
    (hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - X' k|) (hdiag : ∀ k, |X k - X' k| ≤ γ / 4)
    (hε : ‖J - J'‖ ≤ ε) (hη : thbCf / γ * ε ≤ 1 / 2) :
    (∀ k, (Uᴴ * U') k k ≠ 0) ∧
    ‖U' * diagonal (fun k => ((‖(Uᴴ * U') k k‖ : ℝ) : ℂ) / (Uᴴ * U') k k) - U‖ ≤ 2 * (thbCf / γ * ε) := by
  have _ := hJ
  have hη0 : 0 ≤ thbCf / γ * ε :=
    mul_nonneg (div_nonneg thbCf_nonneg hγ.le) ((norm_nonneg _).trans hε)
  have hR : ‖J * U' - U' * diagonal (fun k => (X' k : ℂ))‖ ≤ ε := by
    rw [← hX', ← Matrix.sub_mul]
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      rw [norm_unitary_eq_one hU', mul_one]; exact hε)
  have hcol : ∀ k, |thbColNorm U' k - 1| ≤ 0 := by
    intro k
    have h1 : thbColNorm U' k ^ 2 = 1 := by
      rw [thbColNorm_sq, ← sum_sq_col_unitary_mul hU' U' k, hU']
      simp [Matrix.one_apply, apply_ite]
    have h2 : thbColNorm U' k = 1 := by
      have := thbColNorm_nonneg U' k
      nlinarith only [h1, this]
    rw [h2]; simp
  obtain ⟨hne, hb⟩ := thb_residual_phase_explicit hγ hU hX hsep hdiag hR hcol (by linarith only [hη])
  refine ⟨hne, hb.trans ?_⟩
  rw [sub_zero]
  nlinarith only [hη, hη0]

section Sorting
open Polynomial


lemma charpoly_eq_of_eigSystem {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hU : Uᴴ * U = 1)
    {X : Fin (N + 1) → ℝ} (hX : J * U = U * diagonal (fun k => (X k : ℂ))) :
    J.charpoly = ∏ k, (Polynomial.X - Polynomial.C (X k : ℂ)) := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hJ : J = U * (diagonal (fun k => (X k : ℂ)) * Uᴴ) := by
    rw [← Matrix.mul_assoc, ← hX, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [hJ, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.charpoly_diagonal]

/-- An antitone eigenvalue listing of a unitary diagonalisation is Mathlib's sorted list `eigenvalues₀`. -/
theorem thbEig_eq_of_eigSystem {J U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hJ : J.IsHermitian)
    (hU : Uᴴ * U = 1) {X : Fin (N + 1) → ℝ}
    (hX : J * U = U * diagonal (fun k => (X k : ℂ))) (hA : Antitone X) (k : Fin (N + 1)) :
    X k = thbEig hJ k := by
  have hc := charpoly_eq_of_eigSystem hU hX
  have hroots : J.charpoly.roots = Multiset.map (RCLike.ofReal ∘ X) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h1 := hJ.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at h1
  have h2 : List.ofFn X = List.ofFn hJ.eigenvalues₀ := by
    rw [← h1]
    simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def, RCLike.ofReal_re,
      Multiset.coe_sort]
    symm
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hA.sortedGE_ofFn
  have h3 := congrArg (fun l => l[k.val]?) h2
  simp only [List.getElem?_ofFn] at h3
  unfold thbEig
  simp [k.isLt] at h3
  exact h3


end Sorting


/-- Every Hermitian matrix has a unitary eigenvector matrix with the eigenvalues in decreasing order `thbEig`. -/
theorem exists_eigSystem_thbEig {A : CMat N} (hA : A.IsHermitian) :
    ∃ W : CMat N, Wᴴ * W = 1 ∧ A * W = W * diagonal (fun k => (thbEig hA k : ℂ)) := by
  set e : Fin (Fintype.card (Fin (N + 1))) ≃ Fin (N + 1) := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  set σ : Fin (N + 1) → Fin (N + 1) := fun k => e (Fin.cast (Fintype.card_fin (N + 1)).symm k) with hσ
  have hσinj : Function.Injective σ := by
    intro a b h
    have := e.injective h
    exact (Fin.cast_injective _) this
  have hval : ∀ k, hA.eigenvalues (σ k) = thbEig hA k := by
    intro k
    simp [Matrix.IsHermitian.eigenvalues, hσ, thbEig, he]
  set U : CMat N := (hA.eigenvectorUnitary : CMat N) with hU
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at this
  have hAU : A * U = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hUU
    calc A * U = U * (Uᴴ * A * U) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = _ := by rw [h]; rfl
  refine ⟨U.submatrix id σ, ?_, ?_⟩
  · ext k l
    have := congrFun (congrFun hUU (σ k)) (σ l)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id,
      Matrix.one_apply] at this ⊢
    rw [this]
    simp [hσinj.eq_iff]
  · ext i k
    have := congrFun (congrFun hAU i) (σ k)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.diagonal_apply] at this ⊢
    rw [this]
    simp [hval k]


/-- Weyl + gaps: the data `hsep`, `hdiag` of `thb_stable_core`, and simplicity of the perturbed spectrum. -/
theorem thb_stable_pointwise {J J' U U' : CMat N} {X X' : Fin (N + 1) → ℝ} {γ ε : ℝ}
    (hJ : J.IsHermitian) (hJ' : J'.IsHermitian) (hU : Uᴴ * U = 1) (hU' : U'ᴴ * U' = 1)
    (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hX' : J' * U' = U' * diagonal (fun k => (X' k : ℂ))) (hXa : Antitone X) (hXa' : Antitone X')
    (hγ : 0 < γ) (hcons : ∀ i j : Fin (N + 1), (j : ℕ) = (i : ℕ) + 1 → γ ≤ X i - X j)
    (hε : ‖J - J'‖ ≤ ε) (h8 : 8 * ε ≤ γ) (hη : thbCf / γ * ε ≤ 1 / 2) :
    StrictAnti X' ∧ (∀ k, (Uᴴ * U') k k ≠ 0) ∧
      ‖U' * diagonal (fun k => ((‖(Uᴴ * U') k k‖ : ℝ) : ℂ) / (Uᴴ * U') k k) - U‖ ≤
        2 * (thbCf / γ * ε) := by
  have hXe : ∀ k, X k = thbEig hJ k := thbEig_eq_of_eigSystem hJ hU hX hXa
  have hXe' : ∀ k, X' k = thbEig hJ' k := thbEig_eq_of_eigSystem hJ' hU' hX' hXa'
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hcons' : ∀ (i : ℕ) (hi : i + 1 < N + 1),
      γ ≤ thbEig hJ ⟨i, by omega⟩ - thbEig hJ ⟨i + 1, hi⟩ := by
    intro i hi
    rw [← hXe, ← hXe]
    exact hcons ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  have hgap : ∀ j k : Fin (N + 1), j ≠ k → γ ≤ |thbEig hJ j - thbEig hJ k| := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · have := thb_gap_of_consecutive hJ hcons' h
      rw [abs_of_nonneg (by linarith [thbEig_antitone hJ h.le])]
      exact this
    · have := thb_gap_of_consecutive hJ hcons' h
      rw [abs_sub_comm, abs_of_nonneg (by linarith [thbEig_antitone hJ h.le])]
      exact this
  have hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - X' k| := by
    intro j k hjk
    rw [hXe, hXe']
    have := thb_weyl_separated hJ hJ' (hgap j k hjk)
    linarith
  have hdiag : ∀ k, |X k - X' k| ≤ γ / 4 := by
    intro k
    rw [hXe, hXe']
    have := thb_weyl_abs_sub_le hJ hJ' k
    linarith
  refine ⟨?_, thb_stable_core hJ hU hU' hX hX' hγ hsep hdiag hε hη⟩
  intro i j hij
  refine lt_of_le_of_ne (hXa' hij.le) ?_
  rw [hXe', hXe']
  intro h
  exact thb_weyl_ne_of_gap hJ hJ' (hgap i j hij.ne) (by linarith) h.symm


end FormalResearch.JacobiEigenvectors.TheoremB

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_stable_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_stable_core

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_stable_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_stable_pointwise

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thbEig_eq_of_eigSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thbEig_eq_of_eigSystem

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.exists_eigSystem_thbEig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.exists_eigSystem_thbEig

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.norm_cplx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.norm_cplx
