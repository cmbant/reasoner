module

public import FormalResearch.MatrixAnalysis.Spectral.HoffmanWielandt
public import FormalResearch.MatrixAnalysis.Spectral.SingularWeyl
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Mirsky's inequality for singular values (Frobenius form, square matrices)

Namespace `FormalResearch.MatrixAnalysis.Spectral`.  Claim class: **proved** (no hypothesis, no new axiom).

Paper: `rem:thb-entropy` of Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`), "the singular-value
Frobenius inequality on both maps".  Scope: for square `A B : Matrix n n 𝕜` (`𝕜` any `RCLike`, `n` finite) with
singular values `σ_i = matSingularValues` (decreasing, Mathlib's `LinearMap.singularValues` of `toEuclideanLin`),
`∑_{i < card n} (σ_i A - σ_i B)² ≤ ∑_{j,k} ‖(A - B)_{jk}‖²`.  This is the square case only (the paper's `m = n`);
the rectangular inequality is not formalised here.

Route (a) of the task brief, the Jordan–Wielandt dilation `dil T (y, x) = (T x, T† y)` on `WithLp 2 (E × E)`:

* `exists_svd`, `exists_svd_of_eigen`: singular vectors `T v_i = σ_i w_i`, `T† w_i = σ_i v_i`
  (from the eigenbasis of `T† T`, extended to an orthonormal basis by `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`).
* `exists_dil_eigenbasis`: an orthonormal basis `((w_i, ± v_i)/√2)` of the dilation space with eigenvalues `± σ_i`.
* `exists_subspace_of_pred`, `le_eigenvalue_of_pred`, `eigenvalue_le_of_pred`: Courant–Fischer certificates
  for a diagonal operator, by a dimension count on the eigenbasis.
* `eigenvalues_eq_dilSpec`: the sorted spectrum of the dilation is `dilSpec`, that is `σ_k` for `k < N` and
  `-σ_{2N-1-k}` for `k ≥ N`.
* `sum_dil_sub_sq`, `sum_norm_sq_toEuclideanLin`: the Frobenius norm of `dil (T₁ - T₂)` is `2 ‖T₁ - T₂‖_F²`.
* `mirsky_frobenius`: the headline, from `Spectral.hoffman_wielandt` applied to the two dilations.

Not formalised here: rectangular matrices (the dilation then has two index sets of sizes `m`, `n`), the
equality case, and the Frobenius-form Mirsky for general unitarily invariant norms.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis.Spectral

open Module

section Dilation

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The Jordan–Wielandt dilation `(y, x) ↦ (T x, T† y)` on `WithLp 2 (E × E)`. -/
noncomputable def dil (T : E →ₗ[𝕜] E) : WithLp 2 (E × E) →ₗ[𝕜] WithLp 2 (E × E) where
  toFun z := WithLp.toLp 2 (T (WithLp.ofLp z).2, LinearMap.adjoint T (WithLp.ofLp z).1)
  map_add' z w := by
    simp only [WithLp.ofLp_add, Prod.snd_add, Prod.fst_add, map_add]
    rfl
  map_smul' c z := by
    simp only [WithLp.ofLp_smul, Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
    rfl

theorem dil_apply_fst (T : E →ₗ[𝕜] E) (z : WithLp 2 (E × E)) :
    (WithLp.ofLp (dil T z)).1 = T (WithLp.ofLp z).2 := rfl

theorem dil_apply_snd (T : E →ₗ[𝕜] E) (z : WithLp 2 (E × E)) :
    (WithLp.ofLp (dil T z)).2 = LinearMap.adjoint T (WithLp.ofLp z).1 := rfl

theorem dil_isSymmetric (T : E →ₗ[𝕜] E) : (dil T).IsSymmetric := by
  intro z w
  simp only [WithLp.prod_inner_apply, dil_apply_fst, dil_apply_snd, LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_left]
  exact add_comm _ _

theorem finrank_dil_space {N : ℕ} (hN : finrank 𝕜 E = N) :
    finrank 𝕜 (WithLp 2 (E × E)) = N + N := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 𝕜 (E × E)), Module.finrank_prod, hN]

end Dilation

section SVD

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Singular vectors from an eigenbasis `v` of `T† T`: there is an orthonormal basis `w` with
`T v_i = σ_i w_i` and `T† w_i = σ_i v_i`. -/
theorem exists_svd_of_eigen {N : ℕ} (T : E →ₗ[𝕜] E) (hN : finrank 𝕜 E = N)
    (v : OrthonormalBasis (Fin N) 𝕜 E)
    (hv : ∀ i : Fin N, LinearMap.adjoint T (T (v i)) = ((T.singularValues i ^ 2 : ℝ) : 𝕜) • v i) :
    ∃ w : OrthonormalBasis (Fin N) 𝕜 E, ∀ i : Fin N,
      T (v i) = ((T.singularValues i : ℝ) : 𝕜) • w i ∧
      LinearMap.adjoint T (w i) = ((T.singularValues i : ℝ) : 𝕜) • v i := by
  classical
  have hnorm : ∀ i : Fin N, ‖T (v i)‖ ^ 2 = T.singularValues i ^ 2 := by
    intro i
    rw [← rq_adjoint_comp T (v i)]
    simp [rq, hv i, inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i]
  -- the inner products of the images `T v_i`
  have hinner : ∀ i j : Fin N, inner 𝕜 (T (v i)) (T (v j)) =
      ((T.singularValues j ^ 2 : ℝ) : 𝕜) * (if i = j then 1 else 0) := by
    intro i j
    rw [← LinearMap.adjoint_inner_right, hv j, inner_smul_right, orthonormal_iff_ite.mp v.orthonormal i j]
  -- the normalised images
  let w' : Fin N → E := fun i => ((T.singularValues i)⁻¹ : 𝕜) • T (v i)
  have hw' : ∀ i j : Fin N, 0 < T.singularValues i → 0 < T.singularValues j →
      inner 𝕜 (w' i) (w' j) = if i = j then 1 else 0 := by
    intro i j hi hj
    simp only [w', inner_smul_left, inner_smul_right, hinner]
    by_cases hij : i = j
    · subst hij
      have hi' : ((T.singularValues i : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hi.ne'
      simp [RCLike.conj_ofReal]
      field_simp
    · simp [hij]
  -- extend the normalised images of the positive singular values to an orthonormal basis
  set s : Set (Fin N) := {i | 0 < T.singularValues i} with hs
  have hvs : Orthonormal 𝕜 (s.domRestrict w') := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [Set.domRestrict_apply, Set.domRestrict_apply, hw' a b a.2 b.2]
    simp [Subtype.ext_iff]
  obtain ⟨w, hw⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := 𝕜) (by rw [hN, Fintype.card_fin]) hvs
  have hTw : ∀ i : Fin N, T (v i) = ((T.singularValues i : ℝ) : 𝕜) • w i := by
    intro i
    by_cases hi : 0 < T.singularValues i
    · have hwi : w i = ((T.singularValues i)⁻¹ : 𝕜) • T (v i) := hw i hi
      have hi' : ((T.singularValues i : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hi.ne'
      rw [hwi, smul_smul]
      simp [hi']
    · have hz : T.singularValues i = 0 := le_antisymm (not_lt.mp hi) (T.singularValues_nonneg _)
      have h0 : T (v i) = 0 := by
        have h2 := hnorm i
        rw [hz] at h2
        exact norm_eq_zero.mp (by simpa using h2)
      rw [h0, hz]
      simp
  refine ⟨w, fun i => ⟨hTw i, ?_⟩⟩
  apply v.repr.injective
  ext j
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    LinearMap.adjoint_inner_right, hTw j, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp w.orthonormal j i, orthonormal_iff_ite.mp v.orthonormal j i]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Singular vectors for a square-or-general endomorphism: an orthonormal basis `v` and an
orthonormal basis `w` with `T v_i = σ_i w_i` and `T† w_i = σ_i v_i`. -/
theorem exists_svd {N : ℕ} (T : E →ₗ[𝕜] E) (hN : finrank 𝕜 E = N) :
    ∃ v w : OrthonormalBasis (Fin N) 𝕜 E, ∀ i : Fin N,
      T (v i) = ((T.singularValues i : ℝ) : 𝕜) • w i ∧
      LinearMap.adjoint T (w i) = ((T.singularValues i : ℝ) : 𝕜) • v i := by
  set v := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hN with hvdef
  have hv : ∀ i : Fin N,
      LinearMap.adjoint T (T (v i)) = ((T.singularValues i ^ 2 : ℝ) : 𝕜) • v i := by
    intro i
    have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hN i
    rw [← T.sq_singularValues_fin hN i, LinearMap.comp_apply] at h
    exact h
  obtain ⟨w, hw⟩ := exists_svd_of_eigen T hN v hv
  exact ⟨v, w, hw⟩

end SVD

section Eigenbasis

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

theorem dil_toLp (T : E →ₗ[𝕜] E) (x y : E) :
    dil T (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (T y, LinearMap.adjoint T x) := rfl

/-- The eigenbasis of the dilation: `(w_i, ± v_i)/√2` with eigenvalues `± σ_i`. -/
theorem exists_dil_eigenbasis {N : ℕ} (T : E →ₗ[𝕜] E) (hN : finrank 𝕜 E = N) :
    ∃ b : OrthonormalBasis (Fin N ⊕ Fin N) 𝕜 (WithLp 2 (E × E)), ∀ i : Fin N,
      dil T (b (Sum.inl i)) = ((T.singularValues i : ℝ) : 𝕜) • b (Sum.inl i) ∧
      dil T (b (Sum.inr i)) = ((-T.singularValues i : ℝ) : 𝕜) • b (Sum.inr i) := by
  classical
  obtain ⟨v, w, hvw⟩ := exists_svd T hN
  set κ : 𝕜 := (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) with hκdef
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hκ : (starRingEnd 𝕜) κ * κ = ((1 / 2 : ℝ) : 𝕜) := by
    rw [hκdef, RCLike.conj_ofReal, ← RCLike.ofReal_mul, h2]
  have hκ' : κ * (starRingEnd 𝕜) κ = ((1 / 2 : ℝ) : 𝕜) := by
    rw [mul_comm]
    exact hκ
  let P : Fin N ⊕ Fin N → WithLp 2 (E × E) :=
    Sum.elim (fun i => κ • WithLp.toLp 2 (w i, v i)) (fun i => κ • WithLp.toLp 2 (w i, -v i))
  have hP : Orthonormal 𝕜 P := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j) <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr, inner_smul_left, inner_smul_right,
        WithLp.prod_inner_apply, inner_neg_left, inner_neg_right, neg_neg,
        orthonormal_iff_ite.mp w.orthonormal, orthonormal_iff_ite.mp v.orthonormal,
        ← mul_assoc, hκ'] <;>
      by_cases h : i = j <;> simp [h] <;> norm_num [map_ofNat]
  have hcard : Fintype.card (Fin N ⊕ Fin N) = finrank 𝕜 (WithLp 2 (E × E)) := by
    rw [finrank_dil_space hN, Fintype.card_sum, Fintype.card_fin]
  have hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range P) :=
    (hP.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  refine ⟨OrthonormalBasis.mk hP hsp, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hvw i
    simp only [OrthonormalBasis.coe_mk, P, Sum.elim_inl]
    rw [map_smul, dil_toLp, h1, h2]
    rw [show WithLp.toLp 2 (((T.singularValues i : ℝ) : 𝕜) • w i, ((T.singularValues i : ℝ) : 𝕜) • v i)
        = ((T.singularValues i : ℝ) : 𝕜) • WithLp.toLp 2 (w i, v i) from rfl]
    exact smul_comm _ _ _
  · obtain ⟨h1, h2⟩ := hvw i
    simp only [OrthonormalBasis.coe_mk, P, Sum.elim_inr]
    rw [map_smul, dil_toLp, map_neg, h1, h2, RCLike.ofReal_neg]
    have hpair : WithLp.toLp 2 (-(((T.singularValues i : ℝ) : 𝕜) • w i),
        ((T.singularValues i : ℝ) : 𝕜) • v i)
        = (-((T.singularValues i : ℝ) : 𝕜)) • WithLp.toLp 2 (w i, -v i) := by
      rw [show (-((T.singularValues i : ℝ) : 𝕜)) • WithLp.toLp 2 (w i, -v i)
          = WithLp.toLp 2 ((-((T.singularValues i : ℝ) : 𝕜)) • w i,
            (-((T.singularValues i : ℝ) : 𝕜)) • -v i) from rfl]
      congr 1
      simp only [smul_neg, neg_smul, neg_neg]
    rw [hpair, smul_comm]

end Eigenbasis

section Bounds

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- For a predicate `p` on the index set of an orthonormal basis, a subspace of dimension at least
`#{p}` all of whose vectors are orthogonal to the basis vectors outside `{p}`. -/
theorem exists_subspace_of_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (p : ι → Prop) [DecidablePred p] :
    ∃ W : Submodule 𝕜 V, (Finset.univ.filter p).card ≤ finrank 𝕜 W ∧
      ∀ x ∈ W, ∀ j, ¬ p j → inner 𝕜 (b j) x = 0 := by
  set K : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range fun j : {j // ¬ p j} => b j) with hK
  have hli : LinearIndependent 𝕜 (fun j : {j // ¬ p j} => b j) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hKd : finrank 𝕜 K = (Finset.univ.filter fun j => ¬ p j).card := by
    rw [hK, finrank_span_eq_card hli, Fintype.card_subtype]
  have hV : finrank 𝕜 V = Fintype.card ι := finrank_eq_card_basis b.toBasis
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) p
  refine ⟨Kᗮ, ?_, ?_⟩
  · have h := Submodule.finrank_add_finrank_orthogonal K
    rw [hKd, hV] at h
    rw [Finset.card_univ] at hsplit
    omega
  · intro x hx j hj
    have hbK : b j ∈ K := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    exact (Submodule.mem_orthogonal K x).mp hx (b j) hbK

omit [FiniteDimensional 𝕜 V] in
/-- The Rayleigh form of an operator that is diagonal in an orthonormal basis. -/
theorem rq_eq_sum_of_basis {H : V →ₗ[𝕜] V} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (lam : ι → ℝ)
    (hlam : ∀ j, H (b j) = ((lam j : ℝ) : 𝕜) • b j) (x : V) :
    rq H x = ∑ j, lam j * ‖inner 𝕜 (b j) x‖ ^ 2 := by
  have hH : H = dop b lam := by
    apply b.toBasis.ext
    intro j
    simp only [OrthonormalBasis.coe_toBasis, dop_apply_basis, hlam]
  rw [hH, rq_dop]

/-- Lower Courant–Fischer certificate for a diagonal symmetric operator in an orthonormal basis. -/
theorem le_eigenvalue_of_pred {H : V →ₗ[𝕜] V} (hH : H.IsSymmetric) {N : ℕ}
    (hN : finrank 𝕜 V = N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (lam : ι → ℝ)
    (hlam : ∀ j, H (b j) = ((lam j : ℝ) : 𝕜) • b j) (p : ι → Prop) [DecidablePred p] (c : ℝ)
    (hp : ∀ j, p j → c ≤ lam j) (k : Fin N) (hk : (k : ℕ) + 1 ≤ (Finset.univ.filter p).card) :
    c ≤ hH.eigenvalues hN k := by
  obtain ⟨W, hW, hperp⟩ := exists_subspace_of_pred b p
  refine le_eigenvalue_of_subspace hH hN k (le_trans hk hW) ?_
  intro x hx
  rw [rq_eq_sum_of_basis b lam hlam]
  calc c * ‖x‖ ^ 2 = ∑ j, c * ‖inner 𝕜 (b j) x‖ ^ 2 := by
        rw [← Finset.mul_sum, b.sum_sq_norm_inner_right x]
    _ ≤ ∑ j, lam j * ‖inner 𝕜 (b j) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : p j
        · exact mul_le_mul_of_nonneg_right (hp j hj) (by positivity)
        · simp [hperp x hx j hj]

/-- Upper Courant–Fischer certificate for a diagonal symmetric operator in an orthonormal basis. -/
theorem eigenvalue_le_of_pred {H : V →ₗ[𝕜] V} (hH : H.IsSymmetric) {N : ℕ}
    (hN : finrank 𝕜 V = N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V) (lam : ι → ℝ)
    (hlam : ∀ j, H (b j) = ((lam j : ℝ) : 𝕜) • b j) (p : ι → Prop) [DecidablePred p] (c : ℝ)
    (hp : ∀ j, p j → lam j ≤ c) (k : Fin N) (hk : N - (k : ℕ) ≤ (Finset.univ.filter p).card) :
    hH.eigenvalues hN k ≤ c := by
  obtain ⟨W, hW, hperp⟩ := exists_subspace_of_pred b p
  refine eigenvalue_le_of_subspace hH hN k (le_trans hk hW) ?_
  intro x hx
  rw [rq_eq_sum_of_basis b lam hlam]
  calc ∑ j, lam j * ‖inner 𝕜 (b j) x‖ ^ 2 ≤ ∑ j, c * ‖inner 𝕜 (b j) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : p j
        · exact mul_le_mul_of_nonneg_right (hp j hj) (by positivity)
        · simp [hperp x hx j hj]
    _ = c * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum, b.sum_sq_norm_inner_right x]

end Bounds

section Sorted

/-- Counting on `Fin N ⊕ Fin N` splits into the two copies. -/
theorem card_filter_sum_type {N : ℕ} (P : Fin N ⊕ Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun i => P (Sum.inl i)).card +
      (Finset.univ.filter fun i => P (Sum.inr i)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

/-- For an antitone `σ`, at least `k+1` indices `i < N` satisfy `σ k ≤ σ i`. -/
theorem card_ge_lt {N : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) {k : ℕ} (hk : k < N) :
    k + 1 ≤ (Finset.univ.filter fun i : Fin N => σ k ≤ σ i).card := by
  rw [← card_filter_lt_fin (N := N) (k := k + 1) hk]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hσ (show (i : ℕ) ≤ k by omega)

/-- For an antitone `σ`, at least `N - k` indices `i < N` satisfy `σ i ≤ σ k`. -/
theorem card_le_ge {N : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) {k : ℕ} (hk : k ≤ N) :
    N - k ≤ (Finset.univ.filter fun i : Fin N => σ i ≤ σ k).card := by
  have h1 := card_filter_lt_fin (N := N) hk
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i : Fin N => (i : ℕ) < k)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : N - k ≤ (Finset.univ.filter fun i : Fin N => ¬ ((i : ℕ) < k)).card := by omega
  refine le_trans h3 (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hσ (show k ≤ (i : ℕ) by omega)

/-- Every index `i : Fin N` satisfies `σ_m ≤ σ_i` -type bounds for nonnegative `σ`: the
whole of `Fin N` lies in any filter that is implied by nonnegativity. -/
theorem card_univ_le {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (h : ∀ i, P i) :
    N ≤ (Finset.univ.filter P).card := by
  have : (Finset.univ.filter P) = Finset.univ := Finset.filter_true_of_mem fun i _ => h i
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- Sorted profile of the dilation spectrum: `σ_k` for `k < N`, and `-σ_{2N-1-k}` for `k ≥ N`. -/
noncomputable def dilSpec (N : ℕ) (σ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then σ k else -σ (N + N - 1 - k)

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- The sorted eigenvalues of a symmetric operator with an orthonormal eigenbasis `±σ_i` (indexed by
`Fin N ⊕ Fin N`) are the profile `dilSpec`, for a nonnegative antitone `σ`. -/
theorem eigenvalues_eq_dilSpec {H : V →ₗ[𝕜] V} (hH : H.IsSymmetric) {N : ℕ}
    (hN : finrank 𝕜 V = N + N) {σ : ℕ → ℝ} (hσ : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (b : OrthonormalBasis (Fin N ⊕ Fin N) 𝕜 V)
    (hb : ∀ i : Fin N, H (b (Sum.inl i)) = ((σ i : ℝ) : 𝕜) • b (Sum.inl i) ∧
      H (b (Sum.inr i)) = ((-σ i : ℝ) : 𝕜) • b (Sum.inr i)) (k : Fin (N + N)) :
    hH.eigenvalues hN k = dilSpec N σ k := by
  set lam : Fin N ⊕ Fin N → ℝ := Sum.elim (fun i => σ i) (fun i => -σ i) with hlam_def
  have hlam : ∀ j, H (b j) = ((lam j : ℝ) : 𝕜) • b j := by
    rintro (i | i)
    · exact (hb i).1
    · exact (hb i).2
  have hk := k.isLt
  unfold dilSpec
  split_ifs with hkN
  · apply le_antisymm
    · refine eigenvalue_le_of_pred hH hN b lam hlam (fun j => lam j ≤ σ k) (σ k)
        (fun j hj => hj) k ?_
      rw [card_filter_sum_type]
      have h1 := card_le_ge σ hσ (k := k) hkN.le
      have h2 := card_univ_le (N := N) (fun i : Fin N => -σ i ≤ σ k) (fun i => by
        have := hnn i; have := hnn k; linarith)
      simp only [hlam_def, Sum.elim_inl, Sum.elim_inr]
      omega
    · refine le_eigenvalue_of_pred hH hN b lam hlam (fun j => σ k ≤ lam j) (σ k)
        (fun j hj => hj) k ?_
      rw [card_filter_sum_type]
      have h1 := card_ge_lt σ hσ hkN
      simp only [hlam_def, Sum.elim_inl, Sum.elim_inr]
      omega
  · set m := N + N - 1 - k with hm
    have hmN : m < N := by omega
    have hkm : (k : ℕ) + m + 1 = N + N := by omega
    apply le_antisymm
    · refine eigenvalue_le_of_pred hH hN b lam hlam (fun j => lam j ≤ -σ m) (-σ m)
        (fun j hj => hj) k ?_
      rw [card_filter_sum_type]
      have h1 := card_ge_lt σ hσ hmN
      simp only [hlam_def, Sum.elim_inl, Sum.elim_inr]
      have : (Finset.univ.filter fun i : Fin N => -σ i ≤ -σ m) =
          Finset.univ.filter fun i : Fin N => σ m ≤ σ i := by
        congr 1; ext i; simp only [neg_le_neg_iff]
      rw [this]
      omega
    · refine le_eigenvalue_of_pred hH hN b lam hlam (fun j => -σ m ≤ lam j) (-σ m)
        (fun j hj => hj) k ?_
      rw [card_filter_sum_type]
      have h1 := card_le_ge σ hσ (k := m) hmN.le
      have h2 := card_univ_le (N := N) (fun i : Fin N => -σ m ≤ σ i) (fun i => by
        have := hnn i; have := hnn m; linarith)
      simp only [hlam_def, Sum.elim_inl, Sum.elim_inr]
      have : (Finset.univ.filter fun i : Fin N => -σ m ≤ -σ i) =
          Finset.univ.filter fun i : Fin N => σ i ≤ σ m := by
        congr 1; ext i; simp only [neg_le_neg_iff]
      rw [this]
      omega

end Sorted

section Frobenius

variable {𝕜 : Type*} [RCLike 𝕜]

theorem adjoint_sub_lin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (S T : E →ₗ[𝕜] E) :
    LinearMap.adjoint (S - T) = LinearMap.adjoint S - LinearMap.adjoint T :=
  map_sub LinearMap.adjoint S T

theorem dil_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (S T : E →ₗ[𝕜] E) : dil (S - T) = dil S - dil T := by
  apply LinearMap.ext
  intro z
  rw [LinearMap.sub_apply]
  show WithLp.toLp 2 ((S - T) (WithLp.ofLp z).2, LinearMap.adjoint (S - T) (WithLp.ofLp z).1) =
    WithLp.toLp 2 (S (WithLp.ofLp z).2, LinearMap.adjoint S (WithLp.ofLp z).1) -
      WithLp.toLp 2 (T (WithLp.ofLp z).2, LinearMap.adjoint T (WithLp.ofLp z).1)
  rw [adjoint_sub_lin]
  rfl

/-- The adjoint preserves the Frobenius (Hilbert–Schmidt) sum on an orthonormal basis. -/
theorem sum_norm_sq_adjoint {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype ι] (S : E →ₗ[𝕜] E) (e : OrthonormalBasis ι 𝕜 E) :
    ∑ j, ‖LinearMap.adjoint S (e j)‖ ^ 2 = ∑ j, ‖S (e j)‖ ^ 2 := by
  have h1 : ∀ j, ‖LinearMap.adjoint S (e j)‖ ^ 2 =
      ∑ k, ‖inner 𝕜 (S (e k)) (e j)‖ ^ 2 := by
    intro j
    rw [← e.sum_sq_norm_inner_right (LinearMap.adjoint S (e j))]
    simp only [LinearMap.adjoint_inner_right]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact e.sum_sq_norm_inner_left (S (e k))

/-- The dilation difference has Frobenius sum `2 ∑ ‖(T₁ - T₂) e_j‖²` on the product basis. -/
theorem sum_dil_sub_sq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype ι] (T₁ T₂ : E →ₗ[𝕜] E) (e : OrthonormalBasis ι 𝕜 E) :
    ∑ j : ι ⊕ ι, ‖(dil T₁ - dil T₂) ((e.prod e) j)‖ ^ 2 =
      2 * ∑ j, ‖(T₁ - T₂) (e j)‖ ^ 2 := by
  rw [← dil_sub, Fintype.sum_sum_type]
  have hA : ∀ j, ‖dil (T₁ - T₂) ((e.prod e) (Sum.inl j))‖ ^ 2 =
      ‖LinearMap.adjoint (T₁ - T₂) (e j)‖ ^ 2 := by
    intro j
    simp only [OrthonormalBasis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, dil_toLp]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hB : ∀ j, ‖dil (T₁ - T₂) ((e.prod e) (Sum.inr j))‖ ^ 2 = ‖(T₁ - T₂) (e j)‖ ^ 2 := by
    intro j
    simp only [OrthonormalBasis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply, dil_toLp]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  simp only [hA, hB]
  rw [sum_norm_sq_adjoint (T₁ - T₂) e]
  ring

end Frobenius

section Main

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The profile sum: `Σ_k (dilSpec σ_A k - dilSpec σ_B k)² = 2 Σ_{i<N} (σ_A i - σ_B i)²`. -/
theorem sum_dilSpec_sub_sq (N : ℕ) (σA σB : ℕ → ℝ) :
    ∑ k : Fin (N + N), (dilSpec N σA k - dilSpec N σB k) ^ 2 =
      2 * ∑ i : Fin N, (σA i - σB i) ^ 2 := by
  rw [Fin.sum_univ_add]
  have hlow : ∑ i : Fin N, (dilSpec N σA (Fin.castAdd N i : ℕ) - dilSpec N σB (Fin.castAdd N i : ℕ)) ^ 2
      = ∑ i : Fin N, (σA i - σB i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((Fin.castAdd N i : Fin (N + N)) : ℕ) < N := by simp
    simp only [dilSpec, hi, ite_true]
    simp
  have hhigh : ∑ i : Fin N, (dilSpec N σA (Fin.natAdd N i : ℕ) - dilSpec N σB (Fin.natAdd N i : ℕ)) ^ 2
      = ∑ i : Fin N, (σA i - σB i) ^ 2 := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin N => (σA i - σB i) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ (((Fin.natAdd N i : Fin (N + N)) : ℕ) < N) := by simp
    have hr : ((Fin.revPerm i : Fin N) : ℕ) = N - 1 - i := by
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hidx : N + N - 1 - ((Fin.natAdd N i : Fin (N + N)) : ℕ) = ((Fin.revPerm i : Fin N) : ℕ) := by
      rw [hr]
      simp only [Fin.val_natAdd]
      omega
    simp only [dilSpec, hi, ite_false, hidx]
    ring
  rw [hlow, hhigh]
  ring

/-- Frobenius norm of the matrix `toEuclideanLin A` on the standard basis, by columns. -/
theorem sum_norm_sq_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    ∑ j, ‖Matrix.toEuclideanLin A (EuclideanSpace.basisFun n 𝕜 j)‖ ^ 2 =
      ∑ j, ∑ k, ‖A k j‖ ^ 2 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

/-- **Mirsky's inequality, Frobenius form.**  For square complex (or `RCLike`) matrices, the singular
values satisfy `∑_i (σ_i(A) - σ_i(B))² ≤ ‖A - B‖_F²`. -/
theorem mirsky_frobenius {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜) :
    ∑ i ∈ Finset.range (Fintype.card n), (matSingularValues A i - matSingularValues B i) ^ 2 ≤
      ∑ j, ∑ k, ‖(A - B) j k‖ ^ 2 := by
  have hN : finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  set TA := Matrix.toEuclideanLin A with hTA
  set TB := Matrix.toEuclideanLin B with hTB
  have hA := dil_isSymmetric TA
  have hB := dil_isSymmetric TB
  have hN2 := finrank_dil_space hN
  obtain ⟨bA, hbA⟩ := exists_dil_eigenbasis TA hN
  obtain ⟨bB, hbB⟩ := exists_dil_eigenbasis TB hN
  have eA := fun k => eigenvalues_eq_dilSpec hA hN2 TA.singularValues_antitone
    (fun i => TA.singularValues_nonneg i) bA hbA k
  have eB := fun k => eigenvalues_eq_dilSpec hB hN2 TB.singularValues_antitone
    (fun i => TB.singularValues_nonneg i) bB hbB k
  have hHW := hoffman_wielandt hA hB hN2
  have hFro := sum_sq_eigenvalues_eq (hA.sub hB) hN2
    ((EuclideanSpace.basisFun n 𝕜).prod (EuclideanSpace.basisFun n 𝕜))
  have hF2 := sum_dil_sub_sq TA TB (EuclideanSpace.basisFun n 𝕜)
  have hTAB : TA - TB = Matrix.toEuclideanLin (A - B) := (map_sub Matrix.toEuclideanLin A B).symm
  have hFrob : ∑ j, ‖(TA - TB) (EuclideanSpace.basisFun n 𝕜 j)‖ ^ 2 = ∑ j, ∑ k, ‖(A - B) k j‖ ^ 2 := by
    rw [hTAB]
    exact sum_norm_sq_toEuclideanLin (A - B)
  have hsumeig : ∑ k : Fin (Fintype.card n + Fintype.card n),
      (hA.eigenvalues hN2 k - hB.eigenvalues hN2 k) ^ 2 =
        2 * ∑ i : Fin (Fintype.card n), (TA.singularValues i - TB.singularValues i) ^ 2 := by
    simp only [eA, eB]
    exact sum_dilSpec_sub_sq (Fintype.card n) (fun i => TA.singularValues i)
      (fun i => TB.singularValues i)
  have key : ∑ i : Fin (Fintype.card n), (TA.singularValues i - TB.singularValues i) ^ 2 ≤
      ∑ j, ∑ k, ‖(A - B) k j‖ ^ 2 := by
    linarith [hHW, hsumeig, hFro, hF2, hFrob]
  rw [Finset.sum_range (fun i => (matSingularValues A i - matSingularValues B i) ^ 2)]
  have hcomm : ∑ j, ∑ k, ‖(A - B) k j‖ ^ 2 = ∑ j, ∑ k, ‖(A - B) j k‖ ^ 2 := Finset.sum_comm
  have hX : ∑ i : Fin (Fintype.card n), (matSingularValues A i - matSingularValues B i) ^ 2 =
      ∑ i : Fin (Fintype.card n), (TA.singularValues i - TB.singularValues i) ^ 2 := rfl
  linarith [key, hcomm, hX]

end Main

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.mirsky_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.mirsky_frobenius

end FormalResearch.MatrixAnalysis.Spectral
