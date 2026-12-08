module

public import FormalResearch.MatrixAnalysis.Spectral.MirskyRect

/-!
# Angles of an isometry against a projection, and the Mirsky bound for the angles

Namespace `FormalResearch.MatrixAnalysis.Spectral`.  Claim class: **proved** (no hypothesis beyond those
stated, no new axiom).

Paper: `rem:thb-entropy` of Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`).  This file is the
matrix-analysis core of that remark: the angles between the range of an isometry `Z` and the range of an
orthogonal projection `P`, and the Frobenius-type bound on the angles.  The correlation-matrix and
`F^{1/2}`-block set-up of the remark is not formalised here; `Z` and `Z'` are arbitrary real isometries.

Setting.  `Z Z' : Matrix m n ℝ` with `Zᵀ Z = 1`, `Z'ᵀ Z' = 1`, `card n ≤ card m`, `D := card n`, and
`P : Matrix m m ℝ` with `Pᵀ = P`, `P * P = P`.  Write `s_i = σ_i(P Z)` and `c_i = σ_i((1 - P) Z)`
(`matSingularValues`, decreasing), and similarly `s'_i`, `c'_i` for `Z'`.

Results.
* `gramEig_complement`: the sorted Gram eigenvalues of the complementary block are `1 - λ` taken in reverse
  order, so that `c_{D-1-i}² = 1 - s_i²` (`sq_sv_add_sq_sv_complement`).  This uses only that the two
  Gram matrices sum to `1` and the spectral theorem.
* `angle_frobenius_bound`: with `θ_i = arcsin s_i ∈ [0, π/2]`,
  `∑_{i<D} (θ_i - θ'_i)² ≤ (π/2)² ∑_{j,k} (Z - Z')_{jk}²`.  It is `mirsky_frobenius_rect` applied to the
  two blocks `P Z, P Z'` and `(1 - P) Z, (1 - P) Z'` (the second reindexed by `i ↦ D-1-i`), with the
  splitting `‖P X‖_F² + ‖(1 - P) X‖_F² = ‖X‖_F²` and Jordan's inequality.

Not formalised here: the entropy bound and the rank-`p` reduction (see `EntropyLip.lean`), and the
equality cases.  The correlation-matrix and `F^{1/2}` set-up of the remark is not included.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis.Spectral

open Matrix Polynomial Real

section Gram

/-- The eigenvalues of `1 - G` for a real Hermitian `G`, as a multiset: the numbers `1 - λ_i`. -/
theorem roots_charpoly_one_sub {κ : Type*} [Fintype κ] [DecidableEq κ] (G : Matrix κ κ ℝ)
    (hG : G.IsHermitian) :
    ((1 : Matrix κ κ ℝ) - G).charpoly.roots =
      Multiset.map (fun i => 1 - hG.eigenvalues i) Finset.univ.val := by
  have h : G = Unitary.conjStarAlgAut ℝ _ hG.eigenvectorUnitary (diagonal hG.eigenvalues) := by
    simpa using hG.spectral_theorem
  have hd : (diagonal fun i => 1 - hG.eigenvalues i) = 1 - diagonal hG.eigenvalues := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hconj : (1 : Matrix κ κ ℝ) - G =
      Unitary.conjStarAlgAut ℝ _ hG.eigenvectorUnitary (diagonal fun i => 1 - hG.eigenvalues i) := by
    rw [hd, map_sub, map_one, ← h]
  have hc : ((1 : Matrix κ κ ℝ) - G).charpoly = (diagonal fun i => 1 - hG.eigenvalues i).charpoly := by
    rw [hconj, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp [charpoly_diagonal]
  have hr : ∀ a : κ, (X - C (1 - hG.eigenvalues a) : ℝ[X]).roots = {1 - hG.eigenvalues a} :=
    fun a => roots_X_sub_C _
  rw [hc, charpoly_diagonal, Polynomial.roots_prod]
  · simp only [hr, Multiset.bind_singleton]
  · exact Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero _

/-- **Complementary Gram eigenvalues.**  If the Gram matrices of `M` and `N` sum to the identity, the
sorted Gram eigenvalues of `N` are `1 - λ` in reverse order: `gramEig N i = 1 - gramEig M (D-1-i)`. -/
theorem gramEig_complement {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) (h : Mᴴ * M + Nᴴ * N = 1) (i : Fin (Fintype.card n)) :
    gramEig N i = 1 - gramEig M i.rev := by
  have hN : Nᴴ * N = 1 - Mᴴ * M := by rw [← h]; abel
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have r1 := gramEig_roots N
  have r2 := gramEig_roots M
  have r3 := hH.roots_charpoly_eq_eigenvalues
  have r4 := roots_charpoly_one_sub (Mᴴ * M) hH
  rw [hN] at r1
  have e1 : ((1 : Matrix n n ℝ) - Mᴴ * M).charpoly.roots = Multiset.map (gramEig N) Finset.univ.val := by
    rw [r1]; rfl
  have e2 : (Mᴴ * M).charpoly.roots = Multiset.map (gramEig M) Finset.univ.val := by
    rw [r2]; rfl
  have e3 : (Mᴴ * M).charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
    rw [r3]; rfl
  have heig : Multiset.map (gramEig M) Finset.univ.val = Multiset.map hH.eigenvalues Finset.univ.val :=
    e2.symm.trans e3
  have key : Multiset.map (gramEig N) Finset.univ.val =
      Multiset.map (fun i => 1 - gramEig M i) Finset.univ.val := by
    calc Multiset.map (gramEig N) Finset.univ.val
        = ((1 : Matrix n n ℝ) - Mᴴ * M).charpoly.roots := e1.symm
      _ = Multiset.map (fun i => 1 - hH.eigenvalues i) Finset.univ.val := r4
      _ = Multiset.map (fun x => 1 - x) (Multiset.map hH.eigenvalues Finset.univ.val) := by
          rw [Multiset.map_map]; rfl
      _ = Multiset.map (fun x => 1 - x) (Multiset.map (gramEig M) Finset.univ.val) := by rw [heig]
      _ = Multiset.map (fun i => 1 - gramEig M i) Finset.univ.val := by
          rw [Multiset.map_map]; rfl
  have hperm : (List.ofFn (gramEig N)).Perm (List.ofFn fun i => 1 - gramEig M i) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map]
    exact key
  have hrev : (List.ofFn fun i => 1 - gramEig M i.rev) =
      (List.ofFn fun i => 1 - gramEig M i).reverse := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have hperm2 : (List.ofFn (gramEig N)).Perm (List.ofFn fun i => 1 - gramEig M i.rev) := by
    rw [hrev]; exact hperm.trans (List.reverse_perm _).symm
  have hanti : Antitone fun i : Fin (Fintype.card n) => 1 - gramEig M i.rev := by
    intro a b hab
    have := gramEig_antitone M (Fin.rev_le_rev.mpr hab)
    simp only
    linarith
  have hl := List.Perm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr (gramEig_antitone N))
    (List.sortedGE_ofFn_iff.mpr hanti) hperm2
  exact congrFun (List.ofFn_injective hl) i

end Gram

section Angles

/-- Frobenius norm squared as a trace: `∑_{jk} Y_{jk}² = tr (Yᵀ Y)`. -/
theorem sum_sq_eq_trace_transpose_mul {a b : Type*} [Fintype a] [Fintype b] (Y : Matrix a b ℝ) :
    ∑ j, ∑ k, Y j k ^ 2 = Matrix.trace (Yᵀ * Y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Gram splitting: for a symmetric idempotent `P`, `(P Z)ᵀ(P Z) + ((1 - P) Z)ᵀ((1 - P) Z) = Zᵀ Z`. -/
theorem gram_split {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (P : Matrix m m ℝ) (hPt : Pᵀ = P)
    (hP2 : P * P = P) (Z : Matrix m n ℝ) :
    (P * Z)ᵀ * (P * Z) + ((1 - P) * Z)ᵀ * ((1 - P) * Z) = Zᵀ * Z := by
  have key : Pᵀ * P + (1 - P)ᵀ * (1 - P) = 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPt]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  calc (P * Z)ᵀ * (P * Z) + ((1 - P) * Z)ᵀ * ((1 - P) * Z)
      = Zᵀ * (Pᵀ * P + (1 - P)ᵀ * (1 - P)) * Z := by
        simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Zᵀ * Z := by rw [key, Matrix.mul_one]

/-- The Frobenius mass splits between the two blocks: `‖P X‖_F² + ‖(1 - P) X‖_F² = ‖X‖_F²`. -/
theorem frob_split {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (P : Matrix m m ℝ) (hPt : Pᵀ = P)
    (hP2 : P * P = P) (X : Matrix m n ℝ) :
    ∑ j, ∑ k, (P * X) j k ^ 2 + ∑ j, ∑ k, (((1 : Matrix m m ℝ) - P) * X) j k ^ 2 = ∑ j, ∑ k, X j k ^ 2 := by
  rw [sum_sq_eq_trace_transpose_mul (P * X), sum_sq_eq_trace_transpose_mul ((1 - P) * X),
    sum_sq_eq_trace_transpose_mul X, ← Matrix.trace_add, gram_split P hPt hP2 X]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
/-- Singular values are nonnegative at every index (zero beyond the number of columns). -/
theorem matSingularValues_nonneg' (M : Matrix m n ℝ) (i : ℕ) : 0 ≤ matSingularValues M i := by
  by_cases hi : i < Fintype.card n
  · rw [sv_eq_gramEig_nat M i hi]
    exact Real.sqrt_nonneg _
  · rw [sv_eq_zero_nat M i (by omega)]

/-- **Complementary singular values.**  For an isometry `Z` (`Zᵀ Z = 1`) and an orthogonal projection `P`,
with `D = card n` and `i < D`:  `σ_i(P Z)² + σ_{D-1-i}((1 - P) Z)² = 1`.  Paper: `rem:thb-entropy`
(`s_i² + c_{D-1-i}² = 1`). -/
theorem sq_sv_add_sq_sv_complement (P : Matrix m m ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P)
    (Z : Matrix m n ℝ) (hZ : Zᵀ * Z = 1) (i : ℕ) (hi : i < Fintype.card n) :
    matSingularValues (P * Z) i ^ 2 + matSingularValues ((1 - P) * Z) (Fintype.card n - 1 - i) ^ 2 = 1 := by
  have hgram : (P * Z)ᴴ * (P * Z) + ((1 - P) * Z)ᴴ * ((1 - P) * Z) = 1 := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [gram_split P hPt hP2 Z, hZ]
  have hi' : Fintype.card n - 1 - i < Fintype.card n := by omega
  have hD : (⟨Fintype.card n - 1 - i, hi'⟩ : Fin (Fintype.card n)) = Fin.rev ⟨i, hi⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hc := gramEig_complement (P * Z) ((1 - P) * Z) hgram (Fin.rev ⟨i, hi⟩)
  rw [Fin.rev_rev] at hc
  rw [sv_eq_gramEig_nat (P * Z) i hi, sv_eq_gramEig_nat ((1 - P) * Z) _ hi', Real.sq_sqrt
    (gramEig_nonneg _ _), Real.sq_sqrt (gramEig_nonneg _ _), hD, hc]
  ring

/-- If `s, c ≥ 0` and `s² + c² = 1`, then `arcsin s ∈ [0, π/2]` has `sin (arcsin s) = s`, `cos = c`. -/
theorem sin_cos_arcsin_of (s c : ℝ) (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (h : s ^ 2 + c ^ 2 = 1) :
    Real.sin (Real.arcsin s) = s ∧ Real.cos (Real.arcsin s) = c := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  refine ⟨Real.sin_arcsin (by linarith) hs1, ?_⟩
  rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith]
  exact Real.sqrt_sq hc0

/-- **Jordan-type inequality for angles.**  For `u, v ∈ [0, π/2]`,
`(u - v)² ≤ (π/2)² ((sin u - sin v)² + (cos u - cos v)²)`. -/
theorem sq_sub_le_sin_cos_sq (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ π / 2) (hv0 : 0 ≤ v)
    (hv1 : v ≤ π / 2) :
    (u - v) ^ 2 ≤ (π / 2) ^ 2 * ((Real.sin u - Real.sin v) ^ 2 + (Real.cos u - Real.cos v) ^ 2) := by
  have hpi := Real.pi_pos
  set x := (u - v) / 2 with hx
  have huv : u - v = 2 * x := by rw [hx]; ring
  have h1 : (Real.sin u - Real.sin v) ^ 2 + (Real.cos u - Real.cos v) ^ 2 = 2 - 2 * Real.cos (u - v) := by
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq u + Real.sin_sq_add_cos_sq v
  have h2 : Real.cos (u - v) = 1 - 2 * Real.sin x ^ 2 := by
    rw [huv, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq x
  have hy1 : |x| ≤ π / 2 := by
    rw [abs_le]; constructor <;> linarith
  have h3 : 2 / π * |x| ≤ Real.sin |x| := Real.mul_le_sin (abs_nonneg x) hy1
  have h4 : 0 ≤ Real.sin |x| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) (by linarith)
  have h5 : Real.sin |x| ^ 2 = Real.sin x ^ 2 := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, Real.sin_neg, neg_sq]
  have h6 : (2 / π * |x|) ^ 2 ≤ Real.sin x ^ 2 := by
    rw [← h5]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have h7 : 4 * x ^ 2 ≤ π ^ 2 * Real.sin x ^ 2 := by
    have e : (2 / π * |x|) ^ 2 = 4 * x ^ 2 / π ^ 2 := by
      rw [mul_pow, div_pow, sq_abs]; ring
    rw [e, div_le_iff₀ (by positivity)] at h6
    nlinarith [h6]
  rw [h1, h2, huv]
  have e2 : (π / 2) ^ 2 * (2 - 2 * (1 - 2 * Real.sin x ^ 2)) = π ^ 2 * Real.sin x ^ 2 := by ring
  rw [e2]
  nlinarith [h7]

/-- **Angle Frobenius bound (matrix core of `rem:thb-entropy`, step 1b).**  Let `Z, Z' : Matrix m n ℝ` be
isometries (`Zᵀ Z = 1`, `Z'ᵀ Z' = 1`, `card n ≤ card m`) and `P` an orthogonal projection (`Pᵀ = P`,
`P * P = P`).  With `θ_i = arcsin σ_i(P Z)` and `θ'_i = arcsin σ_i(P Z')` (both in `[0, π/2]`),
`∑_{i < D} (θ_i - θ'_i)² ≤ (π/2)² ∑_{jk} (Z - Z')_{jk}²`, `D = card n`.
Proof: Mirsky (`mirsky_frobenius_rect`) on the blocks `P Z, P Z'` and `(1 - P) Z, (1 - P) Z'`, the second
reindexed by `i ↦ D-1-i` (`cos θ_i = σ_{D-1-i}((1 - P) Z)`), then `Frobenius` splitting and the Jordan-type
inequality `sq_sub_le_sin_cos_sq`.  Scope: arbitrary finite index types; `ℝ` only. -/
theorem angle_frobenius_bound (P : Matrix m m ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P)
    (Z Z' : Matrix m n ℝ) (hZ : Zᵀ * Z = 1) (hZ' : Z'ᵀ * Z' = 1)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    ∑ i ∈ Finset.range (Fintype.card n),
      (Real.arcsin (matSingularValues (P * Z) i) - Real.arcsin (matSingularValues (P * Z') i)) ^ 2 ≤
      (π / 2) ^ 2 * ∑ j, ∑ k, (Z - Z') j k ^ 2 := by
  have hpt : ∀ i ∈ Finset.range (Fintype.card n),
      (Real.arcsin (matSingularValues (P * Z) i) - Real.arcsin (matSingularValues (P * Z') i)) ^ 2 ≤
        (π / 2) ^ 2 * ((matSingularValues (P * Z) i - matSingularValues (P * Z') i) ^ 2 +
          (matSingularValues ((1 - P) * Z) (Fintype.card n - 1 - i) -
            matSingularValues ((1 - P) * Z') (Fintype.card n - 1 - i)) ^ 2) := by
    intro i hi
    have hi' : i < Fintype.card n := Finset.mem_range.mp hi
    have hc := sq_sv_add_sq_sv_complement P hPt hP2 Z hZ i hi'
    have hc' := sq_sv_add_sq_sv_complement P hPt hP2 Z' hZ' i hi'
    obtain ⟨h1, h2⟩ := sin_cos_arcsin_of _ _ (matSingularValues_nonneg' (P * Z) i)
      (matSingularValues_nonneg' _ _) hc
    obtain ⟨h1', h2'⟩ := sin_cos_arcsin_of _ _ (matSingularValues_nonneg' (P * Z') i)
      (matSingularValues_nonneg' _ _) hc'
    have hA := sq_sub_le_sin_cos_sq (Real.arcsin (matSingularValues (P * Z) i))
      (Real.arcsin (matSingularValues (P * Z') i)) (Real.arcsin_nonneg.mpr (matSingularValues_nonneg' _ _))
      (Real.arcsin_le_pi_div_two _) (Real.arcsin_nonneg.mpr (matSingularValues_nonneg' _ _))
      (Real.arcsin_le_pi_div_two _)
    rw [h1, h2, h1', h2'] at hA
    exact hA
  -- Mirsky on the two blocks
  have M1 : ∑ i ∈ Finset.range (Fintype.card n),
      (matSingularValues (P * Z) i - matSingularValues (P * Z') i) ^ 2 ≤
      ∑ j, ∑ k, (P * (Z - Z')) j k ^ 2 := by
    have h := mirsky_frobenius_rect (P * Z) (P * Z')
    rw [min_eq_right hmn, ← Matrix.mul_sub] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have M2 : ∑ i ∈ Finset.range (Fintype.card n),
      (matSingularValues ((1 - P) * Z) i - matSingularValues ((1 - P) * Z') i) ^ 2 ≤
      ∑ j, ∑ k, (((1 : Matrix m m ℝ) - P) * (Z - Z')) j k ^ 2 := by
    have h := mirsky_frobenius_rect ((1 - P) * Z) ((1 - P) * Z')
    rw [min_eq_right hmn, ← Matrix.mul_sub] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hB : ∑ i ∈ Finset.range (Fintype.card n),
      (matSingularValues ((1 - P) * Z) (Fintype.card n - 1 - i) -
        matSingularValues ((1 - P) * Z') (Fintype.card n - 1 - i)) ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card n),
      (matSingularValues ((1 - P) * Z) i - matSingularValues ((1 - P) * Z') i) ^ 2 :=
    Finset.sum_range_reflect (fun j => (matSingularValues ((1 - P) * Z) j -
      matSingularValues ((1 - P) * Z') j) ^ 2) _
  have hsplit := frob_split P hPt hP2 (Z - Z')
  calc ∑ i ∈ Finset.range (Fintype.card n),
        (Real.arcsin (matSingularValues (P * Z) i) - Real.arcsin (matSingularValues (P * Z') i)) ^ 2
      ≤ ∑ i ∈ Finset.range (Fintype.card n), (π / 2) ^ 2 *
          ((matSingularValues (P * Z) i - matSingularValues (P * Z') i) ^ 2 +
          (matSingularValues ((1 - P) * Z) (Fintype.card n - 1 - i) -
            matSingularValues ((1 - P) * Z') (Fintype.card n - 1 - i)) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = (π / 2) ^ 2 * ((∑ i ∈ Finset.range (Fintype.card n),
          (matSingularValues (P * Z) i - matSingularValues (P * Z') i) ^ 2) +
          ∑ i ∈ Finset.range (Fintype.card n),
          (matSingularValues ((1 - P) * Z) (Fintype.card n - 1 - i) -
            matSingularValues ((1 - P) * Z') (Fintype.card n - 1 - i)) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ = (π / 2) ^ 2 * ((∑ i ∈ Finset.range (Fintype.card n),
          (matSingularValues (P * Z) i - matSingularValues (P * Z') i) ^ 2) +
          ∑ i ∈ Finset.range (Fintype.card n),
          (matSingularValues ((1 - P) * Z) i - matSingularValues ((1 - P) * Z') i) ^ 2) := by
        rw [hB]
    _ ≤ (π / 2) ^ 2 * (∑ j, ∑ k, (P * (Z - Z')) j k ^ 2 +
          ∑ j, ∑ k, (((1 : Matrix m m ℝ) - P) * (Z - Z')) j k ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add M1 M2) (sq_nonneg _)
    _ = (π / 2) ^ 2 * ∑ j, ∑ k, (Z - Z') j k ^ 2 := by rw [hsplit]

end Angles

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.gramEig_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.gramEig_complement

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.sq_sv_add_sq_sv_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.sq_sv_add_sq_sv_complement

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.sq_sub_le_sin_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.sq_sub_le_sin_cos_sq

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.angle_frobenius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.angle_frobenius_bound

end FormalResearch.MatrixAnalysis.Spectral
