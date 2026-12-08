module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremB.ThbStableMult

/-!
# Paper J, Theorem B, `lem:thb-residual`: the dimension-free residual criterion

Source: Paper J `thmB.tex`, Lemma `lem:thb-residual` (proof in `app_thmB.tex`, `app:thb-lemmas`), the Schur-multiplier
step of Bhatia--Davis--McIntosh used for `cor:thb-stable`.

Claim class: **proved** (no hypothesis beyond the stated ones, no new axiom).

## Statement formalised

Let `J = U Λ U*` (`U* U = 1`, `J U = U diag λ`; Hermitian-ness of `J` is automatic) have eigenvalues separated by at
least `γ > 0`, and let `λ̂` be real with `|λ̂_k - λ_k| ≤ γ/4`.  For an arbitrary square `G` put `R = J G - G diag λ̂`,
`V = U* G`, `η = c_f ‖R‖/γ`.

* `thb_residual_multiplier`: `‖K ∘ Y‖ ≤ (c_f/γ) ‖Y‖` for every `Y`, with `K_jk = (λ_j - λ̂_k)⁻¹` (`j ≠ k`),
  `K_kk = 0` (`resK`).
* `thb_residual_offdiag`: `‖V - diag V‖ ≤ η` (entrywise Sylvester identity `resid_sylvester`:
  `(U* R)_jk = (λ_j - λ̂_k) V_jk`, then the multiplier applied to `Y = U* R`).
* `thb_residual_phase`: if `|‖G e_k‖ - 1| ≤ δ` for all `k` and `δ + η < 1/2`, there is a diagonal unitary `Δ`
  with `‖G Δ - U‖ ≤ η + δ + η²/(1 - δ)`; `thb_residual_phase_explicit` gives `Δ_k = |V_kk|/V_kk` and `V_kk ≠ 0`
  under the weaker hypothesis `η < 1 - δ`.
* `thb_residual_gauge`: if `‖(G - U) e_k‖ ≤ δ` for all `k`, then `‖G - U‖ ≤ η + δ` (no `δ < 1/2` needed).
* `thb_residual_gauge_real`: the same over `ℝ` (real `U, G`, `J`, `λ`, `λ̂`; real operator norm), by
  complexification (`norm_cplx`).

## Differences from the paper

* The constant is `C = c_f` of `ThbStableMult.thb_multiplier_bound` (the Fourier-profile constant of the smooth
  cut-off `χ(x)/x`, existence only), not `4π/(3√3)`.  `thbCf` is `c_f`; downstream uses only that it is absolute.
* The multiplier and off-diagonal bounds are proved from the weaker separation data `|λ_j - λ̂_k| ≥ γ/2` (`j ≠ k`),
  `|λ̂_k - λ_k| ≤ γ/4` (`thb_residual_offdiag_sep`, `ε`-form `‖R‖ ≤ ε`); the paper's hypotheses imply them
  (`sep_of_gap`: `|λ_j - λ̂_k| ≥ 3γ/4`).  This is what lets `thb_stable_core` (eigenvectors `U'` of a nearby
  `J'`) be the case `G = U'` in place.
* Rectangular collections of columns are not formalised (square `G` only).
* `‖G e_k‖` is `thbColNorm G k`, the Euclidean norm of the `k`-th column.
-/

@[expose] public section

open MeasureTheory Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace FormalResearch.JacobiEigenvectors.TheoremB

section Complexification

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the complexification of a real matrix -/
abbrev cplx (A : Matrix n n ℝ) : Matrix n n ℂ := A.map (fun x => (x : ℂ))

lemma cplx_mulVec_re_im (A : Matrix n n ℝ) (z : n → ℂ) (i : n) :
    ((cplx A) *ᵥ z) i = (((A *ᵥ fun j => (z j).re) i : ℝ) : ℂ) +
      (((A *ᵥ fun j => (z j).im) i : ℝ) : ℂ) * Complex.I := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  conv_lhs => rw [← Complex.re_add_im (z j)]
  ring

lemma norm_cplx_le (A : Matrix n n ℝ) : ‖cplx A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro z
  have hz : ‖z‖ ^ 2 = ‖(WithLp.toLp 2 (fun j => (z j).re) : EuclideanSpace ℝ n)‖ ^ 2 +
      ‖(WithLp.toLp 2 (fun j => (z j).im) : EuclideanSpace ℝ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have himg : ‖((toEuclideanLin (𝕜 := ℂ) (m := n) (n := n)).trans LinearMap.toContinuousLinearMap (cplx A)) z‖ ^ 2 =
      ‖(WithLp.toLp 2 (A *ᵥ fun j => (z j).re) : EuclideanSpace ℝ n)‖ ^ 2 +
      ‖(WithLp.toLp 2 (A *ᵥ fun j => (z j).im) : EuclideanSpace ℝ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := cplx_mulVec_re_im A z i
    have e : ((toEuclideanLin (𝕜 := ℂ) (m := n) (n := n)).trans LinearMap.toContinuousLinearMap (cplx A) z).ofLp i
        = (cplx A *ᵥ z.ofLp) i := rfl
    rw [e, this]
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hr := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun j => (z j).re))
  have hi := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun j => (z j).im))
  have hAn : 0 ≤ ‖A‖ := norm_nonneg _
  have h1 : ‖(WithLp.toLp 2 (A *ᵥ fun j => (z j).re) : EuclideanSpace ℝ n)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖(WithLp.toLp 2 (fun j => (z j).re) : EuclideanSpace ℝ n)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ fun j => (z j).im) : EuclideanSpace ℝ n)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖(WithLp.toLp 2 (fun j => (z j).im) : EuclideanSpace ℝ n)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  have h3 : ‖((toEuclideanLin (𝕜 := ℂ) (m := n) (n := n)).trans LinearMap.toContinuousLinearMap (cplx A)) z‖ ^ 2 ≤
      (‖A‖ * ‖z‖) ^ 2 := by
    rw [himg, mul_pow, hz]; nlinarith
  exact le_of_sq_le_sq (by simpa using h3) (mul_nonneg hAn (norm_nonneg _))


lemma cplx_mulVec_ofReal (A : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    ((cplx A) *ᵥ fun j => ((x j : ℝ) : ℂ)) i = (((A *ᵥ x) i : ℝ) : ℂ) := by
  simp [Matrix.mulVec, dotProduct]

lemma norm_le_norm_cplx (A : Matrix n n ℝ) : ‖A‖ ≤ ‖cplx A‖ := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro x
  have h : ‖(WithLp.toLp 2 (cplx A *ᵥ fun j => ((x j : ℝ) : ℂ)) : EuclideanSpace ℂ n)‖ ≤
      ‖cplx A‖ * ‖(WithLp.toLp 2 (fun j => ((x j : ℝ) : ℂ)) : EuclideanSpace ℂ n)‖ :=
    Matrix.l2_opNorm_mulVec (cplx A) (WithLp.toLp 2 (fun j => ((x j : ℝ) : ℂ)))
  have e1 : ‖(WithLp.toLp 2 (fun j => ((x j : ℝ) : ℂ)) : EuclideanSpace ℂ n)‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp
  have e2 : ‖(WithLp.toLp 2 (cplx A *ᵥ fun j => ((x j : ℝ) : ℂ)) : EuclideanSpace ℂ n)‖ =
      ‖((toEuclideanLin (𝕜 := ℝ) (m := n) (n := n)).trans LinearMap.toContinuousLinearMap A) x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((toEuclideanLin (𝕜 := ℝ) (m := n) (n := n)).trans LinearMap.toContinuousLinearMap A x).ofLp i
        = (A *ᵥ x.ofLp) i := rfl
    rw [e]
    have := cplx_mulVec_ofReal A x.ofLp i
    simp only [WithLp.ofLp_toLp]
    rw [this]
    simp
  rw [e1, e2] at h
  exact h

lemma norm_cplx (A : Matrix n n ℝ) : ‖cplx A‖ = ‖A‖ :=
  le_antisymm (norm_cplx_le A) (norm_le_norm_cplx A)


end Complexification

variable {N : ℕ}

/-- shorthand -/
abbrev CMat (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ

/-- a unitary has operator norm one -/
lemma norm_unitary_eq_one {U : CMat N} (hU : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have hU' : U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact mul_eq_one_comm.1 hU
  exact CStarRing.norm_of_mem_unitary hU'

lemma norm_conjTranspose_unitary {U : CMat N} (hU : Uᴴ * U = 1) : ‖Uᴴ‖ = 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_eq_one hU

/-- `‖M e_k‖₂ ≤ ‖M‖` in the form `Σ_j ‖M j k‖² ≤ ‖M‖²`. -/
lemma sum_sq_col_le (M : CMat N) (k : Fin (N + 1)) :
    ∑ j, ‖M j k‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (Pi.single k (1:ℂ)))
  have e1 : ‖(WithLp.toLp 2 (Pi.single k (1:ℂ)) : EuclideanSpace ℂ (Fin (N + 1)))‖ = 1 := by
    simp [EuclideanSpace.norm_eq]
  rw [e1, mul_one] at h
  have e2 : ‖(WithLp.toLp 2 (M *ᵥ Pi.single k (1:ℂ)) : EuclideanSpace ℂ (Fin (N + 1)))‖ ^ 2 =
      ∑ j, ‖M j k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mulVec_single_one]
  rw [← e2]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

open ThbMult in
/-- The absolute constant `c_f` of the Fourier--Schur multiplier `f_gamma` (`thb_multiplier_bound`). -/
noncomputable def thbCf : ℝ := Classical.choose ThbMult.thb_multiplier_bound

lemma thbCf_nonneg : 0 ≤ thbCf := (Classical.choose_spec ThbMult.thb_multiplier_bound).1

lemma thbCf_spec {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ)
    (E : Matrix (Fin n) (Fin m) ℂ) :
    ‖Matrix.of fun j k => ThbMult.fG γ (x j - y k) * E j k‖ ≤ thbCf / γ * ‖E‖ :=
  (Classical.choose_spec ThbMult.thb_multiplier_bound).2 γ hγ x y E

/-! ### Column norms -/

/-- The Euclidean norm `‖G e_k‖₂` of the `k`-th column of `G`. -/
noncomputable def thbColNorm (G : CMat N) (k : Fin (N + 1)) : ℝ := Real.sqrt (∑ i, ‖G i k‖ ^ 2)

lemma thbColNorm_nonneg (G : CMat N) (k : Fin (N + 1)) : 0 ≤ thbColNorm G k := Real.sqrt_nonneg _

lemma thbColNorm_sq (G : CMat N) (k : Fin (N + 1)) : thbColNorm G k ^ 2 = ∑ i, ‖G i k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Multiplication by `U*` preserves column norms: `Σ_j ‖(U* B)_jk‖² = Σ_i ‖B_ik‖²`. -/
lemma sum_sq_col_unitary_mul {U : CMat N} (hU : Uᴴ * U = 1) (B : CMat N) (k : Fin (N + 1)) :
    ∑ j, ‖(Uᴴ * B) j k‖ ^ 2 = ∑ i, ‖B i k‖ ^ 2 := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h1 : (Uᴴ * B)ᴴ * (Uᴴ * B) = Bᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Bᴴ * U * (Uᴴ * B) = Bᴴ * (U * Uᴴ) * B := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [hUU, Matrix.mul_one]
  have key : ∀ A : CMat N, ((∑ j, ‖A j k‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A) k k := by
    intro A
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [key, key, h1]

/-! ### The Sylvester identity and the multiplier -/

/-- The Sylvester identity for the residual `R = J G - G diag Y`, entrywise:
`(U* R)_jk = (X_j - Y_k) (U* G)_jk` for `J U = U diag X`. -/
lemma resid_sylvester {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} (hU : Uᴴ * U = 1)
    (hX : J * U = U * diagonal (fun k => (X k : ℂ))) (j k : Fin (N + 1)) :
    (Uᴴ * (J * G - G * diagonal (fun k => (Y k : ℂ)))) j k = ((X j - Y k : ℝ) : ℂ) * (Uᴴ * G) j k := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h1 : Uᴴ * J = diagonal (fun k => (X k : ℂ)) * Uᴴ := by
    calc Uᴴ * J = Uᴴ * J * (U * Uᴴ) := by rw [hUU, Matrix.mul_one]
      _ = (Uᴴ * U) * diagonal (fun k => (X k : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc J U, hX]
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun k => (X k : ℂ)) * Uᴴ := by rw [hU, Matrix.one_mul]
  have h2 : Uᴴ * (J * G - G * diagonal (fun k => (Y k : ℂ))) =
      diagonal (fun k => (X k : ℂ)) * (Uᴴ * G) - (Uᴴ * G) * diagonal (fun k => (Y k : ℂ)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h1, Matrix.mul_assoc Uᴴ G, Matrix.mul_assoc]
  rw [h2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

/-- The multiplier `K_jk = (X_j - Y_k)⁻¹` for `j ≠ k`, `K_kk = 0`. -/
noncomputable def resK (X Y : Fin (N + 1) → ℝ) : CMat N :=
  Matrix.of fun j k => if j = k then 0 else ((X j - Y k : ℝ) : ℂ)⁻¹

/-- `K` is the Schur multiplier `f_γ(X_j - Y_k)` of `ThbStableMult` under the separation data. -/
lemma resK_eq_fG {X Y : Fin (N + 1) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - Y k|) (hdiag : ∀ k, |X k - Y k| ≤ γ / 4) (j k : Fin (N + 1)) :
    resK X Y j k = ThbMult.fG γ (X j - Y k) := by
  by_cases hjk : j = k
  · subst hjk
    rw [ThbMult.fG_of_small hγ (hdiag j)]
    simp [resK]
  · rw [ThbMult.fG_of_large hγ (hsep j k hjk)]
    simp [resK, hjk]

/-- The paper's separation `|λ_j - λ_k| ≥ γ`, `|λ̂_k - λ_k| ≤ γ/4` gives `|λ_j - λ̂_k| ≥ 3γ/4 ≥ γ/2` (`j ≠ k`). -/
lemma sep_of_gap {X Y : Fin (N + 1) → ℝ} {γ : ℝ} (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|)
    (hhat : ∀ k, |Y k - X k| ≤ γ / 4) (hγ : 0 < γ) (j k : Fin (N + 1)) (hjk : j ≠ k) :
    γ / 2 ≤ |X j - Y k| := by
  have h1 := abs_sub_le (X j) (Y k) (X k)
  have h2 := hgap j k hjk
  have h3 := hhat k
  linarith

/-- **The multiplier bound** `‖K ∘ Y‖ ≤ (c_f/γ) ‖Y‖` (Paper J `lem:thb-residual`, first claim), from the separation data
`|X_j - Y_k| ≥ γ/2` (`j ≠ k`), `|X_k - Y_k| ≤ γ/4`. -/
theorem thb_residual_multiplier_sep {X Y : Fin (N + 1) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - Y k|) (hdiag : ∀ k, |X k - Y k| ≤ γ / 4) (W : CMat N) :
    ‖Matrix.hadamard (resK X Y) W‖ ≤ thbCf / γ * ‖W‖ := by
  have : Matrix.hadamard (resK X Y) W = Matrix.of fun j k => ThbMult.fG γ (X j - Y k) * W j k := by
    ext j k
    simp only [Matrix.hadamard, Matrix.of_apply, resK_eq_fG hγ hsep hdiag]
  rw [this]
  exact thbCf_spec hγ X Y W

/-- `V - diag V = K ∘ (U* R)` for `V = U* G`, `R = J G - G diag Y`. -/
lemma offdiag_eq_resK {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hU : Uᴴ * U = 1) (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - Y k|) :
    (Uᴴ * G) - diagonal (fun k => (Uᴴ * G) k k) =
      Matrix.hadamard (resK X Y) (Uᴴ * (J * G - G * diagonal (fun k => (Y k : ℂ)))) := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.hadamard, Matrix.of_apply, Matrix.diagonal_apply, resK]
  rw [resid_sylvester hU hX j k]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp only [hjk, ↓reduceIte, sub_zero]
    have hne : ((X j - Y k : ℝ) : ℂ) ≠ 0 := by
      have := hsep j k hjk
      have h0 : X j - Y k ≠ 0 := by
        intro h; rw [h] at this; simp at this; linarith
      exact_mod_cast h0
    field_simp

/-- **The off-diagonal bound**, `ε`-form: `‖R‖ ≤ ε` gives `‖U* G - diag(U* G)‖ ≤ c_f ε/γ`, under the separation data
`|X_j - Y_k| ≥ γ/2` (`j ≠ k`), `|X_k - Y_k| ≤ γ/4`. -/
theorem thb_residual_offdiag_sep {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} {γ ε : ℝ} (hγ : 0 < γ)
    (hU : Uᴴ * U = 1) (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - Y k|) (hdiag : ∀ k, |X k - Y k| ≤ γ / 4)
    (hε : ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ ≤ ε) :
    ‖(Uᴴ * G) - diagonal (fun k => (Uᴴ * G) k k)‖ ≤ thbCf / γ * ε := by
  rw [offdiag_eq_resK hγ hU hX hsep]
  refine (thb_residual_multiplier_sep hγ hsep hdiag _).trans ?_
  have hE : ‖Uᴴ * (J * G - G * diagonal (fun k => (Y k : ℂ)))‖ ≤ ε := by
    calc _ ≤ ‖Uᴴ‖ * ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ := by rw [norm_conjTranspose_unitary hU, one_mul]
      _ ≤ ε := hε
  exact mul_le_mul_of_nonneg_left hE (div_nonneg thbCf_nonneg hγ.le)

/-- **Paper J `lem:thb-residual`, multiplier bound**: for `J = U Λ U*` with eigenvalues separated by `γ`, `|λ̂_k - λ_k| ≤ γ/4`,
`‖K ∘ Y‖ ≤ C ‖Y‖/γ` for every `Y`, with `C = c_f` (`thbCf`). -/
theorem thb_residual_multiplier {X Y : Fin (N + 1) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|) (hhat : ∀ k, |Y k - X k| ≤ γ / 4) (W : CMat N) :
    ‖Matrix.hadamard (resK X Y) W‖ ≤ thbCf / γ * ‖W‖ :=
  thb_residual_multiplier_sep hγ (sep_of_gap hgap hhat hγ)
    (fun k => by rw [abs_sub_comm]; exact hhat k) W

/-- **Paper J `lem:thb-residual`, off-diagonal bound**: with `R = J G - G diag λ̂`, `V = U* G`, `η = c_f ‖R‖/γ`:
`‖V - diag V‖ ≤ η`. -/
theorem thb_residual_offdiag {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hU : Uᴴ * U = 1) (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|) (hhat : ∀ k, |Y k - X k| ≤ γ / 4) :
    ‖(Uᴴ * G) - diagonal (fun k => (Uᴴ * G) k k)‖ ≤
      thbCf / γ * ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ :=
  thb_residual_offdiag_sep hγ hU hX (sep_of_gap hgap hhat hγ)
    (fun k => by rw [abs_sub_comm]; exact hhat k) le_rfl


/-! ### Column norms to the final bound -/

/-- The column-norm step with phases.  If `‖V - diag V‖ ≤ η` for `V = U* G`, `|‖G e_k‖ - 1| ≤ δ` and `η < 1 - δ`, then `V_kk ≠ 0`
and the diagonal unitary `Δ_k = |V_kk|/V_kk` gives `‖G Δ - U‖ ≤ η + δ + η²/(1 - δ)`. -/
theorem phase_of_offdiag {U G : CMat N} {η δ : ℝ} (hU : Uᴴ * U = 1)
    (hM : ‖(Uᴴ * G) - diagonal (fun k => (Uᴴ * G) k k)‖ ≤ η)
    (hcol : ∀ k, |thbColNorm G k - 1| ≤ δ) (hηδ : η < 1 - δ) :
    (∀ k, (Uᴴ * G) k k ≠ 0) ∧
    ‖G * diagonal (fun k => ((‖(Uᴴ * G) k k‖ : ℝ) : ℂ) / (Uᴴ * G) k k) - U‖ ≤
      η + δ + η ^ 2 / (1 - δ) := by
  set V := Uᴴ * G with hVdef
  set M := V - diagonal (fun k => V k k) with hMdef
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hcol 0)
  set b := 1 - δ with hb
  have hb0 : 0 < b := lt_of_le_of_lt hη0 hηδ
  have hMsq : ‖M‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  -- per-column estimates on `d = ‖V_kk‖`
  have hcolk : ∀ k, ‖V k k‖ ^ 2 ≤ thbColNorm G k ^ 2 ∧ thbColNorm G k ^ 2 - η ^ 2 ≤ ‖V k k‖ ^ 2 := by
    intro k
    have h3 : ∑ j, ‖V j k‖ ^ 2 = ∑ j, ‖M j k‖ ^ 2 + ‖V k k‖ ^ 2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
        ← Finset.sum_erase_add (Finset.univ) (fun j => ‖M j k‖ ^ 2) (Finset.mem_univ k)]
      have : ∑ j ∈ Finset.univ.erase k, ‖V j k‖ ^ 2 = ∑ j ∈ Finset.univ.erase k, ‖M j k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        simp [hMdef, Matrix.diagonal_apply, hjk]
      rw [this]
      simp [hMdef]
    have h4 : ∑ j, ‖V j k‖ ^ 2 = thbColNorm G k ^ 2 := by
      rw [thbColNorm_sq, hVdef, sum_sq_col_unitary_mul hU G k]
    have h5 := sum_sq_col_le M k
    have h6 : 0 ≤ ∑ j, ‖M j k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor <;> nlinarith only [h3, h4, h5, h6, hMsq]
  have hdk : ∀ k, ‖V k k‖ ≤ 1 + δ ∧ 0 < ‖V k k‖ ∧ b - ‖V k k‖ ≤ η ^ 2 / b := by
    intro k
    obtain ⟨hup, hlo⟩ := hcolk k
    have ha := abs_le.1 (hcol k)
    have ha0 := thbColNorm_nonneg G k
    have hd0 := norm_nonneg (V k k)
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      push Not at h
      nlinarith only [hup, h, ha.2, ha0, hd0, hδ0]
    all_goals
      have hab : b ≤ thbColNorm G k := by rw [hb]; linarith [ha.1]
      have hs : 0 < b ^ 2 - η ^ 2 := by nlinarith only [hηδ, hη0, hb0]
      have hds : b ^ 2 - η ^ 2 ≤ ‖V k k‖ ^ 2 := by nlinarith only [hlo, hab, hb0]
      have hdb : b ^ 2 - η ^ 2 ≤ ‖V k k‖ * b := by
        by_contra h
        push Not at h
        have h1 : (‖V k k‖ * b) ^ 2 < (b ^ 2 - η ^ 2) ^ 2 :=
          pow_lt_pow_left₀ h (mul_nonneg hd0 hb0.le) two_ne_zero
        nlinarith only [h1, hds, hs, sq_nonneg η, hb0]
    · nlinarith only [hdb, hs, hb0, hd0]
    · rw [le_div_iff₀ hb0]; nlinarith only [hdb]
  have hVne : ∀ k, V k k ≠ 0 := fun k => norm_pos_iff.1 (hdk k).2.1
  refine ⟨hVne, ?_⟩
  set Δ : Fin (N + 1) → ℂ := fun k => ((‖V k k‖ : ℝ) : ℂ) / V k k with hΔ
  have hΔn : ∀ k, ‖Δ k‖ = 1 := by
    intro k
    have : ‖V k k‖ ≠ 0 := norm_ne_zero_iff.2 (hVne k)
    simp [hΔ, norm_div, this]
  have hΔdiag : ‖(diagonal Δ : CMat N)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => (hΔn k).le
  have hδ' : 0 ≤ δ + η ^ 2 / b := add_nonneg hδ0 (div_nonneg (sq_nonneg _) hb0.le)
  have hW : V * diagonal Δ - 1 = M * diagonal Δ +
      diagonal (fun k => ((‖V k k‖ : ℝ) : ℂ) - 1) := by
    have e1 : V * diagonal Δ = M * diagonal Δ + diagonal (fun k => ((‖V k k‖ : ℝ) : ℂ)) := by
      rw [hMdef, Matrix.sub_mul, Matrix.diagonal_mul_diagonal]
      have : (fun k => V k k * Δ k) = fun k => ((‖V k k‖ : ℝ) : ℂ) := by
        funext k; simp only [hΔ]; field_simp [hVne k]
      rw [this]; abel
    rw [e1, ← Matrix.diagonal_one]
    have : (diagonal fun k => ((‖V k k‖ : ℝ) : ℂ)) - (diagonal fun _ : Fin (N + 1) => (1 : ℂ)) =
        diagonal (fun k => ((‖V k k‖ : ℝ) : ℂ) - 1) := by
      rw [← Matrix.diagonal_sub]
    rw [add_sub_assoc, this]
  have hD : ‖(diagonal (fun k => ((‖V k k‖ : ℝ) : ℂ) - 1) : CMat N)‖ ≤ δ + η ^ 2 / b := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hδ').2 fun k => ?_
    have : ((‖V k k‖ : ℝ) : ℂ) - 1 = ((‖V k k‖ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := (hdk k).1
    have h2 := (hdk k).2.2
    have h3 : 0 ≤ η ^ 2 / b := div_nonneg (sq_nonneg _) hb0.le
    constructor <;> linarith only [h1, h2, h3, hb]
  have hWn : ‖V * diagonal Δ - 1‖ ≤ η + (δ + η ^ 2 / b) := by
    rw [hW]
    refine (norm_add_le _ _).trans (add_le_add ?_ hD)
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      calc ‖M‖ * ‖(diagonal Δ : CMat N)‖ ≤ η * 1 := mul_le_mul hM hΔdiag (norm_nonneg _) hη0
        _ = η := mul_one η)
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hkey : G * diagonal Δ - U = U * (V * diagonal Δ - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hVdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  rw [hkey]
  calc ‖U * (V * diagonal Δ - 1)‖ ≤ ‖U‖ * ‖V * diagonal Δ - 1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (η + (δ + η ^ 2 / b)) := by
        rw [norm_unitary_eq_one hU]; exact mul_le_mul_of_nonneg_left hWn zero_le_one
    _ = η + δ + η ^ 2 / b := by ring

/-- The prescribed-gauge column-norm step: `‖V - diag V‖ ≤ η` and `‖(G - U) e_k‖ ≤ δ` give `‖G - U‖ ≤ η + δ`. -/
theorem gauge_of_offdiag {U G : CMat N} {η δ : ℝ} (hU : Uᴴ * U = 1)
    (hM : ‖(Uᴴ * G) - diagonal (fun k => (Uᴴ * G) k k)‖ ≤ η)
    (hcol : ∀ k, thbColNorm (G - U) k ≤ δ) : ‖G - U‖ ≤ η + δ := by
  set V := Uᴴ * G with hVdef
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  have hδ0 : 0 ≤ δ := (thbColNorm_nonneg _ 0).trans (hcol 0)
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hVU : V - 1 = Uᴴ * (G - U) := by rw [Matrix.mul_sub, hU]
  have hD : ‖(diagonal (fun k => V k k - 1) : CMat N)‖ ≤ δ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hδ0).2 fun k => ?_
    have h1 : V k k - 1 = (Uᴴ * (G - U)) k k := by
      rw [← hVU]; simp
    rw [h1]
    refine le_trans ?_ (hcol k)
    have h2 : ‖(Uᴴ * (G - U)) k k‖ ^ 2 ≤ ∑ j, ‖(Uᴴ * (G - U)) j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖(Uᴴ * (G - U)) j k‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    rw [sum_sq_col_unitary_mul hU, ← thbColNorm_sq] at h2
    exact le_of_sq_le_sq (by simpa using h2) (thbColNorm_nonneg _ _)
  have hsplit : V - 1 = (V - diagonal (fun k => V k k)) + diagonal (fun k => V k k - 1) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
  have hkey : G - U = U * (V - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hVdef, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hkey]
  calc ‖U * (V - 1)‖ ≤ ‖U‖ * ‖V - 1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (η + δ) := by
        rw [norm_unitary_eq_one hU, hsplit]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hM hD)) zero_le_one
    _ = η + δ := one_mul _

/-! ### The criterion -/

/-- **Paper J `lem:thb-residual`, phases, explicit form** (separation data `γ/2`, `γ/4`; `ε ≥ ‖R‖`).  With `η = c_f ε/γ`,
`|‖G e_k‖ - 1| ≤ δ` and `η < 1 - δ`: `(U* G)_kk ≠ 0` and for `Δ_k = |V_kk|/V_kk`, `‖G Δ - U‖ ≤ η + δ + η²/(1 - δ)`. -/
theorem thb_residual_phase_explicit {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} {γ ε δ : ℝ} (hγ : 0 < γ)
    (hU : Uᴴ * U = 1) (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hsep : ∀ j k, j ≠ k → γ / 2 ≤ |X j - Y k|) (hdiag : ∀ k, |X k - Y k| ≤ γ / 4)
    (hε : ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ ≤ ε)
    (hcol : ∀ k, |thbColNorm G k - 1| ≤ δ) (hηδ : thbCf / γ * ε < 1 - δ) :
    (∀ k, (Uᴴ * G) k k ≠ 0) ∧
    ‖G * diagonal (fun k => ((‖(Uᴴ * G) k k‖ : ℝ) : ℂ) / (Uᴴ * G) k k) - U‖ ≤
      thbCf / γ * ε + δ + (thbCf / γ * ε) ^ 2 / (1 - δ) :=
  phase_of_offdiag hU (thb_residual_offdiag_sep hγ hU hX hsep hdiag hε) hcol hηδ

/-- **Paper J `lem:thb-residual`, phase form.**  Let `J = U Λ U*` (`U* U = 1`, `J U = U diag λ`) have eigenvalues separated by `γ`,
`|λ̂_k - λ_k| ≤ γ/4`, `G` arbitrary, `R = J G - G diag λ̂`, `η = c_f ‖R‖/γ`, and `δ` bound `|‖G e_k‖ - 1|`.  If
`δ + η < 1/2` there is a diagonal unitary `Δ` with `‖G Δ - U‖ ≤ η + δ + η²/(1 - δ)`.  (`C = c_f`, see the module docstring.) -/
theorem thb_residual_phase {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} {γ δ : ℝ} (hγ : 0 < γ)
    (hU : Uᴴ * U = 1) (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|) (hhat : ∀ k, |Y k - X k| ≤ γ / 4)
    (hcol : ∀ k, |thbColNorm G k - 1| ≤ δ)
    (hηδ : δ + thbCf / γ * ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ < 1 / 2) :
    ∃ d : Fin (N + 1) → ℂ, (∀ k, ‖d k‖ = 1) ∧
      ‖G * diagonal d - U‖ ≤ thbCf / γ * ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ + δ +
        (thbCf / γ * ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖) ^ 2 / (1 - δ) := by
  have hsep := sep_of_gap hgap hhat hγ
  have hdiag : ∀ k, |X k - Y k| ≤ γ / 4 := fun k => by rw [abs_sub_comm]; exact hhat k
  obtain ⟨hne, hb⟩ := thb_residual_phase_explicit hγ hU hX hsep hdiag le_rfl hcol (by linarith only [hηδ])
  refine ⟨fun k => ((‖(Uᴴ * G) k k‖ : ℝ) : ℂ) / (Uᴴ * G) k k, fun k => ?_, hb⟩
  have : ‖(Uᴴ * G) k k‖ ≠ 0 := norm_ne_zero_iff.2 (hne k)
  simp [norm_div, this]

/-- **Paper J `lem:thb-residual`, prescribed gauge.**  With the hypotheses on `J, U, λ, λ̂` as above and
`‖(G - U) e_k‖ ≤ δ` for every `k`: `‖G - U‖ ≤ η + δ`, `η = c_f ‖J G - G diag λ̂‖/γ`.  No phase change and no smallness
of `δ` is needed. -/
theorem thb_residual_gauge {J U G : CMat N} {X Y : Fin (N + 1) → ℝ} {γ δ : ℝ} (hγ : 0 < γ)
    (hU : Uᴴ * U = 1) (hX : J * U = U * diagonal (fun k => (X k : ℂ)))
    (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|) (hhat : ∀ k, |Y k - X k| ≤ γ / 4)
    (hcol : ∀ k, thbColNorm (G - U) k ≤ δ) :
    ‖G - U‖ ≤ thbCf / γ * ‖J * G - G * diagonal (fun k => (Y k : ℂ))‖ + δ :=
  gauge_of_offdiag hU (thb_residual_offdiag hγ hU hX hgap hhat) hcol

/-! ### The real case -/

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma cplx_mul (A B : Matrix n n ℝ) : cplx (A * B) = cplx A * cplx B := by
  ext i j; simp [cplx, Matrix.mul_apply]

private lemma cplx_sub (A B : Matrix n n ℝ) : cplx (A - B) = cplx A - cplx B := by
  ext i j; simp [cplx]

private lemma cplx_diagonal (x : n → ℝ) :
    cplx (diagonal x) = diagonal (fun k => (x k : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [cplx, Matrix.diagonal_apply, h]

private lemma cplx_conjTranspose (A : Matrix n n ℝ) : (cplx A)ᴴ = cplx Aᵀ := by
  ext i j; simp [cplx]

end Real

/-- **Paper J `lem:thb-residual`, prescribed gauge, over `ℝ`** (the case used for Theorem B over `ℝ`): `J, U, G` real
square matrices, `Uᵀ U = 1`, `J U = U diag λ`, eigenvalues separated by `γ`, `|λ̂_k - λ_k| ≤ γ/4`, and
`‖(G - U) e_k‖₂ ≤ δ` for every `k`.  Then `‖G - U‖ ≤ c_f ‖J G - G diag λ̂‖/γ + δ` (real `L²` operator norms). -/
theorem thb_residual_gauge_real {J U G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {X Y : Fin (N + 1) → ℝ} {γ δ : ℝ} (hγ : 0 < γ)
    (hU : Uᵀ * U = 1) (hX : J * U = U * diagonal X)
    (hgap : ∀ j k, j ≠ k → γ ≤ |X j - X k|) (hhat : ∀ k, |Y k - X k| ≤ γ / 4)
    (hcol : ∀ k, Real.sqrt (∑ i, (G i k - U i k) ^ 2) ≤ δ) :
    ‖G - U‖ ≤ thbCf / γ * ‖J * G - G * diagonal Y‖ + δ := by
  have hU' : (cplx U)ᴴ * cplx U = 1 := by
    rw [cplx_conjTranspose, ← cplx_mul, hU]; ext i j; by_cases h : i = j <;> simp [cplx, Matrix.one_apply, h]
  have hX' : cplx J * cplx U = cplx U * diagonal (fun k => (X k : ℂ)) := by
    rw [← cplx_mul, ← cplx_diagonal, ← cplx_mul, hX]
  have hcol' : ∀ k, thbColNorm (cplx G - cplx U) k ≤ δ := by
    intro k
    refine le_trans (le_of_eq ?_) (hcol k)
    unfold thbColNorm
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (cplx G - cplx U) i k = (((G i k - U i k : ℝ)) : ℂ) := by simp [cplx]
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := thb_residual_gauge (J := cplx J) (G := cplx G) (Y := Y) hγ hU' hX' hgap hhat hcol'
  rw [← cplx_sub, norm_cplx] at h
  have e : cplx J * cplx G - cplx G * diagonal (fun k => (Y k : ℂ)) = cplx (J * G - G * diagonal Y) := by
    rw [cplx_sub, cplx_mul, cplx_mul, cplx_diagonal]
  rw [e, norm_cplx] at h
  exact h

end FormalResearch.JacobiEigenvectors.TheoremB

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_multiplier

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_offdiag

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_phase

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_phase_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_phase_explicit

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_gauge

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_gauge_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.thb_residual_gauge_real
