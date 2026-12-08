module

public import FormalResearch.MatrixAnalysis.JacobiOpPolar

/-!
# Polar factor: the residual bound (Paper J, `lem:thb-polar`, `eq:thb-polar-residual`)

Source: Paper J, `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Lemma `lem:thb-polar`, last display;
the proof is in `app_thmB.tex`.

Statement (`jop_polar_residual`): let `G` be a real square matrix with `∀ x, s‖x‖ ≤ ‖Gx‖` for some `s > 0`
(so `s ≤ σ_min(G)`, with equality for the best such `s`), and let `J`, `Λ` be real symmetric. The polar
factor `Q = G (GᵀG)^{-1/2}`, which is `jop_polarMatrix G` (the package's polar factor, `JacobiOpPolar`), obeys
`‖J Q − Q Λ‖ ≤ ‖J G − G Λ‖ / s`, in the operator norm.  With `s = σ_min(G)` this is the paper's bound.

Scope: any finite index type (the paper's `Fin D` is a case).  The hypothesis is the lower bound `s` on `σ_min`
rather than singular values, so the statement is at least as strong as the paper's for each admissible `s`.
Proof route: not the paper's Sylvester integral `∫₀^∞ e^{-tS} C e^{-tS} dt`.  Writing `S = QᵀG` (symmetric,
positive semidefinite, `S ≥ s`), `A = QᵀJQ`, `B = A − Λ` and `R = JG − GΛ`, one has `J Q − Q Λ = Q B` and the
Sylvester identity `S B + B S = C + Cᵀ` with `C = QᵀR`.  For a unit eigenvector `f` of the symmetric `B`
with eigenvalue `μ`, pairing the identity with `f` gives `μ⟪Sf, f⟫ = ⟪Qf, Rf⟫`, so `|μ| s ≤ ‖R‖`.  The
eigenvalue bound for `B` gives `‖B‖ ≤ ‖R‖ / s` (Parseval in an orthonormal eigenbasis of `B`).  The
constant is the paper's `1/σ_min`; the factor `2` of the paper's `‖D‖ ≤ 2‖C‖` does not appear.

Classes: proved (no hypothesis beyond the statement; axioms `[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric operator whose eigenvalues on unit eigenvectors are bounded by `c ≥ 0` has norm `≤ c`.
Proof: expand `‖Bx‖²` and `‖x‖²` in an orthonormal eigenbasis of `B`. -/
lemma jop_res_norm_le_of_eigen (B : V →ₗ[ℝ] V) (hB : B.IsSymmetric) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (f : V) (μ : ℝ), ‖f‖ = 1 → B f = μ • f → |μ| ≤ c) (x : V) :
    ‖B x‖ ≤ c * ‖x‖ := by
  classical
  set N := Module.finrank ℝ V with hN
  set b := hB.eigenvectorBasis (rfl : Module.finrank ℝ V = N) with hb
  set μ := hB.eigenvalues (rfl : Module.finrank ℝ V = N) with hμ
  have hBb : ∀ k, B (b k) = μ k • b k := fun k => hB.apply_eigenvectorBasis rfl k
  have hμc : ∀ k, μ k ^ 2 ≤ c ^ 2 := fun k => by
    have h1 := h (b k) (μ k) (b.orthonormal.1 k) (hBb k)
    nlinarith [abs_nonneg (μ k), sq_abs (μ k)]
  -- Parseval: `‖y‖² = ∑ ⟪y, b_k⟫²`.
  have hnorm2 : ∀ y : V, ‖y‖ ^ 2 = ∑ k, (inner ℝ y (b k)) ^ 2 := by
    intro y
    have h2 := b.sum_inner_mul_inner y y
    rw [real_inner_self_eq_norm_sq] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (b k) y, sq]
  have e1 : ∀ k, inner ℝ (B x) (b k) = μ k * inner ℝ x (b k) := fun k => by
    rw [hB x (b k), hBb k, real_inner_smul_right]
  have hBx : ‖B x‖ ^ 2 = ∑ k, (μ k * inner ℝ x (b k)) ^ 2 := by
    rw [hnorm2 (B x)]
    exact Finset.sum_congr rfl fun k _ => by rw [e1 k]
  have hle : ‖B x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [hBx, mul_pow, hnorm2 x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hμc k) (sq_nonneg _)
  nlinarith [norm_nonneg (B x), mul_nonneg hc (norm_nonneg x)]

/-- For a symmetric positive semidefinite operator `S` with `s‖x‖ ≤ ‖Sx‖`, every unit vector satisfies
`s ≤ ⟪Sf, f⟫`.  Proof: in an orthonormal eigenbasis `e_k` (eigenvalues `ρ_k`), `ρ_k = ⟪Se_k, e_k⟫ ≥ 0` and
`ρ_k = ‖Se_k‖ ≥ s`, and `⟪Sf, f⟫ = ∑ ρ_k ⟪e_k, f⟫² ≥ s ∑ ⟪e_k, f⟫² = s`. -/
lemma jop_res_le_inner_of_eigen (S : V →ₗ[ℝ] V) (hS : S.IsSymmetric) {s : ℝ}
    (hpos : ∀ x, 0 ≤ inner ℝ (S x) x) (hlow : ∀ x, s * ‖x‖ ≤ ‖S x‖) (f : V) (hf : ‖f‖ = 1) :
    s ≤ inner ℝ (S f) f := by
  classical
  set N := Module.finrank ℝ V with hN
  set e := hS.eigenvectorBasis (rfl : Module.finrank ℝ V = N) with he
  set ρ := hS.eigenvalues (rfl : Module.finrank ℝ V = N) with hρdef
  have heig : ∀ k, S (e k) = ρ k • e k := fun k => hS.apply_eigenvectorBasis rfl k
  have hρ : ∀ k, s ≤ ρ k := by
    intro k
    have hnn : 0 ≤ ρ k := by
      have h2 := hpos (e k)
      rw [heig k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 k] at h2
      linarith
    have h1 := hlow (e k)
    rw [heig k, norm_smul, e.orthonormal.1 k, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hnn, mul_one] at h1
    exact h1
  have hexp : inner ℝ (S f) f = ∑ k, ρ k * (inner ℝ f (e k)) ^ 2 := by
    have h3 := e.sum_inner_mul_inner (S f) f
    rw [← h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : inner ℝ (S f) (e k) = ρ k * inner ℝ f (e k) := by
      rw [hS f (e k), heig k, real_inner_smul_right]
    rw [h4, real_inner_comm (e k) f]
    ring
  have hone : ∑ k, (inner ℝ f (e k)) ^ 2 = 1 := by
    have h5 := e.sum_inner_mul_inner f f
    rw [real_inner_self_eq_norm_sq, hf, one_pow] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (e k) f, sq]
  rw [hexp]
  calc s = ∑ k, s * (inner ℝ f (e k)) ^ 2 := by
        rw [← Finset.mul_sum, hone, mul_one]
    _ ≤ ∑ k, ρ k * (inner ℝ f (e k)) ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hρ k) (sq_nonneg _)

end Abstract

section MatrixResidual

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma jop_res_toLin_mul (A B : Matrix n n ℝ) :
    toEuclideanLin (A * B) = toEuclideanLin A ∘ₗ toEuclideanLin B :=
  Matrix.toLpLin_mul_same (p := 2) A B

lemma jop_res_toLin_transpose (M : Matrix n n ℝ) :
    toEuclideanLin Mᵀ = LinearMap.adjoint (toEuclideanLin M) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- A real symmetric matrix is a symmetric operator. -/
lemma jop_res_isSymm (M : Matrix n n ℝ) (hM : Mᵀ = M) : (toEuclideanLin M).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.2 (by
    show Mᴴ = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM])

/-- A real matrix with `s‖x‖ ≤ ‖Gx‖` for some `s > 0` is injective. -/
lemma jop_res_injective_of_lower {G : Matrix n n ℝ} {s : ℝ} (hs : 0 < s)
    (hG : ∀ x : EuclideanSpace ℝ n, s * ‖x‖ ≤ ‖toEuclideanLin G x‖) :
    Function.Injective (toEuclideanLin G) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := hG x
  rw [hx, norm_zero] at h
  have h3 : ‖x‖ ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  exact norm_le_zero_iff.mp h3

/-- Core of the residual bound, with `G = Q S` (`Q` orthogonal, `S` positive semidefinite). -/
lemma jop_res_core {G Q S J Λ : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (hGS : G = Q * S) (hS : S.PosSemidef)
    (hJ : Jᵀ = J) (hΛ : Λᵀ = Λ) {s : ℝ} (hs : 0 < s)
    (hlow : ∀ x : EuclideanSpace ℝ n, s * ‖x‖ ≤ ‖toEuclideanLin G x‖) (x : EuclideanSpace ℝ n) :
    ‖toEuclideanLin (J * Q - Q * Λ) x‖ ≤ ‖J * G - G * Λ‖ / s * ‖x‖ := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have hQ' : ∀ X : Matrix n n ℝ, Qᵀ * (Q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  -- the operators
  have hSsym : S.IsHermitian := hS.isHermitian
  have hSt : Sᵀ = S := by
    have := hSsym.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hSop : (toEuclideanLin S).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hS.isHermitian
  have hSpos : ∀ y : EuclideanSpace ℝ n, 0 ≤ inner ℝ (toEuclideanLin S y) y := fun y => by
    have := (Matrix.isPositive_toEuclideanLin_iff.2 hS).2 y
    simpa using this
  -- lower bound on S, from G = Q S and Q an isometry
  have hlowS : ∀ y : EuclideanSpace ℝ n, s * ‖y‖ ≤ ‖toEuclideanLin S y‖ := by
    intro y
    have h1 := hlow y
    rw [hGS, jop_res_toLin_mul, LinearMap.comp_apply, jop_norm_orth hQ] at h1
    exact h1
  set B : Matrix n n ℝ := Qᵀ * J * Q - Λ with hBdef
  have hAsym : (Qᵀ * J * Q)ᵀ = Qᵀ * J * Q := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ, Matrix.mul_assoc]
  have hBsym : Bᵀ = B := by
    rw [hBdef, Matrix.transpose_sub, hAsym, hΛ]
  have hBop : (toEuclideanLin B).IsSymmetric := jop_res_isSymm B hBsym
  -- the Sylvester identity: S B + B S = C + Cᵀ, with C = Qᵀ R and R = J G − G Λ
  set R : Matrix n n ℝ := J * G - G * Λ with hRdef
  have hCR : Qᵀ * R = Qᵀ * J * Q * S - S * Λ := by
    rw [hRdef, hGS, Matrix.mul_sub]
    simp only [Matrix.mul_assoc, hQ']
  have hTR : (Qᵀ * R)ᵀ = S * (Qᵀ * J * Q) - Λ * S := by
    rw [hCR, Matrix.transpose_sub, Matrix.transpose_mul (Qᵀ * J * Q) S,
      Matrix.transpose_mul S Λ, hAsym, hSt, hΛ]
  have hId : S * B + B * S = Qᵀ * R + (Qᵀ * R)ᵀ := by
    rw [hTR, hCR, hBdef]
    noncomm_ring
  -- eigenvector identity: if `B f = μ f` and `‖f‖ = 1`, then `μ ⟪Sf, f⟫ = ⟪Rf, Qf⟫`
  have hkey : ∀ (f : EuclideanSpace ℝ n) (μ : ℝ), toEuclideanLin B f = μ • f →
      μ * inner ℝ (toEuclideanLin S f) f = inner ℝ (toEuclideanLin R f) (toEuclideanLin Q f) := by
    intro f μ hf
    have h1 : toEuclideanLin (S * B + B * S) f =
        toEuclideanLin S (toEuclideanLin B f) + toEuclideanLin B (toEuclideanLin S f) := by
      rw [map_add, jop_res_toLin_mul, jop_res_toLin_mul]; rfl
    have h2 : toEuclideanLin (Qᵀ * R + (Qᵀ * R)ᵀ) f =
        toEuclideanLin (Qᵀ * R) f + LinearMap.adjoint (toEuclideanLin (Qᵀ * R)) f := by
      rw [map_add, jop_res_toLin_transpose]; rfl
    have h3 : toEuclideanLin (Qᵀ * R) f =
        LinearMap.adjoint (toEuclideanLin Q) (toEuclideanLin R f) := by
      rw [jop_res_toLin_mul, jop_res_toLin_transpose]; rfl
    have hE : toEuclideanLin S (toEuclideanLin B f) + toEuclideanLin B (toEuclideanLin S f) =
        toEuclideanLin (Qᵀ * R) f + LinearMap.adjoint (toEuclideanLin (Qᵀ * R)) f := by
      rw [← h1, ← h2, hId]
    rw [hf, map_smul] at hE
    have hI := congrArg (fun v => inner ℝ v f) hE
    simp only [inner_add_left, real_inner_smul_left] at hI
    have hsym1 : inner ℝ (toEuclideanLin B (toEuclideanLin S f)) f =
        inner ℝ (toEuclideanLin S f) (toEuclideanLin B f) := hBop _ _
    rw [hsym1, hf, real_inner_smul_right] at hI
    have ea : inner ℝ (LinearMap.adjoint (toEuclideanLin (Qᵀ * R)) f) f =
        inner ℝ (toEuclideanLin (Qᵀ * R) f) f := by
      rw [LinearMap.adjoint_inner_left, real_inner_comm]
    have eb : inner ℝ (toEuclideanLin (Qᵀ * R) f) f =
        inner ℝ (toEuclideanLin R f) (toEuclideanLin Q f) := by
      rw [h3, LinearMap.adjoint_inner_left]
    rw [ea, eb] at hI
    linarith
  -- norm bound for B on unit eigenvectors: |μ| ≤ ‖R‖ / s
  have hbound : ∀ (f : EuclideanSpace ℝ n) (μ : ℝ), ‖f‖ = 1 → toEuclideanLin B f = μ • f →
      |μ| ≤ ‖R‖ / s := by
    intro f μ hf1 hf
    have hk := hkey f μ hf
    have hsf := jop_res_le_inner_of_eigen (toEuclideanLin S) hSop hSpos hlowS f hf1
    have hnn : 0 ≤ inner ℝ (toEuclideanLin S f) f := le_trans hs.le hsf
    have hRf : ‖toEuclideanLin R f‖ ≤ ‖R‖ := by
      have := jop_norm_apply_le R f
      rwa [hf1, mul_one] at this
    have hQf : ‖toEuclideanLin Q f‖ = 1 := by rw [jop_norm_orth hQ, hf1]
    have hcs : |inner ℝ (toEuclideanLin R f) (toEuclideanLin Q f)| ≤ ‖R‖ := by
      calc |inner ℝ (toEuclideanLin R f) (toEuclideanLin Q f)|
          ≤ ‖toEuclideanLin R f‖ * ‖toEuclideanLin Q f‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖R‖ := by rw [hQf, mul_one]; exact hRf
    have hmain : |μ| * s ≤ ‖R‖ := by
      have hab : |μ * inner ℝ (toEuclideanLin S f) f| = |μ| * inner ℝ (toEuclideanLin S f) f := by
        rw [abs_mul, abs_of_nonneg hnn]
      calc |μ| * s ≤ |μ| * inner ℝ (toEuclideanLin S f) f :=
            mul_le_mul_of_nonneg_left hsf (abs_nonneg _)
        _ = |μ * inner ℝ (toEuclideanLin S f) f| := hab.symm
        _ = |inner ℝ (toEuclideanLin R f) (toEuclideanLin Q f)| := by rw [hk]
        _ ≤ ‖R‖ := hcs
    rw [le_div_iff₀ hs]
    exact hmain
  have hBn := jop_res_norm_le_of_eigen (toEuclideanLin B) hBop (div_nonneg (norm_nonneg _) hs.le)
    hbound x
  have hQB : J * Q - Q * Λ = Q * B := by
    rw [hBdef, Matrix.mul_sub, ← Matrix.mul_assoc Q (Qᵀ * J) Q, ← Matrix.mul_assoc Q Qᵀ J, hQQ,
      Matrix.one_mul]
  rw [hQB, jop_res_toLin_mul, LinearMap.comp_apply, jop_norm_orth hQ]
  exact hBn

/-- **Residual bound** (Paper J, `lem:thb-polar`, `eq:thb-polar-residual`, operator norm).
Let `G` be a real square matrix with `s‖x‖ ≤ ‖Gx‖` for all `x`, for some `s > 0` (so `s ≤ σ_min(G)`).
Let `J`, `Λ` be real symmetric.  Then the polar factor `Q = jop_polarMatrix G` (`G (GᵀG)^{-1/2}`, the
package's polar factor) satisfies `‖J Q − Q Λ‖ ≤ ‖J G − G Λ‖ / s`.  For `s = σ_min(G)` this is the paper's
bound.  The index type is any finite type; the injectivity of `G` is derived from `s > 0`. -/
theorem jop_polar_residual (G J Λ : Matrix n n ℝ) (hJ : Jᵀ = J) (hΛ : Λᵀ = Λ) {s : ℝ} (hs : 0 < s)
    (hG : ∀ x : EuclideanSpace ℝ n, s * ‖x‖ ≤ ‖toEuclideanLin G x‖) :
    ‖J * jop_polarMatrix G (jop_res_injective_of_lower hs hG) -
        jop_polarMatrix G (jop_res_injective_of_lower hs hG) * Λ‖ ≤ ‖J * G - G * Λ‖ / s := by
  have hinj := jop_res_injective_of_lower hs hG
  have hQ := jop_polarMatrix_orth G hinj
  have hP := jop_polarMatrix_posSemidef G hinj
  have hQQ : jop_polarMatrix G hinj * (jop_polarMatrix G hinj)ᵀ = 1 := mul_eq_one_comm.1 hQ
  have hGS : G = jop_polarMatrix G hinj * ((jop_polarMatrix G hinj)ᵀ * G) := by
    rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  refine jop_norm_le_of_apply _ (div_nonneg (norm_nonneg _) hs.le) fun x => ?_
  exact jop_res_core hQ hGS hP hJ hΛ hs hG x

/-- info: 'FormalResearch.MatrixAnalysis.jop_polar_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.jop_polar_residual

end MatrixResidual

end FormalResearch.MatrixAnalysis
