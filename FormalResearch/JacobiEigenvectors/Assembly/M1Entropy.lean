module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Assembly.M1ThmB
public import FormalResearch.MatrixAnalysis.Spectral.EntropyOcc

/-!
# Paper J, `rem:thb-entropy` at `m = 1`: entropy of the polar-factor correlation

Source: `rem:thb-entropy` (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`), with `eq:thb-frob` and `lem:thb-polar`.
Inputs: `thmB_m1_of_softHalfAt` (thm:B at `m = 1`, finite-cover form `ThmBOnCover`), and the matrix bounds `entropy_occ_bound`
and `entropy_occ_eq_charpoly` (`MatrixAnalysis/Spectral/EntropyOcc.lean`).

Statement (`thbEntropy_m1_of_softHalfAt`).  Under the hypotheses of `thmB_m1_of_softHalfAt` (`K` compact, `HypOn F K`, `DM F K 3` and the soft-half
input `SoftHalfAt F K 1`), there are finitely many chart bundles and constants `C`, `hm` with `C h < 1` at `h = hm`, such
that for every `μ ∈ K`, a piece `Kα i ∋ μ`, every `N` with `h = F.step N ≤ hm`, and every eigen-system `(Xs, Um)` of the
Jacobi matrix at `μ`:
* the polar factor `Ũ = thbPolar Ĝ` of the jet matrix `Ĝ = compMatrix` is orthogonal and `‖Ũ - Um‖ ≤ 2 C h`
  (operator norm, as in `thmB_m1_of_softHalfAt`);
* for every orthogonal projection `P` of rank `≤ p`, and every occupation `F = Fh Fh` with `Fh`, `Gh` symmetric and
  `Fh² + Gh² = 1` (so `Fh = F^{1/2}`, `Gh = (I - F)^{1/2}`),
  `|S(Ũ) - S(Um)| ≤ 4 π C √p √(L h)`, where
  `S(X) = ∑_j h_b(λ_j(P X F Xᵀ P))` is the sum of the binary entropies `h_b = Real.binEntropy` over the roots of the
  characteristic polynomial of `P X F Xᵀ P` (all `N + 1` eigenvalues, with multiplicity).

Proof chain.  `entropy_occ_bound` bounds `|S(Um) - S(Ũ)|` by `4 (π/2) √p ‖Um - Ũ‖_F`; `entropy_occ_eq_charpoly` identifies
the entropy with the roots of `P X F Xᵀ P`.  The Frobenius norm is bounded by the operator norm through
`‖M‖_F² ≤ (N+1) ‖M‖²` (`frobSq_le_card_mul_l2_sq`).  With `(N+1) h = L`, `√(N+1) h = √(L h)`.

Rate.  `‖Ũ - Um‖_F ≤ √(N+1) · 2 C h = 2 C √(L/h) h`, so the error is `4π C √(pL) h^{1/2}`.  This is the paper's
`C_m √(pL) h^{m-1/2}` at `m = 1`, and for `p = O(h⁻¹)` it is `O(1) = O(h^{m-1})` at `m = 1`.  The paper derives
`eq:thb-frob` from column bounds; here the Frobenius estimate comes from the operator-norm conclusion of `thmB_m1_of_softHalfAt`
via `‖·‖_F ≤ √n ‖·‖_op`, with the same `√(N+1)` factor, so the rate is unchanged.

Scope and limitations.
* Real matrices; `m = 1` only.  General `m` needs `thmB` at order `m` (the paper's remark is for general `m`).
* `SoftHalfAt F K 1` is the standing input of M1, not discharged here.
* The constant is `4π C √L` with `C` the constant of `ThmBOnCover` at `m = 1`; it is not optimised.
* `p` is arbitrary in the bound; `p = O(h⁻¹)` is an extra substitution by the reader.
* `rem:thb-entropy` does not write out `S`; we take `S(X) = ∑ h_b(λ_j)` with natural logarithms (`Real.binEntropy`).
* Not covered: the per-angle bound `max_j |θ_j - θ̃_j| ≤ (π/√2) ‖Ũ - U‖_op`, the Rényi entropies, and the
  W1 `O(h^m log(1/h))` refinement for sharp fillings.
-/

@[expose] public section

noncomputable section

universe u

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
  FormalResearch.JacobiEigenvectors.TheoremB
open Real
open scoped Matrix.Norms.L2Operator MatrixOrder Matrix

section Polar

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The polar factor `G (Gᵀ G)^{-1/2}` of a real square matrix, in the form used by `ThmBOnCover`. -/
def thbPolar (G : Matrix d d ℝ) : Matrix d d ℝ := G * (CFC.sqrt (Gᵀ * G))⁻¹

/-- Operator to Frobenius: `∑_{ij} M_ij² ≤ card(d) ‖M‖²` for the spectral (`L2`) norm. -/
theorem frobSq_le_card_mul_l2_sq (M : Matrix d d ℝ) :
    ∑ i, ∑ j, M i j ^ 2 ≤ (Fintype.card d : ℝ) * ‖M‖ ^ 2 := by
  have hcol : ∀ j : d, ∑ i, M i j ^ 2 ≤ ‖M‖ ^ 2 := by
    intro j
    have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℝ))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hx : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [mul_pow, hx, one_pow, mul_one, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.mulVec_single_one, PiLp.single_apply] using hsq
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, M i j ^ 2 ≤ ∑ _j : d, ‖M‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = (Fintype.card d : ℝ) * ‖M‖ ^ 2 := by simp

/-- A matrix within operator distance `r` of `U` has Frobenius norm at most `√card(d) · r`. -/
theorem sqrt_frob_le_of_norm_le (U Q : Matrix d d ℝ) {r : ℝ} (h : ‖Q - U‖ ≤ r) :
    √(∑ i, ∑ j, (U - Q) i j ^ 2) ≤ √(Fintype.card d : ℝ) * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  have hn : ‖U - Q‖ ≤ r := by rwa [norm_sub_rev]
  have h2 : ∑ i, ∑ j, (U - Q) i j ^ 2 ≤ (Fintype.card d : ℝ) * r ^ 2 :=
    (frobSq_le_card_mul_l2_sq (U - Q)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (Nat.cast_nonneg _))
  calc √(∑ i, ∑ j, (U - Q) i j ^ 2) ≤ √((Fintype.card d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt h2
    _ = √(Fintype.card d : ℝ) * r := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr]

/-- **Entropy stability in the Frobenius norm** (`rem:thb-entropy`, the matrix step): for orthogonal `Um` and `Q`
with `‖Q - Um‖ ≤ r`, the entropies of `P Um F Umᵀ P` and `P Q F Qᵀ P` differ by at most `2π √p · √card(d) · r`.
This is `entropy_occ_bound` with `entropy_occ_eq_charpoly` and the operator-to-Frobenius step. -/
theorem entropy_polar_frob (P Um Q Fh Gh : Matrix d d ℝ) (p : ℕ) (hPt : Pᵀ = P) (hP2 : P * P = P)
    (hrank : P.rank ≤ p) (hUm : Umᵀ * Um = 1) (hQ : Qᵀ * Q = 1) (hFt : Fhᵀ = Fh) (hGt : Ghᵀ = Gh)
    (hFG : Fh * Fh + Gh * Gh = 1) {r : ℝ} (hr : ‖Q - Um‖ ≤ r) :
    |((P * Um * (Fh * Fh) * Umᵀ * P).charpoly.roots.map Real.binEntropy).sum -
        ((P * Q * (Fh * Fh) * Qᵀ * P).charpoly.roots.map Real.binEntropy).sum| ≤
      4 * (π / 2) * √(p : ℝ) * (√(Fintype.card d : ℝ) * r) := by
  have hent := FormalResearch.MatrixAnalysis.Spectral.entropy_occ_bound P hPt hP2 p hrank Um Q Fh Gh hUm hQ
    hFt hGt hFG
  rw [FormalResearch.MatrixAnalysis.Spectral.entropy_occ_eq_charpoly P hPt hP2 Um Fh Gh hUm hFt hGt hFG,
    FormalResearch.MatrixAnalysis.Spectral.entropy_occ_eq_charpoly P hPt hP2 Q Fh Gh hQ hFt hGt hFG] at hent
  exact hent.trans (mul_le_mul_of_nonneg_left (sqrt_frob_le_of_norm_le Um Q hr) (by positivity))

end Polar

section Rate

variable {Par : Type u}

/-- `√(N+1) · h = √(L h)` for the step `h = L / (N+1)`. -/
theorem sqrt_card_mul_step (F : SymbolFamily Par) (N : ℕ) :
    √((Fintype.card (Fin (N + 1)) : ℕ) : ℝ) * F.step N = √(F.L * F.step N) := by
  have hpos : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hL : F.L = F.step N * ((N : ℝ) + 1) := by
    unfold SymbolFamily.step FormalResearch.JB.stepSize
    exact (div_mul_cancel₀ F.L (by positivity)).symm
  rw [Fintype.card_fin, hL, show F.step N * ((N : ℝ) + 1) * F.step N =
    ((N : ℝ) + 1) * (F.step N * F.step N) by ring]
  push_cast
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity), Real.sqrt_mul_self hpos.le]

end Rate

section Headline

variable {Par : Type u} [TopologicalSpace Par]
variable {F : SymbolFamily Par} {K : Set Par}

/-- **rem:thb-entropy at `m = 1`** (Paper J, `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`).

Under the hypotheses of `thmB_m1_of_softHalfAt`, there are finitely many chart bundles on compact pieces `Kα i ⊆ K` covering `K`, and
constants `C`, `hm` with `C * hm < 1`, such that for every `μ ∈ K` there is a piece `Kα i ∋ μ` with: for every `N`
with `F.step N ≤ hm` and every eigen-system `(Xs, Um)` of `F.jacobiMat μ N`, the polar factor `Ũ = thbPolar Ĝ` of the
jet matrix `Ĝ = compMatrix (CI i) (midSplice (CI i)) μ N Xs` is orthogonal, `‖Ũ - Um‖ ≤ 2 C h` (`h = F.step N`), and
for every orthogonal projection `P` of rank `≤ p` and every occupation pair `Fh, Gh` (symmetric, `Fh² + Gh² = 1`),

  `|S(Ũ) - S(Um)| ≤ 4 π C √p √(L h)`,

where `S(X)` is the sum of `Real.binEntropy` over the roots of the characteristic polynomial of `P X (Fh Fh) Xᵀ P`.
This is the rate `O(h^{m-1/2})` of the remark at `m = 1` (`√p h^{1/2}` for each `p`; `O(1)` for `p = O(h⁻¹)`).

Scope: real matrices, `m = 1`.  Standing input (not discharged): `SoftHalfAt F K 1`.  The Frobenius step uses the
operator-norm conclusion of `thmB_m1_of_softHalfAt` and `‖·‖_F² ≤ (N+1) ‖·‖_op²`; the paper's `eq:thb-frob` gives the same
`√(N+1)` factor from column bounds.  The constant is not optimised.  Not covered: the per-angle bound, Rényi
entropies, and the `log(1/h)` refinement for sharp fillings. -/
theorem thbEntropy_m1_of_softHalfAt [RegularSpace Par] (hK : IsCompact K) (hH : HypOn F K) (hD : StdDM F K 1)
    (hsoft : SoftHalfAt F K 1) :
    ∃ (ι : Type u) (_ : Finite ι) (Kα : ι → Set Par) (t0α : ι → ℝ)
      (CI : ∀ i, ChartInputs F (Kα i) 1 (t0α i) 1 2 pcU pcV pcCs.1 pcCs.2),
      K ⊆ ⋃ i, Kα i ∧ (∀ i, Kα i ⊆ K) ∧ (∀ i, IsCompact (Kα i)) ∧ (∀ i, 0 < t0α i) ∧
      ∃ C hm : ℝ, 0 < hm ∧ C * hm < 1 ∧ ∀ μ ∈ K, ∃ i, μ ∈ Kα i ∧ ∀ N : ℕ, F.step N ≤ hm →
        ∀ (Xs : Fin (N + 1) → ℝ) (Um : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
          IsEigenSystem (F.jacobiMat μ N) Xs Um →
          (thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs))ᵀ *
              thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) = 1 ∧
          ‖thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) - Um‖ ≤ 2 * C * F.step N ∧
          ∀ (p : ℕ) (P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), Pᵀ = P → P * P = P → P.rank ≤ p →
            ∀ Fh Gh : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, Fhᵀ = Fh → Ghᵀ = Gh → Fh * Fh + Gh * Gh = 1 →
              |((P * Um * (Fh * Fh) * Umᵀ * P).charpoly.roots.map Real.binEntropy).sum -
                  ((P * thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) * (Fh * Fh) *
                    (thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs))ᵀ * P).charpoly.roots.map
                      Real.binEntropy).sum| ≤
                4 * π * C * √(p : ℝ) * √(F.L * F.step N) := by
  obtain ⟨ι, hι, Kα, t0α, CI, h1, h2, h3, h4, h5⟩ := thmB_m1_of_softHalfAt hK hH hD hsoft
  refine ⟨ι, hι, Kα, t0α, CI, h1, h2, h3, h4, ?_⟩
  obtain ⟨C, hm, hm0, hCm, hall⟩ := h5
  refine ⟨C, hm, hm0, by simpa using hCm, fun μ hμ => ?_⟩
  obtain ⟨i, hi, hb⟩ := hall μ hμ
  refine ⟨i, hi, fun N hN Xs Um hE => ?_⟩
  obtain ⟨-, hQorth, hQ⟩ := hb N hN Xs Um hE
  have hQ' : ‖thbPolar (compMatrix (CI i) (midSplice (CI i)) μ N Xs) - Um‖ ≤ 2 * C * F.step N := by
    rw [pow_one] at hQ
    exact hQ
  refine ⟨hQorth, hQ', fun p P hPt hP2 hrank Fh Gh hFt hGt hFG => ?_⟩
  have hbd := entropy_polar_frob P Um _ Fh Gh p hPt hP2 hrank hE.orth hQorth hFt hGt hFG hQ'
  refine hbd.trans (le_of_eq ?_)
  rw [← sqrt_card_mul_step F N]
  ring

end Headline

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.frobSq_le_card_mul_l2_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.frobSq_le_card_mul_l2_sq

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.entropy_polar_frob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.entropy_polar_frob

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.thbEntropy_m1_of_softHalfAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.Charts.thbEntropy_m1_of_softHalfAt

end FormalResearch.JacobiEigenvectors.Charts
