module

public import FormalResearch.MatrixAnalysis.Spectral.AngleMirsky

/-!
# Entropy of the angles: Lipschitz bound and the entropy perturbation bound

Namespace `FormalResearch.MatrixAnalysis.Spectral`.  Claim class: **proved** (no hypothesis beyond those
stated, no new axiom).

Paper: `rem:thb-entropy` of Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`), the matrix core.
Here `φ(θ) = h_b(sin² θ)` with `h_b = Real.binEntropy` (`h_b(x) = -x log x - (1-x) log(1-x)`).

* `abs_binEntropy_sin_sq_sub_le` (step 2): `|φ u - φ v| ≤ 4 |u - v|` for `u, v ∈ [0, π/2]`.  The
  derivative of `φ` is `4 sin θ cos θ log(cot θ)` on `(0, π/2)`, bounded by `4` there; the bound is
  obtained by the mean value theorem on subintervals (`exists_hasDerivAt_eq_slope`).  The constant `4` is not sharp.
* `sv_eq_zero_of_rank_le`: if `rank P ≤ p` then `σ_i(P Z) = 0` for `i ≥ p`, so at most `p` angles
  `arcsin σ_i(P Z)` are nonzero.
* `entropy_angle_bound` (step 3): for isometries `Z, Z'` with `Zᵀ Z = 1 = Z'ᵀ Z'`, `card n ≤ card m`, and
  an orthogonal projection `P` with `rank P ≤ p`,
  `|S - S'| ≤ 4 (π/2) √p √(∑_{jk} (Z - Z')_{jk}²)`, where
  `S = ∑_{i < D} φ(arcsin σ_i(P Z))` and `S'` likewise with `Z'`, `D = card n`.
  The proof is Cauchy–Schwarz over the at most `p` indices where the angles are nonzero, with the
  Lipschitz step and `angle_frobenius_bound`.  The constant is `L (π/2) √p` with `L = 4` (so `√p`, not
  `√(2p)`).

Not formalised here: the `F^{1/2}` blocks, the purity/filling statements, the operator-norm variant, the
Rényi entropies, and the `h^{m-1}` rate, all of which need Theorems A or B of the paper.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis.Spectral

open Matrix Real

section Lipschitz

/-- The derivative of `θ ↦ h_b(sin² θ)` on `(0, π/2)`: `(log(1 - sin²θ) - log(sin²θ)) · 2 sin θ cos θ`. -/
theorem hasDerivAt_binEntropy_sin_sq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    HasDerivAt (fun t => Real.binEntropy (Real.sin t ^ 2))
      ((Real.log (1 - Real.sin θ ^ 2) - Real.log (Real.sin θ ^ 2)) *
        (2 * Real.sin θ * Real.cos θ)) θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hsq : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have := (Real.hasDerivAt_sin θ).pow 2
    convert this using 1
    push_cast
    ring
  have hlt : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, pow_pos hc 2]
  have hb := Real.hasDerivAt_binEntropy (p := Real.sin θ ^ 2) (pow_pos hs 2).ne' hlt.ne
  exact HasDerivAt.comp θ hb hsq

/-- The derivative of `θ ↦ h_b(sin² θ)` is bounded by `4` on `(0, π/2)`. -/
theorem abs_deriv_binEntropy_sin_sq_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    |(Real.log (1 - Real.sin θ ^ 2) - Real.log (Real.sin θ ^ 2)) *
      (2 * Real.sin θ * Real.cos θ)| ≤ 4 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have e1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hid := Real.sin_sq_add_cos_sq θ
  rw [e1, Real.log_pow, Real.log_pow]
  push_cast
  set s := Real.sin θ with hs_def
  set c := Real.cos θ with hc_def
  have hs0 : s ≠ 0 := hs.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hg1 : Real.log c - Real.log s ≤ c / s - 1 := by
    rw [← Real.log_div hc0 hs0]
    exact Real.log_le_sub_one_of_pos (div_pos hc hs)
  have hg2 : Real.log s - Real.log c ≤ s / c - 1 := by
    rw [← Real.log_div hs0 hc0]
    exact Real.log_le_sub_one_of_pos (div_pos hs hc)
  have hsc : 0 < s * c := mul_pos hs hc
  have e2 : (c / s - 1) * (s * c) = c ^ 2 - s * c := by
    field_simp
  have e3 : (s / c - 1) * (s * c) = s ^ 2 - s * c := by
    field_simp
  have hup : (Real.log c - Real.log s) * (s * c) ≤ c ^ 2 - s * c := by
    have := mul_le_mul_of_nonneg_right hg1 hsc.le
    linarith
  have hlo : -(s ^ 2 - s * c) ≤ (Real.log c - Real.log s) * (s * c) := by
    have := mul_le_mul_of_nonneg_right hg2 hsc.le
    have hh : (Real.log c - Real.log s) * (s * c) = -((Real.log s - Real.log c) * (s * c)) := by ring
    linarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hval : (2 * Real.log c - 2 * Real.log s) * (2 * s * c) =
      4 * ((Real.log c - Real.log s) * (s * c)) := by ring
  rw [hval, abs_le]
  constructor <;> linarith

/-- **Entropy Lipschitz bound (step 2).**  For `u, v ∈ [0, π/2]`,
`|h_b(sin² u) - h_b(sin² v)| ≤ 4 |u - v|`, `h_b = Real.binEntropy`. -/
theorem abs_binEntropy_sin_sq_sub_le (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ π / 2) (hv0 : 0 ≤ v)
    (hv1 : v ≤ π / 2) :
    |Real.binEntropy (Real.sin u ^ 2) - Real.binEntropy (Real.sin v ^ 2)| ≤ 4 * |u - v| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ π / 2 →
      |Real.binEntropy (Real.sin b ^ 2) - Real.binEntropy (Real.sin a ^ 2)| ≤ 4 * (b - a) := by
    intro a b ha hab hb
    have hcont : ContinuousOn (fun t => Real.binEntropy (Real.sin t ^ 2)) (Set.Icc a b) :=
      (Real.binEntropy_continuous.comp (by fun_prop : Continuous fun t : ℝ => Real.sin t ^ 2)).continuousOn
    obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_eq_slope
      (fun t => Real.binEntropy (Real.sin t ^ 2))
      (fun θ => (Real.log (1 - Real.sin θ ^ 2) - Real.log (Real.sin θ ^ 2)) *
        (2 * Real.sin θ * Real.cos θ))
      hab hcont (fun x hx => hasDerivAt_binEntropy_sin_sq (by linarith [hx.1]) (by linarith [hx.2]))
    have hb4 := abs_deriv_binEntropy_sin_sq_le (θ := c) (by linarith [hc.1]) (by linarith [hc.2])
    have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have hfb : Real.binEntropy (Real.sin b ^ 2) - Real.binEntropy (Real.sin a ^ 2) =
        ((Real.log (1 - Real.sin c ^ 2) - Real.log (Real.sin c ^ 2)) *
          (2 * Real.sin c * Real.cos c)) * (b - a) := by
      rw [hder, div_mul_cancel₀ _ hne]
    rw [hfb, abs_mul, abs_of_pos (sub_pos.2 hab)]
    exact mul_le_mul_of_nonneg_right hb4 (by linarith)
  rcases lt_trichotomy u v with h | h | h
  · have huv : |u - v| = v - u := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    rw [huv, abs_sub_comm]
    exact key u v hu0 h hv1
  · subst h
    simp
  · rw [abs_of_pos (sub_pos.2 h)]
    exact key v u hv0 h hu1

end Lipschitz

section Rank

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The rank of `P` is the dimension of the range of `toEuclideanLin P`. -/
theorem rank_eq_finrank_range_toEuclideanLin (P : Matrix m m ℝ) :
    P.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin P)) := by
  rw [Matrix.rank_eq_finrank_range_toLin P (EuclideanSpace.basisFun m ℝ).toBasis
    (EuclideanSpace.basisFun m ℝ).toBasis, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- **Rank cut-off for the singular values.**  If `rank P ≤ p`, then `σ_i(P Z) = 0` for all `i ≥ p`. -/
theorem sv_eq_zero_of_rank_le (P : Matrix m m ℝ) (Z : Matrix m n ℝ) (p : ℕ) (hrank : P.rank ≤ p)
    (i : ℕ) (hi : p ≤ i) : matSingularValues (P * Z) i = 0 := by
  by_cases hin : Fintype.card n ≤ i
  · exact sv_eq_zero_nat _ i hin
  have hin' : i < Fintype.card n := not_le.mp hin
  have hN : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  have hmul : Matrix.toEuclideanLin (P * Z) = Matrix.toEuclideanLin P ∘ₗ Matrix.toEuclideanLin Z :=
    Matrix.toLpLin_mul 2 2 2 P Z
  have hrange : LinearMap.range (Matrix.toEuclideanLin (P * Z)) ≤
      LinearMap.range (Matrix.toEuclideanLin P) := by
    rw [hmul]
    exact LinearMap.range_comp_le_range _ _
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (P * Z))) ≤ p := by
    have := Submodule.finrank_mono hrange
    rw [← rank_eq_finrank_range_toEuclideanLin] at this
    omega
  have hker := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (P * Z))
  rw [hN] at hker
  have hW : Fintype.card n - i ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (P * Z))) := by
    omega
  have hle : (Matrix.toEuclideanLin (P * Z)).singularValues i ≤ 0 := by
    apply singularValues_le_of_subspace (Matrix.toEuclideanLin (P * Z)) hN le_rfl
      (⟨i, hin'⟩ : Fin (Fintype.card n)) hW
    intro x hx
    rw [LinearMap.mem_ker.mp hx]
    simp
  have hnn := matSingularValues_nonneg' (P * Z) i
  have hval : matSingularValues (P * Z) i = (Matrix.toEuclideanLin (P * Z)).singularValues i := rfl
  rw [hval]
  exact le_antisymm hle (by rw [← hval]; exact hnn)

end Rank

section Entropy

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Entropy perturbation bound (matrix core of `rem:thb-entropy`, step 3).**  Let `Z, Z'` be isometries
(`Zᵀ Z = 1`, `Z'ᵀ Z' = 1`, `card n ≤ card m`) and `P` an orthogonal projection (`Pᵀ = P`, `P * P = P`) with
`rank P ≤ p`.  With `D = card n` and `φ(θ) = h_b(sin² θ)`, `h_b = Real.binEntropy`, the angle sums
`S = ∑_{i<D} φ(arcsin σ_i(P Z))`, `S' = ∑_{i<D} φ(arcsin σ_i(P Z'))` satisfy
`|S - S'| ≤ 4 (π/2) √p √(∑_{jk} (Z - Z')_{jk}²)`.
Here `4` is the Lipschitz constant of `φ` on `[0, π/2]` (`abs_binEntropy_sin_sq_sub_le`); `√p` is the
Cauchy–Schwarz factor over the at most `p` nonzero angles (`sv_eq_zero_of_rank_le`).  Scope: `ℝ` only;
the statement is the angle-sum form of the remark, not its `C̃_P`/`C_P` correlation-matrix form. -/
theorem entropy_angle_bound (P : Matrix m m ℝ) (hPt : Pᵀ = P) (hP2 : P * P = P) (p : ℕ)
    (hrank : P.rank ≤ p) (Z Z' : Matrix m n ℝ) (hZ : Zᵀ * Z = 1) (hZ' : Z'ᵀ * Z' = 1)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    |(∑ i ∈ Finset.range (Fintype.card n),
        Real.binEntropy (Real.sin (Real.arcsin (matSingularValues (P * Z) i)) ^ 2)) -
      ∑ i ∈ Finset.range (Fintype.card n),
        Real.binEntropy (Real.sin (Real.arcsin (matSingularValues (P * Z') i)) ^ 2)| ≤
      4 * (π / 2) * √(p : ℝ) * √(∑ j, ∑ k, (Z - Z') j k ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  set a : ℕ → ℝ := fun i => Real.binEntropy (Real.sin (Real.arcsin (matSingularValues (P * Z) i)) ^ 2) -
    Real.binEntropy (Real.sin (Real.arcsin (matSingularValues (P * Z') i)) ^ 2) with ha
  have hsq : ∀ i, a i ^ 2 ≤ 16 * (Real.arcsin (matSingularValues (P * Z) i) -
      Real.arcsin (matSingularValues (P * Z') i)) ^ 2 := by
    intro i
    have h := abs_binEntropy_sin_sq_sub_le (Real.arcsin (matSingularValues (P * Z) i))
      (Real.arcsin (matSingularValues (P * Z') i))
      (Real.arcsin_nonneg.mpr (matSingularValues_nonneg' (P * Z) i))
      (Real.arcsin_le_pi_div_two _)
      (Real.arcsin_nonneg.mpr (matSingularValues_nonneg' (P * Z') i))
      (Real.arcsin_le_pi_div_two _)
    have h2 : a i ^ 2 ≤ (4 * |Real.arcsin (matSingularValues (P * Z) i) -
        Real.arcsin (matSingularValues (P * Z') i)|) ^ 2 := by
      rw [← sq_abs (a i)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, sq_abs] at h2
    linarith
  have hzero : ∀ i, p ≤ i → a i = 0 := by
    intro i hi
    simp only [ha, sv_eq_zero_of_rank_le P Z p hrank i hi, sv_eq_zero_of_rank_le P Z' p hrank i hi,
      Real.arcsin_zero, Real.sin_zero, zero_pow two_ne_zero, Real.binEntropy_zero, sub_self]
  set T := (Finset.range (Fintype.card n)).filter (fun i => i < p) with hTdef
  have hsum_eq : ∑ i ∈ Finset.range (Fintype.card n), a i = ∑ i ∈ T, a i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x hx hnot
    exact hzero x (not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)))
  have hT : (T.card : ℝ) ≤ p := by
    have : T.card ≤ p := by
      calc T.card ≤ (Finset.range p).card :=
            Finset.card_le_card (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        _ = p := Finset.card_range p
    exact_mod_cast this
  have hAng := angle_frobenius_bound P hPt hP2 Z Z' hZ hZ' hmn
  have hA2 : ∑ i ∈ Finset.range (Fintype.card n), a i ^ 2 ≤
      16 * ((π / 2) ^ 2 * ∑ j, ∑ k, (Z - Z') j k ^ 2) := by
    calc ∑ i ∈ Finset.range (Fintype.card n), a i ^ 2
        ≤ ∑ i ∈ Finset.range (Fintype.card n), 16 * (Real.arcsin (matSingularValues (P * Z) i) -
            Real.arcsin (matSingularValues (P * Z') i)) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = 16 * ∑ i ∈ Finset.range (Fintype.card n), (Real.arcsin (matSingularValues (P * Z) i) -
            Real.arcsin (matSingularValues (P * Z') i)) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 16 * ((π / 2) ^ 2 * ∑ j, ∑ k, (Z - Z') j k ^ 2) :=
            mul_le_mul_of_nonneg_left hAng (by norm_num)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hF0 : 0 ≤ ∑ j, ∑ k, (Z - Z') j k ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsqS : (∑ i ∈ Finset.range (Fintype.card n), a i) ^ 2 ≤
      (4 * (π / 2)) ^ 2 * p * ∑ j, ∑ k, (Z - Z') j k ^ 2 := by
    rw [hsum_eq]
    calc (∑ i ∈ T, a i) ^ 2 ≤ (T.card : ℝ) * ∑ i ∈ T, a i ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (p : ℝ) * ∑ i ∈ T, a i ^ 2 :=
          mul_le_mul_of_nonneg_right hT (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ ≤ (p : ℝ) * (16 * ((π / 2) ^ 2 * ∑ j, ∑ k, (Z - Z') j k ^ 2)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => sq_nonneg _)).trans hA2) hp0
      _ = (4 * (π / 2)) ^ 2 * p * ∑ j, ∑ k, (Z - Z') j k ^ 2 := by ring
  have hT0 : 0 ≤ 4 * (π / 2) * √(p : ℝ) * √(∑ j, ∑ k, (Z - Z') j k ^ 2) := by positivity
  have hy : (4 * (π / 2)) ^ 2 * (p : ℝ) * ∑ j, ∑ k, (Z - Z') j k ^ 2 =
      (4 * (π / 2) * √(p : ℝ) * √(∑ j, ∑ k, (Z - Z') j k ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt hF0]
    ring
  calc |∑ i ∈ Finset.range (Fintype.card n), a i|
      ≤ √((4 * (π / 2)) ^ 2 * (p : ℝ) * ∑ j, ∑ k, (Z - Z') j k ^ 2) := Real.abs_le_sqrt hsqS
    _ = 4 * (π / 2) * √(p : ℝ) * √(∑ j, ∑ k, (Z - Z') j k ^ 2) := by
        rw [hy, Real.sqrt_sq hT0]

end Entropy

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.abs_binEntropy_sin_sq_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.abs_binEntropy_sin_sq_sub_le

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.sv_eq_zero_of_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.sv_eq_zero_of_rank_le

/-- info: 'FormalResearch.MatrixAnalysis.Spectral.entropy_angle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.Spectral.entropy_angle_bound

end FormalResearch.MatrixAnalysis.Spectral
