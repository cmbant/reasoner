module

public import FormalResearch.MatrixAnalysis.HilbertInequality

/-!
# Paper J `lem:thb-hilbert`: weighted form, reversal, restrictions and perturbed denominators

Paper J (`Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, Lemma `lem:thb-hilbert`; proof in
`app_thmB.tex`, "Proof of Lemma lem:thb-hilbert", second paragraph).  Completes the case `β = 0`
of `HilbertInequality.lean` (`separated_inverse_gap_norm`), which is used as the unweighted input.

Main results.

* `weighted_gap_norm_general`: for an injective position map `m : ι → ℕ` (`m ≥ 1`) on a finite type,
  `|X_j - X_k| ≥ c h |m_j - m_k|`, `|X̂_k - X_k| ≤ c h/4` and `|β| < 1/2`, the matrix
  `(m_j/m_k)^β h/(X_j - X̂_k)` (`j ≠ k`, zero diagonal) has `L²` operator norm at most
  `weightedConst β / c`, with `weightedConst β = 2π + 16 + (8/3)(1/(1/4 - β²) + 4)`.
* `weighted_inverse_gap_norm` / `weighted_inverse_gap_norm_restrict`: the paper's form on
  `Fin (N+1)`: `‖diag(w) K̂ diag(w)⁻¹‖ ≤ C_β/c` for `w_j = (1+j)^β` or `w_j = (1+N-j)^β`
  (`IsFwdOrRev m`), perturbed denominators (`X̂ = X` allowed), and for arbitrary row and column
  restrictions `R, S ⊆ Fin (N+1)` (a `Matrix.submatrix` on subtypes, rows and columns independent).
  `weighted_inverse_gap_norm_forward`/`_reversed` give the two weights written out, and
  `perturbed_inverse_gap_norm` the unweighted perturbed case.

Proof (not the paper's dyadic blocks; shorter, and all constants explicit).  Write
`M = K₀ + E`, with `K₀ = (h/(X_j - X_k))` bounded by `separated_inverse_gap_norm_of_injective`, and
split `E` by the *near* set `m_k ≤ 2 m_j`, `m_j ≤ 2 m_k`.  On near pairs
`|(m_j/m_k)^β - 1| ≤ 2|m_j - m_k|/m_j` (`abs_rpow_div_sub_one_le`) and
`|K̂ - K₀| ≤ 1/(3c (m_j-m_k)²)`, so the entries are `O(1/(c m_j))` plus a summable `1/d²` tail and the
plain Schur test applies (a near row has at most `2 m_j` entries).  On far pairs
`|E_jk| ≤ (8/(3c)) ((m_j/m_k)^β + 1)/max(m_j, m_k)`, and the Schur test with the test function
`m^{-1/2}` (`schur_test_weighted`, `far_sum`) gives `C_β = 1/(1/4 - β²)`; here `|β| < 1/2` is
exactly what makes the two power sums `∑ l^{-1/2-β}` and `∑ l^{-3/2-β}` converge.  This replaces the
paper's Hilbert-Schmidt bound on far dyadic blocks and the Schur test on block norms.

Scope.  More general than the paper: arbitrary finite index types with an injective integer position
map, and explicit constants.  Not stated here: sharpness of `|β| < 1/2`.
-/

@[expose] public section

namespace FormalResearch.MatrixAnalysis

open Real
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### Schur test with test functions -/

section Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Schur test with test functions.** If `∑_j |A_ij| t_j ≤ R s_i` and `∑_i |A_ij| s_i ≤ C t_j`
for positive `s, t`, then `‖A‖ ≤ √(R C)`.  (With `s = t = 1` this is `schur_test`.) -/
theorem schur_test_weighted (A : Matrix m n ℝ) {s : m → ℝ} {t : n → ℝ}
    (ht : ∀ j, 0 < t j) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |A i j| * t j ≤ R * s i) (hcol : ∀ j, ∑ i, |A i j| * s i ≤ C * t j) :
    ‖A‖ ≤ √(R * C) := by
  refine l2_opNorm_le_of_mulVec A (Real.sqrt_nonneg _) fun x => ?_
  rw [← Real.sqrt_mul (mul_nonneg hR hC)]
  apply Real.sqrt_le_sqrt
  have hrow2 : ∀ i, (A.mulVec x i) ^ 2 ≤ R * s i * ∑ j, |A i j| / t j * x j ^ 2 := fun i => by
    have h1 : |A.mulVec x i| ≤ ∑ j, |A i j| * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (abs_mul _ _).le)
    have e1 : ∀ j, √(|A i j| * t j) * (√(|A i j| / t j) * |x j|) = |A i j| * |x j| := fun j => by
      rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (ht j).le)]
      have : |A i j| * t j * (|A i j| / t j) = |A i j| * |A i j| := by
        field_simp [(ht j).ne']
      rw [this, Real.sqrt_mul_self (abs_nonneg _)]
    have e2 : ∀ j, √(|A i j| * t j) ^ 2 = |A i j| * t j := fun j =>
      Real.sq_sqrt (mul_nonneg (abs_nonneg _) (ht j).le)
    have e3 : ∀ j, (√(|A i j| / t j) * |x j|) ^ 2 = |A i j| / t j * x j ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (abs_nonneg _) (ht j).le), sq_abs]
    have h2 : (∑ j, |A i j| * |x j|) ^ 2 ≤ (∑ j, |A i j| * t j) * ∑ j, |A i j| / t j * x j ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(|A i j| * t j))
        (fun j => √(|A i j| / t j) * |x j|)
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j,
        Finset.sum_congr rfl fun j _ => e3 j] at this
      exact this
    have hnn : 0 ≤ ∑ j, |A i j| / t j * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (abs_nonneg _) (ht j).le) (sq_nonneg _)
    calc (A.mulVec x i) ^ 2 = |A.mulVec x i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |A i j| * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ R * s i * ∑ j, |A i j| / t j * x j ^ 2 := mul_le_mul_of_nonneg_right (hrow i) hnn
  calc ∑ i, (A.mulVec x i) ^ 2 ≤ ∑ i, R * s i * ∑ j, |A i j| / t j * x j ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow2 i
    _ = R * ∑ j, x j ^ 2 / t j * ∑ i, |A i j| * s i := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ R * ∑ j, x j ^ 2 / t j * (C * t j) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hcol j) (div_nonneg (sq_nonneg _) (ht j).le)) hR
    _ = R * C * ∑ j, x j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [(ht j).ne']

end Operator

/-! ### Power sums -/

/-- Bernoulli: `(u - 1)^a ≤ u^a - a u^(a-1)` for `0 ≤ a ≤ 1`, `u ≥ 1`. -/
lemma rpow_pred_bernoulli {a u : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu : 1 ≤ u) :
    (u - 1) ^ a ≤ u ^ a - a * u ^ (a - 1) := by
  have hu0 : 0 < u := by linarith only [hu]
  have h := rpow_one_add_le_one_add_mul_self (s := -1 / u)
    (by rw [le_div_iff₀ hu0]; linarith only [hu]) ha0 ha1
  have h1 : 0 ≤ 1 + -1 / u := by
    have : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
    linarith only [this, show -1 / u = -(1 / u) by ring]
  have e : u - 1 = u * (1 + -1 / u) := by field_simp; ring
  rw [e, Real.mul_rpow hu0.le h1, Real.rpow_sub_one hu0.ne']
  calc u ^ a * (1 + -1 / u) ^ a ≤ u ^ a * (1 + a * (-1 / u)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu0.le _)
    _ = u ^ a - a * (u ^ a / u) := by ring

/-- `∑_{l=1}^n l^(a-1) ≤ n^a / a` for `0 < a ≤ 1`. -/
lemma sum_rpow_head {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 n, (l : ℝ) ^ (a - 1) ≤ (n : ℝ) ^ a / a := by
  induction n with
  | zero => simp [Real.zero_rpow ha0.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := rpow_pred_bernoulli (a := a) (u := ((n + 1 : ℕ) : ℝ)) ha0.le ha1 (by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast this)
    have e : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [e] at h
    have h2 : (((n + 1 : ℕ) : ℝ)) ^ (a - 1) ≤ ((((n + 1 : ℕ) : ℝ)) ^ a - (n : ℝ) ^ a) / a := by
      rw [le_div_iff₀ ha0]; linarith only [h]
    calc _ ≤ (n : ℝ) ^ a / a + ((((n + 1 : ℕ) : ℝ)) ^ a - (n : ℝ) ^ a) / a := add_le_add ih h2
      _ = _ := by ring

/-- `∑_{l=n+1}^L l^(-(1+b)) ≤ (n^(-b) - L^(-b))/b` for `0 < b ≤ 1`, `1 ≤ n ≤ L`. -/
lemma sum_rpow_tail_aux {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 1 ≤ n) (L : ℕ)
    (hL : n ≤ L) :
    ∑ l ∈ Finset.Ioc n L, (l : ℝ) ^ (-(1 + b)) ≤ ((n : ℝ) ^ (-b) - (L : ℝ) ^ (-b)) / b := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ L hnL ih =>
    rw [Finset.sum_Ioc_succ_top hnL]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hn.trans hnL
    set u : ℝ := ((L + 1 : ℕ) : ℝ) with hu
    have hu1 : u = (L : ℝ) + 1 := by rw [hu]; push_cast; ring
    have hu0 : 0 < u := by rw [hu1]; linarith only [hL1]
    have hL0 : 0 < (L : ℝ) := by linarith only [hL1]
    have h := rpow_pred_bernoulli (a := b) (u := u) hb0.le hb1 (by rw [hu1]; linarith only [hL1])
    have e : u - 1 = L := by rw [hu1]; ring
    rw [e, Real.rpow_sub_one hu0.ne'] at h
    set P : ℝ := u ^ b with hP
    set Q : ℝ := (L : ℝ) ^ b with hQ
    have hP0 : 0 < P := Real.rpow_pos_of_pos hu0 _
    have hQ0 : 0 < Q := Real.rpow_pos_of_pos hL0 _
    have hPQ : Q ≤ P := by
      have : 0 ≤ b * (P / u) := by positivity
      linarith only [h, this]
    have e1 : u ^ (-(1 + b)) = 1 / (u * P) := by
      rw [Real.rpow_neg hu0.le, Real.rpow_add hu0, Real.rpow_one]; simp [hP]
    have e2 : (L : ℝ) ^ (-b) = 1 / Q := by rw [Real.rpow_neg hL0.le]; simp [hQ]
    have e3 : u ^ (-b) = 1 / P := by rw [Real.rpow_neg hu0.le]; simp [hP]
    have h' : b * P ≤ (P - Q) * u := by
      have h1 : b * (P / u) ≤ P - Q := by linarith only [h]
      have h2 : b * (P / u) * u = b * P := by field_simp
      nlinarith only [h1, h2, hu0]
    have key : b * (1 / (u * P)) ≤ 1 / Q - 1 / P := by
      rw [div_sub_div _ _ hQ0.ne' hP0.ne', ← div_eq_mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h', hPQ, hP0, hQ0, hb0, mul_le_mul_of_nonneg_left hPQ (mul_nonneg hb0.le hP0.le)]
    have key2 : 1 / (u * P) ≤ (1 / Q - 1 / P) / b := by
      rw [le_div_iff₀ hb0, mul_comm]; exact key
    rw [e1, e3]
    rw [e2] at ih
    calc _ ≤ ((n : ℝ) ^ (-b) - 1 / Q) / b + (1 / Q - 1 / P) / b := add_le_add ih key2
      _ = _ := by ring

/-- The far-kernel sum `∑_l (n/l)^γ / max(n,l) · l^(-1/2) ≤ C_γ n^(-1/2)` over distinct positive
integers `l`, for `|γ| < 1/2` and `C_γ = 1/(1/4 - γ²)` (the test-function estimate for the Schur test). -/
lemma far_sum {γ : ℝ} (hγ : |γ| < 1 / 2) {n : ℕ} (hn : 1 ≤ n) (T : Finset ℕ)
    (hT : ∀ l ∈ T, 1 ≤ l) :
    ∑ l ∈ T, ((n : ℝ) / l) ^ γ / max (n : ℝ) l * (l : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ 1 / (1 / 4 - γ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hγ1, hγ2⟩ := abs_lt.mp hγ
  have ha0 : 0 < 1 / 2 - γ := by linarith only [hγ2]
  have hb0 : 0 < 1 / 2 + γ := by linarith only [hγ1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set F : ℕ → ℝ := fun l => ((n : ℝ) / l) ^ γ / max (n : ℝ) l * (l : ℝ) ^ (-(1 / 2 : ℝ)) with hF
  have hlow : ∀ l : ℕ, 1 ≤ l → l ≤ n → F l = (n : ℝ) ^ (γ - 1) * (l : ℝ) ^ ((1 / 2 - γ) - 1) := by
    intro l hl1 hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    have hle : (l : ℝ) ≤ n := by exact_mod_cast hl
    simp only [hF]
    rw [max_eq_left hle, Real.div_rpow hn0.le hl0.le, Real.rpow_sub_one hn0.ne',
      show (1 / 2 - γ) - 1 = (-γ) + (-(1 / 2)) by ring, Real.rpow_add hl0, Real.rpow_neg hl0.le γ]
    ring
  have hhigh : ∀ l : ℕ, n < l → F l = (n : ℝ) ^ γ * (l : ℝ) ^ (-(1 + (1 / 2 + γ))) := by
    intro l hl
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    have hle : (n : ℝ) ≤ l := by exact_mod_cast hl.le
    simp only [hF]
    rw [max_eq_right hle, Real.div_rpow hn0.le hl0.le,
      show -(1 + (1 / 2 + γ)) = (-γ) + (-1) + (-(1 / 2)) by ring, Real.rpow_add hl0,
      Real.rpow_add hl0, Real.rpow_neg hl0.le γ, Real.rpow_neg_one]
    ring
  have hFnn : ∀ l, 0 ≤ F l := fun l => by
    simp only [hF]; positivity
  show ∑ l ∈ T, F l ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not T (fun l => l ≤ n)]
  have h1 : ∑ l ∈ T.filter (fun l => l ≤ n), F l ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 - γ) := by
    calc ∑ l ∈ T.filter (fun l => l ≤ n), F l
        = ∑ l ∈ T.filter (fun l => l ≤ n),
            (n : ℝ) ^ (γ - 1) * (l : ℝ) ^ ((1 / 2 - γ) - 1) :=
          Finset.sum_congr rfl fun l hl => by
            obtain ⟨hlT, hln⟩ := Finset.mem_filter.mp hl
            exact hlow l (hT l hlT) hln
      _ ≤ ∑ l ∈ Finset.Icc 1 n, (n : ℝ) ^ (γ - 1) * (l : ℝ) ^ ((1 / 2 - γ) - 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            obtain ⟨hlT, hln⟩ := Finset.mem_filter.mp hl
            exact Finset.mem_Icc.mpr ⟨hT l hlT, hln⟩
          · intro l _ _; positivity
      _ = (n : ℝ) ^ (γ - 1) * ∑ l ∈ Finset.Icc 1 n, (l : ℝ) ^ ((1 / 2 - γ) - 1) := by
          rw [Finset.mul_sum]
      _ ≤ (n : ℝ) ^ (γ - 1) * ((n : ℝ) ^ (1 / 2 - γ) / (1 / 2 - γ)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_head ha0 (by linarith only [hγ1]) n)
            (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 - γ) := by
          rw [← mul_div_assoc, ← Real.rpow_add hn0]; congr 2; ring
  have h2 : ∑ l ∈ T.filter (fun l => ¬ l ≤ n), F l ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 + γ) := by
    set L := max n (T.sup id) with hL
    calc ∑ l ∈ T.filter (fun l => ¬ l ≤ n), F l
        = ∑ l ∈ T.filter (fun l => ¬ l ≤ n),
            (n : ℝ) ^ γ * (l : ℝ) ^ (-(1 + (1 / 2 + γ))) :=
          Finset.sum_congr rfl fun l hl => by
            obtain ⟨hlT, hln⟩ := Finset.mem_filter.mp hl
            exact hhigh l (not_le.mp hln)
      _ ≤ ∑ l ∈ Finset.Ioc n L, (n : ℝ) ^ γ * (l : ℝ) ^ (-(1 + (1 / 2 + γ))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            obtain ⟨hlT, hln⟩ := Finset.mem_filter.mp hl
            exact Finset.mem_Ioc.mpr ⟨not_le.mp hln,
              (Finset.le_sup (f := id) hlT).trans (le_max_right _ _)⟩
          · intro l _ _; positivity
      _ = (n : ℝ) ^ γ * ∑ l ∈ Finset.Ioc n L, (l : ℝ) ^ (-(1 + (1 / 2 + γ))) := by
          rw [Finset.mul_sum]
      _ ≤ (n : ℝ) ^ γ * (((n : ℝ) ^ (-(1 / 2 + γ)) - (L : ℝ) ^ (-(1 / 2 + γ))) / (1 / 2 + γ)) :=
          mul_le_mul_of_nonneg_left
            (sum_rpow_tail_aux hb0 (by linarith only [hγ2]) hn L (le_max_left _ _))
            (Real.rpow_nonneg hn0.le _)
      _ ≤ (n : ℝ) ^ γ * ((n : ℝ) ^ (-(1 / 2 + γ)) / (1 / 2 + γ)) := by
          gcongr
          have : 0 ≤ (L : ℝ) ^ (-(1 / 2 + γ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          linarith only [this]
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 + γ) := by
          rw [← mul_div_assoc, ← Real.rpow_add hn0]; congr 2; ring
  have hab : 1 / (1 / 4 - γ ^ 2) = 1 / (1 / 2 - γ) + 1 / (1 / 2 + γ) := by
    rw [show 1 / 4 - γ ^ 2 = (1 / 2 - γ) * (1 / 2 + γ) by ring,
      div_add_div _ _ ha0.ne' hb0.ne']
    congr 1; ring
  calc _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 - γ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 + γ) :=
        add_le_add h1 h2
    _ = _ := by rw [hab]; ring

/-! ### Scalar estimates for the kernel entries -/

/-- Near diagonal the weight ratio is close to `1`: for `y ≤ 2x`, `x ≤ 2y`, `|β| ≤ 1/2`,
`|(x/y)^β - 1| ≤ 2|x - y|/x`. -/
lemma abs_rpow_div_sub_one_le {x y β : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : y ≤ 2 * x)
    (h2 : x ≤ 2 * y) (hβ : |β| ≤ 1 / 2) : |(x / y) ^ β - 1| ≤ 2 * |x - y| / x := by
  have hxy : 0 < x / y := div_pos hx hy
  have hyx : 0 < y / x := div_pos hy hx
  have hup : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos hxy
  have hlo : 1 - y / x ≤ Real.log (x / y) := by
    have := Real.log_le_sub_one_of_pos hyx
    rw [show x / y = (y / x)⁻¹ by rw [inv_div], Real.log_inv]
    linarith only [this]
  have e1 : x / y - 1 = (x - y) / y := by field_simp
  have e2 : 1 - y / x = (x - y) / x := by field_simp
  have hb1 : |Real.log (x / y)| ≤ 1 := by
    have a1 : x / y ≤ 2 := by rw [div_le_iff₀ hy]; linarith only [h2]
    have a2 : y / x ≤ 2 := by rw [div_le_iff₀ hx]; linarith only [h1]
    rw [abs_le]; constructor <;> linarith only [hup, hlo, a1, a2]
  have hb2 : |Real.log (x / y)| ≤ 2 * |x - y| / x := by
    rcases le_total y x with hyx' | hxy'
    · have h0 : 0 ≤ Real.log (x / y) := Real.log_nonneg ((one_le_div hy).mpr hyx')
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx')]
      calc Real.log (x / y) ≤ (x - y) / y := by linarith only [hup, e1]
        _ ≤ 2 * (x - y) / x := by
          rw [div_le_div_iff₀ hy hx]; nlinarith only [h2, sub_nonneg.mpr hyx', hx, hy]
    · have h0 : Real.log (x / y) ≤ 0 := Real.log_nonpos hxy.le ((div_le_one hy).mpr hxy')
      rw [abs_of_nonpos h0, abs_of_nonpos (sub_nonpos.mpr hxy')]
      calc -Real.log (x / y) ≤ -((x - y) / x) := by linarith only [hlo, e2]
        _ ≤ 2 * -(x - y) / x := by
          rw [← neg_div, div_le_div_iff_of_pos_right hx]
          linarith only [sub_nonpos.mpr hxy']
  rw [Real.rpow_def_of_pos hxy]
  have ht : |Real.log (x / y) * β| ≤ 1 := by
    rw [abs_mul]; nlinarith only [hb1, hβ, abs_nonneg β, abs_nonneg (Real.log (x / y))]
  refine (Real.abs_exp_sub_one_le ht).trans ?_
  rw [abs_mul]
  have : |Real.log (x / y)| * |β| ≤ (2 * |x - y| / x) * (1 / 2) :=
    mul_le_mul hb2 hβ (abs_nonneg _) (by positivity)
  linarith only [this]

/-- Perturbed-denominator estimates: `A = X_j - X̂_k`, `B = X_j - X_k`, `d = |p_j - p_k| ≥ 1`. -/
lemma gap_perturb {A B c h d : ℝ} (hc : 0 < c) (hh : 0 < h) (hd : 1 ≤ d)
    (hB : c * h * d ≤ |B|) (hAB : |A - B| ≤ c * h / 4) :
    |h / A| ≤ 4 / (3 * c * d) ∧ |h / B| ≤ 1 / (c * d) ∧
      |h / A - h / B| ≤ 1 / (3 * c * d ^ 2) := by
  have hch : 0 < c * h := mul_pos hc hh
  have hd0 : 0 < d := by linarith only [hd]
  have hchd : 0 < c * h * d := by positivity
  have hA : 3 / 4 * (c * h * d) ≤ |A| := by
    have h1 := abs_sub_abs_le_abs_sub B A
    rw [abs_sub_comm B A] at h1
    nlinarith only [h1, hB, hAB, hch, hd]
  have hA0 : 0 < |A| := by linarith only [hA, hchd]
  have hB0 : 0 < |B| := by linarith only [hB, hchd]
  have hA' : A ≠ 0 := abs_pos.mp hA0
  have hB' : B ≠ 0 := abs_pos.mp hB0
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hh, div_le_div_iff₀ hA0 (by positivity)]
    nlinarith only [hA, hh, hc, hd0]
  · rw [abs_div, abs_of_pos hh, div_le_div_iff₀ hB0 (by positivity)]
    nlinarith only [hB, hh, hc, hd0]
  · rw [show h / A - h / B = h * (B - A) / (A * B) by field_simp, abs_div, abs_mul, abs_mul,
      abs_of_pos hh, abs_sub_comm B A, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : h * |A - B| ≤ h * (c * h / 4) := mul_le_mul_of_nonneg_left hAB hh.le
    have h2 : 3 / 4 * (c * h * d) * (c * h * d) ≤ |A| * |B| :=
      mul_le_mul hA hB hchd.le hA0.le
    nlinarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * c * d ^ 2), h2]

/-- Entry estimate for near pairs `ν ≤ 2μ`, `μ ≤ 2ν`. -/
lemma entry_near {μ ν A B c h β : ℝ} (hc : 0 < c) (hh : 0 < h) (hμ : 1 ≤ μ) (hν : 1 ≤ ν)
    (hd : 1 ≤ |μ - ν|) (hβ : |β| ≤ 1 / 2) (h1 : ν ≤ 2 * μ) (h2 : μ ≤ 2 * ν)
    (hB : c * h * |μ - ν| ≤ |B|) (hAB : |A - B| ≤ c * h / 4) :
    |(μ / ν) ^ β * (h / A) - h / B| ≤ 8 / (3 * c * μ) + 1 / (3 * c * |μ - ν| ^ 2) := by
  obtain ⟨g1, g2, g3⟩ := gap_perturb hc hh hd hB hAB
  have hr := abs_rpow_div_sub_one_le (by linarith only [hμ]) (by linarith only [hν]) h1 h2 hβ
  have hd0 : 0 < |μ - ν| := by linarith only [hd]
  set d := |μ - ν| with hdd
  set r := (μ / ν) ^ β with hrr
  have e : r * (h / A) - h / B = (r - 1) * (h / A) + (h / A - h / B) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h3 : |r - 1| * |h / A| ≤ 2 * d / μ * (4 / (3 * c * d)) :=
    mul_le_mul (by simpa [hdd] using hr) g1 (abs_nonneg _) (by positivity)
  have e2 : 2 * d / μ * (4 / (3 * c * d)) = 8 / (3 * c * μ) := by
    have : μ ≠ 0 := by positivity
    field_simp
    norm_num
  linarith only [h3, e2, g3]

/-- Entry estimate for far pairs `2μ < ν` or `2ν < μ`. -/
lemma entry_far {μ ν A B c h β : ℝ} (hc : 0 < c) (hh : 0 < h) (hμ : 1 ≤ μ) (hν : 1 ≤ ν)
    (hd : 1 ≤ |μ - ν|) (hfar : 2 * μ < ν ∨ 2 * ν < μ)
    (hB : c * h * |μ - ν| ≤ |B|) (hAB : |A - B| ≤ c * h / 4) :
    |(μ / ν) ^ β * (h / A) - h / B| ≤ 8 / (3 * c) * (((μ / ν) ^ β + 1) / max μ ν) := by
  obtain ⟨g1, g2, g3⟩ := gap_perturb hc hh hd hB hAB
  have hd0 : 0 < |μ - ν| := by linarith only [hd]
  have hM0 : 0 < max μ ν := lt_max_of_lt_left (by linarith only [hμ])
  have hM : max μ ν ≤ 2 * |μ - ν| := by
    rcases hfar with h | h
    · rw [max_eq_right (by linarith only [h, hμ]), abs_of_neg (by linarith only [h, hμ])]
      linarith only [h]
    · rw [max_eq_left (by linarith only [h, hν]), abs_of_pos (by linarith only [h, hν])]
      linarith only [h]
  set d := |μ - ν| with hdd
  set M := max μ ν with hMM
  set r := (μ / ν) ^ β with hrr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (div_pos (by linarith only [hμ]) (by linarith only [hν])) _
  have e1 : 4 / (3 * c * d) ≤ 8 / 3 * (1 / (c * M)) := by
    rw [show 8 / 3 * (1 / (c * M)) = 8 / (3 * (c * M)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hM, hc]
  have e2 : 1 / (c * d) ≤ 2 * (1 / (c * M)) := by
    rw [show 2 * (1 / (c * M)) = 2 / (c * M) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hM, hc]
  have e3 : |r * (h / A) - h / B| ≤ r * |h / A| + |h / B| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hr0]
  have e4 : 8 / (3 * c) * ((r + 1) / M) = 8 / 3 * (1 / (c * M)) * (r + 1) := by
    field_simp
  rw [e4]
  have h5 : r * |h / A| ≤ r * (8 / 3 * (1 / (c * M))) :=
    mul_le_mul_of_nonneg_left (g1.trans e1) hr0.le
  have hq : 0 < 1 / (c * M) := by positivity
  nlinarith only [e3, h5, g2, e2, hq]

/-! ### The weighted kernel on an arbitrary finite index set -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted, perturbed inverse-gap kernel
`(m_j/m_k)^β · h/(X_j - X̂_k)` for `j ≠ k`, zero diagonal; `m_j^β K_jk m_k^(-β)` entrywise. -/
def weightedGapKernel (m : ι → ℕ) (β : ℝ) (X X' : ι → ℝ) (h : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k => if j = k then 0 else ((m j : ℝ) / m k) ^ β * (h / (X j - X' k))

/-- Near pairs of positions. -/
def NearPair (m : ι → ℕ) (j k : ι) : Prop := m k ≤ 2 * m j ∧ m j ≤ 2 * m k

instance (m : ι → ℕ) (j k : ι) : Decidable (NearPair m j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq ι] in
/-- Number of indices with position at most `n`. -/
lemma card_filter_le {m : ι → ℕ} (hm : Function.Injective m) (hm1 : ∀ j, 1 ≤ m j) (n : ℕ) :
    (Finset.univ.filter fun j => m j ≤ n).card ≤ n := by
  have := Finset.card_le_card_of_injOn m (s := Finset.univ.filter fun j => m j ≤ n)
    (t := Finset.Icc 1 n) (fun j hj => by
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨hm1 j, this⟩) (fun a _ b _ h => hm h)
  simpa using this

/-- The kernel `1/(m_j - m_k)²` (zero diagonal) has row and column `ℓ¹` sums at most `4`. -/
lemma sum_inv_sq_rows {m : ι → ℕ} (hm : Function.Injective m) (j : ι) :
    ∑ k, (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2) ≤ 4 := by
  refine le_trans (le_of_eq ?_) (sum_inv_sq_injective_le (p := fun j => (m j : ℤ))
    (fun a b h => hm (by simpa using h)) j)
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : j = k
  · simp [hjk]
  · simp only [hjk, Ne.symm hjk, ↓reduceIte]
    push_cast; ring

lemma sum_inv_sq_cols {m : ι → ℕ} (hm : Function.Injective m) (k : ι) :
    ∑ j, (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2) ≤ 4 := by
  refine le_trans (le_of_eq ?_) (sum_inv_sq_injective_le (p := fun j => (m j : ℤ))
    (fun a b h => hm (by simpa using h)) k)
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j = k
  · simp [hjk]
  · simp only [hjk, ↓reduceIte]
    push_cast; ring

omit [DecidableEq ι] in
/-- A sum of a constant over a set of at most `N` indices. -/
lemma sum_ite_le {P : ι → Prop} [DecidablePred P] {v N : ℝ} (hv : 0 ≤ v)
    (hN : ((Finset.univ.filter P).card : ℝ) ≤ N) : ∑ k, (if P k then v else 0) ≤ N * v := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hN hv

/-- The constant `C_β` of the weighted bound. -/
def weightedConst (β : ℝ) : ℝ := 2 * π + 16 + 8 / 3 * (1 / (1 / 4 - β ^ 2) + 4)

/-- **Weighted inverse gaps, general form** (Paper J `lem:thb-hilbert`).  Let `m : ι → ℕ` be an
injective position map with `m_j ≥ 1`, and `|X_j - X_k| ≥ c h |m_j - m_k|`, `|X̂_k - X_k| ≤ c h/4`.
Then for `|β| < 1/2` the matrix `(m_j/m_k)^β h/(X_j - X̂_k)` (`j ≠ k`; zero diagonal) has norm at
most `C_β / c`, `C_β = 2π + 16 + (8/3)(1/(1/4 - β²) + 4)`. -/
theorem weighted_gap_norm_general {m : ι → ℕ} (hm : Function.Injective m)
    (hm1 : ∀ j, 1 ≤ m j) (X X' : ι → ℝ) {c h β : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hβ : |β| < 1 / 2) (hX : ∀ j k, c * h * |((m j : ℝ) - m k)| ≤ |X j - X k|)
    (hX' : ∀ k, |X' k - X k| ≤ c * h / 4) :
    ‖weightedGapKernel m β X X' h‖ ≤ weightedConst β / c := by
  have hμ1 : ∀ j, (1 : ℝ) ≤ m j := fun j => by exact_mod_cast hm1 j
  have hd1 : ∀ j k, j ≠ k → 1 ≤ |((m j : ℝ) - m k)| := fun j k hjk => by
    have : (m j : ℤ) - m k ≠ 0 := sub_ne_zero.mpr fun h' => hjk (hm (by exact_mod_cast h'))
    have := Int.one_le_abs this
    exact_mod_cast this
  have hAB : ∀ j k, |(X j - X' k) - (X j - X k)| ≤ c * h / 4 := fun j k => by
    rw [show (X j - X' k) - (X j - X k) = X k - X' k by ring, abs_sub_comm]; exact hX' k
  have hβ' : |β| ≤ 1 / 2 := hβ.le
  set K0 := inverseGapKernel X h with hK0def
  set M := weightedGapKernel m β X X' h with hMdef
  have hK0 : ‖K0‖ ≤ (2 * π + 4) / c := by
    refine separated_inverse_gap_norm_of_injective (p := fun j => (m j : ℤ))
      (fun a b h => hm (by simpa using h)) X hc hh ?_
    intro j k; simpa using hX j k
  have hMe : ∀ j k, j ≠ k → M j k = ((m j : ℝ) / m k) ^ β * (h / (X j - X' k)) :=
    fun j k hjk => by simp [hMdef, weightedGapKernel, hjk]
  have hKe : ∀ j k, j ≠ k → K0 j k = h / (X j - X k) :=
    fun j k hjk => by simp [hK0def, inverseGapKernel, hjk]
  have hMd : ∀ j, M j j = 0 := fun j => by simp [hMdef, weightedGapKernel]
  have hKd : ∀ j, K0 j j = 0 := fun j => by simp [hK0def, inverseGapKernel]
  let En : Matrix ι ι ℝ := Matrix.of fun j k => if NearPair m j k then M j k - K0 j k else 0
  let Ef : Matrix ι ι ℝ := Matrix.of fun j k => if NearPair m j k then 0 else M j k - K0 j k
  have hsplit : M = K0 + En + Ef := by
    ext j k
    simp only [Matrix.add_apply, Matrix.of_apply, En, Ef]
    split_ifs <;> ring
  have hD2 : ∀ j k, 0 ≤ (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2) := fun j k => by
    split_ifs <;> positivity
  -- near part
  have hEn : ∀ j k, |En j k| ≤ (if NearPair m j k then 8 / (3 * c * (m j : ℝ)) else 0)
      + 1 / (3 * c) * (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2) := by
    intro j k
    have hD := hD2 j k
    have hμj : 0 < (m j : ℝ) := by linarith only [hμ1 j]
    by_cases hn : NearPair m j k
    · simp only [En, Matrix.of_apply, hn, ite_true]
      by_cases hjk : j = k
      · subst hjk
        rw [hMd, hKd, sub_zero, abs_zero]
        positivity
      · rw [hMe j k hjk, hKe j k hjk]
        have := entry_near (β := β) (A := X j - X' k) (B := X j - X k) hc hh (hμ1 j) (hμ1 k)
          (hd1 j k hjk) hβ' (by exact_mod_cast hn.1) (by exact_mod_cast hn.2) (hX j k) (hAB j k)
        have e : 1 / (3 * c) * (1 / ((m j : ℝ) - m k) ^ 2) = 1 / (3 * c * |(m j : ℝ) - m k| ^ 2) := by
          rw [sq_abs]; field_simp
        simp only [hjk, ite_false, e]
        exact this
    · simp only [En, Matrix.of_apply, hn, ite_false, abs_zero, zero_add]
      positivity
  -- far part
  have hEf : ∀ j k, |Ef j k| ≤ 8 / (3 * c) * (((m j : ℝ) / m k) ^ β / max (m j : ℝ) (m k)
      + ((m j : ℝ) / m k) ^ (0 : ℝ) / max (m j : ℝ) (m k)) := by
    intro j k
    have hM0 : 0 < max (m j : ℝ) (m k) := lt_max_of_lt_left (by linarith only [hμ1 j])
    have hr : 0 < ((m j : ℝ) / m k) ^ β :=
      Real.rpow_pos_of_pos (div_pos (by linarith only [hμ1 j]) (by linarith only [hμ1 k])) _
    by_cases hn : NearPair m j k
    · simp only [Ef, Matrix.of_apply, hn, ite_true, abs_zero]
      rw [Real.rpow_zero]
      positivity
    · have hjk : j ≠ k := fun h' => hn (by subst h'; exact ⟨by omega, by omega⟩)
      simp only [Ef, Matrix.of_apply, hn, ite_false]
      rw [hMe j k hjk, hKe j k hjk]
      have hfar : 2 * (m j : ℝ) < m k ∨ 2 * (m k : ℝ) < m j := by
        by_cases h1 : m k ≤ 2 * m j
        · right
          have : 2 * m k < m j := by
            by_contra h2; exact hn ⟨h1, by omega⟩
          exact_mod_cast this
        · left; exact_mod_cast not_le.mp h1
      have := entry_far (β := β) (A := X j - X' k) (B := X j - X k) hc hh (hμ1 j) (hμ1 k)
        (hd1 j k hjk) hfar (hX j k) (hAB j k)
      rw [Real.rpow_zero, ← add_div]
      exact this
  -- the test function and the far sums
  set s : ι → ℝ := fun k => (m k : ℝ) ^ (-(1 / 2 : ℝ)) with hs
  have hs0 : ∀ k, 0 < s k := fun k => Real.rpow_pos_of_pos (by linarith only [hμ1 k]) _
  have hTpos : ∀ l ∈ Finset.univ.image m, 1 ≤ l := fun l hl => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
    exact hm1 k
  have hrowfar : ∀ γ : ℝ, |γ| < 1 / 2 → ∀ j,
      ∑ k, ((m j : ℝ) / m k) ^ γ / max (m j : ℝ) (m k) * s k ≤ 1 / (1 / 4 - γ ^ 2) * s j := by
    intro γ hγ j
    have := far_sum hγ (hm1 j) (Finset.univ.image m) hTpos
    rw [Finset.sum_image (fun a _ b _ h => hm h)] at this
    exact this
  have hcolfar : ∀ γ : ℝ, |γ| < 1 / 2 → ∀ k,
      ∑ j, ((m j : ℝ) / m k) ^ γ / max (m j : ℝ) (m k) * s j ≤ 1 / (1 / 4 - γ ^ 2) * s k := by
    intro γ hγ k
    have := far_sum (γ := -γ) (by rwa [abs_neg]) (hm1 k) (Finset.univ.image m) hTpos
    rw [Finset.sum_image (fun a _ b _ h => hm h), neg_sq] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
    have hj : (0 : ℝ) < m j := by linarith only [hμ1 j]
    have hk : (0 : ℝ) < m k := by linarith only [hμ1 k]
    rw [max_comm, Real.rpow_neg (div_pos hk hj).le, ← Real.inv_rpow (div_pos hk hj).le, inv_div]
  have h0C : (1 : ℝ) / (1 / 4 - (0 : ℝ) ^ 2) = 4 := by norm_num
  have hFrow : ∀ j, ∑ k, |Ef j k| * s k ≤ 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) + 4) * s j := by
    intro j
    have h1 := hrowfar β hβ j
    have h2 := hrowfar 0 (by norm_num) j
    rw [h0C] at h2
    calc ∑ k, |Ef j k| * s k
        ≤ ∑ k, 8 / (3 * c) * (((m j : ℝ) / m k) ^ β / max (m j : ℝ) (m k)
          + ((m j : ℝ) / m k) ^ (0 : ℝ) / max (m j : ℝ) (m k)) * s k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hEf j k) (hs0 k).le
      _ = 8 / (3 * c) * (∑ k, ((m j : ℝ) / m k) ^ β / max (m j : ℝ) (m k) * s k
          + ∑ k, ((m j : ℝ) / m k) ^ (0 : ℝ) / max (m j : ℝ) (m k) * s k) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) * s j + 4 * s j) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  have hFcol : ∀ k, ∑ j, |Ef j k| * s j ≤ 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) + 4) * s k := by
    intro k
    have h1 := hcolfar β hβ k
    have h2 := hcolfar 0 (by norm_num) k
    rw [h0C] at h2
    calc ∑ j, |Ef j k| * s j
        ≤ ∑ j, 8 / (3 * c) * (((m j : ℝ) / m k) ^ β / max (m j : ℝ) (m k)
          + ((m j : ℝ) / m k) ^ (0 : ℝ) / max (m j : ℝ) (m k)) * s j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hEf j k) (hs0 j).le
      _ = 8 / (3 * c) * (∑ j, ((m j : ℝ) / m k) ^ β / max (m j : ℝ) (m k) * s j
          + ∑ j, ((m j : ℝ) / m k) ^ (0 : ℝ) / max (m j : ℝ) (m k) * s j) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) * s k + 4 * s k) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  -- row and column sums of the near part
  have hNrow : ∀ j, ∑ k, |En j k| ≤ 12 / c := by
    intro j
    have hμj : 0 < (m j : ℝ) := by linarith only [hμ1 j]
    have hcard : ((Finset.univ.filter (NearPair m j)).card : ℝ) ≤ 2 * m j := by
      have h1 := (Finset.card_le_card (s := Finset.univ.filter (NearPair m j))
        (t := Finset.univ.filter fun k => m k ≤ 2 * m j) (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.1)).trans (card_filter_le hm hm1 (2 * m j))
      exact_mod_cast h1
    calc ∑ k, |En j k|
        ≤ ∑ k, ((if NearPair m j k then 8 / (3 * c * (m j : ℝ)) else 0)
          + 1 / (3 * c) * (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2)) :=
          Finset.sum_le_sum fun k _ => hEn j k
      _ = ∑ k, (if NearPair m j k then 8 / (3 * c * (m j : ℝ)) else 0)
          + 1 / (3 * c) * ∑ k, (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * m j * (8 / (3 * c * (m j : ℝ))) + 1 / (3 * c) * 4 :=
          add_le_add (sum_ite_le (by positivity) hcard)
            (mul_le_mul_of_nonneg_left (sum_inv_sq_rows hm j) (by positivity))
      _ ≤ 12 / c := by
          have key : 12 / c - (2 * m j * (8 / (3 * c * (m j : ℝ))) + 1 / (3 * c) * 4)
              = 16 / (3 * c) := by field_simp; ring
          have : 0 < 16 / (3 * c) := by positivity
          linarith only [key, this]
  have hNcol : ∀ k, ∑ j, |En j k| ≤ 12 / c := by
    intro k
    have hμk : 0 < (m k : ℝ) := by linarith only [hμ1 k]
    have hcard : ((Finset.univ.filter fun j => NearPair m j k).card : ℝ) ≤ 2 * m k := by
      have h1 := (Finset.card_le_card (s := Finset.univ.filter fun j => NearPair m j k)
        (t := Finset.univ.filter fun j => m j ≤ 2 * m k) (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.2)).trans (card_filter_le hm hm1 (2 * m k))
      exact_mod_cast h1
    have hterm : ∀ j, (if NearPair m j k then 8 / (3 * c * (m j : ℝ)) else 0)
        ≤ if NearPair m j k then 16 / (3 * c * (m k : ℝ)) else 0 := fun j => by
      by_cases hn : NearPair m j k
      · simp only [hn, ite_true]
        have hμj : 0 < (m j : ℝ) := by linarith only [hμ1 j]
        have : (m k : ℝ) ≤ 2 * m j := by exact_mod_cast hn.1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [this, hc, hμj, hμk]
      · simp [hn]
    calc ∑ j, |En j k|
        ≤ ∑ j, ((if NearPair m j k then 8 / (3 * c * (m j : ℝ)) else 0)
          + 1 / (3 * c) * (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2)) :=
          Finset.sum_le_sum fun j _ => hEn j k
      _ = ∑ j, (if NearPair m j k then 8 / (3 * c * (m j : ℝ)) else 0)
          + 1 / (3 * c) * ∑ j, (if j = k then 0 else 1 / ((m j : ℝ) - m k) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * m k * (16 / (3 * c * (m k : ℝ))) + 1 / (3 * c) * 4 :=
          add_le_add ((Finset.sum_le_sum fun j _ => hterm j).trans
              (sum_ite_le (by positivity) hcard))
            (mul_le_mul_of_nonneg_left (sum_inv_sq_cols hm k) (by positivity))
      _ = 12 / c := by field_simp; ring
  have hEnorm : ‖En‖ ≤ 12 / c := by
    have := schur_test En (R := 12 / c) (C := 12 / c) (by positivity) (by positivity) hNrow hNcol
    rwa [Real.sqrt_mul_self (by positivity)] at this
  have hEfnorm : ‖Ef‖ ≤ 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) + 4) := by
    have hCβ : 0 < 1 / (1 / 4 - β ^ 2) := by
      have : β ^ 2 < 1 / 4 := by
        have := abs_lt.mp hβ
        nlinarith only [this]
      apply one_div_pos.mpr; linarith only [this]
    have := schur_test_weighted Ef (s := s) (t := s) hs0
      (R := 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) + 4)) (C := 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) + 4))
      (by positivity) (by positivity) hFrow hFcol
    rwa [Real.sqrt_mul_self (by positivity)] at this
  rw [hsplit]
  calc ‖K0 + En + Ef‖ ≤ ‖K0 + En‖ + ‖Ef‖ := norm_add_le _ _
    _ ≤ ‖K0‖ + ‖En‖ + ‖Ef‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 * π + 4) / c + 12 / c + 8 / (3 * c) * (1 / (1 / 4 - β ^ 2) + 4) := by
        gcongr
    _ = weightedConst β / c := by
        unfold weightedConst; field_simp; ring

/-- The perturbed inverse-gap kernel `h/(X_j - X̂_k)` (`j ≠ k`), zero diagonal. -/
def perturbedGapKernel (X X' : ι → ℝ) (h : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k => if j = k then 0 else h / (X j - X' k)

/-- `diag(w) K diag(w)⁻¹` for `w_j = m_j^β` is the weighted kernel `weightedGapKernel`. -/
lemma diagonal_mul_perturbed_mul_diagonal (m : ι → ℕ) (β : ℝ)
    (X X' : ι → ℝ) (h : ℝ) :
    Matrix.diagonal (fun j => (m j : ℝ) ^ β) * perturbedGapKernel X X' h *
        Matrix.diagonal (fun k => ((m k : ℝ) ^ β)⁻¹) = weightedGapKernel m β X X' h := by
  ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hjk : j = k
  · simp [perturbedGapKernel, weightedGapKernel, hjk]
  · have hj : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ m k := Nat.cast_nonneg _
    simp only [perturbedGapKernel, weightedGapKernel, Matrix.of_apply, hjk, ite_false,
      Real.div_rpow hj hk]
    ring

end Main

/-! ### Row and column restrictions -/

section Restrict

/-- Restricting rows and columns does not increase the `L²` operator norm. -/
lemma norm_submatrix_le_of_injective {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℝ) (f : m' → m) (g : n' → n)
    (hf : Function.Injective f) (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  refine l2_opNorm_le_of_mulVec _ (norm_nonneg A) fun x => ?_
  set x' : n → ℝ := Function.extend g x 0 with hx'
  have hx'g : ∀ b, x' (g b) = x b := fun b => hg.extend_apply x 0 b
  have hx'0 : ∀ a, a ∉ Set.range g → x' a = 0 := fun a ha => by
    rw [hx', Function.extend_apply' _ _ _ (by simpa using ha)]; rfl
  have hsum : ∀ F : n → ℝ, (∀ a, a ∉ Set.range g → F a = 0) →
      ∑ a, F a = ∑ b, F (g b) := fun F hF => by
    rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := g) (fun a _ b _ h => hg h)]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hF a (by simpa using ha))).symm
  have hmv : ∀ i, (A.submatrix f g).mulVec x i = A.mulVec x' (f i) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [hsum (fun a => A (f i) a * x' a) (fun a ha => by rw [hx'0 a ha, mul_zero])]
    exact Finset.sum_congr rfl fun b _ => by rw [hx'g]
  have key : √(∑ a, (A.mulVec x' a) ^ 2) ≤ ‖A‖ * √(∑ a, x' a ^ 2) := by
    have := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℝ).symm x')
    simpa [EuclideanSpace.norm_eq, sq_abs] using this
  have hx2 : ∑ a, x' a ^ 2 = ∑ b, x b ^ 2 :=
    (hsum (fun a => x' a ^ 2) (fun a ha => by rw [hx'0 a ha]; ring)).trans
      (Finset.sum_congr rfl fun b _ => by rw [hx'g])
  have hle : ∑ i, ((A.submatrix f g).mulVec x i) ^ 2 ≤ ∑ a, (A.mulVec x' a) ^ 2 := by
    simp_rw [hmv]
    calc ∑ i, (A.mulVec x' (f i)) ^ 2
        = ∑ a ∈ Finset.univ.image f, (A.mulVec x' a) ^ 2 :=
          (Finset.sum_image (f := fun a => (A.mulVec x' a) ^ 2) (fun a _ b _ h => hf h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => sq_nonneg _)
  calc √(∑ i, ((A.submatrix f g).mulVec x i) ^ 2) ≤ √(∑ a, (A.mulVec x' a) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ ≤ ‖A‖ * √(∑ a, x' a ^ 2) := key
    _ = ‖A‖ * √(∑ b, x b ^ 2) := by rw [hx2]

end Restrict

/-! ### The paper statement on `Fin (N+1)` -/

section FinCase

/-- Gaps `X_j - X_{j+1} ≥ c h` give `|X_j - X_k| ≥ c h |j - k|`. -/
lemma fin_gap_separation {N : ℕ} (X : Fin (N + 1) → ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (j k : Fin (N + 1)) :
    c * h * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| ≤ |X j - X k| := by
  have hanti : Antitone fun j : Fin (N + 1) => X j + c * h * (j : ℕ) := by
    rw [Fin.antitone_iff_succ_le]
    intro j
    have := hX j
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    linarith only [this]
  have hord : ∀ j k : Fin (N + 1), j ≤ k →
      c * h * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| ≤ |X j - X k| := by
    intro j k hjk
    have h1 : X k + c * h * ((k : ℕ) : ℝ) ≤ X j + c * h * ((j : ℕ) : ℝ) := hanti hjk
    have h2 : ((j : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hjk
    have h3 : 0 ≤ c * h * (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) :=
      mul_nonneg (mul_pos hc hh).le (by linarith only [h2])
    rw [abs_of_nonpos (by linarith only [h2]), abs_of_nonneg (by linarith only [h1, h3])]
    linarith only [h1]
  rcases le_total j k with hjk | hjk
  · exact hord j k hjk
  · have := hord k j hjk
    rwa [abs_sub_comm (X k), abs_sub_comm] at this

/-- Position maps `j ↦ 1 + j` and `j ↦ 1 + (N - j)` (forward and reversed weights). -/
def IsFwdOrRev {N : ℕ} (m : Fin (N + 1) → ℕ) : Prop :=
  (∀ j, m j = 1 + (j : ℕ)) ∨ (∀ j, m j = 1 + (N - (j : ℕ)))

lemma IsFwdOrRev.one_le {N : ℕ} {m : Fin (N + 1) → ℕ} (hm : IsFwdOrRev m) (j : Fin (N + 1)) :
    1 ≤ m j := by
  rcases hm with h | h <;> simp [h]

lemma IsFwdOrRev.dist {N : ℕ} {m : Fin (N + 1) → ℕ} (hm : IsFwdOrRev m) (j k : Fin (N + 1)) :
    |((m j : ℝ) - m k)| = |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
  have hj := j.isLt
  have hk := k.isLt
  rcases hm with h | h
  · rw [h j, h k]; push_cast; ring_nf
  · rw [h j, h k, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [← abs_neg]; congr 1; push_cast; ring

lemma IsFwdOrRev.injective {N : ℕ} {m : Fin (N + 1) → ℕ} (hm : IsFwdOrRev m) :
    Function.Injective m := by
  intro j k hjk
  have h := hm.dist j k
  rw [hjk, sub_self, abs_zero] at h
  have := abs_eq_zero.mp h.symm
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp this)

/-- **Weighted inverse gaps** (Paper J `lem:thb-hilbert`), Lean form on `Fin (N+1)`.

Let `X_0 > ⋯ > X_N` with `X_j - X_{j+1} ≥ c h > 0` and `|X̂_k - X_k| ≤ c h/4`; put
`K̂_jk = h/(X_j - X̂_k)` for `j ≠ k`, `K̂_kk = 0` (`perturbedGapKernel`; `X̂ = X` is the unperturbed
kernel).  For `|β| < 1/2` and weights `w_j = (1+j)^β` or `w_j = (1+N-j)^β` (that is,
`w_j = m_j^β` with `m` the forward or the reversed position map), every row/column restriction of
`diag(w) K̂ diag(w)⁻¹` has norm at most `C_β/c` with `C_β = weightedConst β`. -/
theorem weighted_inverse_gap_norm_restrict {N : ℕ} (X X' : Fin (N + 1) → ℝ) {c h β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hβ : |β| < 1 / 2)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hX' : ∀ k, |X' k - X k| ≤ c * h / 4)
    {m : Fin (N + 1) → ℕ} (hm : IsFwdOrRev m) (R S : Finset (Fin (N + 1))) :
    ‖(Matrix.diagonal (fun j => (m j : ℝ) ^ β) * perturbedGapKernel X X' h *
        Matrix.diagonal (fun k => ((m k : ℝ) ^ β)⁻¹)).submatrix
          (fun j : R => (j : Fin (N + 1))) (fun k : S => (k : Fin (N + 1)))‖
      ≤ weightedConst β / c := by
  refine (norm_submatrix_le_of_injective _ _ _ Subtype.val_injective Subtype.val_injective).trans ?_
  rw [diagonal_mul_perturbed_mul_diagonal]
  exact weighted_gap_norm_general hm.injective hm.one_le X X' hc hh hβ
    (fun j k => by rw [hm.dist]; exact fin_gap_separation X hc hh hX j k) hX'

/-- The full-matrix case of `weighted_inverse_gap_norm_restrict`, i.e. the paper's
`‖diag(w) K diag(w)⁻¹‖ ≤ C_β/c` (forward or reversed weights, perturbed denominators). -/
theorem weighted_inverse_gap_norm {N : ℕ} (X X' : Fin (N + 1) → ℝ) {c h β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hβ : |β| < 1 / 2)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hX' : ∀ k, |X' k - X k| ≤ c * h / 4)
    {m : Fin (N + 1) → ℕ} (hm : IsFwdOrRev m) :
    ‖Matrix.diagonal (fun j => (m j : ℝ) ^ β) * perturbedGapKernel X X' h *
        Matrix.diagonal (fun k => ((m k : ℝ) ^ β)⁻¹)‖ ≤ weightedConst β / c := by
  rw [diagonal_mul_perturbed_mul_diagonal]
  exact weighted_gap_norm_general hm.injective hm.one_le X X' hc hh hβ
    (fun j k => by rw [hm.dist]; exact fin_gap_separation X hc hh hX j k) hX'

/-- `lem:thb-hilbert` with the forward weights `w_j = (1+j)^β` written out. -/
theorem weighted_inverse_gap_norm_forward {N : ℕ} (X X' : Fin (N + 1) → ℝ) {c h β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hβ : |β| < 1 / 2)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hX' : ∀ k, |X' k - X k| ≤ c * h / 4) :
    ‖Matrix.diagonal (fun j : Fin (N + 1) => (1 + ((j : ℕ) : ℝ)) ^ β) * perturbedGapKernel X X' h *
        Matrix.diagonal (fun k : Fin (N + 1) => ((1 + ((k : ℕ) : ℝ)) ^ β)⁻¹)‖
      ≤ weightedConst β / c := by
  have := weighted_inverse_gap_norm X X' hc hh hβ hX hX' (m := fun j => 1 + (j : ℕ))
    (Or.inl fun _ => rfl)
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- `lem:thb-hilbert` with the reversed weights `w_j = (1+N-j)^β` written out. -/
theorem weighted_inverse_gap_norm_reversed {N : ℕ} (X X' : Fin (N + 1) → ℝ) {c h β : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hβ : |β| < 1 / 2)
    (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ) (hX' : ∀ k, |X' k - X k| ≤ c * h / 4) :
    ‖Matrix.diagonal (fun j : Fin (N + 1) => (1 + ((N - (j : ℕ) : ℕ) : ℝ)) ^ β) *
        perturbedGapKernel X X' h *
        Matrix.diagonal (fun k : Fin (N + 1) => ((1 + ((N - (k : ℕ) : ℕ) : ℝ)) ^ β)⁻¹)‖
      ≤ weightedConst β / c := by
  have := weighted_inverse_gap_norm X X' hc hh hβ hX hX' (m := fun j => 1 + (N - (j : ℕ)))
    (Or.inr fun _ => rfl)
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- The unweighted case with perturbed denominators: `‖(h/(X_j - X̂_k))_{j≠k}‖ ≤ C_0/c`. -/
theorem perturbed_inverse_gap_norm {N : ℕ} (X X' : Fin (N + 1) → ℝ) {c h : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hX : ∀ j : Fin N, c * h ≤ X j.castSucc - X j.succ)
    (hX' : ∀ k, |X' k - X k| ≤ c * h / 4) :
    ‖perturbedGapKernel X X' h‖ ≤ weightedConst 0 / c := by
  have := weighted_gap_norm_general (m := fun j : Fin (N + 1) => 1 + (j : ℕ))
    (IsFwdOrRev.injective (Or.inl fun _ => rfl)) (IsFwdOrRev.one_le (Or.inl fun _ => rfl))
    X X' hc hh (β := 0) (by norm_num)
    (fun j k => by
      rw [IsFwdOrRev.dist (Or.inl fun _ => rfl)]; exact fin_gap_separation X hc hh hX j k) hX'
  convert this using 2
  ext j k
  simp [weightedGapKernel, perturbedGapKernel]

end FinCase

/-- info: 'FormalResearch.MatrixAnalysis.schur_test_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.schur_test_weighted

/-- info: 'FormalResearch.MatrixAnalysis.far_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.far_sum

/-- info: 'FormalResearch.MatrixAnalysis.weighted_gap_norm_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.weighted_gap_norm_general

/-- info: 'FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm_restrict

/-- info: 'FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm

/-- info: 'FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm_forward

/-- info: 'FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.weighted_inverse_gap_norm_reversed

/-- info: 'FormalResearch.MatrixAnalysis.perturbed_inverse_gap_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.perturbed_inverse_gap_norm

/-- info: 'FormalResearch.MatrixAnalysis.norm_submatrix_le_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.MatrixAnalysis.norm_submatrix_le_of_injective

end

end FormalResearch.MatrixAnalysis
